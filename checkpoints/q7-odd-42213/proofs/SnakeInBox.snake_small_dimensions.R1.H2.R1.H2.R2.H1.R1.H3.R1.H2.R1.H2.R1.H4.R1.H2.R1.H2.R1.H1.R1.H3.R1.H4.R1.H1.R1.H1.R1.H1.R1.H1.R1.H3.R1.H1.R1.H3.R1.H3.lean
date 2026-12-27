import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2714885 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15771828248) (lf 57349) (lf 57349)) (lf 1035927981531652230) (lf 1695949) (lf 2072789)) (node (node (lf 7379454317793767399556) (lf 100067638165556) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 16040583343) (lf 12544200348022960848916) (lf 3227927)) (node (node (lf 30238247673863) (lf 13422805064) (lf 30238247673863) (lf 30238247673863)) (lf 68723570860085) (lf 9298154428528259072156) (lf 3547567)) (node (lf 10671579287) (lf 46734412161093) (lf 15638257865) (lf 3342701))) (node (node (node (lf 2483200005) (lf 10469859356) (lf 2483200005) (lf 2483200005)) (lf 1044928033423917192) (lf 5167947789) (lf 8389615709)) (node (node (lf 783713206245908614) (lf 13087719478) (lf 783713206245908614) (lf 783713206245908614)) (lf 12953460909) (lf 122060287959238) (lf 3408159)) (node (node (lf 100615985488007) (lf 126459138850916) (lf 100615985488007) (lf 100615985488007)) (lf 139101174472885) (lf 1827025) (lf 3244363)) (node (lf 1581201) (lf 8412670172895966150788) (lf 876643) (lf 3539321))) (node (node (node (lf 4764917767) (lf 10604077086) (lf 4764917767) (lf 4764917767)) (lf 4094042157) (lf 5302181903) (lf 8523849849)) (node (node (lf 84672462880915) (lf 125357211287616) (lf 84672462880915) (lf 84672462880915)) (lf 29140480991253) (lf 119311307448473) (lf 3408169)) (node (node (lf 10268893333) (lf 138555109113976) (lf 10268893333) (lf 10268893333)) (lf 69823350956063) (lf 13134568226422340206628) (lf 3539287)) (node (lf 88255274414894044026257412) (lf 127008023060679) (lf 9298226494919463764140) (lf 85771570872336))) (node (node (node (lf 22541666164741) (lf 1032227) (lf 22541666164741) (lf 22541666164741)) (lf 1433647) (lf 14027432137) (lf 3391749)) (node (node (lf 117108257235091) (lf 15436636262) (lf 117108257235091) (lf 117108257235091)) (lf 12752183462) (lf 68725718605853) (lf 3506485)) (node (lf 981886983952629915) (lf 4362592317) (lf 130857387475110) (lf 3342691)) (node (lf 56627600613383) (lf 12101532530700077006856) (lf 1071986469257216176) (lf 9664708624)))) (node (node (node (node (lf 1106053) (lf 86871887822876) (lf 1106053) (lf 1106053)) (lf 57727112241189) (lf 1695939) (lf 1745077)) (node (node (lf 42333143965709) (lf 109963242962996) (lf 42333143965709) (lf 42333143965709)) (lf 26941189333009) (lf 1531274456545656852) (lf 3408153)) (node (node (lf 47832446984211) (lf 14227955796) (lf 47832446984211) (lf 47832446984211)) (lf 33538661785629) (lf 69825364418639) (lf 3342661)) (node (lf 1302685) (lf 55530236715013) (lf 128108608430249) (lf 3342703))) (node (node (node (lf 9463472261) (lf 10603487262) (lf 9463472261) (lf 9463472261)) (lf 483373) (lf 15906513101) (lf 8389500989)) (node (node (lf 10035389073414974177288) (lf 125356540198966) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 11879653521) (lf 122060220711062) (lf 3178789)) (node (node (lf 7895918115861830975622) (lf 138553766936676) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 139100905971869) (lf 122060556402896) (lf 3539279)) (node (lf 417827) (lf 43435608825863) (lf 1941613) (lf 3391869))) (node (node (node (lf 11208302727) (lf 10604232734) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 14966972615) (lf 211114689265784)) (node (node (lf 46731190509587) (lf 136352327729216) (lf 46731190509587) (lf 46731190509587)) (lf 1387137825643986964) (lf 136903761928345) (lf 3195179)) (node (lf 1269787) (lf 69823216672799) (lf 1892455) (lf 3195229)) (node (lf 99517145063557) (lf 127008023044231) (lf 13503584176538450182222) (lf 100065222246416))) (node (node (node (lf 40134926016521) (lf 11274838056) (lf 40134926016521) (lf 40134926016521)) (lf 7449485359) (lf 14027399313) (lf 3547567)) (node (node (lf 117110136283269) (lf 16912449603) (lf 117110136283269) (lf 117110136283269)) (lf 1531963) (lf 12839492372788972978204) (lf 3473719)) (node (lf 10478164998020038606868) (lf 12953575613) (lf 57731273498665) (lf 3457381)) (node (lf 88859811084653856798556166) (lf 8560262142083443769540) (lf 1007715) (lf 92369177608216)))) (node (node (node (node (lf 1597575) (lf 100066027552796) (lf 1597575) (lf 1597575)) (lf 10920940892388331929636) (lf 1925339) (lf 16712007896)) (node (node (lf 918828892453707908) (lf 126455917625396) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416572945) (lf 1761367) (lf 3522841)) (node (node (lf 84022336846697872777953286) (lf 14228111444) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 95509714830349899919622172) (lf 12913288357382577569822) (lf 3293511)) (node (lf 1581215) (lf 97926681079912863791333380) (lf 128108474212521) (lf 3506547))) (node (node (node (lf 11074117765) (lf 105563719991326) (lf 11074117765) (lf 11074117765)) (lf 10994736881380318609442) (lf 15906480269) (lf 139104060407996)) (node (node (lf 14026940553) (lf 136351656640566) (lf 14026940553) (lf 14026940553)) (lf 3959857203) (lf 16711885015) (lf 3309861)) (node (node (lf 1253401) (lf 138553901154406) (lf 1253401) (lf 1253401)) (lf 1564735) (lf 57731139264549) (lf 3424597)) (node (lf 55528357437477) (lf 56630687948871) (lf 13429788191944845393964) (lf 3359103))) (node (node (node (lf 13356032135) (lf 12885426211) (lf 13356032135) (lf 13356032135)) (lf 11879686309) (lf 8781650092566125265038) (lf 3195139)) (node (node (lf 29138736029701) (lf 13423370312) (lf 29138736029701) (lf 29138736029701)) (lf 1499191) (lf 6376087635) (lf 3522863)) (node (lf 10404369013426366930962) (lf 106115691405495) (lf 13208337187768711561254) (lf 3162463)) (node (lf 1026919682631073957) (lf 1646665) (lf 16040911023) (lf 109960827043856))) (node (node (node (lf 110510650499205) (lf 117659019165736) (lf 110510650499205) (lf 110510650499205)) (lf 4228243471) (lf 6107603027) (lf 3244301)) (node (node (lf 7822230220957885309060) (lf 116561655005256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 4228341787) (lf 14832804045) (lf 3309885)) (node (lf 1302559) (lf 1597507) (lf 66527500738633) (lf 3408231)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 811059) (lf 10201096216)))) (node (node (node (node (lf 1409359877) (lf 116558702215196) (lf 1409359877) (lf 1409359877)) (lf 128104984289447) (lf 6241787981) (lf 8523833435)) (node (node (lf 43432789811215) (lf 138550545711156) (lf 43432789811215) (lf 43432789811215)) (lf 12953460911) (lf 1540278906820018198) (lf 3440925)) (node (node (lf 100615582834823) (lf 15772336214) (lf 100615582834823) (lf 100615582834823)) (lf 139100906021045) (lf 14967038111) (lf 3457353)) (node (lf 1286289) (lf 125908377215173) (lf 136904835670185) (lf 3408249))) (node (node (node (lf 1543577607) (lf 116558836432926) (lf 1543577607) (lf 1543577607)) (lf 1925295) (lf 6376005711) (lf 8523735103)) (node (node (lf 3422740499) (lf 13087801408) (lf 3422740499) (lf 3422740499)) (lf 3959840787) (lf 136903762043033) (lf 3227943)) (node (node (lf 153933305790484) (lf 16912449643) (lf 153933305790484) (lf 153933305790484)) (lf 35738356211759) (lf 59930430971941) (lf 3359063)) (node (lf 55528894341157) (lf 98531217785703672605851654) (lf 16980484301) (lf 3244417))) (node (node (node (lf 40133852209159) (lf 15301640227) (lf 40133852209159) (lf 40133852209159)) (lf 15906218149) (lf 14027448521) (lf 3293443)) (node (node (lf 46731190509573) (lf 14362894422) (lf 46731190509573) (lf 46731190509573)) (lf 1396146124410372118) (lf 122060556427418) (lf 3375413)) (node (lf 120409073901723) (lf 105015642808479) (lf 130857454854342) (lf 3514795)) (node (lf 30239724216359) (lf 12101532530700077023300) (lf 15906709713) (lf 9664552976))) (node (node (node (lf 110512261243017) (lf 15771959336) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 6107586579) (lf 3522833)) (node (node (lf 47830433718291) (lf 13422649416) (lf 47830433718291) (lf 47830433718291)) (lf 12819325083) (lf 14832738461) (lf 3408193)) (node (lf 10551960982613777399830) (lf 811075) (lf 13282128667113555558440) (lf 3178857)) (node (lf 127005875364007) (lf 745551) (lf 2040037) (lf 117657945423896))))) (node (node (node (node (node (lf 155653) (lf 136349643374616) (lf 155653) (lf 155653)) (lf 1384489) (lf 1679555) (lf 2072757)) (node (node (lf 1155085) (lf 105565196386356) (lf 1155085) (lf 1155085)) (lf 16040452239) (lf 1531274456545771540) (lf 3277079)) (node (node (lf 47830433718279) (lf 117661971955796) (lf 47830433718279) (lf 47830433718279)) (lf 35738221977645) (lf 1826911) (lf 3178821)) (node (lf 10671595673) (lf 55530505183301) (lf 15638257833) (lf 3211631))) (node (node (node (lf 4630683653) (lf 136349911810076) (lf 4630683653) (lf 4630683653)) (lf 1044931881915957384) (lf 7315628109) (lf 8389615677)) (node (node (lf 927837191354310790) (lf 109963377180726) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879686289) (lf 999917878962077846) (lf 3440927)) (node (node (lf 118209782210711) (lf 15301697636) (lf 118209782210711) (lf 118209782210711)) (lf 106115557073053) (lf 1810649) (lf 3260747)) (node (lf 864778000343957648) (lf 1630279) (lf 1007723) (lf 3187075))) (node (node (node (lf 4765048839) (lf 15771877406) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 7449862223) (lf 8523849793)) (node (node (lf 1220629) (lf 126456722931776) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 16711885001) (lf 3457321)) (node (node (lf 84122774184073) (lf 16644030584) (lf 84122774184073) (lf 84122774184073)) (lf 34638576148511) (lf 13134550210374361710628) (lf 3359067)) (node (lf 99517413531813) (lf 118210990497927) (lf 1957999) (lf 86871082516496))) (node (node (node (lf 40133852209157) (lf 98967321215016) (lf 40133852209157) (lf 40133852209157)) (lf 3288719399) (lf 114912724066449) (lf 3416479)) (node (node (lf 117108525670547) (lf 1597547) (lf 117108525670547) (lf 117108525670547)) (lf 12752183446) (lf 68725718556749) (lf 3522869)) (node (lf 1286173) (lf 4362575921) (lf 1908841) (lf 3375461)) (node (lf 56628540203047) (lf 128106595147973) (lf 130857723101360) (lf 85772107743256)))) (node (node (node (node (lf 1204357) (lf 10469269532) (lf 1204357) (lf 1204357)) (lf 57727112241161) (lf 1794255) (lf 2039929)) (node (node (lf 9887797121270329483268) (lf 116560312827956) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416622097) (lf 14832804037) (lf 3424537)) (node (node (lf 47830836371463) (lf 15772319828) (lf 47830836371463) (lf 47830836371463)) (lf 68723570810925) (lf 52232641437727) (lf 3162439)) (node (lf 1302681) (lf 55531042086981) (lf 16712016101) (lf 3482023))) (node (node (node (lf 10000343173) (lf 92369580261406) (lf 10000343173) (lf 10000343173)) (lf 876589) (lf 14832738501) (lf 8389369917)) (node (node (lf 10035389090457605750796) (lf 126456051843126) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12953460881) (lf 14564384981) (lf 3195173)) (node (node (lf 7896026205551489900690) (lf 15301853284) (lf 7896026205551489900690) (lf 7896026205551489900690)) (lf 139100905906333) (lf 6913040483) (lf 3211601)) (node (lf 811043) (lf 56630687899719) (lf 68726792429645) (lf 3416479))) (node (node (node (lf 13355786375) (lf 11274616867) (lf 13355786375) (lf 13355786375)) (lf 4094009357) (lf 16040714439) (lf 211114689265728)) (node (node (lf 46732801122323) (lf 138551351017536) (lf 46732801122323) (lf 46732801122323)) (lf 11363464594523139899412) (lf 1794139) (lf 3244331)) (node (lf 17044376608787) (lf 69823216607263) (lf 57731273252903) (lf 3277149)) (node (lf 125906229469349) (lf 7896134315035445444742) (lf 13503516619794991923246) (lf 105562780467216))) (node (node (node (lf 40134926082057) (lf 13087604776) (lf 40134926082057) (lf 40134926082057)) (lf 4228243495) (lf 14027399313) (lf 3383707)) (node (node (lf 6641530511650192507012) (lf 16913031292) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4228358203) (lf 105181121517887267174711324) (lf 3506487)) (node (lf 10478164998020038557708) (lf 12953575601) (lf 66527500755017) (lf 3506533)) (node (lf 88859811120685952352403462) (lf 7969930299079227113608) (lf 1007699) (lf 98966247473176)))) (node (node (node (node (lf 1597587) (lf 105563585773596) (lf 1597587) (lf 1597587)) (lf 10920940888539839889416) (lf 1053962173398220994) (lf 8523849851)) (node (node (lf 1171471) (lf 12080472116) (lf 1171471) (lf 1171471)) (lf 11215908654132681342992) (lf 52232641372183) (lf 3244315)) (node (node (lf 100615582834835) (lf 125358687682646) (lf 100615582834835) (lf 100615582834835)) (lf 106115557187765) (lf 14967070935) (lf 3342663)) (node (lf 12953297049) (lf 117111747322053) (lf 16712016073) (lf 3539315))) (node (node (node (lf 11074183301) (lf 10603749406) (lf 11074183301) (lf 11074183301)) (lf 1433773) (lf 8707854109071898083468) (lf 8523833439)) (node (node (lf 7674638247921714299016) (lf 138550679928886) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3557187603) (lf 14564384921) (lf 3326245)) (node (node (lf 13745439023113) (lf 15436071014) (lf 13745439023113) (lf 13745439023113)) (lf 35738356244535) (lf 59930162520133) (lf 3473749)) (node (lf 29139809902597) (lf 47834057990151) (lf 16980484325) (lf 3383707))) (node (node (node (lf 1122313) (lf 13422362659) (lf 1122313) (lf 1122313)) (lf 12685025453) (lf 1712209) (lf 3227907)) (node (node (lf 46730922074117) (lf 14227767363) (lf 46730922074117) (lf 46730922074117)) (lf 30239992635415) (lf 8255168603) (lf 3178801)) (node (lf 10404369013426501148690) (lf 106115691372719) (lf 131407277777063) (lf 3211615)) (node (lf 1026919682362613892) (lf 40136939708425) (lf 1076488969238724782) (lf 116557896908816))) (node (node (node (lf 110511187370117) (lf 125355600674856) (lf 110511187370117) (lf 110511187370117)) (lf 7449600047) (lf 5704933395) (lf 3211535)) (node (node (lf 1237015) (lf 117661166649416) (lf 1237015) (lf 1237015)) (lf 3959840795) (lf 16980353237) (lf 3211583)) (node (lf 17044242358287) (lf 565315) (lf 66527500738601) (lf 3457383)) (node (lf 100616656707719) (lf 8560262142083443753096) (lf 679987) (lf 13087473688)))) (node (node (node (node (lf 4630585349) (lf 117658213859356) (lf 4630585349) (lf 4630585349)) (lf 792726454291169416) (lf 7315529805) (lf 8255135803)) (node (node (lf 43433863536647) (lf 12080627764) (lf 43433863536647) (lf 43433863536647)) (lf 11879702673) (lf 1540282755446259734) (lf 3490077)) (node (node (lf 118209782161559) (lf 136353804124246) (lf 118209782161559) (lf 118209782161559)) (lf 139100906021021) (lf 1004422578034032798) (lf 3490121)) (node (lf 1581213) (lf 117111478853765) (lf 9150634525732254580904) (lf 3449251))) (node (node (node (lf 2617319431) (lf 117658348077086) (lf 2617319431) (lf 2617319431)) (lf 128655344124076) (lf 7449747535) (lf 8523604031)) (node (node (lf 82814444134824463330082835) (lf 109964048269376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 92484965266054652776169490) (lf 14564368585) (lf 3309863)) (node (node (lf 1261021641035644936) (lf 16913358972) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738356211743) (lf 57731139018789) (lf 3408215)) (node (lf 55528894275589) (lf 98531217821735768159698950) (lf 16980484269) (lf 3309953))) (node (node (node (lf 40134925950983) (lf 15435874339) (lf 40134925950983) (lf 40134925950983)) (lf 15906349229) (lf 14027448521) (lf 3318163)) (node (node (lf 46732801187861) (lf 15301640259) (lf 46732801187861) (lf 46732801187861)) (lf 1396149973036613654) (lf 1810525) (lf 3391797)) (node (lf 120409073868947) (lf 864796144299262110) (lf 130857454854310) (lf 3162467)) (node (lf 56628003282983) (lf 99135754491495030974873608) (lf 15906513073) (lf 15771762704))) (node (node (node (lf 6198790635083801870468) (lf 136350717116456) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 16040468655) (lf 1744981) (lf 3522835)) (node (node (lf 17044108140551) (lf 15772221512) (lf 17044108140551) (lf 17044108140551)) (lf 104466222637210) (lf 16980353181) (lf 3440961)) (node (lf 10551960982613777399822) (lf 1614019) (lf 15638257893) (lf 3211625)) (node (lf 127005875298439) (lf 876623) (lf 2040021) (lf 125354526933016))))) (node (node (node (node (node (lf 155655) (lf 138548666662936) (lf 155655) (lf 155655)) (lf 26940786663461) (lf 1794253) (lf 1876181)) (node (node (lf 15944059559941) (lf 12080144436) (lf 15944059559941) (lf 15944059559941)) (lf 1450033) (lf 1531270608053633044) (lf 3293463)) (node (node (lf 47832447000599) (lf 125358553464916) (lf 47832447000599) (lf 47832447000599)) (lf 35738221977629) (lf 69825364451415) (lf 3227973)) (node (lf 10671595665) (lf 55531042054213) (lf 136904835915977) (lf 3244399))) (node (node (node (lf 4630814725) (lf 138548935098396) (lf 4630814725) (lf 4630814725)) (lf 1044931881915941000) (lf 7315496973) (lf 68727732019293)) (node (node (lf 26939175837705) (lf 116560447045686) (lf 26939175837705) (lf 26939175837705)) (lf 106114751733905) (lf 122060287959190) (lf 3490079)) (node (node (lf 118209782145159) (lf 15772450916) (lf 118209782145159) (lf 118209782145159)) (lf 139101174472877) (lf 1810641) (lf 3293515)) (node (lf 303139) (lf 47834058006599) (lf 1941739) (lf 3219847))) (node (node (node (lf 79187223900077411688054791) (lf 136350046027806) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 4094009381) (lf 100949364644900102929432590) (lf 8523817025)) (node (node (lf 15944596496403) (lf 12885778496) (lf 15944596496403) (lf 15944596496403)) (lf 1387141674136125476) (lf 14564270233) (lf 3522857)) (node (node (lf 10268893321) (lf 16912466044) (lf 10268893321) (lf 10268893321)) (lf 69823216705591) (lf 13134568226422339960868) (lf 3391835)) (node (lf 95119098552453) (lf 127007083520135) (lf 69826438291535) (lf 92368640737296))) (node (node (node (lf 22541666230281) (lf 100066832859176) (lf 22541666230281) (lf 22541666230281)) (lf 4228259887) (lf 1712333) (lf 3457285)) (node (node (lf 117108257235077) (lf 16643981379) (lf 117108257235077) (lf 117108257235077)) (lf 12282282134) (lf 51132995575837) (lf 3359031)) (node (lf 51131384569883) (lf 1441187619047702576) (lf 66527500755045) (lf 3391845)) (node (lf 56628540137479) (lf 128107668906183) (lf 130857454665904) (lf 86871619387416)))) (node (node (node (node (lf 1597573) (lf 92369446043676) (lf 1597573) (lf 1597573)) (lf 26940786647049) (lf 1925327) (lf 25233924200)) (node (node (lf 9887797121271134789636) (lf 117659824472116) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 35737416605737) (lf 14295802005) (lf 3473689)) (node (node (lf 47832447049751) (lf 136353669906516) (lf 47832447049751) (lf 47832447049751)) (lf 68723570810909) (lf 69825364418591) (lf 3211591)) (node (lf 12953313425) (lf 55531042021381) (lf 15638241481) (lf 3359091))) (node (node (node (lf 11074084997) (lf 98966650126366) (lf 11074084997) (lf 11074084997)) (lf 483375) (lf 15906480325) (lf 68726792364093)) (node (node (lf 10035389090457605750792) (lf 12214689846) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 7084346957107568115856) (lf 119311441764553) (lf 3227941)) (node (node (lf 7896026202252887867526) (lf 15772467302) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 7084401006900703232156) (lf 106993846205060452603936802) (lf 3375445)) (node (lf 1351717) (lf 47833655336967) (lf 68726792429613) (lf 3441021))) (node (node (node (lf 11208417415) (lf 12080021539) (lf 11208417415) (lf 11208417415)) (lf 7315365933) (lf 16040845519) (lf 3162371)) (node (node (lf 29139004497941) (lf 12885934144) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136010772) (lf 6376104027) (lf 3309867)) (node (lf 32437673631771) (lf 96114251527134608856825886) (lf 13208364209916567371846) (lf 3293533)) (node (lf 125905424130181) (lf 8486430125394151096454) (lf 13503584176538449985582) (lf 9664225296))) (node (node (node (lf 79791760533807327459983364) (lf 109962437656616) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3154436111) (lf 1712273) (lf 3457287)) (node (node (lf 7822230220957885309074) (lf 1032259) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 4094124083) (lf 14832853205) (lf 3522871)) (node (lf 12684861595) (lf 12953559217) (lf 66527500754985) (lf 3539301)) (node (lf 100617059377319) (lf 8560226109437932765320) (lf 1007667) (lf 100065759117336)))) (node (node (node (node (lf 106662426886276) (lf 10469531676) (lf 106662426886276) (lf 106662426886276)) (lf 10920940892388331929608) (lf 1679437) (lf 8389615707)) (node (node (lf 17043571204103) (lf 15772057652) (lf 17043571204103) (lf 17043571204103)) (lf 106114751783081) (lf 1540282755446358086) (lf 3375389)) (node (node (lf 118207768879251) (lf 126458199326806) (lf 118207768879251) (lf 118207768879251)) (lf 106115557187741) (lf 14967070879) (lf 3375433)) (node (lf 1286297) (lf 125907840344261) (lf 16712016041) (lf 3252619))) (node (node (node (lf 13221798021) (lf 13087522846) (lf 13221798021) (lf 13221798021)) (lf 1532077) (lf 1695823) (lf 8523833407)) (node (node (lf 1204243) (lf 12214845494) (lf 1204243) (lf 1204243)) (lf 3959873587) (lf 136903762043081) (lf 3162407)) (node (node (lf 1261021641035644936) (lf 16643981419) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738356244511) (lf 59930162520101) (lf 3490133)) (node (lf 55528894308389) (lf 56630687883271) (lf 15906676941) (lf 3506559))) (node (node (node (lf 13745036271623) (lf 14227767331) (lf 13745036271623) (lf 13745036271623)) (lf 15906250925) (lf 44535523123217) (lf 3252619)) (node (node (lf 46732801155093) (lf 14228676692) (lf 46732801155093) (lf 46732801155093)) (lf 1396149973036711974) (lf 104576584825608357357961242) (lf 3277107)) (node (lf 120407060603027) (lf 106115691372703) (lf 128108608413863) (lf 3318163)) (node (lf 1026919682631049348) (lf 57729259986953) (lf 16040960209) (lf 117657408552976))) (node (node (node (lf 110512261111941) (lf 126455112319016) (lf 110512261111941) (lf 110512261111941)) (lf 7449468943) (lf 6107619411) (lf 3326223)) (node (node (lf 17044108140563) (lf 125357748158536) (lf 17044108140563) (lf 17044108140563)) (lf 12819341499) (lf 14832803997) (lf 3350935)) (node (lf 34636696870935) (lf 581699) (lf 57731139051561) (lf 3506535)) (node (lf 127005875314855) (lf 647245) (lf 1666398938913718322) (lf 109961363914776)))) (node (node (node (node (lf 2483134469) (lf 125354795368476) (lf 2483134469) (lf 2483134469)) (lf 1044931881915957412) (lf 6241755205) (lf 114248139091603012690067514)) (node (node (lf 9961593105863934074886) (lf 105565330604086) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 106114751766697) (lf 119311441649815) (lf 3522845)) (node (node (lf 100615985488019) (lf 138552827412566) (lf 100615985488019) (lf 100615985488019)) (lf 106115557138605) (lf 1827037) (lf 3162443)) (node (lf 1253521) (lf 125907571875973) (lf 893035) (lf 3473785))) (node (node (node (lf 4764803079) (lf 125354929586206) (lf 4764803079) (lf 4764803079)) (lf 1417261) (lf 6375989319) (lf 69826438225983)) (node (node (lf 10134659219) (lf 116561118134336) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 16711885013) (lf 3326247)) (node (node (lf 153933305790472) (lf 1032299) (lf 153933305790472) (lf 153933305790472)) (lf 69823350956087) (lf 59930162274341) (lf 3473751)) (node (lf 88253503491431971867082756) (lf 118211393167559) (lf 15906480301) (lf 3342721))) (node (node (node (lf 13745036271621) (lf 16643981347) (lf 13745036271621) (lf 13745036271621)) (lf 15906218125) (lf 1712335) (lf 3326211)) (node (node (lf 46732801122309) (lf 15302418532) (lf 46732801122309) (lf 46732801122309)) (lf 105015642742935) (lf 68725718605909) (lf 3424565)) (node (lf 837756402579759250) (lf 860289795624386718) (lf 1071984270166769830) (lf 3228003)) (node (lf 30239321546759) (lf 12101532526851584983048) (lf 130857723298000) (lf 136349106503696))) (node (node (node (lf 7379382255801213173892) (lf 138549740404776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819226791) (lf 51132995510293) (lf 3178773)) (node (node (lf 30238650343447) (lf 136352864600136) (lf 30238650343447) (lf 30238650343447)) (lf 1548349) (lf 121510330736797) (lf 3506497)) (node (lf 10551960982613777367054) (lf 1630403) (lf 128108608659625) (lf 3178861)) (node (lf 819750800968704134) (lf 876635) (lf 2039989) (lf 126454038577176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 10201579544) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 1925325) (lf 1876149)) (node (node (lf 24740957921293) (lf 13087703092) (lf 24740957921293) (lf 24740957921293)) (lf 35737416622121) (lf 12544200348022960848916) (lf 3375385)) (node (node (lf 47830836371475) (lf 126458065109076) (lf 47830836371475) (lf 47830836371475)) (lf 68723839311925) (lf 52232909938719) (lf 3293509)) (node (lf 12953313437) (lf 46734143692805) (lf 136904835915945) (lf 3285391))) (node (node (node (lf 78582687194285503361908741) (lf 10470015004) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 385069) (lf 14027432133) (lf 8389501021)) (node (node (lf 44533509398541) (lf 117659958689846) (lf 44533509398541) (lf 44533509398541)) (lf 12953460905) (lf 118761685827734) (lf 3522847)) (node (node (lf 6715326495144419672198) (lf 136354743648356) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 139101174472861) (lf 1777873) (lf 3342667)) (node (lf 319523) (lf 56630151028807) (lf 1958123) (lf 3342715))) (node (node (node (lf 10134560903) (lf 138549069316126) (lf 10134560903) (lf 10134560903)) (lf 3020201997) (lf 14027448519) (lf 8389599297)) (node (node (lf 46730922074131) (lf 15772155968) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674136125460) (lf 16711884953) (lf 3162411)) (node (lf 972861642219094152) (lf 69823216672815) (lf 1062977070777794724) (lf 3178845)) (node (lf 125905692598437) (lf 127008023109831) (lf 69826438291503) (lf 98965710602256))) (node (node (node (lf 40133852274697) (lf 105564391079976) (lf 40133852274697) (lf 40133852274697)) (lf 3288719375) (lf 1712329) (lf 3514795)) (node (node (lf 117108525670533) (lf 16644595832) (lf 117108525670533) (lf 117108525670533)) (lf 104465886920854) (lf 68725718556701) (lf 3408183)) (node (lf 10478020865789331144716) (lf 106115691421873) (lf 57731273498697) (lf 3424613)) (node (lf 88858040197222780681601030) (lf 128106595147913) (lf 129757943038128) (lf 10200834072)))) (node (node (node (node (lf 1204359) (lf 98966515908636) (lf 1204359) (lf 1204359)) (lf 57727112224777) (lf 1794243) (lf 16712016089)) (node (node (lf 918828892453732493) (lf 125356405981236) (lf 918828892453732493) (lf 918828892453732493)) (lf 26941055115281) (lf 990910679573102740) (lf 3490073)) (node (node (lf 47832446984199) (lf 138552693194836) (lf 47832446984199) (lf 47832446984199)) (lf 68723570745373) (lf 69825364353055) (lf 3227975)) (node (lf 1302673) (lf 97926090784102505085681668) (lf 15638241449) (lf 3391859))) (node (node (node (lf 13221568645) (lf 100066161770526) (lf 13221568645) (lf 13221568645)) (lf 876603) (lf 15906611405) (lf 14020088513050138345532)) (node (node (lf 11879456905) (lf 15772074038) (lf 11879456905) (lf 11879456905)) (lf 3691421747) (lf 14564384969) (lf 3260709)) (node (node (lf 7896026205551489900678) (lf 136354877866086) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 9298010295745849426076) (lf 1876069) (lf 3391829)) (node (lf 29140078370853) (lf 56629748359175) (lf 13429720636300764741676) (lf 3539325))) (node (node (node (lf 13355901063) (lf 12214255651) (lf 13355901063) (lf 13355901063)) (lf 7315234829) (lf 16040714383) (lf 3187075)) (node (node (lf 46731190542357) (lf 13422362691) (lf 46731190542357) (lf 46731190542357)) (lf 103366241058964) (lf 8255152219) (lf 3326251)) (node (lf 50029859676187) (lf 96114251522628260181950494) (lf 13208364209916567371814) (lf 3342685)) (node (lf 810742502202318980) (lf 8486466157489704943750) (lf 16040911055) (lf 13087408144))) (node (node (node (lf 110512261111943) (lf 116559507521576) (lf 110512261111943) (lf 110512261111943)) (lf 7449468967) (lf 5839167571) (lf 3178761)) (node (node (lf 7822230220957683957892) (lf 1597566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8254890043) (lf 16980353243) (lf 3178813)) (node (lf 12684861581) (lf 106115624304816) (lf 57731273269289) (lf 3359079)) (node (lf 96218610196615) (lf 8560262138234951729288) (lf 811091) (lf 105563317338136)))) (node (node (node (node (lf 1089541) (lf 109961632350236) (lf 1089541) (lf 1089541)) (lf 10920940892388331913224) (lf 5436448837) (lf 8389615675)) (node (node (lf 25840603766799) (lf 136351522422836) (lf 25840603766799) (lf 25840603766799)) (lf 11879702697) (lf 1540282755446358038) (lf 3391773)) (node (node (lf 100615985504407) (lf 14362173526) (lf 100615985504407) (lf 100615985504407)) (lf 139101174472891) (lf 14967038159) (lf 3408201)) (node (lf 12953297041) (lf 112713432342661) (lf 15638012073) (lf 3375481))) (node (node (node (lf 7231862348606289805445) (lf 109961766567966) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532079) (lf 5436465223) (lf 8523735135)) (node (node (lf 1543675923) (lf 12885450816) (lf 1543675923) (lf 1543675923)) (lf 3691405331) (lf 119311441666201) (lf 3211559)) (node (node (lf 1261021641035644936) (lf 16644923512) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 69823350956091) (lf 55531981545509) (lf 3539285)) (node (lf 55528088969221) (lf 98530627489893313900199942) (lf 15906676909) (lf 3539327))) (node (node (node (lf 22541666164743) (lf 14362001443) (lf 22541666164743) (lf 22541666164743)) (lf 11611185293) (lf 1513254010252525584) (lf 3260675)) (node (node (lf 29139004465157) (lf 14362001475) (lf 29139004465157) (lf 29139004465157)) (lf 1396149973036711958) (lf 14967070875) (lf 3309875)) (node (lf 120409073885339) (lf 105015911309471) (lf 131407143297191) (lf 3342687)) (node (lf 1368103) (lf 57729259970569) (lf 16040960177) (lf 125353990062096))) (node (node (node (lf 110512261177481) (lf 11275165736) (lf 110512261177481) (lf 110512261177481)) (lf 91277957943850287122137102) (lf 5839151123) (lf 3457297)) (node (node (lf 30238247673875) (lf 126457259802696) (lf 30238247673875) (lf 30238247673875)) (lf 12685107355) (lf 16980353229) (lf 3375425)) (node (lf 34636696870927) (lf 680003) (lf 66527500509225) (lf 3539303)) (node (lf 127004935774343) (lf 745549) (lf 2072825) (lf 116558433779736)))) (node (node (node (node (lf 4630618117) (lf 126454307012636) (lf 4630618117) (lf 4630618117)) (lf 8560081976655523119240) (lf 7315497029) (lf 2072701)) (node (node (lf 9961593105864873598982) (lf 12214362166) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 11879686313) (lf 122609976533143) (lf 3359007)) (node (node (lf 118209782145171) (lf 14362329174) (lf 118209782145171) (lf 118209782145171)) (lf 106115557138589) (lf 1827033) (lf 3195211)) (node (lf 1581209) (lf 8412670172896167502018) (lf 909419) (lf 3506553))) (node (node (node (lf 2617434119) (lf 126454441230366) (lf 2617434119) (lf 2617434119)) (lf 3288703013) (lf 7449731143) (lf 14093884496544365527102)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 33538661834773) (lf 14564368537) (lf 3375401)) (node (node (lf 153933305774088) (lf 1925246) (lf 153933305774088) (lf 153933305774088)) (lf 69823350956079) (lf 13134568226422340206660) (lf 3490135)) (node (lf 88255274378863047984037892) (lf 127007486189767) (lf 139104127393965) (lf 83572547584016))) (node (node (node (lf 40133315338245) (lf 16912449571) (lf 40133315338245) (lf 40133315338245)) (lf 8707709976289488437388) (lf 14027432137) (lf 3350935)) (node (node (lf 83418980732527781374738436) (lf 15435874371) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 104465886920854) (lf 51133398294557) (lf 3473717)) (node (lf 981871590655615122) (lf 1581121) (lf 127558852591782) (lf 3309923)) (node (lf 56628540153895) (lf 12101532530700077023240) (lf 130857723297968) (lf 138548129792016))) (node (node (node (lf 7379454317793767399558) (lf 11275321384) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 16040452263) (lf 1531274456545771588) (lf 3211543)) (node (node (lf 47830836387863) (lf 138551887888456) (lf 47830836387863) (lf 47830836387863)) (lf 35738222026805) (lf 139103053652125) (lf 3522881)) (node (lf 86441664369572064459407374) (lf 1613893) (lf 16712016103) (lf 3309933)) (node (lf 1035923583082487942) (lf 12175328519692063703106) (lf 2072805) (lf 10201423896))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x125230ec5a30c39 0x11bc24b49478756 0x252e3d587649293 0x1a1c33587390935) (w 0xb1a4a7c13d129b 0x254e157895181aa 0x1b924aac7b30e71 0x256634389578f66)) (q (w 0x256e157813905ae 0x1eac3d4495d81aa 0x257e08281388f53 0x125c4b0c9550d0d) (w 0x25962f9849692c7 0x259e08682af05ad 0x1ec24b4c46f0905 0x43424c47b18f66))) (q (q (w 0x145c1de84a292d7 0x25be06682c692db 0x25c62fe86031281 0x232c4b9c191108d) (w 0x25de295854c92eb 0x25e626384c511f9 0x25e440184c30fe9 0x1a5e3d5869692f3)) (q (w 0x25ee39c87b30e59 0x2322240c4950902 0x25fe422897d8322 0x1be2240c46f0901) (w 0x119c29449818f56 0x26164bd84849307 0x17d24c3c46f092a 0x1b723c6c66b0f1a)))) (q (q (q (w 0x1e2c39e46dd8f36 0x255c36c49898ee6 0x18424c6c2d51317 0x1eac397498f8b32) (w 0x22ec2c888c09323 0x260436d459190ce 0xf04253498186ca 0x1cc63cd87309327)) (q (w 0x26560b584870d32 0x24024cbc4c51175 0x19fc0884999898a 0x266e4ab86f68cff) (w 0xd9437d86dd0599 0x26762c986108df7 0xb524cfc29d0475 0x123a138c27104da))) (q (q (w 0x1b9416a49a18726 0x268e15782c88dcb 0x17f44d2c5f71131 0x26a62d98630934f) (w 0x1a6a32dc65b0d09 0x180448646678cce 0x222a34dc5f70d0b 0x1c924d5c6030c02)) (q (w 0x8c41ff86cd0eaa 0x180c2fb8896935b 0x26c60f982e4935f 0x1b3e118865f0d9d) (w 0x2636157898d1345 0x1a024d9c5f10a85 0x109c1f846818f2a 0x1eac36d43ef87de))))) (q (q (q (q (w 0x239e4738014936b 0x13fc4dbc5b90c61 0x1cd43ac86e09373 0x12144dec2c91377) (w 0x1da43c58732937f 0x270e2a184851383 0x121a4e2c1ed05bd 0x1cd24e3c2cb0be6)) (q (w 0x67c44149c98eb2 0x27360cf88bc9397 0x18c24e7c19f117d 0x26443cc49d18b52) (w 0x1dba4eac48513a7 0x27663b189d78f66 0x276e370866702cd 0x12124eec4f70a51))) (q (q (w 0x1b3411849df8be6 0x278622585d28d9b 0x13624f1c1f505c9 0x70c112415582aa) (w 0xa7c2f3429d853a 0x198c37349e58b76 0x268c15786db05ae 0x20d641a801493cf)) (q (w 0x27a608c81130029 0x27ae2cb82a70445 0x27a647789e91169 0x1eb236ec6dd0f59) (w 0x1eac36049ed8f36 0xb1a4f8c6db13df 0x1a43df49f38be6 0x27de3ca865293eb)))) (q (q (q (w 0x1c824fcc0070d96 0x27de1ff800713ee 0x1c824fdc2af0589 0x1eac38b49fd8f2a) (w 0xabc16a49ff8e5e 0xc6c195823a9403 0x280e0da85428657 0x14fa32ec65f0cb9)) (q (w 0x1d9423f865f8bde 0x1cfa331c6630e5e 0x1d96375873f8eb2 0x28160da85750a85) (w 0x281e46083851175 0x1772504c46f0929 0x126a12ac5e504aa 0x9542e04a0b8eca))) (q (q (w 0x1d9416c42558bba 0x1c6e3ac871a941b 0x11fa348c6690d21 0x33c4074a0f870a) (w 0x1cc639887ac9423 0x194e32a8653000d 0x4fa32ac66b0dc9 0x27bc397466b8d12)) (q (w 0x9f413c836e8dcb 0x1eb62f984828e5f 0x114c2ee49ef8592 0x1ac2ba83dc9427) (w 0x22241c2888e942b 0x22a41c288a2942f 0x1b1633486c49433 0x8ea376c6690dd9)))))) (q (q (q (q (q (w 0x3544d14a1b83e2 0x19a633486e2943b 0x8c2371c9f90461 0x7d445146cb8d96) (w 0x1ac1ee49f990da 0x1c8639083fe943f 0x1a22189c3130475 0x1c5a36dc6db0f56)) (q (w 0x33c40b4a219296 0x28964a586c09447 0x2572513c0d50591 0x1c62514c0fd0692) (w 0x28ae34687198f16 0x4fa508c0d51421 0x27fc2424a2b9456 0x1ac03387c4945b))) (q (q (w 0x28c607e82da945f 0x1a519c9910d11 0x28c2326c64f0c9a 0x6d4494464f8692) (w 0x1b0a51ac5f9134e 0x28de34686c38f16 0x257c51cc9610931 0x126251dc46f020a)) (q (w 0x19a45134a0d941a 0x28fe5198138947b 0x28cc2414a418906 0x6940d48a269487) (w 0x291e080813c948b 0xb6a345c79b0d15 0x11bc520479b8676 0x292e07f882e9493)))) (q (q (q (w 0xb62526c6db0591 0x34409f4a4f855e 0x6d42ba821294a3 0x22740fa886694a7) (w 0x1c563d9871494ab 0x184252bc7b30d7d 0xc344094a598972 0xc4e18e831294b7)) (q (w 0xb1a52ec4c70c21 0xdfc2474a5f9316 0x298e362821094c3 0x1502532c7b30ec5) (w 0x177a533c2c90be2 0x852214c5e50852 0x143424d4a6980d6 0x33c4084a6b8756))) (q (q (w 0x29be273896894db 0x258409b4a71819e 0x29d6273848294e7 0x29de0a6814f1359) (w 0x29e6257846707d5 0xd6e119823506b5 0x29ee00580090251 0x1d9a4ffc9ff07c1)) (q (w 0x145c250476793da 0x29f628984a093db 0x239a53fc11f094d 0x154c2f34a81823e) (w 0x147c25345538bc6 0x14344a14a838952 0x25244bd8482950b 0x1ac03287d0950f))))) (q (q (q (q (w 0x1ecc39684828fa3 0x2524508873909ce 0x203c2fd888b08de 0xc54191823a9513) (w 0xc8e5218136862b 0xb92521ca070909 0xf72545c04f00a2 0x171c4d64a219442)) (q (w 0x119c1f94a8d8b8a 0x2a46261899c951f 0x7fa549c57f0c21 0x75c2a74a9584fa) (w 0xb8c5458a94952f 0x2a5608d84a705ca 0x36c18684e7138d 0x2a660a784d4938f))) (q (q (w 0x121c398c7310c5d 0x18bc3b385409537 0x23ea54ec5ad0362 0x1d643b54a9f8b26) (w 0x27064e0853e9543 0x1a52551c14f02d1 0x2a640b487430f66 0x1dca34ac475029e)) (q (w 0xc3c54e47438f16 0x295e52b876e8ee7 0x52c04a80970dc5 0x2a660bc817d029a) (w 0x24744a2850d108d 0x1ccc36f89c6953b 0x129c2aa82e4938f 0x3cc17245558236)))) (q (q (q (w 0x1e2c3b44aa583ae 0x2aa62638a92954f 0x75c555c3a30abd 0x17c437082ca955b) (w 0x1da439a8a050eb2 0x139c06d878b08fe 0x1cd60da8385138e 0xb3a3b4c4ab0949)) (q (w 0xfc2557c02b005a 0x19044874ab180f6 0x150c53287389567 0x14ac1d583850932) (w 0x2996025855e8e73 0x163455ac4670bc9 0x2462188090956f 0x29da32ec65d000d))) (q (q (w 0x2ae60b4816b010e 0x26404b8a77061e 0x1a64351817d02f2 0xc3e32088b4812f) (w 0xb8234cc1fb05c9 0x9f417246a384fe 0x11742f24abb85c6 0x2afe295854e957b)) (q (w 0x154237fc7010dfd 0x2b0e1d58ac18a56 0x4aa550caa10d1d 0xf72095c12f001e) (w 0x1212097c76f0e2a 0xc5c11d471587a6 0x36c53a476f864a 0x8cc11b832e94eb))))))) (q (q (q (q (q (q (w 0x2a1e2378a86865f 0x1a9a562c37f07d1 0x27f438246a78e02 0x24a24fec39107fe) (w 0x174a563c8ff070a 0xdf41e745d38b4e 0xf361be83cc879f 0xe7a1e5c37d0795)) (q (w 0xdec1d0439f86f6 0x25b6257896c8743 0x27822e0c5a50b81 0x17dc51a49e18b4e) (w 0x16c62ce85b0946b 0x79a2d7c59d0b5d 0x69c0f541e7834e 0x7a60d381e883d7))) (q (q (w 0xe4215dc1a90575 0xdd41db439186e6 0xeee1ba83ba876f 0x6f21dcc3750771) (w 0x167c2e641bd834a 0xe3e1b9838e8b9b 0x172a2e4c59f0b91 0x168429645cb8b3e)) (q (w 0x6fe0d281be8a5b 0x2b0a0e0c1a50381 0x3fc5354ac38ace 0x1e6e086879a94d7) (w 0x2a3234ac5070d29 0x17f45444a8d8b3e 0x196632c80069513 0x1a328c651000d)))) (q (q (q (w 0x198401340078cae 0x9e33280268caf 0x2ea022c66d0089 0x1b1c11840bb8cf6) (w 0x8c636482308cc3 0xaea13bc6d104ed 0x1b5c15d46658daa 0x19b638e83fe8577)) (q (w 0xffa33dc71f07fd 0x1c941ff46c78e46 0xffe39383fe8d93 0x1352222c7290889) (w 0x1d7429644d58e8a 0x1b563b0852c8da3 0x14b236bc75f0a59 0x1e3c2fa452d8eb6))) (q (q (w 0x1c7e3c985f48e3b 0x18722fac7910be9 0x1ecc34f461d8f4e 0x195e3d586568d3f) (w 0x1c7226ac7ab09a9 0x1e2c33b471d8f56 0x9e3c580268cef 0x1a3a022c78b0089)) (q (w 0x1d64352468f8eb2 0x1a76380869c8d4b 0x2ea33cc7010cf1 0x1c0413b40bb8e02) (w 0x1ad63d186b484ef 0x1d42380c7a30e15 0x1e8c330470b8f46 0x19b63d1866c8cc3))))) (q (q (q (q (w 0x1aaa296c7a30a59 0x1e943a446ab8f4a 0x19463d286508e47 0x19ea118c7a50461) (w 0x1e54356467b8f4a 0x1ae63ca86b88d5b 0x1c3a382c7950e09 0x1e54368470f8f2a)) (q (w 0x1abe3c386ae8da3 0x1b1a003c787000d 0x1d5438346c78f0e 0x1c463aa87108e0f) (w 0x1962392c7550e99 0x1d5436446598eaa 0x19d637a86748d93 0x1af2359c6f50d65))) (q (q (w 0x102400a46bd8dea 0xdee1bd80148813 0x5237ac8e30029 0xdf400a437186e2) (w 0x100e201801486fb 0x52207c40f0029 0x237400a472790d6 0x1d1646880148e53)) (q (w 0x523a4c8d50029 0x23ac00a474d9172 0x1d5647780148ea3 0x523acc8d90029) (w 0x238400a475b9142 0x1d7e3f980148ebb 0x523b0c8870029 0x4c20940158f9e)))) (q (q (q (w 0x3600684128027 0x1b52008c0110825 0x6ac36b44138356 0x14b60d5852c8dab) (w 0x269a368c1ab0da1 0xc3439a46d79512 0x1ce62b387388e6b 0xd923c3c1b514cd)) (q (w 0x1e2e19d89671336 0x1e3e0da89b30589 0x1e4618283071049 0x1e4e2bb857311e9) (w 0x1e5615982b10dc5 0x1e8e16682c70366 0x119c2c6839907e5 0x26d44a5878e8f4b))) (q (q (w 0x4400988e68f1f 0xfca3d3c937001a 0xe762c68467073a 0x1eae19d810d05ad) (w 0xb5a3d9c1f50abd 0xd244b347cf8dda 0x21ae4ea860c8fe7 0x221e233859707e1)) (q (w 0x1674121841f1359 0x194a450c5410a86 0x125c24d8477075a 0x142c28386c89173) (w 0x24ac1c2890091a3 0xd0419d88b491ab 0x24042b8892a91b3 0x20f42b8883691bb)))))) (q (q (q (q (q (w 0x22a42b888a291c3 0x24142b888f091c7 0x191c322894491d7 0x266e22e852891df) (w 0x26ce4448571111d 0x2756494857111fd 0x299e1c680851329 0xe3a3c5c3050f15)) (q (w 0x11c44fb4a898e06 0x33c2444ac988e6 0x28ae51583e09597 0x4fc566ca330911) (w 0x26444ef82c6959f 0x7843714ad1936a 0x75c1084ad383b6 0x2b5e07b865295ab))) (q (q (w 0x84256cc1df157d 0xb5a56dc1a7034a 0xd541714add856e 0x22c4422812315bf) (w 0x2b8e361879c95c3 0x2122572c4db13a1 0x4e2573c8b506aa 0xb5a574c0c701ea)) (q (w 0x26444ab84830be6 0x3f409c86890d0e 0x1f2c0c2881295d7 0x2bb60ef8550830b) (w 0x3400880130e99 0x1ac1c283e095df 0x2bce0ee82d895e3 0x24fc00680110ea9)))) (q (q (q (w 0x6ac2a0885895eb 0x40456b4af7834a 0x65c0c387c295af 0x2be60928754832f) (w 0x1ac257dc0fd05ad 0x2a0257ec1c10cb2 0xdcc23f4a81824a 0x1df42d84aff86ee)) (q (w 0x90c580c59d0cda 0xa4c33086d29607 0x1b4e1e084a08527 0x1502582c2430b61) (w 0x47c3a84b078b42 0x6941094b09824a 0x1042a84b0b834e 0x9a41318abe961b))) (q (q (w 0x184069813e84d3 0x1504553879c961f 0x2b22588c52b0c1a 0x2bfc24184890716) (w 0x2c56221854c9627 0x2c5e190831f1049 0x2c3258cc6031289 0x180c4744b0d807e)) (q (w 0x2c7634887a09637 0x14fa58fc60d027a 0x180c4654b218a56 0x2c9630189389647) (w 0x1512593c4231601 0x13aa594c41d0846 0x194c3a580c7018a 0xb3a062c7210d8e))))) (q (q (q (q (w 0x108c29f44eb962e 0x2cae57382e2962f 0xf7a596c52b1619 0x16745834b2f80d6) (w 0x2cc601a837a960f 0xb9a599c06b027d 0x15c5234b3583f2 0x860108212948f)) (q (w 0x3400980110e51 0x2ce63478138966f 0x28de09f8a37042d 0x12a259dc2990475) (w 0x2bba59ec2e700a2 0x106c3314aef918e 0x1e74306441b882e 0x16742d0853e8f3b))) (q (q (w 0x2d0607e82d8967f 0xdf25a1c1d705cd 0x1dfc2d74b458026 0x1c3c3904b478d92) (w 0xa1c14686cc9693 0x17440fc855a9697 0x34008875883f3 0xdba5a6c9190026)) (q (w 0x4942534b4f86a6 0x75c1094b518786 0x11c423f4b5385ce 0x150c512821296ab) (w 0x84a5abc52b03be 0x75c2af4b5983be 0x2b6421f855096b7 0x2d760ef852b0ad2)))) (q (q (q (w 0x193a5afc7710aa1 0x2d8607e813d12b2 0x16045b1c3c107e1 0x116c23087a696cb) (w 0x2a86550813e96cf 0x12125b4c6ed0eed 0x195435f4b6b9322 0x2c2c51285428cab)) (q (w 0x2bd2512c1a50356 0x4d257ac93f0026 0x1a2c09a4b0b8d1e 0x2dbe0678aea96db) (w 0x209a59dc2a11675 0x252c29f4b71863e 0x2dd615587da96e7 0x2d161de83c31689))) (q (q (w 0x7f25bbc39707e5 0x2de62af855904fe 0x2dee1f8802f07d1 0xfaa5bec3a107d1) (w 0x118c1f54b7f808e 0x128a038c071072e 0x2d32231c3c3024a 0x3f441d4b81886a)) (q (w 0xe0c2d5853e9707 0x2e1e02183b6970b 0x2e2619c81e305a9 0x10ee21d84370a99) (w 0x6f25c5c6890271 0x3cc16f41bd8492 0x17a42f78a9a971b 0x2e3e4e484869537)))))))) (q (q (q (q (q (q (q (w 0x18bc29f85eb0ed6 0xe141ee4b919536 0x29960248a649727 0x51a5cac5b50bcd) (w 0x1292024c2e50092 0x16ec3184b978236 0x9fc2ab81fe9733 0x46c2534b9b80a2)) (q (w 0x129422483cc973b 0x162c3084b9f894e 0x2e8e08689489743 0x2e9632687030721) (w 0x1a8a5d3c9551291 0x48439346a38502 0x114c2f14ba9823a 0xe145654bab8b52))) (q (q (w 0x2eb602681fe9597 0x19725d7c2491601 0xffc45c80f90206 0x26242a64bb18e42) (w 0x1ab43904bb38936 0x2ede4c48550976b 0x9e616f827903fd 0x121216fc4670bcd)) (q (w 0x11642944bb99382 0x13442414bbb8a2e 0x6a416a44d1899a 0x41424c4bbd834e) (w 0x4f403387cc977f 0x255c3cb47cd8332 0x2f0e15782c69783 0x23b259ccb390dc1)))) (q (q (q (w 0x23a40cf88b70c86 0xf325e3c5f7178b 0x4e25e4c5990b0e 0xdd45df4bcb819a) (w 0x139c57f4bcd86ee 0x2f3e4dd82c695ff 0x23a45e8c64111d9 0x2c6e5e88b1a97a7)) (q (w 0x25545e8c7970c19 0x119c257852897ab 0x2f665df88d697af 0x39e073839b091d) (w 0x2f6e45b864511d9 0x25aa1cec0730739 0x15624b5c37706ea 0x15cc2a14bdd877e))) (q (q (w 0x2f860e582ce97bf 0x236a5f1c0db058d 0x67c5ed4be58c0e 0xdcc0da8bde97cf) (w 0x1e643064bdf86f2 0x18c25f5c94b17d3 0xdd45764bed864e 0x18045e94aed86f2)) (q (w 0xf042338b7a97a7 0x2df65bd8b7c97df 0xb7c23384af0b72 0x237c15383c117e3) (w 0x15c42b288e9119e 0x188c46b88690ac6 0x254c5e68bdf0c1a 0x25543c68aa70f32))))) (q (q (q (q (w 0x1cb439989910cd2 0x234c06a84850e6e 0xdcc1bb88db17a6 0xabc5f387f106f2) (w 0x221658d8885113e 0x23b432085ff11d1 0x1f3c3a04885910a 0x22164428bda8f9f)) (q (w 0x1db2531ca630ed9 0x17dc4724b1b8cd2 0x11242534bcd910a 0x1b641634bd3894a) (w 0xabc57d4bdb8f1a 0x2fce38c83dc97bf 0x1c725e2cbcd1789 0x1f3440a4bf5855e))) (q (q (w 0x1cec348899114e2 0x234c0828bbf0e82 0xdd425884bd11ae 0x1ac09747cd86ee) (w 0x165446f886915da 0x233c3e686111526 0x4be1b983751522 0x23923e6c4b117b1)) (q (w 0x2f143f88885025e 0x4be5e688e9113e 0x1f361bb83750f99 0x2052467c34917bd) (w 0x12f44698aff0336 0x190c45b85630c22 0x184246fc73b1322 0x4bc46f87cd0ac6)))) (q (q (q (w 0x2f143f88bcd11d2 0x23b444f888511ca 0x128402784a4825f 0x221635286ea8f9b) (w 0x129a44fc4b10c21 0x129a46fc04d096a 0x3542424aed809a 0x4f257fc37306ee)) (q (w 0xc341634bc580ce 0x2f662bb860c979b 0x22160bc888505ad 0x26a25e6c2af1799) (w 0x62c4194bdf8642 0xdd45df896b0fe2 0x15cc306483386ee 0x2fde28984d892d7))) (q (q (w 0x4fa4e9c9d30c19 0x2fee5b28bf980a6 0x18425fecbcf0909 0xcf416b4bff8b2a) (w 0x300e18382c49803 0xf045bc88df0abd 0x12d44ce48df8b0a 0x301619489a896f3)) (q (w 0x25ba603c1ad0449 0x80c2cd4c09855e 0x30361e684a09817 0x122607c1f50441) (w 0x2f5424c40498232 0x1c7208cc37706ea 0x2f9c4724c118582 0x16143084bc7978e)))))) (q (q (q (q (q (w 0x95e12b81ce8b0b 0xe8240ac31f1029 0x2f9e1f48b7b085a 0xb62609c0d512bd) (w 0x4c3a44c1592ca 0x305e4858011001a 0xb6419980b70dc5 0x267a60cc2d51712)) (q (w 0xa5c2ef499f852a 0x306e318832b0ba2 0xfcc225804b079d 0x81c1ee43f387d2) (w 0x26b260ecac30756 0x204a60fc345068e 0x9bc0f34c218652 0x1972137c54d0aa2))) (q (q (w 0x1d7a611c0cb01ba 0x200400680110026 0x2fde2778bf6984b 0x309e22c845f0021) (w 0x414614c96505ad 0x86a615c95512ae 0xb1a014c0310052 0x15f43d947958f2a)) (q (w 0x43c57981be985b 0x1b3436586590d5a 0xb6402184988d5b 0x1e843cb86ed12aa) (w 0x10dc1dc4c2f821e 0x6940d48c029863 0x30ce58e860c9807 0x11bc39c4c358272)))) (q (q (q (w 0x2b0c4c4849a8e73 0x155454a49898756 0x26c609289b08aab 0x17f461bc64110b9) (w 0x30ee1c285429873 0x30d261ec1ab034a 0x30e44304c3f819e 0x30e4301885e9873)) (q (w 0x1e76361879c9873 0x2182620c64510c1 0x2c7409f4c438c82 0xf04560885a963b) (w 0x120a622c1a70746 0x310c42e4c4793a6 0x2f464ab8bd09887 0xf2a624c1c30439))) (q (q (w 0x2132625c55b0896 0x310a601cc391806 0x1842626c8550bf6 0x7141124c4f897a) (w 0x314e16c884e98a3 0x30f262ac5fb10a9 0x216442d8ac313b2 0x164c2c5857f10a6)) (q (w 0x313452e8563034e 0x18842414c439886 0x1b64370878d1392 0x310c3f380d5148a) (w 0x6ac0d48c4d08de 0x20a2621cc39109a 0x252442880ff0322 0x255443086330c8a))))) (q (q (q (q (w 0x11bc0d581a90f1a 0x31362ff88589053 0x15cc6264c5790be 0x21440c9880a989b) (w 0xb14164836301b6 0x1e84362866915b6 0x217c0d28c4d0c1a 0x30e442681a91886)) (q (w 0x2bda626c8290fce 0x202c2ff84fb13a2 0xb1416482fd01b6 0x1e843cc86691296) (w 0x217c0d281a90c1a 0x2bde61c884d1886 0x214c03c84c5151d 0x12141bf8c570ae2))) (q (q (w 0x6544054c578ac6 0x2bdc62b8c5981b6 0x21346218c4d1096 0x20a43f3846f1872) (w 0x2bde17e89d09053 0x2142414c82910b9 0x36c4058c410326 0x1b6452282c90fce)) (q (w 0x21340d281a91052 0x1f9a414c85d1872 0x6a452282c918b2 0x310661c884d034a) (w 0x3102626c2fd06dd 0x20a641487370cd2 0xb1419882851899 0x1b143348bbd15b6)))) (q (q (q (w 0x21340d281a90dda 0x17dc42f4adb9872 0x2152414c8291886 0x217c4148bbd8c02) (w 0x30c53048299886 0x31064da8be894c3 0x215a621c6190e39 0x300a626c829113e)) (q (w 0x164c4298c3d1636 0x21642fd88550ac6 0x31342fb885f0bf2 0x31362ba8c3c9807) (w 0x215c62bc595113d 0x1ac5124c5b9052 0x1f9c42983850aea 0x17e425c84b510b2))) (q (q (w 0x212c41488570c22 0x29144264a2598b6 0x12e454a4c5d9872 0x2b6c4278c5d0fce) (w 0x214c626876d0cd2 0x162c2c9857f10b2 0x20a442b8a250ac6 0x316c4258c0310a2)) (q (w 0x3164164484b98aa 0x30e442681a50352 0x30f2427c60110aa 0x2896425885d0ae2) (w 0x264c079811b18a5 0x20a442b81a9034e 0x150c6228ac4834f 0x119c0d3885b0aca))))))) (q (q (q (q (q (q (w 0x20a442b81ab034a 0x2894429884b10ba 0x1b7c4ab89d7154e 0x17fc42c884f0db2) (w 0x215c259860110aa 0x29145de41a79052 0x21420d5cc39109a 0x212c42e86450336)) (q (w 0x11942f3485190c2 0x119c5fd48558b72 0x1594429885b095e 0x215c2ff88590ae2) (w 0x1834370868f1052 0x6a416489b50f32 0x214440580cd034a 0x30e442681a70fce))) (q (q (w 0x213a0d2c84b10ba 0x217430687a10cd2 0x69e0d285631096 0x31040d381ab0fcd) (w 0x6942b1884b10ba 0x69e19389b8834b 0x30da0d2c1a510bd 0x69643081a51096)) (q (w 0x1b520d4cbc70fe1 0xde436841ab86f2 0x104e1bc84128da3 0x6a2296c3790a59) (w 0x12ec3d246d595fe 0x1f9e2b28ac08f4b 0x2cb23f8c565157d 0x13141ce480b8aca)))) (q (q (q (w 0x20a62b28b10873b 0x2bc2425c4af1775 0x364533484d8aea 0x21462b48b56909f) (w 0x202429c5831835 0x3c203fc07f0012 0x2b62040c0ed0016 0x106420d40ed8ad2)) (q (w 0x15b42b9892081e3 0x215e05e84a68837 0x301242cc52b1405 0x27d43fa485b89f6) (w 0x2fac42c47d18fa2 0x3044242485d8aca 0x1834568879890bf 0x2dc58686e290c3))) (q (q (w 0xb24162826505d6 0x19a450082d90422 0x77c15786ed0d8a 0x90416246e3834a) (w 0x1b1433486e30422 0x842371c1df055e 0x15a413482730caa 0x196232ac0ed03be)) (q (w 0xb640118b0d016e 0x252c4ab82c90a86 0xabc36086bf136a 0x6d429582d1025e) (w 0x8e0d281df0ad2 0x19a437180190591 0x2de168812f055e 0xe3c30a84730e3d))))) (q (q (q (q (w 0xf4c20f8b050cb2 0x150c2a088a10036 0x84401e80b70eda 0x1c1c3be80230426) (w 0xb4409786cd0cc2 0x77c2b4855116ba 0x6d415786550a56 0x8e0d280ed0b3e)) (q (w 0x11e630d84790e3d 0x185c1c78ac90e3d 0x107c3908b010e0a 0x11c4544438f834a) (w 0x186c23c871f0c9a 0x107c1218023071e 0x1db42a1854107a6 0x2d74168812f016e))) (q (q (w 0xf410880ed0b3e 0x77c2b485510426 0x2e9205bc1a50a56 0xa8c2f3438f834a) (w 0x26ec16644798b76 0x1b8e27d88128cab 0x1c645538c1d0a85 0x283c396873313ae)) (q (w 0x18c2382c52b08de 0x255460a4707885a 0x3e424c49f592ae 0x2eaa501c3ab08ee) (w 0x2c6c2a14a25850a 0x25844a44a458592 0xbb416a4a678272 0xeac2a642d585d6)))) (q (q (q (w 0x4ea544c52b05d7 0x249459b4a95820a 0x119c25d85289583 0x2b6607c8496958b) (w 0x3ba56dc57310fd 0x27da077c00f0012 0x252424a80f90762 0x1d4c28849f7834a)) (q (w 0xeac24c4af18cf6 0xffc26e847e95ff 0x69432e838f1623 0x42415b82d89637) (w 0x2cb611f81c0856f 0x34c06a80c715f9 0x854109813b047e 0x1e5a11fc1a500d6))) (q (q (w 0x25ae082896b13ea 0x2bd257ecbd51291 0x4c00a4b378c82 0x563ed8011001a) (w 0x19a45abc94b0f0d 0x35430687a10f32 0x13402884a296bb 0x11c02584a2974b)) (q (w 0x2eae1e08a7c8947 0x2ef61a4810d05b5 0x2f1e07f8507092d 0x19745eac7130771) (w 0x4f409c803d01a6 0x25545df81a515d2 0x18343d087970d22 0x26b25f5c0ff08de)))))) (q (q (q (q (q (w 0x2fee0d285050a12 0x4f24a8c2b112a1 0x69454c4c0381fe 0x29de0d28a769533) (w 0x2ae204bc1a5012d 0x6945464ab9834a 0x1e8e0d287a2951b 0x2282569c1a515a5)) (q (w 0x69432648a1834a 0x1e0d280068c9b 0x2b22328c1a50ca1 0x69432e4ac9834a) (w 0x194e0d286528cbb 0x1b3232cc1a50cb1 0x69436746cd834a 0x1b2e0d286ca8d9f))) (q (q (w 0x8c2330c1a50cc1 0x69445c4231834a 0x2c4e0d28b129173 0x2d2a4d6c1a51359) (w 0x6941494b4b834a 0x3160d280c48527 0x2ec256bc1a515ad 0x69460c4bb1834a)) (q (w 0x30460d28c1e980b 0x308a3cac1a50f29 0x6943564c15834a 0x1ab622985e6834b) (w 0x306632c86bb03d1 0x306e45485651155 0x15f60fa857d0ab5 0x16c260ec5d30bc1)))) (q (q (q (w 0x14ac42c8541083e 0x9442f04c1f836a 0x193433745e184b2 0x308e2fc89288cdf) (w 0x79e36586b903cd 0x177261bc10514cd 0xffa61cc5b908c2 0x14d454d4c3d8cba)) (q (w 0x19a43c68a9b8596 0x121e24387370e5a 0x129254dc5f11535 0x16cc2f34c45823e) (w 0x2014629c467189b 0x10ac3834c558c82 0x31660da82c88e0f 0x316e111802d0439))) (q (q (w 0x20dc4808a2911e1 0x206262ec8a31112 0x318606a8c5f819a 0x1252510ca210a7d) (w 0x104a631c509074a 0x31961d583ad182a 0x299a33fc6510cfd 0x8dc1964c6781fe)) (q (w 0xf242af42378466 0x9740474c6983ee 0x2f8e1828be298d7 0x123a636c3811879) (w 0x3961cd80e50982 0xe6c247802b07d5 0xabc08282d68983 0x143407f849698df))))) (q (q (q (q (w 0x31ce153887898e3 0x1e64334899113dd 0x6d430689ef8f42 0x31de320893a98eb) (w 0x119c2ee4c79927e 0x31ca63dc5a50b4e 0x6d410b4c738aee 0x156c028855898fb)) (q (w 0x180c63c4c7f8b4e 0x8640fe4c81926e 0x1c8438783b883fb 0x320e08d82e48e1f) (w 0x32163068ae30429 0x31de485860118ed 0x28c2643c1df1401 0x1945ba4a3183be))) (q (q (w 0x35409d4b75842a 0x24dc2ff8c789913 0x25aa63cc9250bf2 0x934011496b83be) (w 0xabc64382c5068a 0x1afc4eb8957136a 0x6d4360894b0a82 0xb8a011c5690a56)) (q (w 0x15025d6c2e1175a 0x180c49d4a6394c6 0x3202646c6411917 0x1a3c5e54c818bfa) (w 0x2eb2648c6e1191f 0x324e2a4836b0472 0x77c64ac0230421 0x22540da8c93115e)))) (q (q (q (w 0x31e42b482851902 0x31e6153893f10f2 0x324e63c85851259 0x325e10a81d705c1) (w 0x326663c857f1259 0x156463f889f0795 0x24b420685a71932 0x130c6494c7f98f2)) (q (w 0xe8c2ae4c7f98fe 0x4144fa4c9383ae 0x19c15287da93eb 0x31cc59783df10f2) (w 0x24b264ccc7f126e 0x326e2d38c790ab2 0x1e7c38d8a131931 0x31cc2d385a50c1a))) (q (q (w 0xe8c63f893711f6 0x10446128c7b1936 0x21e264cc407081a 0xa140eb821916ea) (w 0x19745ea42198ac6 0x1b1410c856096eb 0x31e4496860d0f42 0x24dc64c85630b4e)) (q (w 0x10342088c2518fe 0x41409e4219880e 0xe1448584ab1232 0x21e45608067142a) (w 0xaac153857b002a 0x24b4208840d080e 0xe8c1f288fb18f2 0x1c6c3d086910432))))))))) (q (q (q (q (q (q (q (q (w 0x158c457860d0f3e 0x309463f89371932 0x866203840d0822 0x6d448586091129) (w 0x19c50a8217070a 0x15ec00a88791582 0xa1447d82ab054e 0x1e7c38d87a10d8a)) (q (w 0x158c63c892d0c1a 0x309463f89371932 0x1604203840d0822 0x326463c892d0746) (w 0x210c0eb864e87cb 0x193e2d385190ac2 0x210e63c85811259 0x68409e80670029))) (q (q (w 0x414208840d080e 0x158c30687a10d22 0x210c47d8c7f126e 0x2e940fe4843915e) (w 0x210c5a6864f0ac2 0x1e84376823907ca 0x24b449f88af0c1a 0x32642b185a718f2)) (q (w 0x10446128c7f126e 0x7f610c8407081a 0xaac2c087d1192d 0x24b41b5828510f2) (w 0x7f464c856318f2 0x158c3068ae3054e 0x7f663f89371932 0x86616c85f3177d)))) (q (q (q (w 0x158c6398c7b11f5 0x2aa449b42398c1a 0x7f463c892d0472 0x2b040348c7c8473) (w 0x158c2c0857b11f6 0xf96208840d080e 0x1a410a8c9307bd 0x31ec22988fb18e6)) (q (w 0x322c44a83e50bba 0xaac153801510f2 0x24fc55489370c82 0x103420385a7050a) (w 0x31e449685a50822 0x1c6c3d086c503fa 0xdf20fec2390f3e 0x191449f423981c2))) (q (q (w 0xf2a1f2c1fd118e 0xb6a203c4b10986 0x1502206c7e70926 0x3252208c245049a) (w 0x193e2b481df036a 0x210e15882b315a5 0x216250ac7cd1819 0x19bc0364ae3870a)) (q (w 0x77c206896a80db 0x1e5c4eb87a10dda 0x19be0288aec881b 0x231a4b5c0510799) (w 0x190c49f4aed8c8a 0xf9449b85f71276 0x1c120fec1fd118e 0x169c2ef43e58ade))))) (q (q (q (q (w 0x872382c1fd0b4a 0x196435d48c7835a 0x231c2a0493b84de 0x2d362bf8704918f) (w 0x22bc4008b9d1231 0x214442683a30756 0x1dac034871b07b6 0x11b442c81b50fb6)) (q (w 0x178c1c2887908a6 0x16942d38a9f0b2a 0x24b4382856303fa 0x17f43078895169a) (w 0x183e38285fb1216 0x1c14307858b1249 0x1c1606a8ad08c1f 0x2b3a428c1b50589))) (q (q (w 0xe1424248af870a 0x294c64688949233 0x2cbc1d1856103ae 0x1e843cf86c50e36) (w 0x23ec43c806b0c1a 0x15ec2c08583124a 0x183c49b8801127e 0x178c22985df0ac6)) (q (w 0x15860fe85a50b4e 0x1b2a43cc38518ed 0x21e4492492d95ae 0x177c30789370b1e) (w 0x169c2f1846711f6 0x4fa43cc1fd0b4a 0x166c302890b01aa 0x1a4438d83e110f2)))) (q (q (q (w 0x225430687a10f3e 0x23ec3ed80671902 0x114c2b0846708da 0x169c2ef85e30ac6) (w 0x200449f81fd0b4a 0x301a0fec60f126e 0x15861f0854300a6 0x6f62a181bd0a7d)) (q (w 0x169606a838515a1 0x169e1c284dd16a9 0x85a3bec6610ef9 0x4ea3edc1b1051a) (w 0x150a400c0f9018e 0x1f9a43cc1b7071a 0x218244ac1e1076a 0x77432948fb81aa))) (q (q (w 0x40c32e490b8d96 0xbf4318492581f2 0x2d3602783ca953f 0x41401e803b0431) (w 0x866021865c8077 0xcde19f83370d99 0xcfe3078aed126d 0x7f2307c4fb17d9)) (q (w 0x221a0fec33f033e 0x7f449f433f80f2 0x15c081813a83fb 0x24de0218214910f) (w 0x11fa49fc0ff1869 0xed424c4aed871e 0x2d525cec9250cba 0x1c241ff8391099a)))))) (q (q (q (q (q (w 0xe2c58b847e974b 0x8bc332878c962f 0x10fc2e646658b46 0x20a41028abf0fce) (w 0x9a43c08789160a 0x2c42102cb9d0c8a 0x1e32134c7090722 0x81c55f47e7899e)) (q (w 0x2c52588c59f160e 0x2a3258ac9f70762 0x2f5655f82110362 0x20a25f6c64510fd) (w 0x834268843d1606 0x3e440089490932 0x25543d08691040a 0x10741b9879713ae))) (q (q (w 0x11bc242838d0906 0x81630687991322 0x194c3328b150e41 0x275c4aa846f000e) (w 0x189415c878c9607 0x83421e88291142 0x3e440089490932 0x225410284dd1606)) (q (w 0x252c3d086910a56 0xdcc3cb89d712aa 0x12141c68483083a 0x18343cc899108de) (w 0x1d2c2744205850e 0x1d3c27442878d8e 0x126424a892509a2 0x10741b9879712aa)))) (q (q (q (w 0x26442378483090a 0x119c1f642b98f32 0x1d2e1fc84e88d8f 0xe8c400cbf90d8d) (w 0x2c1c1038bd49143 0x19b41dc8511045e 0x8be21e87010e16 0x8bc3a3864709d1)) (q (w 0x275c4a587a10d8a 0x10741b9893f0f2e 0x11bc24283850906 0x18343cc899109a2) (w 0x2c1c5a4422f80ae 0x8bc102820d0772 0x120c20e83731296 0x13442378485070a))) (q (q (w 0x10f430687991322 0x40c581420580ae 0x1e5c26f8c3501f2 0x120c242841d06e6) (w 0x18343cc899108de 0x1c0630188ee845f 0x197424c8057126d 0x1684332470b924a)) (q (w 0x2cfc26680c4926f 0xe1450783ad01e2 0x252c4c8846f109a 0x34c3cf871b0f32) (w 0x169c1dc40c5887a 0x169e32e871307fe 0x30f258ac38b08fd 0x77c07682b70b3e))))) (q (q (q (q (w 0x81c583867a9693 0x2dd41dc82b70e1a 0xe141c6803b1692 0x121454a84d1083a) (w 0x1e8434886ed0906 0x275c3cc894b1322 0x11bc5df843d1066 0x1e5c4aa81051292)) (q (w 0x2cfc2d3403b8c1a 0x21341c280c501e2 0x1e644a5899116ea 0x34c21e879f0e36) (w 0xc8461040c5818e 0x211c0c38824856f 0xb8c45a45a79196 0x23325eacae71067))) (q (q (w 0x301e4658bf98c82 0x22cc4658adf108d 0x19045ea8c06981b 0x3cc3808603181a) (w 0x7aa5eacafd01fe 0x3036109821704c6 0x30d2610c2b7059d 0xaf42688b0301f2)) (q (w 0x1e5c4eb889517aa 0x252c2958b1710f2 0x11bc30687991322 0x75c2e68abe98e7) (w 0x17363cb89d705c2 0x173463bc19b1021 0xaec11688cd15ce 0x134c28287830f1a)))) (q (q (q (w 0x194432c83f9178e 0x31cc06780c71606 0x14ac44a8879162e 0x264438082bd08de) (w 0x275c4aa87991296 0x17365ea860d0f2e 0xae43a3843d0cd9 0x121420e84d109d2)) (q (w 0x1e644c8846f0906 0x197402b813a8573 0x14244664783924a 0x126400283b89607) (w 0x19ec49287830e1a 0x2314581800587fe 0x1e5c4aa87a10d22 0x120c242841d09a2))) (q (q (w 0x18343cc899108de 0x2b9c079883298e7 0x10f4284850b0932 0x20ce237879712aa) (w 0x24e4573c6411279 0x31e4419800498f3 0xe141c6860318e6 0x120c24284d1083a)) (q (w 0x26443d0869108de 0x18343cb89550f32 0x31ce02182129067 0x31e608180570932) (w 0x126435b81331819 0x11bc63c80c50ca2 0x1e5c4aa87a10d8a 0x301a63dc0c701a6))))))) (q (q (q (q (q (q (w 0x6b406780c31842 0x1734380883318f6 0xb3a63fc60d17aa 0x13ac32081ad16e2) (w 0x33c63d80c3035a 0x173463f860d1066 0xb3a275c70117aa 0x30c06781ad102a)) (q (w 0xde445b84850a86 0xde64a5899106e6 0xad43798bc70699 0x1944139863d07fe) (w 0x3b45ce8b1705b2 0x14ac0ef8895081a 0x252c4c887a10dda 0x2efc21e89d70f32))) (q (q (w 0x2554082894908de 0x31c069860d0f2e 0x1bcc1a6440d8076 0x99458b823117f6) (w 0xad410a81b117d6 0x31e41d682db0be2 0x3140ee8c2f00ae 0x1e8436286ed081a)) (q (w 0xec3cc894b1322 0x25242378bbf087a 0x18343cb8955020a 0x3b452380c48363) (w 0xec4a481b10b3e 0xde42758105177e 0x1e5c348895513ae 0x11bc30687a10f32)))) (q (q (q (w 0x66c40640c58e02 0x180c43e8a6f01db 0x219c30687991322 0x3b20d8c701018a) (w 0x1c0443381b1019e 0x8a415d40c5818a 0x133c606878d0382 0xe945d886b70d62)) (q (w 0x194432c841300d6 0x3e40828925071e 0x255424a83750206 0x163462641b1883a) (w 0x99632088ca83bb 0xe3a15dc85b1255 0xb6e1ba83ab161e 0x41400389370361))) (q (q (w 0x12541ba810301f2 0x107416d41b192aa 0xb6c58781b085b7 0x1a4415e8483090a) (w 0x1e644c887a10d8a 0x1e5c4aa846f092a 0x2bf408180f90c1a 0xd3626d89a885b7)) (q (w 0x105c21080a90309 0x27c1a6847f071e 0x30340ed83ab0762 0x308415b81ad0426) (w 0x26443d086790d8a 0x194435b86730f32 0x1e5c4aa849506ea 0x2304418846f0c1a))))) (q (q (q (q (w 0x85411381ea830b 0xde66068b2d0382 0xd920c2c185180d 0x8a41138245069e) (w 0x209a114cb2d0382 0x191c4a242bb8576 0x614322834f8576 0x30c06780d30266)) (q (w 0x3e408280c505b6 0x61657e80ff0206 0x3e40d883ab071d 0x255424a83750206) (w 0x6b416741b1883a 0x27c0548196859f 0xb3c109821704c6 0x10843208827063e))) (q (q (w 0x2c6c271847f082e 0xeac1d886030b4e 0x1adc358893706f2 0x194432c80070ce6) (w 0x30c06780d30266 0xdd40c2835f05b6 0x41407c810301fe 0xaf42378afd092a)) (q (w 0x1e8433c86c5018a 0x1e5c4aa87991322 0x10e41ff409f8c1a 0x1c1c78937165e) (w 0x3e40828373124a 0xaf458780a98926 0x1e7c38d8797018a 0x1a44443809f09a2)))) (q (q (q (w 0x120c242841d0f42 0x18343cc899108de 0x11a42c683ec830b 0x27f449188f90fb2) (w 0x14c035806100ca 0x126409d83a3087a 0xdfc1b9841d030a 0x11bc241848509a2)) (q (w 0x26443d08691018a 0x18343cb89550f32 0x191c4664185813e 0x2e942748509032f) (w 0x197406787991322 0x1c49b864d0e8e 0x34c063846f0f2e 0x133415e81050206))) (q (q (w 0x1e7c38d847d07ba 0xb3e24981330c1a 0xb6e41881891025 0xfd418fc5110c8a) (w 0x33c04f84cd059e 0x31c328875301fe 0x314081818501a6 0x85c1488456859f)) (q (w 0x141459788cd0452 0x3fc054838f07f2 0x1ac439586f30926 0x41408186510cb2) (w 0x3fc18f4229857a 0xfdc08186510ea6 0xb3c23f822907ea 0x1bfc3cb80c508de)))))) (q (q (q (q (q (w 0x1e644c887a10d8a 0x27c306879f0e36 0x4cc06380d3019e 0x66c4134133830a) (w 0x13341ff85090453 0x2a42828228859f 0xaf423782cf08fe 0x180c2d342cf8206)) (q (w 0xfd4288864106be 0x24dc09982cf07ee 0x1944003865d0ea6 0x1e5c06282bd08de) (w 0x1e7c38d87991322 0x34c067809f0c1a 0x3fc0818105018e 0x4ce0628be5030a))) (q (q (w 0x1c2c32e8b2d18f1 0x70463c42cf8d66 0x8ac49b86af000e 0x181c46041c192aa) (w 0x133428886450457 0x1d5c04f8499087a 0x31c0998119059e 0x1e5c4aa818501a6)) (q (w 0x31430687a10d8a 0x231218fc46f057a 0xca4413440d8c8e 0x6643ef44179352) (w 0x1944958417104a 0x7041ff84e31806 0x46416780cf0d22 0x1e5c4aa80d3018e)))) (q (q (q (w 0xaf430687a10d8a 0x2dd220bc4db08de 0xcec523806b1462 0x143420b88cd1806) (w 0x1a4437684cd063e 0x46404f8499087a 0x61406980c70266 0x18343d0879712aa)) (q (w 0xde218fc46f018a 0x194432c86b70d62 0x1ac1d583ad082f 0x108628883f7174a) (w 0x1082115c0c50455 0x1e644c881c10c8a 0xb3c3ab8499087a 0x255406980c70232))) (q (q (w 0x18343d086c50f2e 0x181c56341c188de 0x924122862f0c06 0xad43668b4b042e) (w 0x196411f878d03b2 0x1ac1d583ad0826 0xfdc2698ba507a2 0x704322851107fa)) (q (w 0x10f43d486910456 0xb3c3ab809f0932 0x34c06381330232 0x1b143cb8955030a) (w 0x11fc15e80c50f42 0x18343cc8991063e 0xaec4a2411988de 0x2334067834e8267))))) (q (q (q (q (w 0x61406281190a1a 0x66c40e409f813e 0x248a08cc0cf0c0e 0x2cb410a41c18c0e) (w 0x46404f42158426 0xe3a04fc0c5030a 0x27f2062c01b07a6 0x4ec21e801b07a6)) (q (w 0x252426881198932 0x11bc2418485083a 0x1904301887c830b 0x219a04fc09f10fe) (w 0x190443e422b97da 0xac42088310847f 0x92644181b5059a 0x6d41668303183d))) (q (q (w 0x1e3412486451136 0xfe42678b750a56 0xdd432c86f109d2 0xaee31682cc8493) (w 0x226a167cb5d036a 0xd3e167831f8c82 0x252c33483850492 0x120c242841d0206)) (q (w 0x1e043a787991322 0x11bc24a83750f06 0x2bf407c879712aa 0x58c30687a10d22) (w 0x232c195834c87ef 0x9860fe82611182 0xb9445485ff1165 0x9845a58a6903ae)))) (q (q (q (w 0x133c3c682b10d9a 0x1d3c07984e907fa 0x6ac34881630f06 0xeac60681af0cb2) (w 0x31432886b7071e 0x12541ba810301f2 0x6c4082841d12aa 0x1e644c884850906)) (q (w 0x18343cb87a10d8a 0x2ec20d8c46f15fa 0xe940d884dd081a 0x40c07c83f7071e) (w 0x255424a837515fa 0x120c242841d0f2e 0x18343cc899108de 0xb8c198863e8363))) (q (q (w 0x233421f8a270bda 0x220c44e83ff036a 0x11bc24a8375118a 0x2dd458883fe84c3) (w 0x1e5c4eb87991296 0xc14166434d86ea 0x191444d83f7836a 0x19a412484df04c2)) (q (w 0x41407987b11296 0x1d3c0818483083a 0x12541ba87830f02 0x2bf407c879712aa) (w 0x12141c287a10d22 0x18343cc899108de 0x29bc167880e8493 0x120c3d086690492)))))))) (q (q (q (q (q (q (q (w 0x18343cc899108de 0x191441341b18362 0x31409f42499026 0x1e8434881b104c3) (w 0xdd457e810301f2 0x10743cb8955092a 0x26442378483090a 0x1a44587860d0f32)) (q (w 0x226a0d8c60d0f42 0x103644183f98c8a 0x6c604f81b101aa 0x3fc210c1911059) (w 0x9342d8445795fa 0x6d4269c2cd08d3 0x1e84334845716ba 0x12541ba89250f02))) (q (q (w 0x107457e879712aa 0x26442378483090a 0x1a44130860d0f32 0x12541ba80f90f42) (w 0x2bf4081879712aa 0x11bc2418485083a 0x98630687991322 0xe3c1d28ae71761)) (q (w 0x107413084dd069e 0x1e843348483090a 0x40c07c87991322 0x11bc24a837515fa) (w 0x986306879712aa 0x9841a7c19b1421 0x1e8434881b1161e 0x8ba0d8c09f0c1a)))) (q (q (q (w 0xae428480050a56 0x1e8434888931136 0xdcc268879712aa 0x12141c28483083a) (w 0x18343cc899108de 0x2c0c1ff40058076 0xacc15c8783060a 0x6d451382cd0b3a)) (q (w 0x1e84334869116ba 0x121420e837309a2 0x1e644c8846f0906 0x462002c0050c1a) (w 0x221c4aa88930152 0x2ccc1c740a986e6 0x1a4408cc88701f2 0x121420e83730f42))) (q (q (w 0x1e644c8846f0906 0x1684159878c845f 0x4ec0c280c50b46 0x2a411780c58932) (w 0x1c6c3cb8955000a 0x1e8434888870f3e 0x121420e837309a2 0x1e644c8846f0906)) (q (w 0x142444d40058c1a 0x8be449892507fe 0x8bc24c82050275 0x1a44167803b1106) (w 0x1e5c4aa87a10cd2 0x121420e837309a2 0x14537846f0906 0x18343cc89910362))))) (q (q (q (q (w 0xdcc08c4005813e 0x221c4aa80a9018a 0x121420e837309a2 0x30d201dc46f0906) (w 0x10741b984d1045e 0x26442378483090a 0x16c2054c60d0f32 0xacc20887830f02)) (q (w 0x6d42998a27059a 0x252c33480a916ba 0x120c242841d06e6 0x1e7c38d803b08de) (w 0x1e8434887991322 0x203a054c60d0f2e 0x2a453782cf0336 0x11bc241803b000a))) (q (q (w 0x26443d086690d22 0x1e7c38d87970f32 0x160d8809f0c1a 0x226201dc0d507f1) (w 0x66c44140a9863e 0x1406a8a110076 0x1e843488b0f013e 0xe941ff40058c1a)) (q (w 0x40c07c8925071e 0x6e4166403b86ea 0x1411540c58606 0x3fc41581910233) (w 0x30d20d8c00515fa 0x107428483ff124a 0x12141c684d10906 0x1e644c8846f01aa)))) (q (q (q (w 0x21a443f82058c1a 0x1404f886310ee 0x64441541b18362 0x614117c0ff0457) (w 0x1e8434881190362 0x21dc434879712aa 0x2644002886301aa 0x27e04f860d0f32)) (q (w 0x220a08cc6450fdd 0x98632281b19646 0x982167c6451105 0x65412442618c82) (w 0x92604f84df100e 0xc7e130809f100d 0x10462c0846707d1 0x41c22bc18b1091))) (q (q (w 0x226c1308b1889d7 0x18843c6451184c2 0xec41ff865d0172 0x24ca299c0410a56) (w 0xdfc4cc88d50822 0x11bc29983850a5e 0x18343cb809f0352 0x12541c683a3083a)) (q (w 0x11bc306879712aa 0xc7c288824915fa 0x2644242848304c2 0x926237860d0f32) (w 0xc7e3f586031009 0x201a288c09f033e 0x14443208533833e 0x2dd2124c09f0492)))))) (q (q (q (q (q (w 0x2e400386651692 0xfec1fe85a10f1a 0xe341c282490b46 0x1e84376809f0352) (w 0x120c242841d13ae 0x125402087991322 0x11bc306879712aa 0x1ae41bc424995fa)) (q (w 0xfee33687210d52 0x20121fec645100d 0x136c5ef85118c82 0x1fbc40387fb0fd6) (w 0x1e644c8848307fa 0x8521fec46f0c1a 0xde210ac78d05a6 0x14b420986a90d7a))) (q (q (w 0x104275838e85a7 0xfea1bcc41d0352 0x2e4169878d099e 0x133c10a40b9882e) (w 0x19641ff84130d62 0xeac05c81090cba 0x11bc1bc83a507a6 0x2e6020841d0352)) (q (w 0x5ea099c4df0265 0x44404e8a77066a 0x1d1c340867509d2 0x19b439083ff135a) (w 0x5340bd409d8352 0x196c2748111066a 0x1adc35d87230462 0x27422083b1181a)))) (q (q (q (w 0x84c13180410266 0x27610b828d0522 0x24cc48089990821 0x233444d809d03be) (w 0xe1c00d80250426 0x1b1457e80b90006 0x10741bf87a10d4e 0x1e5c4aa84950746)) (q (w 0xe130846f0c1a 0x2761c383a51879 0x121413081970005 0x18343cc89910906) (w 0x27c12483fd08de 0x2e630189748007 0xa099c195104d 0x92404f83fd033e))) (q (q (w 0x856322893c8007 0x92400181c11125 0xec40ed89ac8007 0x926177878c8383) (w 0x8ea130c1fb0abd 0x7f4171835106a6 0x137c2728c3c851b 0x6401040d981b2)) (q (w 0x191430182648043 0x168c2d0878c85a7 0xb4c38088cc866b 0xfee35b8c0c86f3) (w 0x9921fec19f1009 0xa2436542658c8a 0x105e0cf85108513 0xb4e04f82d30c06))))) (q (q (q (q (w 0x13ae0d783030599 0x14b617e89a90ff5 0xb3a08cc09f0231 0x90416645a385a6) (w 0x17fc52145a7835e 0x85a31ec46f0b9b 0x1e1c60f80530486 0xe441f588c3036a)) (q (w 0xf4426284670822 0x19a436286450c7a 0x187c1d1894b0f42 0x120c242841d06fe) (w 0x1e0438487991322 0x255424a80410cba 0x2bf4237860d0f2e 0x26a4460463d8352))) (q (q (w 0xb1c0da82fd0c8a 0x19a431e82b30592 0x11bc24184db0f42 0x18f630687991322) (w 0xb3446082fd1351 0x18f40d9838d0c8a 0x19a4241848509b6 0x11bc3cc89910f42)) (q (w 0x654409463d8c1a 0x18f432280db0cb7 0x46604f81190b46 0x1314233858d07d1) (w 0x18f64e587ea8b47 0x4641af82d3013e 0x6d426987868ccb 0xc9c26f87e289a7)))) (q (q (q (w 0x1fec1c889a9013a 0x1974384878109a6 0x252c3d086690352 0x1e5c4aa84950082) (w 0x136c3ff861f15fa 0x11bc2418485083a 0x19b630687991322 0x6d4339c5ff0ff5)) (q (w 0xb3233ac2b30592 0x19b40d9838d0a5a 0x12143d086690cea 0x2644237848309b6) (w 0x1f8a296c60d0f32 0x14b406d866d8336 0xeac606452d813e 0x2ac036467587a6))) (q (q (w 0x6a4120824b042e 0x4640cf852c8497 0x190444c41198cca 0xc4626f83108a5b) (w 0x27c08c841704c9 0x70435c8c0c8233 0x24aa0e0c2130d96 0x1a064a286658bfe)) (q (w 0x6d41c7809d09ba 0x134c1c746af883a 0x1abc16686750c56 0x197432887810d6e) (w 0x1e8433486c50352 0x120c242841d1296 0x125402087991322 0x11bc306879712aa))))))) (q (q (q (q (q (q (w 0x26a4495467595fa 0x6d417e862b128a 0x136c15982c9058e 0x70437783108d5f) (w 0x169c13183630cc2 0x84c10b82b10c56 0x6cc00d82c9059a 0x10420e81a90cea)) (q (w 0x1e5c4aa84950d5e 0x1e644c88483090a 0x1e84362866908de 0xc49e8afd0c1a) (w 0x1a02001c119013e 0xc460da81c18c8e 0x2ca42a284690f1d 0x1e644a583110382))) (q (q (w 0x10460a87810c1a 0xc46323847d0352 0x9a43c683b10355 0x9a623784e30c42) (w 0x201c234c19f1199 0x9a6134864a8b4f 0x188627184dd0e41 0xa3c14446758c96)) (q (w 0xa3e18885a68513 0xd941a6817509a9 0x84411381eb0762 0x15045a585b1042e) (w 0x17b42f882b1057e 0x19fc3d086c50dfe 0x194435b87810cb2 0x6d458381a90082)))) (q (q (q (w 0x2aa0bac7991296 0x1b2c0368c3104da 0x85c1088c1f011a 0xb141b1830305fe) (w 0xe141c58b0702ea 0x36c32381c1036a 0x1e8433c86690d8a 0x30543c087131296)) (q (w 0x32c02086530ce2 0xa3c23f81a901ba 0x2bf43cb8955092a 0x11bc30687991322) (w 0x1e3430a864a811b 0xe9463283810e42 0x169a055c2c108de 0x464001809f011a))) (q (q (w 0x98c03682128007 0x6a432986cb0512 0x4641bc889a80db 0xe1af8003011b) (w 0x192a0bac133100d 0x10420e0c65d0f7a 0x1fbc45d88c3132e 0x46404f85a683d7)) (q (w 0xfd43a540038006 0x2b4c0368210844f 0x6ac3f342638352 0x12140da841d013a) (w 0xabc19a89a30906 0xf82136c3ab08de 0xccc20c8a01040e 0x1e34267861d09d2))))) (q (q (q (q (w 0xabc23781b518ca 0x1b2a103c47d0e9e 0xbfc147c21103b2 0xabc16283630606) (w 0x7641388276857f 0x186c0d28b4b0672 0x11fc3c68381013a 0x1724136820718ca)) (q (w 0x264437683a50756 0xcd43cf871b0f32 0x1e2432c846f0f2e 0x1e843348be30cba) (w 0x6bc0da82af0c1a 0x121420e838e840f 0x77c60242718906 0xfd41138aec84ef))) (q (q (w 0x81c138827716ea 0x2f8c15f81b5035e 0x19a436286ed0c8e 0xcd43cc89910f42) (w 0x11bc3068797055e 0x81e32e874f0ca6 0xcd404f81a90ce9 0x11bc3068797055e)) (q (w 0x1b2a13bc3a50f7a 0x1e340ec824105de 0x6ac1098217058a 0x11fc50783d30156) (w 0x1b141d5826d04ee 0x1e644c887a10cd2 0x18343cb82af066a 0x1ef432c865308de)))) (q (q (q (w 0x27c0d482070cba 0x268c0da82708157 0xabc19a82688483 0x19743de86590f2e) (w 0x1e644c880ab040e 0x11bc04f81a90c1a 0x6a40e04269836a 0x153c13981a484db)) (q (w 0x9b431785e90c2e 0x107c5ba81df190e 0x9a423f838f07ea 0x1bb40da81af0586) (w 0xabc19a89d70f52 0x2ac12082070f2e 0x1e8433487991322 0x6a4084810f0c1a))) (q (q (w 0x6aa0d2c46f013e 0xc04185878d04c6 0xabc19a81c10c46 0xa3a0d5c1a90cb2) (w 0x92c325830100da 0x2dc5ba8c310882 0x2ac0d282c50356 0x194c38987bd040e)) (q (w 0x42404f81a90cba 0x19e433486c5021e 0xabc19a89d70f42 0x1b6237860d0f2e) (w 0x1b406e81b31345 0x1b630687a10cd2 0x232055c5ff1289 0x125408c806d06be)))))) (q (q (q (q (w 0x2bf4306879712aa 0x4642d3846f0006 0x19cc4024003813e 0x236301889a80db) (w 0x197408cc78109a5 0x209a0d2c38d0566 0x6ae46688070326 0x20820e0cb191135)) (q (w 0xeb404e420789f6 0x1c94113409d8702 0x16c458083050efe 0x134427582cd1652) (w 0x6d423784830f0e 0x9060c58808844f 0x84a125c03d18e5 0x92c24c803f0072))) (q (q (w 0x89c06d8174807f 0xc04f81a90d02 0x252c4c887a10cd2 0x23d20bac60d0f32) (w 0x19140ba42278bfe 0xffc5948b1482eb 0x1fec0cf88c08497 0x6aa134c5ff04c7)) (q (w 0x9a44ba426d81b6 0x692134c6810a1a 0x120c24282c91652 0xfc13681a5836a) (w 0x5d41348955036a 0x252c00187970d8a 0x1e8433487991322 0x11bc04f81a90c1a)))) (q (q (w 0x1414284824a84db 0xfc0d28c1504da 0x5d413481b5160e 0xc04f81a908de) (w 0x26443d086690d8a 0x1e5c4aa87991296 0xc412b41758c1a 0x696569854e8063)) (w 0x92e0d783090599 0x12bc2b30cb9 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,50779349004306307181355049),(2,50779349004302458756079641),(3,1805979735667294212),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,981897982155816976),(16,10920940888539839766533),(17,89767428043307229095829545),(19,128450877253388956818538501),(20,792726454290980997),(24,98967322140813),(29,17614299407966004495187798652459606020),(31,846840451219166216171825692679),(34,128450951049373550557331463),(36,972878135094837383),(54,83571206029336),(56,7969916788280344584325),(63,900812294652559497),(64,954862087519273109),(70,16979574836),(72,1067447680156934276),(75,38365811920806453636391324482660539411576364630033),(78,2150158273491421285300415744196626),(79,6198651001501764984857),(84,138550545686580),(85,15368962172),(91,59488956659663841706005026728650768388),(92,99514124337182),(93,130869245464505973024653331),(98,11363649248705133256724),(108,2150165700526935801809428260470790),(114,990909029500002437),(115,8117540287063193264261),(118,106114146697244),(119,954862087519248519),(120,15385052987366054699085),(140,67797849085458154250345060816981925908),(149,963870386419859607),(151,1491011),(153,10268688412),(170,999920078253432979),(186,415985334364876313903940149289),(194,465562775817001839479646700767038520082452),(203,105561573007481),(210,3991983132392807325053001755931206494487461892),(211,139101979811997),(212,548888),(213,69273527746584),(216,105561438289972),(222,7221260807318735326679160785797124),(223,10773348923201055662084),(224,8456732724),(238,1139536613766406320),(243,262460819745340580137078677510),(244,10847144907794660253702),(245,59849060059348246672703512),(252,127558852468911),(254,235),(258,172883549119465926336102613196005376958489),(259,139103052849180),(266,8121049153),(268,15089756444154457636868),(275,139101643505736),(276,12953042972),(277,106114146697246),(279,7121199865020725534743),(280,1769972931565568044),(283,864795044384989340),(284,7859209275848755560580),(287,1134999473597915176),(288,85772174868508),(292,15237452002731642806322),(293,11363433064927097757716),(298,76171108339870595209101516),(299,15089733919010300411908),(304,1044962120432017543),(305,125351036977176),(306,138551351042169),(311,7261830578286269596025549368918022),(312,56494218272293882079899336603882012676),(316,69520245214845237038596230),(323,307041169708493860410606764060),(324,14610298719827592028177),(326,106115154411670),(329,32038895664264827462058000),(334,8560158544446727987336),(347,1139514621720789020),(348,513166414500880521990613024570865698897924),(349,93091900287288364071419924),(359,864790093025452084),(361,54710092015594416674365525),(362,1396149423549374502),(365,105557411479580),(367,129757942980784),(373,108202919607636519910301769),(391,100063947726902),(393,1053948428361834670),(394,1053948428361777309),(399,83571205636120),(401,27808430166937916458303496),(405,1139539361270186141),(407,1135011022027219100),(410,227056332455986),(411,14905541226988472623148),(415,972888033719558297),(423,869293689833463829),(429,105565935476894),(440,80273342496835),(445,108311694327940),(446,109411205955716),(455,247610980104290664207699984388),(456,11953940561512800755716),(462,125907571515525),(463,1026937276964864197),(464,1026937276964839556),(475,12027664488512367419398),(476,12027736546106405347334),(477,12027736550504854511622),(485,963883583378350214),(486,1035941177416278150),(487,1035945575865442438),(498,255046176864326375480163336233),(503,8560262140434176327816),(505,591805464962424588981524570308),(507,93091014645392451370721300),(508,98964167204916),(509,7951437456570546440298380358909958),(510,138551418126360),(511,15053020595190753755202),(513,112709740839044),(515,1121515618052923526),(516,113809252466820),(518,105565196853300),(519,120406322233476),(520,1040450274668888260),(521,224307217989731),(523,1135013217493262360),(525,1035953266741813289),(528,106114952101918),(532,130857454641328),(541,13208337187768711651407),(546,130568047225458517709733902),(555,10268688414),(561,8191327264457543311495),(564,10268688448),(572,1139538263033618577),(576,28413151353713249686683668),(579,170161456236156128327495548679529095905300),(593,999917878961578119),(608,66498890031625530464845957),(629,11363487112520941248532),(648,1134990677504892952),(662,1135006070667681844),(665,12953042968),(681,1062976519612530855),(682,8597155634077945364633),(688,484616593549198387544603745687694238883908),(702,1071983720276615337),(706,136904701575369),(712,8597047484457519939624),(721,1031434828875595929),(722,126034243319974085320417305),(723,8456241176),(727,1639370194458083372),(736,1135037413527748780),(741,1648378493358686254),(742,841875698651711579573728051220),(745,131407076245678),(752,1071984268623061157),(762,1927607717301207090),(775,139104060186781),(784,119688268305299409180672066),(798,98960341893144),(806,1751936540138848260),(807,38387195256937462955900969),(808,1769950938648330244),(809,1787965337157812228),(810,1535760461839237140),(811,126033025614159698469126149),(812,1823994134176776196),(813,105563384447004),(814,1842008532686258180),(815,13134568226422340083780),(816,1751958533056086060),(817,126034501659974905484714052),(818,16979574884),(819,3514653),(820,3547445),(821,228700096462856),(822,106113072857112),(823,118761685573767),(825,139098422280216),(827,3481873),(829,14499618272979467206722),(834,139104864895060),(837,3449113),(839,3514649),(840,3547417),(842,302085178237183191116553625620),(843,3416349),(844,127005875159175),(845,16979525716),(846,3547421),(847,3383583),(849,16040517807),(850,3514655),(851,3547423),(853,3219749),(854,129757942775889),(858,3186983),(865,3481897),(866,3547433),(867,1044945627757707400),(868,14942340130748496445506),(869,1783483730447679532),(870,1819512527466643500),(871,1842030525603495980),(872,218259904036963),(873,1040453574210543817),(874,186922681524277),(875,75261388078547860724064278),(877,2531609),(878,3121461),(881,1139532214645030940),(882,2793769),(886,3547447),(890,80273342496875),(893,19647332235247981995261972),(895,3547457),(898,15384967400829514850329),(899,139101979844796),(903,2150187984958800258232302042628102),(904,3318087),(906,102761830983071316857487369),(908,3481929),(909,3514697),(910,1878068121400131634),(911,1945622115810689074),(912,14610298737421724516418),(915,756685010740740136),(916,1026900988382969956),(919,106115489980583),(920,12581242475300793319484),(922,309515538334606165947242061853),(924,31133566489239492302766102),(927,3514711),(929,3481959),(930,900800198816596040),(932,954843394345042004),(934,864771401797632064),(936,1134987379439861884),(938,80273342496894),(940,963850593599782998),(941,819735405523927094),(942,1035908187637710950),(943,684627416702812184),(944,810728206269186100),(946,2810167),(947,3121509),(948,122060220833942),(951,1139539361538744494),(953,2535603289261842429467073706270749),(958,1643872141999194156),(963,881506399244266231986032812052),(965,26296534901074886576562205),(966,1860053722890649650),(967,126034354072493372836585513),(968,1134992872366907445),(969,1026930674324283433),(970,51177427936563469212387987540404125700),(973,11437373174605322436639),(974,19932323944),(977,51177427936563469212387987541813526534),(978,125908377215112),(979,1117012568181407864),(980,3416445),(981,11437373174605322534943),(982,1531274456545517588),(984,3383679),(985,1044962120432017577),(998,122060287959175),(999,1544768760739938326),(1000,900803498021822473),(1005,89464348029149190027550728),(1016,13208413752811003355174),(1017,11437553330685045284895),(1024,84633367567606633367543828),(1029,13208413748962577801223),(1044,544994935452770340),(1050,711649014467035166),(1057,2150190453584401461496005454520324),(1061,120960709157065),(1062,99135643833552435346219033),(1063,250091696365813772688004620293),(1064,11363649245956354228265),(1065,76473266007797407371567261),(1066,139103791849648),(1067,972895730300788883),(1068,107598235332395619655786537),(1070,4464575992129231691817),(1071,8458606640825314068308624958464037),(1072,36573843348953219870400532),(1077,4464580486933705687060),(1084,107598235323386772274356229),(1090,28412044404934394966654998),(1091,10330568516986596392967),(1103,16712007895),(1104,84633367567605525467308052),(1111,30528771529025051397619720),(1116,983027757818548728225922727940),(1123,7221112276277194897570290918531170),(1127,11437553313092724842521),(1128,122407650373614628820762655),(1130,1026930674659663941),(1132,100059920719903),(1134,1026930674659958889),(1135,9187518998432269648040),(1136,8412616104406569263134),(1137,8412616117600708796470),(1139,1116972980930379896),(1141,8412670170691841892436),(1143,16912425025),(1149,36573843348953219870400537),(1157,17613609726801645310645872814238875652),(1164,12544240880419607224340),(1170,15089828501747556081668),(1174,2150098843603716468584700197396484),(1181,487301631484059930168359232224634370834436),(1183,4464580488029794410516),(1187,12618036868861838114889),(1188,1540282755446382614),(1189,3416421),(1190,1265563178176659478),(1191,3468379737509561810952),(1192,11363577188362718978073),(1193,11363577188362450542617),(1194,3383639),(1195,3383607),(1196,2547993),(1197,2287643992258225815572),(1198,3136225745947647483926),(1199,1261055728110739476),(1200,2810137),(1201,1265563178176757782),(1202,1540282755446104086),(1203,11437373172956055117855),(1204,1531274456680013844),(1205,1035941177416278183),(1206,118211393167510),(1207,11363464594523139842073),(1208,12147720312),(1209,138551418126366),(1210,138546787123230),(1211,13208364209916567396422),(1212,119305065267224),(1213,2810197),(1214,136350113136704),(1215,136347495432222),(1216,1391648023146627120),(1217,122060556402889),(1218,1544781406935744532),(1219,3468379745758919294996),(1220,31133566520765789206003734),(1221,2548021),(1222,2287643992259098345492),(1223,136903694819497),(1224,3416405),(1225,1040450275608436886),(1226,227806659927749087301724176396),(1228,119307280302152),(1229,122060556402895),(1230,16711876809),(1231,1053948428160475305),(1232,8117540287063462060180),(1233,1387138925356941332),(1234,136901278269492),(1235,16711122996),(1236,139103590645948),(1237,16979230772),(1238,262470492037476332793191841836),(1239,16979525684),(1240,118209782292615),(1241,8412616116501197168692),(1242,3416373),(1243,139102986543292),(1244,139101979771037),(1245,2793781),(1246,1535756613347213332),(1247,25692699239112873404039188),(1248,12581165904211053658180),(1249,257522057164249056065618214932),(1250,855784546259771542),(1251,128150748948012475185659933),(1252,3514709),(1253,98966314680372),(1254,116558500888640),(1255,117658012532800),(1256,139102986403949),(1257,22885113960),(1258,9298185943824139755625),(1259,3383655),(1260,2941285),(1261,11400358069474808725516),(1262,1139532766012637389),(1263,1531270607113969684),(1264,131407076188334),(1265,127005875314838),(1266,1139538263033618601),(1267,2287643992258964013076),(1268,689133764974985270),(1269,905329639316308104),(1270,118761685901510),(1271,13909259409475521249300),(1272,2531625),(1273,1387154318989631508),(1274,15237433991081509568537),(1275,31240779577655527425639675988981227375052806209540),(1276,8523296573793340145704),(1277,1387141674270367780),(1278,2150183033198643116711202311913476),(1279,12581147876616525348872),(1280,1396149973036736550),(1281,12618036865012607426579),(1282,107598124629397786098835497),(1283,8412616123095850721344),(1284,1540282755446382662),(1285,1400671166997774358),(1286,26297162157928486757777430),(1287,12544240884268099321929),(1288,810733700538114069),(1289,130857723297873),(1290,8486502191785355886792),(1291,8412616116498780954676),(1292,8412616117598292582454),(1293,8634116660276118233255),(1294,11363577185613537116185),(1295,99135754459968184181399577),(1296,267426484283635815526437519368),(1297,7379400237759766667285),(1298,130849199235121),(1299,11363577184513824161817),(1300,4685855830930679390233),(1301,31435023117832309941895176),(1302,1481731012152557588),(1303,756683907134595081),(1304,93695551328666361425813529),(1305,2793753),(1306,136897519493157),(1307,31433842382078812268691464),(1308,1265559329550417942),(1309,3210116313280386637844),(1310,15975263202941212065817),(1311,187468410437652),(1312,3394583760612538630164),(1313,841868142865338988141386137620),(1314,257522057164172478927826354196),(1316,3394592769461060812820),(1317,6715326459403781218327),(1318,1265540635704983572),(1319,1396146124611698710),(1320,1261037034399662085),(1321,89464237222577360865640456),(1322,8523260544995784310824),(1323,2941225),(1324,136904768675993),(1325,7084252354570109820981),(1326,16712007833),(1327,1400652473018236948),(1328,990910679572062229),(1329,267426484283635801780595769380),(1330,127558852092039),(1331,3468379745755899019284),(1333,103367843513964111937658905),(1334,6715317451105014849557),(1336,12544348967910376710169),(1337,1544748417559986184),(1338,12544348966810663952413),(1339,2150128559605231334346751075393563),(1340,968384434092408968),(1341,963857191877664901),(1342,120411020517574),(1343,972895730301067411),(1344,9150553435095270719608),(1345,14430027926),(1346,1116958684661604383),(1347,3468402264857574031380),(1348,108202919607636520111628361),(1349,13356163207),(1350,314470321470415540720478142508),(1351,1044953874296242312),(1352,2040009),(1353,16711999704),(1354,10330568524683177787400),(1355,13208620918393929523298),(1356,389300641935207681905832873525591345864708),(1357,51177813389013529809865595747207389204),(1358,1135024764445753439),(1359,139104060407869),(1360,196264503443464),(1361,85837127803408787481796628),(1362,12281241623),(1363,3481957),(1364,16711999641),(1365,127558852329543),(1366,127558851551271),(1367,103366240837765),(1368,38551993393280761245843148327401603204),(1369,1135023662853726292),(1370,130857454608560),(1371,130857253281968),(1372,3166850113202627131669033295454382120826470417),(1373,12282355862),(1374,130857454657712),(1375,13208364209916567396390),(1376,1026940575633997924),(1377,13208332683068834390054),(1378,122060556378313),(1379,9298185943824139460677),(1380,262468981064678267941168398340),(1381,102762421323924269040902169),(1382,1265562078530797588),(1383,3394583752915957219336),(1384,15384967400829514850324),(1385,2150190453584585897409895756611588),(1386,10921224649951651635236),(1387,14647012062339038109700),(1388,12617996332616565071891),(1389,756674014751826021),(1390,1396149973036482579),(1391,106115154305174),(1392,9150553440590747844638),(1393,881444743842984925567394422825),(1394,139100838273117),(1396,1261054626988498963),(1397,27808430076882417189330964),(1399,981897982156210240),(1400,311992929939422357805041467422),(1401,11437229051169969717255),(1402,119860593524862),(1403,139102985756733),(1404,7932924193449842868350),(1405,11437260579116744433689),(1406,4464580491881843695638),(1407,12618036865013211799574),(1410,1639378441399271473),(1411,1603340298196131876),(1412,9298127387684947132540),(1413,1932057985513848840),(1414,13208337187768711176199),(1417,6896281739058667973788143892611076),(1420,12147736700),(1422,207259619721224),(1423,544992731194376200),(1424,13134568226422474448964),(1425,105565263986752),(1426,12147720299),(1427,37480722217145821701881900),(1429,7121267453655523967006),(1431,99135754491495030974652441),(1432,108312969494662),(1433,1261048030589820948),(1434,1040435979809579158),(1435,981897982155661433),(1436,169876224393236),(1437,128655813984433),(1438,8191322747112812363911),(1439,1603340298196131908),(1440,11437229051169768464409),(1441,104465886789671),(1442,70730204196258027646017668),(1443,269902968788186869195566759980),(1445,14905446628855839596585),(1446,963883583378350231),(1447,869298094457880751),(1448,972895730502393991),(1449,732917933985560745725237952520),(1450,1531274456948449348),(1451,1032535084037082625523725967380),(1452,89464348038150891455676424),(1453,127558852591655),(1455,15348159500319019548710),(1456,4685720713594532995080),(1457,70126220906306276918108296),(1458,8523368657784785150088),(1459,1117012568382709880),(1460,2941239),(1461,1878047779361161236),(1462,1896029188494884872),(1463,27808430076882417189363737),(1464,869298644079067164),(1465,15385071003414905503812),(1467,70125667467949770584162437),(1468,16711868617),(1469,8560262142083443769477),(1470,574473094970082798742581878982),(1471,65289669010057028514799751),(1472,981902380201853007),(1473,7895918079571503816727),(1474,107599010100150317097787465),(1475,12027664488512367419431),(1476,11437445232199360462895),(1477,228700096479252),(1478,104465886920727),(1479,15827720793143261036564),(1480,63140865368410444705342629295335899156),(1481,99135754586077220420763656),(1482,1044961021591658672),(1483,999917878961954969),(1484,139102986404013),(1485,131404995559591),(1486,8296352310013454361379438493581316),(1487,8486475169636828758150),(1488,16711983320),(1489,12617996332616766644255),(1491,1860038328989687830),(1492,6752265023136403062824),(1493,1040451924943102153),(1494,1035932380182200488),(1495,37480722203628425615786021),(1497,272378244514564324466885181462),(1498,10810269458237556883522),(1499,12654934865557425012774),(1500,267426484283635822124312592404),(1501,990910679707410633),(1502,11437553330685045162015),(1503,12617964804669589348377),(1504,3088695),(1505,1387141674270367764),(1506,1261048029516054545),(1507,12617982821817683009561),(1508,9187528000683587739782),(1509,1261037034668236822),(1510,11363757329598631878676),(1511,1535760461839351828),(1512,20871848040),(1513,118761685901462),(1515,122060556394697),(1516,206716306792489),(1517,36875853429412795251048468),(1518,1071984270166843593),(1520,1031427680908943508),(1521,11363577191111095369757),(1523,586853704731496090487578239174),(1524,27918278760),(1526,92367097438248),(1527,8560329700476840386693),(1528,626467785988623755684253057200),(1529,15680200877151237996552),(1530,15385134050509878386741),(1531,139102919516314),(1532,105561505865792),(1534,25692699239116721896177684),(1535,16711876777),(1536,11437553318590417354774),(1537,1261055726500126728),(1540,11363464595622852796441),(1541,9150634525732254580777),(1543,8560329682331811217544),(1544,2576128490155799620174094440783916),(1545,10330568541177865740313),(1546,15089819494550180372486),(1547,981901280825409620),(1548,252559716987521837668862312452),(1549,8486529194685113376822),(1550,71335183682455599869984942),(1551,7383678546517717019819654160678953),(1553,138555176222820),(1554,981897982155882520),(1555,1053962173599522951),(1556,103374594981762692249214998),(1557,15237433991081979469849),(1558,1040457421293019305),(1559,13909236889828251287559),(1561,18858582120),(1562,544992731194376212),(1563,3468379745757912309780),(1564,1139541563179376841),(1565,107598235323386772274618404),(1566,262470492037476332790507159556),(1567,4464580486930148565014),(1568,20737630312),(1569,15385156568508619440178),(1570,999917878961954963),(1571,4464580490782197825556),(1572,8560104498502420471974),(1573,70126220897290830721892486),(1574,1139538264443191472),(1575,16712007893),(1576,8560081978854747472005),(1577,1139538264443134128),(1578,574473396647973219810510053400),(1579,16711868585),(1580,11363649242107862130708),(1581,1044931881915957381),(1582,64080447956958928911794201),(1583,7822122094977765023765),(1584,954848886466486293),(1585,12618144951404268740681),(1587,3468379745756301697044),(1588,1044962121572753543),(1589,1067465272343003277),(1590,17614096571487847391846150224063021060),(1591,11437373172956055117849),(1592,12618144951404268347417),(1594,299612925305028687671979221012),(1595,106115086336028),(1598,89464348029142593159110664),(1601,118209782268057),(1602,4464580466589988864008),(1603,11437445230550093045801),(1604,10330559516384411435016),(1607,1932073379146440726),(1608,1391641423861981206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2714885,get4 s2714885 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2714885 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29d432086470355 0x11bc30687991322 0x12620bac09f02ea 0x1a0c21e850b0222) (w 0x11bc60a800707fe 0x1e06580dd0352 0x44617982ed02d1 0x6ae48089991305)) (q (w 0x18f2064c0c901b1 0x42456e40d98c06 0x9b62778af484d3 0xcaa11dc1fd0475) (w 0x7f4189427383fa 0xa3e0fe831484ef 0x1dba12ac1fd04a9 0x7f400642bf83fa))) (q (q (w 0x460fe8010801b 0x2cea009c1fd0025 0x7f45a242c183fa 0xbb60fe899e8587) (w 0x309a177c1fd10a5 0x7f450d42f383fa 0x92615a824883fb 0xad60cf81910fc9)) (q (w 0x169a188c00d0ec1 0x80c00283138c82 0xd0c57843158c8e 0x6c2195cc11135a) (w 0xc0e0850d056a 0xc54101800502ea 0x5d418a81c08007 0x32424240058406)))) (q (q (q (w 0xc561d1841082eb 0xe00186450009 0x1d72002c0130ea1 0xcce00680130022) (w 0x27e001809f0fd1 0xce642481911199 0x170205dc14b0175 0x179c1f6829d085a)) (q (w 0xa7615384670b2e 0x255414e83a30931 0x14c033872d1202 0x33c19187e10906) (w 0x11bc0cd88270342 0x201c46680ff100e 0xc8e04f852f0672 0x1fbc19cc0d5188d))) (q (q (w 0xce440343439106 0x11bc191834d9136 0xd8e1578c2e8647 0xc8a1bcc97b15fd) (w 0x165c5474323833e 0xc8c46643d380f2 0x66c0c888088647 0x33c5b88be087c3)) (q (w 0xc8c06188071256 0xc8e2378c47013e 0xc4600980110621 0x67c23783230699) (w 0x6444244323919a 0x11bc301834c87eb 0x4c39343238646 0x67c1914419801a))))) (q (q (q (q (w 0x14ac2a04323919a 0x220406a87ec883f 0x1f9406a882c8883 0x1346586826e899f) (w 0x300c32e803d0931 0xf623780c701fe 0x1e6c13482190931 0x2bc41ff833b021a)) (q (w 0x3400880048433 0x9a64778322800b 0xc0e17f83030d99 0x151a191c4c5067d) (w 0xeb424c44d38b66 0xf4e26283d289ab 0x9a2274c52b0a85 0x36c3f542698c06))) (q (q (w 0x1fea2d3ca110fc6 0x43c26a45b181aa 0x9060ca82408b93 0x4ca2f4c59705bd) (w 0x1e644c8848301b6 0x9a41a6889b0c1a 0x2efc3f1413388de 0x13140a342699022)) (q (w 0xe8c191414780f2 0x3241c38484869b 0x11bc2e484cd0432 0x34c01e40c989ca) (w 0x13341ff8af1127e 0x114c294403d8266 0x185607f81388433 0x185e14b829f0475)))) (q (q (q (w 0x20c230dc0ff1795 0x20ba30ec1890336 0x67c32d46238322 0x135608584d48c7b) (w 0x1214163838704ad 0xffc23784d5000e 0x8a2003c1a90a16 0x8ea12bc13309ce)) (q (w 0x9ba1abc35906ae 0x95c0cb426f8a56 0x95e6168932832f 0x70406a893f07e9) (w 0x7064038197119a 0x19921acc1971631 0x65c4a282b9071a 0x11bc06a848511da))) (q (q (w 0xae630687991322 0xd9412380a50115 0xb9c0a9833102ce 0x194c0fa86710d26) (w 0xb342a6801b1266 0xc142f882b1027e 0x40c07c82b917c6 0x10f4221849901e6)) (q (w 0x24fc242841d007a 0x275c1ac889b01aa 0x19a434e899112aa 0x1e643cb86ff0d22) (w 0x201c0e0860d0f42 0x21fc09984cd08de 0xf645a88ed0006 0x139418280070355)))))) (q (q (q (q (q (w 0x62c0ca8849104e 0x4c426684db0a06 0x1e644c887a10cd2 0x226c306879712aa) (w 0x4cc01e846906b2 0xf64f18932800f 0x1a444af80d50119 0x2514403860d0f42)) (q (w 0xcfa046c007032e 0x12644cc89010746 0x1bb44c889550192 0x18343d087990f2e) (w 0x2124413850b021a 0x67c0c58195119a 0xc43f813308de 0x1e046800711da))) (q (q (w 0x16241c689f71185 0x23645d846f0b22 0x1fb2064c10515f9 0x139c409413394da) (w 0x65e1bf83d282cf 0x6ae23385970bc9 0x11bc1d2809d02e9 0x94138409d89be)) (q (w 0x2ee15980ba82eb 0x22ea0e0c9e31185 0x4420c42478646 0xcfe1a8823a8573) (w 0x2caa1acc36f169e 0x22d457e80f301fe 0x233400388070192 0x30f220cc8cd033e)))) (q (q (q (w 0xeac01e4443871a 0x13363238418807b 0x107426f801b13ed 0x33c2428483027e) (w 0x23b42378189104e 0x13362668b1889ab 0x95c46a45919136 0x95e1d183d10756)) (q (w 0x255407f84d51091 0x1a443cc89910f2e 0x2bf4081860d0f42 0x228226ac007100e) (w 0x240426a89330b12 0x354242837f04ae 0x26444aa84950b22 0x1e843cc87970d22))) (q (q (w 0x201c06488b50c1a 0xc43f800708de 0xd361a6849484af 0x95c08681831091) (w 0x1c57e80db104e 0x24020c1c4cd1136 0x60c45a8147007a 0x95c001887f0186)) (q (w 0x255424a8afd01e6 0x1c237860d0f2e 0xc191887e807b 0x255424a83a304ae) (w 0x1c237860d0f2e 0x191c05540079202 0x121400383d111aa 0x18343cc8991007a))))) (q (q (q (q (w 0x7a2003c46f0832 0xb4c003403d84d6 0xb82055c00310c6 0x1904003414783ea) (w 0x7a630188248307 0x2e212bc1ed05c1 0x1c28680b98306 0xb4c210888285a7)) (q (w 0x7a2169c0070a1a 0x60c18f80cf0336 0x7b40fa89e083d3 0x6ac4f5829d0833) (w 0x14c09b429d854e 0x22cc3038ac7053a 0x1a444c884850c06 0x3fc4a487410e76))) (q (q (w 0x2ac05c846f063e 0x2e616981e90306 0x25414ec4430ff5 0x12144d4814b0132) (w 0x139426f817902fa 0x2a1c353899109b6 0xd2408687410e76 0xad43df87e31746)) (q (w 0x20140d0819b0642 0x2e416880c9025e 0x1c23781e90306 0x60c591409585a6) (w 0x169a04ac0950133 0x5e644180b98336 0x6ac4f584190d8d 0x19c1bf88890b2e)))) (q (q (q (w 0xa9c09b848500a6 0x1d0439d86911322 0x64441680ff1292 0x22040bc81a10f8e) (w 0x25444187eb0192 0x256055846f05a6 0x2544e58099033e 0x2661a9833e812b)) (q (w 0x31b2055c5a91441 0x34c32e4137870e 0xe140c24179818e 0x202c137417d890a) (w 0x310a0f4c7fb0ffa 0x191404a426f8826 0x67c4184095800e 0x278c0c888c285a7))) (q (q (w 0x19140c582d2863f 0x133a19fc0070a1a 0x106615e85a70312 0x143404a846f10d6) (w 0xc7a221c33f000e 0x36c120431f8756 0x133e0c887ee899b 0xb4a26ac645000d)) (q (w 0x6c52842d38c8a 0x2541028185124a 0x141420e83ff08fa 0x1a441b980070a12) (w 0x25543cc89910f42 0x1f92102c60d0f2e 0x143426a8205099e 0x81619f8443000e))))))) (q (q (q (q (q (q (w 0x14343f28645099d 0x2541028339000e 0x18f2102c33f08de 0x1c322809501b6) (w 0x67c32281c0867f 0x91a0e0c0f30756 0x7060e08247833e 0x1cb41d189551292)) (q (w 0x191419f8485130e 0xcfe102800708de 0x110e322819f1139 0x1fba19fc33f000e) (w 0x35426ac5a70336 0x19144358591857a 0xcfc04a800708de 0xb4c08b831e867f))) (q (q (w 0xeb431e809d0176 0x191423e837308de 0x1d0439d8991048e 0x7041d186451292) (w 0x99205dc6450746 0x67c08bc6450b9a 0xf4c45d41c187a2 0x26440e0819f048f)) (q (w 0x191405d84950e76 0x81404a800708de 0x2ee19f847d06fe 0x1fbc40980ff0c39) (w 0x22ec04688008383 0xe8c1b9837f0fde 0xa72046c46f092a 0x1ff408385b30762)))) (q (q (q (w 0x278c2cb87e505be 0x20143fa84cf054e 0xa7602080f306e6 0x64441b85971001) (w 0xdfc046829d01fe 0x11bc24a80410746 0x45a046c4df0083 0x3fc1f0411793a6)) (q (w 0x1252169c66d15fa 0x1e5c57e89550076 0xb4c26f806d0c1a 0xf441c38385022e) (w 0x1c20e847d08de 0x7d43f887fc8077 0x75410e411783ae 0x255402042d398b6))) (q (q (w 0x137c3d087970d22 0x11f400181c10c1a 0x278c0f44041883a 0x125435d873d0e86) (w 0x41c085829d0cb2 0x1f9426f852f071a 0x11bc267866d00da 0x3cc20e83730006)) (q (w 0x191401d8afd0082 0x60c19f80bb000e 0x234404406d840a 0x1a444aa819b0322) (w 0x183407f87a10f2e 0xec57e804100da 0x1c00180bb0c8a 0x107423e8183040a))))) (q (q (q (q (w 0x17fc50c403b867e 0xec459833f07a2 0x65c19f40418306 0x10601d80411146) (w 0x1c32281911139 0x1fb457e80ff105e 0xee102803b0082 0x120c06d86450c79)) (q (w 0x25401d800713a6 0x14ac463404188de 0x170c3fd85a9022e 0x165c0d58c5505be) (w 0x278c3fe83ab0fea 0x25544eb8aa7092a 0x2a1c396873301e6 0xd0c15385910906))) (q (q (w 0xaf400380410c8a 0x25401d8339040a 0x110c3f6404188de 0x11bc01d83390082) (w 0x219a01dc095000e 0xec04f8645033e 0x9ba001c0070006 0xe1c1c281370cba)) (q (w 0x10612084d48077 0x10740128537071d 0x102036c4850592 0x90420c404181b6) (w 0xeac04e803b090a 0x11bc1b182af18c6 0x1e644c882d1025e 0x1c3d086ed0fe6)))) (q (q (q (w 0x18343cb89551412 0x2541028afd0212 0xaf4020403b8006 0x78c15a81ea8083) (w 0x194c31a86cb1402 0x94122871d0492 0xb24163806d06fe 0xabc2378041090a)) (q (w 0xe8c4c882d1025e 0x1e6423783630076 0x1e8437687f30cd2 0x282406480070c8a) (w 0x424306879712aa 0xc04a820515fa 0xec02084828077 0x1fcc32282050192))) (q (q (w 0x1e843cc86ed1322 0x1c04a80030c1a 0x1904592400388de 0xc49e80031126) (w 0xee0c988c4800f 0xec020c2150005 0x35406d87ff1042 0x1ffa003c003000e)) (q (w 0x6440cf8841127e 0x139c18687308077 0xec462406d94ea 0xe00180070082) (w 0x157a003ca911111 0xf7201dc5871896 0x33c40140418e2e 0x2a2c2af408d9046)))))) (q (q (q (q (q (w 0x130c4c740958076 0x209c0678806813b 0x117c1cb83ea813f 0x32620e82868177) (w 0x13941c580891329 0x45e2e8855a8213 0x11bc2428a3312bd 0x64e5db8bbe8307)) (q (w 0x283a0e0c18b1005 0x6120f1c46f06f2 0x1bac4c8868f0e7e 0x101428d41e98dce) (w 0x119c29483a10892 0xe820f5c3d30646 0x7ae1e981eb09ee 0x284a102c4c717fd))) (q (q (w 0xeac54483d90b86 0xec00481d4842b 0x906110822304a2 0x882124c9c108fd) (w 0xc9c44142218b2a 0x1c641ef4251901e 0xa1e32188c884df 0xc14ec6431285)) (q (w 0xce60cf88c8863f 0x200c4b88003063e 0x232218fc5fd0006 0x139c411819b053a) (w 0x1434543433f8006 0x66c046897f01fe 0x250c09886431192 0xc4b88003067e)))) (q (q (q (w 0x2dca18fc31f0bfa 0x16a4124433f8c4e 0x275c1c2852b042a 0x283c39987190e5a) (w 0xe542a3424988de 0xcfc39d43438b6a 0x22440fa8094867f 0x203c44784e70492)) (q (w 0x1654248819b0bf2 0xc44b809d1112 0x1b5c2868420812b 0x25444081050336) (w 0x225c2ca8a5d0fd6 0x226c32188830006 0x2bfa04ac31f1132 0x11bc29581e3067e))) (q (q (w 0x8ec0fe8116867f 0x225c2fb809483fb 0x217a04ac003063e 0x2bfc39c873b1322) (w 0xc7e295838508de 0x319a1b1c0590275 0xde62488847153a 0x255434789c90309)) (q (w 0x254c0c2c6d90dc2 0xee0fa803a871f 0x208a1c7c105071d 0x23da1d6c0db032a) (w 0xb321efc5870b32 0x26ec5f144199672 0x11f629b84848887 0x250223fc77d0b5d))))) (q (q (q (q (w 0x135600184cf8c86 0xc7c0f186250a7d 0x1cec4a5852b070a 0x250a0f1c46f15fe) (w 0xc7e00188c909aa 0x110e157844314e9 0x12541d589e3125d 0x14de0cf880289ab)) (q (w 0x16be18f85918006 0x139c2e6c19b1045 0x3fc2868a870c3b 0xc4a18191108a) (w 0x179a313c09501aa 0x189c4a0446188c2 0xc7e2d7831f0006 0x16be3f78643100d))) (q (q (w 0x189e4f181210075 0x124446082491186 0x22ea31ac5f90b2a 0x189c499465b8c86) (w 0x17c45dc85a9042a 0x1c145fe87170ee2 0x24ac46a8901060e 0x16542378491119a)) (q (w 0x18d233ac0d50bf2 0xc7c33a864302ce 0x190c3f74167812a 0x14345d3872c8c6b) (w 0x190c4188a4301fe 0x25431a80d508de 0x3fc3828b8a8cf3 0x212446a80d5060e)))) (q (q (q (w 0x27433c8807119a 0xc7c10280950bf2 0x2ff41c281848cf3 0xabc06a846f12a6) (w 0x8142d74185820a 0x190c33a45af863e 0x2542d7831f013a 0x19fe32188b48ceb)) (q (w 0x110c340c643104d 0x25423786750cfe 0x59c45d44438312 0x1a44609889d013a) (w 0x110c4098a750e6e 0xc7c04a846f0312 0x2ee20b3c6790b5e 0x85629582150b52))) (q (q (w 0x275c38c86271262 0x2b1c242872d0e66 0x308c2fc809d11fe 0x110e2ca846f0922) (w 0x22cc082833d12b9 0x3544a283790886 0x25418f8205100a 0x110e4da8be286f3)) (q (w 0x59e0b383791195 0x9021bcc5870c21 0x161c0fa803b14ca 0xe3e06a838e8483) (w 0x255416c8aad177d 0x9062fc82408b5f 0x179a19dc33b12b9 0x8143fe46278b6e)))))))) (q (q (q (q (q (q (q (w 0x139c2ca82488ceb 0x19e60cf819b0fc6 0x19d233fc97917fd 0x19fc1e886790482) (w 0x19e615e80030922 0x1f8c273830d090d 0x184c0cd82bd0b4e 0x201c157838508de)) (q (w 0x19e42c38a5d0fda 0x19fe52e87ec890f 0x1842243c4870ce9 0xc243897907be) (w 0x121e27387e287bf 0x1f942ca8249030e 0x19e40cf87ed021a 0xc7a0f1c3df03c6))) (q (q (w 0xc0f1897917fe 0x78e18f8167012a 0x1584124c5a90d59 0x139c186806d1536) (w 0x2a9c38c87370cd2 0xf7e1c284850e66 0x1586120819b103d 0xe8c33acb5b05b1)) (q (w 0x207c13482af020a 0x1cdc37681311022 0x1584134c72d12aa 0x121415e861307be) (w 0xa9c06a846f070a 0xf7e1e884910b2a 0x124415e82411265 0xc34134456187a2)))) (q (q (q (w 0xf7c2b088b512a6 0xe1424287370cd2 0x8542ca80d508de 0x1cb44eb85950336) (w 0xe1424287330e32 0xc7c0b380d508de 0x174a10ac09503c6 0x177c2f386a308ba)) (q (w 0x184c03685a904d3 0x228c120890107bf 0xc3439b866912a6 0x12440cd881714ea) (w 0x165415382bd08de 0x78c18f8167013a 0x1fea0f1c215012a 0x24aa10ac5f9040a))) (q (q (w 0x85418f45618bf2 0x29743fd421583c6 0x165415383de8cf3 0x1244120819b103a) (w 0xf821efc2bd08de 0x61416b830d0692 0x22a4157810503d2 0xf4406a88db07be)) (q (w 0x78c18f81670bf2 0x23d20c2c095042a 0xc7c0c285f9013a 0x78c18f856103c6) (w 0x78e1028804830b 0x25d210ac185063e 0x1244120893114d6 0xf7e04e88ff06be))))) (q (q (q (q (w 0x25541ef8c131165 0xaf439b872d0d22 0x12142fc8ac687bf 0x59c237809d07be) (w 0x85406a8185063e 0x59e0c28945012a 0x6161da83b11879 0x252210ac4430dcd)) (q (w 0x2a14422431f8f9e 0xf7e00188030316 0xc40183ad0129 0x13bc27b87a68887) (w 0x1a9e1578c008d07 0xdfc1c283d311f9 0x252439d8991090a 0x200c221800308de))) (q (q (w 0x200a356c00307be 0x255426a43ad875a 0x11bc1c284850e5a 0x1cb44aa834c89ab) (w 0x65e0cb846f090a 0x3cc26a834d91fa 0x70442246af8006 0x1abc458810d0d67)) (q (w 0x1ab400183df1006 0x17fc49343df8886 0xc0b383df0887 0x1ab61538c4c87bf) (w 0x250c357c50d18cd 0x3540c486b7908a 0x1ae6001809507be 0xcdc367828b06c9)))) (q (q (q (w 0x26d437e80c512a2 0xc1406a86890d1e 0x4fc02e89248517 0xffc364828b0272) (w 0xc1406a846f0212 0x1f7235ec5050a12 0x208c47286bd031e 0x1b1e0fa82e68d7b)) (q (w 0x1c14366c0670cd5 0x1b3e18280d5070a 0x2494145805d14a1 0xc1408483ff0d92) (w 0x8ea084c46f01aa 0xb9c26c81ed02b2 0x1b1c2e9428b86ae 0x165c61c8855052e))) (q (q (w 0x1e9c28a828a8d8f 0x165c4f283570d8e 0xcdc1b2428b88ce 0x4fc062816b014a) (w 0x1bfc34886690d3a 0x120c42787370cb2 0x422052c30501aa 0x136c26f828b086a)) (q (w 0x1f7436788fd014a 0x3cc07c8103031e 0x11bc4a186bd14ce 0x25406a88e502ce) (w 0xf7c00186b91046 0xf7c06a80030d6e 0xd5c173428b812a 0xc14588b0866f)))))) (q (q (q (q (q (w 0x2b440ba82cc8517 0x59a0bac9b51322 0xa2e001828b0886 0xabc5f186db1825) (w 0xcec0c488448d73 0xcee35c8823020a 0x2541ef80030516 0x3540c886b68517)) (q (w 0xa2c464809507be 0x16ec1ac40958006 0xf7e3188359854e 0x290434480c916d5) (w 0x5440bf40c98272 0x2542fb816682a3 0x59e06d8826812b 0x2da0bfc4c91339))) (q (q (w 0xe144df44c993ae 0x26f424146b9836a 0x15fc2c589208d8f 0x1b3e54888a28d93) (w 0x1db43b186c50991 0xabc29581b50a82 0x15062f889c28993 0x6d450e46b98d72)) (q (w 0x1b5e37381e9136a 0x1bbe06a810518de 0x1ae2378ca731291 0x20fa35cc1b5070a) (w 0xdcc09b46f38322 0x14341a4831e826f 0xb843978bac863f 0x1bfe12587a28dfb)))) (q (q (q (w 0x41415786d705b1 0x252c2d487868daf 0x1d0439d86310cd2 0x11bc543849709b6) (w 0x1c2633482cc8e03 0x1c044a482fd0e82 0x2bdc3c34701836a 0x35436b470b859a)) (q (w 0x15762e7855c8daf 0x264450e853b0909 0x25243a0873b0cd2 0x1c8e06a846f020a) (w 0x2efa392c6db0275 0x1b9c39d82d90a96 0x41423782af17ea 0x1c9e2e785e48a97))) (q (q (w 0x164218fc10d063d 0xabc18f45918bee 0x14de2fb85368e57 0x19ca397c5750885) (w 0x1fb2398c7e90ae6 0x174415f83590e56 0xa9c15a82df0356 0x1d1e04c82e08e73)) (q (w 0x1fd439885630e71 0x201c2c885370ffa 0x1ce62b18ab48e63 0x1ce2398c19f0e61) (w 0x24aa39cc2c10ba2 0x1d3e2ff874b95b6 0x1d4e447857310c5 0x21ca06cc73101b1))))) (q (q (q (q (w 0x67c3fd47318bfe 0x17fc46e47578bfe 0x1dbe2b887568ec3 0x44e04c811305c5) (w 0x14dc2c8876f01b1 0x1d0c43c80b681b3 0x1b9c374894b0d86 0x164615781b50a56)) (q (w 0x1d5a3b7c5ff1079 0x36429b80030aca 0x21b4629887281b3 0x5ac0448ab88a6f) (w 0x120c57287868eaf 0x1df64da89911296 0x1dfe06a86af12fd 0x26bc2fb80d91286))) (q (q (w 0x3643bf88968f07 0x77c36b477f8bee 0x77623381dc8daf 0x289c36a82b304e1) (w 0x15c10786691322 0x1bc43a0873b00c2 0xc2b9846f1292 0x17fc454405781aa)) (q (w 0x1b560c8876e84e3 0xc02b80ff0ae6 0x80c2ff875280af 0x15e00180570c06) (w 0x15c3b7c50d0da9 0x80c3a780030ae6 0x35453340578006 0x8be02b822f0f0f)))) (q (q (q (w 0x3fc311835905bd 0x1c8c15385630f0e 0x11c03e47878006 0x6844f1822318b6) (w 0x1e1c47b89f911c6 0x158c098852f0e46 0x9c23c3c2a70006 0x158c16f8359186e)) (q (w 0x1e2615380d50006 0x1d12113c787044e 0x1e1e009800d0022 0x26a42f384ef08ba) (w 0x1e2442a88f50b66 0x8bc15382270aca 0x89e02b80030ac6 0xd64440834f186d))) (q (q (w 0x218c44482a705be 0x15c0018563044e 0x3fc31142278c06 0x1594499422f820a) (w 0x1b9c298871c8f13 0x18ec3198c6f13ce 0xc23782af020a 0xd3c28684210a63)) (q (w 0x14341154421844e 0x18c429285e68f37 0x1e6c153862306b2 0x15c00185630842) (w 0x1b5430182270a1a 0x21fa210c2270a1a 0x3643c1842100ae 0x23441c581828dab))))))) (q (q (q (q (q (q (w 0xfd4168812f127a 0x187c32587bb069e 0x1e0c06c8421044e 0xd6416f89008307) (w 0x158c0c182a7116a 0x3643c184210006 0x108433241838daa 0x180c06c87830306)) (q (w 0x21b439c88748307 0x17440d542278aca 0xfd64448891069f 0x108600185650e46) (w 0x22aa325c7090f41 0xb4a1a7c8e3069e 0x10841a742d383da 0x158c29782d30aca))) (q (q (w 0x14c41fa44218006 0xc2b2852f069e 0x89c17682d30842 0x284400185630a5e) (w 0x158c1608536844f 0x774447434f8006 0x1d0433489531112 0x22a21fac1051292)) (q (w 0x774451442185a6 0x3cc02986f08a6f 0x9fc29b89c50446 0x10842d985df0502) (w 0x2844001856307ea 0x248c1c7888e87eb 0x23da332c2d1025e 0x16842a546d583ba)))) (q (q (q (w 0xb440978003071e 0xe3c0ee8888871f 0x16cc2ef85d10daa 0xc2b186330cca) (w 0x2c40ee807c871f 0x27141118c5b008e 0x14dc2f3809903da 0xfd41c784210b66)) (q (w 0x2c600185630262 0x2c21c7c6db0599 0xafc113834f05da 0xc9c18b832505fa) (w 0x257a058c0570642 0x89e4a986e10d1e 0xbb4169889b116a 0xc2b1852f0e9e))) (q (q (w 0x2844113889a85a7 0xd3e17e8321064e 0xbb421081dd1201 0xafc169834f10fe) (w 0xbf402b80030ac6 0xc9c5088317064a 0x1e0c0c180b10642 0x15d435c405781b2)) (q (w 0xf5c1ea89868163 0x60e08280030de2 0x1b9c0f485a10e39 0x60c31d863318de) (w 0x15c423780d5055e 0xb4409781050006 0xb4e2ff89b28307 0x3cc07f89e30de5))))) (q (q (q (q (w 0x1cc42b5827114ce 0x1dbc00185710aee 0x15c416980d50306 0xf4406c877f0006) (w 0x250a06cc60300ae 0x1d8400141838bee 0x15c1e880d90f06 0x36606a822680af)) (q (w 0x15cc113c5ff1181 0x20c40c587ee84e3 0xb4e02b88830e56 0xa7c0ea8035048d) (w 0x230c0fa8c0f0446 0xc2b1852f0aca 0x219c11388bb00f2 0x9c4169889d0fde))) (q (q (w 0x15c2fb88c90006 0xc2988722848f 0x564094431781aa 0xb9c17d8aef02b6) (w 0x18fc31883310b72 0x289c24185ed09b6 0x1cfc33489910f6a 0x125429d87410e76)) (q (w 0xe8c1e2823b130e 0x157c08b85c30b9e 0x158c23784910ab6 0x159446180d50262) (w 0x232418b889d0006 0x1572193c5f700ae 0x13dc577434f877e 0x136457743d589de)))) (q (q (q (w 0xf5431885b90302 0x14344188337069e 0x119c4f283270a06 0x230c18b889d14aa) (w 0x219c44185630aca 0x17dc464800304e2 0x89c12380571176 0x15c4113424780ae)) (q (w 0x23240018247062f 0xb82123c0570bee 0x2954111861705ea 0x1fbc03c82d3113a) (w 0x91c13888670ac6 0xc2b288c31176 0x1e602b85f71192 0x2b44169c53b0599))) (q (q (w 0xc9e3a0873b0cd2 0x3cc07f83371061 0x12641d187b2869f 0x119c4f28327069e) (w 0x35406c889d14aa 0x11bc2b288c300f2 0x9c443388830ac6 0xbf42fb88c90006)) (q (w 0x89c02b88bb048e 0xc18b88cd00ae 0x15e02b85f71192 0x15a03cc45b0e4d) (w 0x173c57a40578c06 0x15fc2c088fc844f 0x12540c486bc848f 0x21141bf89431142)))))) (q (q (q (q (q (w 0x1a3c4e48615090a 0xb3436c86e112aa 0x24d4123846f01aa 0x1f72138c1b500ae) (w 0x36c37d8291033a 0x65442288230682 0x200c44b82fd0382 0xd3e0ab84d8862f)) (q (w 0xd3a1ebc5cf17b9 0x1abc11d88450a2a 0x18c43d380d50b76 0x65427d89b91006) (w 0x12521fac5f7135e 0x1214286837f062a 0x7044aa89c9108a 0x9c436c86e112f2))) (q (q (w 0x208c06d8305059a 0x15c23781f907ea 0xf5c4a189af036a 0xc5612385f711fa) (w 0xcf439586ef0d65 0x239449a83151162 0x17dc4a189af00ae 0xbf41388316862b)) (q (w 0x6d447e8057062a 0x249c2fb8943135e 0x2e7408c42718bee 0x1ccc1598669154e) (w 0xe3424186c70e6e 0x6d429589c30716 0x4662b480d508de 0x107a18ac591190d)))) (q (q (q (w 0xfd655383178ad2 0x19645698b4b14c5 0x13ac51382ff0566 0xc5c3b68669059a) (w 0x46426d86310b52 0x14ac4e1838d0c3e 0x1b040da873b007e 0x15a423780570efa)) (q (w 0x137c30c8694807f 0x1c0424a8107030a 0x2114411850d060a 0xfc40181c1032a) (w 0x270c39d838d0716 0x239449a846f0efa 0x14ac2b481b500ae 0x46606a83ac807f))) (q (q (w 0xd5c5a1403f807e 0x307c582823d0422 0x6d407989250f02 0x1abc42281390ad2) (w 0xe2c1c688e50c3e 0x15a4295846f1386 0x84644b81b5062e 0xd043ee82910df5)) (q (w 0x200c0e08845033a 0x1b0c553868f0422 0x15c16686df0dc2 0x60c01f82fd036a) (w 0x225c4938271125e 0x17dc44b81190bee 0x16443d586b2807f 0xfc45886d7055e))))) (q (q (q (q (w 0x225c493892f0ad2 0x9c42fb893511ca 0x21b201fc5ff00ae 0xfe01f887b1522) (w 0x110c23781190161 0xfc2fb889710f6 0x2c60328a36807f 0x125a0c1c6590605)) (q (w 0xbd419641c18eca 0x8f61578be28423 0x31aa138c1af0589 0x12bc5d542c58862) (w 0xbfe2c6834285eb 0xf5a196c56910b1 0xddc56443438b02 0xeb623a8bc686af))) (q (q (w 0x27f21ebc57515c5 0xdd4387441f86e6 0x6161ba81848843 0x24fa0eec1dd17e1) (w 0x15a426444eb819a 0x2de0da80b68993 0x2a220f5c4c503d5 0xe141f245318ace)) (q (w 0x14de06786ae87cb 0x4fa2a5c06b1529 0xfd436f455d80ce 0x275c36180b687eb) (w 0x6160c285508b23 0x1f7405284df0211 0x3e408183b1031e 0x1af41938a67092a)))) (q (q (q (w 0x24d414588e508de 0x6244118305125e 0x15c01f86af108a 0x110c2fb88971006) (w 0x299a052c9430bee 0x62419b86bd01e6 0x7d44a186af108a 0x24d402b833b1162)) (q (w 0x249c05285f71006 0x158c23389e50bfe 0xfc49a80570516 0xcda052c5f7112e) (w 0x11b423c8a6701e6 0x15740c487dd0d7a 0x1cdc497869103ea 0x158c23789190ace))) (q (q (w 0x24d440180570516 0x225c22185f71286 0x17dc05288fd007e 0x15c2fb833a814b) (w 0x22c405286b68213 0x17dc44b88030212 0x2e9a084c18b014b 0x246426a872d01e6)) (q (w 0x294458834d08de 0x21144a1850d007e 0x2d3201fc5f70212 0x15f461689e30896) (w 0x1cac01f8442814b 0x225c08488451286 0x154201fc6030bee 0x6cc164410996d2))))))))) (q (q (q (q (q (q (q (q (w 0x64c2f88a0c8517 0x288c3fa4193820a 0x1fa4067880c8593 0x4340e08bbc864f) (w 0x59c44d41c18a1a 0xd3606d881e8677 0xec644180db1025 0xbba23cc5bf0019)) (q (w 0x46401f42ef8b72 0x180c2fb88970bee 0x4663c9886c807f 0x106c439856510e9) (w 0x4642b888728837 0x15b449941198f26 0x19143a544d590fe 0x17fc01f80570006))) (q (q (w 0x3540ca88068afb 0x4e22d9c89b0676 0x12622dfc7410d22 0x3cc40385bf1556) (w 0x11bc0fa83370316 0x158c2be846713ca 0x25722dfc03f0006 0xd8608280d906c2)) (q (w 0x16fc45a8457100e 0x201a22bc05702e2 0x12120cbc19718ce 0x26d44c8830505a6) (w 0x3fc30a86890192 0xe5c13640c988de 0xf4c0f58529077e 0x32440384c50646)))) (q (q (q (w 0x65c281850b0a0e 0x119c2d984571092 0x24f447688dd1136 0x11ec30f84911256) (w 0xfc02b857d0006 0x65e3c4892a8193 0x7ae44785651121 0xfc00180c9032d)) (q (w 0x17fc01f80570c8a 0x326090875480af 0x9b63fd85650ff9 0x23da02bc60300ad) (w 0x2482169c5710aca 0xb4e16988f50ad6 0x3ba191c0131069 0x252c38540ef832a))) (q (q (w 0x4e21cbc1b5136a 0x253409c43d392c6 0xb340dd879488af 0x26d45ab40c5818a) (w 0x141e1cb866a898b 0x1312019c033091d 0x13dc60b450b8ae6 0x1943e1457d89de)) (q (w 0x1eca2d9c0ff1056 0xee2c3803b009e 0x87462d825903a9 0x9be137868c8b7f) (w 0x185e15383590bcd 0xb1a062c3030189 0x38c47343038562 0x18ce14882168c33))))) (q (q (q (q (w 0x20621fdc65107f5 0x41452546658336 0x193433e80de8d2b 0x42c45c40df8352) (w 0x764500467d8ca6 0x43c5794347868e 0x1e3c53082cc821f 0x1ace4f882cc8d5f)) (q (w 0xdbc2f385bb0131 0x4e436d8bc28d6f 0x25544b282c68d73 0x4e43448687136a) (w 0x1b1e0eb85be8d7b 0x116e2cb845b0c2d 0x31bc36acc8f0dd5 0x282c4b346d7821a))) (q (q (w 0x30a2377c349021a 0x1e843cb86ed12aa 0x19c47e46f18c1a 0x8d41ae46f38fba) (w 0x94c2f1435d8466 0x4143f242538b76 0xd2436b4701821a 0x19a40108c588daf)) (q (w 0x132418b876d0d8a 0x77c1578569036a 0x9be137813e8043 0x13265618a5714a5) (w 0x422384c38f027d 0x17cc50682d90bde 0xe5c5f441098326 0x1c2e5e88a008327)))) (q (q (q (w 0x143408683490de1 0xf4e28683d2821b 0x6de0db83890a85 0x275c24d8aa51585) (w 0x1ae22a1c3ab12aa 0x143437746f1820a 0x9ce13981a28ddf 0x77c1d581050211)) (q (w 0x3ae05e80ea8213 0x1c3e25d845f0a51 0x152a391ca5f18dd 0x174c2f14727949a) (w 0x243427586648e73 0x1d3e02b86010fee 0x1d3c3b0c1911071 0x1d3e0cf80570c02))) (q (q (w 0x241447885711356 0x1d963008057121a 0x22f43b7c6451221 0x15c48687650efb) (w 0x4223b2c5f70c02 0x17fc3b241098ade 0x1dfe0d087d28ecb 0x17dc48685730e9d)) (q (w 0x180402b886f120a 0x1df42ff80571356 0x24323a7c0570c02 0x18043b2874f1522) (w 0x1b1c3f8474f80ae 0xaf4306879713ae 0x24142b28597054e 0x20e408688a48d8f)))))) (q (q (q (q (q (w 0x222c19081910d6e 0x119c48285650d8e 0x6ac2e1859705be 0x244432288bd054e) (w 0x15c30087650e9e 0x20e436b8664821b 0xafc1ac88a50322 0x241c30185d11116)) (q (w 0x6ac0cf87f7021a 0x22f4153859705be 0x15c30089110c8a 0x2432086c74f0eca) (w 0x180402b810d013a 0x4362ff874f0eca 0x1e2319c0690c65 0xa6c11d40798b02))) (q (q (w 0xdd41bb84948537 0x94615b825086eb 0x41e45c81070cf9 0xade1d184930ce9) (w 0x3221bbc7110d75 0x15ac48040c9823a 0xeac50f44939266 0x8ae11588668ccb)) (q (w 0x30d233ac1050d4d 0x11dc56c467d819a 0xeac501893a88ef 0x1b1e1a882fa8d6f) (w 0x1ade4aa89d70d6d 0x35c042805f0cad 0x270a02fc1bb0712 0x15d41c28a450be6)))) (q (q (q (w 0x4c37a40d7836a 0x248a32bc011001a 0x12ac250471181ae 0x1d960cf88c48e9f) (w 0x11245e447818c8a 0x155425284a70cde 0xb9425c811b0c22 0x1e0449a44498236)) (q (w 0x224a224c8ad0892 0x21dc2d3858b0e22 0x18442fe890911f2 0x17ec5488bff0336) (w 0x24e432188c50962 0x2cfa388c5a10bee 0x208406783851542 0x6843ec80670336))) (q (q (w 0x1e0e35185e28f03 0x23e43c086011211 0x1e2658e860c8f03 0x17fc49185710f01) (w 0xdb43c1478191f2 0x1e0e2dc8631057e 0x145c28e85130cae 0x158c61f82068f27)) (q (w 0x25b41de80f316f6 0x13dc37a89090cae 0x14a462284f309de 0x119c257879308c6) (w 0x191449c88c50f02 0x1ffc38889350c82 0x195e2e78558840f 0x245c49e8449040d))))) (q (q (q (q (w 0x27cc2414207915a 0x25dc4ec8b068893 0x167e2cf8569036a 0x37a0ecc1d91215) (w 0x194c390862109c2 0x109404540df8352 0x10e42f784948117 0x192c30644258876)) (q (w 0x2a2c1e54439860a 0x157c17285cf093a 0x1b74317449d8ab6 0xc3406d84e7058e) (w 0x272439f817c8c97 0x29d20bec46f0d1e 0x57236ec0db179e 0x60405f82f702da))) (q (q (w 0x1bd6277898285ef 0x1c465fb81810949 0x17dc34280571236 0x180438889028d0b) (w 0x15c43c44711821a 0x23cc48980cf00ce 0x1f54233881b0ff2 0x17fc26c8181094a)) (q (w 0x63c342810d0e22 0x13bc29481890316 0x1a1607e8c348303 0xcec44d88dd0871) (w 0x263221cc8cd104e 0xec444e88830692 0x6b421c86451062 0x103c2ad803703ae)))) (q (q (q (w 0x180c16285d90baa 0x46c0a081450c62 0x12943e680bf05ee 0x67c0c08bf7142a) (w 0x6742ff839f032a 0x1014277840b0a52 0x247a0a0c6f508f6 0x504162c8bf0c8a)) (q (w 0x1e220a0c057033e 0x2234033857101aa 0x1f543fc88f31226 0xf340fc823a8763) (w 0x129425087cd024e 0x5b431885bb0bb2 0x14a42058bf702ae 0x55627781550302))) (q (q (w 0x180c0aa80570761 0x50437a81810346 0x13bc294846d0bfe 0x1fa4285871682db) (w 0x18c41ac83d90b52 0x2fc17b81270746 0xe1425284a10f9a 0x1fec3f58bf70ae2)) (q (w 0x14a422987f50ff2 0x17fc37a80570302 0x5b40cd86030b4e 0xdba1d8c14109de) (w 0x57431883510bb6 0x1f3405f82f7024e 0x6042948bf7094a 0x28aa21cc4ef0336))))))) (q (q (q (q (q (q (w 0x23cc0338571070a 0xec421c87d51226 0x5b4301819b0b4e 0x14a422985ff08da) (w 0x1bd40a0805709de 0x11b421c81a28283 0x5540c084ef0a52 0x5b62fb891a82ab)) (q (w 0x119c0a0805702aa 0x1a9a0c0c4ef0a52 0x85645882af042a 0x26bc46488231286) (w 0x1294079811b1526 0x65437a816d142a 0x15c0a08181033e 0x191434d41418816))) (q (q (w 0x67c30088bd1222 0x240a0aac14102aa 0xec63008181821a 0x14a423381550282) (w 0x66c3be414189de 0x10e62ff88ea82ab 0x244a0aac60102a9 0x142e2b884538bfe)) (q (w 0x3343c480670efd 0x1dbc45e86031116 0x1fdc40c843911e2 0x5541d884af0956) (w 0x12cc0c041558282 0x5560a08155097e 0x5d62f982b302e9 0xda415f82f71389)))) (q (q (q (w 0x19c0d087c6897f 0xf7a2eac8890f12 0x14417344bf897e 0x103c0928b3c80a3) (w 0x17fc1cf81d1006e 0x57411a82f9011e 0x2cd411d408f880a 0x1943c442358132)) (q (w 0x17661928b9885f3 0x56c25483cd046a 0x1fc047800f017e 0x6840cd8081097e) (w 0x13bc301840b0322 0x12bc25584b317ee 0x2232007c5130282 0x153a03fc88b00ae))) (q (q (w 0x75c26883b7087e 0x194417286bb0e1a 0x3cc07a89d70cb2 0x30d43cb803900ba) (w 0x1594295860d0f12 0x16fc318403985a2 0x7d4170836906d6 0xe2047c5ff0b12)) (q (w 0x1fe448989150b4e 0x240c46b883b0faa 0xe402b83b08073 0x1a6a01cc6010bfe) (w 0x1e2201fc91b007e 0x169c01c80650ae6 0x1fe42ff89130faa 0x141a01cc3b100ae))))) (q (q (q (q (w 0x23c43880650ae6 0x1f543fc89130072 0xfc1d880570b4e 0x180c2ff860100fe) (w 0x6840c8800f09de 0xe62fb83d1033e 0x19c0b6850b0f11 0x1f543fc88f3019a)) (q (w 0x3c301888d1036 0x23c2007c19f0342 0xf4a03fc7d300ce 0x434007408f81fe) (w 0x15cc229400f8072 0x3e0cd800e8073 0xb940eb879d0425 0x1fdc3e980650ae6))) (q (q (w 0x5b6482886f036a 0x206211ac3bd0941 0x5b4079819b0cfa 0x1fdc43789050ae6) (w 0x684300869b1356 0x66c62f878882db 0x5b62ff816c876f 0x1c1c60b845b073d)) (q (w 0x1d4204439f801e 0x11641de83eb08c6 0xeda1e9c517188a 0xf7a1dbc07f11d6) (w 0xedc25783d30afa 0x243444581a1073e 0xafa1cfc5ff0bee 0xe7c12bc36904ae)))) (q (q (q (w 0x180448187f70c06 0x5820b6c10d02da 0x47c17180c106a2 0xdf423c863082c3) (w 0x25b425284a70a3a 0x148c1ef42bf895e 0x2a0c4b58517094a 0xb941b4800f057e)) (q (w 0x26c44f182e3051a 0x3c0cd819102c2 0xdbc17d82ec857f 0x714014825e86d3) (w 0x147429184a106fa 0xdac16e83590c62 0x5840af83690132 0x49400781910336))) (q (q (w 0xe145904029857e 0x20412b802882bf 0x5b423d819b0c06 0x20622585e28053) (w 0x149430b85630f11 0x1f5403383590c62 0x66c40d80cf0342 0x15c3fc85f71236)) (q (w 0x185a0b0c02902da 0x2c4a0e2c56308ce 0x18c426d84f71702 0x17402a899106b2) (w 0x71430687890f32 0x1f541688207001e 0x66c40d80cf0342 0x15c47985f71236)))))) (q (q (q (q (q (w 0x15c3fc816108a6 0xa612b802902da 0x15c06a86031119 0x1e7c01c860c82c3) (w 0xe602b88710d1e 0x4fc03281a10fa9 0x21c42fb891b0072 0x15c3fc81610052)) (q (w 0x12bc11a403982da 0x136c3d641618a2e 0x26d44c8839718b2 0x249c06a813f0d12) (w 0x1942fb85ff135e 0x6842fb87dd02da 0x7162fb802910f6 0x77411ac36d0c61))) (q (q (w 0x2d9c1e084af17ce 0x15a42ba892f11fa 0x21ec2ff8563124e 0x58439788fc84af) (w 0x200c0e282570d06 0x5b423d800f10f6 0x71601c85f70052 0x207412bc0cf0f11)) (q (w 0x28444e9848884bf 0xafc63a8a16857f 0x1ac12f42bf9422 0x2b2a12fc2bf11ea) (w 0x21b443982bf93a6 0x97e08c825f101a 0x169c3f48c750ff5 0x180c08c825f0fd6)))) (q (q (q (w 0x136c0e2802902da 0x64c3f5425f89f6 0x17521acc7e90ff6 0x169c1ac8799072e) (w 0x5b408c825f0c06 0x4643068029038a 0x1e221b4c029038a 0xda447a839f80d6)) (q (w 0x97c30185a706b2 0xa40e2816d0232 0x12142d4865e86d3 0xbf44c8894b0c62) (w 0xe1430688fb0f32 0x464431886d10e6 0x5b42d3835906d2 0x97c30181c50232))) (q (q (w 0x97e2ff819b0052 0x58415c82f90029 0xd663018a10802b 0xbe43eb81930f8d) (w 0x21d429584d085f3 0x1aec54183a30782 0x3cc07a89d70cb2 0x30d43cb805500ba)) (q (w 0x8ac3e2860d0f12 0x180c17c886910e6 0x17fc1ac801509ee 0xb441af81a10336) (w 0xe412f8029001e 0x4f200ac1c502da 0xb0c208405580ca 0x4c006833306f6))))) (q (q (q (q (w 0x215202ec4af0022 0x5b627b85b9046a 0x8d62b1856d00ba 0x58411a816d0571) (w 0x714014800f0ac6 0x1e0a014c03904be 0x5b612f84f708be 0x540b681611849)) (q (w 0x3c01c825f0052 0x50200ac19f001f 0x146409340298a26 0x67c00a84a1094e) (w 0x50625780290586 0xfac1f8858d0741 0x2eec28b84f30946 0xb0c0a082f30022))) (q (q (w 0x24420a0c4af0052 0x250c403889b11f6 0xd240da89e682db 0xad43f487eb0ff6) (w 0x542d38c350fda 0xe5c37341c58336 0x24140668235919e 0x21bc45288391032)) (q (w 0x249a12fc7f71116 0x211443d8897046a 0x169c0e288031162 0x17dc10d816d04be) (w 0xc94190836d03aa 0xdfc383839505fa 0x1341f783eb0ac6 0x67c00a80f3008e)))) (q (q (q (w 0x64422f860109ee 0x129c1e184af0336 0x50420184af0786 0xdea026c013001a) (w 0x30220a0c125023e 0xc2c138416d861a 0x8d619e8754838b 0x229212fc6450ea9)) (q (w 0x552138c8a700ae 0x190c48741558a2a 0x244417cc5f705e7 0x3bc0244325939a) (w 0xb8c172827d03fe 0x210a024c4c7040a 0x1d8c3ed8851036e 0x159c29586bf0db2))) (q (q (w 0x7fe2fe824081df 0x294a120c10d05e5 0x75c066830d0d66 0x66c549849d1032) (w 0x6d412088bd0afe 0x17dc2fe890f1116 0x1fdc035891107a2 0x2892120c905064a)) (q (w 0x85c59783170b86 0x1b0c38c8aa70a62 0xb3436c86df13ae 0x1ac0da80cd061a) (w 0x222a13ec3ab0aea 0x206413e82f38bfa 0x90448387f7120a 0xc942488039121e)))))))) (q (q (q (q (q (q (q (w 0x14144a340398336 0x17141ff827d88ea 0x280c29883830cba 0x25544eb832d036e) (w 0x15d436086bf1296 0x280c0c143598a56 0x19a44aa88510307 0xe243b687631086)) (q (w 0x14ac2ba8a21062e 0x76c0f081b50756 0x60a1b4c06b0992 0x252c39f80ef036e) (w 0x14c43b8877513ae 0xda42d485e30b86 0xa1414887d308da 0x76c1ac87db042e))) (q (q (w 0x234c0da84c903c2 0x14ac2ba806b1212 0x241c01c88bd05e6 0xc943fb89050482) (w 0x75c11040399222 0x4f2077c9071312 0x22f203fc2a900fe 0x243c0c8813d8c86)) (q (w 0x124453d81838bee 0x165411141b7864a 0x143407781d5053e 0x7cc09080471072) (w 0x244448281b70e92 0x3cc2fe803910de 0x21bc24883d103fe 0x60c41c40ef8072)))) (q (q (q (w 0x75c4c4850d0243 0x4820c1c90705ca 0x3bc4f1818301fe 0x244419287f7120a) (w 0x22f2077c03910de 0x48608e8adf05f2 0x1a1c03f85bf0bbd 0x150c2ca81d70b86)) (q (w 0x3fc28689891766 0x14ac1d581211072 0xc943fb890507a2 0x17f401c886f1222) (w 0x12440ff407f81de 0x241c2b3807e81df 0xf4401c886f01de 0x109c60e4039920a))) (q (q (w 0xabc391407f8802 0x35c2f7891881df 0x60e086888c8243 0x6de21d83a707b1) (w 0x4820eac56d0c19 0x2e1c2a6412181aa 0x164436f42218a9e 0x14fa120c2af0db2)) (q (w 0x17bc26d82f393a2 0xbe648c82fd0912 0x31e06380d30cb1 0x1ac52986e50241) (w 0xd660358c88864b 0x1f321b4c5170f99 0x4344a043838a26 0x2f8c06d89de874f))))) (q (q (q (q (w 0x1b721dbc991136a 0x11bc4a283d3861a 0x17ec48843df80ae 0x18c02c86b687df) (w 0x10ee1f78942884f 0x293a21fc3c70cad 0xabc393445383be 0xce01a803288b3)) (q (w 0x324201ac10d123d 0x116e06689a301fa 0xa32231c6011289 0x240223acbcb01e6) (w 0x6843f085e90aba 0x1a3c153847504b2 0x251418682cd0dc2 0x6b40668131001e))) (q (q (w 0x3c22d88b4801f 0x2442007c1ad1092 0x31044d144758c0a 0x12a60358b5888f3) (w 0x1ac25fc0cd0f11 0x47c57c44c9904e 0x14161e389ec89a3 0xcc27884ed0019)) (q (w 0x74e30481d28067 0x141e25585050066 0x111c225859b0bc1 0x1824250816103a2) (w 0x12ac0e980330a2e 0x244421d85070c16 0x144c252403388ea 0x74e2958a4483a3)))) (q (q (q (w 0x3c23ac6091135 0x6440cd8807104e 0xcc32388cd033e 0x244423189110876) (w 0x118e47788cc8067 0x141e066830d0599 0x6440cd800f104d 0xb4532807a801f)) (q (w 0x13540c6874b0f4a 0x183442489010ac6 0x1a3c3cc861b17b2 0x6b428386e1136a) (w 0x21fc098810d128a 0x226c007889b0452 0x10ec4888609123e 0x10f4210400f8066))) (q (q (w 0x4340078462831b 0x3e21d8033123e 0xcc48f810d11dd 0x3c40384690876) (w 0xce23a8910801f 0x11a2210c6051255 0x23ba21dc46306be 0x11d623489110c02)) (q (w 0xbca0e9c1b503a5 0x1c1424282fd0bde 0x250a179c9911296 0xa9c10e44d58c8e) (w 0x148e1e084108a17 0x14962f685f300d9 0x14941e985eb0c95 0x150e2fb84428a63)))))) (q (q (q (q (q (w 0x322bec5bd08c1 0x126a161c2c3077a 0x4144aa89f5155a 0x28e14180a28937) (w 0x269a141c6431105 0x222a2c4c89b0c86 0x16244e545918bf6 0x171616184a68b37)) (q (w 0x203c4d284e70b21 0x17561a48aea8b23 0x169c2edc06b159d 0x1c4318a170b22) (w 0x1fac62b85930336 0x17ec44585f90b36 0xf72003c4b10c22 0xa642e943af875e))) (q (q (w 0x12d44c742998bba 0xa6614c85e6896b 0x20b2091c1230949 0x66c0c8880f0a6e) (w 0x166c3f585fb1116 0x225a2c8c8971136 0x130c2c24007800e 0x1c2c8888c8b0b)) (q (w 0x152c5198968800f 0xbd41c983108a97 0x7aa188c5050a46 0xc4625583110c0a) (w 0xc4618886051365 0x194a051c44f0145 0xa0a227c06300b2 0x16464d28283800e)))) (q (q (q (w 0x26941fcc3f9112d 0xa9c0ee459b8c3e 0xc442b1859b1106 0x7ac0c183c10ea6) (w 0x17fc30f89a5112e 0x7ae1d1854c8307 0x20b2188c5ef0942 0x6442d3854d8d0a)) (q (w 0x22040c186011116 0x225c0cf87eb002a 0xb3c0cd861f134a 0x226c30f89a5112e) (w 0xb3e42a82c28307 0xa0a21fc57b087d 0x60e0c188990c82 0x1642141c6010a59))) (q (q (w 0x9142a245918c16 0x164414188968a8b 0x164654689768507 0x194a212c4370849) (w 0x9822cdc0f501f6 0x9944a245df878a 0x247a2f9c9410bc3 0x15dc48046178c82)) (q (w 0x1904488465190fe 0x195e32189008ca7 0x1d5230bc6171239 0x1914465467d8c82) (w 0x9861e482608d4f 0x1fe21e4c1250d31 0xf4a35bc7f700ae 0xc421946bb88de))))) (q (q (q (q (w 0x13b427882b88063 0xee41bb803c8d7f 0xee6066813e86ef 0xf616b803d05b1) (w 0x193406384731231 0x16403186a90d62 0x5e42388484818f 0x5e638687130cf6)) (q (w 0x193627684f10f4d 0x22a01fc5f7007d 0x13c4387408b849e 0x148e2578522849f) (w 0x2e4a33dc01512e5 0x15bc33246a98ae2 0xdde02183768ccb 0x1fa05bc2af016d))) (q (q (w 0x15bc254407f885a 0x74e2b481d28953 0x41a058c2910161 0x1ac213410786ea) (w 0xbce06a82f286eb 0x24c2213c0e31341 0x24a2358c8ff0ad6 0x312236ec9310aca)) (q (w 0x51c1a8809905da 0x15ac45542ed83ea 0x10f41bb46e59146 0x201406a889886ef) (w 0x252410583768deb 0x1a2439d8a95177e 0x82e082846f0006 0x26444a9862b0905)))) (q (q (q (w 0xb6416b820b136a 0x11bc06a82af03d2 0x99423142d7820a 0x15c0cf826486ef) (w 0x201a288c0570a22 0x10ee02b85110876 0x14464028641100d 0x24f44a282d71169)) (q (w 0xb5e09780571136 0x27d2387c0570a59 0x1b644da863b0416 0x3540828a1d13ce) (w 0x18ee32088b28417 0x152402b870f0416 0x51e04c81468e23 0xf4402b871104ca))) (q (q (w 0x13540a388cc8e27 0x71c389894505ae 0xf4402b860b035a 0x10ec30385490a5e) (w 0x135428588cc828f 0xb5c02b81f5128a 0xf4400185630c16 0x10ec30385490a5e)) (q (w 0x7a401e4713828e 0x19040df89390002 0x41406c82af048a 0x1c4431d80d500ae) (w 0x1aac02b812f0e1e 0x15e43bc86b50ef6 0xf44001852f0406 0x1c4c21d86070a92))))))) (q (w 0x7d428582648003 0x15c0a387130002 0x25d2000c0030ac6 0x36602b803d8a1a) (w 0x226406d819b1049 0x28f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69823915596847035768823893),(1,66527433515093),(2,1135026966690889852),(3,106114952658996),(6,119860593524869),(7,11073994836),(8,119860593524871),(9,119860593524883),(10,16980123831),(16,3984960646211910934569),(17,89767428043307229095829545),(19,128450877253388956818538501),(20,139102919524567),(24,584374197137547174708000391333),(25,8456405044),(26,16980295806),(28,75264044941172009836642377),(29,75264155630653003640676503),(30,9297731038478387044416),(31,16980295800),(32,15348159483824466067464),(34,128450951049373550557331463),(36,75264118728148310916538518),(38,76472601839428615938842817),(40,896320791733518471),(42,1261030437330010129),(43,16979255381),(46,8043748803320638677094),(47,126034243265919892595023877),(54,37783433354946641343717405),(56,7969916788280344584325),(60,127007486189744),(63,8560325190828690899118),(64,1062963875161890992),(69,1207024624592855044),(70,9150287705672744869909),(71,4685864852971864662036),(72,1067447680156934276),(74,761166618121920597),(75,38365811920806453636391324482660539411576364630033),(76,106115691372716),(78,16711753897),(79,702645113209921557),(81,131402243891334),(82,8523427204029648134313),(84,138550545686580),(85,586815014419263926450411569160),(88,31434469571377318393446417),(91,886454532439467932373360123908),(92,869293694330249237),(93,7969916788280344510597),(98,67132261031769992436841700808414363654),(99,841887784256970507512711421961),(100,824246153117728894),(107,30528992889953937791459348),(108,4686031493308661538880),(111,20771337599837721755763337266649415684),(114,990909029500002437),(115,8117540287063193264261),(117,6641530511650326749316),(118,106114146697244),(119,26296424243129542303227924),(120,15385052987366054699085),(131,119998505593084561550729220),(132,3800421132487614603289),(134,2072663),(135,11437373169107428777991),(136,10478164997471759212564),(137,869295344940425363),(139,127558852403366),(140,1026930677478531177),(144,102762421292392473237463065),(145,999917878961954975),(149,963870386419859607),(151,1491011),(153,6715317487940734992405),(155,262470492295739760873408970758),(158,954868682642661460),(160,968382234062151812),(163,9298028306842065215509),(168,389329884951174371177438964367626783047694),(170,1139531112919277652),(175,107598382910852910686052425),(176,14430101705),(179,702630816807034901),(182,11363757329598631878681),(186,69288037731720674820661510648021286918),(188,56498822431268299574842246419856957446),(190,8701416189552167964401422949335060),(191,16711753881),(192,139102583947348),(193,110512999227444),(194,487301963811353673864738312059618219671556),(198,262474119442187531080121769990),(201,626464155263061719431418028052),(203,1035953267077488745),(210,3991983132392807325053001755931206494487461892),(211,139101979811997),(212,548888),(213,130855374028969),(216,105561438289972),(219,886464203882927368394676707396),(222,7221260807318735326679160785797124),(223,10773348923201055662084),(224,4685864852973475381279),(226,11363757328498919055401),(232,120411020517526),(233,31133566403653505653219348),(234,206716307038249),(236,2150098843603716459575852614696964),(238,76473118348265978139820208),(241,1135044006637436952),(243,262460819745340580137078677510),(244,6308091860250353609142682482032660),(245,13208765033582005379170),(252,127558852468911),(254,1044962119626621097),(255,9187518997882446733481),(258,16711491737),(259,7181353014),(261,21103948857213646621534210907248558105),(264,7084410015749225414812),(266,5030488230267736517742854200860694),(268,122060556402769),(272,7261909808262209505806627541467208),(275,1076487319165960318),(276,12953042972),(277,92363272028190),(279,869294789479309335),(280,1769972931565568044),(282,5387052824445386743863),(283,864795044384989340),(284,7859209275848755560580),(285,12483674284),(286,11363577191111229612061),(287,1134999473597915176),(288,93393320049403090404974596),(291,128108607766600),(292,127555160875089),(293,11363433064927097757716),(295,122060086550729),(296,1139514613868953628),(297,1139541561568633005),(298,9298230997419579539660),(299,4464580486930148565000),(303,657599221734514753),(304,1044962121572868231),(305,125351036977176),(306,138551351042169),(308,1062977070844797104),(310,8486529178192438960152),(311,31435023117833409453522952),(312,1139528367697477686),(313,76471642491625597457072272),(315,106115557138606),(316,69520245214845237038596230),(318,12618144960200965808201),(321,117110068994100),(323,1116998269227999352),(324,14610298719827592028177),(325,11363433067675876753413),(326,106115154411670),(327,106115557081245),(329,32038895664264827462058000),(332,8707908164362255843521),(333,102266461061265),(334,136347831435329),(346,12952256536),(347,767592950577297070781524009010),(348,981897982156013608),(349,93091900287288364071419924),(351,299612925305028687673321299993),(352,12953534641),(353,981902929958609095),(354,117660630065238),(356,7379400274594278998037),(359,76473118361778426289381552),(361,1035953272043544681),(362,1396149423549374502),(363,30243588049832957078783291767669719065),(365,105557411479580),(367,129757942980784),(373,108202919607636519910301769),(374,8560329687830309019817),(375,9335092953770993459357),(377,8458391268877382425687335111139353),(378,127008291610825),(379,12684845207),(380,59157542458123093588501104699806031892),(383,125907840344228),(385,1387141674538803220),(391,100063947726902),(392,886432171481282662989499785299),(393,68727597432856),(394,257522661737839316826474324009),(395,13134568225872583925796),(399,4685864854622742921247),(401,65894058146376852752597022),(402,30528513220553829893062681),(403,6198808653876867432469),(405,17614197995915266153719024705901805612),(406,13134545706772720951337),(407,1135011022027219100),(409,1035947774888738918),(410,227056332455986),(411,824253300950163606),(412,136349710483520),(413,810733703290069013),(415,2535558723118196651330077731618838),(417,15503843529),(419,11437553313092724973609),(422,8486204891529061244949),(423,999920078253678749),(427,32039670540121858879045636),(428,84627943648308485461057558),(429,105565935476894),(430,105015575683230),(432,3210116310531607797785),(433,10330505457795518857223),(436,118761685901447),(440,80273342496835),(442,68623504908040331697814292930874253321),(443,16913006713),(444,136904701575337),(445,108311694327940),(446,109411205955716),(449,120411020517511),(455,1265544484197007380),(456,11953940561512800755716),(459,1032518465439133596883513319444),(462,125907571515525),(463,4464580480333884104724),(464,1026937276964839556),(467,136347764326487),(470,1540281106178498585),(471,99135754595077822269685767),(472,16980295764),(475,15384967400829850394653),(476,1261037034668236808),(477,12027736550504854511622),(484,127008022913159),(485,963883583378350214),(486,1035941177416278150),(487,1035945575865442438),(489,4612068869479248314397),(490,1139532215585603648),(491,107598198429891477224464425),(495,4648971366475189600285),(496,12952256540),(498,31133566511758590756855849),(503,16711139412),(505,591805464962424588981524570308),(506,11400574282943886073892),(507,93091014645392451370721300),(508,136351521972276),(509,402911604467305548626650698080924291088388),(510,138551418126360),(511,15053020595190753755202),(513,112709740839044),(515,1121515618052923526),(516,113809252466820),(518,105565196853300),(519,120406322233476),(520,1040450274668888260),(521,224307217989731),(523,1135013217493262360),(524,2213847999418284032020),(525,1035953269896061033),(527,262473514794756239832910438404),(528,14295220324),(530,108211478896886720404004943),(531,66498890031623881197068435),(532,130857454641328),(540,9335007374377319473236),(541,66526292647960),(543,127008962699471),(544,6715425574331791884309),(545,139104864895076),(546,130568047225458517709733902),(548,102770058275970783923052564),(551,14647043593583743614985),(553,11437445226701668032534),(555,3468379737509561810964),(556,215423631761244696245591810068),(557,2029380558681591226393),(560,1062977069167222960),(561,138551351033977),(564,10268688448),(570,84121096233044),(571,1540282755445891091),(572,4464580470439084851220),(574,102762421355449467036540948),(575,32947139744644019507281964),(576,28413151353713249686683668),(579,5756068766866458976280),(585,1035937873914699881),(589,124830151204843860328374297),(590,8560329701025589420198),(593,999917878961578119),(596,89464311009554755215458329),(602,136903627710633),(607,4464580469337962520584),(608,66498890031625530464845957),(610,126034501659974902867107860),(612,386275377884936986922219544601),(614,689097475788881941),(615,1135043454063018049),(616,968374535333118078),(617,1139538264443093156),(618,136347898585153),(628,13134550211474074664996),(629,36573843357952170841579545),(642,127008090284239),(643,11363757328497979400217),(645,1044941227764793508),(648,138548666638360),(657,127008023060676),(658,4612172453919945285661),(662,1135006070667681844),(664,563009332753899549),(665,12953042968),(667,4685864854621132136473),(672,257522056684620191652565516308),(673,16979525732),(674,107598382910851808959635501),(677,227807264501361874308731969556),(678,445706171177192147255103266836),(681,1062976519612530855),(682,8597155634077945364633),(686,1261048029516038161),(688,16711139428),(702,1044947826982125741),(706,16711999689),(708,136901277786164),(712,487305453034842610175598999721230780022828),(717,14647012049144898576388),(719,3948067158065498464297),(721,1031434828875595929),(722,126034243319974085320417305),(723,810733705034899477),(727,68627683403847410861092449757736149014),(728,8412399899736201928725),(729,50780714243507894331039753),(735,71637415128336662732808358),(736,1135037413527748780),(738,8043753311868068372630),(740,12617964804669790674951),(741,1648378493358686254),(742,136352394838044),(745,131407076245678),(746,38386789356510245831254036),(748,139102986444973),(749,27808430126429160587075604),(751,1044962120633344135),(752,138551351017593),(756,129755862401193),(761,138555109671036),(762,1927607717301207090),(775,139104060186781),(778,1261055726500126740),(779,138552827387990),(780,74961259836229473207877752),(781,10330568523584068886553),(782,9150454324015550668885),(784,119688268305299409180672066),(785,106115086336030),(787,1044961021591421101),(793,89464347903048400192700433),(794,864774699862695960),(797,1135007170179309622),(798,10268180508),(805,37783433354946639397535773),(806,1117014217918627960),(807,38387195256937462955900969),(808,900812292907540585),(809,116556622143572),(810,1535760461839237140),(811,109959551975489),(812,1823994134176776196),(813,900825487114215496),(814,1842008532686258180),(815,13134568226422340083780),(816,1751958533056086060),(817,126034501659974905484714052),(818,99135717629532080812924953),(819,3514653),(820,3547445),(821,228700096462856),(822,106113072857112),(823,118761685573767),(825,139098422280216),(826,93696436884977388666396697),(827,3481873),(828,1121523865865715736),(829,106115154018334),(830,657599221734547577),(831,1121523862778331160),(832,85770296107036),(833,1139547059999326328),(834,4464580470437608366100),(837,3449113),(839,3514649),(840,3547417),(842,819741999438700567),(843,3416349),(844,127005875159175),(845,16979525716),(846,3547421),(847,3383583),(849,16040517807),(850,3514655),(851,1135012667737473145),(852,99136381775375726545518600),(854,9335097462318624678057),(855,567642167764628043597491691458048284762148),(856,9298194951023394496617),(857,1337602078234935316),(859,1139528367697231896),(860,2213857015963387609108),(861,4612077878327770497053),(862,28412966764657727445843988),(863,995412629463040040),(865,3481897),(866,3547433),(867,869298094726373530),(868,136904834859108),(869,1783483730447679532),(870,1873537578838425617),(871,136901412061238),(872,218259904036963),(873,1040453574210543817),(874,1400648623116722198),(875,38386604753960420403027993),(877,2531609),(878,9298194966416557285481),(881,1139532214645030940),(882,8486403093895547002934),(886,3547447),(887,4685864846376405737503),(888,3210003715043230949396),(889,9150485859658302169097),(890,9297969744653746610197),(893,19647332235247981995261972),(894,8486371573100698853544),(895,51177427936563469212387985891740778502),(896,711652309847171095),(898,15384967400829514850329),(899,139101979844796),(900,2213847999418284015624),(901,4464580474287509905446),(906,102761830983071316857487369),(908,3481929),(909,3514697),(910,1878068121400131634),(911,1945622115810689074),(912,14610298737421724516418),(914,1391626030229389320),(916,1026900988382969956),(917,4685864854622742945823),(920,139099496022056),(922,309515538334606165947242061853),(924,8707899145068238733486),(927,3514711),(929,3481959),(930,900800198816596040),(931,106115154411686),(932,954843394345042004),(933,1026913082473914473),(934,864771401797632064),(935,122060220833990),(936,1134987379439861884),(938,80273342496894),(939,386578382959305066761281567924922548912145),(940,963850593599782998),(941,819735405523927094),(942,1035908187637710950),(943,684627416702812184),(944,116561185243166),(946,10268532800),(947,3121509),(948,122060220833942),(953,2535603289261842429467073706270749),(959,116561185243152),(963,981897982156275784),(964,544992731194359816),(965,26296534901074886576562205),(966,1860053722890649650),(967,126034354072493372836585513),(968,1134992872366907445),(970,51177427936563469212387987540404125700),(979,1117012568181407864),(980,3416445),(984,3383679),(998,122060287959175),(1000,900803498021822473),(1044,544994935452770340),(1050,711649014467035166),(1057,2150190453584401461496005454520324),(1061,120960709157065),(1062,99135643833552435346219033),(1066,139103791849648),(1067,972895730300788883),(1070,4464575992129231691817),(1072,36573843348953219870400532),(1090,28412044404934394966654998),(1091,10330568516986596392967),(1103,16712007895),(1111,30528771529025051397619720),(1127,11437553313092724842521),(1130,1026930674659663941),(1132,100059920719903),(1134,1026930674659958889),(1135,9187518998432269648040),(1136,8412616104406569263134),(1137,8412616117600708796470),(1139,1116972980930379896),(1143,16912425025),(1164,12544240880419607224340),(1174,2150098843603716468584700197396484),(1188,1540282755446382614),(1189,3416421),(1191,3468379737509561810952),(1193,11363577188362450542617),(1194,3383639),(1195,3383607),(1196,2547993),(1197,2287643992258225815572),(1199,1261055728110739476),(1200,2810137),(1205,1035941177416278183),(1206,118211393167510),(1207,11363464594523139842073),(1208,12147720312),(1210,138546787123230),(1211,13208364209916567396422),(1212,119305065267224),(1214,136350113136704),(1215,136347495432222),(1216,1391648023146627120),(1218,1544781406935744532),(1221,2548021),(1224,3416405),(1225,1040450275608436886),(1229,122060556402895),(1230,16711876809),(1232,8117540287063462060180),(1235,16711122996),(1236,139103590645948),(1241,8412616116501197168692),(1242,3416373),(1243,139102986543292),(1244,139101979771037),(1247,25692699239112873404039188),(1249,257522057164249056065618214932),(1251,128150748948012475185659933),(1252,3514709),(1253,98966314680372),(1254,116558500888640),(1255,117658012532800),(1257,22885113960),(1258,9298185943824139755625),(1259,3383655),(1260,2941285),(1261,11400358069474808725516),(1262,1139532766012637389),(1264,131407076188334),(1265,127005875314838),(1266,1139538263033618601),(1267,2287643992258964013076),(1268,689133764974985270),(1269,905329639316308104),(1271,13909259409475521249300),(1277,1387141674270367780),(1279,12581147876616525348872),(1280,1396149973036736550),(1282,107598124629397786098835497),(1283,8412616123095850721344),(1288,810733700538114069),(1290,8486502191785355886792),(1292,8412616117598292582454),(1294,11363577185613537116185),(1296,267426484283635815526437519368),(1299,11363577184513824161817),(1300,4685855830930679390233),(1302,1481731012152557588),(1303,756683907134595081),(1304,93695551328666361425813529),(1306,136897519493157),(1308,1265559329550417942),(1309,3210116313280386637844),(1310,15975263202941212065817),(1311,187468410437652),(1312,3394583760612538630164),(1313,841868142865338988141386137620),(1314,257522057164172478927826354196),(1316,3394592769461060812820),(1319,1396146124611698710),(1322,8523260544995784310824),(1324,136904768675993),(1325,7084252354570109820981),(1326,16712007833),(1330,127558852092039),(1336,12544348967910376710169),(1338,12544348966810663952413),(1339,2150128559605231334346751075393563),(1340,968384434092408968),(1341,963857191877664901),(1342,120411020517574),(1343,972895730301067411),(1344,9150553435095270719608),(1345,14430027926),(1346,1116958684661604383),(1347,3468402264857574031380),(1350,314470321470415540720478142508),(1351,1044953874296242312),(1352,2040009),(1353,16711999704),(1355,13208620918393929523298),(1356,389300641935207681905832873525591345864708),(1358,1135024764445753439),(1359,139104060407869),(1361,85837127803408787481796628),(1362,12281241623),(1363,3481957),(1364,16711999641),(1367,103366240837765),(1368,38551993393280761245843148327401603204),(1369,1135023662853726292),(1371,130857253281968),(1373,12282355862),(1374,130857454657712),(1375,13208364209916567396390),(1376,1026940575633997924),(1377,13208332683068834390054),(1378,122060556378313),(1379,9298185943824139460677),(1381,102762421323924269040902169),(1382,1265562078530797588),(1383,3394583752915957219336),(1384,15384967400829514850324),(1386,10921224649951651635236),(1387,14647012062339038109700),(1391,106115154305174),(1392,9150553440590747844638),(1396,1261054626988498963),(1399,981897982156210240),(1402,119860593524862),(1405,11437260579116744433689),(1407,12618036865013211799574),(1412,9298127387684947132540),(1413,1932057985513848840),(1414,13208337187768711176199),(1423,544992731194376200),(1424,13134568226422474448964),(1427,37480722217145821701881900),(1432,108312969494662),(1433,1261048030589820948),(1435,981897982155661433),(1440,11437229051169768464409),(1443,269902968788186869195566759980),(1447,869298094457880751),(1448,972895730502393991),(1449,732917933985560745725237952520),(1450,1531274456948449348),(1455,15348159500319019548710),(1456,4685720713594532995080),(1457,70126220906306276918108296),(1458,8523368657784785150088),(1462,1896029188494884872),(1463,27808430076882417189363737),(1467,70125667467949770584162437),(1468,16711868617),(1469,8560262142083443769477),(1470,574473094970082798742581878982),(1471,65289669010057028514799751),(1473,7895918079571503816727),(1474,107599010100150317097787465),(1476,11437445232199360462895),(1478,104465886920727),(1479,15827720793143261036564),(1480,63140865368410444705342629295335899156),(1482,1044961021591658672),(1483,999917878961954969),(1485,131404995559591),(1487,8486475169636828758150),(1488,16711983320),(1492,6752265023136403062824),(1494,1035932380182200488),(1495,37480722203628425615786021),(1498,10810269458237556883522),(1503,12617964804669589348377),(1504,3088695),(1505,1387141674270367764),(1506,1261048029516054545),(1509,1261037034668236822),(1510,11363757329598631878676),(1513,118761685901462),(1515,122060556394697),(1517,36875853429412795251048468),(1521,11363577191111095369757),(1523,586853704731496090487578239174),(1524,27918278760),(1526,92367097438248),(1527,8560329700476840386693),(1529,15680200877151237996552),(1530,15385134050509878386741),(1531,139102919516314),(1532,105561505865792),(1537,1261055726500126728),(1541,9150634525732254580777),(1545,10330568541177865740313),(1546,15089819494550180372486),(1547,981901280825409620),(1548,252559716987521837668862312452),(1549,8486529194685113376822),(1554,981897982155882520),(1557,15237433991081979469849),(1561,18858582120),(1562,544992731194376212),(1565,107598235323386772274618404),(1575,16712007893),(1576,8560081978854747472005),(1579,16711868585),(1580,11363649242107862130708),(1582,64080447956958928911794201),(1583,7822122094977765023765),(1584,954848886466486293),(1588,1044962121572753543),(1591,11437373172956055117849),(1592,12618144951404268347417),(1595,106115086336028),(1598,89464348029142593159110664),(1601,118209782268057),(1602,4464580466589988864008),(1603,11437445230550093045801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2714885 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc62da803105fd 0xb9c17d815914f5 0x73c04c82fd073a 0x6b415082c1059a) (w 0x1d1a0e7c54705be 0xc400281cf0b6e 0x1214241837f09b6 0x11bc24889b51322)) (q (w 0x51c44c84670ac6 0xa8431341cf80ae 0x12540798a9d066e 0x19040e7873b0932) (w 0x12442af83a304ca 0x4233846f00ae 0xd0c00185630c0e 0x3cc01e8948839f))) (q (q (w 0x26402b873b05c6 0x151c016807a807b 0x12141bf85a307da 0xa84155803d1322) (w 0x17742a981471736 0x119c23782650c8a 0x73c00185630bbe 0xf602b86070002)) (q (w 0x1b1a122c05704c9 0x1120abc28f02ae 0x145404d88470216 0x125426c86610e7a) (w 0x107c1c883b30e06 0xb1c0d9820f02ea 0x14bc17d82fd059a 0x132c02b88e91272)))) (q (q (q (w 0x107426d89b505d2 0x264423784850906 0x14dc1ce8804808b 0x5640ad88470ea2) (w 0x55c412824b008a 0xd7c0a3809901b2 0x177c1e889b5048a 0x2264000887d03ae)) (q (w 0x15c2da80050c0e 0xf42db823b0686 0x73c001856303f2 0xe74089840e808b) (w 0x201430d89748137 0x19140ab88250136 0x8ec022868904ca 0xf42da85b7000a))) (q (q (w 0x7e430380571132 0xd0c00185630bbe 0x133437a403d8c82 0x82416c40459132) (w 0xc082820b03d2 0x62c40240d9855e 0x1cac423804501b2 0x21f449c88b31132)) (q (w 0x14bc1e880570c82 0xf409780010a92 0x170c1558ab6807b 0x1ed402a863f0fbe) (w 0x17b4615873f0d0e 0xc7c1a488cb1292 0x41402b86450a1a 0xf6303803c808b))))) (q (q (q (q (w 0x209c241830d0ca9 0x3664a2889b0676 0xc40d684db09f2 0xd0c57a839505fe) (w 0x119c23780570c0e 0xf4a018c03d0002 0xb04313410b8a4a 0x135446681570476)) (q (w 0x15c4a284670c16 0xc4001856303f2 0xee44034113807a 0x83c16f82a10136) (w 0x1cdc06c85a90d22 0x29d4273810b119a 0x226c08988270c8e 0x158c23786070bbe))) (q (q (w 0x2514000887f0006 0x602b803d0062 0xf44403860705ad 0x11a2018c5490a5e) (w 0x15c4a280310c8e 0x24c2000c03d0002 0x72c28540318ada 0x75c44c826510fa)) (q (w 0x19040e0872b008a 0xc2b1846f00ae 0x1163208932807b 0x66c33d85371049) (w 0x26e47780571196 0x201206cc19f0d4d 0x15c4a280d90136 0x201401e89748137)))) (q (q (q (w 0x22cc1328645033e 0x15c4a280570136 0x60008932807b 0x42a04dc05711dd) (w 0x179c44d88270b52 0x233415386070336 0xc2b1846f0136 0x15b443f803d08ce)) (q (w 0xf432080030002 0x1b7432081968003 0xf6001800100ae 0x26e494857310f9) (w 0x226c176822f1481 0x11bc27380cf0a62 0x15c4a280030ac6 0xa9c2f385a90452))) (q (q (w 0x10ec23380030ac6 0x15c3a58463007a 0x25d2000c0010006 0x66c41280cf011e) (w 0x10ec322826508de 0x602b80010c82 0x22d201ec45d08a1 0x29206cc491014a)) (q (w 0x15c06c863b0922 0x19044778974814b 0x405280570e56 0x15c0cd846281b3) (w 0x36415783df104e 0x181c0548001014a 0x15dc45d40a580ae 0x15dc43e40d990ce)))))) (q (q (q (q (q (w 0x294320810b91fe 0x194400180570002 0x2960008003014a 0x2944ea864111b9) (w 0x296000800300ae 0x44e24986410d61 0xc02b8001014a 0xe15381188003)) (q (w 0x10fc17a839500b9 0x25ba052c5490a46 0x2aa40244119861a 0x6c00c8a448093) (w 0x8c4fd82130482 0x6d429582af03be 0x139c1648a488033 0xcaa0a3c7f502c6))) (q (q (w 0xb6424b843d04d6 0x255c4aa8bbf18de 0x6320abc105055e 0x125c27184dd03be) (w 0x120c08782d9177e 0x1a1c4c8895712aa 0xabc082846f0d12 0x34c09d410f81aa)) (q (w 0x64441b406180c2 0x23fc07f814681a7 0x266a0a3c13100ae 0x17fc169415b8a2e) (w 0x5d623a880682c7 0x243a0c6c10d10f9 0x113c1d741c18bf6 0x11cc0db872106ae)))) (q (q (q (w 0x261457f41cf88e2 0x297437a41e988de 0x17ec487860b12e2 0x24720fcc87d0b2a) (w 0x17e456381e918ae 0x2742fd890f11fe 0xde20f4c1f910fa 0xadc5df42098962)) (q (w 0x1cb437689550936 0x22cc48c82af0e6e 0x82448e803b08de 0x24a44d3809d11fe) (w 0x16542fd890f0bf2 0x83e23789188417 0x7a4498820b03c5 0x21f20f1c87d03f2))) (q (q (w 0x27447f41f998ae 0x1cb204ac0950ace 0x5f410786eb0b5e 0x23fc52e88050dea) (w 0x182c4b888e91272 0x11bc2ca85f91252 0x269c15785fb121e 0x278c4598a91123a)) (q (w 0x78c0fc81e91262 0x254498409d90fa 0x201408288b313c6 0x3cc62b891d040a) (w 0x17ec494890f013a 0x25643e89390bf2 0xb8204ec57518f9 0x22cc19886c315aa))))) (q (q (q (q (w 0xfdc3c586fb0dbe 0x232c06d82910f22 0x6740cf88250fbe 0x15fc49841e3832a) (w 0x7e62f78b8e83d3 0x17e451a81e31251 0x7a20f1c91d134e 0x24a44598349062a)) (q (w 0x80c4d385f90aaa 0x62c4238945012a 0x18442b185fb121e 0x243c2b181e3098e) (w 0x131c04a85fb0c22 0x2df20f1c18b108e 0xeea0f4c3e90856 0x34405b417982f2))) (q (q (w 0x1b0c37389b518b2 0xb6405bc6e90e86 0x2bfc4b083588417 0x28b4332422988de) (w 0x17c451e424588de 0x6d409080d70e6e 0x23fc4d3812181aa 0x24a40f18805012a)) (q (w 0x25654885f90382 0x39a0e0c541137d 0xd2442341e389ea 0x9ae03a8c508497) (w 0xa3e04a80011281 0x902155c1cd0449 0x29448e4241871a 0xa3c302890e856f)))) (q (q (q (w 0x15b449882b70136 0x26e43e809b0216 0x42e0cf85fd0be5 0x120c2388473026d) (w 0x108c1ab41378912 0xade1c284891232 0x2234164c6031239 0x66c40d42d78242)) (q (w 0xbb645f80cf05d3 0xb2417ac643123d 0xba2164c121111a 0xb5c1c2848909ce) (w 0x4fa16bc2c9117e 0x1ac16b87370d22 0xb5c16482ec85af 0x97421885c08593))) (q (q (w 0xbb63518bac85af 0x182c00385891105 0xa6e151829a800f 0x2db2151c07516ed) (w 0x17bc0de42fb80a6 0x4fc48c8063018e 0xbfe00383f8818f 0x2a2155c0750555)) (q (w 0x220c0038897002a 0x97404840a985fe 0x1c20688968123 0x28440c8854c84bb) (w 0x1c44b825d0336 0xa0c44580a91102 0x60c44d40a99136 0x26cc2ff852c8307))))))) (q (q (q (q (q (q (w 0x2a444d8007112e 0x4041b140078306 0x9741af89ca8153 0x2c7a003c0070fd6) (w 0x36c5e1418380ce 0xa0e06d8bcc84bb 0x75213bc277000d 0x1a17fca311782)) (q (w 0x1b54467432b8c06 0x180c48f8007066f 0x20ec07e819b1036 0x229c0cf87f90322) (w 0x139c5b7433b802a 0xd5e19d86168687 0xabc1828981058d 0xd5c162436381b6))) (q (q (w 0xc861908006858b 0x42164c2c91205 0x243a1b4c38306d2 0x1a1c8c91d051e) (w 0x9040e943958bfa 0xa4a0e9c2af18b2 0x77c105424180ca 0xd1c16a82408417)) (q (w 0x64109859d0486 0x843278023016e 0x77c15781b50ad2 0xabc05b8c868033) (w 0x46436d83b88043 0x1fd44bc899c8047 0x35454340b78c16 0x21b40da85068483)))) (q (q (q (w 0x143407f82408487 0x315c41b88f31202 0x139c2fd88f10322 0x23fa149c5fb11e2) (w 0xa4e14982d58bee 0xa4c1cec19b102d 0x23cc0a380d28527 0xe742fd84b111e2)) (q (w 0x84c552813481a7 0x1b7c37086c30d1e 0x68440b87d10486 0x228c43681b50336) (w 0x17ec47880d503a6 0x23dc2b1858b11ea 0x21b40698a930c22 0x34e16a819f0526))) (q (q (w 0x11bc6098335021d 0x43e6098687055e 0x141a0a3c4e71021 0x34a0e9c5a907ea) (w 0xe540cf80b71522 0x82e157820a81a7 0x1702121c4f11341 0xb7c15582a304d6)) (q (w 0x119c00a82a70b2e 0xa4e1978bac84d7 0x158c0298b1f0a21 0x127c0068b7b0176) (w 0x12bc23385170a26 0x54146811b01e6 0xa8e21785c08177 0xb7c2f1858105d9))))) (q (q (q (q (w 0x2dea155c46706da 0x179216ac5810782 0xbb623381610ba6 0x145c425874f0a01) (w 0x2784200840b065f 0x145c22843358ba6 0x30d4288439d877a 0xf8c1f380370186)) (q (w 0x340e88a7d01e6 0x16f416b8259073a 0x28417683350bc6 0x6841b5809906a6) (w 0x64400486fd033e 0xb5420d80150336 0xe76257826b08ce 0xd9c12d83350bc5))) (q (q (w 0x119c00a809906a6 0xa8c05d8bd6866b 0xaaa05dc01504b6 0xa4a12dc19b066a) (w 0x1bf412d80bb0c0e 0x119c16a819b002a 0xe7205dc4af04d6 0xcd416082ed0b1a)) (q (w 0x66c05d835106a6 0x2ee23384af05aa 0x21fc49580cd0989 0xcba12dc807104e) (w 0xa4e200840b077a 0xaae0038a1118bd 0x194a176c2a10af9 0x61c882c50002)))) (q (q (q (w 0xcd605d832f802a 0xd9e12781910a35 0x2ec2008405066a 0xac2c08a8e866b) (w 0x13b4260848f079e 0x12ec0048467001a 0xefc208439d8736 0x9e61b58278875f)) (q (w 0x96c1b5c641108d 0x183461a879901fe 0x3a400386170a22 0x170412c80370186) (w 0x158c1f385a905ae 0x9e42f285e3156e 0x112c0cf819114f6 0x540f1800908ce))) (q (q (w 0xe6c1ce83af04d6 0xc4c40240378976 0x300c1b5884881d3 0x14c30687a10d22) (w 0x54162835f01d2 0xfac2b180730322 0x12ec1cd803716f6 0x3544f7403788ce)) (q (w 0xcd401b832e80e7 0x2cdc00240378176 0x209a05dc015000b 0x16cc3c440e98c82) (w 0x18343d086910272 0x3fc02a880c84b7 0x1c06683e10f82 0x1e84348825b0c12)))))) (q (q (q (q (q (w 0x1562b185970c1a 0x181412a85cf0835 0x182400380cd04b6 0x1540748467002a) (w 0x96e0cd81910342 0x11341f9848b1589 0x96c15381ab00f2 0x12ec0cd846700aa)) (q (w 0x96e0d081910176 0xfcc27583990db9 0x18240d58079000e 0x12ec23382a70b2e) (w 0x1a03cc19b104a 0x1e4304809b09d6 0xd7c12d8975104a 0xcbc05d819b002a))) (q (q (w 0x5d400a841680f3 0x1e6197807908f6 0x9642e981f50a15 0x6ac2f485c10466) (w 0x26e00a82a70b2e 0x2ee0fd8b9b1561 0x115c06680e91049 0x123406080f30a22)) (q (w 0x103c03d8007151e 0x157c1d183c50c12 0x2b1426b85030336 0x26c00a82550176) (w 0x13b40d0840b0c0a 0x26e23384bb033e 0x174c14c82330b81 0x119c00a82550136)))) (q (q (q (w 0x144204dc6050816 0x6440d0809b00aa 0x66c00a8079033e 0x15601b82c5065e) (w 0x47c0a0837d07d1 0x15b461a4079824a 0x2ee33e87508137 0x47c53f81d10585)) (q (w 0x25b400840c1895e 0x3a625781250706 0x3a400a80c10175 0x5062898bd681d3) (w 0x15601b80e900a9 0x1ce2074c4af16a1 0xd4c16081758b7a 0x6ae20083510132))) (q (q (w 0x3a4201811f05c6 0xa32074c4670a92 0x119c2cb82ed00f2 0x1144984233895e) (w 0x1162578993002a 0x114092811f0805 0x12ec121404581d2 0x1141b3832e81d3)) (q (w 0xdc02a8401080a 0x23fc3208900806f 0x15601b8015008b 0x2012092c6090721) (w 0x43419d410b8216 0xaf415584188487 0x96e321889c84b3 0x244213cc44b080d))))) (q (q (q (q (w 0xe447842c18c86 0xb5e0368c768073 0x197c2208a190909 0xae2189c8a91432) (w 0x48445d42b98726 0x1aba197c8c1117a 0x207219ac1b5136a 0x209219dc8170242)) (q (w 0x17bc0e04353819a 0x190c04a40d781ae 0x100422e82548383 0x17e42ac8255880e) (w 0x1fba1b3ca930afe 0xe4481432f865e 0x190c0c8832e8073 0xcba1b5ca91000e))) (q (q (w 0xdac094437d8c86 0x17e45548a930962 0x17f4004800b0bf6 0x23cc09087f88253) (w 0x9e412a436b9226 0x1b840fc8a0484ab 0x36c4e382cd154e 0x7e627381b5061a)) (q (w 0x4a413cc5f70129 0xe6632188668253 0x21c406a8a3f041d 0xe443987e910da) (w 0x2a4c54884b103fe 0x17e42fe80071552 0x7fe09480f30bf6 0x21941028c570259)))) (q (q (q (w 0x24005812903fe 0x1272096c8b50253 0x21fc0fa8a931522 0x4b409481ff8afe) (w 0x24040908806825b 0xe721d7c92b073b 0x24ac4888aa91522 0x4a42fe8007025a)) (q (w 0x1852094c5fb0bf2 0x34c4668307071e 0x201c42480d50242 0x27a406481b5123e) (w 0x254495891109a2 0x17ec2fc85f703fe 0x3262fe80070252 0x22d2096c3af10fd))) (q (q (w 0x13c12a40c98192 0x25412d80c883ff 0x17ec138812b0322 0x4ae554857f113e) (w 0x18d212ac37d0731 0x25e439a87e30336 0x11bc3f482718ff6 0xe3e197886686fb)) (q (w 0x11bc192808f1079 0x14dc406408f81aa 0x34c0cd808f1056 0x2a4401c8643071e) (w 0x1d141928728811f 0xdf4047811d1752 0x12c454880390c16 0x4741b58870823b)))))))) (q (q (q (q (q (q (q (w 0xe42af81d703f6 0x2540ff84b10076 0x17dc5548a931522 0x32409585fd000e) (w 0x15fc2fd85f90252 0x23c56f82548077 0x17dc24e81d7012a 0xe44f1812d06d6)) (q (w 0xec0248a930962 0x17f40038a910bf6 0x11bc13885f90afe 0x278c096860b06d6) (w 0x12454984b10072 0x17f40038a910bf6 0x17dc01d80950bf2 0x20ac56f838e811f))) (q (q (w 0x1ec431f850d0c86 0x21b406a820f0e5a 0x23c43887e910e6 0xd9c19886130b86) (w 0x278c34c82e3025a 0x2a4404a84b10072 0x1242fc85f71526 0x17f400385fb0076)) (q (w 0xec1e886ce8077 0x179c2d482d68093 0x11bc12d82a70a4e 0x315c04a88a70c26) (w 0x21942fb8a93116a 0x17e445480070242 0xec45280491146 0x19fc2fe857f0bf6)))) (q (q (q (w 0x35a01dc57f0076 0x1261c28575036a 0x233203cc0791325 0x1b844a983070336) (w 0x3541ef817d104e 0x4bc2638807020a 0x15c147893d05a2 0x24042fe8007055e)) (q (w 0xde448f803b0986 0x138c26e8156811f 0x11642a58687035e 0x11bc168812f06b2) (w 0x3540828057051e 0xa3c49e8807021e 0x17f4003891f00ae 0x2aa401d808f10fe))) (q (q (w 0x4b425c8a92811f 0x1584101808f0a5e 0x324104887e8193 0x12d4064c395011e) (w 0xec16888df011e 0x23e1f7808f0192 0x161c52e40c98c86 0x43e2fd87f701af)) (q (w 0xb2a08eca5d0ff1 0x1cb4334878d0a6a 0x83c186806d0e6e 0x1c23785a70fc6) (w 0x1c33c82af0336 0x34c06b85fd0bf2 0x184c01d8587021e 0x11ec2fb8391011e))))) (q (q (q (q (w 0x35e2c3811d021e 0x2aa4087c0c90fdd 0x35e104827901ae 0x17f400380b90091) (w 0x25e426380d70fd2 0x4da05cc60b1526 0x104c3688c150c42 0xb44097899117ea)) (q (w 0x17e455487fa81af 0x17ec3fb40b98172 0x43c05c857f14ba 0x2e655485f7100a) (w 0x2e0a087c609000d 0xb24489411d820a 0x4ae4c881368253 0x1baa096c4ff05dd))) (q (q (w 0x25641ac41579616 0x1b2c0ec8ad705b2 0x76615782d1025e 0xabc2fb80230129) (w 0x7fe05c803b072a 0xbc40328c191401 0x1a4c0a9808b045a 0x2b5c0b4816b0ce2)) (q (w 0xb4409780fd0202 0x1b644ab830d019a 0xabc08c86e10cce 0x11cc00d864b0272) (w 0xf4c24485eb08e2 0x1a3c066854909ce 0xabc08c86e11392 0x6e05c803b072a)))) (q (q (q (w 0x23c4035820910dd 0x16140ff801b1206 0x17ec05c85f7012a 0x66c19d880c8037) (w 0x8241ca80b90b0a 0x17ec40c41018bf2 0xb6a080c1010336 0xec32188bd1452)) (q (w 0x17dc04a83950172 0x35436641018202 0x17ec080808e82a7 0x6c17441018036) (w 0x32448e401b8202 0x40400d88bf0bee 0x33439281188037 0x40626286c08193))) (q (q (w 0x12442fb85fb0721 0x1c5424c41ff8036 0x1a4439d89c90276 0x11bc38f871d0bea) (w 0x16842fd890901aa 0xe5401d8105055e 0xea104c0b90036 0x95605c801b12be)) (q (w 0x190c12dc1871179 0xaf412a80d50556 0x7fc04780b9072a 0x96c40c42558bf6) (w 0x172428480d684b7 0x35423789191292 0x255408c867504b6 0x1a1c4da899112ae)))))) (q (q (q (q (q (w 0x15242fd82550d12 0xec0828395055e 0x23c30982090172 0x196a06bc01b03fe) (w 0x7fc2c280d701a6 0xc7c47840d7811e 0x19d44184255906e 0x3540be831f0dd6)) (q (w 0x41415782d1025e 0x170c2ac413d827a 0x1bb41d187b70c7e 0x233c1a4850d0dde) (w 0x35c2fd86131072 0xe5400d81ff011e 0xf820bec03b0172 0x5f4237831f07a6))) (q (q (w 0x17ec12a8209027a 0x2e400d8585055e 0x23c30983950076 0x6e2bf80d703fe) (w 0x2b3c27385f710f9 0x1fa44068327145e 0x34c0cf819b0342 0x21cc1c285fb10de)) (q (w 0x17ec43780d31742 0x21fc29b80ec8077 0x131c3f485fb10de 0x8ac01d84b110e2) (w 0x12b4213403b86be 0x34409d408f89fa 0x3f40c140b980c6 0x21c4320818c81af)))) (q (q (q (w 0x3b601d887b10fe 0x106c28982b90a45 0x4f635f8605158a 0xd0c514832b10f9) (w 0x20ac1a4813d10de 0x219443f80ed0322 0x1fa401d887b006e 0x4f60cd880d033e)) (q (w 0xec43d83271869 0x180411f417d8fd2 0x4f40be886f10fe 0xdc43287e901fa) (w 0x644415803b10f6 0x8fa09ec19f0336 0x21fc0be886f09e6 0x212c0cf803b10f6))) (q (q (w 0x4f40cd896d01e6 0x128c03d417d81da 0x5f42b18b7b07e2 0x68428b83bd033e) (w 0x119c07684af027a 0x17bc23e8a2681db 0x26443d086690be2 0x21fa09ec0d50f32)) (q (w 0x219c2fb887d0c86 0x11944ee403b8076 0xec5f6887a82fb 0x30cc2b88730831b) (w 0x8ac3e280fd178a 0x3b4432886d0342 0x19043f4887d002a 0x634433887f033e))))) (q (q (q (q (w 0x6f201dc03b10f6 0x70c00340ed976a 0x6f618e8006831b 0x1a0e1c607000d) (w 0xc6400341c98392 0x72e0e5800683ff 0x1a104c329000d 0x2abc003422b92e2)) (q (w 0x95615e8c5c847f 0x169a11bc2bd046d 0xaf4108425b857a 0x9c615e85be8423) (w 0x1a075c2bd01d5 0x494003410b8216 0x49615e8312800f 0xaae486801b120d))) (q (q (w 0xee215cc1af0599 0xd1c49642bd80ce 0x153a164c2af05b2 0xb62165c4830bde) (w 0x344145415782ae 0x28041a282c881a3 0x12a40d7c1b3035e 0x1b6436f89570d86)) (q (w 0x4400683228367 0xb262578b628517 0x186216bcb3311f9 0x1d9c5c842d981ce) (w 0x144c56242e99642 0x17ec320892685df 0x181449586011252 0x17ec5fc88c885e3)))) (q (q (q (w 0x2d7a189c6011196 0xb9c2b481d7066a 0x14ac11981ab10f6 0xc3401b8927125e) (w 0x43c2fd845f0c0a 0xf041d180bd0016 0x2e07484af10ae 0x2c119c0551281)) (q (w 0x2e2fd860107a2 0x23c00580551045 0x208a005c5fb07a2 0xf4402a88e703c6) (w 0x23e2fd84af16a2 0x542fd83d10465 0x1b040d58b5283c7 0x1940da8335001a))) (q (q (w 0x21ec2b18513093e 0x9ac54785290fba 0x5841e084670342 0x3944018605124e) (w 0x78c047810f061a 0x239c1cd848f0056 0x17ec2578b51006e 0xac23384c08057)) (q (w 0x12bc5a8803711ce 0x2c060402b8bf6 0x133c4a1400b8056 0xc4c2fd88ef0057) (w 0x1d42005c00b0c02 0x17ec47386410c02 0x190449840378eaa 0x172047c9330c02))))))) (q (q (q (q (q (q (w 0x24ba02ec84b05de 0xe4c29185fb011e 0x2dfc253405d80ba 0x1d0c2c8408f8786) (w 0x1ba40dc814f029a 0x233c07e89e7110a 0x211c40288250692 0x6ae15785650c82)) (q (w 0x2d0414c81d704e1 0x21fc4ab8597054e 0x5b410588cd0db2 0x212441380fd0c8e) (w 0xabc0d58945100e 0xc3c45941ab8a92 0x6ae09781ab03c7 0x2ea119c0e50471))) (q (q (w 0x3a430080e701c6 0x12bc22f8393011e 0x39407084028177 0x129c26080ea81c7) (w 0x6ac28c824e81cf 0x2c30280e70746 0x43c30084150802 0x23c07182f10186)) (q (w 0x3a4257845f0726 0x25fa02ec0bb00ba 0x1b644ab88cf0c86 0xb6441182af0232) (w 0x250440189431162 0x17ec300800b00ba 0xe4c04780e3021e 0x17607484af08be)))) (q (q (q (w 0x17602e8503049d 0x49c047c1d10b89 0x17400584af06d2 0x25b40e880128017) (w 0x2ee02e84af017a 0x2ec00585191589 0x129c0a18a788017 0x12bc1b4823306f6)) (q (w 0x2c07080e500ba 0x123c1cd837a8017 0x12bc02e800b06d2 0x129405f84d88017) (w 0x58400580130a26 0x17a2005c4af00ba 0x14326405d854e 0x13b427885fb02c2))) (q (q (w 0xb0a002c00b09e6 0x2432005c4ef09ee 0x12bc28240bb8bee 0x30e4e687f6817b) (w 0x2b42070c057051d 0x30d412c86890a76 0x180413240e39796 0x396466801b1192)) (q (w 0x232432085ff1195 0x38a073c8cd0036 0x204c17e8211171a 0x279409685b90c62) (w 0x160c07388c104ca 0x295444e80d508ca 0x145c2898aef1452 0x22f446685191062))))) (q (q (q (q (w 0x80c00d88c901ca 0x38c27b826481c7 0x2bbc466801b1192 0x6c2071c5170a26) (w 0x6c46480e30c82 0x233c19540e3919a 0x183446587a10dda 0x2302073c8cd0c82)) (q (w 0x23242b980d9014a 0x1e206cc8670036 0x1e62c084af05aa 0x190414288551195) (w 0x23242af81d7190a 0x3ec1fd40e98036 0x16d42a38359035a 0x23041bf83870386))) (q (q (w 0x3a41d186a907ba 0x22dc130874d016a 0x1e8436286910a92 0x2334306879f0e36) (w 0x119403c88bb00d6 0x2bbc06c80e7113a 0x145c28c88310a26 0x6c46480e5117a)) (q (w 0xfea05ac0e310ce 0xd640d680fb01ea 0xdfc0e185b50a8e 0x5c35483dd1182) (w 0x22dc07480b50746 0x1e8436286910a92 0x1ac306879f0e36 0x227423280791176)))) (q (q (q (w 0x20c42898aef01ce 0x36400d88c90a32 0x145c46680e310ce 0x4ea05ac0e5117a) (w 0x18c407d8251019e 0x10dc0bc83d50b72 0x213432086a91196 0x15ec460832f140e)) (q (w 0x1e445d806b016a 0x124446288b708ca 0x227420a81310a92 0x144c577886701ce) (w 0x1e8434885191062 0x1e7c38d87991322 0x38c28b80d90c1a 0x232407288bd119a))) (q (q (w 0x264422440b58036 0xe140fc40d9936a 0x247417a89ce81c7 0xe82072c91b0bee) (w 0x17dc48e407f80fe 0x1a5408e88a681cf 0x13e027805081d3 0x1bfa028c0910165)) (q (w 0x10c0f3409183b6 0x47606a855c81d7 0x1ca096c4b3172d 0x1e8433480d50576) (w 0x29f41c183cc8287 0x190c07041798962 0x6c20581788357 0x11c41c08bb482f3)))))) (q (q (q (q (q (w 0x120c2448025037e 0x1e644c880d500e6 0x1ce1268544804b 0x12220d8c2090c61) (w 0x33c06341bf8c5a 0x74627b89b6818f 0x65c15383c103b9 0x250c00285630e96)) (q (w 0x4e20eec5ff0bee 0x1e84348819b013e 0x244407e81dd0c1a 0x1409889431092) (w 0xd601a81910bee 0x14ca0eec05706ad 0x7740724035806a 0x1fe20f3c3b100ae))) (q (q (w 0x2f9a0f3c1e7021a 0x165c02e82a7059e 0x119c2578029000a 0xc54195405d8bfe) (w 0x1fec136805d0076 0x15242fb85ff1006 0xad41a480050fee 0x17601a81e7033e)) (q (w 0x16e416f836d0e0d 0x3094119c5810a46 0xa402e87fd017a 0x1760f3819f095e) (w 0x13625780290099 0x2bea0f3c5b902c2 0x25fc4a983491316 0xb7a11cc2af121a)))) (q (q (q (w 0x26d43cc860d0ac6 0x17dc63082391786 0x18c417e832106da 0x183c0b0804d09ee) (w 0xd41af800503ce 0x4aa01ac24300ba 0xbe412e405d83ca 0x66c1c287e304b6)) (q (w 0x26444a5812b8ce6 0x18343d087990cd2 0x67c3fb80350fea 0x10fc3fe41e58c02) (w 0x7942b8856b0ff6 0xd40cf87f50d6e 0x17dc40141e58c02 0x28720f2c19f03ca))) (q (q (w 0x28a44bf41af835e 0xd7c2fb890d1286 0x1d820f3c1e50c02 0x61c63042398c02) (w 0x93646789108487 0x18343d086ed0472 0x18040f381e50ae2 0x8e42ff89048473)) (q (w 0x117435642398c02 0x14fc05482b6849f 0x6ec34889911296 0x11e43d08799027a) (w 0x20f447083850c1a 0x17fc0c880d51082 0x8e401a843503ca 0x173c55e40a983ce))))) (q (q (q (q (w 0x6ee2b182d30006 0x15dc2b88731049e 0x1a140f380350ac6 0x79411c80d50152) (w 0x64412a40a983ce 0xb4430081e50152 0x28a441b40a9806a 0x7960c880351202)) (q (w 0x18143c3800310a9 0x43447984ab0052 0x17dc47e40038ac6 0x7943fa40038006) (w 0xd400188f1033e 0x28a447040038152 0x23742ec81fd02b2 0x17fc56084ef17ee))) (q (q (w 0x21542b880a9006a 0x158c2bb803b054e 0x10e401a81630006 0x15c401a819f0ce6) (w 0x7740c041638006 0xcca0b1c60102c6 0x21120c0c7a70036 0x250c0fe81591452)) (q (w 0x2fdc2ec8803125e 0xaac0c084ef02f2 0x58c300819f0ace 0x215401a80a90006) (w 0x15d401d8563054e 0xfc0b180030a86 0x144c3d3400382c6 0x200c514890c807f)))) (q (q (q (w 0x250c1af897f033e 0x1fda0acc5f70c02 0xbf45e18c6104b6 0x13dc2dc81a70c62) (w 0xc30687a10cd2 0x93441c416382b2 0x55660b87f702aa 0x20f41c2813d0a7d)) (q (w 0x1a143cc894b106e 0xd431889a90b52 0x19a44a982fd01aa 0x564001860d0f42) (w 0x13bc342828a827b 0x56400180a9027a 0x1fd209ec19101aa 0x19a401a813d0256))) (q (q (w 0x1e644a589910f42 0x5540ac80030c1a 0x18343d086ed02c6 0x67c0ac80030152) (w 0x73a001c32b0c02 0x2b2c48c806309ca 0x275c38d89c9027e 0x1db43b1876b0d22)) (q (w 0x33c1c2852b0ace 0x15d4634803a806b 0x190440140a98ac6 0x4f600a85108257) (w 0x54402812b100d 0x17e440141558bf6 0xeac240413d827a 0x1ff462b87f90a1a))))))))) (q (q (q (q (q (q (q (q (w 0x7e401d41598036 0x139c1c2825b02b2 0x34c0cd83950fc6 0x4f409587fb0fee) (w 0x1f9400a880502aa 0x57a095c355100e 0x17e4094413d8ace 0x10e02183dc8253)) (q (w 0xea0aac2250075 0x72c01d4159854e 0x58e25b84a082bf 0xea0c0c5950075) (w 0x1acc04e41a7840a 0x27ac01d409d836a 0xf62e7803c8397 0x7aa0e7c39f1201))) (q (q (w 0x16e42f184a70b86 0x25b44998af50a56 0xa40d1829b16ca 0x4c44958467095e) (w 0x1d320eec1ff0412 0xc3ad41e584be 0xea0f2c1e5002a 0xe1417941e78b2e)) (q (w 0x7960f2875083d7 0x103c0f285f70f4d 0x79620484030ea2 0x6c20feca7101c1) (w 0x167423f41b189f6 0x8262ce8b46840b 0xcfa112c64103c9 0x8e61c280e10ace)))) (q (q (q (w 0xea126c29f0075 0xa5401d418d831a 0x946152803a849f 0xea12ac5990075) (w 0x160c01d42598b1e 0x976154803a84b7 0xea12fc2970075 0x1bc01d407780ee)) (q (w 0x7260e4803a80df 0xea0f6c1ed0075 0x7c401d41ef83de 0x7de0fb803a83e3) (w 0xea0fac1f50075 0x73401d41c7838e 0x1d603a803a839b 0xea0f9c1f30075))) (q (q (w 0x86c01d421d843a 0x88e111803a8437 0xab201dc21f0075 0x80c03d421f8406) (w 0x80e33e81e480f7 0x98610185f911cd 0x30ea132c1590445 0x9ae2958ac313b2)) (q (w 0x67c3a6864303c9 0x2de43a2426d8eaa 0x9c430688e684e3 0x20a2138c9b50f32) (w 0x34c473860d0286 0x9c416683070e9a 0x7942b481b50242 0x50e136875f01aa))))) (q (q (q (q (w 0x50c130c2610e51 0x48429187448287 0x1d7c0a1875d06f6 0x16920a1c26104da) (w 0x3541c2813d037e 0x227a0dfc94b1322 0x239c0a182618302 0x17ec3a441438406)) (q (w 0x89447341438286 0x60a0a1c7550286 0x2b7c41a418381e6 0x1ca411c80f301fe) (w 0x1d64136875f0bf2 0x1d7401b87490286 0x1d6a112c0d30036 0x34c1d582251476))) (q (q (w 0x1d2406a81430eb2 0x1d74136875f006e 0x8d407742258036 0xc1c0a1875901aa) (w 0x9b43af80370e92 0xdd402040ef83ca 0xe140df83ab0e5a 0x1062b3820f0a56)) (q (w 0x17e454887290e8a 0x1d74112874d01de 0x3540f283710036 0x50c3ac80370e92) (w 0x80c473826d0ebe 0x6043084037872a 0x80c01b88e681df 0x7d412d803a806f)))) (q (q (q (w 0x6fe2af86b08287 0x1bc11181590bc1 0x7962af89310ada 0x88c101c1590d4d) (w 0x15cc037894503ea 0xc2107c9290dba 0xe42018c1f303f6 0x83c30281e50786)) (q (w 0x71c01d41e58062 0x26435341fb849a 0x12c4a281fb009e 0x23fc4ea81bf0aee) (w 0xea018c03103ca 0xb9458481cd0406 0x175c10e404b928a 0x2c24016802f0a8e))) (q (q (w 0xa340e3821c805b 0x12c016837702b2 0x15dc2ad844b0796 0x23fc4ea86b1037e) (w 0xf4402a8376805b 0x119c164402d805a 0xb6018802c805f 0xc6411808d1545)) (q (w 0x12e49a80d31189 0x6c3fe819f1185 0x93412f823a809f 0x16c0218212837f) (w 0xba2021c7170d82 0xfa02dc4e7070a 0x2fdc3d3403f8a2e 0x190c2f389410b72)))))) (q (q (q (q (q (w 0x736258815a838f 0x16d40ac82590bcd 0x19bc5cf41e588ca 0x6419e802083f7) (w 0x860fa8c828033 0x82a100c66f0401 0x6dc06f4203820a 0x82e4eb871b01bf)) (q (w 0x83e0fa825b0445 0x612109c3010605 0x18945ed82b31086 0xc5c24185ad09ba) (w 0x1b844eb8aa71392 0xe2c1c686d90dbe 0x15a40da89c3059a 0x616070846f0a56))) (q (q (w 0x40c1da8a39110d 0x88e03282568207 0x1d1a040c4470101 0x7b60de827703da) (w 0x2eba112c0cf0d09 0x14ac09e84e9036e 0x79c0f98264846b 0x63410e41f380de)) (q (w 0x96c0f88116849b 0x7c60f38460822f 0x9b62f1825b0ba5 0x340088013006d) (w 0x4627b84ef001b 0x201c04f80d50361 0x8d426f8b548027 0x26444a589d70e36)))) (q (q (q (w 0x9c63cc87970f3e 0x65441382778c1a 0x12cc0148af5082a 0x23b408682c50c3e) (w 0x6c2145c6451266 0x31c09e88270b52 0x1a444c8894b05e6 0x23b430687a10f32)) (q (w 0xa2a063c6451266 0x31c40384b302b6 0x31e322810d058a 0x3c41ec83a30941) (w 0x1e643cf82710e36 0x23b430f84b30c1a 0x191427d88271266 0x43416280110a2e))) (q (q (w 0x3c415f880681e3 0x191426d84fb104e 0x31c42e832a81e3 0x2354495893301e2) (w 0x31e322890111ba 0x1be41b2802111b1 0x21240ff8827076e 0x146414281bf032a)) (q (w 0x7440be885505fa 0xb14259802915ea 0x8612d8645021a 0x82078c2f317d1) (w 0x3c440384b302b6 0x43416286450656 0xcac0b3809c8043 0xa440e882fd032a))))) (q (q (q (q (w 0xa43f08af500d2 0x43416284b3033a 0x48419540698c8a 0x24040348167900e) (w 0x12cc0b340698c8a 0x1a428b845d0a52 0x240408682c50042 0x198c5f440218c8a)) (q (w 0x136c12d85dd0b52 0xf1c25984a080d3 0x27c2ed41678a2e 0x11740348167100e) (w 0x13ec2778011044e 0x31c01084db09ee 0xb1448088d511ba 0x86322892b021a))) (q (q (w 0x7c42ee825f0ba5 0x87c2f1406983ce 0xcaa063c5d304a6 0x6540ce80c7046e) (w 0x16e403481d106be 0x212c257802915ea 0x275c0ee41b188ce 0x1e5c0798053072e)) (q (w 0x183404d87890f32 0x1a40d888070026 0x146457a81d10b72 0x119c1af8bd71096) (w 0x244401084af0052 0x24cc0cb810d058a 0x4e32285ff1256 0x58c403809f1869)))) (q (q (q (w 0x2c28e896d01e6 0x65c00984fb0022 0x191448885ff0042 0x9ca009c10d058a) (w 0x129c2e88519028a 0x2bc31885dd02fa 0x2f9c2f38b7d03d2 0x4c2c083c1005e)) (q (w 0x17fc01084af08ce 0xb141af86451222 0x17bc5864013821a 0xc00a88a48043) (w 0x105413b40af917a 0x281c31e815b15de 0x230c2b585ff1182 0x67c0d480291176))) (q (q (w 0xb1430f81310966 0x51600980af021a 0x11c40db8073164d 0x14ac2d2813d0912) (w 0x17fc4608a071486 0x26444a589d70e36 0x18343cc87970f3e 0x15ac45b861f01aa)) (q (w 0x230c3f7832b1176 0x1ce0a28013015e 0x22a42d48a9f0b49 0x26444a585ff024a) (w 0x228c3f6860d0f32 0x5437281258656 0x2bc0a280730006 0x17438540738026))))))) (q (q (q (q (q (q (w 0x15ac30683490f32 0x174096889c80bb 0x145c21a84db01b6 0x2bc37188c5119a) (w 0xb14008818b1062 0x1cc1958013021a 0x17600988bb1186 0x4ec2418021026d)) (q (w 0x1e5c348899113ae 0x1ac0ea87a10f32 0xafc46040218ad6 0x15ac02e87ef0bfe) (w 0x2bc45d88c30dc6 0x17603984db0026 0x36456583090049 0xcac30687991322))) (q (q (w 0x22ac40881330042 0x4bc3f688a30dca 0xc0cf8015040e 0x13ec008843500ba) (w 0x2bc086807309b6 0x15c443040218026 0x36c2ff88c1140e 0xbf431e80af1176)) (q (w 0x4c0ad8aef03a2 0x43416284b30052 0x15c407840258656 0x22ec2ff88c1140e) (w 0x4c01287ef015e 0x238c09240258656 0xc0cf80150bfe 0x9600980af004a)))) (q (q (q (w 0x1fbc565857113a5 0x136c45d86e31182 0x204415f88a880bb 0x540dd87ed1146) (w 0x17fc0b3805d0006 0x9426d84fb0022 0x2bc08682c50042 0x8dc06340218026)) (q (w 0x962338195033a 0x943f780d50325 0x2bc46180690ada 0x23042dc81d108ce) (w 0xa44258aef0bfe 0x8408682c5095e 0x4543f740258026 0x2d425380470e9a))) (q (q (w 0x16041e0802f05aa 0x11e2578bd708ce 0x4c02380250655 0x9608682c50042) (w 0x1f240348c1b0445 0x1fb440882330b72 0x17fc02681a10336 0x94001819f002a)) (q (w 0xb1400980af1096 0x960108467021a 0x2df2023c51702c5 0x33c04d81e70bfe) (w 0x119c05780470fde 0x3cc00584f7095e 0xb14010801112da 0x9400986e3021a))))) (q (q (q (q (w 0x4405e80131186 0x4341628021004a 0x4cc60d8c348017 0x67c00a85ff0fda) (w 0x3cc05e800b0006 0x9427d801112da 0xb1400980af0042 0x3b2005c601021a)) (q (w 0x5ac0b4801d029e 0x6dc2748b210c52 0x1a744eb8719154e 0x122439b872d0e66) (w 0x2a9c5c240118a56 0x33c56587330022 0x2c1bb40118a56 0x22cc17f88468027))) (q (q (w 0x22ca00ec931100a 0x1f2010c9310212 0x2c0894025847e 0x60058000808f) (w 0x1360058ab31221 0x1442022c00b0089 0x2c0f1405d8016 0x211c06b87de80d3)) (q (w 0x27c342884880e7 0x684039407d8c82 0x11c022800b0322 0x4c034819f00ba) (w 0x26e0d087e080e7 0x19040c8884901ae 0x174023804500e6 0x1ce0348013033e)))) (q (q (q (w 0x764a2824b0039 0x4a05ac1a10fbd 0x2d205ec00b07fa 0x2d60cd8825057a) (w 0x2c0cd8353073d 0x1a4405a40c78026 0x2c05e860d0f42 0x2d602380450026)) (q (w 0x2d432085330025 0x209c15e809a817b 0x2d432080130336 0x11c30687a10d22) (w 0x132204dc045017a 0x2ac04040b58336 0xb9454183a312d6 0x2c2411f821a817b))) (q (q (w 0x14ac0c680bd05ba 0xdbc4948ac70132 0xe7c0ac81ed0386 0x24c4023804d019e) (w 0x19c0cd8825000e 0x2c03981a10fbe 0x26c0cf805d008a 0x7ec17240998026)) (q (w 0x2642558183017b 0x2c00381a10fbe 0x1740398047008a 0x1ce009809b033e) (w 0x70c49588d50021 0x13427380cf073e 0x1140cf805d008e 0x209c499893d11da)))))) (q (q (q (q (q (w 0x26c0c888490336 0x43c03986410026 0x67c02e40118136 0x15dc06340478026) (w 0x209407e833680e7 0x4c1af819b12ea 0x2660058945008e 0xb402984bf1049)) (q (w 0x22cc0fa820f0336 0x4c12d81590132 0x1cc00580470022 0x293a016c047008a) (w 0x14c4ab803b03ae 0xabc0b680c90db2 0x1f8403380228077 0xabc0cd81a1104e))) (q (q (w 0x11c022801300d2 0x1c22039c02d0c82 0x209c0d6830d019a 0x9940cd821d00a6) (w 0x96c0ac807303ea 0x190402380110026 0x15dc05a4073805a 0x11c016864100e6)) (q (w 0x2752016c0450026 0x75c619821d02be 0x19c07e8b61178a 0x83c1e48024808f) (w 0x1f7c02388b303da 0x1c0c888470342 0x174022800b128a 0x564008825b033e)))) (q (q (q (w 0x1d1a003c02d0026 0x35c45a81f5049a 0x6843f081c311ba 0x1c32081911092) (w 0x44022825b02b2 0x4c016819f00ba 0x95c087890e800f 0x15dc035819b104a)) (q (w 0x67c02e8007008a 0x460058013005a 0x66c019809f039d 0x1c2bb80110c82) (w 0x114016819f00ba 0x28a442340078026 0xc3435c4011928a 0x1904424882701fa))) (q (q (w 0x66c0268c610022 0x1a40cf805d0322 0x1c1e8800b00aa 0x1b5c41240118026) (w 0xea012c945108e 0x209c07481e702b2 0xb140128641001e 0xf4402a8069000a)) (q (w 0x6440cf805d000e 0x11ec00580130336 0x24ac22d81b50022 0x943208849104e) (w 0x440028605058a 0x67c02e805500d2 0x4c005819b0322 0x2092007c00707a2))))) (q (q (q (q (w 0x1341af8975044a 0x154034819f00ba 0x66c00383d10016 0x1340c8807d0026) (w 0x154034819f00ba 0x4c0cd800707a2 0x3c0e186dc8023 0x802012c0110016)) (q (w 0x65c0af821d04fe 0x425780250c82 0x179400783d100aa 0x79c233801302b2) (w 0x2f9a012c011000e 0xb7c01280a50782 0x119c00981e702b2 0x960038001095e))) (q (q (w 0x1904499856d0021 0x1540348191003a 0x67c00383d10016 0x1ea005c0250026) (w 0xb5401781a114ca 0x12bc012800b0b02 0x67c003800108ce 0x3c08740018026)) (q (w 0x1dc0aa40018002 0xabc0e2400784a2 0x3e1838a5a8017 0x24aa008c2591729) (w 0x4e480893307ae 0xdfc0d6825909a5 0x169456882cd124e 0x249a00ec9b501aa)))) (q (q (q (w 0xb62ba80258c0a 0xb02019c14102f1 0xee2fb80950bf6 0x2c2022c4b901dd) (w 0x201c2b481b501aa 0x190c499892b0fc2 0x25400d85f90332 0x9840ca803b0bee)) (q (w 0x9e42738680808f 0x70201dc0470076 0x180426740478bee 0xec4a1803b121a) (w 0xdfc38286f8809b 0x5bc148843306ca 0x11940cc82fd0fba 0x1e9c1a089b90b72))) (q (q (w 0x624014815b108a 0x48422140559006 0x200c02a84af11fa 0x23f40f5815280ab) (w 0x440f88563124e 0xc6c3ee81bf10aa 0x26e42dc84650332 0x46014815b0f4e)) (q (w 0x200c08e81990fb9 0x2841e3803c80bb 0x8ec1a78189001a 0x16ec08b80a90332) (w 0x744318892f007e 0x7417982fd0ace 0x249c1c2805d0d12 0x4425788fd0bfe)))))))) (q (q (q (q (q (q (w 0x136c008c80300aa 0xec267803b009a 0x23f40908926807b 0xec01e8942809b) (w 0xd6c108403d832a 0x17fc026890c80ab 0x127c540860100e2 0xd92026c03f05c6)) (q (w 0x1bdc1668135041a 0x1bac4ab89b50d1e 0x22c446780fd0dce 0xd0428f81a3009a) (w 0xc1442281d100aa 0x334015803f1286 0xd7c28c88231006 0x9741368854809b))) (q (q (w 0x74411b804d0346 0xfc01584650b72 0x1361af85170a32 0x139c09084431281) (w 0x12ac257890d11fa 0xec01e88231006 0xa40ad800c80d3 0x1c6015802982fa)) (q (w 0xec01e804d00d2 0x134038406989b6 0x1c626d803b007a 0x2cc062808313b5) (w 0xc140bd809304ce 0x24bc01a823480e7 0x5240e3856304b6 0xd04287836500e6)))) (q (q (q (w 0x1dc438b86a10df2 0x9742368053070a 0x2ba432c811d0fba 0x166c390843500b2) (w 0x1a2409c813f00c6 0x3341828941003a 0x1ee4324893511ca 0x18c0c788450b36)) (q (w 0x4e408e813f0fba 0x742ff8689124e 0x137c27284e71282 0x12ac257890d11fa) (w 0xc14472806900e2 0xf44118803019a 0x6d4221401d8076 0xd63ee82910df6))) (q (q (w 0x22c42f1828506c5 0x22c202cc2e30ba6 0xa142ab83631906 0x16412d85e70bba) (w 0x85202cc5b9094e 0xd2034c0f30236 0x1a6c034805901b6 0x7441a0823700aa)) (q (w 0xfc0ce8521108a 0xd7c01485170a32 0xd62598823060a 0xec00e803d09b6) (w 0xec4a1803b099e 0xee0ef81b2803b 0x184201ec30b0571 0x93c5a7405584aa))))) (q (q (q (q (w 0x26d40b282c680b3 0x3f41a486e7110a 0x1a606682af119e 0xe00180151161) (w 0xbdc093835106dd 0x1f3426c80bf02ba 0x56c23287a70ed2 0x243425581910a52)) (q (w 0x250426d882309ce 0x7446481590006 0x5600e88c90336 0x25dc31f834b01d5) (w 0x275c3d88a8d157e 0x8c0dc86870562 0x3343098709027e 0x239449a8069061a))) (q (q (w 0x211427084150a06 0x208c0d086f30a32 0x200c1e880031282 0x249c49785671286) (w 0x232400a803f03ca 0x7d43a34023803a 0x1c403488b080e3 0x8c12d85e70b7a)) (q (w 0x23240ac88031046 0x21142818943003a 0x5401f84650a32 0x5600e88c90336) (w 0x2504002861d1219 0x74c14c40238006 0x14844938c0b036a 0x200c4978a150c0a)))) (q (q (q (w 0x56c41180031282 0xcd434440718956 0x3cc49381350aea 0x23f403587690c0a) (w 0x12ac4018823019a 0x2141c4802680e7 0x4d407a80fb07f6 0x141c34486c10dbe)) (q (w 0xb449381b5066a 0x1cc281860500d2 0x250c3ee80710a92 0x12ac0c881a1108a) (w 0x139c066830d121a 0x250447284db1046 0x23f400a806b0006 0x200c00e88c90046))) (q (q (w 0x5600e88c90336 0x22f2011c4870fed 0x9e2fd881309ce 0x241418681b50e11) (w 0xf443e885f91032 0x31840d080ef01a6 0x17ec2fb80950046 0xb600a84b10336)) (q (w 0x8c01684e70675 0xf442fd85f7012a 0x17e407780d30336 0x85a011c0150962) (w 0x177414285a90202 0x2f9a016c1b50852 0x9ec17382df093e 0xb42e9827f0502)))))) (q (q (w 0x22f419780d50b26 0x15a4032889d0bf6 0x6643e580ef0032 0x23042fb8095004e) (w 0x8c46687ef1186 0xcc00684650a52 0x6c25885f9039a 0x3600e84db002a)) (w 0x5600e88c9033e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,121),(1,139104865493112),(2,14430150857),(3,8560194579840212541480),(5,11363757329598632009769),(6,968357490822193205),(7,864776898751209525),(8,344406965854521531893202129622151916429365),(9,881482829618434683717688926249),(10,1117010913141694517),(12,38387195256937462955843609),(13,2040039),(14,968339896823980085),(16,623991299749632836744430034969),(18,136353737015396),(20,1139532766281138391),(21,138555109081153),(23,1044962121573015688),(24,47192624274229454968167250124931039263),(26,42041865949038272899292916040849694773),(27,9798992004),(28,75264044950195159594098772),(29,51344007465686460214930986561232511001),(30,11363757328498583478292),(31,1117015317564457080),(32,170158299319653759751572497931187377086484),(33,125732122491488924701327367),(34,136903627317288),(35,16711147585),(36,3726625148993387438100),(37,65977878904896),(38,614085665032794728734369783861),(39,136896043286552),(40,586846449257846766231025156228),(42,136903694819368),(43,16979255381),(44,869298094457872424),(45,20771378191899166632367094494142898196),(46,693321381193591313216903389237),(47,126034243265919892595023877),(48,10330559509787341668357),(54,37783433354946641343717405),(55,110510113611816),(58,110510113595432),(59,110510650499112),(60,1040449725382860983),(63,574473699875714457777005248644),(64,129756265242800),(69,1207024624592855044),(70,9150287705672744869909),(71,972895730703868054),(72,419245490406791952519344049422618696253446),(74,16913473660),(75,38365811920806453636391324482660539411576364630033),(78,250085953045702788528489005064),(81,131402243891334),(82,127008962699465),(85,586815014419263926450411569160),(87,139102448681024),(91,136899398795288),(92,10330505473188882989061),(93,139102448975956),(94,8486475169636829028502),(96,968386083561070739),(97,116553870213144),(100,37780887443024900887068680),(104,11363433067675876794373),(105,16711688264),(108,15384998935372755279892),(111,17979630097842858151111933999928537181339597799759201393754116),(112,8322211925),(113,37782658488106155097006109),(114,117658012811350),(115,136903559970902),(119,16711876648),(129,31133049957863237821300743),(131,119998505593084561550729220),(132,3800421132487614603289),(133,138546787024920),(135,1744948),(136,10478164997471759212564),(140,11363757328498918924313),(144,3726625148993387438105),(145,999917878961954975),(148,75263528432284618715373593),(149,869299743725125656),(151,1491011),(161,8523220017553651859496),(163,6715317473097865142326),(168,389329884951174371177438964367626783047694),(170,1044931881580167208),(171,16624574865259053319356424),(172,12953460776),(176,14430101705),(179,127008023109785),(186,69520909401230075711832237),(191,16711753881),(192,16712015912),(194,17614360282429496646496306924706144276),(210,3991983132392807325053001755931206494487461892),(211,16711360552),(213,69824827531329),(215,422001312835929902599890839002511841738777),(222,106115557072948),(225,1876020),(228,90718635196456),(229,905329639114735656),(236,1182055203657258123062764038749078108659400708),(243,15638011944),(246,869298644212678696),(247,96218475716648),(249,905329640255578152),(251,127004801294376),(252,309515538334565630801816657949),(254,1531271707766267929),(257,31133566489222998286213145),(258,4021840609816753848364),(259,7181353014),(260,32946918338680239438708780),(261,21545544932026387227182504230299722810808166063516315421818884),(265,1387177408666705940),(268,122060556402769),(272,7261909808262209505806627541467208),(276,255041945365640239257001074710),(277,8322482228),(279,869294789479309335),(280,1769972931565568044),(284,3800484190580992712726),(286,11363577191111229612061),(288,28413151353713248545480726),(289,7822288769395663773717),(290,255041945365640247503338283028),(291,128108607766600),(292,127555160875089),(301,15638257704),(302,11879456808),(304,16711868456),(305,125351036977176),(308,1062977070844797104),(309,257522661737848336671320621092),(311,31435023117833409453522952),(316,2039932),(318,12618144960200965808201),(321,11363757346091440709661),(323,1116998269227999352),(324,14610298719827592028177),(326,106115154411670),(329,1135025317490532508),(332,8707908164362255843521),(334,136347831435329),(337,1135037413527888044),(350,10330505473189151449105),(352,116556621840449),(357,7261944470583309496451026114625556),(362,8523368657784785150085),(363,84633957858870501090467860),(365,105557411479580),(367,129757942980784),(373,108202919607636519910301769),(374,1044947826982265005),(381,1896090761347383316),(392,886432171481282662989499785299),(406,13134545706772720951337),(407,564564738362135384879714967593),(412,136349710483520),(413,564561109960881122918252380185),(422,8486204891529061244949),(430,105015575683230),(432,3210116310531607797785),(442,68623504908040331697814292930874253321),(456,138552828133500),(458,2039860),(464,1026937276964839556),(467,136347764326487),(470,1540281106178498585),(489,4612068869479248314397),(491,107598198429891477224464425),(496,12952256540),(498,31133566511758590756855849),(503,16711139412),(511,15053020595190753755202),(528,14295220324),(530,108211478896886720404004943),(546,130568047225458517709733902),(551,14647043593583743614985),(553,11437445226701668032534),(571,1540282755445891091),(615,1135043454063018049),(643,11363757328497979400217),(657,127008023060676),(667,4685864854621132136473),(688,16711139428),(717,14647012049144898576388),(719,3948067158065498464297),(728,8412399899736201928725),(736,1135037413527748780),(741,1648378493358686254),(742,136352394838044),(745,131407076245678),(746,38386789356510245831254036),(785,106115086336030),(793,89464347903048400192700433),(798,10268180508),(805,37783433354946639397535773),(806,1117014217918627960),(811,109959551975489),(814,1842008532686258180),(819,3514653),(820,3547445),(821,228700096462856),(822,106113072857112),(827,3481873),(833,1139547059999326328),(837,3449113),(839,3514649),(840,3547417),(842,819741999438700567),(843,3416349),(845,16979525716),(846,3547421),(847,3383583),(850,3514655),(860,2213857015963387609108),(861,4612077878327770497053),(862,28412966764657727445843988),(866,3547433),(868,136904834859108),(873,1040453574210543817),(886,3547447),(887,4685864846376405737503),(888,3210003715043230949396),(889,9150485859658302169097),(896,711652309847171095),(908,3481929),(914,1391626030229389320),(917,4685864854622742945823),(927,3514711),(935,122060220833990),(939,386578382959305066761281567924922548912145),(946,10268532800),(948,122060220833942),(953,2535603289261842429467073706270749),(959,116561185243152),(966,1860053722890649650),(967,126034354072493372836585513),(970,51177427936563469212387987540404125700),(980,3416445),(1103,16712007895),(1111,30528771529025051397619720),(1127,11437553313092724842521),(1130,1026930674659663941),(1191,3468379737509561810952),(1194,3383639),(1195,3383607),(1197,2287643992258225815572),(1214,136350113136704),(1215,136347495432222),(1221,2548021),(1242,3416373),(1259,3383655),(1279,12581147876616525348872),(1283,8412616123095850721344),(1296,267426484283635815526437519368),(1313,841868142865338988141386137620),(1324,136904768675993),(1339,2150128559605231334346751075393563),(1344,9150553435095270719608),(1346,1116958684661604383),(1350,314470321470415540720478142508),(1351,1044953874296242312),(1352,2040009),(1355,13208620918393929523298),(1356,389300641935207681905832873525591345864708),(1363,3481957),(1373,12282355862),(1381,102762421323924269040902169),(1382,1265562078530797588),(1383,3394583752915957219336),(1392,9150553440590747844638),(1424,13134568226422474448964),(1432,108312969494662),(1458,8523368657784785150088),(1468,16711868617),(1470,574473094970082798742581878982),(1476,11437445232199360462895),(1505,1387141674270367764),(1513,118761685901462),(1515,122060556394697),(1521,11363577191111095369757),(1527,8560329700476840386693),(1529,15680200877151237996552),(1557,15237433991081979469849),(1575,16712007893),(1592,12618144951404268347417)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2714885 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x139c011c5fb1179 0x67c40985f7012a 0x740068015032a 0x5cc14480ac801b) (w 0x19404281350b36 0x1c945e14015829a 0x48a00ec30d019a 0x12bc04740278a32)) (q (w 0xce0328134805b 0x25fa00ec0fd0039 0x46436c8957119e 0x23240018941055e) (w 0x23242e689431006 0x16f412d85e680d3 0x193410c4071817a 0x14f429c808107b6))) (q (q (w 0x1c64166862f0b52 0x1a2434689b50f52 0xe8c3028135124e 0x343b4874f01e6) (w 0xc3406688fd02b2 0xc4a0819b1046 0x23240d086f30956 0x115422240739006)) (q (w 0x21c53b87950752 0x5ac31c834b02ee 0x26d402f809702d2 0x1a24348868b0d2e) (w 0x17e18680cd026a 0x17c07980710519 0x14843028415124e 0x1bcc0398503007e)))) (q (q (q (w 0x6440d088450fba 0x239449a800d0956 0x208c47e81591006 0x184c03488b10336) (w 0xfe46480031282 0x243406c86890579 0x33447e800d007e 0x66c411830d1006)) (q (w 0x6843ee80031282 0x192a01fc9431192 0x22c415789430c26 0x1448680031282) (w 0xb7c0cd88230b52 0x232401f815903ce 0x5545988a8e80bf 0xde0f3803700ea))) (q (q (w 0x47c034c2ed0519 0x17c0f980370182 0x56401f84af03ce 0x143c54c40379192) (w 0x22410282090696 0x84c317814f010a 0x1a7c0b4816b007a 0x1a1c34b89b50f52)) (q (w 0xc3406681350d12 0x29c00a403f8c26 0x1a3c333816902d6 0x141c36f86e10cee) (w 0x33403581b5013a 0x208c0128015861a 0x684422819b0fba 0x239449a800d0322))))) (q (q (q (q (w 0x232400189411006 0xb5a012c8fd006e 0xc3402fc0d90d12 0x23240018941001a) (w 0x200c012890d01aa 0x9646485cd006e 0x3f4141898b08a5 0x3cc032803e80e3)) (q (w 0x16d40d0802d0fba 0x239449a800d0532 0x2940b0852f08ce 0x250401b8191108a) (w 0x163440188c90006 0x24ba01fc943004a 0x74038805316ca 0x2a3400f81a4803b))) (q (q (w 0x7e19685690a56 0xb545be8a8100d1 0x7c49783c1048e 0x184c31785ad0b56) (w 0xf444728935001a 0xc3423384af000a 0x249c00189411046 0x52c00e88b11286)) (q (w 0x5a40b58031029a 0x275c55386670f5e 0x1b6436f86e10cd2 0xfc49381b50a0e) (w 0x25040068823061a 0x119c25780370006 0x3544648191108a 0x200c0128005121a)))) (q (q (q (w 0x190c00ec8c90336 0xaa012c943003f 0x2c82018c01d0bfe 0x19c4497808b0ace) (w 0xacc0d6844f0286 0xb340b5825d1162 0x18c033823d17c6 0x1a7455380530de6)) (q (w 0x1cdc3998acf0cd2 0x23f44728acb070a 0xde1828803019a 0x1a6c012c0251281) (w 0x208c0188927006e 0x17201bc01d001a 0x243406a8385159a 0xac401800d0c02))) (q (q (w 0x7401b8031124e 0x17c486403191fa 0x13cc0268028806f 0xdc01284ab003a) (w 0x3441180cd060a 0x964018031003a 0x180448680111285 0xac012801d09f6)) (q (w 0x1345eb4025803a 0x7401281610d06 0xa400f89408053 0x13ec008401f9286) (w 0x250c002890d003a 0x250c2678025003e 0x7619c8011803a 0x4427980351285)))))) (q (q (q (q (q (w 0x1d5c422401f8056 0x10d40ce818b0fba 0x344a180350d06 0x208c18288e5126a) (w 0x199c5c4802b0022 0x8f436c86e112ae 0x208c00f890d01b6 0x7e497801d055e)) (q (w 0x250c01a8bd30d05 0x22c4259811b003a 0x740158011003e 0xd40b38682803f) (w 0x7c008801d1286 0x2504321801c803f 0x440ca8943003e 0x764ff84888023))) (q (q (w 0x19a437681df035d 0x1cdc3bb82ca803f 0x19aa00fc01f03be 0x3dc0ec402581b2) (w 0x171c005821301a2 0x77c00f803b02ae 0x2e06a806b055e 0x7e41e81871039)) (q (w 0x42014c2610021 0x484483402b8bf6 0x6c02780319242 0x48400c8910806b) (w 0x24ac00589048033 0x4bc2fb80951246 0x34c01a82d10032 0x206400a877e8017)))) (q (q (q (w 0x2294013819b1072 0x81c06988d3120a 0x9200ac4b10922 0x16c40cd833b061a) (w 0x17dc04a80150242 0x158c069806b0016 0x19b2005c58b0bf6 0x1fdc2fb809501c6)) (q (w 0x162c2fd800b0ff6 0x44006889f01a6 0x17ec197400b8052 0xa4008800b0bf2) (w 0x2444090892a8017 0x17e401580471202 0x36005801104c2 0x201c2fb86431009))) (q (q (w 0x2de4008800b001a 0x7e431e400b8022 0x281c46085f71196 0x67c45d88bd0bf2) (w 0x1142fd8047001b 0x18cc0ce87e0802b 0x24ac3b681b50d8a 0x24442b785f90026)) (q (w 0x3400a89331202 0x3600d80450bf6 0x2c006859314b1 0x33435c400b8022) (w 0x2c1d3891a801b 0x19a404885508023 0x36439b85f10ee2 0xc3427381fd07a6))))) (q (q (q (q (w 0x4e070846f01aa 0x542006c30d0019 0x1e142e5822d04ea 0x11dc31f81070d26) (w 0x1cfc3db80b9075a 0x1bac37686870d4a 0xd2446783a51856 0x184c07f86ef001a)) (q (w 0x2a1435e400d8a1a 0x211407f80cd061a 0x2504005891b12fa 0xe40188c90006) (w 0x208c00ac19b1191 0x11bc03640038006 0x18ac1a587948033 0xf41098a8d0c7e))) (q (q (w 0x1a4433487b500c2 0x138c26e87410e7e 0x184c286824118e2 0x354237810301fe) (w 0x4614e8010804b 0x44464819f0006 0x460d5890c8007 0x22aa00ac6430029)) (q (w 0x9e00d804f020a 0x1ffa014c06b04dd 0x3943fc402b8eca 0xde2618054806b) (w 0xee3fa819f1175 0xc00585fb1205 0x19c124801c807f 0x159c186805b09ce)))) (q (q (q (w 0x244c40d87d5070a 0x5642fc819b0342 0x6c48a88bf01a6 0xfc06a800b01ce) (w 0x39c32180030302 0x2c48f80030016 0x22fc09480d2803b 0xfc23d800b0006)) (q (w 0x2c0738643003a 0x76005891f0006 0xa01fc5f70005 0xc341f0404584f2) (w 0x15606988cc809b 0x13441c82430de1 0x6c48383ab0dde 0x16e00180d3003a))) (q (q (w 0x244201cc5f90071 0x12f401c88a500b6 0xc00580ef006e 0xdc62788bc806f) (w 0xde0018181008a 0x384395804d0de1 0x66c0a3404581aa 0x20bc34a850d0482)) (q (w 0x7402280e10322 0x159c0338a20808b 0x1f041d5852b070a 0x16a400c881f103a) (w 0x66c2fc81a104d2 0x60400d8613008a 0x34c0ac801d01c2 0xcc44ad40198006))))))) (q (q (q (q (q (q (w 0x35437882fd06de 0x1160c88695116a 0x14ac2b380670155 0x23543f082690756) (w 0x17e40d089331256 0x5641e88019008a 0xc0c0801b01a6 0x1aec16d4019803a)) (q (w 0x74070889d055e 0x11439588cc808b 0xdc00c801d113a 0xeac1ba8bf2808b) (w 0x14ac2b3872d0e66 0x23045038a431176 0x11416885f91522 0x6c00c88b71186))) (q (q (w 0xdc06a846f0006 0x17ec0014019803a 0xfc04a82c1006f 0x72022c0030032) (w 0x13602280190356 0x7402683611169 0x24aa00cc0450032 0x38447689330082)) (q (w 0x2404168801b01aa 0x74022804d1522 0x6600180190bf2 0xabc00680c907c1) (w 0x1ac46188ab004e 0x6c00e803f0042 0x188a006c0190006 0xeac035894f0a1a)))) (q (q (q (w 0x7400c822f0212 0x640068109113a 0x2a4445d400d803a 0x36001800d01a6) (w 0x34010c0470005 0xc00d8932801b 0x42445a4027801a 0x3400c801d004e)) (q (w 0x34c00688cc807f 0x22d2020c003007e 0x3400e84210406 0x23c2006c0270032) (w 0x3454888a306c2 0x74001803f0082 0x6c2fc8030801b 0x2ba013c0190006))) (q (q (w 0x1684175403180ae 0x9f42128a8d07fe 0x25544eb8213007a 0x4fc3448687136a) (w 0xeac2b7806b0052 0x11bc08183870cba 0x9141c0822901f2 0x17e4491402981aa)) (q (w 0x9141b98028807b 0xf44013803901aa 0xe4400680190006 0xdc005801d0062) (w 0x6140c4800e8053 0x3542fc88311182 0x230c45b88bd004a 0x6c01480d30096))))) (q (q (q (q (w 0xc41c880030032 0x8401b800b003a 0x23342fc801e801f 0x8600788ec803f) (w 0x2c1e880370071 0x8a006c003001a 0x36001800d01a6 0x40c00980ff003d)) (q (w 0xf42b783ab0452 0xc0108049004e 0x11bc23d800f0032 0x15400680d5003a) (w 0xa006c00f0006 0x1582009c00f07de 0x24cc49e88ed030a 0x3c00180190036))) (q (q (w 0x74070830701aa 0x252006c013001a 0xdc06180bb0582 0xa007c00d0006) (w 0x64438040138bf2 0x1fb409582e28033 0x1fec11c80f30032 0x3c01a87ef0026)) (q (w 0x6c00581a70ffa 0x201a00cc00d0006 0x6400181a70356 0x2c0068035001e) (w 0x1dac0f0820a8033 0x32c06e826b0ec6 0x6d41eb852b09c6 0x98c1f28049070a)))) (q (q (q (w 0xac027856f0026 0xd400780e10006 0x76005800d0032 0x38432180131255) (w 0x34007801d006a 0x190c00e40138016 0x2c01a800f01c2 0x7e0068807001a)) (q (w 0x1b2402481950699 0x3c00c801b0c22 0x6e001801f098e 0x138c38b877101bd) (w 0x32c06e878f0086 0x6d429583e50b3e 0x15bc0098049070a 0x74183801b0756))) (q (q (w 0xd400780e10032 0x2dc009c00b001a 0xea00cc00d0006 0xc006801302fe) (w 0x4c32b401b8032 0xd400780e10036 0x640bf800b001a 0x1792001c0010006)) (q (w 0xc1ca400b82b2 0x3e00181c2801b 0x6f2009c0011285 0xc08740198006) (w 0x76001822a8037 0x72200fc0030215 0xc0f640218006 0x8e00688028007)))))) (q (q (q (q (q (w 0x72a012c00d125d 0x72a013c06f03de 0xfb2014c06f03ee 0xf0c014802700fe) (w 0x79c0ac800900de 0x28c0284009801e 0x179400485e70042 0x79c03b846b000e)) (q (w 0x190c00f400782b2 0x400689268013 0x190c00e401f801e 0x79c00540218002) (w 0xd741b7400b88ce 0x3446440198032 0x840008023033e 0x9e23380788047))) (q (q (w 0x25a00ec0010039 0x4d428187dd0d16 0x1752014c4150342 0x6c486808d09ce) (w 0x6440cd88451046 0x7401088c90262 0xae00680010046 0x5600080150039)) (q (w 0xc00580590ba5 0x5d2001c02702c2 0xa340168abb0542 0x8c2005c02708ce) (w 0x76c3c6870d0222 0x143c2a783110442 0xb64eb85030c6e 0xcc431c8a9705c1)))) (q (q (q (w 0x1a7c4eb802d1532 0x5c34486870d2e 0x2c0798a810066 0xa4c0d087730fba) (w 0x14ac32188c90006 0x2434497808d09ce 0xf4400284af004e 0x2394309861f0262)) (q (w 0x139c457400b9046 0x208c098890d011a 0x684379801b002f 0x23f432188c9005b) (w 0x22c442280150016 0x740008023003e 0x2e006802b040e 0x340b88ae1050d))) (q (q (w 0x74000802b0016 0x2a3c17d80968017 0x14a420a842d0a06 0x170404684e70fba) (w 0xb7c48680070546 0x4c400284af08ce 0x211447289350c3e 0x1e00781591046)) (q (w 0x64003802d11f9 0xd2407e856302b2 0x211445886431192 0x2342738028800f) (w 0x24341d080530da6 0x12bc5f7802f0a46 0x15a447e8025000a 0x190c46480070aea))))) (q (q (q (w 0x4c445880fd0692 0x211447289350ac6 0x5a002c00f1046 0xc00d88fd0de6) (w 0x9c01240038342 0xc2ba856911fa 0xe00286431192 0x540018191050d)) (q (w 0x7c00e80010046 0x2c2b1889f0016 0x4006891a8007 0x180400440038006) (w 0x44401819f1192 0x4401819f1192 0x6c48640058006 0x64441188450a6e))) (w 0x401088c90336 0x4c0068003000a 0x1a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h59 h64 h80 h81 h92 h112 h120 h122 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2714885 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3935,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z988 u81 81),(R u101 Z1889 101),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z193,Z4034,Z193,Z193⟩,(R u85 Z1170 85),(R Z2139 u44 44),Z3425⟩,⟨⟨Z520,(R Z4113 u127 127),Z520,Z520⟩,Z1507,Z2380,Z3620⟩,⟨(R u80 Z751 80),Z1723,(R u120 Z2679 120),Z3817⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3955,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1039 u92 92),(R u37 Z1912 37),(R u64 Z3161 64)⟩,⟨⟨(R Z347 u69 69),Z4052,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u120 Z1223 120),(R (R Z2217 u105 105) u123 123),Z3462⟩,⟨⟨Z555,Z4141,Z555,Z555⟩,Z1539,(R u112 (R u80 Z2470 80) 112),Z3665⟩,⟨(R u112 (R u80 Z823 80) 112),Z1763,(R u37 (R u21 Z2719 21) 37),Z3864⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3975,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1078 21),(R u37 Z1971 37),(R u64 Z3265 64)⟩,⟨⟨(R (R Z455 u89 89) u105 105),Z4071,(R (R Z455 u89 89) u105 105),(R (R Z455 u89 89) u105 105)⟩,Z1296,Z2264,Z3509⟩,⟨⟨(R u80 Z592 80),Z4165,(R u80 Z592 80),(R u80 Z592 80)⟩,Z1563,(R Z2563 u58 58),Z3724⟩,⟨Z908,Z1799,Z2804,Z3896⟩⟩,⟨⟨⟨Z155,(R Z4015 u127 127),Z155,Z155⟩,Z1129,(R u120 Z2049 120),Z3330⟩,⟨⟨Z489,Z4090,Z489,Z489⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2339,Z3569⟩,⟨(R Z668 u69 69),(R u64 Z1610 64),(R (R Z2646 u113 113) u123 123),Z3774⟩,⟨Z946,(R Z1844 u44 44),(R u120 Z2908 120),(R Z3917 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3940,(R u65 Z19 65),(R u65 Z19 65)⟩,Z993,(R u101 Z1894 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z262,Z4038,Z262,Z262⟩,Z1188,(R (R Z2143 u44 44) u58 58),Z3433⟩,⟨⟨Z528,Z4118,Z528,Z528⟩,Z1517,Z2399,Z3641⟩,⟨(R u112 (R u80 Z807 80) 112),Z1728,Z2683,Z3825⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3961,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1046 21),(R u101 Z1934 101),(R u64 Z3173 64)⟩,⟨⟨(R Z375 u16 16),Z4057,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u120 Z1227 120),(R (R Z2222 u105 105) u123 123),Z3488⟩,⟨⟨Z560,Z4146,Z560,Z560⟩,Z1545,(R (R u112 Z2482 112) u128 128),Z3688⟩,⟨(R u21 (R u1 Z847 1) 21),Z1772,Z2753,Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3980 u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),(R u101 Z1995 101),(R u64 (R (R Z3285 u48 48) u56 56) 64)⟩,⟨⟨Z466,Z4076,Z466,Z466⟩,(R (R Z1312 u28 28) u58 58),Z2269,Z3519⟩,⟨Z618,Z1572,Z2594,Z3743⟩,⟨Z923,Z1811,(R Z2827 u56 56),Z3902⟩⟩,⟨⟨⟨Z160,Z4020,Z160,Z160⟩,(R u21 Z1133 21),(R u112 Z2055 112),Z3339⟩,⟨⟨Z505,Z4099,Z505,Z505⟩,Z1447,(R Z2353 u48 48),Z3577⟩,⟨(R Z694 u16 16),(R u80 Z1635 80),Z2651,Z3780⟩,⟨Z959,Z1865,(R u57 Z2923 57),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3945,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1011 u28 28),(R u101 Z1901 101),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z298 u69 69),Z4043,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1199,Z2170,Z3439⟩,⟨⟨Z533,(R Z4123 u127 127),Z533,Z533⟩,Z1524,(R Z2406 u48 48),Z3649⟩,⟨(R u112 (R u80 Z813 80) 112),Z1735,Z2689,Z3840⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3966,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1941 101),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u80 Z397 80),Z4062,(R u80 Z397 80),(R u80 Z397 80)⟩,(R u57 Z1242 57),(R u112 Z2255 112),Z3495⟩,⟨⟨Z565,Z4152,Z565,Z565⟩,Z1553,Z2545,Z3710⟩,⟨Z896,Z1782,(R Z2777 u56 56),Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3987,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1103 85),Z2009,Z3319⟩,⟨⟨Z473,Z4080,Z473,Z473⟩,Z1341,(R u37 Z2287 37),Z3543⟩,⟨(R Z643 u5 5),Z1580,(R Z2618 u59 59),Z3750⟩,⟨(R Z931 u81 81),Z1818,(R u120 Z2839 120),Z3906⟩⟩,⟨⟨⟨Z180,Z4024,Z180,Z180⟩,(R u21 Z1143 21),(R u57 Z2070 57),Z3375⟩,⟨⟨Z511,Z4103,Z511,Z511⟩,(R u21 Z1461 21),(R u112 Z2366 112),Z3603⟩,⟨Z724,Z1659,Z2661,Z3786⟩,⟨Z969,Z1869,(R u57 Z2927 57),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3950,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1022,(R u37 Z1907 37),(R u57 Z3117 57)⟩,⟨⟨Z309,Z4048,Z309,Z309⟩,(R u120 Z1217 120),(R (R Z2194 u44 44) u59 59),Z3454⟩,⟨⟨Z546,Z4128,Z546,Z546⟩,Z1533,(R u112 Z2415 112),Z3656⟩,⟨(R u112 (R u80 Z818 80) 112),Z1752,Z2693,Z3859⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3970,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1068 85),(R u37 Z1960 37),(R u64 Z3220 64)⟩,⟨⟨(R u1 Z420 1),Z4066,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u57 Z1254 57),Z2259,Z3501⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4158,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1558,Z2554,Z3716⟩,⟨Z901,Z1788,(R u120 Z2793 120),Z3889⟩⟩,⟨⟨⟨Z150,Z4001,Z150,Z150⟩,(R u85 Z1109 85),(R u112 Z2042 112),Z3325⟩,⟨⟨Z477,Z4084,Z477,Z477⟩,(R (R Z1365 u28 28) u59 59),(R (R Z2325 u105 105) u125 125),Z3563⟩,⟨Z660,Z1596,(R (R Z2641 u113 113) u123 123),Z3763⟩,⟨Z941,(R Z1839 u44 44),(R u120 Z2897 120),Z3912⟩⟩,⟨⟨⟨Z187,Z4029,Z187,Z187⟩,(R u85 Z1156 85),(R u57 Z2083 57),Z3399⟩,⟨⟨Z516,Z4108,Z516,Z516⟩,(R u85 Z1487 85),(R u112 Z2370 112),Z3615⟩,⟨(R Z747 u16 16),(R u37 (R u1 Z1678 1) 37),(R Z2670 u56 56),Z3793⟩,⟨Z980,(R u37 Z1879 37),(R u122 (R u121 Z2974 121) 122),Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3937,(R u1 Z5 1),(R u1 Z5 1)⟩,Z989,(R u101 Z1890 101),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z247,Z4035,Z247,Z247⟩,(R u85 Z1171 85),(R (R Z2140 u44 44) u58 58),Z3427⟩,⟨⟨Z521,Z4114,Z521,Z521⟩,Z1511,Z2382,Z3632⟩,⟨(R u80 Z804 80),Z1724,(R u120 Z2680 120),Z3820⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3958,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1040 u92 92),(R u37 Z1913 37),(R u64 Z3162 64)⟩,⟨⟨(R Z352 u69 69),Z4053,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u120 Z1224 120),(R Z2218 u105 105),Z3463⟩,⟨⟨Z557,Z4142,Z557,Z557⟩,Z1540,(R u112 (R u80 Z2474 80) 112),Z3666⟩,⟨(R u80 Z824 80),Z1765,(R u37 (R u21 Z2720 21) 37),Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3976,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1080 21),(R u37 Z1972 37),(R u64 Z3268 64)⟩,⟨⟨Z459,Z4072,Z459,Z459⟩,Z1305,(R u112 Z2266 112),Z3512⟩,⟨⟨Z593,(R Z4166 u127 127),Z593,Z593⟩,Z1565,(R Z2565 u58 58),Z3733⟩,⟨Z920,Z1800,Z2806,Z3897⟩⟩,⟨⟨⟨Z156,Z4017,Z156,Z156⟩,(R u21 Z1130 21),Z2050,Z3331⟩,⟨⟨Z492,Z4093,Z492,Z492⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2346,Z3570⟩,⟨Z671,(R u64 Z1621 64),Z2647,Z3775⟩,⟨Z954,Z1847,(R (R u120 Z2909 120) u128 128),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3941,(R u65 Z21 65),(R u65 Z21 65)⟩,Z999,(R u101 Z1895 101),Z3052⟩,⟨⟨(R Z270 u5 5),Z4039,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1190,(R u122 Z2160 122),Z3434⟩,⟨⟨Z530,Z4119,Z530,Z530⟩,Z1518,Z2400,Z3642⟩,⟨(R u112 (R u80 Z810 80) 112),Z1729,(R u120 Z2684 120),Z3830⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3963,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1048 21),(R u101 Z1936 101),(R u64 Z3174 64)⟩,⟨⟨(R Z377 u16 16),Z4058,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u120 Z1228 120),(R u112 Z2250 112),Z3489⟩,⟨⟨Z561,(R Z4147 u127 127),Z561,Z561⟩,Z1546,(R u57 Z2490 57),Z3690⟩,⟨(R u21 (R u1 Z849 1) 21),Z1773,Z2770,Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3981,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1084 21),(R u101 Z1996 101),(R u64 (R (R Z3288 u48 48) u56 56) 64)⟩,⟨⟨Z469,Z4077,Z469,Z469⟩,(R Z1313 u58 58),Z2276,Z3521⟩,⟨Z619,Z1573,Z2604,Z3746⟩,⟨Z924,Z1813,(R Z2829 u56 56),Z3903⟩⟩,⟨⟨⟨Z161,Z4021,Z161,Z161⟩,(R u21 Z1140 21),(R u120 Z2056 120),Z3341⟩,⟨⟨Z506,Z4100,Z506,Z506⟩,(R u21 Z1449 21),Z2354,Z3578⟩,⟨(R Z697 u16 16),(R u80 Z1640 80),Z2655,Z3782⟩,⟨Z962,Z1866,(R u57 Z2924 57),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3946,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1013 u28 28),(R u101 (R Z1904 u69 69) 101),(R u57 Z3106 57)⟩,⟨⟨Z300,Z4044,Z300,Z300⟩,(R Z1206 u56 56),Z2188,Z3445⟩,⟨⟨Z541,Z4125,Z541,Z541⟩,Z1527,(R u112 Z2409 112),Z3651⟩,⟨(R u80 Z815 80),Z1749,(R u120 Z2690 120),Z3841⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3967,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1060 85),Z1957,(R u64 Z3214 64)⟩,⟨⟨Z402,Z4063,Z402,Z402⟩,(R u57 Z1245 57),(R u112 Z2256 112),Z3496⟩,⟨⟨Z567,(R Z4153 u127 127),Z567,Z567⟩,Z1554,Z2547,Z3712⟩,⟨Z897,Z1783,(R u120 Z2790 120),Z3881⟩⟩,⟨⟨⟨Z141,Z3993,Z141,Z141⟩,(R u85 Z1104 85),Z2011,Z3321⟩,⟨⟨Z474,Z4081,Z474,Z474⟩,Z1355,(R u37 Z2290 37),Z3545⟩,⟨(R Z644 u5 5),Z1584,Z2627,Z3752⟩,⟨(R Z933 u81 81),Z1822,(R Z2858 u127 127),Z3907⟩⟩,⟨⟨⟨Z182,Z4026,Z182,Z182⟩,(R u21 Z1144 21),(R u57 Z2074 57),Z3384⟩,⟨⟨Z512,Z4104,Z512,Z512⟩,(R u21 Z1464 21),(R u112 Z2367 112),Z3608⟩,⟨Z735,(R u37 (R u1 Z1666 1) 37),Z2662,Z3789⟩,⟨Z970,Z1870,(R u57 Z2928 57),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3951,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1036 u92 92),(R u37 Z1908 37),(R u57 Z3124 57)⟩,⟨⟨Z319,(R Z4049 u127 127),Z319,Z319⟩,(R u120 Z1218 120),(R (R Z2195 u44 44) u59 59),Z3456⟩,⟨⟨Z548,Z4130,Z548,Z548⟩,Z1536,(R Z2434 u127 127),Z3658⟩,⟨(R u112 (R u80 Z819 80) 112),Z1753,Z2697,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3971,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1961 37),(R u64 Z3221 64)⟩,⟨⟨Z429,Z4067,Z429,Z429⟩,Z1256,(R u112 Z2260 112),Z3505⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4159,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1559,Z2557,Z3718⟩,⟨Z903,Z1791,(R u120 Z2794 120),Z3891⟩⟩,⟨⟨⟨Z151,Z4003,Z151,Z151⟩,(R u85 Z1111 85),(R u120 Z2043 120),Z3326⟩,⟨⟨Z478,Z4087,Z478,Z478⟩,(R (R Z1366 u28 28) u59 59),Z2329,Z3564⟩,⟨Z663,(R Z1603 u127 127),(R (R Z2642 u113 113) u123 123),Z3765⟩,⟨Z943,Z1841,(R u120 Z2901 120),Z3913⟩⟩,⟨⟨⟨Z188,Z4031,Z188,Z188⟩,(R u85 Z1159 85),Z2117,Z3410⟩,⟨⟨Z517,Z4109,Z517,Z517⟩,(R (R Z1496 u89 89) u125 125),(R u112 Z2371 112),Z3616⟩,⟨(R Z748 u16 16),(R u101 (R u65 Z1692 65) 101),(R u120 Z2674 120),Z3794⟩,⟨Z982,(R u37 Z1880 37),(R u122 (R u121 Z2975 121) 122),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3938,(R u1 Z9 1),(R u1 Z9 1)⟩,Z990,(R u101 Z1891 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z258,Z4036,Z258,Z258⟩,Z1182,(R (R Z2141 u44 44) u58 58),Z3428⟩,⟨⟨Z522,Z4116,Z522,Z522⟩,Z1512,Z2394,Z3635⟩,⟨(R u80 Z805 80),Z1726,Z2681,Z3821⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3959,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1041 u92 92),(R u37 Z1915 37),Z3166⟩,⟨⟨Z365,Z4054,Z365,Z365⟩,Z1225,(R (R Z2219 u105 105) u123 123),Z3465⟩,⟨⟨Z558,Z4143,Z558,Z558⟩,Z1541,(R u112 (R u80 Z2476 80) 112),Z3668⟩,⟨(R u21 (R u1 Z836 1) 21),Z1770,(R u101 (R u85 Z2736 85) 101),Z3868⟩⟩,⟨⟨⟨Z113,Z3978,Z113,Z113⟩,(R u21 Z1081 21),Z1983,(R u64 Z3271 64)⟩,⟨⟨Z460,Z4073,Z460,Z460⟩,(R (R Z1310 u28 28) u58 58),(R u112 Z2267 112),Z3515⟩,⟨⟨(R u80 Z596 80),(R Z4167 u127 127),(R u80 Z596 80),(R u80 Z596 80)⟩,Z1566,(R Z2567 u58 58),Z3735⟩,⟨Z921,Z1801,Z2823,Z3900⟩⟩,⟨⟨⟨Z158,Z4018,Z158,Z158⟩,(R u21 Z1131 21),(R u120 (R u112 Z2051 112) 120),Z3334⟩,⟨⟨Z500,Z4097,Z500,Z500⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2347,Z3572⟩,⟨Z681,(R (R Z1627 u16 16) u28 28),Z2649,Z3776⟩,⟨Z956,Z1852,(R (R u120 Z2910 120) u128 128),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3943,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1001,(R u101 Z1896 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R Z272 u5 5),Z4040,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1193,(R u122 Z2163 122),Z3436⟩,⟨⟨Z531,Z4121,Z531,Z531⟩,Z1519,Z2401,Z3644⟩,⟨(R u80 Z811 80),Z1732,(R u120 Z2685 120),Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3964,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1050 21),(R u101 Z1937 101),Z3178⟩,⟨⟨(R Z378 u16 16),Z4059,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1229,Z2251,Z3491⟩,⟨⟨Z562,Z4149,Z562,Z562⟩,Z1547,Z2511,Z3707⟩,⟨Z883,Z1774,Z2771,Z3876⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3983,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1085 21),(R u101 Z1998 101),Z3317⟩,⟨⟨Z471,(R Z4078 u127 127),Z471,Z471⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2278 37),Z3524⟩,⟨Z621,Z1577,(R Z2615 u59 59),Z3747⟩,⟨Z925,Z1814,(R Z2830 u56 56),Z3904⟩⟩,⟨⟨⟨Z163,Z4022,Z163,Z163⟩,(R u21 Z1141 21),(R u120 (R u112 Z2057 112) 120),Z3345⟩,⟨⟨Z508,(R Z4101 u127 127),Z508,Z508⟩,(R u21 Z1452 21),(R u112 Z2356 112),Z3579⟩,⟨(R u80 Z700 80),(R u80 Z1646 80),Z2656,Z3783⟩,⟨Z967,Z1867,(R u57 Z2925 57),Z3924⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3947,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z1014 u28 28),Z1905,(R u57 Z3111 57)⟩,⟨⟨Z305,Z4045,Z305,Z305⟩,Z1213,(R (R Z2191 u44 44) u59 59),Z3451⟩,⟨⟨Z542,Z4126,Z542,Z542⟩,Z1529,(R u112 Z2412 112),Z3652⟩,⟨(R u112 (R u80 Z816 80) 112),Z1750,(R u120 Z2691 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3968,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1062 85),Z1958,(R u64 Z3215 64)⟩,⟨⟨Z406,(R Z4064 u127 127),Z406,Z406⟩,(R u57 Z1248 57),Z2257,Z3498⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4156,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,Z1556,Z2548,Z3713⟩,⟨Z898,Z1785,(R u120 Z2791 120),Z3885⟩⟩,⟨⟨⟨Z146,Z3995,Z146,Z146⟩,(R u85 Z1106 85),Z2018,Z3322⟩,⟨⟨Z475,Z4082,Z475,Z475⟩,(R (R Z1363 u28 28) u59 59),Z2299,Z3559⟩,⟨Z651,Z1585,Z2630,Z3756⟩,⟨(R Z934 u81 81),Z1828,(R u120 Z2888 120),Z3908⟩⟩,⟨⟨⟨Z183,Z4027,Z183,Z183⟩,(R u21 Z1145 21),(R u57 Z2076 57),Z3390⟩,⟨⟨Z513,Z4106,Z513,Z513⟩,(R u85 Z1475 85),(R u112 Z2368 112),Z3613⟩,⟨Z736,(R u37 (R u1 Z1672 1) 37),Z2663,Z3791⟩,⟨Z971,(R u37 Z1873 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3953,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1037 u92 92),(R u37 Z1910 37),Z3129⟩,⟨⟨(R Z323 u5 5),Z4050,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1219,Z2205,Z3458⟩,⟨⟨Z550,Z4131,Z550,Z550⟩,Z1537,(R u112 (R u80 Z2465 80) 112),Z3661⟩,⟨(R u112 (R u80 Z821 80) 112),Z1754,(R u37 (R u21 Z2710 21) 37),Z3862⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3973,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1076,(R u37 Z1969 37),Z3231⟩,⟨⟨(R u65 Z434 65),Z4068,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,(R u112 Z2261 112),Z3506⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z4160 u127 127),(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1560,Z2560,Z3721⟩,⟨Z904,Z1796,(R u120 Z2795 120),Z3892⟩⟩,⟨⟨⟨Z152,Z4011,Z152,Z152⟩,(R u85 Z1112 85),(R u120 (R u112 Z2045 112) 120),Z3327⟩,⟨⟨Z479,Z4088,Z479,Z479⟩,Z1384,Z2335,Z3566⟩,⟨(R Z665 u69 69),(R Z1605 u127 127),(R Z2643 u113 113),Z3769⟩,⟨Z944,(R Z1842 u44 44),(R (R u120 Z2906 120) u128 128),Z3915⟩⟩,⟨⟨⟨Z189,Z4032,Z189,Z189⟩,(R u85 Z1166 85),Z2135,Z3412⟩,⟨⟨Z518,Z4111,Z518,Z518⟩,Z1500,Z2373,Z3618⟩,⟨(R Z749 u16 16),(R u101 (R u65 Z1698 65) 101),Z2677,Z3810⟩,⟨(R Z983 u81 81),(R u37 Z1885 37),(R u122 (R u121 Z2976 121) 122),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3939 u127 127),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z992,(R u101 Z1892 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z261,Z4037,Z261,Z261⟩,Z1187,(R Z2142 u58 58),Z3432⟩,⟨⟨Z525,Z4117,Z525,Z525⟩,Z1513,Z2395,Z3639⟩,⟨(R u80 Z806 80),Z1727,Z2682,Z3823⟩⟩,⟨⟨⟨Z61,(R Z3960 u127 127),Z61,Z61⟩,(R u21 Z1044 21),(R u101 Z1932 101),(R u64 Z3172 64)⟩,⟨⟨Z369,Z4055,Z369,Z369⟩,(R u120 Z1226 120),(R (R Z2220 u105 105) u123 123),Z3467⟩,⟨⟨Z559,Z4145,Z559,Z559⟩,Z1542,(R u112 (R u80 Z2479 80) 112),Z3670⟩,⟨(R u21 (R u1 Z842 1) 21),Z1771,(R u101 (R u85 Z2742 85) 101),Z3872⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3979,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1082 21),(R u101 Z1985 101),(R u64 Z3277 64)⟩,⟨⟨Z463,Z4074,Z463,Z463⟩,(R (R Z1311 u28 28) u58 58),(R u112 Z2268 112),Z3517⟩,⟨(R Z615 u92 92),Z1571,(R Z2590 u113 113),Z3742⟩,⟨Z922,Z1808,Z2824,Z3901⟩⟩,⟨⟨⟨Z159,Z4019,Z159,Z159⟩,(R u21 Z1132 21),(R u120 (R u112 Z2054 112) 120),Z3337⟩,⟨⟨Z503,Z4098,Z503,Z503⟩,(R (R Z1393 u89 89) u123 123),Z2348,Z3574⟩,⟨(R Z692 u16 16),Z1634,Z2650,Z3778⟩,⟨Z957,Z1854,(R (R u120 Z2911 120) u128 128),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3944,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1005,(R u101 Z1898 101),(R u122 Z3092 122)⟩,⟨⟨(R Z297 u69 69),Z4042,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1194,(R Z2165 u105 105),Z3437⟩,⟨⟨Z532,Z4122,Z532,Z532⟩,Z1520,Z2402,Z3645⟩,⟨(R u112 (R u80 Z812 80) 112),Z1734,(R u120 Z2686 120),Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3965,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1057 21),(R u101 Z1939 101),(R Z3183 u58 58)⟩,⟨⟨(R u80 Z396 80),Z4060,(R u80 Z396 80),(R u80 Z396 80)⟩,(R u57 Z1239 57),(R u112 Z2254 112),Z3493⟩,⟨⟨Z563,Z4151,Z563,Z563⟩,Z1551,Z2541,Z3708⟩,⟨Z894,Z1775,(R Z2776 u56 56),Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3985,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1086 21),(R u101 Z2000 101),Z3318⟩,⟨⟨Z472,Z4079,Z472,Z472⟩,(R (R Z1335 u89 89) u92 92),(R u37 Z2284 37),Z3525⟩,⟨Z622,Z1579,(R Z2616 u59 59),Z3749⟩,⟨(R Z930 u81 81),Z1817,(R u120 Z2838 120),Z3905⟩⟩,⟨⟨⟨Z177,Z4023,Z177,Z177⟩,(R u21 Z1142 21),(R u57 Z2067 57),Z3351⟩,⟨⟨Z510,(R Z4102 u127 127),Z510,Z510⟩,(R u21 Z1456 21),(R u112 Z2358 112),Z3598⟩,⟨(R u80 Z711 80),(R (R Z1654 u92 92) u128 128),Z2657,Z3784⟩,⟨Z968,Z1868,(R u57 Z2926 57),Z3925⟩⟩⟩,⟨⟨⟨⟨Z35,Z3949,Z35,Z35⟩,(R Z1015 u28 28),(R u37 Z1906 37),(R u57 Z3112 57)⟩,⟨⟨Z308,Z4047,Z308,Z308⟩,(R u120 Z1215 120),(R (R Z2193 u44 44) u59 59),Z3452⟩,⟨⟨Z544,Z4127,Z544,Z544⟩,Z1530,(R u112 Z2413 112),Z3653⟩,⟨(R u80 Z817 80),Z1751,(R u120 Z2692 120),Z3858⟩⟩,⟨⟨⟨Z87,Z3969,Z87,Z87⟩,(R u85 Z1066 85),(R u37 Z1959 37),(R u64 Z3219 64)⟩,⟨⟨(R u1 Z408 1),Z4065,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1251 57),Z2258,Z3500⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4157,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,Z1557,Z2551,Z3715⟩,⟨Z899,Z1787,(R u120 Z2792 120),Z3886⟩⟩,⟨⟨⟨Z149,Z3997,Z149,Z149⟩,(R u85 Z1108 85),(R (R Z2035 u48 48) u56 56),Z3323⟩,⟨⟨Z476,Z4083,Z476,Z476⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2317 101),Z3560⟩,⟨Z654,Z1591,Z2639,Z3757⟩,⟨Z936,Z1834,(R u120 Z2889 120),Z3910⟩⟩,⟨⟨⟨Z186,Z4028,Z186,Z186⟩,Z1154,(R u57 Z2080 57),Z3395⟩,⟨⟨Z515,Z4107,Z515,Z515⟩,(R u85 Z1481 85),(R u112 Z2369 112),Z3614⟩,⟨Z738,(R u37 (R u1 Z1677 1) 37),Z2667,Z3792⟩,⟨Z972,(R u37 Z1875 37),(R u122 (R u121 Z2973 121) 122),Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3954,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1038,(R u37 Z1911 37),Z3158⟩,⟨⟨(R Z326 u5 5),Z4051,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u120 Z1221 120),Z2214,Z3460⟩,⟨⟨Z554,(R Z4132 u127 127),Z554,Z554⟩,Z1538,(R u112 (R u80 Z2468 80) 112),Z3663⟩,⟨(R u112 (R u80 Z822 80) 112),Z1759,(R u37 (R u21 Z2716 21) 37),Z3863⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3974,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1077 21),(R u37 Z1970 37),(R Z3237 u59 59)⟩,⟨⟨(R u65 Z443 65),Z4069,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1294,(R u112 Z2262 112),Z3508⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R Z4161 u127 127),(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,Z1562,(R Z2562 u58 58),Z3722⟩,⟨Z906,Z1797,Z2799,Z3895⟩⟩,⟨⟨⟨Z154,Z4013,Z154,Z154⟩,Z1128,(R u112 Z2048 112),Z3328⟩,⟨⟨Z481,Z4089,Z481,Z481⟩,(R (R Z1388 u89 89) u92 92),Z2336,Z3568⟩,⟨(R Z666 u69 69),Z1606,(R (R Z2644 u113 113) u123 123),Z3773⟩,⟨Z945,(R Z1843 u44 44),(R (R u120 Z2907 120) u128 128),Z3916⟩⟩,⟨⟨⟨Z192,(R Z4033 u127 127),Z192,Z192⟩,(R u85 Z1168 85),(R (R Z2138 u44 44) u58 58),Z3424⟩,⟨⟨Z519,Z4112,Z519,Z519⟩,Z1501,Z2375,Z3619⟩,⟨Z750,Z1712,(R u120 Z2678 120),Z3816⟩,⟨(R Z985 u81 81),(R u37 (R Z1888 u5 5) 37),(R u122 (R u121 Z2977 121) 122),Z3934⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
