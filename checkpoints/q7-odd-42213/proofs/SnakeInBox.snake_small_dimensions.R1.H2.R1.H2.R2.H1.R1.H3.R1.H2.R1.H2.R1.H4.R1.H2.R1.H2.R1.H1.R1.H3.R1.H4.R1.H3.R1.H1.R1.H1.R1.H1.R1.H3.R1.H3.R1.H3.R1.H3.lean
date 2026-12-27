import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s2751470 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 3506553) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127005875364007) (lf 7315628109) (lf 1957999)) (node (node (lf 756688309476966532) (lf 10603487262) (lf 756688309476966532) (lf 756688309476966532)) (lf 3288719401) (lf 188022797295638) (lf 16980599003)) (node (node (lf 17044108140563) (lf 12080283700) (lf 17044108140563) (lf 17044108140563)) (lf 100067639099544) (lf 53332689936415) (lf 3178765)) (node (node (lf 8117288054694580748428) (lf 136354475212896) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 175926021685296) (lf 131407143526567) (lf 3342663))) (node (node (node (lf 4630683653) (lf 98965710602256) (lf 4630683653) (lf 4630683653)) (lf 11342766245) (lf 7449747535) (lf 132507191861423)) (node (node (lf 96217938927759) (lf 139648580960286) (lf 96217938927759) (lf 96217938927759)) (lf 97318390276241) (lf 16644751512) (lf 1153060609606910140)) (node (node (lf 100615582834835) (lf 126456051843126) (lf 100615582834835) (lf 100615582834835)) (lf 9224227824150620029082) (lf 140202699612375) (lf 3293467)) (node (node (lf 8191210140077751713934) (lf 16108052592) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 5167947781) (lf 66527500754985) (lf 3391829))) (node (node (node (lf 4764803079) (lf 100065759117336) (lf 4764803079) (lf 4764803079)) (lf 4094042157) (lf 8781650092566125265038) (lf 13577312604388730732592)) (node (node (lf 7674638256168252850312) (lf 15302156388) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 33538661720085) (lf 53332555816989) (lf 1148555359906676926)) (node (node (lf 13745439023113) (lf 15436636262) (lf 13745439023113) (lf 13745439023113)) (lf 103915996946589) (lf 193520556802128) (lf 3457321)) (node (lf 1368227) (lf 127008023109831) (lf 132506789404841) (lf 3408225))) (node (node (node (lf 22541666164743) (lf 10940022812) (lf 22541666164743) (lf 22541666164743)) (lf 3288719399) (lf 123709085556881) (lf 137454121795762)) (node (node (lf 15944596496389) (lf 11274838056) (lf 15944596496389) (lf 15944596496389)) (lf 12282388631) (lf 123709890863261) (lf 3187075)) (node (node (lf 120409073901723) (lf 16107044948) (lf 120409073901723) (lf 120409073901723)) (lf 69823216705591) (lf 130307766132901) (lf 3522871)) (node (lf 125906229436549) (lf 647245) (lf 62129722662989) (lf 3342701)))) (node (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (lf 8486285992611741450374) (lf 15906513101) (lf 69826572574799)) (node (node (lf 9887797121271134789636) (lf 100066161770526) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3288703017) (lf 14967038163) (lf 16846119099)) (node (node (lf 30238650343447) (lf 126455917625396) (lf 30238650343447) (lf 30238650343447)) (lf 1531963) (lf 69825364418639) (lf 3457297)) (node (node (lf 8117414157133615890572) (lf 15301697636) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 21475344432) (lf 1071984270166999206) (lf 3457353))) (node (node (node (lf 11074084997) (lf 117657408552976) (lf 11074084997) (lf 11074084997)) (lf 8560081976655523119240) (lf 5302181903) (lf 140203773255855)) (node (node (lf 113811198828687) (lf 12080930868) (lf 113811198828687) (lf 113811198828687)) (lf 1080961229026328744) (lf 14967087323) (lf 2089087)) (node (node (lf 118207768879239) (lf 136351656640566) (lf 118207768879239) (lf 118207768879239)) (lf 8389107771) (lf 122609976598687) (lf 3522847)) (node (node (lf 88521357598865) (lf 16913358972) (lf 88521357598865) (lf 88521357598865)) (lf 97926681115943859833552900) (lf 62129454227497) (lf 3473751))) (node (node (node (lf 9597689991) (lf 117657945423896) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 62128917192783) (lf 9445818464107210014928)) (node (node (lf 10134659219) (lf 1335403) (lf 10134659219) (lf 10134659219)) (lf 12685058213) (lf 53332555767837) (lf 141304358969585)) (node (node (lf 153933305774088) (lf 16643981379) (lf 153933305774088) (lf 153933305774088)) (lf 851282596235411612) (lf 15101305041) (lf 3195179)) (node (lf 29140078370853) (lf 963883583311200390) (lf 136904835899561) (lf 3514795))) (node (node (node (lf 1677795333) (lf 10469531676) (lf 1677795333) (lf 1677795333)) (lf 11879702695) (lf 1008921229322190992) (lf 991285)) (node (node (lf 46730922074117) (lf 123156577386536) (lf 46730922074117) (lf 46730922074117)) (lf 105015642841255) (lf 1008927827197264028) (lf 3252619)) (node (node (lf 981886983952621714) (lf 123159664394326) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911309471) (lf 1062975421309026468) (lf 3408193)) (node (lf 1368103) (lf 1794253) (lf 139104396091621) (lf 3309935)))) (node (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (lf 57727649128487) (lf 13758931085) (lf 69826438094895)) (node (node (lf 95118293049477) (lf 117658348077086) (lf 95118293049477) (lf 95118293049477)) (lf 3288670225) (lf 122609976533143) (lf 1711436585126035516)) (node (node (lf 47832447000599) (lf 138550545711156) (lf 47832447000599) (lf 47832447000599)) (lf 12819341499) (lf 140202833862875) (lf 3211543)) (node (node (lf 10551960982613777399830) (lf 138553766936676) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 581699) (lf 1908841) (lf 3195211))) (node (node (node (lf 13221601413) (lf 136349106503696) (lf 13221601413) (lf 13221601413)) (lf 1417379) (lf 14966989007) (lf 9372022478413690945710)) (node (node (lf 10035389090457605734408) (lf 1597603) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 12282405043) (lf 14967070931) (lf 210015244501054)) (node (node (lf 118209782145171) (lf 1597524) (lf 118209782145171) (lf 118209782145171)) (lf 4094009373) (lf 8265145767599913156766) (lf 3326245)) (node (node (lf 123705863938201) (lf 138554572243056) (lf 123705863938201) (lf 123705863938201)) (lf 1630279) (lf 8121098345) (lf 3277149))) (node (node (node (lf 10134610055) (lf 10201423896) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 7584096337) (lf 9445818464106941382832)) (node (node (lf 12013756563) (lf 16643981347) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 51132995575837) (lf 141304224751841)) (node (node (lf 1269787) (lf 17046683715) (lf 1269787) (lf 1269787)) (lf 4228341791) (lf 15101206689) (lf 3326251)) (node (lf 55528894341157) (lf 7047094341) (lf 893035) (lf 3359079))) (node (node (node (lf 2751602697) (lf 123155772080156) (lf 2751602697) (lf 2751602697)) (lf 12819226791) (lf 14698569875) (lf 827477)) (node (node (lf 46732801187861) (lf 15771959336) (lf 46732801187861) (lf 46732801187861)) (lf 12282405017) (lf 1826911) (lf 3350935)) (node (node (lf 51131384569877) (lf 131955757547606) (lf 51131384569877) (lf 51131384569877)) (lf 140200551833775) (lf 61029808136231) (lf 3522881)) (node (lf 56627600613383) (lf 1925327) (lf 139104396091565) (lf 3482023)))) (node (node (node (node (lf 1409359877) (lf 83572547584016) (lf 1409359877) (lf 1409359877)) (lf 10920940888539839889416) (lf 8707854109071898083468) (lf 132507192058063)) (node (node (lf 1171471) (lf 10604077086) (lf 1171471) (lf 1171471)) (lf 91882494582086001678942224) (lf 16711868569) (lf 141304224653533)) (node (node (lf 47832447049751) (lf 12214501430) (lf 47832447049751) (lf 47832447049751)) (lf 12819325083) (lf 123710025162911) (lf 3424537)) (node (node (lf 8191075032088930599054) (lf 136354877866086) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 1859779) (lf 66528037642343) (lf 3342667))) (node (node (node (lf 7231862348606289805445) (lf 10200834072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925295) (lf 16040714439) (lf 13577312605488510992432)) (node (node (lf 6493974569610265067656) (lf 14362632278) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12282388627) (lf 16846119067) (lf 1153061709118554334)) (node (node (lf 118209782145159) (lf 15033983072) (lf 118209782145159) (lf 118209782145159)) (lf 95509714816837451367415836) (lf 1585320401457348688) (lf 3326247)) (node (node (lf 1335331) (lf 139654889193596) (lf 1335331) (lf 1335331)) (lf 5839052807) (lf 132506789404901) (lf 3277151))) (node (node (node (lf 13355901063) (lf 138548666662936) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 132506252353743) (lf 2056371)) (node (node (lf 15944596496403) (lf 17046683683) (lf 15944596496403) (lf 15944596496403)) (lf 170428463505430) (lf 139103322218715) (lf 1157564759124345056)) (node (node (lf 102815008792731) (lf 15301640276) (lf 102815008792731) (lf 102815008792731)) (lf 8523341879) (lf 1876069) (lf 3359031)) (node (lf 125906229469349) (lf 1477224662940811272) (lf 1925347) (lf 3506535))) (node (node (node (lf 92918464454791) (lf 131951865233436) (lf 92918464454791) (lf 92918464454791)) (lf 16040583343) (lf 1531274456545656852) (lf 25233924200)) (node (node (lf 99516339658901) (lf 139649252048936) (lf 99516339658901) (lf 99516339658901)) (lf 12148088985) (lf 53332690001999) (lf 3514795)) (node (node (lf 121506840682651) (lf 125359358771296) (lf 121506840682651) (lf 121506840682651)) (lf 1144019321196298414) (lf 13208364209916567142438) (lf 3293509)) (node (lf 88859811120685952352403462) (lf 5436448837) (lf 130307497500845) (lf 3375481))))) (node (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (lf 127005338427527) (lf 100344827939109294114897932) (lf 69826572574823)) (node (node (lf 756688309946753158) (lf 10940039198) (lf 756688309946753158) (lf 756688309946753158)) (lf 62125695688745) (lf 188022327394326) (lf 16980598971)) (node (node (lf 30238247673875) (lf 117659824472116) (lf 30238247673875) (lf 30238247673875)) (lf 136351657132184) (lf 69825498701855) (lf 3244301)) (node (node (lf 8117414157133615939732) (lf 138553498501216) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 175926021685296) (lf 127008828350631) (lf 3375433))) (node (node (node (lf 4630814725) (lf 100065222246416) (lf 4630814725) (lf 4630814725)) (lf 11879653543) (lf 5436465167) (lf 140203773452495)) (node (node (lf 113810124972175) (lf 11274616867) (lf 113810124972175) (lf 113810124972175)) (lf 132503030833321) (lf 16644833432) (lf 1153060609606779068)) (node (node (lf 118207768879251) (lf 12214689846) (lf 118207768879251) (lf 118207768879251)) (lf 1548349) (lf 122610245099679) (lf 3391773)) (node (node (lf 88521357631641) (lf 16643981419) (lf 88521357631641) (lf 88521357631641)) (lf 6778691653) (lf 7047274537) (lf 3539285))) (node (node (node (lf 2617434119) (lf 10201096216) (lf 2617434119) (lf 2617434119)) (lf 7315267629) (lf 1712209) (lf 141303419363565)) (node (node (lf 7674638256168252833928) (lf 15435874339) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387141674136010772) (lf 51133398294557) (lf 141304359002361)) (node (node (lf 153933305790484) (lf 1925187) (lf 153933305790484) (lf 153933305790484)) (lf 139100905971885) (lf 15101321437) (lf 3506473)) (node (lf 1466531) (lf 118211393151111) (lf 136904835915945) (lf 3440993))) (node (node (node (lf 1677795335) (lf 92369446043676) (lf 1677795335) (lf 1677795335)) (lf 4228259887) (lf 132505178579089) (lf 1024121)) (node (node (lf 29139004497941) (lf 13087604776) (lf 29139004497941) (lf 29139004497941)) (lf 12819292327) (lf 139103322218653) (lf 3195139)) (node (node (lf 981871590655615122) (lf 16643981396) (lf 981871590655615122) (lf 981871590655615122)) (lf 69823216705567) (lf 1062977070778040516) (lf 3277117)) (node (lf 6641602578041397330052) (lf 12175328519692063703106) (lf 110016824881924623630630956) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (lf 8486322024707295297670) (lf 14027432077) (lf 69826572574767)) (node (node (lf 86321394720901) (lf 10603749406) (lf 86321394720901) (lf 86321394720901)) (lf 62125695672361) (lf 14430134471) (lf 9372081034554964132026)) (node (node (lf 47830836387863) (lf 12080472116) (lf 47830836387863) (lf 47830836387863)) (lf 4228358203) (lf 52232641437727) (lf 3490065)) (node (node (lf 1302559) (lf 15772450916) (lf 1302559) (lf 1302559)) (lf 21475328048) (lf 1044962122311188646) (lf 3490121))) (node (node (node (lf 13221568645) (lf 123154966773776) (lf 13221568645) (lf 13221568645)) (lf 385069) (lf 7449862223) (lf 9372026984762366017710)) (node (node (lf 927837190414786694) (lf 12214255651) (lf 927837190414786694) (lf 927837190414786694)) (lf 1080961229026328720) (lf 14832853203) (lf 69826438225983)) (node (node (lf 118209782161559) (lf 138550679928886) (lf 118209782161559) (lf 118209782161559)) (lf 4094074925) (lf 140202699579551) (lf 3178789)) (node (node (lf 123705863954585) (lf 17046683755) (lf 123705863954585) (lf 123705863954585)) (lf 125907840311429) (lf 8121032805) (lf 3490135))) (node (node (node (lf 10134560903) (lf 123155503644696) (lf 10134560903) (lf 10134560903)) (lf 11879686309) (lf 6510223437) (lf 9445818464107210014896)) (node (node (lf 10403094675) (lf 1925283) (lf 10403094675) (lf 10403094675)) (lf 12685058197) (lf 68725987057741) (lf 141304358969569)) (node (node (lf 1253527) (lf 16644595832) (lf 1253527) (lf 1253527)) (lf 1135011022429847708) (lf 17248821469) (lf 3244331)) (node (lf 29139809902597) (lf 1035941177349128326) (lf 136905372803241) (lf 3539297))) (node (node (node (lf 2751537157) (lf 13087506460) (lf 2751537157) (lf 2751537157)) (lf 12819243183) (lf 1080978823360118928) (lf 1024101)) (node (node (lf 46732801155093) (lf 125355600674856) (lf 46732801155093) (lf 46732801155093)) (lf 100617327796375) (lf 1135030266232520860) (lf 3260675)) (node (node (lf 1286173) (lf 125358687682646) (lf 1286173) (lf 1286173)) (lf 140200551866551) (lf 1062977070777794724) (lf 3440961)) (node (lf 30239724216359) (lf 1925325) (lf 132507057823949) (lf 3375473)))) (node (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (lf 26940786647049) (lf 15906611405) (lf 110620845065368920025317422)) (node (node (lf 112711552966797) (lf 123155906297886) (lf 112711552966797) (lf 112711552966797)) (lf 7583703081) (lf 999917328870719638) (lf 141304224768237)) (node (node (lf 30238650327059) (lf 139650057355316) (lf 30238650327059) (lf 30238650327059)) (lf 12685107355) (lf 123710025195679) (lf 3277079)) (node (node (lf 10551960982613777367054) (lf 139653278580836) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 1614019) (lf 66527500755045) (lf 3244363))) (node (node (node (lf 11074183301) (lf 139647641436176) (lf 11074183301) (lf 11074183301)) (lf 1532077) (lf 16040730831) (lf 1974385)) (node (node (lf 88520417992841) (lf 688163) (lf 88520417992841) (lf 88520417992841)) (lf 12550840499) (lf 16846151899) (lf 1720444884026638398)) (node (node (lf 100615985488007) (lf 14362001475) (lf 100615985488007) (lf 100615985488007)) (lf 8389107757) (lf 9371954918371161129118) (lf 3211559)) (node (node (lf 123705863938193) (lf 139654083887216) (lf 123705863938193) (lf 123705863938193)) (lf 5839118407) (lf 66528037642281) (lf 3293533))) (node (node (node (lf 11208351879) (lf 15771828248) (lf 11208351879) (lf 11208351879)) (lf 12684992677) (lf 6510223377) (lf 9445818463007429755056)) (node (node (lf 14161240211) (lf 16644333688) (lf 14161240211) (lf 14161240211)) (lf 34638307581975) (lf 68725718556701) (lf 141304224686305)) (node (node (lf 50029859676187) (lf 17047249022) (lf 50029859676187) (lf 50029859676187)) (lf 8523341883) (lf 9445746397716005126304) (lf 3178801)) (node (lf 88255274378863047984037892) (lf 5436383241) (lf 909419) (lf 3408231))) (node (node (node (lf 2751668233) (lf 125354795368476) (lf 2751668233) (lf 2751668233)) (lf 11745419407) (lf 981902380672499858) (lf 827445)) (node (node (lf 83417800140907063963435012) (lf 131952670539816) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 16711606453) (lf 53332690034775) (lf 3416479)) (node (node (lf 10478020865789331144716) (lf 136353804124246) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 140200551833759) (lf 1612349146718330950) (lf 3547567)) (node (lf 56628540203047) (lf 1794243) (lf 132507057627309) (lf 3506545)))) (node (node (node (node (lf 4630585349) (lf 85771570872336) (lf 4630585349) (lf 4630585349)) (lf 10920940892388331929608) (lf 1695823) (lf 132507192058031)) (node (node (lf 9961593105864873598982) (lf 131951999451166) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 97318524493969) (lf 16711950489) (lf 141304224522429)) (node (node (lf 47832446984199) (lf 117659958689846) (lf 47832446984199) (lf 47832446984199)) (lf 16845889723) (lf 140202833862863) (lf 3473689)) (node (node (lf 8191210140627843104918) (lf 138553901154406) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1613893) (lf 7584161895) (lf 3391821))) (node (node (node (lf 1105927) (lf 10939990040) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 13893165199) (lf 111225344864161882050265136)) (node (node (lf 7674566190327676371080) (lf 15033172003) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550824083) (lf 9224371956933029675162) (lf 1153061709118554302)) (node (node (lf 6715326495144419672198) (lf 15301640259) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 103916399665309) (lf 1585320401457348688) (lf 3375401)) (node (lf 303139) (lf 6912794631) (lf 136904835916005) (lf 3293535))) (node (node (node (lf 13356032135) (lf 139648178307096) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 123709085573265) (lf 1859795)) (node (node (lf 29138736029715) (lf 17046986878) (lf 29138736029715) (lf 29138736029715)) (lf 170427993604118) (lf 123709890977949) (lf 1157564758855909600)) (node (node (lf 120407194837147) (lf 15435874388) (lf 120407194837147) (lf 120407194837147)) (lf 4228243487) (lf 59930162274341) (lf 3424567)) (node (lf 125905424130181) (lf 1477237857080344584) (lf 2056427) (lf 3539303))) (node (node (node (lf 92919001325703) (lf 136349911810076) (lf 92919001325703) (lf 92919001325703)) (lf 16040452239) (lf 1761367) (lf 2105593)) (node (node (lf 99516339626117) (lf 100067638165556) (lf 99516339626117) (lf 99516339626117)) (lf 16711590057) (lf 69825498701911) (lf 3547567)) (node (node (lf 103914386186381) (lf 126458870415456) (lf 103914386186381) (lf 103914386186381)) (lf 1144019321196298398) (lf 131407277777095) (lf 3342661)) (node (lf 127005338443943) (lf 6241787981) (lf 139104127393965) (lf 3424633))))) (node (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (lf 127005875298439) (lf 14027432133) (lf 62129856897103)) (node (node (lf 756688309946753156) (lf 92369580261406) (lf 756688309946753156) (lf 756688309946753156)) (lf 3288719377) (lf 1540282755446259734) (lf 17114816731)) (node (node (lf 47830433718291) (lf 123157382692916) (lf 47830433718291) (lf 47830433718291)) (lf 136351657033880) (lf 69825364451415) (lf 3293453)) (node (node (lf 8117414157133615939724) (lf 139653010145376) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 21475344444) (lf 131407143297191) (lf 3408201))) (node (node (node (lf 9463472261) (lf 9664225296) (lf 9463472261) (lf 9463472261)) (lf 11342766217) (lf 6375989319) (lf 140203773452463)) (node (node (lf 113811198713999) (lf 11275624488) (lf 113811198713999) (lf 113811198713999)) (lf 132503030833297) (lf 1794139) (lf 1139548160517701820)) (node (node (lf 87421443301511) (lf 15772074038) (lf 87421443301511) (lf 87421443301511)) (lf 4094124085) (lf 140202699612319) (lf 3522845)) (node (node (lf 88521357631633) (lf 16644923512) (lf 88521357631633) (lf 88521357631633)) (lf 5704818693) (lf 66528037642341) (lf 3359063))) (node (node (node (lf 4764917767) (lf 13087473688) (lf 4764917767) (lf 4764917767)) (lf 4094009381) (lf 6510223439) (lf 141303419314385)) (node (node (lf 1543675923) (lf 15436374118) (lf 1543675923) (lf 1543675923)) (lf 12685058227) (lf 53332555767885) (lf 141304359002353)) (node (node (lf 1261021641035644936) (lf 16107044931) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 139100905971869) (lf 15101321425) (lf 3522857)) (node (lf 1859747) (lf 127007486173319) (lf 136905372803301) (lf 3473761))) (node (node (node (lf 2751537159) (lf 98966515908636) (lf 2751537159) (lf 2751537159)) (lf 7449485359) (lf 132506252353681) (lf 991333)) (node (node (lf 46731190542357) (lf 11274977320) (lf 46731190542357) (lf 46731190542357)) (lf 12819292311) (lf 139103053652125) (lf 3219847)) (node (node (lf 981886983952629915) (lf 16912449620) (lf 981886983952629915) (lf 981886983952629915)) (lf 69823216672815) (lf 1062977070778040484) (lf 3350935)) (node (lf 8412526040113757855906) (lf 1695949) (lf 110016824881924623630434348) (lf 3260783)))) (node (node (node (node (lf 1335431) (lf 3359103) (lf 1335431) (lf 1335431)) (lf 1384489) (lf 14832738501) (lf 69826438291535)) (node (node (lf 95118293082253) (lf 13087522846) (lf 95118293082253) (lf 95118293082253)) (lf 3288702993) (lf 14967038151) (lf 2072701)) (node (node (lf 30238247673863) (lf 131953475846196) (lf 30238247673863) (lf 30238247673863)) (lf 4094124059) (lf 69825364418591) (lf 3178773)) (node (node (lf 52231030431767) (lf 131956697071716) (lf 52231030431767) (lf 52231030431767)) (lf 1597507) (lf 1071984270166769830) (lf 3539273))) (node (node (node (lf 10000375941) (lf 126453501706256) (lf 10000375941) (lf 10000375941)) (lf 10994736881380318609442) (lf 100949364644900102929432590) (lf 8855513644349823500462)) (node (node (lf 927837191354310790) (lf 12215148598) (lf 927837191354310790) (lf 927837191354310790)) (lf 1080961229026295952) (lf 16846135515) (lf 210015244632158)) (node (node (lf 100615985488019) (lf 139650191573046) (lf 100615985488019) (lf 100615985488019)) (lf 4094074909) (lf 140202699514015) (lf 3227941)) (node (node (lf 123705863954577) (lf 17047576702) (lf 123705863954577) (lf 123705863954577)) (lf 112163408068740) (lf 66527500738601) (lf 3539287))) (node (node (node (lf 11208302727) (lf 125354526933016) (lf 11208302727) (lf 11208302727)) (lf 12685025453) (lf 7583965261) (lf 8892402629997261095088)) (node (node (lf 14161191059) (lf 16107044899) (lf 14161191059) (lf 14161191059)) (lf 12148056213) (lf 53332555702301) (lf 141304358904033)) (node (node (lf 1319065) (lf 16912449603) (lf 1319065) (lf 1319065)) (lf 1564735) (lf 15101304993) (lf 3260715)) (node (lf 55528894308389) (lf 4765294601) (lf 1117024664621465768) (lf 3391845))) (node (node (node (lf 22541666230281) (lf 10469670940) (lf 22541666230281) (lf 22541666230281)) (lf 11879702671) (lf 14698602707) (lf 1024085)) (node (node (lf 29139004465157) (lf 126455112319016) (lf 29139004465157) (lf 29139004465157)) (lf 855784546461073558) (lf 1135028616763637916) (lf 3293443)) (node (node (lf 33537051025429) (lf 126458199326806) (lf 33537051025429) (lf 33537051025429)) (lf 140200551866527) (lf 1892455) (lf 3473729)) (node (lf 30239321546759) (lf 1695939) (lf 132507057823917) (lf 3441009)))) (node (node (node (node (lf 873787397950718084) (lf 3506559) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920688686960707141640) (lf 14832738445) (lf 110621361574202983892762670)) (node (node (lf 918828891648401540) (lf 125354929586206) (lf 918828891648401540) (lf 918828891648401540)) (lf 62125695639569) (lf 16711950551) (lf 139105067180253)) (node (node (lf 47832446984211) (lf 12214362166) (lf 47832446984211) (lf 47832446984211)) (lf 16845873339) (lf 123710025162959) (lf 3375385)) (node (node (lf 105014032031887) (lf 15435915366) (lf 105014032031887) (lf 105014032031887)) (lf 1630403) (lf 7047274597) (lf 3260747))) (node (node (node (lf 13221666949) (lf 85772107743256) (lf 13221666949) (lf 13221666949)) (lf 1433763) (lf 14027448463) (lf 62129856913457)) (node (node (lf 114910844559503) (lf 1335380) (lf 114910844559503) (lf 114910844559503)) (lf 12148170899) (lf 14967070875) (lf 140204578824383)) (node (node (lf 118208171532423) (lf 14362894422) (lf 118208171532423) (lf 118208171532423)) (lf 8389107741) (lf 1843297) (lf 3227943)) (node (node (lf 1008894837821505688) (lf 138555109113976) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 6912860231) (lf 7584161833) (lf 3342685))) (node (node (node (lf 13355835527) (lf 131951596797976) (lf 13355835527) (lf 13355835527)) (lf 11611185293) (lf 7583965201) (lf 2056419)) (node (node (lf 7748434236364146507923) (lf 16912449571) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396149973036613654) (lf 105181121531399715726917660) (lf 141303956250849)) (node (node (lf 10404369013426501148690) (lf 14362001492) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4228309039) (lf 15504023779) (lf 3391797)) (node (lf 88255274414894044026257412) (lf 7046995977) (lf 1941739) (lf 3424615))) (node (node (node (lf 79790579942186610048679940) (lf 126454307012636) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452263) (lf 51132995510293) (lf 696373)) (node (node (lf 83418980840616371454885892) (lf 136350717116456) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 16711606441) (lf 69825498701915) (lf 3449251)) (node (node (lf 10478164998020038606868) (lf 138552827412566) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 140200551768223) (lf 1612349146718330918) (lf 3178821)) (node (lf 56628540137479) (lf 1053962173398220994) (lf 139104127590605) (lf 3539313)))) (node (node (node (node (lf 2483134469) (lf 86871082516496) (lf 2483134469) (lf 2483134469)) (lf 10920940892388331913224) (lf 5436465223) (lf 140203907735759)) (node (node (lf 87420906365063) (lf 136350046027806) (lf 87420906365063) (lf 87420906365063)) (lf 132503030849705) (lf 16644833494) (lf 139104127525053)) (node (node (lf 84022336846697872777953286) (lf 123157516910646) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12550824091) (lf 123710025097375) (lf 3490073)) (node (node (lf 8191210140627843104910) (lf 139653412798566) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 5704884293) (lf 62129454243881) (lf 3359055))) (node (node (node (lf 1543577607) (lf 92369177608216) (lf 1543577607) (lf 1543577607)) (lf 1417261) (lf 16040845519) (lf 13577312605488510795824)) (node (node (lf 7674638247921714299016) (lf 15033720928) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 6863008549520194945170) (lf 1810525) (lf 1153061709118423230)) (node (node (lf 7895918115861830975622) (lf 15302418532) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 139100906021045) (lf 193520556818524) (lf 3408169)) (node (lf 319523) (lf 56630687883271) (lf 128108608659625) (lf 3318163))) (node (node (node (lf 7305658333200028598407) (lf 86871887822876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8707709976289488437388) (lf 132505178595473) (lf 1859763)) (node (node (lf 46730922074131) (lf 98967321215016) (lf 46730922074131) (lf 46730922074131)) (lf 1396149973036613654) (lf 139103053766813) (lf 1157563659344281824)) (node (node (lf 102814874558611) (lf 876628) (lf 102814874558611) (lf 102814874558611)) (lf 8523341871) (lf 13134568226422339960868) (lf 3473719)) (node (lf 125906229502117) (lf 1477237857751449608) (lf 1941613) (lf 3178861))) (node (node (node (lf 84122371432581) (lf 138548935098396) (lf 84122371432581) (lf 84122371432581)) (lf 8781505959783715618958) (lf 52232641372183) (lf 2040041)) (node (node (lf 702645114753925252) (lf 12080144436) (lf 702645114753925252) (lf 702645114753925252)) (lf 16711590041) (lf 53332690001951) (lf 3383707)) (node (node (lf 121506572230797) (lf 15772418144) (lf 121506572230797) (lf 121506572230797)) (lf 1144019321196232862) (lf 131407277777063) (lf 3211591)) (node (lf 127005875314855) (lf 7315529805) (lf 8855504637150434525356) (lf 3449251))))) (node (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (lf 6715398561535624495238) (lf 14832771277) (lf 62129856897071)) (node (node (lf 9887797121270329483268) (lf 98966650126366) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7583703087) (lf 1540282755446259734) (lf 17114816699)) (node (node (lf 17044108140551) (lf 125356405981236) (lf 17044108140551) (lf 17044108140551)) (lf 136351522816152) (lf 52232909938719) (lf 3244303)) (node (node (lf 8117414155484147122316) (lf 126459138850916) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 175926021685296) (lf 1071984270166999238) (lf 3424585))) (node (node (node (lf 10000343173) (lf 9664364560) (lf 10000343173) (lf 10000343173)) (lf 11879653541) (lf 7449731143) (lf 131407143362735)) (node (node (lf 96217938911367) (lf 12080021539) (lf 96217938911367) (lf 96217938911367)) (lf 132503030800529) (lf 6376104027) (lf 1153060608667254972)) (node (node (lf 118208171548823) (lf 131953610063926) (lf 118208171548823) (lf 118208171548823)) (lf 4094124061) (lf 140202699579599) (lf 3359007)) (node (node (lf 123705863954589) (lf 16912449643) (lf 123705863954589) (lf 123705863954589)) (lf 6778560517) (lf 7584161893) (lf 3424599))) (node (node (node (lf 4765048839) (lf 10201235480) (lf 4765048839) (lf 4765048839)) (lf 7315234853) (lf 7583965263) (lf 141303419314353)) (node (node (lf 1812127763) (lf 1925155) (lf 1812127763) (lf 1812127763)) (lf 12148170917) (lf 68725987057749) (lf 141304359002337)) (node (node (lf 153933305790472) (lf 16107724912) (lf 153933305790472) (lf 153933305790472)) (lf 139100905906333) (lf 17248821471) (lf 3162411)) (node (lf 1351717) (lf 127008023044231) (lf 132506789388457) (lf 3490145))) (node (node (node (lf 22541666164741) (lf 100066027552796) (lf 22541666164741) (lf 22541666164741)) (lf 7449468967) (lf 1080987069898670284) (lf 991317)) (node (node (lf 29138736029701) (lf 117659019165736) (lf 29138736029701) (lf 29138736029701)) (lf 12282290327) (lf 1135030266232520908) (lf 3227907)) (node (node (lf 981886983818403986) (lf 17046683732) (lf 981886983818403986) (lf 981886983818403986)) (lf 69823216672799) (lf 1044961022799544484) (lf 3375425)) (node (lf 8412490009117514285188) (lf 1679555) (lf 110016824868412175078228012) (lf 3285391)))) (node (node (node (node (lf 1597575) (lf 3383707) (lf 1597575) (lf 1597575)) (lf 26940786663461) (lf 15906480325) (lf 69826438291503)) (node (node (lf 112710479126669) (lf 10603888670) (lf 112710479126669) (lf 112710479126669)) (lf 7583703085) (lf 14430036119) (lf 8389500989)) (node (node (lf 47830433718279) (lf 136351522422836) (lf 47830433718279) (lf 47830433718279)) (lf 4228341787) (lf 105785658223678075989245982) (lf 3277077)) (node (node (lf 52231030431759) (lf 136354743648356) (lf 52231030431759) (lf 52231030431759)) (lf 565315) (lf 1071983720075411622) (lf 3162443))) (node (node (node (lf 11074117765) (lf 131951059927056) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 14027448519) (lf 9372026984762365821102)) (node (node (lf 10035389090457605750792) (lf 1335363) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1080961228892078224) (lf 14832853147) (lf 210015244632126)) (node (node (lf 118208171532435) (lf 688195) (lf 118208171532435) (lf 118208171532435)) (lf 8389107765) (lf 9371954918371161194702) (lf 3309861)) (node (node (lf 88521223381137) (lf 136355548954736) (lf 88521223381137) (lf 88521223381137)) (lf 125357547602052) (lf 7047258153) (lf 3178845))) (node (node (node (lf 13355786375) (lf 126454038577176) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 62128917192781) (lf 9445818464107209818288)) (node (node (lf 14161207443) (lf 16107462768) (lf 14161207443) (lf 14161207443)) (lf 846776247694688404) (lf 68725987057693) (lf 141304224751857)) (node (node (lf 1253513) (lf 16913031292) (lf 1253513) (lf 1253513)) (lf 4228341815) (lf 17248821457) (lf 3309867)) (node (lf 55528088969221) (lf 5436399625) (lf 1117024664621449384) (lf 3539301))) (node (node (node (lf 1677860873) (lf 117658213859356) (lf 1677860873) (lf 1677860873)) (lf 16040468655) (lf 14430134419) (lf 1024053)) (node (node (lf 46731190509573) (lf 11275165736) (lf 46731190509573) (lf 46731190509573)) (lf 12282405033) (lf 1135030266232406172) (lf 3326211)) (node (node (lf 33537050976269) (lf 15772336214) (lf 33537050976269) (lf 33537050976269)) (lf 105015642808479) (lf 57731273252903) (lf 3506497)) (node (lf 56628540153895) (lf 1794255) (lf 139104396091597) (lf 3457393)))) (node (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (lf 10920940892388331929636) (lf 15906480269) (lf 140203907735783)) (node (node (lf 918828892453707908) (lf 126454441230366) (lf 918828892453707908) (lf 918828892453707908)) (lf 7583703057) (lf 15101255833) (lf 139105067180221)) (node (node (lf 30238650327047) (lf 13087719478) (lf 30238650327047) (lf 30238650327047)) (lf 12819325107) (lf 140202833862871) (lf 3408153)) (node (node (lf 7010483411371519295630) (lf 131956831289446) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 1728707) (lf 57731273498665) (lf 3293515))) (node (node (node (lf 13221798021) (lf 86871619387416) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 14966972615) (lf 13577312605488510992464)) (node (node (lf 97317584773257) (lf 14362001443) (lf 97317584773257) (lf 97317584773257)) (lf 12550856883) (lf 14698569883) (lf 140203773386943)) (node (node (lf 118209782210711) (lf 15033172035) (lf 118209782210711) (lf 118209782210711)) (lf 33538661785629) (lf 53332690051153) (lf 3309863)) (node (node (lf 1008894837687255184) (lf 139654620758136) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 6912925767) (lf 8121032745) (lf 3211615))) (node (node (node (lf 11208417415) (lf 136349643374616) (lf 11208417415) (lf 11208417415)) (lf 15906218149) (lf 62128917192721) (lf 2056403)) (node (node (lf 1220629) (lf 16912769148) (lf 1220629) (lf 1220629)) (lf 170428463505446) (lf 105181121517887267174711324) (lf 1157564759124410608)) (node (node (lf 87421711769747) (lf 15033172052) (lf 87421711769747) (lf 87421711769747)) (lf 4228309023) (lf 8634112179769926238370) (lf 3522869)) (node (lf 125905692598437) (lf 1477237857751449668) (lf 1958123) (lf 3457383))) (node (node (node (lf 84122371432583) (lf 10469859356) (lf 84122371432583) (lf 84122371432583)) (lf 12819226767) (lf 6241820693) (lf 2039929)) (node (node (lf 99516339626131) (lf 138549740404776) (lf 99516339626131) (lf 99516339626131)) (lf 16711606425) (lf 53332690034719) (lf 3482023)) (node (node (lf 10478164998020038557708) (lf 139652339056726) (lf 10478164998020038557708) (lf 10478164998020038557708)) (lf 860289795624386718) (lf 1612345848116068390) (lf 3227973)) (node (lf 88859811084653856798556166) (lf 1679437) (lf 139104127590573) (lf 3252619)))) (node (node (node (node (lf 2483200005) (lf 92368640737296) (lf 2483200005) (lf 2483200005)) (lf 97318121824421) (lf 6376005711) (lf 140203907735727)) (node (node (lf 113809185431687) (lf 138549069316126) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849681) (lf 15034138776) (lf 1153060609606910172)) (node (node (lf 84023517546408279781031942) (lf 125356540198966) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16845856923) (lf 140202833862815) (lf 3522841)) (node (node (lf 8191210140627843072142) (lf 16107044971) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 6778626117) (lf 8121032807) (lf 3375445))) (node (node (node (lf 2617319431) (lf 98966247473176) (lf 2617319431) (lf 2617319431)) (lf 3288703013) (lf 16040714383) (lf 13577312605488242360368)) (node (node (lf 7674638256168252850316) (lf 15301640227) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1482805) (lf 53332555817045) (lf 1153061708313116862)) (node (node (lf 1253401) (lf 15435874371) (lf 1253401) (lf 1253401)) (lf 139100906021021) (lf 193520556818512) (lf 3424553)) (node (lf 1351843) (lf 98531217821735768159698950) (lf 136905372803303) (lf 3375457))) (node (node (node (lf 1122313) (lf 10469269532) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 132506252353741) (lf 1728691)) (node (node (lf 46731190509587) (lf 100066832859176) (lf 46731190509587) (lf 46731190509587)) (lf 12282388647) (lf 139103322218701) (lf 3162371)) (node (node (lf 120407060603027) (lf 1925204) (lf 120407060603027) (lf 120407060603027)) (lf 8523341855) (lf 130307497681061) (lf 3506487)) (node (lf 125905692565637) (lf 1477237857751433224) (lf 68727060930661) (lf 3309933))) (node (node (node (lf 92918464454789) (lf 139648446742556) (lf 92918464454789) (lf 92918464454789)) (lf 1450033) (lf 188022797295686) (lf 17114833147)) (node (node (lf 1237015) (lf 13087703092) (lf 1237015) (lf 1237015)) (lf 16711491737) (lf 69825498701903) (lf 3211529)) (node (node (lf 6936696433977169445004) (lf 131956428636256) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1144019320927797406) (lf 128108608413863) (lf 3227975)) (node (lf 127004935774343) (lf 6241755205) (lf 9298240007368015970476) (lf 3473785))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11fa4ddc3570709 0x1ff43e149bd876e 0x270629e89bf8e32 0x270e129825502fd) (w 0x14740cf80590881 0x8dc135826f02d2 0x1f3640587cc938b 0x1c5437e87a50909)) (q (w 0x272627e89c7828e 0x1e924e5c4fd0909 0x273e3c189cd901e 0x1ea437b87d70aed) (w 0x168c0f7848513a3 0x203c3ac49d3876e 0xb644ebc71513ab 0x3ac4edc14313b3))) (q (q (w 0x1044206818693bb 0x184033800093bf 0xd940f582d693c3 0x278e088814286cb) (w 0x2f24f2c6030d5d 0x279e1fa8097013e 0x6040c4831302d1 0x27ae4e6871493d3)) (q (w 0x1bc0a389ed8902 0x1bd440886b093df 0xa4447a49f18f4e 0x1ee03b807b1062) (w 0x27ce28e851307e9 0x1a7a4fac11905b1 0x203c40649f78cfe 0x27ee08c848293f3)))) (q (q (q (w 0x14344fec9f10901 0x42c4e549ff8232 0x9c4171820a9397 0x280636189f68417) (w 0x280e48789111226 0x243448885e9120d 0x25942f48958940b 0x202c3914a0792c2)) (q (w 0x1e94407879e8e47 0x1da2504c47f08f2 0x17a44fb4a0b9016 0x283e4038790941b) (w 0x1efa508c67f0d45 0x28564068a13901e 0xbf447a4a178a7e 0x166431f4a1985f2))) (q (q (w 0x1f5c3f887a89437 0x287e40587a0943b 0x284c3d24a218f82 0x162a511c47f1427) (w 0x1f243e34a2583fa 0x14fc514c76f144f 0x1d521c3c3871457 0x8ac04d4a2d9416)) (q (w 0x237417f890e8137 0x19fc3504a2f9432 0x28ce1ac86b09463 0x1d9a02ec1ff00b9) (w 0x1b1c5084a35901e 0x28e63418320946f 0x1d9a08ec7110239 0xe2416b871193aa))))) (q (q (q (q (w 0x28f60d181989477 0x1a9251fc75905ad 0x1faa520c4bd0bba 0x17a43534a43901e) (w 0x291e32c86a0948b 0x14fa524c7110711 0x1ef43cb4a4b8f7e 0x293611683e30e9e)) (q (w 0x1d42214c42908fd 0x1a8a3a8c22d0de2 0xd341c44a4f868a 0x21b407c890094a3) (w 0x2956125823a94a7 0x5252bc80b0ea9 0x1a9a4a5c8d31296 0x296e2728a598bde))) (q (q (w 0x8ea510ca210a81 0x28d44064a5d86d6 0x28b6516838a94bf 0x1dac3fdc7fd0ff5) (w 0x298e40787d094c3 0x12ea532c5e90c91 0x13741fa4a678d02 0x1d3e3a7822c94d3)) (q (w 0x293a406ca431019 0x57c25d4a4389c6 0x297c4f2415f88e2 0x220c446801494d7) (w 0x29b63888384911b 0x7341498a2d0585 0x29be13f838a945b 0x240216ac71105a9)))) (q (q (q (w 0x2102538c84705fa 0x23ea539c83f05e6 0x29ce53982f705fa 0x28ea51fc6fd147d) (w 0xd6416b4a7586b2 0xd6453682d694ef 0x29ee2b2884c94f3 0x1cf2404ca0b1011)) (q (w 0x1ff43b5473d9016 0x29f61c58a0b8e7e 0x65c21b84b50a5d 0x1a243304a7f833e) (w 0x2a0e0d088369503 0x11fa542c2df0601 0xb5c3af86f90f56 0x2a261ac84fb150f))) (q (q (w 0x2044545c7fd0f4d 0xe2a547c47f151b 0x67c0d28835065a 0x2a4e1af83889523) (w 0x11fa548ca91106e 0x29ea54ac6fd0f4a 0x19040e381cd0bba 0x1bdc39f87ef042e)) (q (w 0x29ee3b5876d0dea 0x1f0c54bc7fd0f0d 0x14fc54dc3dd1533 0x1ae254fc071153b) (w 0x1ff43ad4aa18cfe 0x1ac416b88111547 0x2a9e0388818954b 0x1d2c554c7f70dcd)))))) (q (q (q (q (q (w 0x158c4264aab8002 0x159c12b85fe955b 0xd0c11d4aaf8ac6 0x1cfe3fe873e9563) (w 0x71c32082170fda 0x2ace2b185670bba 0x1e4a558c33d1561 0x2aa61f180011552)) (q (w 0x2ad637e875905b5 0x2ab255bc4fb08fd 0x2ab61cd83a30bba 0x2ae63d0880b0f09) (w 0x211c55dc66d10b1 0x2afe23d849e957b 0x19c44264ac18a6a 0x87c12885651587))) (q (q (w 0xaae13482ad0556 0x137441a832d14f1 0xc7415984bb107e 0x7f415088410476) (w 0x216c42981e90382 0x11b434086610d86 0x2a42150c2690b06 0xbac158883f14f6)) (q (w 0x20f410382e985d2 0x9fc13482ab0542 0x15fc02d81e90382 0x1144361885b108e) (w 0x1a0433086cf10aa 0x160c560884908da 0xa4c0f482e88543 0xba63b383888557)))) (q (q (q (w 0xaac175ca751081 0x25a155c1e90526 0x75c34c801502be 0x2f42b3856303b6) (w 0xe6c1d1805f109a 0xec41ca83d707ba 0x28fc3c14a7b8d02 0x21041ac8a7b1523)) (q (w 0x704155883d03fa 0x160c2bf805b03d2 0x7f417542ab88a2 0x56c41a42eb83d2) (w 0x150425e84c90976 0x1e1c41b86f50f86 0x1c454f83dd0a06 0x206414b82eb107a))) (q (q (w 0x211c1d882a10556 0x215422886c310b6 0x11b434086610d9e 0xe5442983c107ea) (w 0xa862c18ac11092 0xaae0ad84dd0975 0x12ec41a815b106d 0x14fc25e84c90a06)) (q (w 0x28fc3df42eb8a82 0x7f4420835905d6 0x1a0415085b5107a 0x7a41ca83f508da) (w 0x21241e0884710a6 0x1144361885b1582 0x2102150c6cf10aa 0xbae0f481fd14ee))))) (q (q (q (q (w 0xa4c1eb8aad0c81 0x1fbc175883d0b6a 0x1bd437b87590f0e 0x1efc3e187c50dfa) (w 0x11442c1857f0762 0x17d42b142eb90aa 0x29ee1cd83a3109a 0x159254fc3590711)) (q (w 0x1a0c3304aad8bea 0x5411d8ac58576 0x158c2b283ab03ae 0xe540fd8ac30bea) (w 0x211c429805b0382 0x14fa563c57f0b06 0x18fc564c3890d56 0x1bd43b587c30fda))) (q (q (w 0x16d414983d70f0e 0x29ec2458ac7107a 0x160c2bf83b10542 0x216c5608849108e) (w 0x1b3c42a84510d86 0x10242b18ac28543 0xa8453dc467080a 0x211c2c1857f0a6a)) (q (w 0x1b3c56088490782 0xcfc1a3823a8543 0x29ee29a8a7a958f 0x1062534c4e514d1) (w 0x8ec00a85fb006a 0x56c0ac80cb07ea 0x29a45638189030a 0x54340815e8833)))) (q (q (q (w 0x1064047808b07ea 0xbac2a0441994d2 0xbae42a84510992 0xbac41a81a50831) (w 0x9cc05580ad14f6 0x16c0e083950542 0x211c42985830afe 0x1b3c56088490782)) (q (w 0x972150c6c310b6 0x32c11d80150066 0x1a940c481850d06 0x119c204840b016a) (w 0x2ac0568ac70832 0xce53481c104e6 0x14fc05aca150d61 0x102e1af82eb8a06))) (q (q (w 0x67c0cc831906f1 0x1bbe37886ee8833 0x1e3a378c2b501a9 0x1c061f18701100a) (w 0x1b6415e86850cc1 0xeb400285ff0466 0xbec1fa8aaf08da 0x29ee15b86608db3)) (q (w 0x1bd440886130d5d 0x2a9416b84ff0eb6 0x211c1508aba8eb7 0x2b2e3e487aa8543) (w 0x85a542c2c71509 0x2102566c5a9039a 0x198440882b11466 0x1e9c25886810dea))))))) (q (q (q (q (q (q (w 0x13c423d847f0a5e 0x123442444b190b6 0x20fc42c86c30962 0x10dc1d886750cda) (w 0x211c2c185350542 0x12c634086608543 0x1a0c1fa85fb0475 0x2b1c35386a30d02)) (q (w 0x19d4423452f94d2 0x2b3c5448a72959f 0x211a568c1e90762 0x12bc5414ad38cda) (w 0xb1455286a30a06 0x1d6a541c6810cc2 0x1b941c487e30526 0x1bf41f187670f22))) (q (q (w 0x2a943ac84f509fe 0xd64421885105ae 0x2b541fb83f495ab 0x9c456988591506) (w 0x81c1ac825f04e6 0x29cc17982fb107a 0x7042b68395107e 0x214c2c1805b03d2)) (q (w 0x1234247848b0782 0x2a0e1508ad11092 0x2a0a568c4510a7d 0x2a0e423885b0cea) (w 0xe12543c34d150d 0x2b5e29e8ad59452 0x13c44248a871081 0x1ae435d848d05c6)))) (q (q (q (w 0x2aec0f483b10cfe 0x161442382a11506 0x2a0e22885408543 0x192c21785f307e9) (w 0x19222f9c3950ca2 0x14f2543c65104a2 0x123435f4abb9426 0x2b6e24686b895b3)) (q (w 0xbec56ec66f1201 0x2b6413882e3040e 0x240a56fc05b0382 0x81c17d8ae18cde) (w 0x10dc35f827105c6 0x7041ca8adf0792 0x23405e4adf80b6 0x1bc19a882110ca))) (q (q (w 0x1c543b38147070a 0x44416e87590dfa 0x88c112866f11f6 0xb8c11d820705f6) (w 0x1afc343834d04e2 0x10ec21784370d72 0x7041ca83c907e2 0x2b7c23d805b03d2)) (q (w 0x1be43d5848295bf 0x302571c2dd0ebe 0x1d7c16d4ae5834a 0x12143d5c7ab0df2) (w 0x2b7e2c28ade890b 0x81a573c2930711 0x2b7a574c2690446 0x8ea56fc2a10cda))))) (q (q (q (q (w 0xbcc5704aeb8d0e 0x7043288223040e 0x2bb61978a7895c3 0x246c10382fb1206) (w 0x86a577c1e90382 0x16d4149832f14fa 0xbcc473890300e6 0x2b844b88aef03fa)) (q (w 0xa4c10d4a7d83d2 0xf743c586f90e86 0x1cc570c5b508a2 0x1944473897115df) (w 0x29f413481fb15e3 0xe544bb83c9085e 0x161402d81e90762 0x16d454e4a7d8afe))) (q (q (w 0x2bce1d8845100e6 0x237a242c1110909 0x1bec3c64af395e6 0x2bde544892695eb) (w 0xe541e4842f0ca2 0x2a245794af98762 0xec4103826915f2 0x13ec02d81e90382)) (q (w 0x1144511853e95e7 0x2722511c4fb0762 0x69443449c98216 0x2a1c11d4afb904a) (w 0x2bf60d28159105e 0xcbc537ca6f0ca1 0x133c57e886510f2 0x1efc29f853d08a6)))) (q (q (q (w 0x10dc0d08a950ece 0xe541e483f1085e 0xfc629a8a7f0762 0x237444380731391) (w 0x10ec1f84a7f8cde 0xbcc51183c914fe 0x2bcc10082e305ce 0x7041d8839509f6)) (q (w 0x15fc2c28a7d00b6 0xbcc337891287e3 0x7043288269040e 0x29fe3e4878a9447) (w 0x86c1ee8a958e86 0x2b8451189b295fb 0x23e41e4842f00e6 0x7a41d8839507e2))) (q (q (w 0xfc62bf858500b6 0x23ea511caf91365 0x21fa57cca890cde 0x1bc071883315ca) (w 0x1bf438a81470286 0x10ec21787591142 0x12141e482db09fa 0x2be449689130222)) (q (w 0x7f417d8223044a 0xec41ca8a7d07e2 0x24021f8c05b03d2 0x7f417d891915da) (w 0xcd453c448583d2 0x223c0cf81a510da 0x110c204840b08d2 0x9c413486510c96)))))) (q (q (q (q (q (w 0x14d4103891904e6 0x1c7a234c1e90382 0x29f60a4871f8df6 0x258423482f315b9) (w 0x16c0f483b115c2 0x239403985850afe 0x12342478967090a 0x2b7c15083f10782)) (q (w 0x11a6072886487e3 0x121637486e70001 0x2ae623c8ab907b1 0x11e410c873d0f41) (w 0x52239ec3a30b5e 0x2bbc4c649c19382 0x16bc1ed4adf91d6 0x2bb60ac819a95cb))) (q (q (w 0xeb21f8c66d07e1 0x193457cc037080a 0x11b45404aff8aca 0x2b960398ae49603) (w 0x247a581c3a3120d 0x159c5814b058746 0x2bfc2b14b078736 0x2c2637d874495ff)) (q (w 0xf62585c6fb0ec1 0x8ea586c5411532 0x16d41ee4b0f83f6 0x2c4e0398b1188a2) (w 0x8b23abc6fb0ead 0x3940a44aab9556 0x2c5e54c8540962b 0x2432586c4531619)))) (q (q (q (w 0x159a58cc07315c2 0x198258dc1c70736 0xf5a58ec6870576 0x1d2c1164b1f88a2) (w 0x2c8603983da8e97 0xf6c591c5af1319 0xf8a592c0731622 0xcec11d47938f26)) (q (w 0x1fc43f74b278682 0xf5a594c7c50fdf 0xe8c2d385411532 0x2cb64758b2b88a2) (w 0xf5a597c6711321 0x264a598c3a30b4e 0x26c2599c9910d86 0x26ca59ac6c30d92))) (q (q (w 0x2cd659a89b90d9e 0x2b6a59bcb331656 0x2ce65978adb8cfe 0x8ec103868314f5) (w 0x194454382690446 0x19c44c94a878382 0xec459b8b391677 0x293c32c82ce966f)) (q (w 0x71c4898b3d868a 0x52410c80d701d6 0x1bdc37c871b0e86 0x16bc1ed87890f16) (w 0x14bc0fd88f900e6 0x26b44c9887f0746 0x7041d883951372 0x1bde26484bd03d2))))) (q (q (q (q (w 0x1bda37cc4511661 0x1bde1e085851672 0x2cdc37b86711665 0x17e42b246f78b0a) (w 0x1a1c11083f50476 0xb8c35c82070d0a 0xe5456c848d04e2 0x1b62599c05b0382)) (q (w 0x1b662b28567081e 0x75c00a8b1d0475 0x7ec24586d903b6 0x1b2457788f703fa) (w 0x26a44dc8b33166a 0x70429a83b1072a 0x16142bf805b03d2 0x2b1236cc3c10b06))) (q (q (w 0x75c00a823b08de 0x19d44894ac583b6 0x11b433082b3163b 0x17dc2fa823b07ea) (w 0x7ec56285650d26 0x1b0c4d68aef11f2 0x7041d88395166a 0x160c2bf805b03d2)) (q (w 0x2b1637b86d90782 0x26ca599c2fb1639 0xec42b285e915de 0x202c38b4b3783d2) (w 0x2be42b147558eaa 0x2bbc4d98a870bd2 0x26b459988f9166e 0x1b645628adb0916)))) (q (q (q (w 0x7a41d883950dee 0x160c2c2857f00b6 0xb2412981e28db3 0xdc1d6840d0d4e) (w 0x88454246f78ac6 0x1bde2fa86f6950b 0x17bc562c67115bd 0x39439e4af983d2)) (q (w 0x2cac479887900e6 0x29a4203864915be 0x2cce1d88395097a 0x796164825303c9) (w 0x1bdc57c8b330d4e 0x198434085db07ea 0x7041d88395150a 0x122c11081c703d2))) (q (q (w 0xf042c185850afe 0xa4c56646f78542 0x1e345848218959b 0x2c6257ccb250b5e) (w 0x19d446e4b198cea 0x8841798b19164b 0x2c6615083b103d2 0x101420880810179)) (q (w 0x29fc1eb4b33806e 0x110c3a183a3166f 0xbc2d780bd0432 0x158c0f38adf0052) (w 0x29d4148882f1666 0x71c0398aef124e 0x6944314b398762 0xbc59580b90992)))))))) (q (q (q (q (q (q (q (w 0x158c0f38adf0052 0xa5c442881f1666 0x237c2288a750816 0x9cc1348b3911e6) (w 0xfd458c8207045e 0xe5433085db0d02 0x160c2bf805b0382 0x2a1433686d90782)) (q (w 0x7a437b86cf0442 0x2cb2205c2a10762 0x2c6625e83b115de 0x29a439e80e510f1) (w 0x23cc4d0898d00e6 0x79435284bd1632 0x11bc00a80370ac6 0x7041ca840b0cae))) (q (q (w 0xf042c1857f00b6 0x71c37b86cf0442 0x2b120f2c1e90542 0x198423683f50bea) (w 0x2a140f285d50d26 0x7a41d883950442 0x1b3c15083c10b06 0x2a8c53b41e58dee)) (q (w 0xe8c57c440b8ed6 0x2432349c07315be 0x19d448346f78cea 0x23ea542c6710e7b) (w 0x1bf43ac867514ee 0x12ec25e85410f7e 0xfd43418661063a 0x17c42f784430476)))) (q (q (q (w 0x88c32586510baa 0x1bdc367848d0916 0x12ee0f481c1072a 0x150425e867b0d45) (w 0x7ec25d46f78cb2 0xf0433686d903fa 0x15fc2c285830542 0x2b163388a048977)) (q (w 0x1bf457cc75914ed 0x12ea599c7151633 0xcc20c44bb85f6 0x1e263f887888067) (w 0x6940194b398e36 0x11a607584688067 0x23ea59fc0d10579 0x2ce40a44b418cea))) (q (q (w 0x2d1614b8a749687 0x2d1e29f8b190f7d 0x21942648a2108f1 0x11442348675160e) (w 0x2c1e1918a789443 0x17542ed89250d42 0x19ec17d8a210a5e 0xe540fe81fb0976)) (q (w 0x160c2bf81e90382 0xa8433686d90782 0x69440f44bb83ca 0x29d407f8297033e) (w 0x207a492c35913ba 0x28860cf81a5168a 0x207c0d2808b0311 0x29d400a829701f6))))) (q (q (q (q (w 0x23741a28a21025e 0x2d1c2818885124a 0x11441d8839515de 0x288657788de924b) (w 0x24961ca8a691249 0x1bce37987a108f1 0x15042b387c10736 0x218c26480e5165a)) (q (w 0xe223d0c45115de 0x19ec2974b2d8ed6 0xf040e083950402 0x23c42bf85830f42) (w 0x2d161d881e915de 0x9c45a384f11249 0x2d141038a2104e6 0xec457787a111e2))) (q (q (w 0x15fc02d81e90382 0x1b6422883c10b06 0x12ec0f282a10cda 0x1cc037881e8f43) (w 0x1cc5a18b1091e3 0x28864df8540924b 0x17dc2b24b458292 0x2d2e08482dc9693)) (q (w 0x1d8437b86fb0f95 0x1bde53c8a770646 0x1bee1fa86810cc2 0x101c2f9824d0d4d) (w 0x17ce2fd805b150e 0x243456f81cd0d25 0x8ec55685f311e6 0x176c340868307ea)))) (q (q (q (w 0x19ec17982df0cc2 0x7a40e083b1072a 0xf042c185850afe 0x522349c48b0402) (w 0x1d8607582d713ae 0x39443c8a691679 0x2ccc0a44adf81ae 0x1cc493830115be)) (q (w 0x39455c4adf91e6 0x2ae637b8b0510ce 0x2ae403986f711bd 0xb1435184bd14d2) (w 0xfd434086610602 0x192c22185ef0bd2 0xe5433d8adf150e 0xf042c281e90762))) (q (q (w 0x70410382690472 0x12ec3d0869300b6 0xa8433686d903ca 0x2aa20f2c57f0b06) (w 0x374074810d097e 0x1efc0a481470a7a 0x111457c86fd0e2a 0x51a162cb470896)) (q (w 0x1a4e16e84bb93ae 0x1c5a0f2c48b03c9 0x7a457c46f7943e 0x1b7c00047a19256) (w 0x11d42a046df8dc2 0x1cc10c814907a2 0x19d448882fb11ee 0xe8c4c88567038e)))))) (q (q (q (q (q (w 0x56c0d046e18736 0x13c428180ff113e 0x9cc13882c5028e 0x23dc10383f500e6) (w 0x70457f82fb0bd6 0x23544d489a703d2 0x23da162c92b129a 0x264457289a985f6)) (q (w 0xe54072887d058a 0x26a2162c05b0762 0xb16162814900e6 0xb144d4c6751221) (w 0xe2413f81e90dc2 0x1cec3b387830f7e 0x15fc3d086fd0e2a 0x26c41e085830b0a))) (q (q (w 0xb1636c892b06b2 0xb1616282f31351 0x1b860fe8aef11ed 0xcac19282871555) (w 0x29d403180690206 0x24443b089dd14f2 0x2bbc1ac88f705f6 0x23544d381e90762)) (q (w 0x1b6449582c5129a 0x19b40f282c50dc2 0x79615081e90762 0x444162c7ab0905) (w 0x1b8629a849e8db3 0x1fc43a041e583ca 0x120a3a0c71b0dfb 0x4444f1876193d6)))) (q (q (q (w 0x1eae264853c8f43 0x51a534c5db15d5 0x27840008a87821a 0xfd2373c6e90dce) (w 0x1ff438c46e982b6 0x50c4f0c76b0e33 0x219c544887e9557 0x2b7e1ab82dc9573)) (q (w 0x2aee27d8abb156d 0x2ba2575c67f0d75 0x13244334ae98382 0x2bfe085888895f3) (w 0x2bc2582c3950791 0x2bc61d8842f0782 0x192c2f784430df5 0x246457789610ca2))) (q (q (w 0x2c14245896711ca 0x7a41d8839515e2 0x7942c1858500b6 0x23e237dc2a10afe) (w 0x7a41d88af315de 0x10bc3288a2308f6 0x2bac37d847b0792 0x9c413481fb0402)) (q (w 0x16c0f483950472 0x8e62bf82a10b0a 0x52237dc2590691 0x28d43d24a2380d2) (w 0x29e4196886c8f4b 0xf0456d852f12ce 0x257c48c849f1202 0x7a40e08535072a))))) (q (q (q (q (w 0x7f40f282390b0a 0x17cc11d452f85f6 0x2584340868307ea 0xf042458aef0cc2) (w 0xe544af88e5093e 0x15fc0f485350762 0x81c16f85830b0a 0x8e4297805b0382)) (q (w 0x239211cc1e50542 0xec4577852f85f6 0x8e4367896103d2 0x14f22f9c2a103ca) (w 0x2bbc4724a3582e2 0x25840f483b103fa 0xa840f282390d9e 0xcc281888e95b7))) (q (q (w 0x23944138b4703f6 0xa4c14b845110da 0xf04246848f065a 0x2a244aa8a7914ea) (w 0x17cc4808adb1232 0xe544af896712c2 0x16c0f485350762 0x8e436786c303ca)) (q (w 0x8e622889708067 0x28ca2f9c6d912ed 0x1bd63d386f51022 0x51a3d3c073028d) (w 0x2bc61c58adb93c2 0x2bce12c83150695 0x2bba599c66b12b1 0x1f8c3ad4aef8762)))) (q (q (q (w 0xca411687490dca 0x259c1ac8a790666 0x15b457789610d92 0xfc44ae88b303d2) (w 0xa8401981e512ca 0x23940e0820704be 0x16c179891905f6 0xcc4b28add03ca)) (q (w 0x19bc4b2403383ca 0xa861b986c083cb 0x8e21f8c0e70291 0x1b644ba42398782) (w 0x1d6e59c81468dcb 0x1f8e47384fb11f1 0x1f2a577c36d0d81 0x23c2334b3994fa))) (q (q (w 0x2cf60d780b90182 0xe245a6ca290a81 0x208459e88650992 0x1144570805f00e2) (w 0x2a241ac89030782 0x9cc48689130526 0x244410386cf0d86 0xbfc5178a7115d2)) (q (w 0x7a417b8a7305fa 0x16c1d886770382 0x2cf6019813f0a6a 0x10dc5508a891225) (w 0xbf41e489111206 0x7a459e849914e6 0x161402d83950762 0x1e0a59ec033027e))))))) (q (q (q (q (q (q (w 0x19d44b24b4f901e 0x2d4e24c803296a3 0x25625aac07115c1 0xbdc0194b578ce6) (w 0x1f243c586f896b3 0x1cea37ccacd0e86 0x239a3acc759101e 0x25c25adc8df1512)) (q (w 0xbfc0194af795ee 0xcb41af838696bb 0x6bc0d48ab91112 0x17c03888230182) (w 0x13ec5448ae108a2 0xeb2411c2930d52 0x25ac05e8ab30062 0x17c03886f91052))) (q (q (w 0x8e457085b512aa 0xec457b82931046 0x10ec21783e5072a 0x1be636786508473) (w 0x81c5ad82690472 0xec40e081e916ba 0xcc2c285830afe 0xf242178b59167a)) (q (w 0x8e602d839516a6 0x259a411c36713fd 0x1b0c59e8ab38cea 0x26cc5aa88329573) (w 0x53c47c86f90182 0x2a8417f8ae9029a 0x10bc21d82391572 0x7a45a983c9086e)))) (q (q (q (w 0x15fc02d83950762 0x8e65ac80330b0a 0x2552419c6751231 0xd5c51d4ab98cea) (w 0x2cf411c8b509477 0xec40f48a888473 0x2bde1af86b095c3 0x2cf618f831d0cc1)) (q (w 0x14e25a9c66d1231 0x283c3db4b559426 0x2bba3dbc50f07c6 0x9cc0554a0f8d0e) (w 0x1f243b7838a8157 0xe2a3e3c5410f8e 0x19b44804aef8522 0x2d7617f820696b7))) (q (q (w 0x2d7e019805b0382 0x2d86356880d0c71 0x24625b1c4fb1465 0x12644aa4ae195c2) (w 0x10dc1e44ae195c2 0x2b6656c86bf16cb 0x2b844b34b67872a 0x16c1388b670cda)) (q (w 0xcc33d8b5916be 0x2612019c2390b0a 0xbdc5ae42398936 0x70411c8b6704e2) (w 0x9c456c423980b6 0x16c1ca81c1040e 0x2b763368adc95c3 0x2b7442c86e51255))))) (q (q (q (q (w 0x1b961d881e90cfe 0x1ae216ac2d50711 0x2b8417d86e516ca 0x1b9602d83950b0a) (w 0x24145acc67512ad 0xbec3728b5d892a 0x1b96019858515c2 0xe5437282e315b1)) (q (w 0x17ca372c58500b6 0x86a2f9c3b1092a 0x24b256cc2930b6a 0x7a442d89850be6) (w 0x161401982390dca 0xbcc55989128be7 0x161411c86e50be6 0xf9455742398066))) (q (q (w 0x12541ed83c90736 0x1ba21e4c3950762 0x27cc0cf819b0876 0x103c2b245f3872a) (w 0x26e2374c5670dcb 0x261436889f38cde 0xf6a570c2390066 0xe8c10d8b5f952a)) (q (w 0x19b44dc4b6580e6 0xf225b4c96716cf 0x86c4c9874515ea 0xa4c03985b516ca) (w 0x259c4d989ad0762 0x1d1607287a08793 0x216c1e482fb11f1 0x7a457089130936)))) (q (q (q (w 0x1b442c1857f00b6 0x8e401989850daa 0x160e33689568793 0x1b2c01986c31306) (w 0xe2a11cc2390792 0xcd41c543c99556 0x2b862868af69557 0x2bd632884090c95)) (q (w 0x12ee08484bb1695 0x1d040a44af786b2 0x2d9603985b50436 0x86a5b5c3c1093d) (w 0x2dbe2da8b6d80e6 0xf725b8c0e510cd 0x2840604b7388aa 0x2dde30186ac96eb))) (q (q (w 0x20425bcc80d0c7d 0x8cc1be4b7b8ffa 0x15542c5437d845e 0x15f43294b7d8b76) (w 0x42c4474b7f8c9e 0x2e0e3e487d89703 0x1e2a5c2c51f0d79 0x10e4317478b9706)) (q (w 0x2e1e4e783da9707 0x1fb25c4c5550b11 0x1f5431c8b8b8ffa 0x2e3e3f5863e971b) (w 0x1f525c6cb8d0ae9 0x1fc43eb4b7b96f6 0x1e1e5c587868faf 0x1c422a83df0c82)))))) (q (q (q (q (q (w 0x2e460ac83209717 0x161a5c9ca8d0901 0x199c4b24b958c02 0x1a825ccc663172f) (w 0x180c4ad4b9b8bd2 0x9ac52a4b9d92c2 0x2e7e027858a94ab 0x1aea5d0c4f1033d)) (q (w 0x11541ef4ba38caa 0x1bbe3778000974b 0x2e9e2aa85b90b15 0x2b8a5d4c07107bd) (w 0x2840cf4bab876e 0x29761b88a5c975b 0xf7252fca5f0d65 0x180c31f8baf8f0e))) (q (q (w 0x2b2c2434bb188aa 0x180c31c4bb3902a 0xa4c148882e976b 0x1dc63b98770976f) (w 0x2b825dcc3b70aed 0xaa25c9c50d1726 0x2d3c1ed4bbb8496 0x1ff43ea47d18fa2)) (q (w 0x1ff622a88188fab 0xf725a7c5550b0d 0x1c45b94bbd939e 0x1ca63b98728977f) (w 0x29a25e0ca610711 0x2f0e35f86bd0c3e 0x15a25e2c7710711 0xdb435e4bc78caa)))) (q (q (q (w 0x79a5e4ca690476 0x2aa5e5c02f04aa 0x6fc5e540ab80a6 0xaf60e182bc9797) (w 0x18c22edc5db0d15 0x175c31646318bae 0x18ae2eb862a8c5b 0x155a1e5c3950795)) (q (w 0xe5c23945578732 0xeb61c983ac88e7 0x81a1d7c393075d 0x70410442078382) (w 0x18be2eb862e8413 0x17fa2fec5d50bf9 0x6fc0f345ff8baa 0x78e0df81e283cf))) (q (q (w 0x2cfa105c1c10415 0x1a5c579468b863a 0x29560df8a5495e7 0x179a59fc5d71705) (w 0x17442f245e78ba2 0x178e2e885e28bcb 0x7da0fcc1bd03f1 0xe3c1d441f7837a)) (q (w 0xefe1c883be8753 0x184a30ac5d30c29 0x6ec0e946138ba6 0x7560dd81d483a7) (w 0x2b7a5c1c5951771 0x69c2f94adf8232 0x10a628484288be7 0x27125c5c2951715))))) (q (q (q (q (w 0x166c5d849c584da 0x279e00789e69763 0x2376c6ed0001 0x1bac00046e38dc6) (w 0x1bae3a3822c8003 0x8b23a3c7490459 0x1e3c1f1422d8e9a 0x1d363c883e28e93)) (q (w 0xf8a3c7c79507c5 0x1e641f147918f2e 0x100e3cd840287c7 0x1c9a216c79d0859) (w 0x203c2164727901e 0x100e4058402885b 0x1c2a384c7f10e11 0x1f2438e470b8f92))) (q (q (w 0x1c963b987248e3b 0x1d22375c8050dd5 0x201c3714749900a 0x1d1e40387468dc7) (w 0x1cb23a6c8070e99 0x1fdc39a472d8fee 0x1dce3fb87768e6b 0x1f923bbc7f70efd)) (q (w 0x1f9c000477f8fce 0x8b63f3822c8003 0x1c123c7c7e70f1d 0x1ef439047058f7a) (w 0x1de63de87788e43 0x1eea3cac7bd0f65 0x1ef437647978f7a 0x1e463de87908ddb)))) (q (q (q (w 0x1ce2398c7650e61 0xfb400a47398eca 0xe5e1cb801487db 0x521c9c3930029) (w 0xe5400a438d871a 0xe661cc8014872b 0x521f3c3e70029 0x238c00a43f387e6)) (q (w 0x1e6649e80148ecb 0x523cdc9310029 0x254c00a479d929e 0x1eee4a380148f67) (w 0x523dec9350029 0x250400a47c9922e 0x1f9e42280148fcb 0x523f8c9390029))) (q (q (w 0x21ac00a47f791fe 0x4e00983f4802b 0xfd2402c8b107e9 0x3c1fa40098012) (w 0xfd64658804801f 0x1a2a2abc1c50aad 0x22bc1c6468b8386 0xe660e28398871b)) (q (w 0x1e623b2c8a50ec9 0x22d43cd47999182 0x1e7646b879c8f37 0x1eea3d9c8db0f65) (w 0x22e43de47bb919e 0x1f2645687c88f7b 0x1f9a3f2c8c50fc9 0x22f43f847e79076))))))))) (q (q (q (q (q (q (q (q (w 0x1fde45487f68fe3 0x2e2a00ac8610029 0x2c4e248058b6a 0x202e00189e6900f) (w 0x2400780131295 0xd5c4fa480f934a 0x21ae58582d8908b 0xa8c1a448b1902e)) (q (w 0x1a9c34f86530d06 0x3a465c5c70bd2 0x1a8a471c5110a36 0xe1247fc5fd04b2) (w 0x19944ac491794c2 0xedc48449318cce 0x170430b864a926b 0x1af413c83769273))) (q (q (w 0x1e421bbc67f1542 0x2422283c50b0a0e 0x264a285c90d0c06 0x16ac4ac493d8746) (w 0x23fe47f869e9283 0x251e3328669120d 0x1aba4a7c4bd0a79 0xc8c1c549538c02)) (q (w 0x279e0728478938b 0x2a0a530c45107bd 0x1bdc23c4b8b898e 0x3945dcc1490def) (w 0x2c5c1ef4bcd8992 0x2f3e33f86bc962f 0x2f462ee86010c71 0x12125e9c1e9042d)))) (q (q (q (w 0x110c05f4bd58206 0x2f660f7857497af 0x13d43584bdb8c06 0x112422783e297bb) (w 0x2f8632c86a497bf 0x5222f0c5e10c6d 0x29043204be381c2 0x13dc29e4a418a82)) (q (w 0x51c169821a97cb 0x2fa6149838a97cf 0xaaa5f5c93112c5 0xaae340852308da) (w 0xad4237812f01a9 0x2f9a5f6c0f702ae 0x1c4a5f3cb090e3e 0x179a08fc11f0002))) (q (q (w 0x1bba389c7910fbe 0x51c07480dd021a 0x3740a14bef8292 0x1843774bf18206) (w 0x2fc45f78bf380ce 0x2fc627f83e297df 0x2f745faca150a79 0xb625fbc4bf09ea)) (q (w 0x7b43778bf98206 0x2fcc10e821b039e 0x13d429e4bf397f2 0x2f3a5fec4bf17f7) (w 0x12fc5f24bff8a56 0x374080814297cb 0x300e290880e9803 0x2902602c1c7059d))))) (q (q (q (q (w 0x1db43b787ef144e 0x1a0c3514c078712 0xce411687629813 0xce6338898e845b) (w 0x1c3a3b1cbeb1262 0x3d408680018002 0x51c10e8bf9003e 0x1c7c5858be70292)) (q (w 0x13045fd470f9612 0x302e208809697f7 0x2902606c1ef0aed 0x2c245f94c0f88a2) (w 0x104c3514bf39616 0x14a4291880e9823 0x1f2c3b88a928a47 0x1bb2609c5030a7e))) (q (q (w 0x156c3204c1581b2 0x11441ef855b843a 0x1dc41c54c1780e6 0x293260cc6791006) (w 0xe8c1ef4c1b898a 0x3c3d94c1d80e6 0x18da60fc9ad0012 0x308e5188c218bba)) (q (w 0x1ac2612c44f0a81 0x41c0a3436386c6 0x4345ea4c2780c2 0x30a64fc871497ab) (w 0x1ac2615c7290321 0xcd443d4c2d93f2 0x98c13286ae985f 0x98c13286b29863)))) (q (q (q (w 0xb3c15883049867 0x30de3628aa0986b 0x2b9261cc373179d 0x2f3a61dc391071e) (w 0x9d45584c3d8d8a 0x8622ebc1c10bae 0x3d261fc1bd0376 0x1142bb40018002)) (q (w 0x19c0748148808b 0x1094215857281eb 0x310e03981489883 0x3143774c458002) (w 0x84c0e78149028e 0x11602180448427 0x227a623c71f1005 0x862624c9b90a56))) (q (q (w 0x11143c94c4b80e6 0x51c08086e2989b 0x36426b4c4f984e 0x1e3c24287b101ba) (w 0x19643514c518f26 0x174c3564c53859e 0x315e1a986b098ab 0xe12623cc470cf1)) (q (w 0x316e1a68c598646 0x1ab262ec07307b9 0x317e27f853f0842 0x14fa630c0c50001) (w 0xdc1c944238846 0x319606b82ce98c7 0x1e9a543c061150d 0x7c10c4c6781fe)))))) (q (q (q (q (q (w 0x31ae333895898d3 0x24009800f0f31 0x73c033821c98db 0x5243a0821c98df) (w 0x31ce53f880098e3 0x318a63ac6170b19 0x4dc1764c63837e 0x31e61ad838898ef)) (q (w 0x2a8263dc10905b5 0x17c45184c7d8c3a 0x117405f4c7f8686 0xf042204c818146) (w 0x14a4051845d0c32 0x32163628a109907 0x2f946138c011551 0x243cc4aa981ea))) (q (q (w 0xa04144874e990f 0x186c10085889913 0x32363628c7e9917 0x4c004800f0f79) (w 0x2a641ef496f92de 0x30b43b34a998a7e 0x124c32d8586991f 0xe24505821a9923)) (q (w 0x32560f583551927 0x1b1463f8a5d0d79 0x1dc41c24c978cfe 0x326e33889629933) (w 0x1d3a54dca9b0a81 0xe2c1a9835d0662 0x323c1c24c9d8712 0x1ebc1a984d7064e)))) (q (q (q (w 0x314264fc749149a 0x524637821b0086 0x1dac38c873f028e 0x1e443d784d7193a) (w 0x1ebe03985af0e92 0x1b9a62bcc571499 0x2c2c38f879317f2 0x2c5c3e583a7073e)) (q (w 0x1b9e03985af0a82 0x327c40b871f17dd 0xa241408c5707c6 0x31be4fc8a3298af) (w 0x1aca64ec9e10291 0x297c1c44c9f93f2 0x139426e880e94bf 0x328e34186a49943))) (q (q (w 0xf7a647cc8f0711 0xefa652c71b0f12 0x298c5ec8777150e 0x1efc35587930e3e) (w 0x1504373839f0f96 0x1cc2d78a9b162e 0x862373c4f509fe 0x275416c4ca783de)) (q (w 0x32ae0748bb89953 0x1ab2656c6fd0439 0x9d411d4caf8c02 0x1954341858b0b0e) (w 0x32c635386a30be2 0x1ac2659c6830d41 0x9e45e44bf597ea 0x31fe63f8bcf1542))))) (q (q (q (q (w 0x2fbc65ac9d717f1 0x2fbe3c983e3090a 0x163265bc66b12c9 0x19b44c84cb98c36) (w 0x32f63a082189977 0x8ec55885f10d41 0xefc54b83da997f 0x313c554877d0f86)) (q (w 0x1be2554cc2701ea 0x1acc1c4860104fe 0x1c5438c89f90ed6 0x110c2b685bf1552) (w 0x140c54c844b088a 0x300407a84849553 0x19c448c4c27984e 0x1d8c1798c4f923e))) (q (q (w 0x330e1cd83da9983 0x1622662c35905b1 0x1b2430b86b90caa 0x140c3584cc78b7e) (w 0x256c66389671993 0x27e416e81e903de 0x4240a3871513aa 0x19542c34ccb86ae)) (q (w 0x331c30b80330d72 0x1f6a663c6c90b7e 0x333e16b8ccd9616 0x2c9c668c3751785) (w 0x31fc65b4cd38682 0xb5a65bc8b512be 0x1b2465b4cd59616 0x32de665888f12b2)))) (q (q (q (w 0x332e27f84f50f21 0x2fcc54382130431 0x3252109c71f1612 0x13d43c94bf38502) (w 0x2f545528c9589fe 0xd6434983a7073e 0x336640b86ae99af 0x16bc2258a9107bd)) (q (w 0x29e2548ccd706b2 0x1f3c2ae85e50492 0x1f7c5ea8213039e 0x2a446658c9507c6) (w 0x1a4c2d784ff09ea 0xd645528cd706b2 0x121465a8146839f 0x28d4622421397aa))) (q (q (w 0x289c1c28bf90292 0x20543b88b0b0e3e 0x111454e45e5902e 0x2f743598793084e) (w 0xe7c1098c950bca 0xe9e1ac85af074e 0x1e0c2f2c9f90d5d 0x1ddc30983bf15ca)) (q (w 0xd646658c950fd2 0x83c2ae477789fe 0x1e343c2870f0f9a 0x1b9c1ef84cd0802) (w 0x16bc5f987770896 0x73c0f683a703de 0x29345fd822c841f 0x8ec40a8309144e))))))) (q (q (q (q (q (q (w 0x17c4300861b0d66 0x90413f86530ca2 0x1eba184c3850712 0x289c5ee853d18ae) (w 0xc243b3876f13f2 0x2a6422184450896 0x256c2df83a7041e 0x2fcc0e781ef03da)) (q (w 0xd6433589650d9e 0x24bc2d78cb712ce 0x2564459895f12ba 0x18cc3b182bf116a) (w 0x2ee2107ccc100e6 0x108c0c9455d897a 0x1c5438c87270f86 0x143a211c109028e))) (q (q (w 0x28fc39d450f894e 0x112c0748bee8dcf 0x2fdc58b8bb9088a 0x26b40098c1e8e1f) (w 0x18641e0858c8eef 0x75465e81468f0b 0x32aa3d7c72d17aa 0x131c3a587af074a)) (q (w 0x2f3c5e18991047a 0xd641a789930d92 0x22fc4c488c1069a 0x1b9c10c423d9276) (w 0x22fc36f872b03aa 0x1b9e08681031276 0x1b3c63f8c571325 0xf7c4c884450a6e)))) (q (q (q (w 0x1e2425f84c7098a 0x3d4074871b1772 0xa2444a86e7074a 0x8f43498c930212) (w 0x262c46082bf17e6 0x8f649d88bf1312 0xe745a384ff17dd 0xf461ac83d1074a)) (q (w 0x1b9e4c5800f190d 0x1b9c30c83c11921 0x1b3c155834514b6 0x21cc5f6866d1322) (w 0x3fc08683d1179a 0x2bdc5fb8693112a 0x261c663899306b2 0x262411e85910b46))) (q (q (w 0x1efa11ec93b117e 0x2a7429f8427193e 0x84c5f78c95088a 0x84e5fb83a5073a) (w 0x1a045f683c10dcd 0x293c44a8a5b1962 0x26443678aa9068a 0x1c3c43984bd098e)) (q (w 0x262c4608213179a 0x16fc49d88bf1312 0x1b9a109c3590ec6 0xd141558a5b0f0a) (w 0x2fb433689910d9e 0x424072889510e6 0x1dac38c81470292 0xd6410982110712))))) (q (q (q (q (w 0x261c2df8cc71326 0x8f40f481ef03da 0x1cc10787630ce2 0x14ac447420f9982) (w 0xd641ab823d92ce 0x257433581ce87a3 0x2c643c18c3b1166 0xf443498109047a)) (q (w 0x14ac44a41cf8c66 0x109e1ac83571326 0x31d20e7c1cf12b1 0x259c4ad85bf091a) (w 0x27e430086b28dcf 0xc2424687670b1a 0x1b3c22184450896 0xe9c2df89651532))) (q (q (w 0x24bc4ad866b0b5e 0xafc45a895f12ba 0x7a40f581ed0dce 0x73c0f783d1037a) (w 0x1cc4ac84f10ec6 0x12ea0e7c20f1982 0xc3460d430986ae 0xe1429e8be50512)) (q (w 0x1dac3e181910712 0x1c5438c81eb0e4e 0x42421181470d26 0x109c4c9852b112a) (w 0x19c44c488bf1276 0x112c29d430d89e2 0x11dc29e43a7898a 0x2c6438a87bf0292)))) (q (q (q (w 0x11145f743d189e2 0x289c07a853f074e 0xe243b5876f0e32 0x24ec4c382130422) (w 0x7bc0f686711312 0xd645fb83d1037a 0x296a108c4f1061a 0x73a109c6cf068a)) (q (w 0x1cc660820f0422 0x83e3618a30839f 0x51a108c5b51645 0xe9e10d830d8e82) (w 0x25821e8c6c3179d 0x1902211c98d0ce2 0xf443fa89650bbe 0x305a213c34d17ce))) (q (q (w 0x1db439f8a970fde 0x109c4b344778ed6 0x256423b838906b2 0xe22213c4510526) (w 0x11dc3c684bb97ce 0x11de2288293183a 0xf443e58b8b1321 0x11dc149834d17ce)) (q (w 0xf7c23a8a828dcf 0x1c6454b8a270292 0x1c3e228876b0ede 0xe241ac86e71325) (w 0xa4c21384770e1e 0x1cc3b182110846 0x108a213c1cf1982 0x1dc425d4423839e)))))) (q (q (q (q (q (w 0xa4c29f87cb08ef 0x13c421184510977 0x33040398211084e 0x131c29e41cf839e) (w 0x5244df853e8423 0x124c32d858a8847 0x1b9e338891e884f 0x2684009800f0f75)) (q (w 0x1c9e5ef85408e1f 0xb3a3a0cca90ecd 0x12c41fa47858566 0x1ebe1cc83950386) (w 0x162c2c38275040d 0x1f3e38c8b2c8f9b 0xba22abc5d90aad 0x324a174c35918de))) (q (q (w 0x2c2c53b47df83de 0x7bc5ed87db112b 0x26b613c862c9327 0x83a51acbcf1542) (w 0x19b44ac4a3f9822 0x2aa62fe820e9523 0x622535ca6b0711 0x4fc3704ae5811e)) (q (w 0x1c940ba41cf839e 0xa7c05080be95ef 0x187c1ba86ba9647 0x2d1e09f849e965b) (w 0x297a5c5c67112a9 0x19825edc50306be 0x27141074bef8956 0x2e343ed85dd0ee2)))) (q (q (q (w 0x27160f7829317b2 0x8625c6c1091121 0x10cc3174bf38eb2 0x306e3c083be982f) (w 0xb6260fc32318c9 0x31160848c3b86ae 0x315e1eb8063077d 0xf7a632c3b107b1)) (q (w 0x310429f4c5798ae 0x4241ab81929883 0x321e02f82288327 0xb6a105c20b0451) (w 0x1d2c3768bd503ea 0x10742b94c918e9e 0xf5a620cc410842 0x14fa64fc391071e))) (q (q (w 0x8e42c44cab8a02 0x1aa465ac5870473 0x10dc2488b04996f 0x33c239449180b2) (w 0x13bc1f484ea819f 0x13be513880089d7 0x25a65ec4530a7d 0x9605f80c1004a)) (q (w 0xdfa660c0990181 0x1a7a1bdc37b046e 0x1fbc31b437f8bd2 0x336e40a86b299af) (w 0x2e7a5d8c3b71761 0x284c2404b9f809a 0x16141044a138a7a 0x26f22c2c05b04ea))))) (q (q (q (q (w 0x1c040434cdd939a 0x18141da85728e03 0x338630186b299bf 0x18fc671cb290a81) (w 0x339e33488dc99cb 0x1592507c601141d 0x23ca674c5ed03ba 0xcc2c44ceb8b62)) (q (w 0x2b2c66d4ced8b0e 0x14fa66dc9bd0c06 0xdd435e4cef89fa 0x33ce2aa856499e3) (w 0x33d62dd85550ac5 0x279a67bc4430c9d 0x155467649e78746 0x10a42164cf98b76))) (q (q (w 0x10a64e686090766 0x18da216c3e509d1 0x1bc5d8480d901a 0x33ee4e684829763) (w 0x1aba67ec78307b9 0x1bc5b94cff96f6 0x34061d1847896e7 0x120a681c1bd05ad)) (q (w 0x1bc4124d058222 0xe44221846507b2 0x15543304d07871e 0x2534336892e9a13) (w 0x343633a892e9a17 0x2532687c0731799 0x21a45278d118cda 0x24dc4978073179a)))) (q (q (q (w 0x210c47084950cf6 0x343447e82fd05f6 0x344e25784b9071e 0x24da37bc6f70285) (w 0x19d447e4d15892a 0x238468cc2fb1a2f 0x347607181429a37 0x347e0a3807311c1)) (q (w 0x31144454d2185f6 0x50c072886902b6 0x1c7c5858111125e 0x24cc1c88d050f5a) (w 0x34961ab83889a47 0x121e28689f1090d 0x349e07284c908f1 0x238237ac4fb0de9))) (q (q (w 0x16fc2e5893f181a 0x16441eb8451128a 0x1f5c3c4838f0722 0x56c422888a9a53) (w 0x2c2c18982fd0692 0x1a8c34f82590f5a 0x222a695c4b9095e 0x2adc08c895119e2)) (q (w 0xc4c11d8d2b0906 0xe4434f86a304b2 0x12d425c8943115e 0x348c4218d0b095e) (w 0x12d648a8d131266 0x33e2678cd17125d 0x2cc4359893b0c02 0x336c3c48815127e)))))))) (q (q (q (q (q (q (q (w 0x13ec1ac87a91596 0x25144a88451156e 0x19b44a686cf0d86 0xe4424d8937096a) (w 0x348c421892f1266 0x2eca25ac9151a26 0x2ece08c8ae10a1a 0x1eaa689c3911a09)) (q (w 0x21ac3d647ab89f6 0x34ae30f86be9a47 0x34b635f827b033d 0x19e2697c667125d) (w 0x11942a94d318b62 0x34bc4a44d338da6 0xe444fd44b5896a 0x34de33f86c09a6b))) (q (q (w 0x22bc3628d2b197d 0x1ae269cc67f1286 0x13ec4f84d3b8c2e 0x34f61c889f1956e) (w 0x13f408c8c2b0f59 0x6ac0b14c2b9a6a 0xe442434d358362 0x31cc1ed44878232)) (q (w 0x4c004838c9a7f 0xe442db83da9a83 0x95c0f14d43871e 0x30361c88c0c9a8b) (w 0x350c639cc730cf1 0x1afa6a1c0730b6e 0x14b435f4d478a3e 0x27346824d498c3a)))) (q (q (q (w 0x19fc5214d4b8ff2 0x32fc1ba8d389a9b 0x34e633f8943115e 0xbec4218d0f11c1) (w 0x21a433a88fd05fa 0x7840e74d4f871e 0x210c16788e11a7a 0xd1417e80fb05f6)) (q (w 0x19c449d4d3d86b2 0x3ec16781e11aa3 0xe346a78d17068a 0x353e6978949125e) (w 0x1b4433f83751709 0x35561a28d169aa7 0x344a189c31302ce 0x125449981111a46))) (q (q (w 0x25441ac849b1086 0x355e18984e3146e 0x210c08880e50ded 0xe3c24a849b1266) (w 0xc7c35184bd0def 0xc4c6ab886902ce 0x24bc6a789370da2 0x34bc4a484b5122a)) (q (w 0xc7e3688a428627 0xe3c1c8806f1619 0x150413f8bd6961b 0x1e243b887c50712) (w 0xa7c65f4bd78f1a 0x110c22880bf128a 0x23826a7c943115e 0xf646abc07305f6))))) (q (q (q (q (w 0x20940518bd71a9e 0xd641c78391161a 0x23842ce89c4961b 0x188c4a2893f05f6) (w 0x14b435c8d390c02 0x210a4e2cb0d12a2 0x244e28b0d85fa 0x12f4272817d02f2)) (q (w 0xc7c49b8943149e 0x59c32c831d0cf6 0xc4c345831d02d2 0x34bc4a484b5122a) (w 0x157c0e7417d871a 0x19ec24a86a1126e 0x23f416782fb11c2 0x32c330847b1a1a))) (q (q (w 0x210a065c0d101a6 0x32e06580d18932 0x24dc1078abb12a1 0xe4425e84df0826) (w 0x24ec338892e8627 0xc4c35285f5063b 0x1b0c29686bc8627 0xd641ab89511116)) (q (w 0xbf4678455f869a 0x21ac0888843138b 0x13a43514abb8f5a 0x2aec55b89510d86) (w 0x24dc615888b02ae 0x4c2af81510722 0x21a2189c9430626 0x24bc25e84e30dee)))) (q (q (q (w 0x24cc18986d10d46 0x1d1449740cb8196 0xc4e1c8849b1086 0x21a40ab84871115) (w 0x24ca189c3590626 0x342189c313092a 0x205c39481910212 0x140c24386b11266)) (q (w 0x34649b89511116 0x19d45e68d5711f9 0x24cc24c892f1086 0x55c43489f1071e) (w 0xd64189893701a2 0x19fc4a881510722 0x17246a840cb8196 0x1da450f8d2681a3))) (q (q (w 0x132457b87a28627 0x355443480e51a4e 0xe3c24a8937125e 0x21a20a8c32302a2) (w 0x19d447e83450e8a 0x544499892f0722 0x5f406589c51086 0x34bc4a484b5122a)) (q (w 0x5462d18c0c8197 0x342a0bec7410709 0xa441c440cb8196 0x12d63b389ba890f) (w 0x204c2afc3590d5d 0x2b2c68246f78fae 0x24bc2dd8d509377 0xe3c1c88b1e93e3)))))) (q (q (q (q (q (w 0x35442e289451a2a 0x30343ec8a7f0b22 0x24fc068859111c2 0x34648a892f13e2) (w 0x1cc2d187d102a1 0x346447084991086 0x2454497838f0722 0x15542d3893a93e3)) (q (w 0x7fc2da88e09577 0x251455dcabb0b16 0x2aea57bc3c70d9e 0x296c1d64abb878e) (w 0x21a41018563158e 0x2f345d385550bd2 0x23842d780731276 0x22bc55d89451a32))) (q (q (w 0xf1c001838f1286 0x210c24a8937125e 0x2aee6858af70932 0x159257bc5550639) (w 0x71c4a68b1f8bd2 0x1e3458482190cda 0x210c6a8807307b6 0xe3c1c88499125e)) (q (w 0x159a5ebc58b03d2 0x25345568c0d875a 0x2c2410c866d038e 0x210c3c68d5100e6) (w 0x114424c8c9f125e 0x125449b8bd7128a 0x162c0f481ff11c2 0x24fc1e38abb15ee)))) (q (q (q (w 0x32c00180d113e2 0x346300858c8197 0xf6c4f8c9cf1a09 0x210c2da80731577) (w 0xe4417d82fd11c2 0x2c2c6624af7871e 0x1c7c0888d2097af 0x24cc1c88d050f5a)) (q (w 0x24540658cf1161a 0x2c3616485648197 0x34d4092c125033d 0x1bc0a34c2b8016) (w 0x1ae44d686bc993f 0x2a260f78a889a2b 0x34663d68b0b1089 0x2542690c1ef0589))) (q (q (w 0x2adc54686c916c6 0x2a361c886c912a2 0x32c5b1c6671291 0x34d61e184928197) (w 0x19e2065c0cb125d 0x3c6a04d398ff2 0x32ce2f48cb29a83 0x193a6a0c9431a81)) (q (w 0x96c2ff4d4f84d6 0x35562aa85669aa3 0x355e2df8151127d 0x210c6acc1111989) (w 0x9642ff4d5b85fe 0x19541258b489abb 0x2ac465986a10476 0x1714324865304de))))) (q (q (q (q (w 0x250c4578d070bd2 0x2bdc4a249438da2 0x342c338893b1286 0x1ea43c4867511fa) (w 0x24cc49788431a0a 0x34bc4a484950936 0x33c249dc9150722 0x18fa4a1c91515ee)) (q (w 0x33e43008af78526 0x298c3f98151127e 0x2c4c18e878314fe 0x210c48a83910b6a) (w 0x24ec49b84510932 0x250c499892f1a36 0xc7607f82d882a3 0x33c2499ca170d65))) (q (q (w 0x30a49fc8e105f6 0x35044a1c463011e 0x270c5e1852d0a4a 0x209457d82a70452) (w 0x222c02f806f10d2 0x31140a380d701c6 0xd346ad89510286 0x23f436c82d903d2)) (q (w 0x32c457839105f6 0x4440a88945151a 0x34a43d6871f1616 0x27144218d130f52) (w 0x347c48a893b126e 0x344c08887ad0e3e 0x32e4e28843122a 0x344236cc3451489)))) (q (q (q (w 0x34f41d6488b868a 0x2e6c32a86590ac6 0x19b44a685e90426 0x19d447e81cf1116) (w 0x2f344348151128a 0x24541c780cb125e 0x210c039893b126e 0xd145cd488b938a)) (q (w 0x73c68889c38cfe 0x21a40658151128a 0x24ec49b838f179a 0x345c4e2884300e6) (w 0x32e497888b12a2 0x5444a286cf1a15 0x1f446ab40cb8196 0xe4403980cb0b22))) (q (q (w 0x5444a28915071e 0x2d8c49f89c51086 0x194c219864a8197 0x1f463628c7e82a3) (w 0x14fa065c0cb125d 0x1884325486989e2 0x245627e853c9117 0x158a49bc1e90435)) (q (w 0x24ee32d85671a8a 0xbb249fc32d0709 0x1b4c52249c594a2 0x17a4362869e951b) (w 0x1b1c4fb4afb8cfe 0x2d8e3008aea93ef 0x7e263ec51b18f9 0x9540f14c7f8e6a))))))) (q (q (q (q (q (q (w 0x32c1788d1699e3 0xdcc1764d07925e 0x341c6a188429a17 0x344e19783849a23) (w 0x3c00480130f35 0x27402e4d1792be 0x23c0c0405d878e 0x9bc3174d1b89c2)) (q (w 0x100425383e29a3f 0x34be01b81e29a53 0x19542b2856304a6 0x1b3c2f48a450d3e) (w 0x337e2cd8cde9a7b 0x350611d8ac71945 0x2400780130fcd 0x1b1c5c2485390a6))) (q (q (w 0x167c2d889969a87 0x355e52e8aea9a8b 0x27546adc11105b1 0x964188823a9abf) (w 0x1c3a6b0c6a30d3e 0x15a2387c9a10012 0x10fc31649a18bf2 0x13ec2404d6384f6)) (q (w 0x359e33888b29acb 0x4643af8acb0901 0x22ca4fac9f51ad3 0x359c45f4d6b8cda) (w 0x23566b588d49acf 0x22ca54dc4511535 0x35b64688d6b8cce 0x42c5c94d6f85e6)))) (q (q (q (w 0x35c627884809727 0x50a5c4c2011711 0x16dc4514d73988e 0x1b603681489aeb) (w 0x33ca6bbc75914ed 0x230c0ec8d798bd2 0x16442d5859f117e 0xd3428b8bce8b57)) (q (w 0x6f453b8d0311b2 0x35f624d8d6c9af7 0x16ae2d885ab1199 0x6f453b89d51a71) (w 0x234446688d90b62 0x22ac36886d30d8e 0x44445b4d399ade 0x35ee0de8d7b05b6))) (q (q (w 0x16ae33c85ab1ae9 0x34e46bd89d50ff2 0x35bc4558d7d1072 0x137c0f083ac9aeb) (w 0x29142f485650ac6 0x230c46688bf0aaa 0x228c2d185b50b5e 0x234469c859105f6)) (q (w 0x35e445f4d399aea 0x16d42d788c3119a 0x228c69c82c90b46 0x35d4468859105f6) (w 0x217c58a88b2917f 0x29dc46c867f063e 0x1cec3a189d50e3a 0x22fc0dd81bd0432))))) (q (q (q (q (w 0x35f441c82fb1146 0x35d44688d6f1156 0x20e417d88a300e6 0x22fe6ba88d11afa) (w 0x15d446c834d16c5 0x27545318a771a06 0x168c03982190e76 0x20e40dd81bd1186)) (q (w 0x22ac17d88a305fa 0x241d64b159ade 0x84c30c82ab0ac6 0x394466885f0bd2) (w 0x1c7461f81490b6a 0x231c3ae875f0dfa 0x22fc45d8cf90aaa 0x2d2242fc0731166))) (q (q (w 0x18945e48b6383ba 0x217c53b88d90a56 0x33e403983091102 0x6f445b81cf0aaa) (w 0xbf441c88c70372 0x22fc45d82fb1146 0x6e658a8d6f1156 0xb6c3af871d0f4d)) (q (w 0xbf441c81b90222 0x228c6b788ab037a 0x1bf462541b985f6 0x6f408882db0eba) (w 0x164417d88a30376 0x6ee6b788ab0372 0x6ee0dd82fd1071 0x180c1a68aeb11b1)))) (q (q (q (w 0x298c2ba8d030c02 0x1cec46188cd13aa 0x73c61f85bb0b8a 0x6f424c883900e6) (w 0x22fc45d8d6f1156 0x6e42c882fb1146 0xc120dcc1bb116e 0x185c57541bb841a)) (q (w 0x16ae2d588d09073 0x1720dcc1b91ad9 0x1b3c466405d80f2 0x15d433c860311a2) (w 0x1d744ea87d70ff2 0x359a3ebc1bd14ee 0x205c357860119f2 0x1f5c53b88c31616))) (q (q (w 0x234436188d906b2 0x35bc45581bd1ad6 0x1f5e0dc88bf1176 0xa4c1c487111a05) (w 0x1b3c46682fb1146 0x29dc4ea87f90b56 0x22ac1ac81b9037a 0x23420dec8d91ade)) (q (w 0x1b1436188cd0b62 0x6e60dc87d7037a 0x124a0dec40f0759 0x23522d5c6c10cae) (w 0x114431f41b98372 0x217e0fd8cb88faf 0x2c12440c0ff0925 0x22ae2c488a38872)))))) (q (q (q (q (w 0x185c65b48b7944a 0x105c12d85fc9177 0x230e2628c24917f 0x6e60dc8675114d) (w 0x22ca453c4e30d45 0x1bd46b241b98372 0xa6e14d8b748deb 0x135a459c35f0709)) (q (w 0xadc5c848c787f6 0x22ee2df88ba919b 0x192c32984330c61 0x235601b83ac91a3) (w 0x194a46cc5f10d4d 0x210a58ac5ef08be 0x105c6a848439a0e 0x20e63628838882f))) (q (q (w 0x270a022c5930089 0x4d402e49c38d8a 0x30960d98d1a80bb 0x217a61fc5d11a51) (w 0x19fc51f485f8b82 0x201e1f78806947f 0x1c4a60ec5af1839 0x142421447138ba2)) (q (w 0x20c00180848853 0xab411782ae8107 0xab62cb8bd8810b 0x34f2157c6c3147d) (w 0x13ec66d45978b8a 0x10a62238428947f 0x336e20684110309 0x340e25f84c507c5)))) (q (q (q (w 0x30560dc80e11829 0x2a9a36cc4e30db1 0x22fc0c44aa780e6 0x341e3638aa0917f) (w 0x62400281a702d1 0x61e5e581e7030e 0x79e34084dd149d 0x34125e5c40f0d4d)) (q (w 0xedc0a289eb93d6 0x235268dc11100e6 0x34e62b28d29881a 0xb5a4f6c9ed0285) (w 0xedc2b94d3d8616 0x354608881448ae7 0x1982636c98b18d9 0xd0c3534d678cfe))) (q (w 0x4142404d6b8be2 0x35be1db84829adb 0x18526bac46d0925 0x1c340794d7984ce) (w 0x79c1b90dbe 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1703885830509216145507382959587332),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(18,515044718053547161499015979150),(25,1121523314164293729),(34,13208413748962577801223),(46,8523364128893101547655),(54,1261030437329993745),(61,9150274186628532469809),(65,92369178460297),(66,131953274978448),(77,9961593105315117785094),(85,113260906021007),(90,194072325898302),(101,1491011),(103,119861130453143),(104,1044962120431878255),(121,163423802254450952530827460612),(122,1261054627659587589),(142,118476722705714804257079302),(143,1744450650320982405170890815881220),(146,67102393472023290648313991),(168,9445818463007429746864),(175,9224371956933029240979),(190,34088887443478),(195,310374907631947240924395466014091417723028),(201,10551960978765486694414),(220,35),(221,136351656902697),(222,15906414724),(231,8412530502476195242009),(233,10773348923201055662084),(234,10773348927599370608644),(241,810742502202318980),(242,16912121909),(243,1153060607526084765),(251,10847144907794660253702),(252,10847144912193109417990),(259,819750800968704134),(260,1035923583082487942),(261,574473698510493251341944684678),(263,1148557009912430780),(264,1585335794821480533),(265,9335174030109158318237),(278,2515281252579394438835855339831324),(284,75264413966151874183225470),(286,1004420922860011550),(333,62870599741582824055120008),(336,9408965508355497320607),(341,1139531116677685405),(342,13208364209366676987945),(343,1148557009912176828),(350,837769598330101906),(354,391851654179504150),(362,279253416688271382),(372,69825297047600),(373,572010484359217183),(388,247718872306884616),(390,163279154626568),(393,11843246591219194896409),(398,170434436251703),(399,9335178538108174377117),(412,136354743648341),(433,1720444882952609823),(434,1396185707164590121),(443,77380661434346623051677854),(445,139650796011678),(446,139650795937950),(447,9445872513900143747292),(451,3579091732649252192304),(454,80273342496835),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(467,31433842382079911780335624),(468,11953940565911115702276),(470,13691822212),(471,15302434948),(479,12027736550504854511622),(484,270242367599198228),(485,126457663250566),(488,1148557009912316094),(497,15053020595190753755202),(499,923326993851793540),(502,932334193106534532),(504,1261037034399662085),(505,986377388634980484),(506,119860593524899),(513,126034501605920164077404172),(517,176480139534374),(523,138554573168781),(524,628940642055360348704992313486),(529,3579091732646768836616),(531,70126220933327874010955926),(532,1860056472676393039),(534,1008927827197288604),(564,810733700538114069),(569,119861130453138),(571,130870057143775310284791816),(578,14647012050793696116740),(579,175926021529617),(584,14966907031),(600,1139534965237235890),(602,226503422304287),(605,2292169806060729590862042806558728),(629,138553499295900),(631,3088737),(643,122407650373614628820762655),(645,8855473082259450224692),(647,105785658223679725256687646),(657,9150589481488032718968),(663,136901345050664),(683,15436906723),(685,61150491679154695724429164440912732168),(686,8153843723933021536264),(687,210015244632119),(697,1612349146718330967),(705,15033409632),(706,131404995559591),(715,76473745654667421699965096),(725,77077802650529023699435670),(747,1139542110049312935),(749,1144052860663316666),(752,111225344864159682825683021),(753,13429788193594314358828),(754,227057674862654),(755,13429788191944442740780),(761,579423947990079194407487381654),(766,1080994217999302828),(767,1135039063399170220),(777,13503521126143398363182),(778,13503584176538181550126),(789,1144046262788341934),(790,1080995317645164718),(791,1144046262788145326),(792,1144045712428351662),(837,100067639189659),(841,2287643984011888607240),(876,77380587593330983592960157),(879,14351864145614343290884),(880,14362542177),(881,14499438098204019703812),(882,8560320698774472663204),(883,125356540076086),(884,1044961022799618212),(885,14352044302795457003554),(886,14942159955973048942596),(887,15089733908562725355524),(888,7748447747163028619411),(889,1878051627853185044),(890,572010484828921878),(891,197370860912695),(892,76473745654672370307825840),(893,1067457028019355804),(894,3481897),(896,2150158270771006118234128973406212),(898,3318029),(900,3481873),(901,3514641),(903,1080983771162443888),(904,2629943),(905,307042076661112988414421516332),(908,3449113),(910,3514649),(911,3547417),(912,3318043),(913,3416349),(914,3547421),(915,1010265461698437987236408148034),(916,3547423),(918,3252517),(920,3350821),(922,3252519),(924,3350823),(926,125356405981269),(927,3449129),(928,176475777458198),(930,3210116313280386670617),(931,14499618255385133416482),(932,14352044320389790793794),(933,14610298719827390726178),(934,14499618272979467206722),(935,14905446625006743552034),(936,15089914065743839068194),(938,2531609),(939,3547445),(940,2548009),(941,180871340670984),(944,154487222747158),(945,2031844),(946,756685010740740136),(952,3547457),(953,3252549),(955,1144034165945630846),(956,3318085),(959,3285359),(962,846779546430898324),(963,3023177),(964,3481929),(965,2941257),(967,14794766178158820032578),(968,14942340130748496445506),(969,14610298737421724516418),(970,3318109),(971,3318111),(972,1026900988382969956),(973,80273342496852),(974,1134987379439861884),(976,391851654179397652),(978,2810177),(979,153934379556886),(981,12987079838376353505309),(983,626461136084909589234153734276),(985,1143994578694602878),(987,2555846082063747991168796903096350),(989,1080944183911415920),(990,963850593599782998),(995,436899746759016496),(996,819735405523927094),(998,70126220951332925597876358),(999,18858098736),(1000,631425893486019173392600809631),(1002,3449191),(1003,13577312605488242499632),(1007,31435871618512959398289416),(1009,9371909852130196578344),(1010,1035908187637710950),(1011,684627416702812184),(1015,3481969),(1016,1008886589873487968),(1019,810728206269186100),(1021,3449209),(1022,684626315781480472),(1026,508966136084504593),(1027,557135889458790364289495687303),(1028,3121473),(1029,38884340957047103400135936313234882695),(1030,14130714927699797540944),(1031,1117012568181407864),(1041,69824827285535),(1049,12214255669),(1052,1148557009375518910),(1057,548888),(1058,170430141227039),(1065,981897982155882520),(1071,1085494517078286505),(1076,193529012559952),(1077,238048428613654),(1088,999917328870719511),(1093,77380144848956864486310063),(1094,711649014467035166),(1098,238052790689830),(1105,131406002446470),(1107,9445872513899069669533),(1109,70126220951341722831732870),(1112,210560637919254),(1113,175930383761439),(1115,574474002033391384641664237702),(1117,1148554810352263394),(1119,594282856124500891624589729940),(1121,1585329197751640141),(1123,105181121517887267174752284),(1125,5192923329040936262423041348542620),(1126,75564874335441879613825181),(1128,633902075796053850299794063534),(1130,13691822245),(1132,9445872508950931800237),(1137,9408893443614701092999),(1144,92368640614409),(1151,77380587633869427754893516),(1162,1585320401323089951),(1163,25300549692),(1170,4169401048307872243732),(1176,1867897),(1177,4685968444013859700798),(1178,1035926876180766772),(1179,10921224649951651635208),(1180,77380661380311127124476073),(1181,70126147096801536703266948),(1182,1144039658134085701),(1183,175926021627933),(1184,125352446599252),(1185,72845344589573134576918664),(1187,15302295673),(1189,1116972980930379896),(1191,193528878342238),(1193,210022760964158),(1207,981902380337037398),(1225,4685981958661636284457),(1232,8449626711987856973988),(1236,138550545711189),(1238,1080995317645164735),(1245,1932092073595822105),(1246,188023401332823),(1247,2892057),(1248,3579091739243838603272),(1249,9408979020804116619421),(1250,11806740463773598007344),(1251,3468379737509561810952),(1252,3579060201952221798408),(1253,12618009843414641926169),(1254,3383639),(1255,2810185),(1256,1544791853705510950),(1257,3800452665381587591190),(1258,3383607),(1259,2547993),(1260,154485544902678),(1261,279253415144636436),(1262,3136225745947647483926),(1263,7564052382712138514580),(1264,2629913),(1265,1261055728110739476),(1266,1720444884228038718),(1267,12544240884268098887705),(1268,544759509646406076895413289100),(1269,1265559328744988697),(1270,423386195406536724),(1271,423386195406536721),(1272,1481732110858772505),(1273,139654889193525),(1274,423386197889835039),(1275,1148557009039925468),(1276,3383679),(1277,1540278906014588959),(1278,572008835561537558),(1279,572004985593061407),(1280,1148557009912430812),(1281,71334740735372763992096820),(1282,8744567407048492089396),(1283,1067421288924741716),(1284,28413151353713249686683668),(1285,2629929),(1286,9445881522748665929948),(1287,1148539963320819823),(1288,1153061709319733436),(1289,436900847076171798),(1290,3137889),(1291,210562987049040),(1292,99516070953000),(1293,111225640025578959729721392),(1294,2941271),(1295,3416405),(1296,154487894016080),(1297,153933305774085),(1298,8560329705973257527465),(1299,3514721),(1300,2892097),(1301,176478126587984),(1302,4169419057209629024276),(1303,84120693014568),(1304,1153061709319864508),(1305,210015244501047),(1306,77380661434356521609445582),(1307,1148557008301686972),(1308,9334908288592877338778),(1309,30239791300639),(1310,67101249760377172994998414),(1311,4685981958111478079550),(1312,61151627840759840220177423281523654704),(1313,9445872513899069612189),(1314,9445872508951536042172),(1315,1153060608666992819),(1316,20871364656),(1317,226505905651792),(1318,2150158270771006118241827568320546),(1319,9445872513898734067869),(1320,21476401200),(1321,689132662241525788),(1322,1053947328648847525),(1323,3416373),(1324,9445872508950931939516),(1325,9445872508949925167261),(1326,9408893424920318804130),(1327,572017632124321840),(1328,12101573076292473487368),(1329,3383655),(1330,77380587593335931865440464),(1331,9335052421375286984858),(1332,1148555905367113890),(1333,572019281995743280),(1334,20871364668),(1335,96723511387634440917876796),(1336,136894835228696),(1337,136892821962776),(1338,69822679744550),(1339,170432825581606),(1340,69823015346214),(1341,1126024165750956215),(1342,238045945298952),(1343,3514697),(1344,1017933926403367090),(1345,193521630584924),(1346,15302295637),(1347,1261038134985170951),(1348,38387195238940657773371433),(1349,3449175),(1350,9335137994716412084412),(1351,210562785665094),(1352,15301845092),(1353,175930383663135),(1354,2695465),(1355,3449161),(1356,3837359668177857445896),(1357,4169432588352093732872),(1358,3837359668177857462280),(1359,175930383720496),(1360,1153061709319880926),(1361,3449143),(1362,572008833883758630),(1363,83572547723273),(1364,631425893781194103469796458668),(1365,175930249445405),(1366,9335097462319832735908),(1367,623994323983129723818510745796),(1368,9335106447525834768546),(1369,17046683701),(1370,227052842434582),(1371,1540300898059345990),(1372,14362001461),(1373,31435281358738545006813192),(1374,16912678936),(1375,15033630807),(1376,10201342039),(1377,125354526810136),(1378,8744567407048491966516),(1379,9335106447525364908189),(1380,106397278614312723568787504),(1381,3514711),(1382,10920981453922841731110),(1383,10200981528),(1384,193521630584926),(1385,10201571352),(1386,23689936956),(1387,436900847075967036),(1388,1333127614860410888),(1389,176473294159880),(1390,1474685),(1391,1396163716931960863),(1392,210015244443679),(1393,3210048754887929675798),(1394,66498484090639526938181777),(1395,175929444253737),(1396,100067437764742),(1397,1153061709319880894),(1398,67102393593621030745907350),(1399,175925887311889),(1400,270242367599198216),(1401,138004615635100),(1402,9445818464106941358256),(1403,13577312605488242360361),(1404,6715317457704702353462),(1405,1148557009375502556),(1406,31435023104310517017395208),(1407,6715326459403781218327),(1408,1017933926738911410),(1409,1026919676791791668),(1410,117661570228358),(1411,103912372101158),(1412,3547433),(1413,3547447),(1414,8707908163813707849909),(1415,70730683680981960566825122),(1416,12101573072442370629640),(1417,12101573072442370629657),(1418,77380587593332632860598448),(1419,3837359667078345818120),(1420,227057674412070),(1421,1044961022798503973),(1422,139650057355349),(1423,9335137996365948010660),(1424,12101532525202183102489),(1425,72845455265533977341075596),(1426,98967321485352),(1427,8633927506343123763357),(1428,3023201),(1429,4169419077553211744326),(1430,9445881521099398045855),(1431,138553766936661),(1432,12101573074642400837702),(1433,15301845076),(1434,1157562001888608368),(1435,1932101420115869764),(1436,194065480187912),(1437,139653278580821),(1438,124258908332187),(1439,1144046262788087982),(1440,100067638419510),(1441,180871340654600),(1442,3579082725447514095624),(1443,15034138649),(1444,9335097462319832473764),(1445,11437260579115939127321),(1446,176478126571600),(1447,1071984270167023814),(1448,16912449589),(1449,12214837302),(1450,1544788004811014224),(1451,15301509173),(1452,15033172021),(1453,12080619572),(1454,136903627538528),(1455,1337626268631859208),(1456,38387564232380474274332720),(1457,9335097462319832539309),(1458,4169180355983011160084),(1459,139654889193557),(1460,17047715966),(1461,1040454673118060696),(1462,10920940892388331929625),(1463,10920981424784978264089),(1464,6715317451105014849557),(1465,12101573076290661195793),(1466,62870636662092569238446216),(1467,1720444884228038750),(1468,14130714927699528908848),(1469,3137895),(1470,1121523316177813670),(1471,77380144848956314797605031),(1472,711616575517696023),(1473,1612345298226176038),(1474,9445881521098324426911),(1475,1544791851490902024),(1476,8781695141208258961583),(1477,14362124374),(1478,7895918079571503816727),(1479,15200626083974682902576),(1480,75564874335441879278280861),(1481,69824827088921),(1482,1044962122311188591),(1483,16912449657),(1484,2064505),(1485,9445872513900143747260),(1486,1080990362929848404),(1487,1044962122310688903),(1488,7010483411371250794591),(1489,1153061708313157822),(1490,12101573076290526912520),(1491,1085494519158849702),(1492,12101532530699741241361),(1493,3800421126440300625942),(1494,67102393539577835217404049),(1495,1661885442473639944),(1496,38387564200843728251985937),(1497,572004986129932319),(1498,111225861386506744800010288),(1499,131951059410985),(1500,3394583752915957219336),(1501,1080961229026295973),(1502,1544791852162007048),(1503,12101573076290661326865),(1504,25300549680),(1505,77380661380303427791585442),(1506,29058646064),(1507,1130533264211607716),(1508,633902377769191254640641196191),(1509,9445872497405053149372),(1510,3579051193653321211912),(1511,1153061709319749822),(1512,13577880128860883583024),(1513,10921224649951651635236),(1514,119988322814686348131360772),(1515,238052790689814),(1516,13208364209916567019561),(1517,572017632325533727),(1518,1720444883154198590),(1519,123314603042287727034376258),(1520,1139540462862303411),(1521,1261023840260128773),(1522,1585320401255964703),(1523,1072087508416986776079123554312),(1524,175929444237353),(1525,16644866132),(1526,968373436358566035),(1527,1126024166489415858),(1528,1010197459362789713817104908354),(1529,11474343210751126437896),(1530,572010485298987070),(1531,572010485097603134),(1532,1396149973036507155),(1533,1585336894333083677),(1534,1585336894333083733),(1535,9445881522746920779935),(1536,1261054626988498963),(1537,77078171589914098054824056),(1538,846776247694557221),(1539,5132068656567198261872026637025328),(1540,1153060607593251003),(1541,887303695062114436),(1542,8560320698774405283972),(1543,7464798320405253933127126865420336),(1544,9445872513899875115196),(1545,572010484359102495),(1546,14942159953224739758086),(1547,1144046262788169902),(1548,66527433293872),(1549,15053002578593220976646),(1550,12101519022650443505689),(1551,815249400095285269),(1552,13577871053491706593360),(1553,7464560636522284730386103480942672),(1554,8301958157414907936913),(1555,983009019136208714960434618393),(1556,3137817),(1557,4564091872092536202133049573490823),(1558,227057674731582),(1559,1116978477884440637),(1560,210015244132399),(1561,1720444882952527919),(1562,74960337607122626161082516),(1563,1148557009375576286),(1564,9445881522747390484639),(1565,170427993546774),(1566,1148557009375445182),(1567,15053034108739421585474),(1568,13209454081026391023695),(1569,153934379556884),(1570,170427993546777),(1571,18858582120),(1572,9298163434072474353694),(1573,10920940888539839889433),(1574,119687567288490562035482690),(1575,15302311990),(1576,1382790497486574173689316830798016512346079236),(1577,77380587498732848476881044),(1578,210015244607582),(1579,6653437518339196800118881595719705),(1580,21476384830),(1581,21476401341),(1582,12101532530699875459097),(1583,1720568580225638479),(1584,1703885830509216145508482672541700),(1585,108312969494662),(1586,1477290084553752584),(1587,153941761663001),(1588,89464347758918367367462917),(1589,15301812324),(1590,1026940575633997924),(1591,227057674731575),(1592,31433842382078812268691464),(1593,22079807592),(1594,9408924972660920205478),(1595,7932955736241568268447),(1596,175925082054687),(1597,1396146123605008409),(1598,9445881522748665897167),(1599,14647174191377277050886),(1600,72845418376549429549342860),(1601,8892371093253319286929),(1602,1148557009375428796),(1603,8560081976655523119113),(1604,14905446625006944854050),(1605,8892375605650314944687),(1606,1148557009375109293),(1607,69825297104944),(1608,3456759802610970293228846661400988420552146948),(1609,3837202016899514548232),(1610,119688342092277903713206338),(1611,631425893486019173392735183010),(1612,29058646076),(1613,16643981413),(1614,176473294143496),(1615,153933305790481),(1616,9335169515514481582200),(1617,1139540462862303419),(1618,1265568675265019912),(1619,89464348038150891455676424),(1620,227053312335894),(1621,1585320400517718047),(1622,15680200863405396230152),(1623,210022760964190),(1624,42540427911504861461869535566367260834),(1625,9445872508951535780027),(1626,9187550532977523703934),(1627,9408961004756541432034),(1628,8892375605648435830950),(1629,138553766740053),(1630,193520556818449),(1631,5192923331761462141452026243301538),(1632,7674638256168252801039),(1633,1477288986652753928),(1634,170432825581590),(1635,9408961006405741690977),(1636,1720444883153960991),(1637,122408425186410819356295234),(1638,2941239),(1639,197366498385958),(1640,633902378027445672222330732703),(1641,42540468476324068396086329359436341405),(1642,238048428613670),(1643,15680241429891399876688),(1644,237503035326526),(1645,7564052382712339865754),(1646,227056064118871),(1647,196820165517391),(1648,14093884491596093440062),(1649,202866405638224),(1650,34156213156237184021954608),(1651,98967321780264),(1652,8892375604550803300525),(1653,1080956277666684968),(1654,9187550532977523703905),(1655,1585320400987488287),(1656,810740302977540228),(1657,1062977070912282788),(1658,1121526065091354820),(1659,9445818464107209556049),(1660,1121527164602982497),(1661,227054990180374),(1662,1855540226450571272),(1663,197370860912702),(1664,1531279404817883156),(1665,123314344747336099095494722),(1666,1540278906014588953),(1667,1148557009174143198),(1668,1126026915805282482),(1669,9408663734191356371094),(1670,548917),(1671,3579051193654126551065),(1672,8120721449),(1673,175930249560117),(1674,77380661420845722727334094),(1675,119860593524820),(1676,188572083085343),(1677,3800421122591070298132),(1678,1261037034668236822),(1679,1144046262788145329),(1680,3800421130838347161622),(1681,188570405363734),(1682,175925551824927),(1683,12544222866020157857817),(1684,14832672933),(1685,9445881516150320775343),(1686,633902377326325282232486584470),(1687,887308094182588581),(1688,25233924209),(1689,76473450434700800018350225),(1690,8191322758109539254407),(1691,1148557009174118590),(1692,8707908163813708112069),(1693,9445881521099398504670),(1694,1396149423549374502),(1695,1697914238821498888),(1696,626468995135826796303411855517),(1697,9408979025751650582687),(1698,131956831363177),(1699,9445881514501254660255),(1700,9445881516149314142367),(1701,1697904892972556313),(1702,9445881522747591794845),(1703,77380144857966262831538351),(1704,10330568524683177787400),(1705,9408979025201894645919),(1706,1044962122512498852),(1707,633902378470239620021729198242),(1708,1396185709312139289),(1709,1396163717401862169),(1710,1135039063399170237),(1711,1860034479021023257),(1712,633901773896631326170330546338),(1713,131957436235919),(1714,1540300898059345942),(1715,1148557008368713906),(1716,1400671166997651487),(1717,9445872508950931742893),(1718,1540282755445891091),(1719,188023401275414),(1720,188031454339094),(1721,544992731194376212),(1722,999919528229519510),(1723,163286000001062),(1724,13503584176538181550119)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751470,get4 s2751470 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751470 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b02386c23f03a9 0x14342404d7b8c4a 0x1b0c5504d7d8232 0x45408d80f29aff) (w 0x145c24940f38222 0x18fc12187129b03 0x285c5bb4d838c6e 0x2de65bc86b2942f)) (q (w 0x36161b3811905b9 0x6626c3c5050d59 0x1b1c61c4d89835a 0x23fc2fb869e9b17) (w 0x363e08581469b1b 0x364629f83fb0a79 0x1b8a36fc1b90dbd 0x6e437746e38372))) (q (q (w 0x12160dc84848ddf 0x1d3a376c1b90dd9 0x6e43a8474f8372 0x1d2e0dc874a8ea3) (w 0x1d1a375c1b90dd5 0x6e408f47478372 0x29360dc8a4c823f 0x8b2644c1b91911)) (q (w 0x6e4613422d8372 0x31460dc8c50984f 0x3182000c1b90001 0x6e45ea4c618372) (w 0x6e60dc8c9097ab 0x32464aa8499108d 0x364e4b286cf12c1 0x33221c3c451070d)))) (q (q (q (w 0x1cdc0fb4cc986be 0x1e3c3d84d958dda 0x205a463c8c71b2f 0xd7c6648c999932) (w 0x2de62288b789993 0x1fc26ccc11113d9 0x25f40098009001e 0x25f637783e28fe3)) (q (w 0xe141c5834f1911 0x2f2e2068bca9b37 0x1a84353868109d1 0x367e32c869e9b3b) (w 0x21b23fec7fd10a9 0x368e0758da181c6 0x472587c1c1161d 0x42c4f6411d8dc6))) (q (q (w 0x8bc11b83489b4b 0x7fc1e3858a9b4f 0x13e4279879283ff 0x99613286129b53) (w 0x1592309c39d12f9 0xfac2b18dab91aa 0x163a1f5c5d90baa 0x13c58245d583d2)) (q (w 0x36b62dc85888bb3 0x161a6d7c1cd0439 0x2b8a6d8c58900b6 0x1d6410d4db38232) (w 0x36de0f782d69b6b 0x5125a5c1ef1695 0x28744de4db98e3e 0x36ee1d8858c943b))))) (q (q (q (q (w 0x26926dec0350759 0x34bc2b149a58cce 0x4542404d2f8aca 0x370627d82e89b7f) (w 0x2cc25e0cbc10cf1 0x22544014dc38762 0x371666a8802912b 0x33ea6e3c4951609)) (q (w 0x19c44c54dc9876e 0x1d421f5c95f07d6 0x324a4c5c3250656 0x7bc53b4dcb80e6) (w 0x29326e6c8031616 0x120a199c3290666 0x271a6e7c3bd0236 0x27e44f24dd18216))) (q (q (w 0x1f5c6eac7eb1ba7 0x3766039821c9baf 0xf2a6edcdcd0cf1 0xb041c54ddd80b6) (w 0x29b65368d5a8583 0x13ec6efc451142d 0x378e53185729bc3 0x379622884fb0a71)) (q (w 0x28ca6f3cc9d0715 0xd64458c1111162 0x2a3e5478b769bd3 0x2a3a3c3c78718b9) (w 0x19f41f54a8f876e 0x19f659c8a8287d7 0x2f5259cc0550795 0x2f543a54deb80d2)))) (q (q (q (w 0x37be08181429bdb 0x37c627f860d0d59 0x32226f9c02118c1 0x3740a24df58dda) (w 0xfae1f589a49bef 0x112c1ef83ff0a81 0xfae1f5895e87ff 0x15044afc4bd0d3d)) (q (w 0x37e61a986ae934b 0x19026fdc07307bd 0x43c3774dfd8526 0xff42f34dff820a) (w 0x18fc12186369c03 0x20045138ad08487 0xe7e1cf83d69c07 0x2932702c4c50a81))) (q (q (w 0x381e1958325050e 0x1cca704c42b0f6d 0xd341c247478e8e 0x1d1e3a381f69c17) (w 0x38361ae83530e9d 0x180c2bc4e0f9996 0x384e0f482dc9c23 0x2dda70acc6f0ff1)) (q (w 0x10845264e1793f2 0x386625e85408843 0x19e270dc11b0909 0x107c31f4917922e) (w 0x147c6c54e1d8856 0x387e3638bce9b17 0x21d44cd8d4d1339 0x1ec426a4d4d92f6)))))) (q (q (q (q (q (w 0x3dc06a44d58f1e 0x1ec61008cb88f1f 0x86410e826103f1 0x388602382189973) (w 0x7e236cc6d30db1 0x18dc4cf4e238456 0x864386821a9c4b 0x24146c589128e1b)) (q (w 0x389e47d88871222 0x2400780130fed 0x24343638a0c9c53 0x24144888913120e) (w 0xe941d9897c941b 0x38b6102858a9c57 0x872634c01918d1 0xb0a717c019003e))) (q (q (w 0x1aca718c1c90656 0x99c31d4e338c16 0x2d3a133c2830436 0x1d2a71ac5b90c2e) (w 0x1d2a141c28b0506 0x7e2145c35106b6 0xecc1db83e30e72 0x5b60b683809c6f)) (q (w 0x38ae1ce83b91c55 0x862710c0411c41 0x38842418043007a 0xbe0178cf0807b) (w 0xcde0e483370585 0x36b2678c1150905 0x15e26d6c5550c2e 0x1de43974e2183de)))) (q (q (q (w 0x21e04381729c73 0x136426f8c7d1c51 0x244c3638a0d121a 0x158a506c3eb120a) (w 0x18946834e298caa 0x38f62dc85629c77 0x243271fc11505b1 0x241c48989091b5a)) (q (w 0x390e2fb81e29c83 0x243471ec5551c79 0x39164838909140a 0x202a11dc3eb0475) (w 0xfac563480b87d6 0x2c9e1f58b26958f 0x17ca557c3eb155d 0xfac52a45f387d6))) (q (q (w 0x29761f58a5c94ab 0x2f22558c3eb1561 0xfac0044bc987d6 0x3e1f5800e8013) (w 0x238a009c3eb0025 0xfac64b48e387d6 0x1f461f587d0992f 0x32fa658c3eb1961)) (q (w 0xfac6694cbf87d6 0x35861f58d6099a7 0x35026abc3eb1aad 0xfac5874d4187d6) (w 0x91e12381d487d7 0x47642180c50239 0x236c4678dad1189 0x1fda587c1c11182))))) (q (q (q (q (w 0xd543a74e478012 0x2400987c89c93 0x39363018af69c97 0x24009800f0fc9) (w 0x109420f83d69c9f 0x4c0078e46883f 0x2400987649ca3 0x39565968bc89ca7)) (q (w 0x2ac4695c3751a55 0x39661ba823a9caf 0x210272dc2b306ed 0x355272ec8fb01d6) (w 0xcac3a74d558b7a 0xcd44314e5f864a 0x358426f88529cc3 0x341c5e786250c46))) (q (q (w 0x399630f8ab09cc7 0x1b1c33f883b1cc5 0x399e1dc84829cc7 0x1a82696c3751a59) (w 0x2ac45e48e698bee 0x1b1c33f81ab1a5a 0x2154075890c9cd7 0x20d4078883e9cdb)) (q (w 0x3ac42640f188d2 0xdd46bd4e6f920e 0x39c630086be9af7 0x399a739cd2d1791) (w 0x6a440d4e678236 0x6bc40e481b8346 0x321240dc81b10ba 0x293273ac6c51cae)))) (q (q (q (w 0x34b455843298652 0x39de0ec8d549a5b 0x39e63638ac71421 0x39ee14e82a30475) (w 0x60c04681590475 0x8ea73ecac70312 0x14c21b4c36f06d2 0x14c65e78aeb087a)) (q (w 0x2ac473d861f0c9d 0x1a7c3508407067a 0x5273fc67f0bde 0x560048013001e) (w 0x2102740c2530d4d 0x42c7134b7196e2 0x3a0e55886a29c4f 0x392a729c00f1ca5))) (q (q (w 0x132443f4e4b801e 0x37fc20e83e29d0b 0x3a429f8bfd1b22 0x184a20ec39109f6) (w 0x3a437743a5874a 0x11642a9461381ba 0x2bb411d4e878da6 0x182c31c4e8986d2)) (q (w 0x3a2e5c3847e8c17 0xdfc2e385e91c51 0x4cc096894a9c53 0x22ae455858a9d1b) (w 0x2cfc2c44e8f8b86 0x21ec07288569d23 0x3a56594863e9d27 0x3a5e43f80e510b5))))))) (q (q (q (q (q (q (w 0x21c643880e51095 0x11fa74cc10f0dd9 0x2b2c5138481083a 0x21740728836883b) (w 0x28463618a1090bb 0x2d22453c6d1114d 0xbbc4874e9b83ae 0x162274ec66705ea)) (q (w 0x27446824e9f8c36 0x3a8e38f89e29d43 0x3a1a752c51d101d 0x14944074e878a3a) (w 0x1324527887a9d4f 0xecc67e4a4f897a 0x1b4c1bf4ea98852 0x17a42e385649d57))) (q (q (w 0x3abe2fb823a9d5b 0x32da758c26b033d 0x1592759c5c30c4a 0x3ade2b38eb5837a) (w 0x2aa275cc7710fe9 0x18042c44aa9855e 0x2ab41d64ebb8d5e 0x36e66dc87ac9d7b)) (q (w 0x6f275fc34d05b1 0x6f62b38565006a 0x24aa760c81313c9 0x7d45714ec38cda) (w 0x19b44c14ec5877a 0x3b261d88d049d8f 0x15d2765c67112f1 0x219a303c60703e6)))) (q (q (q (w 0x4a433c7c901ee 0x2fe2766c4db09c2 0x3b143d683a51616 0xe22767c1111ade) (w 0x19b44884ed19d72 0x3b5633889069da7 0x3b5e484850b0ae5 0x33e467a86011841)) (q (w 0x3b6622d80949843 0x27c61d989f1083d 0x1bc14b87cf028d 0x3b6e1a082ce8f9f) (w 0x341276ec47b0941 0x350a1e6c145079a 0xa1c1c44d438cfe 0x2e562aa8b949dbf))) (q (q (w 0x3b72770c6290d81 0x8343338a2f05f6 0x399c1dc8b869dc7 0xf8c1d98aba970f) (w 0x51a55dcb870c26 0x3b8c76a4b87994a 0x147c1e88ed2994b 0xd641ab8913110e)) (q (w 0x27347644ed3869a 0x3b961d68aae9d93 0x18dc1d88b951269 0x1d743c487ef07ae) (w 0x2084699890d05b2 0x221c0d38b8700de 0x243c2e4811113fe 0x199c517883f01e2))))) (q (q (q (q (w 0x9e45634b95841a 0x244c51b83d11afe 0x135420083fb172a 0x22a427884a713e2) (w 0x19b448884bd120a 0x32c47d890f194a 0x20fc07280f11d3a 0x8343338a2f1dc6)) (q (w 0x354c44344d588ea 0x2c2c51b8ac7108a 0x12044fe87ad1226 0x44445480f109aa) (w 0x19b448884bd120a 0x199c517883f121e 0x3b8c1068e9d11f6 0x27c608889da89ab))) (q (q (w 0x13543338a2f107e 0x3b8c1068e9d11f6 0x2e1633f8b8489ab 0xd641ab8913110e) (w 0x244436884d5069a 0x241474e88fb0cda 0x13563338ee3121e 0x159420281db0759)) (q (w 0x172434f86550ac6 0x3b9e3c483dc9a67 0xe9468280631779 0x34cc2ee8b951c56) (w 0x138c0d385530886 0x329406580f101ba 0x27fc44385050a12 0x20fc08889fd09e2)))) (q (q (q (w 0x8345178e9d11f6 0x241433689110da2 0x27fe3338ee3121e 0x11e43d18b0b1ab5) (w 0x1d7c1d889ba972b 0x159c11082d916fa 0xe6c76789090aaa 0x243c65285c90196)) (q (w 0x4444fe85050a12 0x28bc74e88fb107e 0x2e54771820d0cce 0x834517883f13fe) (w 0x3b8c3338e9d11f6 0x2df449a450989aa 0xb7468281e90762 0x1e8c3cf8b0b139a))) (q (q (w 0x35bc72049bb8222 0x1a4c38a81e9139a 0x221c03787cf1b1e 0x4440d981a71042) (w 0x17c660882093ff 0x363c4f7819304fe 0x1d9c38a87290712 0x12046af88870f5a)) (q (w 0x444278851f0a8a 0x138c13c8e788327 0x19b44888bcf1a0e 0x22a407889ff0326) (w 0x15641068a2f107e 0x199c48789130d96 0x1c7456583cc8327 0x64c23c82d90ebe)))))) (q (q (q (q (q (w 0x44448785091376 0x8343338a2f107e 0x3b8c4828e9d11f6 0x241476984d5194a) (w 0x199c4878e9d11f6 0x28bc23d86e11dc6 0x2f220c9c667041a 0x372438a43cd99a2)) (q (w 0x14263118d0689ab 0x13a24ddc52d1d4d 0xfac74f49ef8952 0x27fe32a86830476) (w 0xd345cacd231add 0x137c7284bbd87a2 0x19d40c94ca589b2 0x182e143860a9983))) (q (q (w 0x1b02668c0630289 0x15d2691c19f1ac6 0x11cc684457599fe 0x13f41ab89f499ff) (w 0xedc67d8cfc93eb 0x11445aa89bc99fb 0x2bb61b68aec96ab 0x379a6e4c4850515)) (q (w 0xbb2715c06f052e 0x32741c24e4186de 0x29f653e87a2993b 0x27724fdcd1913f5) (w 0xec40684d1986ae 0x3a7614b838881a3 0x203a753c4571456 0x163a767c4d909be)))) (q (q (q (w 0xd3c7244ed3960a 0x18941ba8aea9c93 0x39e62718e789dc7 0x28c2774c35f19c1) (w 0x29742984eeb8bee 0x28c435185f709ba 0x2b1c73d888a9ddb 0x39ec0a84eef867e)) (q (w 0x171c2f48eef1966 0x3bbe2868da482a3 0x197415b8e9f0475 0x32c2778c36905da) (w 0x3582658c85f158e 0x2f3c7318e3b09b2 0x14fa731c83b0cfe 0x233a779c6371652))) (q (q (w 0x33b2756c1bf1d5a 0x126c4744caf995e 0xec41624ef5907a 0xb162c4858703d2) (w 0x3bde11d862710a5 0x3be621b842f0aa5 0x189c21e843f0831 0x3bf60388ba49df7)) (q (w 0x2c4277fc4531751 0x10f45e74b1180e2 0x2432780c67f0d76 0x3c0e48489051bc2) (w 0x18042788a1d1c41 0xedc33f86bb179e 0x3c1645187cc943b 0x18bc582827516f9))))) (q (q (q (q (w 0x3c263f787d69e0f 0x2df2785cdb90901 0x35ba786c3b103d2 0x13647294db99b72) (w 0x42c2868f0a9e1f 0x3c4e1c783a49e23 0x3c564848d1b11f5 0xdd45588eeb1791)) (q (w 0x11246284bc9979e 0x14fc4618bfd00c2 0x1c7c07481471426 0x12044e687bf0f5a) (w 0x19c44c44a1389f6 0x3bae5c8823a9313 0x203a78bc0a70475 0x132443d4f198952))) (q (q (w 0x158c72185669e37 0x3c7602b858a9c87 0x158c0f08bcb0759 0x26bc2aa85e90aca) (w 0x16442d785b5131e 0x3c8631285889e3f 0x162a791c26f1711 0x8047754e919d22)) (q (w 0x19d44854eeb85da 0x1d563aa82c29e4b 0x3c7e2d18f1f1331 0x3c8611d83eb1e41) (w 0x1a8a793c5ef0ca5 0x203c3418f2989ba 0x234c30d86190476 0x18643bb4f2b94b6)))) (q (q (q (w 0xda47754f2d8c2e 0x3cbe2a18a369dd7 0x1a9c798c5f10475 0x1a8c32a86831916) (w 0x3cce1b6823a9917 0x3cd62f8824d0c95 0x2c125bac29f16e9 0x3a1c2c68ef10266)) (q (w 0x3bc656381a70402 0x190e321861b1a81 0x6240ad8093101d 0x19d44874f378306) (w 0x3cee134864a9e73 0x355a466c8cd0475 0x3cf656383470c3e 0x3cea79fc6210c91))) (q (q (w 0x35a46c24f3b84ea 0x3c6435e4d698a1a 0x17bc6ab8a5d0c3a 0x234c51886a30be2) (w 0x33d26c2c6c50cfe 0x34e62e285551a72 0x19fc5188b2d158d 0x13743524b2d8bd2)) (q (w 0x7a40684f198d02 0x3d0617b849e81a3 0x2a2272cc36d1cb1 0x138c51b4a89876e) (w 0xd1c30d8ef09e87 0x2f2c46a4ef1958e 0x2e6c32a85630aca 0x3d162e285e90d9e)))))))) (q (q (q (q (q (q (q (w 0x3fc4438369033d 0x36e4788843f049a 0x283407886490ca6 0x15242a6854300e6) (w 0x29cc29a84e3194a 0x11ec1688f4105ee 0x22a436786330d1a 0xe6c59b87d89e23)) (q (w 0x194c2b58e210886 0x3cd412682530c02 0x4644438b2d0692 0x28741a6831115c6) (w 0x126c4828a891226 0x3c4447d830103de 0x22a448489350b46 0x165c69c8f450cea))) (q (q (w 0x2a142ac85e90b8a 0x2a1679c8b250d9e 0x2b1a592c5b919e5 0x32ba596cd570c4a) (w 0x17745b04caf8caa 0xd1c5964b618d4e 0x33ce3168aea965b 0x30c05d826d0551)) (q (w 0x3abe3418eae84db 0x1a942fb83691199 0x3bb633f8eec919b 0x3c462fa84e50d3d) (w 0x18043018cf91241 0x3d0603081469e6b 0x85410e859d03f1 0xd7439b8e0d048a)))) (q (q (q (w 0x5041c4838b0dda 0x284c3b78743021e 0x10746e080dd01d2 0x7e627d82930d1a) (w 0x3c1210ac0730845 0x102447f441d8006 0xec45d7863a8813 0x34bc5be86010bba)) (q (w 0x16ec11782011712 0x6cc060463b8aaa 0x34241d6893a9427 0x24ee2dd81c3000e) (w 0x2b1c3518eaf0d4d 0x33ce7808cf2975f 0x1a7a6e0c3110691 0x114410a44098812))) (q (q (w 0x3d1e2ee8dfc9d5f 0x2df478380590be5 0x8047204f498c4e 0x8047a48b889c83) (w 0x24ec6c68ac706d2 0x16ec2718f110d46 0x189c0998f069277 0x8041b78b8905da)) (q (w 0x3af47214f078b76 0x390a75ec007037e 0x3d2e0018f49875a 0x2c126f3c0731bcd) (w 0x18bc2c48587040a 0x11cc0028f489e9b 0xd2453d8f4d07de 0x1a8c2fb85f51b4e))))) (q (q (q (q (w 0x2d227a6c5550d3e 0x8ea740c5f71d02 0x3a0432c86831e0e 0x3d362aa85bb1e9a) (w 0x2e3a7a7ceb90705 0x10a622384290c12 0xec41e7893716f9 0x2a2c3f7847f15ee)) (q (w 0x205c40888131612 0x24de14985b51b0e 0xf425c7c2871cbd 0x289c29f84f114a2) (w 0x2bdc3fa87f30ee2 0x361e1498cf90c02 0x12f43f78f471405 0x16d423f8b550f52))) (q (q (w 0x2d56484893508a2 0x23ec3f58a631c41 0x221c300837315ee 0x13c427e8d7f07a2) (w 0x1a34484893516aa 0x2d5622889130b6a 0x11442da8d871da9 0x389a5aac91316aa)) (q (w 0x1cc78a8db905a2 0x126c41f4d879212 0x361e482868d1b0e 0xf445be88e31609) (w 0x280c6b081e90bea 0x188c3128ca516ca 0x155424d8cb7107e 0x361c33889070b76)))) (q (q (q (w 0x1a3423d8b55120a 0x237448682931152 0x19d448986c30cfe 0x2d544864d87950a) (w 0x389e6af871496ab 0x355c6c7834d11f6 0x354c312888715d6 0x3c40398e79045e)) (q (w 0x126c36188a9107e 0x42c26a8d8e9e2b 0x1cc73c8d53110e 0x126c454883f01e2) (w 0x2d544828f151212 0x19d446e89131b0e 0xd645394b55950a 0x241c67c860116f2))) (q (q (w 0x13ec14982150ce2 0x16d429a8f0308a2 0x28a46774d87921a 0x2a545304a299526) (w 0x47254ac0191c5e 0x38bc55b84810772 0x1fac1ac8b09139a 0x18043eb8b790fea)) (q (w 0x28a4338890719f2 0x23f44858d8703f2 0x3c0c22884fb0526 0x47648685b50a6a) (w 0x2ee20fcc4e3175d 0x3d3425e8c711636 0x237448682931152 0x3c1a514c5550b76)))))) (q (q (q (q (q (w 0x24ee49d81f90cb2 0x1cc77788871452 0x241c24d8301107e 0x16d4454847b0ce2) (w 0x241436886a9121a 0x28a633a88dd023a 0x9ec41085d91425 0x110c22a8b7d0c4e)) (q (w 0x18ec1008b891e46 0x20fc078807303f2 0x241c2dd849b0602 0x22a423d8a290ce2) (w 0x1b4448682930b6a 0x19d446e811d120a 0xf6c3c58ed68c77 0x36e40878105074a))) (q (q (w 0x16d447e890b00e6 0xe9649a8909121a 0x154c221878715ed 0x208407881ad09c6) (w 0x126c41f8bb1074a 0x13c42868505110e 0x142c4848935151e 0x47448286d10c76)) (q (w 0x16d41498b550852 0x2a1433a890d11ba 0xe963128b88823b 0xd6e1ad8c7f0515) (w 0x47479c463b86ae 0xcac01f835a8f0f 0xe2c1c48acd043a 0x73414987711612)))) (q (q (q (w 0x28ac1c5435b8b52 0x85423e83c88b53 0x1e2e2288293124a 0x95404883ad0ad1) (w 0x12dc23940938126 0x29ec19080d381a6 0x1dc4a544b7856e 0x29c13d8ed2926b)) (q (w 0xc46054a298152 0x2c6e2908d74959b 0x2c525aac6c718f9 0x7147564b158da6) (w 0x1f4629587d096f3 0x39fa605c68d1c89 0x16d477e4c7d8d8a 0x35d63628f3c98ff))) (q (q (w 0x396a506ca0d1221 0x188c77d4d878562 0x34660848d189c8b 0x28a272dc11b1d89) (w 0x111c7544a2984e6 0x38de1dc8e369cf3 0x32c2735c51f1cd5 0x16542b94cb18b82)) (q (w 0x398e3638e629cff 0x233271bc3911c6d 0x1cc63848cd958e 0x3ab6179811c9d53) (w 0x3582762cee31561 0x1c3a769cbcf1c76 0xabc35182b317de 0x15b45878ab10476))))) (q (q (q (q (w 0x2c3e45d86c30cfe 0x1a8c1598bef1c95 0x22b4558823b055e 0x3afa5f7c6c30cfe) (w 0x13c438a8bcf13aa 0x35460398d509d7f 0x3d144d9829316dd 0x2df42c381e90bae)) (q (w 0x273437e8d050762 0x16ec6a887150e36 0xbf442d4ed78aaa 0x24b459d8ed71ddf) (w 0x354475f8f0a9daf 0x2b0c75fc0730222 0x3bee17e86c30dce 0x2dba75fc6c31d7d))) (q (q (w 0x273437e8d051e1a 0x3bf66a887150e36 0x20ec7318ab11e5d 0x2c3c5f782931dfa) (w 0xbf43118625093e 0x16ec2aa8b63196e 0x11ec76b8efb0ab2 0x28dc1578f0e961f)) (q (w 0x188c312849f1562 0x16ec2aa8cb705fa 0x23e4452867111d6 0x47423d8ead161e) (w 0x2fbe2788d98961f 0x23e44968d1b1ddd 0x2f241bb4d1b933a 0x214c55882ae9cc7)))) (q (q (q (w 0x3b5e296852506ea 0x32fa777c67111d5 0x4fc5604efb86da 0x147c5e486e69583) (w 0x42c4448ac1123a 0x22b436180731b72 0x3bf615f892114e6 0xbf44274ebf9d7e)) (q (w 0x213476b8bc89e07 0x1b0c338883b106e 0xd34571811905fa 0x168c1db86c3143a) (w 0x25e250ecf0303de 0x2f22571c84d0936 0xd5c6d94bc98a3e 0x3bf475f8a1c9b67))) (q (q (w 0xbf441e4a1d9a36 0x237c1db87a11a37 0x2c3c7568a1d11da 0x15843534a1d823a) (w 0x17a45868b9a961f 0x27c61ac89f09d5b 0x2afa439c67110e5 0xb245924ebf827e)) (q (w 0x2ee276bc5e91e8a 0x15ac32a839b12be 0x3d142e282c90aca 0x1b3c17986e70bd2) (w 0x10bc2c346e780e6 0x392c28e86270aa6 0x7e40d386a70bea 0x22b41a281e709c6))))))) (q (q (q (q (q (q (w 0x2f442c448ad8aaa 0x1c6c0f485650fde 0x3aa40a48b65038e 0x16d403985bb0aaa) (w 0x378c3c1495f8526 0x4140878f1307b6 0x2a3c6dc86030a0a 0x247c4af8921076e)) (q (w 0x249c2da8e790ce2 0x1cc37382f31246 0x4444ec8d508dcf 0x2152373c6e706b2) (w 0x29ca48fc84f1bc2 0x2afa5e8c6e7057e 0x1ac4be4db985fa 0x2f4a77ec44d1c97))) (q (q (w 0x180440b85891612 0x159c49b81c71466 0x15542dd839b1e26 0x46c14985b50852) (w 0x24de1ac89fd022a 0x3a2c26884c31c95 0x18042c383b11412 0x46c08a893714be)) (q (w 0x15542dd835913fa 0x130e14985b50852 0x273471f803d1e25 0x1fd43f58b0b1612) (w 0x38fc7338f12807b 0x87439d89d5139a 0x71c01e8dfd07a6 0xe6c2b185670bba)))) (q (q (q (w 0x1d9a01ec2930b6a 0x21321e9c3890bca 0x134624d86711dae 0x1b9c6dc849b1585) (w 0x12f437987d2926f 0x19541cd837f0aee 0x15ac0f783b70b46 0xbf4164884f0aca)) (q (w 0x24dc2e285e91e8a 0x1b445e886e709a2 0x9c42f944d19b72 0x17d430085890b0e) (w 0x138c0fc86a716c2 0x27f441a80ff068a 0x1b441ac88430986 0x16d4428883b0aaa))) (q (q (w 0x126c41188370526 0x116c40c44c38b76 0x17742fa880510a6 0x79c0d386a70aa6) (w 0x922f9c34509c6 0x1e3463f8819035a 0xf9421780a9178a 0x16c5828ae9040e)) (q (w 0xf4c30085890b0e 0x13c4282803d0be6 0x10a441188370986 0x214442a85b50526) (w 0x16ec2aa849b16c6 0xd6416886e708f6 0x13446dc86d117a2 0xa4c5354025926e))))) (q (q (q (q (w 0x126c1ac8855109e 0x2f446dc84d1004a 0x168c4cb40258dce 0xbcc46f43d38b6a) (w 0x366468d44c3804a 0x9447484d189f6 0x3b5c47545f38986 0x394a373c0250ce2)) (q (w 0x1a9c2a985f508b6 0x1f4e1a284e303ce 0x1c545be89d51c25 0x218c3a289e30762) (w 0x13c440f81ad0fa6 0x19c44fe87cf11d6 0x17cc36883590222 0x1b9c4798823110a))) (q (q (w 0x14d477a80250986 0x130a2f9c0250be6 0x130a268c02509a2 0x17cc47683b70f42) (w 0x126c41e44c3804a 0x9426888e90986 0x2d02012c11d143a 0x19d448244c385ea)) (q (w 0x17ce33a883e89a3 0x1a8c35386831e61 0xeb42b546e7958e 0x1e864c48cc08e8b) (w 0xf42268cac109a1 0x188c6528d6117de 0x24242aa8cb71d66 0x19d44548a0d0b36)))) (q (q (q (w 0x19fc2e4868d1982 0x1cf426886d1163a 0x3c9426186711582 0x1cf617f85f289a3) (w 0x522268c02509a2 0xa74329485180de 0x15140cf49379a66 0x2e7c02c82790536)) (q (w 0x2847478b7d0b12 0xa6e0d6855503f6 0x1e862c885c90f41 0x33624c4c1111729) (w 0xb641628b0b0c02 0x241c4c489090aaa 0x44433a867106b2 0x134439e87a10986))) (q (q (w 0x9601282fb004a 0x1a7a162c7670701 0x196417644c3881a 0x1cf62898ea489a3) (w 0x18e23d0c0251e71 0x2eb474449898492 0x7a44e24a0986d2 0xbc40128edc938b)) (q (w 0x283601287a11252 0x283442b8de9136d 0x27c44db4a1d804a 0x2b060128a0d10ae) (w 0x39147958ca10c85 0x15541a2858d16c6 0xec44cc887b0b72 0x11fc4de87ab1036)))))) (q (q (q (q (q (w 0x2a2c51388f5090e 0x20540f482f90ee2 0x2a944c788171022 0x227407f86711466) (w 0x1e8446988230dea 0x2874506835905a2 0x944db898109f6 0x162c58782ce8c87)) (q (w 0x21ec32c80f9068a 0x1eac1d884bd149e 0x2a2c513847f1bca 0x7a440888150aaa) (w 0x19c45528a33131e 0x1b6c27d8a1d0f42 0x190c4d78a3f1332 0x26dc50683591302))) (q (q (w 0x186c5584643804a 0xeb422f8bcb0c92 0x1554592856303c2 0x117e2f486d30b72) (w 0xb5c324cccd0aed 0x26641db85a303de 0x263c17c845f11ea 0x234c4d78ac10ce2)) (q (w 0x26dc50683590f42 0x2832321c643004a 0x26dc321829305d2 0x3bf41ed42e9804a) (w 0x1e323d5c5b507ae 0x3c4c3d5881b978a 0xa4c08a811b08fa 0x287452482d8943b)))) (q (q (q (w 0xa4c21482e90a0a 0xd644a489a30b6a 0x944db8a0d0c86 0x190e50c8edc85d3) (w 0xba601287a105d2 0x234c6c28e651aad 0x3952506cc8d0d8a 0x27d449449bb9376)) (q (w 0x943d082e9141a 0x287628f8e7493eb 0x168c78f8ec51331 0x3bec41c4a3391a6) (w 0x28fe362867f1dc6 0xedc0f789d11379 0x234c5198a3f1332 0xba450689290d8a))) (q (q (w 0xce24e8c0250f42 0x274c4c0899908be 0x274444e811913ea 0xba4506892911a6) (w 0x2e6a4e8c0250f42 0x36cc4c7889d1cae 0x26641db81ef0ce2 0x234c4e884f11a76)) (q (w 0x283449486c50cfe 0x943d082e9135e 0x274e61d889c93a3 0x3234362867f1375) (w 0x215a4ddc8d318fa 0x26ec44e8da51432 0xba44d789d111ea 0x27ea4fac0250f42))))) (q (q (q (q (w 0x13c469d8999076e 0x23d44dd889d13ea 0x1b14506892913a2 0x19fc3d08025135e) (w 0x304451849bb85d2 0x946d2885693a3 0xce24fac7a105e2 0x29745588a310bee)) (q (w 0x27d427886bd06e2 0x85423e892493eb 0x9422882f110ae 0x215a50cc9bb0f42) (w 0x22740858a3385e2 0x9450c89811b16 0x127250cc2e90f42 0xce2524c47b0a6a))) (q (q (w 0x215c52489811cd6 0x24a408c8111113a 0x9446980ff1432 0x99a50cc2e90f42) (w 0x1bf43f78e370e26 0x1c6c1d1839d048a 0x13e42798b8718e2 0x1cc0a1892516ca)) (q (w 0xa4c2da82150f16 0x268c3468a3308a2 0x28644dd87a11292 0x227210ac0251252) (w 0x26046c586c713ea 0x1e844698929042a 0x9447a82e90cfe 0x99e0128a48842b)))) (q (q (q (w 0x19c44c78bc913a5 0x234c24087ad1616 0x1b1c10a88f51432 0x1e8417482671302) (w 0x2f2419c43a3804a 0x36ca279c6c711a6 0x14244cc83b703de 0x28dc26c84df101e)) (q (w 0xd5c3a083810646 0xe8c27884f3113a 0x286410a82671302 0x1e8401288f50526) (w 0x1e1210ac9bb05d2 0x2d240de8f21067a 0x263c4cc81d90aaa 0x33042c885a70b36))) (q (q (w 0x234c4d189bb042a 0x9617487a1004a 0x8ea10ac15b0335 0x7bc53c42678c42) (w 0xe8e0f4869285d3 0x11346fd886b0f19 0x384201ec03d1576 0x4723a0c3b703de)) (q (w 0x21823c2cabf05fa 0x398a3c5c83b01ca 0x2d3474e47a18d86 0xdd4770445788ae) (w 0x11ec24e48618a5a 0x188c65b47858f0a 0x61a435c5550b76 0x1a9c629868304ae))))))))) (q (q (q (q (q (q (q (q (w 0x138c18f834503ce 0x39443941878da2 0x126c0c38ac310e7 0x394431418781ae) (w 0x61c01249bb907a 0x24820c3c11d0f0a 0x18e44448603115a 0x2c244fc87f515c2)) (q (w 0xa4c2da821d0e76 0x24b446f892700e6 0xbcc53985dd0ac2 0xd1462986a7038e) (w 0xafc36884e30db2 0x1eae78987aa9113 0x35c44482f316e1 0x1ddc3138cb49113))) (q (q (w 0x22b60d385528eef 0xe8e31383a30b11 0x3c00987af0f99 0x1ddc1ac80730746) (w 0x3a821d1c11105a2 0xf4c3bbc1ef076e 0x2fcc16e47af9a9a 0x6b422d855293a7)) (q (w 0x27f4416889709e2 0x265c72787cf1046 0x1cc1e989d303de 0x4441d187af06b2) (w 0x138c0b585350d1a 0xc7c32b865503ce 0x3b642a943a38da2 0x20dc0d3851d0312)))) (q (q (q (w 0x1ebe42d88531046 0x221427881ad0fa5 0x1f3c41189fd103e 0xe8c47c88f306b2) (w 0x15840fc87af0222 0x71c0ee81e10bea 0x79c62986a7037e 0x1b4427186d9068a)) (q (w 0x1ebe0f78baa8747 0x27f473c85050079 0x15542dd88790b6a 0x1cc3d7887508be) (w 0x32c072811110ee 0xf61ac878b05a2 0x137c2a48f3f10a5 0x159432a837f09b2))) (q (q (w 0x3d142e28ab10592 0x6623e9c6d10bd2 0x153411d81671452 0xacc15a84d90a86) (w 0x59e36882cf18a6 0x9e413d8ba108fd 0x16240d683b1167e 0x8740f48aa716fa)) (q (w 0x11fe2dd8555042e 0x28a42c48ae90179 0x110c3fe80030056 0x2b341d68ab10c02) (w 0x2ab40b386391bfa 0x11fc0e382470ace 0xb442ac82bf08f6 0x2d8c3e988550526))))) (q (q (q (q (w 0x213a0b3c5bb0aaa 0xb6407f81670e82 0x1fbc73386ed0e5e 0x27544e68a630e7e) (w 0x21743b3876b0eda 0xa4c2da88230712 0x3bc06f87d310aa 0x26ec1ac803d106a)) (q (w 0x32c1d1878b1d2e 0x9406b888905a2 0x126c0c3811d0f0a 0x19c4571403d8f0a) (w 0x3584135865081df 0x185c2df85430a8a 0x19fc3688d3b1072 0x19fc18f887282cf))) (q (q (w 0x11ca077c53501de 0xacc26c86610026 0x2ac411d8a37055e 0x21ac65b8b630c4a) (w 0x61e33f85550b76 0x61c6a680e5109d 0x21741ab81190f5e 0x1e2c4dd8b711792)) (q (w 0x1aa429a868d08f6 0x1b44077867f063e 0x47401e82f30936 0xce401ec785004a) (w 0x476758841881df 0x154a0b6c16d0321 0x67a0c3c1a70e7a 0xda439e80a91d1a)))) (q (q (q (w 0xc145c9889d034e 0x26dc0f085f5101e 0x79c7a18c530d4e 0x7e4487822f068a) (w 0x215c74980eb09c6 0x234c3c2802501ae 0x34b2054c0ef007a 0x6ac28f8a310296)) (q (w 0x7bc3248a768297 0x52c4db82f11252 0x117c4cc85a3076e 0x23d44698a850bd2) (w 0x2a401e878501de 0xf427987848297 0x61c22d880e8323 0x6240f085f5012a))) (q (q (w 0x79c1178c530d4e 0x234c27181f9068a 0x61e2788a8e812b 0x1ac4282847d0f55) (w 0x27e454b8e6705b2 0x1d9c3b589d5139a 0xbc449483590712 0x25443d80df063f)) (q (w 0x1e1c0c889b70852 0x52c4d782930b6a 0x1e1401280d70356 0xf447a89491346) (w 0x1afa04ac0a901de 0x116430e864f04d6 0x28c47678ab10a36 0x52e2f488d315f6)))))) (q (q (q (q (q (w 0xbc449481ef1ad1 0x52c4db845f1332 0x3bc47a88d30f0a 0xf404a889d0152) (w 0x1ca40b6414b8f0e 0x5b624087ad0ee2 0x142435e8ecf1ac1 0x26640b684f11c76)) (q (w 0x21ec08c83570f5e 0x19fc1788a431252 0x2a44698785004a 0xa4c3c38095113a) (w 0xf447a814b135e 0x208c17889288297 0x2274054814b136e 0x2563c3803d012a))) (q (q (w 0xd7c1c487a50901 0x2662054c10b0a1a 0xda4720819f030e 0x52e46982b11d1a) (w 0x27540a58d591251 0x8ec10e80a70e76 0x56403985b51296 0x22740d3818302ae)) (q (w 0x71c0ee81e10152 0x3a4c2718345186a 0x234c01280d710ae 0xa4c36389b701de) (w 0x25436989af11ea 0x2a63c3803d0f0a 0x3cc7178c2d0e75 0x24a0a5c5b513fa)))) (q (q (q (w 0x1fbc3ae40938bee 0x11542ee82d91bfa 0xc407988310ad2 0x252400b81e10116) (w 0x5b62da816b057e 0x3c4c00c8b5f1c5d 0x3ce06280f308fa 0x1ea44188789177d)) (q (w 0xec402784830182 0x16d40d8854f0b1e 0x9ac07986d3135e 0x29c1018c2b04f2) (w 0x8ec0b6894b0076 0x3bc46985550126 0x5640ab815b0312 0x35c1a281b10306))) (q (q (w 0x13c42da842909c6 0x208c44e814b0a0a 0x2a4178892906b2 0xa4c3c382bf02d6) (w 0x252447a86d3135e 0x1b1c4db80251346 0xee01e8785012a 0x266472d80f30f5d)) (q (w 0x10a40a585050076 0xbc449483590b6a 0x25244d1802502d6 0x23d414986c7136e) (w 0x1e1404a86d3135e 0x2a43c382bf007a 0x24e4f289988077 0x268c2da8429063d))))) (q (q (q (q (w 0xa4c36389b71292 0x25436989af11ea 0x37c05487870f0a 0x9401e803b10f6) (w 0x208438f8c9e8077 0x1be468284650f5a 0xa7442f861b0762 0x165473689090dce)) (q (w 0x3c42718e6f0b4e 0xbd472e81111152 0xec48581930b22 0x940758abf0da2) (w 0x238c0098e46807b 0xddc2fa851b0a22 0x1a344898a031aa6 0x24da04ac2370da2))) (q (q (w 0x138c3468e6d140a 0x3c445481f90ab2 0xa6c41040a78da2 0x242441187cf110e) (w 0x2541ac80a70b36 0x3974088803d03f2 0x22a40c9859105ea 0xec23d80eb1216)) (q (w 0x3c455f84e30da2 0xec17f85f3004a 0x3ce4012c03b05f6 0xec1068642807b) (w 0x20e2012c03d004a 0x33aa01dcc8d14ba 0x344359403d8b6e 0x273427d8ab7112a)))) (q (q (q (w 0xeb204ac7f913f2 0x199c01240a7880a 0xbb41a686b2804b 0x162c2c6865d0c02) (w 0x2adc24083b101fe 0x2a627d89cd13f2 0x1b146d6821f1271 0x8ea068c5e9164a)) (q (w 0x1a8a06fcab11812 0x3bac44740ef8caa 0x258a079c6a10be2 0x2b1a079c0f30d9e) (w 0x42c1d880f30f62 0x942408ab701fe 0x19cc48040f389f6 0x5b601289590297))) (q (q (w 0x21b42718ef11915 0x27b20c3c957111e 0x3c345b24191820a 0x165a0c9c293124a) (w 0x330a0d8c5e91a72 0x362c49d421f8762 0x3af4368888f10da 0x16ec2aa891912ae)) (q (w 0x6c44af8960863f 0x258a0b6c16d004a 0x94472816d004a 0x14fa0b6c025108e) (w 0x26fc0a141b19d2a 0xe8e30d86508673 0x1cc2db8c470291 0x11fe334890088bf))))))) (q (q (q (q (q (q (w 0x117c0b644f3804a 0x19e22a1c16d19ce 0x19a441f45f38b6e 0x1926100823a8c87) (w 0x5b60b685430c85 0x150e1c28b8f0711 0x17cc67346439c1a 0x1474051819e8d63)) (q (w 0x136426f8d168e53 0x1d06135823a8e7b 0x258a3c2c0251231 0x22da3c3c02505ea) (w 0x3b9c38d478b83fa 0x214403784550f4b 0x943c389188f53 0xa3c706478782da))) (q (q (w 0x13ce27987868f57 0x28923c3c4e310d9 0xe8a3d7c399072a 0x1b4c37382a708ca) (w 0xc9c198874e8747 0xe143d5838a8f63 0x1f4e4e68d648f57 0x19fc363851f1da5)) (q (w 0x1eac1158e5e8ffb 0x190e376822b8c86 0x34c44a380d11219 0x244c4f1871d1002) (w 0x34627989f10cd2 0x3443588ea31005 0x278c27940d189e6 0x1eae6b883d08d63)))) (q (q (q (w 0xcac161823f0715 0x7dc0238d04847f 0x8fc39ac74b0e6a 0x295c106856d1346) (w 0x1c743b789cd0e2e 0xb6c6ad8355069e 0x444358871513aa 0x1cd2068c4f301a2)) (q (w 0x44466282db1356 0x1eac6ad8355069e 0x356c1a680d1047e 0x295c4ea89cd0ede) (w 0x1ac438b87150e3a 0x13cc10681110ada 0x13ce1ab8a6c81a3 0x34601280d11201))) (q (q (w 0x5b2358c2d10601 0x9448040d181a2 0x1cd6012884682db 0x195475d40d181a2) (w 0xb06160821c8f57 0x190a416c2010dcd 0x18606d80e700c2 0x9441ac66912c5)) (q (w 0x8ac74c814690bb 0x39c3b3871500c2 0x704416406181b6 0x217e0398d8e905b) (w 0x36c073810f0c85 0x18c1dc89c68c87 0x22c0ab879a8773 0x2db2439c1830312))))) (q (q (q (q (w 0x21740b6488983d2 0x22de7018d30912b 0xee2471c10f1e81 0xbd448c43b9821e) (w 0xb0249bc895004a 0x1c6c38e86fd0ede 0x1cc2da8939828e 0x1dc4321493b8526)) (q (w 0x2a6429f838f0f96 0x16d40a084fb08a2 0xe461c88ab6928f 0x18603089470fa5) (w 0x1cfc0e685af1971 0x1b8c3b589590e66 0x42c0878643063e 0x39c071856d08f6))) (q (q (w 0x25844ae892f01b6 0x24e401288e500e6 0x239414980730b6a 0x24bc030802512c2) (w 0x944b088e512ba 0x271c30d8dba80c3 0x1b9c416810b0a1a 0x255c3c3818700e6)) (q (w 0x9443688b508f6 0x32bc16f80f2830f 0x19dc4e689f90152 0x2a627d88950b7e) (w 0x322c30d832314dd 0x14f422184bd0dce 0x2a43b387bf0a7e 0x1b3c2df818709f6)))) (q (q (q (w 0x22d443688e500c2 0x38c44a80251232 0x1022030c93701a2 0x154c0fd829b0f56) (w 0x120444784f11cfa 0x2b2c40b81b31afa 0x1f3c3af8b0b104e 0x11ec2e18359198a)) (q (w 0x1b444b088b50222 0x255c3c386b1004a 0x21b4030889501ae 0x1bd401280d101c6) (w 0x327a054c0610222 0xe8c3af88270e3a 0x22d41688301198a 0x3ce43689570f0e))) (q (q (w 0x3ca0c3cf291a2d 0x9405485bf0dea 0x44406880e3112a 0x16d46fd406180c2) (w 0xe141a98c888153 0x1840b640f38716 0x57e0af801280c3 0x2bfa0e6cd7514b5)) (q (w 0x2c24160429b8222 0x11f429f42c18ee2 0xb043c687cb1626 0x1cc22882931276) (w 0x14b46bf42df8b6a 0xabc0c3431f8c46 0x22d4771831f158e 0x25820c3c6c30cfe)))))) (q (q (q (q (q (w 0x22d44ab81671276 0xd6c2f8896082cf 0x245429887cb14ba 0x3bb425e84dd12b2) (w 0x14d4596820f0d46 0xb4417a88e502ce 0x22d44ae856d08f6 0x223c08586c30cfe)) (q (w 0x344071886d030e 0x9442e806112ce 0x3d0c19184f282cf 0x94422888e863f) (w 0x272c1e7853e86b7 0x1c745658a27028e 0x255c27e835b0ebe 0x42c0b38919063e))) (q (q (w 0x259c4368187111e 0x3440718061004a 0x13bc541406190ba 0x18448040d19a62) (w 0x69473e4167804a 0x14fc5fd8c4c830f 0x8454a431f9b22 0xa4c2d4435b8b6a)) (q (w 0x46c24043a388a2 0x59e0b387348237 0xf3e1498297103d 0x10261e78bb711e5) (w 0x1bea298c36f09a1 0xbb4351869f056e 0x27405d42b789a2 0x255c24d88948b53)))) (q (q (q (w 0x74a321c167004a 0x10dc58241d3803a 0xe7e225839e8deb 0x20c237dc9d51089) (w 0x44441b473380de 0xdd46b047358232 0x19545cd47cf8cfe 0x1e963d281488fa7)) (q (w 0xf723aac7550291 0xedc690475b8eb6 0x71445d88c4905b 0xb7466682ac906f) (w 0xf446bf834d0c02 0x10f4327485d83de 0x24562888d3a912b 0x34aa49bc1ef1705))) (q (q (w 0x389c0a349398a5a 0xd6449dc11100e6 0x39ec445823a928f 0x17a432a86831d36) (w 0xd34738495f8b8e 0x165c32a8b0c937f 0x17142f4837f148a 0x275419182c49397)) (q (w 0x274e1fa8396858b 0xf4c479859b11d9 0x142628d850893db 0x7a438a8ec90b19) (w 0x27c60888693028e 0x37424facd6b01bd 0x168c3bb49fd8a1a 0x38846668db69433))))) (q (q (q (q (w 0x345a512c601069a 0x3cca514c69f0bea 0x366a49ccd491272 0x13342a04a338f62) (w 0xa041c44a498896 0x28ce5198355149f 0x293a25ac6fb0969 0xa7c11d4a4f86ba)) (q (w 0xa4c2d98c1894db 0xe141478e4894df 0x365c26b4a798716 0x2a560338be2950b) (w 0x317a1f8c06707e1 0x37fc2414aa593f2 0xcc4144838a8907 0x15ac2aa85cc8663))) (q (q (w 0xe6c2ee81c70ad2 0x1c45d48641043a 0x283c11d45cd852a 0x35ec2ee85f70c6e) (w 0xac46b34a0f8cfe 0x14f42608bde956f 0x385433c4abb8a7e 0x1ec41aa8ede957f)) (q (w 0x45470d4ac194f2 0x17442e98e24822b 0x2b863d88a78959b 0x19e23e7c7cf0d7d) (w 0x33c437144ef89de 0xf7400d80750dfe 0x210c1db8dcf07ae 0x1e4472f8a788037)))) (q (q (q (w 0x1b8e0888d1c80eb 0x1bfe07380db0ddd 0x2c82571c167109d 0x35c22f4aff876e) (w 0x2c3e3018de2961b 0x1ec258ecdff0ef5 0x14346374b21982a 0x33ec16985788a1b)) (q (w 0x2dec2b942d394c6 0x2d061ac8d5e8ae7 0x1bb25afc2931bb1 0x1d4a511cc151446) (w 0x1c5214cc2990dd6 0x156c530475399ba 0x1e2437e84510526 0xd6446f455b8fde))) (q (q (w 0x27145b74b6191f2 0x1c6c38e86fd0ede 0x12bc27349c58526 0x267c2288acc89cf) (w 0x2e0e1498638959b 0x2e3e4d1866712b9 0xbcc485867512b9 0x2d3a5c7c923171e)) (q (w 0xd7c3594b4f8c32 0x292e66e8a4a9727 0x16242c3805b040d 0x2ea675c863c9743) (w 0x25825d5ceab1261 0x25064a085b106fe 0x259a5d6c6770941 0x2efe1a6835f179e)))))))) (q (q (q (q (q (q (q (w 0x2ac41768e411bb9 0x19a448086a30562 0xd6448c81370926 0x2efc5e7888f12ce) (w 0x250448b88b5069a 0x2efc19186a2977f 0x1a041f78bad08da 0x18dc4b04bad89b2)) (q (w 0x1f3c73a85dd0c02 0x22d433489010d3e 0x250433c87ff0fde 0x6ac2a984430d02) (w 0x23923e7c4d9175a 0x1a7c2ee8dfd05f2 0x1a04587895b0c86 0x125c4aa853509b2))) (q (q (w 0x110c3ff87ef0ff2 0x2eac4b04bbf92ce 0x6ac2a987cf177e 0x13645d689410cf2) (w 0x363406f47cf8d02 0x256c4808e3b1a76 0x4644b38d6f0cd2 0x27343e7888f1046)) (q (w 0x22d41f486790ff2 0x255434084d91282 0x11fa3e7cbad092e 0x2eb43e7891905e2) (w 0x208e13c83788f9f 0x25060e181c50cc1 0x240a5d5c05b05d9 0x209a5d6c901004a)))) (q (q (q (w 0x943cd4bbf80de 0x1c00688b9178b 0x10e43274bd18022 0x163c0e0864897a7) (w 0x9468b46498aaa 0x19d43fb4bdf92de 0x2fbe2308d1697c7 0x1aca23fc66708fd)) (q (w 0x1afa5f9c4ff0c12 0x1bd63668e350dea 0x660a380190285 0xef60fa83bd1d41) (w 0x30261588e8d05d9 0x1eda608c5171c3d 0x14fc2a08e1d094e 0x1a9433f86da9833))) (q (q (w 0x16ec2c34c2b8d4e 0x16c6d64c2d8aaa 0x17044ff4c359c6a 0xfc02085768b83) (w 0x35201fc045028e 0x10623782b90262 0x1e72022c4c70f35 0x1e1448d42b98cc6)) (q (w 0x173622a85cc8aef 0x179a3c2c5130f9d 0x17822f3c7510fc2 0x16ec2b3444f889e) (w 0x1f8654b8b108bc3 0x1efa4ffccc9111d 0xbcc0a54b1199ba 0x14144de414b92b2))))) (q (q (q (q (w 0x38c26a81429877 0x311e012895689ab 0x162a626c1cf11cd 0x394263ec1c1038a) (w 0x322e2938c7f8a42 0x235a5e8c49517a1 0x159c4604ca58cde 0x32d63618cf2995f)) (q (w 0xa4c3b24ca5994a 0x19bc5e288d69973 0x126445c82fd0fee 0x1c008883b11a6) (w 0x17a4592483b801a 0x330e16c87c89983 0xf7413f8c871149 0x6fc22887d715ee))) (q (q (w 0x1fbc4008a7f0382 0x344554c878ffe 0x22d2455c1c50382 0x145c6834cc58cce) (w 0x33662de88c0999b 0x339e0e281bf0ac9 0x15a2675c3b507ad 0x149c1fa4cf18bea)) (q (w 0x1b145cd43f58a42 0x17a42b44d078cfe 0x22fa68dc1c5037e 0x139464286a50bea) (w 0x10ec21f85aa917f 0x331441d45ab833e 0x7d41dd85789077 0x18741e5849283eb)))) (q (q (q (w 0x15e635e86bf0cae 0x1ba268ec42f0795 0x360a374c1c5037e 0x16f4316841b0cc6) (w 0x2bdc31b88a50802 0x34c425387ff0fde 0x22bc11a80d1116e 0x11442ac85910c02)) (q (w 0x11c08f4d21919e 0x634062847d1a5b 0x5245b68e2f1626 0x2c2454b8389028e) (w 0x1fd43f687710e3e 0x1cc1498af70362 0x348446985c90eca 0x22bc00680070022))) (q (q (w 0x114441d85910c02 0x11dc3fa418d919e 0x11de039829315ee 0x39fc46b84cb0f6d) (w 0xc8c1ab8a631552 0xe2c1c487eb094e 0x8c43eb81b119ca 0x114431988c9115e)) (q (w 0x3400380110f32 0x1e5c28741b18d52 0xca23cbc3571c92 0xc8c55488d70996) (w 0x14fc2538797070a 0x298c5138e7f1506 0x22bc11887eb0fe6 0x1e6422886331192)))))) (q (q (q (q (q (w 0x1aa400680070022 0x32d462d820e8653 0xca431b85df11ae 0x8d40d8828f050e) (w 0x1f943cc84510c66 0x1e5e00680070022 0x14fc2538c450f6d 0x289c73f844f1506)) (q (w 0x1dbc4ea8a630fde 0x113e3cb87670eda 0xf9420d86a90bfa 0x1e643f2862d0c56) (w 0x4411885c90b86 0x22bc11a800d000e 0x11dc45286331192 0x18042c8883b08a2))) (q (q (w 0x199422788d29553 0x8c41f2841b0bfa 0x114431988c9115e 0x169c2ac86a91076) (w 0x289c434444f8ada 0x1e5c46b876f1afe 0x156422885dd0bbe 0xa3c19447978b4e)) (q (w 0x1dc453181b10c0e 0x1e5c31b87f50fd6 0x18b42d3855908a2 0x8d42b68633089e) (w 0x29fc598879a8363 0x6c41da8cdf0fb2 0x114400680070022 0x337c5bd8bf28363)))) (q (q (q (w 0x113e1ac8ec08653 0x1d4303c2fb1151 0x14fc4698401094e 0x1fec5138d311506) (w 0x205c40888150ee2 0x113c3f7863713ca 0x22941ac88c9115e 0x20ec228860308ee)) (q (w 0x3b443eb40758b36 0xa1c1948074889f 0x166c1ac8603089e 0x159437485fe80eb) (w 0xa4c40d8b128653 0x6fc2ee856888ef 0x34dc36e4797838a 0x1aac46d88698d7e))) (q (q (w 0x1aae1a684f10c02 0x22bc52683510f6d 0x2cc466c43519192 0x106c212862d190e) (w 0x19fc36088b506a2 0x13c411a863311b6 0x200453f88b7094e 0xa3c57b88a5069a)) (q (w 0x18dc20087d7050e 0x16c433c87ff0fde 0x1c5e280d108a2 0x383a1a8c00d0022) (w 0x293220dc8c9115e 0x15a41a7839b083e 0x1afc4608ce7031a 0xd4446b86dd0bbe))))) (q (q (q (q (w 0x1774200841b11b6 0x1f5c31b828f050e 0x6fc319834d0d56 0x14d446488af038a) (w 0x22dc25384f108a2 0x1fbc4008a7f01a2 0x252c2d886790ffe 0x6360068011000e)) (q (w 0x50c1a8cdeb0291 0xb3c17780d710ce 0x1e4c72f87b11152 0x3400381c30f22) (w 0x20ec46488af037e 0x2cc445a441b8646 0x18dc1cd87970f32 0x442158425083e))) (q (q (w 0x107e228800d000e 0x107c20d84c50f35 0xe241498287114a 0x1dc438f8a7f0fde) (w 0x200c40087ff094e 0x245c33c88b701a2 0x3400380110b62 0x107e65c844e8837)) (q (w 0x1d43e4842585ea 0x3400380110b36 0x22ac5de87e480eb 0x30e43e48aa90222) (w 0x236c44186c31afe 0x4423d84fb09fa 0x13c441d800d000e 0x2aa40d88cae894f)))) (q (q (q (w 0x6c630081c5037e 0x3400380110849 0x177e3388798884b 0xeb40d884250f91) (w 0x35fc51a860107ca 0x13c431988db0d86 0x1f942cd841b11a6 0x6c600680070022)) (q (w 0x1f940d8860300e9 0x44003841b11a6 0x11dc3b24075801a 0x16242c785c30762) (w 0x70400680070022 0x107a0d8c83b038a 0x1c00885910b86 0x122c4a0441f801a))) (q (q (w 0x31f459f84258cfe 0x1d40d88601083e 0x4431984a70f7a 0x234c11a800d000e) (w 0x109446d40758836 0x107c35988ab18fa 0x177a0d8c1b10c02 0xf942ee83ad0ad2)) (q (w 0x18cc300862d0c6e 0x166c11a81c5037e 0x3400380110fca 0x3164157441f916a) (w 0x1ef420f8d7f07ea 0x1f9467088db137a 0x27344fc87ef0362 0x1f2c3df87c50ee2))))))) (q (q (q (q (w 0x1c00880750a7e 0x106c4698451001a 0xbec65c838880eb 0x22a400680070022) (w 0x234c3e587711a26 0x6c603a88d70836 0x2a0a1fac7770ec9 0x1d446b81b1008a)) (q (w 0x1d600680070022 0x1d9433781cf1151 0x1c00885c30b76 0x220a0d8c83b001a) (w 0xd641af87c918ee 0x3400381c30022 0x18ea20dc34d0382 0x31c43cc804703a2))) (q (q (w 0x16d40c9892516ca 0x223407580730526 0xbd409b87f70eca 0x70c00882ed05e6) (w 0x23240e0800d000e 0x22d4462834d1076 0x2302023c075031a 0x31f41d88b2b0652)) (q (w 0xf4446b81b1098e 0x1f241ab88830a56 0x22d420d88db008e 0x44118863308f6) (w 0x7140df800d000e 0x1d40c688c5069a 0x13e46818000808f 0xd6c6ff80c5021e)))) (q (q (q (w 0x2a0c29f817105be 0x1f141c58149028e 0xa4c2ad876d0e36 0x16ec3b2879900e6) (w 0x22e44558e8f0b22 0x1c00888c5008e 0x22bc0e281c1001a 0x63441d84511192)) (q (w 0xfd43e4400180ea 0x1c00882f305f6 0x19bc41d88a9001a 0x236c65a88d70b36) (w 0x1d41a6818d1bc2 0x8d4000856d0c66 0x106c65288da808f 0x4400380470f7a))) (q (q (w 0x1d41a6818d001a 0x8d4000856d0c66 0x1d40c68607018b 0x1fd41ff8c1882e3) (w 0xa4c5f3878d0f96 0xd5c0b8876500e6 0x20ec22888c9115e 0x1ef420d80010b36)) (w 0x340088007008e 0x180ea 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,89617781760055),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,981897982155915292),(12,153933305790469),(13,56831149707677812535844767440579002384),(18,16979255381),(23,98967322140813),(25,1121523314164293729),(29,77078356138428422992339106),(30,131952670613609),(31,886449697400285797700587429895),(32,968374535534575763),(34,5387052824449413554269),(46,8523364128893101547655),(48,76473081297118850762317849),(54,1261030437329993745),(58,89617781760062),(61,9150274186628532469809),(65,92369178460297),(66,131953274978448),(67,47193029724323313617874886896212115460),(73,115461566394155387459608638),(74,933476915841682148304714448951),(77,9961593105315117785094),(83,14027366532),(84,12101573063096387575833),(85,113260906021007),(90,194072325898302),(98,89617781760053),(101,1491011),(103,119861130453143),(104,66528037576796),(105,14363025563),(111,77380587498728999716487330),(119,1153060608063275196),(120,810733705034899477),(121,14906410433264178659369),(122,1261054627659587589),(138,14647106643980540108804),(141,1540282755446136839),(142,628940642055373859503874424974),(143,212945636025492529259076435972),(146,67102393472023290648313991),(165,136904499978324),(168,633901773564567407697119690909),(175,75566055071188231870718099),(179,1139537711398584407),(182,139100301221940),(190,34088887443478),(195,626464157218677831915835392145),(198,1116982325369643071),(200,423386195406520339),(220,421967749342159459622661945971799740268548),(221,136351656902697),(222,1044961022799282325),(230,633902378470253114877692625053),(231,8412530502476195242009),(233,10773348923201055662093),(234,10773348927599370608644),(241,810742502202318980),(242,16912121909),(243,1153060607526084765),(250,13208364209916567019527),(251,10847144907794660253702),(252,77380587539285585618550941),(255,8560329705974398263431),(259,819750800968704134),(260,1035923583082487942),(261,574473698510493251341944684678),(263,1148557009912430780),(264,1585335794821480533),(265,9335174030109158318237),(266,67103463518288104782012566),(271,1477290092405784584),(277,14906410433264648798261),(278,307041168527758110209454997532),(284,75264413966151874183225470),(285,102266259734690),(286,1004420922860011550),(287,1441321209106374676),(289,13577312605488242360365),(291,10773389486384832880644),(306,13503521126143398363185),(307,8892407117650882560162),(310,594274089346039146732810502280),(321,14610330271413866733609),(325,1783483730783207455),(332,277330607474187983474303238160),(333,819741999438700567),(336,9408965508355497320607),(341,1139531116677685405),(342,13208364209366676987945),(343,1148557009912176828),(347,5192923322692636696759908521181334),(348,1134987379439861881),(350,837769598330101906),(352,130870057134768111030018056),(354,170986742202416),(361,1022571721747150195295640870967),(362,279253416688271382),(372,572013781551865897),(373,572010484359217183),(388,247718872306884616),(390,163279154626568),(393,11843246591219194896409),(398,170434436251703),(399,980554901272097694702830632989),(408,175924880678941),(409,309517049676330112222436499502),(411,11363433064927097757716),(412,194065480204308),(424,119996218070701036592619540),(429,4169401036213244305413),(433,1720444882952609823),(434,1396185707164590121),(436,860288145685758111),(443,77380661434346623051677854),(445,139650796011678),(446,139650795937950),(447,9445872513900143747292),(451,4169401061503421349936),(454,80273342496835),(456,1540300898059345987),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,124804368744580),(463,12101532542246559785030),(465,508960090515537961),(466,9408884439714383716527),(467,31433842382079911780335624),(468,11953940565911115702276),(470,13691822212),(471,15302434948),(476,51682885181447),(478,3837386685925652897799),(479,12027736550504854511622),(484,270242367599198228),(485,126457663250566),(486,77380661380303426583543967),(487,92368641335345),(488,1148557009912316094),(489,131956831232041),(497,15053020595190753755202),(499,923326993851793540),(501,1040433780048076967),(502,932334193106534532),(504,1261037035473543173),(505,986377388634980484),(513,126034501605920164077404172),(516,131952670801969),(517,176480139534374),(523,138554573168781),(524,628940642055360348704992313486),(526,591805464999363113123472277637),(528,2251609936497483573855380341899308),(529,3579091732646768836616),(531,70126220933327874010955926),(532,4685981958660562739248),(534,1008927827197288604),(551,4169459613798484131888),(555,508960090381336593),(559,66523205148692),(564,810733700538114069),(569,119861130453138),(571,4169401048309281660953),(575,1474681),(577,123625283020393905364606980),(578,1787965337157812228),(579,175926021529617),(584,14966907031),(600,1139534965237235890),(602,47832782790687),(603,75566202618110426616389815),(605,2292169806060729590862042806558728),(609,9445872513899808006341),(616,1130507972356915350),(618,3800421121490753363990),(627,1135030266232406171),(629,138553499295900),(631,23690420328),(633,391846156621307929),(643,122407650373614628820762655),(644,1148557008704381135),(645,8855473082259450224692),(646,1860056470931300383),(647,105785658223679725256687646),(657,9150589481488032718968),(663,136901345050664),(664,9261089779952412516502),(673,14906410425567597281333),(683,15436906723),(686,8153843723933021536264),(687,210015244632119),(697,1724939137402593367),(698,4685968447862754230310),(699,139102583701558),(700,5192928280801130306443336580513926),(705,15033409632),(706,131404995559591),(715,76473745654667421699965096),(724,62870046294216368882516103),(725,631416523351564853400065794198),(736,76473819441644812828483746),(742,500950148459655933253255014664146889547793),(746,1071983720075411495),(747,1139542110049312935),(748,117661570228361),(749,1144052860663316666),(751,1026900988382969941),(752,9187519006130528878756),(753,13429788193594314358828),(754,227057674862654),(755,307042076882518952194490089516),(761,25233924137),(766,1080994217999302828),(767,1135039063399170220),(773,13577375657532561621039),(777,15089819494548301324294),(778,13503584176538181550126),(789,1144046262788341934),(790,1080995317645164718),(791,1144046262788145326),(792,1144045712428351662),(801,1139537711398125655),(804,71939609694265668510605484),(830,4169401060401426366472),(837,100067639189659),(841,2287643984011888607240),(856,98967322034231),(876,9335137994716411764893),(879,1751936540138848260),(880,14362542177),(881,10330568524685056909337),(882,8560320698774472663204),(883,77380587593326032367927453),(884,127558718431395),(885,1751958533056086060),(886,1823994134176776196),(887,1842008532686258180),(888,7748447747163028619411),(889,1878051627853185044),(890,5172611207969721205679564252496006),(891,197370860912695),(892,76473745654672370307825840),(893,227054990057503),(894,3481897),(895,15089733919008555704326),(896,2150158270771006118234128973406212),(898,3318029),(900,3481873),(901,3514641),(902,6004316231099598000573751083728900),(903,1080983771162443888),(904,2629943),(905,307042076661112988414421516332),(908,3449113),(910,3514649),(911,3547417),(912,3318043),(913,3416349),(914,3547421),(915,1010265461698437987236408148034),(916,68009715161141307633746065),(918,3252517),(920,3350821),(921,1116971880478351369),(922,711652309847171095),(924,3350823),(926,1139534415615606868),(927,3449129),(928,860289795288826018),(930,8707908163812231250052),(931,262474118076930293647676858374),(932,14352044320389790793794),(933,1783483730447679532),(934,14499618272979467206722),(935,1819512527466643500),(936,1842030525603495980),(937,154488296685655),(938,2213847999418284015624),(939,3547445),(940,2548009),(941,3837283093786361249800),(944,154487222747158),(945,2031844),(946,756685010740740136),(952,3547457),(953,3252549),(956,3318085),(959,3285359),(962,77380587521267887567216724),(963,1139534415614607388),(964,3481929),(965,70126220951341721758015622),(967,63475284052849770200481939),(968,14942340130748496445506),(969,14610298737421724516418),(970,3318109),(972,1026900988382969956),(973,80273342496852),(974,1134987379439861884),(976,5172640921855136240223457207820450),(978,3837283093786361233416),(979,153934379556886),(980,4169432573504190054417),(981,115461677083684206663426110),(983,574474000446768720772995268740),(984,1819512527667970077),(985,1143994578694602878),(987,2555846082063747991168796903096350),(989,1080944183911415920),(995,436899746759016496),(996,819735405523927094),(998,70126220951332925597876358),(999,77380587521269540861190228),(1000,77078356138419626764943519),(1001,9445872508951536099516),(1002,3449191),(1003,13577312605488242499632),(1007,31435871618512959398289416),(1008,15532667470152347230225),(1009,9371909852130196578344),(1010,1035908187637710950),(1011,684627416702812184),(1015,3481969),(1016,1008926177124515936),(1019,810728206269186100),(1021,3449209),(1022,77078356093389130666623135),(1026,508966136084504593),(1027,557135889458790364289495687303),(1028,3121473),(1029,4422080338314117699579800034803847),(1030,14130714927699797540944),(1031,1117012568181407864),(1037,22079324208),(1041,1144045709810942134),(1046,463918594066292758),(1049,12214255669),(1050,16643686453),(1051,1148554810351706214),(1052,1148557009375518910),(1053,1335320),(1057,548888),(1058,170430141227039),(1064,153933305774097),(1065,981897982155882520),(1070,5172640921854877449831331848855574),(1071,1261055727171264537),(1072,1148555357825917087),(1076,77078171666487937311948990),(1077,1148554809681158351),(1080,8264843990133075779605),(1081,4462595626621038352598879068799060),(1088,999917328870719511),(1092,10921224649951651635225),(1093,77380144848956864486310063),(1094,711649014467035166),(1098,77380144848951916751347888),(1105,131406002446470),(1107,9335178538108174434461),(1109,127558852722851),(1110,77379554490089513994674333),(1112,4685896380920115945497),(1113,175930383761439),(1115,66528037576798),(1117,1148554810352263394),(1119,631425893817929943637071995028),(1121,1585329197751640141),(1123,20605184100368234344513846969725632540),(1125,5192923329040936262423041348542620),(1126,5132068668962635871980456785469597),(1128,633902075796053850299794063534),(1130,13691822245),(1132,9445872508950931800237),(1137,1261055727171215367),(1144,92368640614409),(1151,77380587633869427754893516),(1162,77380661420846272550281435),(1163,66527433310268),(1167,72544035363768625735065624),(1170,4169401048307872243732),(1176,1867897),(1177,4685968444013859700798),(1178,74959046177398833338679416),(1179,13208332683068834242601),(1180,77380661380295180246335647),(1181,391847256133017625),(1182,1144039658134085701),(1183,175926021627933),(1185,72845344589573134576918664),(1187,572004985123184665),(1189,1116972980930379896),(1191,193528878342238),(1193,210022760964158),(1199,633901773933556344464017268898),(1207,981902380337037398),(1214,262470492037476332790507159556),(1220,111225344864159680141066285),(1221,1842030525804879918),(1225,4685981958661636284457),(1232,8449626711987856973988),(1234,106394917998601267181264976),(1236,138550545711189),(1238,1080995317645164735),(1245,6198808653876867432469),(1246,188023401332823),(1247,1153061707238465599),(1248,3579091739243838603272),(1249,9408979020804116619421),(1250,84933791137981881846669337),(1251,3468379737509561810952),(1252,3579060201952221798408),(1253,77380587629366377950445736),(1254,3383639),(1255,2810185),(1256,9445881522749269713084),(1257,65894242622850078675615876),(1258,3383607),(1259,2547993),(1260,154485544902678),(1261,279253415144636436),(1262,3136225745947647483926),(1263,7564052382712138514580),(1264,2629913),(1265,1261055728110739476),(1266,1720444884228038718),(1267,12544240884268098887705),(1268,544759509646406076895413289100),(1269,1265559328744988697),(1270,131956831748201),(1271,1008928926910218396),(1272,589329584920166268654061821960),(1273,139654889193525),(1274,77380587593326032837787810),(1275,1148557009039925468),(1276,3383679),(1277,47833453879327),(1278,4685864846374794895368),(1279,711638566623150140),(1280,1148557009912430812),(1281,71334740735372763992096820),(1282,8744567407048492089396),(1283,1067421288924741716),(1284,4503148070054836992469201363058833),(1285,2629929),(1286,77078356169959117942071416),(1287,4103684246585536885046852074842916509677584464),(1288,1148557009912299708),(1289,68009751991577410062631048),(1290,3137889),(1291,4685981958111478136912),(1292,463918594066292761),(1293,111225640025578959729721392),(1294,631425893485978639896442847391),(1295,3416405),(1296,154487894016080),(1297,122414069709916001290829830),(1298,72240364846641241030844457),(1299,3514721),(1300,633901773896608808174005895252),(1301,176478126587984),(1302,4169419057209629024276),(1303,84120693014568),(1304,1153061709319864508),(1305,14906410421715883859997),(1306,77380661434356521609445582),(1307,1148557008301686972),(1308,9334908288592877338778),(1309,30239791300639),(1310,67101249760377172994998414),(1311,77078356138428422857965727),(1312,61151627840759840220177423281523654704),(1313,9445872513899069612189),(1314,9445872508951536042172),(1315,1153060608666992819),(1316,193520556679197),(1317,463924094242054224),(1318,262470492037476332793191841836),(1319,175930383654953),(1320,21476401200),(1321,689132662241525788),(1322,105015844151461),(1323,3416373),(1324,9445872508950931939516),(1325,9445872508949925167261),(1326,1148522920622260386),(1327,572017632124321840),(1328,12101573076292473487368),(1329,3383655),(1330,77380587593335931865440464),(1331,9335052421375286984858),(1332,1148555905367113890),(1333,572019281995743280),(1334,8892168410377017901201),(1335,66528037273641),(1336,136894835228696),(1337,136892821962776),(1338,69822679744550),(1339,170432825581606),(1340,14906410425567597264951),(1341,1126024165750956215),(1342,187468410421256),(1343,3514697),(1344,1017933926403367090),(1345,193521630584924),(1346,2515281262251981731506388558430236),(1347,1261038134985170951),(1348,4685936918815998140457),(1349,3449175),(1350,9335137994716412084412),(1351,572019281996005463),(1352,15301845092),(1353,175930383663135),(1354,1261030437598470149),(1355,3449161),(1356,3837359668177857445896),(1357,4169432588352093732872),(1358,3837359668177857462280),(1359,175930383720496),(1360,1153061709319880926),(1361,3449143),(1362,1860180168674123855),(1363,83572547723273),(1365,175930249445405),(1366,9335097462319832735908),(1367,76171182117838041390874820),(1368,1139514621721690274),(1369,17046683701),(1370,227052842434582),(1371,9408979012556504359093),(1372,14362001461),(1373,1010265461698437987236542169117),(1374,16912678936),(1375,572023680109625399),(1376,14906410425567597223965),(1377,125354526810136),(1378,8744567407048491966516),(1379,1139514621251829917),(1380,106397278614312723568787504),(1381,3514711),(1382,1657456611449176161),(1383,10200981528),(1384,193521630584926),(1385,10201571352),(1386,23689936956),(1387,436900847075967036),(1388,1333127614860410888),(1389,176473294159880),(1390,1474685),(1391,1396163716931960863),(1392,122113314206249756458860573),(1393,9334863232799689334808),(1394,66498484090639526938181777),(1395,175929444253737),(1396,100067437764742),(1397,1153061709319880894),(1398,77077212197062438848536726),(1399,175925887311889),(1400,270242367599198216),(1401,138004615635100),(1402,9445818464106941358256),(1403,13577312605488242360361),(1404,6715317457704702353462),(1405,1148557009375502556),(1406,31435023104310517017395208),(1407,99135754595085518851350553),(1408,1017933926738911410),(1409,1026919676791791668),(1410,117661570228358),(1411,103912372101158),(1412,3547433),(1413,3547447),(1414,81921736777753),(1415,15237582624166152822871),(1416,194070715285591),(1417,12101573072442370629657),(1418,9335137996365679403184),(1419,3837359667078345818120),(1420,227057674412070),(1421,1148538315932745878),(1422,11990775497364351410180),(1423,9335137996365948010660),(1424,262463237855234218180017823750),(1425,72845455265533977341075596),(1426,1085497268072390820),(1427,851279847053607069),(1428,3023201),(1430,633902378470208070085325897885),(1431,138553766936661),(1432,12101573074642400837702),(1433,15301845076),(1434,1157562001888608368),(1435,1932101420115869764),(1436,126457663250575),(1437,139653278580821),(1438,124258908332187),(1439,1144046262788087982),(1440,1860056470931300377),(1441,180871340654600),(1442,3579082725447514095624),(1443,15034138649),(1444,9335097462319832473764),(1445,93695551328666361425813529),(1446,176478126571600),(1447,8892375605650516467910),(1448,16912449589),(1449,12214837302),(1450,1148557009375469775),(1451,15301509173),(1452,15033172021),(1453,12080619572),(1454,136903627538528),(1455,10920981455571303825433),(1456,1144014372185038888),(1457,9335097462319832539309),(1458,4169180355983011160084),(1459,139654889193557),(1460,17047715966),(1461,1040454673118060696),(1462,10920940892388331929625),(1463,10920981424784978264089),(1464,6715317487940734992405),(1465,12101573076290661195793),(1466,72845455265533977341075592),(1467,1720444884228038750),(1468,1139536611148849264),(1470,1121523316177813670),(1471,77380144848956314797605031),(1472,711616575517696023),(1473,13577312605488510992425),(1474,9445881522747591868575),(1475,3837283092686849622024),(1476,8781695141208258961583),(1477,14362124374),(1478,7895918079571503816727),(1479,876598),(1480,75564874335441879278280861),(1481,1720444884026638367),(1482,463918594536169494),(1483,16912449657),(1484,2064505),(1485,9445872513900143747260),(1486,1080990362929848404),(1487,1044962122310688903),(1488,71939646596776408078729384),(1489,1153061708313157822),(1490,12101573076290526912520),(1491,1085494519158849702),(1492,11843318662559812943920),(1493,7342659925882862485639),(1494,139102583685172),(1495,77380587539282836839481501),(1496,38387564200843728251985937),(1497,572004986129932319),(1498,111225861386506744800010288),(1499,131951059410985),(1500,3394583752915957219336),(1501,1080961229026295973),(1503,79170474549257),(1504,66527433310256),(1505,77380661380303427791585442),(1507,1130533264211607716),(1508,633902378470199082677146239135),(1509,1153060606586691772),(1510,3579051193653321211912),(1511,1153061709319749822),(1512,139104932864163),(1513,77380144848943670346965168),(1514,14647012062339038109700),(1515,238052790689814),(1516,13208364209916567019561),(1517,572017632325533727),(1518,1720444883154198590),(1519,1139530566855147724),(1520,1139540462862303411),(1521,810728206269186133),(1522,1585320401255964703),(1523,1072087508416986776079123554312),(1524,175929444237353),(1525,16644866132),(1526,968373436358566035),(1527,8302016732800855711828),(1528,1010197459362789713817104908354),(1529,14093884491595690663998),(1530,572010485298987070),(1531,572010485097603134),(1532,1396149973036507155),(1533,1585336894333083677),(1534,1585336894333083733),(1535,9445881522746920779935),(1536,1261054626988498963),(1537,77078171589914098054824056),(1538,846776247694557221),(1539,5132068656567198261872026637025328),(1540,614075690214303885016150605944),(1541,76471790025011701868167220),(1542,8560320698774405283972),(1543,7464798320405253933127126865420336),(1544,1148557008301646014),(1545,572010484359102495),(1546,14942159953224739758086),(1547,1144046262788169902),(1549,15053002578593220976646),(1550,12101519022650443505689),(1551,815249400095285269),(1552,7464543298107294409687738402742352),(1553,7464560636522284730386103480942672),(1554,8301958157414907936913),(1555,119996218156275477900419097),(1556,3137817),(1557,76473708756679523212951740),(1558,1121527164602982598),(1559,1116978477884440637),(1560,210015244132399),(1561,1720444882952527919),(1562,1148550411634647175),(1563,1148557009375576286),(1564,9445881522747390484639),(1565,1540300898462031959),(1566,1148557009375445182),(1567,15053034108739421585474),(1568,13209454081026391023695),(1569,153934379556884),(1570,170427993546777),(1571,139103254085719),(1572,9298163434072474353694),(1573,10920940888539839889433),(1574,68916667739741308687400985),(1575,15302311990),(1576,168797668150216573936684183442075429158916),(1577,77380587498732848476881044),(1578,210015244607582),(1579,6653437518339196800118881595719705),(1582,12101532530699875459097),(1583,1720568580225638479),(1584,207993875794555024665588318212),(1585,108312969494662),(1586,1477290084553752584),(1587,153941761663001),(1588,10920940888539839766533),(1589,15301812324),(1590,1026940575633997924),(1591,227057674731575),(1592,31433842382078812268691464),(1593,22079807592),(1594,9408924972660920205478),(1595,7932955736241568268447),(1596,175925082054687),(1597,1396146123605008409),(1598,127558852591779),(1599,77077249216676667621539892),(1600,72845418376549429549342860),(1601,8892371093253319286929),(1602,1148557009375428796),(1604,1819512527466668073),(1605,9408843898519966613556),(1606,1148557009375109293),(1607,69825297104944),(1608,136894969708568),(1609,3837202016899514548232),(1610,119688342092277903713206338),(1611,77078356138423475190014114),(1612,25703202876),(1613,16643981413),(1614,279256163923689480),(1615,153933305790481),(1616,9335169515514481582200),(1617,1139540462862303419),(1619,89464348038150891455676424),(1620,227053312335894),(1621,1585320400517718047),(1622,15680200863405396230152),(1624,5192923329041010049393837890355357),(1625,9445872508951535780027),(1626,77078356174462170967818414),(1627,9408961004756541432034),(1629,138553766740053),(1630,193520556818449),(1631,633901773896662832675353378978),(1632,1139543212379906212),(1633,93698466292575813050548246),(1634,1335417),(1635,9408961006405741690977),(1636,69825498415135),(1637,122408425186410819356295234),(1638,1148557009174143191),(1639,197366498385958),(1640,1261021641035644935),(1641,5192928280800835009900675947815069),(1642,238048428613670),(1643,15680241429891399876688),(1645,7564052382712339865754),(1646,227056064118871),(1647,196820165517391),(1648,14093884491596093440062),(1649,202866405638224),(1650,34156213156237184021954608),(1652,8892375604550803300525),(1653,12101532543344930578500),(1654,9187550532977523703905),(1655,1585320400987488287),(1656,9335083949870273822884),(1657,77380661434356521609183406),(1658,1121526065091354820),(1659,9445818464107209556049),(1660,1121527164602982497),(1661,227054990180374),(1662,3837386685927330594824),(1663,75566387153120553030008978),(1664,1531279404817883156),(1665,123314344747336099095494722),(1666,1540278906014588953),(1667,1148557009375502524),(1668,1126026915805282482),(1669,9408663734191356371094),(1670,548917),(1671,3579051193654126551065),(1672,8120721449),(1674,77380661420845722727334094),(1675,119860593524820),(1676,382836208453279769),(1677,1139543212245418147),(1678,126457864577158),(1679,1144046262788145329),(1681,5172633491494854327299237135769750),(1682,175925551824927),(1683,12544222866020157857817),(1684,14832672933),(1685,9445881516150320652447),(1686,1744463033348890628116720985980932),(1687,71335183677961894102401192),(1688,25233924209),(1690,8191322758109539254407),(1693,9445881521099398504670),(1694,1396149423549374502),(1695,1697914238821498888),(1696,76473265944715673285705885),(1697,1148557008301441183),(1698,131956831363177),(1699,9445881514501254660255),(1700,9445881516149314142367),(1701,1697904892972556313),(1703,77380144857966262831538351),(1704,10330568524684251570196),(1706,1040457421158686884),(1710,1135039063399170237),(1712,77380587633858430155210914),(1713,131957436235919),(1715,1148557008368713906),(1718,1540282755445891091),(1719,188023401275414),(1721,544992731194376212),(1722,77078356138405333248000157),(1723,163286000001062),(1724,13503584176538181550119),(1727,1148557009912447198),(1728,9408852905719624155286),(1729,500916249433740747871160036878566971506754),(1731,77380661434346622716108958),(1732,68010268423848631332905102),(1733,1148557008301383839),(1736,193520556818509),(1737,1157562001754292308),(1738,252559716987521837668862312452),(1742,77380587570810235267809436),(1743,1153060608667254963),(1744,702607724915138581),(1745,85765463941141),(1747,103915929854108),(1748,119687567288493311217205314),(1749,8707908163813707972805),(1750,1148550411634647206),(1751,89464348029142593159110664),(1752,1071984270166999175),(1754,11474343214599618478088),(1755,1396172513494884393),(1758,13691822229),(1759,1540282755446136851),(1760,860291444757594268),(1761,12101960390808498249808),(1762,207262103035942),(1763,1121520016099434630),(1764,262463237929012188374643032068),(1765,3837202016899514548249),(1766,1697926885419704361),(1769,1860056472676524094),(1770,1661898089072222270),(1771,314470926191642830307269787696),(1772,10920940892388331913241),(1773,4686017987458655248425),(1774,126457663250599),(1775,572019281996030046),(1776,572019281996030039),(1779,270242368672964628),(1782,2150098843603716468584700197396484),(1783,1261038133911388179),(1784,1720444883556900943),(1785,207994783005536658841307095046),(1786,262463237744567271133242507268),(1787,10330559500991047294984),(1788,210015244632123),(1789,12101532530699741241369),(1790,13577312604388730732585),(1791,15089828501747556081668),(1792,13429788191944442781740),(1794,1585320400853270605),(1795,2292174755704676234238832788545585),(1796,2555858464788871334371309776289822),(1797,21476401212),(1798,1819524075560099884),(1803,1860056472676524126),(1804,193528878342224),(1808,108202919607636518030991401),(1809,10847144912193042309126),(1812,77380587593330983257538729),(1813,508939744919584785),(1814,8560329705973257527431),(1816,1387137825308483604),(1817,14093884491595489198127),(1818,1148550411634647238),(1820,2662693),(1822,1085497268072390852),(1825,626467786025566774630070681732),(1826,72241841050081336164081814),(1828,1819512527802261548),(1830,111225861386504545709457449),(1831,1035947774888738918),(1832,981897982156111924),(1833,981897982156013608),(1836,1148522919883980959),(1839,1819512527668027438),(1840,756690507694317608),(1844,9445872513899338105005),(1849,633902377326244210292368334998),(1851,1040457421158785193),(1856,77380587552798587014054061),(1857,77380587633858429484122274),(1858,9371648620262064889941),(1859,76473450434699699634307231),(1864,76775645027646455489609894),(1865,9150287705672744869909),(1867,9371648634557662142485),(1869,9335097462319832473769),(1871,8892375605650314879142),(1872,31435871731111196889497625),(1875,508960090515554321),(1876,3837138962656105013268),(1877,9335178533710396661980),(1878,633901773896662857967342469301),(1879,4169401061502011777044),(1881,9408961000907847622825),(1882,8560320698773935521924),(1883,1044961022799282308),(1887,15033098265),(1889,138550679609398),(1891,138553498271829),(1893,125359358738517),(1894,1013431426018943123),(1895,9335169517714511872120),(1898,125356405858356),(1901,6678523090535292575892),(1906,76171182117838041390874756),(1908,14093884491596093440031),(1909,41543060570417834259477853543242899606),(1911,125355600551976),(1913,34156213174255431157792848),(1915,4848067889464883355353859535077400),(1916,9445746396615621009568),(1919,12101532540045590077457),(1920,1153061709319626942),(1922,591805464999363113123472277638),(1924,15680241429891131383856),(1926,1121523316176773159),(1928,9445872513899338244253),(1929,32039855016569794759639046),(1931,6862963503626974257287),(1932,1139540462795194525),(1933,9150287688079015387221),(1934,8560329705973257265287),(1936,631419546256495266526410383522),(1939,77380587593332631719747760),(1942,8892407130847169839230),(1946,616563357282479176532825481270),(1947,41210530509533317509903960959219826808),(1949,9445818463007429484711),(1951,77380144848956864553672879),(1953,1148557008301424797),(1954,1139547611097505980),(1956,626467786025566779028117192836),(1957,626467786025566779028117192839),(1959,202864056565808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751470 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a400082f30f91 0x4403a818d018a 0x1aba000c00d000e 0x3c4c1eb404786c2) (w 0x3163428d1480eb 0x2f4445a866d11ad 0x342a000c001117a 0xa5c1c54171826e)) (q (w 0x4662894a831b 0x60068011000e 0x1fda0c9cef91609 0x4dc50441b18cd2) (w 0x7a42c787e48383 0x716333894a8387 0x1e6a0e8c79b092a 0x7143cd42318cda))) (q (q (w 0xb7e4298499046b 0x1e72194c52b0925 0x19dc25143d78462 0xc5c17d82bc87eb) (w 0xffc1778be287ff 0x1fbc31b86010d76 0x1a8c25e8a830f8a 0x83c36186610bba)) (q (w 0xe6409f83f5101e 0x1fc4228867f072e 0xfcc1f383ed03a2 0x4ac66143f58002) (w 0x200c2498b0b01fe 0x252c45b8d3109e2 0x41cb83950932 0x4ac1fa87e68257)))) (q (q (q (w 0xa4c3b283850646 0xfb40e887f10712 0x1e6c00083f307ce 0x31b473b81b08257) (w 0xfcc2cc85a50fca 0x41f383ed0726 0x203c17d8be28363 0x1d94095879b0362)) (q (w 0xf9c1f683890526 0xf42095c00107e6 0x1d942788eb31ac2 0x16d429f87e5097a) (w 0xe64228859b1506 0xf9c1f681d10fe2 0x1b0c33f800107e6 0x283c596813a8363))) (q (q (w 0x23fc00a84931a2a 0x132427886a31b3e 0x1144541853f097a 0x7443f883950932) (w 0x18cc1f983e707da 0x1984361876d0fde 0x19fc1cc8001072e 0x4ac3b78a270362)) (q (w 0xae400ac79b038a 0x2abc2e487648257 0x19c41c48c6d0526 0x1e6c54187cb0ee2) (w 0xfcc1f383ed0732 0x41c980450c66 0x540e887f10f3a 0xfcc1f6812b101e))))) (q (q (q (q (w 0x8d200ac00107ce 0x14ac118879d07a2 0x541a68357111a 0x1165f28726802b) (w 0x543e48ab707ad 0x560008399072e 0x543fb86750f35 0x1e6460e8764802b)) (q (w 0x18046768c2d0b86 0x2a5c77486b30fca 0x14fc3df87c313f2 0xe64281879b08a2) (w 0x22341af8001072a 0x1eba095c0150f66 0x12543f841b18b86 0xf9c1f683f30256))) (q (q (w 0x385c3f2412b8002 0x34b20d8c0010362 0x2c4c5b6814701ba 0x3d40398eaf0b6a) (w 0x2a5c0d887650526 0x1efc3e1871f1612 0x1e6c228853f0f96 0x124c24a84f10fe2)) (q (w 0xb44095818b026e 0xfb41ca83f3071a 0x11ec000839707ce 0x70a06ec0150f66) (w 0x297c58c8ce10c02 0x27e400083950732 0x4ae1ac83890ece 0x4ac2788c670925)))) (q (q (q (w 0xa4c1c4876b0e32 0xd640008397072a 0x3743e480150f66 0x62e55182d88257) (w 0x1e6c4ee82fb0fed 0xe54278849301fe 0x1ecc1ac8001072e 0x1d9406e87c9002a)) (q (w 0x170c2c341b18256 0x1acc67086010fca 0x70e00083950732 0x289c24a8ad10fe1) (w 0x1d940d881c3102a 0x3743e483590256 0x41f383ed07e6 0xb7c11a80150f66))) (q (q (w 0x41f983ed07ce 0x161c13a862e802b 0x1dfc3dc40dd8b16 0x6c65ef83d68257) (w 0x6c20e1c66d0f39 0xfcc1f383ed002a 0x12e400941b18002 0x7462aa83c10cc2)) (q (w 0x8c60a38df30291 0x8d61648af30ad1 0xae6012866d1369 0xb7e46983691811) (w 0x1cc38d82931959 0x16442dc885f135e 0x2c1400183ac871b 0x15542b38565081e)))))) (q (q (q (q (q (w 0xf5e15c8962872f 0x9fc1e480eb12c5 0x7f4197804f0452 0x59c18189b50f16) (w 0x42c09f8555121e 0x27ec4b941fd92e6 0x7f417789290762 0xc0e2da89ae83fb)) (q (w 0x26044db83db0dea 0x1c6c4e489fd0f12 0x217c1cd82e300e6 0x10e41e285670b12) (w 0x7f447a8305072e 0xec409f89730aaa 0x35e4123863883fb 0xf6c39787e90046))) (q (q (w 0x1e243f7850716da 0x271c4fe84470dfa 0x1d6c38d8293089a 0x26bc1c682bf00e6) (w 0x16e447a830710be 0x268c0fe85910b7a 0x4fc2b685591292 0x7f61d889730216)) (q (w 0x1cac39b8e2303a9 0x44408286df0dda 0x5240a38043003e 0x16d40398b6d043a) (w 0x198c42c401f8526 0x1a444048be8848f 0xc3410e4307866a 0x112c2658540861b)))) (q (q (q (w 0xf261e08b4e872f 0x8bc125825711a1 0x30c21a80b88497 0x17142f5856287cf) (w 0xa4c2da844e87db 0x114c5a68aee87e7 0xffe117862e87eb 0x51a20dc073194d)) (q (w 0x1f32021c0630086 0x16dc6ec441f9e3a 0xea61fc83a8884b 0x30b21fcc5550bc1) (w 0x1d3a11cc5550472 0x240221aca4f1996 0x101c72844a78ce2 0x312218c4a90862))) (q (q (w 0x9ec05640c587de 0x129e2538906815b 0x29741e88f0118fd 0x1b0c45485f50bee) (w 0x29cc2348ea88997 0x15ac13f81c70b46 0x369c67985c50ca6 0x10342728cf51212)) (q (w 0x3c0429084311ca2 0x1b0c17a88dd07a2 0x132e47d84cb041e 0x345414984f1070d) (w 0x33d42b585c5121a 0x343a1c3c3e5081a 0x17142b58a730736 0x16d41498ce48a0f))))) (q (q (q (q (w 0x2404283890d08a2 0x141e47d82f511ba 0x13a430085211afd 0xd3446e83870a0e) (w 0x19fc47d84cb05ea 0x14d45d689010d86 0x5ac1078323097a 0x141e24c8300870f)) (q (w 0xc105455b841a 0x10345e683ad00be 0x15ac41f85550736 0x23742e484991d36) (w 0x24046e0824d0ab6 0x280c1c382d102d6 0x2eb410786a90cee 0x1714679420b9222))) (q (q (w 0x39442068cf50ad6 0x82c1e88f010a42 0x280c5d686c31b4e 0x244410786a90cee) (w 0x18a46bf420b82d6 0x2b1c26e8e510a4e 0x83c10588651e22 0x1aa445486771406)) (q (w 0x24445d686c30cfe 0x1f142cd8cd68417 0x394443585411212 0x22a45d784bd09ba) (w 0x26b21c3c4510d86 0x13a41f784ab1a12 0x8ec18b83871ac2 0xf446bf860104f2)))) (q (q (q (w 0x28142fa85f71916 0x19fc45485dd0bd2 0x2eb429a85590d86 0x9e411d43879222) (w 0x156e1e88d7f0622 0x171428382270ca5 0x37042658cf305a2 0x139421889010d86)) (q (w 0x156c645840d19ea 0x22a4107820b04a6 0x19dc5018911175a 0x13946d383870d52) (w 0x82c129855b1916 0x19dc1c38a03041e 0x24445d686a91152 0x82c24a89048417))) (q (q (w 0x82e2538911175a 0x89e0f78ccf0559 0x2442156c4dd1ca1 0xbd447d416d82da) (w 0xe1e105891306b2 0x204438f83510315 0x7d430986af102e 0x340c2cd88fb0dee)) (q (w 0x24cc2628c9509fe 0x242c47e84510c06 0x82c489838705ea 0x126441f43519202) (w 0x5b448183510863 0x15046e987be86a3 0x244c1a884cb88a2 0x39421a8c3870416))))))) (q (q (q (q (q (q (w 0x141e3288af508ba 0x23c2adc4631645 0x16660d286211ca2 0x18c429480a30831) (w 0xa9c0d285070b32 0x2c0c2ca8b168b4b 0x12f47a285c9920e 0x240445486e7158e)) (q (w 0x17222f0c9110d9e 0x12f42728e5102a2 0x3d1476a45c99152 0x1f2c3b883850646) (w 0x114c48889010a82 0x1c7c30988508c0f 0x13fc3c6810d1a06 0x1bc54c83df170e))) (q (q (w 0x38a458143df88a6 0x101472846298736 0x28140a88e290ca6 0x18a41ef8595120e) (w 0x178414e85c90c0e 0x1694410806f08a6 0x242c47e88a90556 0x82c48989010ada)) (q (w 0xbd447d85cb070e 0x24343678499107e 0x5b4481891106a2 0x50c0318c5082a3) (w 0x1c542228019028e 0x31bc29f853d1b22 0x662818109016a 0x114c37c85991041)))) (q (q (q (w 0x5b448182ab0886 0x166428340b59222 0x1c6c3c483d88b33 0xf7c34981470ade) (w 0x2d42cc882100de 0x12f43738629053a 0x3fc15585cb1152 0x20fc00c888702a2)) (q (w 0xbd447d86cf0932 0x2fdc4888351121a 0xe1c0b689031202 0x23f4485820b1226) (w 0xd44303890c816b 0x18c205ac0b5070e 0x22c28385991902 0x2d441082a7034a))) (q (q (w 0x54409781350fee 0x221c2e5856d0556 0x1b3c24c883f0032 0xd4448682f511f6) (w 0x240c4808bf71222 0x82c489838702da 0x3b5205ac8fd1216 0xf9422e84e91196)) (q (w 0x3c9a097c9010a6a 0x4bc728415188c6 0x18c2097c2a702a2 0x367432583879b4e) (w 0xa9c0a8812f07de 0x2142097c56d0a6a 0x20841efc4531442 0x3c42648ac5025e))))) (q (q (q (q (w 0x126441f80b510ca 0xd4448686cf0b96 0x5b4481820b1222 0x18042f240b59202) (w 0x19545418ced0f7e 0x4be35386a1097a 0x27e451387ab1349 0xe141f587670ede)) (q (w 0x4bc1918347067e 0x241a097c5c308a2 0x114467c858d1b86 0x27e454b89531202) (w 0xe141f587670ed6 0x4bc1918259067e 0x170c17a88fb06b2 0x82c48980b51212))) (q (q (w 0x169c406433f9222 0x17d435189070f56 0x18043138e5109ca 0x139407743518bba) (w 0x3be67c8ced0bfa 0x18bc5be83e50bf9 0x244c4888351167e 0x20821a8c90d0416)) (q (w 0x115c1d68031017a 0x1a8c2fe84bd1aaa 0x305c34183e5087e 0x88c11083eb01ba) (w 0x160401981fb044a 0xaac22880ef06a2 0x24045fb8019110e 0xd6409788fd1216)))) (q (q (q (w 0x126441f82f511f6 0x24240b689030b86 0x24441058913016a 0x3b52019c90d067e) (w 0x243409780330bee 0xbd447d83591202 0x2424488820b1226 0x4347894033816a)) (q (w 0x2fe40a18d2717e6 0x2c2c38f8a1f13f2 0x2a0c3e587c10f7e 0xcc43280f10992) (w 0x20fc47d835917ee 0x242c24c82f51202 0x5b4481820b1226 0xf546104033921a))) (q (q (w 0x4be281893281df 0x3942019c67b0065 0x32c20a8cc8302a2 0x150425e862918ca) (w 0x1e34454806f08a6 0xa9c0a842218f96 0x4346ca8d3c82a3 0xa34142822d01d2)) (q (w 0xe145fc8851028e 0x1dc4585871f0712 0x544410806f0442 0x242c47e816b0556) (w 0x1be484820d1222 0x349c4f3839b1815 0x332c3d840e98992 0xe14524853d1862)))))) (q (q (q (q (q (w 0x1dc44fc87c10712 0x3a43d1879f143e 0x221c03788650992 0x24041ac8bf70032) (w 0x18cc36782f511f6 0x170c24c883f0066 0x242c47e80b51212 0x240c10589131222)) (q (w 0x29f4074401982da 0x6446e80731222 0x23740398a7c8067 0x10cc1c3406f8032) (w 0x31c413f864b0ca6 0x3d142e2856b038e 0x1bc693839b1606 0xcc2b685a3158a))) (q (q (w 0x82c48886330d9e 0x3c400c88dd00e6 0x2432019c865027e 0x3c426480330cfa) (w 0x6446e8073027e 0x2bda019c90110ca 0x168c486850b08a2 0xcc218406f9212)) (q (w 0x129a019c16d1206 0x339430080b599f2 0x114400c88dd0b6a 0x23744868293121a) (w 0x10c11840e98032 0x37ec0a48b6d08ea 0x16d447e883f00e6 0x1c7c46e829308a2)))) (q (q (q (w 0x1fb454b87f51612 0x240c57b849902a3 0x16d4019816b02da 0x88600c88dd08a2) (w 0x2cc45308065077d 0x2b22032c4510b6a 0x1e343c487710f8a 0x1d343be80648447)) (q (w 0x23f425f84c51606 0x88c48089071216 0x884300860919f2 0x5b4105891301d2) (w 0x243414984510ada 0xab2032c01911ba 0x186430d86e709ca 0x19436780b51152))) (q (q (w 0x2a0a032c9110066 0x1fcc513849902a2 0x244c2f48a0500de 0x5ac00c88dd0416) (w 0x24440b689030066 0x339205ac55900ca 0xa4c301806f02a2 0x24242d1863308a2)) (q (w 0x222c728406f91ba 0x139441084dd053e 0xc8c56384bd07ea 0x24347a285970b8a) (w 0x2374454849900de 0x240c019816b0032 0x244c032891102da 0x1ba05ac0b50416))))) (q (q (q (q (w 0x2d4367890d0932 0x5b4481803302d6 0x19410589131222 0x2eb200cc4a70032) (w 0x644828911092a 0xce14b8bb08033 0xc1a032c35f14d5 0x2e8c676406f89a6)) (q (w 0x1163a88044816b 0x64a074c4fb1161 0x1554616858900b6 0x16c57441518b76) (w 0x38f202dc5870b12 0xce42a0416d8bd6 0x82e09b84928327 0x1212056c43f0159))) (q (q (w 0x1502110c06900c6 0x2d6c00c422389de 0x8c62818b92844b 0x30da142c47f121d) (w 0xf22146c61d0a4e 0x1dc2d442a78b72 0x7060d281c0855b 0xc1e27f84450a71)) (q (w 0x7fe2aa85bd03fd 0x2fd219cc135033d 0x2f5c401433f8a06 0xe1e64a831e86a3) (w 0x1af46b082791541 0x111465543bf8cfe 0xf5618c87408793 0x2f406081af012d)))) (q (q (q (w 0x118e13c862e8863 0x11fe2aa85bd1d35 0x104601884110759 0x129e47b82ff10b1) (w 0x936188824d0e81 0x1752269c66312c9 0xa4c57b821b0c02 0x1bac3ee85e289df)) (q (w 0x4040838dc88a0f 0x1c7c1c581470512 0x17cc48b88030ee2 0x199c4da41018b6e) (w 0x11c62388a808a17 0x3ada29cc2e70de1 0xbb22b7c55503ba 0x8045c4858184f2))) (q (q (w 0x1554451858a8b33 0x3ada2d2c46f0016 0x142aa84b70592 0x162225bc46f0cae) (w 0x155425b82e30b4a 0x16960988b04896f 0x162c2c482ed0872 0x12dc330831b0016)) (q (w 0x6f22d3c5550562 0x2cf42d38539059a 0x21b225bc555096e 0x1bc4d74539866a) (w 0x1be4b1887b11ea 0x14100856f0475 0x118a2b7c4b70022 0xb3435a85650bda)))))))) (q (q (q (q (q (q (q (w 0x166417686610476 0x4415880c9019a 0x16242c58439096e 0xb3a066c5550ade) (w 0x9660ee856504b2 0x198c2d3c66d12c5 0x8ec2d285988b87 0x162421c80cd04b2)) (q (w 0x4425b856f0b16 0x33615885550016 0x6fc0008cc1119d 0x7740de8258896f) (w 0x128212cc2b10aaa 0x1eea2b7c2f305e2 0x34fc2f941b18362 0x38b22ccc0730b6e))) (q (q (w 0x18642ff45a5878e 0xb3c2b28009067a 0xe4c01a8c630756 0x17a40e145c98aaa) (w 0x78400a879b0f76 0x2c042e485670ac6 0x31f410082590476 0x334158858b0b0e)) (q (w 0x70e2aa856f0b4a 0x80474f86970bfd 0x2c04236823b0cc2 0x6f41d582cf0012) (w 0xe540f085670aca 0x169406682b104b2 0x15bc0e183c10aaa 0x6fc3748c0c819b)))) (q (q (q (w 0x3362aa80cd000e 0x176a0e1c001119d 0xc6c2fc85f514ba 0xb34020425987d2) (w 0x172633389ae8adf 0x175606685b90b76 0x33c2258c46d0961 0x25822f0c0090756)) (q (w 0x175606685b90baa 0xf6a2f0c1e10bc1 0x23d414980731036 0x178e1cd866710ae) (w 0xa4c5498a0b1bb1 0x26dc42b88f5113a 0x17f62308a128bcb 0x181e41e85cd1031))) (q (q (w 0xf7422a8b5f103d 0x1fbc2fe860711e2 0x20043ff8b0914fe 0x30ac2f286791006) (w 0x1bc413b816509ca 0xb3452a83690476 0x15a40e381dd0592 0x2041a6831b0bc6)) (q (w 0xbb43308d670bea 0x4c4237801305e2 0x155425885e1002a 0x16f42dd85910562) (w 0x15fc1d885b90386 0x17541e083c7019a 0x1b460f818c84ef 0x31cc1ee406d838e))))) (q (q (q (q (w 0x178e22a8aa7031b 0x178c41e88f10319 0x1b410e418d88aa 0x1e343b8871f1612) (w 0x1ccc14a845507ba 0xac40c6885711ea 0x63607d803880db 0x11bc17682590cc1)) (q (w 0x105c0c680150262 0x2c2410e81c70ad2 0x19e42cc88030736 0x207c40c8aa70526) (w 0x1554041806d1062 0x16f42dd85910562 0x70c2bf83c70762 0x3b6a041c0cd0b72))) (q (q (w 0x5742ed8a5d03ba 0x3dc37882ed0cc2 0xac42aa813108de 0x57606685b90386) (w 0x215c47a84771301 0xda40b48c25122e 0x9f20b4c3e9069a 0x31dc4f480b3016e)) (q (w 0x2c9c19d841302d2 0xb3c2b483230682 0x7841d580fb031a 0x20c047815d072a) (w 0x16ec2c882b10aaa 0xec42dc81c30b7a 0xf1c066857f0af6 0x1bc4da408387d2)))) (q (q (q (w 0x1774059c66700df 0x7841d58569016f 0x15541768131072a 0x70c2de85bb0562) (w 0xf1c066857f0b72 0x5762ea82770106 0x16e42de85bb016d 0x175413b8083019a)) (q (w 0x7841d58568816f 0x21ec19a8de682d3 0x2f044da885711ea 0x35c165825d04fe) (w 0xb9468581650082 0x70c52e834d0562 0x29740ee85690822 0x11bc330831b0bb6))) (q (q (w 0x155405b8169002a 0x16f42dd85910562 0x3342bf85b90386 0x9dc04183e9078e) (w 0x15a2041c15d0baa 0x3a4c71540b79aba 0x6b448b88571062 0x19e459b880082bb)) (q (w 0x5a61498de682cb 0x63642b88f51d26 0x5742a9844302ca 0x1b5c191837d0682) (w 0x23c4080415d869a 0x207c40c8825103a 0x6040d9806d1062 0x128c0ae83690696)))))) (q (q (q (q (q (w 0xc8c1688b8f0386 0x40656d8be880db 0x12cc036848f05d9 0xb3c34284b9095a) (w 0xe6c20880350cc2 0x242b48b0108da 0xac42aa801703c2 0x16f42dd85b90b22)) (q (w 0xf04066857f0762 0x1b613b80830baa 0x11bc0e8856f0ad1 0x15540368015075a) (w 0x20c2ea83c70562 0x57607b80b280db 0x5741ca80fb0165 0x17742b08d5d059e))) (q (q (w 0x16ec158808300da 0x3342dc81c30b7a 0xea2036c277078e 0x8c12281d51c72) (w 0x29fc1c1842518ba 0x200c40087711612 0xd3414985990cf2 0xac415f813105da)) (q (w 0x12942f084d28107 0x113422387750e92 0x200453f8c5d0752 0x15542ac85990cf2) (w 0x20c1ca8017125e 0x1b4472884712c6 0xf045c785d505e2 0x16442ac82d1078e)))) (q (q (q (w 0x16e40e185bd0b76 0x1b6066857f0762 0x8c1d484830ef5 0x273453f842518ba) (w 0x200c3fc88011612 0x211c14985990cf2 0xbc44aa892f0762 0x16442ac88e512c6)) (q (w 0x1b406685bd0b76 0x25cc012806e8107 0x15a42ee806f8cce 0x2ce0f080fb006a) (w 0x2ea0aec6670319 0x1b74208802b035a 0x9f435f8569010a 0xd1459385db1aba))) (q (q (w 0xb3c191831502ba 0xe5409e81e10166 0xfbc1f284910386 0x164582842f0876) (w 0xb241a280b6810b 0x23d41c6889c816f 0x16f42dd897310ae 0x8d20b2c667027b)) (q (w 0x5940e382cf016e 0x1409680c9075a 0xfbc0678661010a 0xb9402c8b0507ca) (w 0x16f42dd82b10aaa 0x16e42bf82f10af6 0x216041806d019a 0x1bc07b80b7059d))))) (q (q (q (q (w 0xf941d685690bba 0x1be002800b160a 0xc8c16780b301f9 0x69c05c40b382ba) (w 0x94412d89811062 0x227416f84770f52 0x164442b88f503fa 0xbc41d885bd0b76)) (q (w 0x362205bc0cd0afe 0x2da064c15b0a26 0x214176834d0cce 0xe5402a804f01ae) (w 0x20c03780b301f6 0x16f42bf82f100da 0x70c2aa82b10b76 0x25ca05bc0cd0b72))) (q (q (w 0x33e47388490b32 0x215c0fe8d0b1139 0x33c01286670bb6 0xfa423986610636) (w 0x2dc2b4839b075a 0x21417683b101f6 0x1b4041806f0166 0x16ec2de857f05e2)) (q (w 0x155415880cd0b72 0x215c0fe889c816f 0xb3c1a083690cce 0x155403780b3016e) (w 0x70c17885bd0b76 0xbb4041806d0b72 0xac4066857f010a 0x7741b4816480df)))) (q (q (q (w 0x214176806f038e 0x15fc17882b10106 0x1b406685b90386 0x1b42e4896080db) (w 0x1b606685bb0b72 0xb3a037c9c50291 0x1602041c1dd0686 0xac411d86490402)) (q (w 0x1b406685b90386 0x2ce0ee89a0810b 0x176a05bc66712c1 0x128c59e84b91b02) (w 0x10623780410cc2 0x33e19d83410109 0x155409882f10081 0x1b406685bb0562))) (q (q (w 0x18e434783828083 0x163c1768601069a 0x59633388e4825b 0x6c20e8c0ff1ae5) (w 0x3baa07bc0f701f6 0xb3c06a81dd0cae 0x70c15880cf02ae 0x57206ac0cd0b72)) (q (w 0x5764d78963185e 0x35416781c70279 0xac4020815d019e 0x2e642de82f1136a) (w 0x10606685b90b76 0xbb416f8a5d0bc9 0x7840ee81b1040a 0x70c2c882b1038e))))))) (q (q (q (q (q (q (w 0x16f417885b9135e 0x63206ac0cd0b76 0x3541678323019e 0x26bc4b182b10082) (w 0x2e642de82f10b72 0x2a4a020c0cd0b76 0xc8c08040cf95b6 0x16e44d782b1059e)) (q (w 0x23d4178885700e6 0x3342dd8b990b7a 0xc32080c04101fe 0x10407f8101038e) (w 0x16e44d782930b22 0x23d4178885700e6 0x3342dd8b990b7a 0x177420885688083))) (q (q (w 0x12c02886390176 0x260407b86010366 0x11440e3887b0b1e 0x2aac41881e90886) (w 0x17345b684ef1bb2 0x1bf43c487ef0ede 0x3fc0a2871b0e3a 0x1cc4d782930aaa)) (q (w 0x4b2025c0d711ea 0x1fbc3b78b6d03d2 0xac438d871d0dfa 0x12c0a489af0526) (w 0x215c039804101ae 0x2e6447a89b505e2 0x16ec2dc85910aaa 0x10603680cd0b7a)))) (q (q (q (w 0xac406b807300dd 0x16e44d785bd11ea 0x3342dd82f110ae 0x198423780d48097) (w 0x21419e8683059e 0xac42aa804b0106 0x1044b1802512e6 0x163a025c0cd0b76)) (q (w 0x1c6c31186fd1112 0x17840678147136e 0x4e409b81b1113a 0x12c402580ff0262) (w 0xa4c42b897300e6 0x23d44d782f1004a 0x1644158855512c6 0x3342de85bb0b72))) (q (q (w 0x8ea025c04100da 0x58c2b485f71472 0xb3c07b803505ca 0xb9c2c786271562) (w 0x4dc0d881e10bc2 0xac42aa84b10272 0x1b406685b90386 0x9442440358082)) (q (w 0xd146024051908e 0x25c44378293084a 0x1be06b802501ca 0x24bc4b0801f12a9) (w 0xafc2ac81d100de 0x200c584871f0562 0x239a00fc0510cf2 0x7c037c8e5004a))))) (q (q (q (q (w 0x15b41788035003f 0x3342de85b90b22 0x7a01ac04b0082 0x15b401a81310242) (w 0x3342de85b90b22 0x2ca00fc04b0082 0x21400983431796 0x128c34185470a2a)) (q (w 0x12c423786610926 0x1b400f82f10942 0xac402080cd0b76 0x118c17640358aaa) (w 0x17840d882050b1e 0x7c17884a10962 0x3342dc85bb00da 0xd42aa82b10082))) (q (q (w 0x1abc5c189b28167 0x1a842a586a4819f 0x1774067816481ab 0xbb4558834d01aa) (w 0xac4300857d0c4e 0x27e424986570386 0x19e43ff87ef0ff2 0xbc425080b30a2a)) (q (w 0x16e42dd8041003e 0x3342de859100da 0x2edc10d40cf8096 0x116c05e4101954e) (w 0x214440f41218146 0x58c0908101107a 0x3dc01680270642 0xb8c04282a901ae)))) (q (q (q (w 0x3540f085f7059e 0x8041028ab10362 0x2c24067858f03d2 0x195c33c88030e3e) (w 0x12c40e185150926 0x12c00f82f10942 0x16e42dd85bd00da 0xac402080cd0b22)) (q (w 0x128c05980350aaa 0x7e06685bb05e2 0x29742f080fd0105 0x304428486c71486) (w 0xd400f867f0946 0x10417884a10962 0x3342dc85bb0386 0x25d200fc5550562))) (q (q (w 0xc0c47a402d8cde 0xae44b94035807a 0x944b9403d92c6 0x8dc2ed404192c6) (w 0x238c242404b967e 0x34a4660406d952a 0x8e2042c5e91c7a 0x1b1c1df40b38b76)) (q (w 0x60008b78819b 0x70a067c8370385 0x199c15c40d59a36 0x4b60d687288203) (w 0x257a09ec5b9169d 0x14b42d540018002 0x58e22d8bee82bb 0x2bfa0c6c5d10bcd)))))) (q (q (q (q (q (w 0x174428341d18b46 0x8d60e18e7283fb 0x2c3a11cc1a51411 0x19fc45f42518b36) (w 0x9de2d1841a84b3 0x21ca13ec59b19f9 0xfec4634295834a 0xfe2c9803e8573)) (q (w 0x19342c482691741 0x1b34342891484d3 0x136c28988ac8597 0xb8e52e8bc285bf) (w 0x55c172c0090361 0x76475a430382b6 0x24ca19dc5551cee 0x3321a5c50306ce))) (q (q (w 0x944ac40cd8a2e 0x184a1bec96b06cf 0xe360a48147021a 0x13fc64a83e30442) (w 0x105e2258e0487f7 0x18c5ea8c510285 0x1e4c1f1838d00d2 0x106e26284bf098e)) (q (w 0x18c37786131bdd 0x6221c6c38d00d2 0xb62212c4e3068a 0xf1409e44438616) (w 0x4f62aa83ed001e 0xf161ac8c990abd 0x7840ec80a704d1 0x16e471e8b250aaa)))) (q (q (q (w 0x9a6012895a814f 0x18aa223c2210e95 0xf0c0cf844104f2 0x22c2124477826a) (w 0x6cc5f681b101ee 0x1246134896c8907 0x199c4ad44a5892a 0x12962528999095b)) (q (w 0xea61ee83a907b5 0x2a7a1eec3591729 0x2d4448844b3852e 0x134e47b82fb0973) (w 0x2b62277c5af1b5d 0x38d45be89b103d2 0x1cc68283b1165e 0x1c544e68a191336))) (q (q (w 0x26e44b2871b0dfa 0x251c2694507828e 0x444039850710b2 0x134e24d84d310b2) (w 0x264a283c62514d1 0x1d6416e45138b3a 0x12544ba451596de 0xbcc00c44d389a6)) (q (w 0x259433a84d31256 0x134e2ce8bb48033 0x1c5438f87cb1549 0x142e00c850a8a5b) (w 0x1f341f280031dc9 0x1f322a5c55501ba 0xbf44d44561960a 0x142c23d849f0202))))) (q (q (q (q (w 0x15be1488c928a17 0x2d636486170169 0x15ee34285250d79 0x26d22becde11335) (w 0x259428589750932 0x36b44cd457f972e 0x27022c0c1e903de 0x19b4285458f80e6)) (q (w 0x15d60f785748b23 0x71c5be821f07f1 0x1cfc10d8dd903d2 0x37210fc073152e) (w 0xa9453645938762 0xcfe1af833e854b 0x1d9c3b78a271549 0xcd426787c68b57))) (q (q (w 0x17645cf87cc8b93 0x17461ac83848b9b 0x180457b821f0fd9 0x16d4149845119f2) (w 0x17661c683e28bab 0xece22283b31539 0xa122edcc270f25 0x29a453d4225844a)) (q (w 0x41c30942858476 0x1e4c1108149028e 0x14fa083cc0107c6 0xf2408345e1888a) (w 0x1baa083cbe5082e 0x43466843c986aa 0x10ee21d8b388bc7 0x179643c80e510a9)))) (q (q (q (w 0x10822f3c6d314c9 0xd8c6c8853f0482 0x22cc1188c3317ba 0x20043b889f9144e) (w 0xd7c64788030ff2 0x1afc126864e8463 0x25bc28d861d08b2 0x17a45cd84d909be)) (q (w 0x108633f88b91d56 0x17f626c84df12dd 0x25ba303c5110f9d 0x15d2304c5110a36) (w 0x19944b9457586b2 0x187633982248c27 0x18a62aa85b919d1 0x302315c6850d79))) (q (q (w 0x32ea318c45b100e 0x2a0a31dc96b004a 0x19d44ac464995aa 0x19f62938c028c9b) (w 0x1a3e4ba850b12c9 0x2ca348c5210189 0x944b046978c2e 0x4e409881b08d57)) (q (w 0x8942348da08273 0x1ad6333896688d3 0x216235fccbf0449 0x133c43646eb8afe) (w 0x199c4ab44cf898e 0x1bd662389688de3 0x237a37bcb531255 0x2141bf46f98baa))))))))) (q (q (q (q (q (q (q (q (w 0x8922e0c47f0b82 0x1ca648c87278cea 0x1b3c17d86f9124d 0x1ca42bb84991082) (w 0x1cbe2ea89268df3 0x1cbc399c0851395 0x1ca437c82fb11be 0x1be62bb84991082)) (q (w 0x1be448e84950aed 0x194237cc9191d86 0x15462a8865180b6 0xeb42b281e11a5d) (w 0x2c141f28aaf0bfe 0x16242c3822f0406 0xe2a101c5551742 0x397c07945ff9752))) (q (q (w 0x7c25c40f3949e 0x1ca600f8adc8973 0x211a238c4710025 0x1ca425c472f85ee) (w 0x149433d862a8973 0x19bc347462b86e6 0x122433d86bc8e6f 0xe941428a6914ba)) (q (w 0x2582142c5bb0aaa 0x18ba1d2c9b10cda 0x10fc05680090c56 0xc2dd855519da) (w 0x119e2198466815b 0x33b423380ad0179 0x2b629a85bb0aaa 0x17fc1918e190d45)))) (q (q (q (w 0x122631e87f3144e 0x2b605683cf08a2 0x177401780291776 0x33b43008cf507f2) (w 0x12e417a801f1e92 0x2b2014c5550b76 0x15945a485dd0552 0xa4631802b0062)) (q (w 0x3d2433d865708de 0xb9c1f2843d0926 0x18042c580dd0402 0x7c17a84b919da) (w 0xa62dd85550b4a 0x68415584af056d 0x22141af812e805f 0x1144244829311f2))) (q (q (w 0x1a0433d848d005e 0x3d2400484b105c2 0x9ec69785dd0bea 0x161459f8463045e) (w 0x33b430080290782 0xbd425c85bb0aaa 0x17540284029803e 0x94c107402f80de)) (q (w 0xa41428b490bee 0x16ec2aa82f5005e 0x1c9a014c4b9096e 0x1be40148961003e) (w 0x1cca014c6f905ee 0x12e401486cf05ea 0x149410a40298df2 0x25844028826805f))))) (q (q (q (q (w 0xeac004403191ca 0x4be24a8b58815b 0x1be4014801f16b9 0x85633a88e48403) (w 0x1ca4129c0191305 0x2ae2014c6f90052 0x80401482f702ce 0xa637c801f044a)) (q (w 0x80634484ab1a11 0x255213dc66f04a5 0x332c11542858cda 0xb860148c4e856f) (w 0xc02036cd6d00d9 0x942c843ab857e 0x12ae33688e48913 0x21ba257c2f30449))) (q (q (w 0x25aa25cc86d004a 0xbcc30e45258ce6 0xf0429484928b0b 0x19342c282e08b17) (w 0xb8417982250052 0x23ac33888e48053 0x1616339864c85c3 0x8922c8c67503c9)) (q (w 0x19b447b45a5839e 0x2cca30ec8e50bff 0x185c5d1462b8cda 0xbcc393463d9176) (w 0x13742728d1685e7 0x5b479680b28c9b 0x5fa0b6c39b127a 0x12244bb417f89ce)))) (q (q (q (w 0x1f341f28f4a89cf 0x1a262aa8b3f0c5e 0x24f237cc6cf0e65 0x139a393c39b19ea) (w 0x12642734729892a 0x26142ea89b28e83 0x2c9c7a28b668e93 0x2cc46d87490c36)) (q (w 0x11ec3a0885b039e 0x261433a822509ce 0xbec112474d8e52 0x23e43adc6750eb3) (w 0x2c0411d474d8e9a 0xb1c3a4861b02da 0xe6c39383f904ae 0xbec47c8073179a))) (q (q (w 0x139c46d85550166 0x1d3443f8675044a 0x1d0442d8729130a 0x32420b6c9671676) (w 0x19bc253416782ce 0xbec11282ff02ce 0x27e42af4167841a 0x12c418b83d084af)) (q (w 0xaec68444a78a42 0x1d6c0b342bb8d06 0x19442a4815082cf 0x16ec2aa802905a2) (w 0x2af424a805089cf 0x19b412945499096 0x25a44ab80250ca3 0x152424d84990e4f)))))) (q (q (q (q (q (w 0x4c00a8bde8a93 0x5626f8009001e 0xb4443586270d11 0x1522344c5bb0052) (w 0x6a415646e18dc2 0x1ca617e8224855b 0xfe2370c6e10cde 0x3c1465b46e58dca)) (q (w 0x2b4a3a0c02905a2 0x2152370c6e10932 0x17d426147498932 0x1b0c17e8f491c86) (w 0x1d0434780030cfe 0x1b840b385550b76 0x130c1be89908987 0x214a261c6e10932))) (q (q (w 0x8ec15782b30402 0xc045b18ab11d06 0x21ac33f86c30c4a 0x21642aa85bb19f2) (w 0xa416884c3109a 0x1b8441d854902ce 0x130e1f988548403 0x20f40b683591d5a)) (q (w 0x16ec2aa86e110b2 0xc042a48cf90c02 0x1d060b3802905a2 0x1d0434086831ded) (w 0x2d8c2a48cf91076 0x59c01482d10602 0x15542dd86e110b2 0x33d41648bca8e83)))) (q (q (q (w 0xc043a085f5155a 0x21640b3802905a2 0xc062dd85550dc2 0x130a3a0c35907e5) (w 0x33e430083010d9e 0x152441e884d10b2 0x5b41ac86e102ce 0x1522180c0290402)) (q (w 0xa4100816d0e82 0x12643f144c38c02 0x39140d483cf14be 0x1524100816d06b2) (w 0x155420f86010602 0x16ec21c802905a2 0x22121e7c16711d6 0x130c22883cf0696))) (q (q (w 0x8040b6802902ce 0x2d221a5c6010a92 0x2edc05e843104aa 0x12644b8425584fe) (w 0xc12a8a5f09f6 0x16ec5be87cd009a 0x26c4479898d0aaa 0x10fc21c84330696)) (q (w 0x59c16886010c32 0x5b401483590dc2 0xf9418085490402 0x264424c837c8697) (w 0x1b841a58cf9079f 0xf3a1a5c3010a92 0xc021e7c3010dc2 0x165c1ff44c38932))))) (q (q (q (q (w 0x103417e83ff9a5e 0x1a3c5ef85f519ea 0xc0410086e102ce 0x33e42dd85550696) (w 0xbf62618549079e 0x1dac4b887e11051 0x95452f838909f6 0x119c1d880550862)) (q (w 0x2d8c2f480dd1a3e 0x1bc1d68f4919ea 0x15842e680030d1e 0x1b840b3853505a2) (w 0xa4100816d06b2 0xbf41f483ef0602 0x33e430085bb0aaa 0xc0424c8549079e))) (q (q (w 0x37636183be80ab 0x1520b3c67100a9 0x19c464842018ce6 0x804538405580aa) (w 0x12643478055004a 0x59c42340558dc2 0x19c4423405580aa 0x8060888b8c82cf)) (q (w 0x8041ac840905a9 0xbf612b871484ab 0x23da180c00913a5 0x6cc12a434b9cc2) (w 0x93c04b41b3834e 0x327a127c0c10176 0x25c4417811113b2 0xb9600782e4879f)))) (q (q (q (w 0xb82204cc4d12d1 0x3b2c4ab42e1839e 0x25e40e788ea8863 0x314a261c67108cf) (w 0x7ac1918b210f0e 0xe9c57881c703da 0xb4406580d7061a 0x5b20f5c95d0222)) (q (w 0xb641a6835907a2 0xa4088848109e2 0x1c544ea89cd00aa 0x94c36881eb1aa2) (w 0x7ae4b082930c56 0x138476684db05c9 0xc365c5896a83db 0x3b92172c01305c9))) (q (q (w 0x10762aa8203083a 0x2b60f080ad07f1 0xc0c0c0808b08d5 0x230c4be41818006) (w 0x24ca235c0f5150e 0xe341fd83e3088a 0xfee5fb82d10196 0x1acc1c482890869)) (q (w 0x1c744fc876f008e 0xd6416880cb0e2a 0x1e9c08183fa886b 0x22641fdc359086a) (w 0x51a21ac885111e 0x3c3468244818212 0x20445858a8b05ba 0x4441ac855f102e))))))) (q (q (q (q (q (q (w 0x1804142802900aa 0xb762aa88bb02da 0xa4168855109cd 0xb7436a85bb0aaa) (w 0x1b5417d873304a6 0x15409f849f044a 0x16ec2aa86e485bb 0x141c025854a89b7)) (q (w 0x136c0ee82c71a12 0x22ac20e83e908e6 0x155417d8f050016 0x12e01482d10b76) (w 0x17d426f82c90d4d 0x1a045ef441d955a 0x37e06f86a30c4e 0x37c26c869519fd))) (q (q (w 0xfe467a82c70592 0x12c5b1841d075a 0xb44782800b0006 0x16ec45585550052) (w 0x67412a400b85f6 0x1a541278d0901a6 0x15401484e30a9a 0xf3c2da8c928097)) (q (w 0x25c05e8073176e 0x54204bc3590366 0xad404b8cf50096 0x2cc0d88081075a) (w 0x10745b1806f00b6 0x162413981e904e2 0x371c21b842f1742 0x80c61685551b62)))) (q (q (q (w 0x4fc24f867b0016 0xb442dd82fb00aa 0x20a2025c2250052 0xc40128971100a) (w 0xe6c208802b017a 0x7842b283f90bba 0x371c139842f0096 0x2e842c4805b00de)) (q (w 0x2c1018c2d1b62 0xa416882fb0cf6 0x127c2dd8555044a 0x2e16e8055027e) (w 0xc612984950b05 0x29fc500859307b5 0xeb43a183e5081a 0xe6c0e381e1043a))) (q (q (w 0x15541128cf50aca 0x12e02a80730b76 0x18e43008a9f0165 0x1dac3f6804b0bba) (w 0x25fc2da8293043e 0xbec47480310df2 0x154014800b092a 0x1254218400b844a)) (q (w 0x220434940318016 0x161c0f4865b0097 0x19c431d405b8b1a 0x5b2040c0310016) (w 0xa41a683590c7a 0x186c39e89f4812f 0x18ac12989f10c32 0x8942df86d5012e))))) (q (q (q (q (w 0x1cc0148955116a 0x1cc0f5805512ae 0x25644aa82250b5e 0x14bc4ab80550052) (w 0x89400580310102 0x188c2938aa08017 0x14d475f80548063 0x30a435640818016)) (q (w 0x35c0d288f10292 0x336c4ef84f10a66 0x18043548b3d0926 0xa9c007813d164e) (w 0x18a411d82b31602 0x107c67c861b044a 0x15409f849f078e 0xa4168800b0a6a))) (q (q (w 0x10d204bc5550b7e 0x19ec5bf827f17b6 0xfdc04b86571722 0x3c5be840f080a) (w 0xa9c01483c7027a 0xacc5808b270c02 0x14d402a813f093e 0x186c11286290476)) (q (w 0x25e2aa800b19f2 0x123c1ca8b3d0f1d 0x2b404b87cd0916 0xb4411d82b31602) (w 0x18a42aa85bf0052 0x4fc24f82a7044a 0x33e430d853500aa 0xeb41fc40978016)))) (q (q (q (w 0x25c00381bf0dd2 0x2c11282e10b7e 0x8b204bc08100aa 0xa1c1478635008e) (w 0x1dc454b8a9f18ae 0xf8c3e587c3073a 0xe3454186490f02 0x2fdc16880cb0836)) (q (w 0x2b61ac8bf308a2 0x110c69e810d03ed 0xa3c1f18a4d0e72 0x2a7c1c28417050e) (w 0x1c7438f876f0f96 0x27544fc8bf3015a 0xd645fb82d10196 0x105c5f8853e815b))) (q (q (w 0x2b438a87bf071a 0x23944798bf708a2 0xd6416880cb11de 0x2a1c60d83d8815b) (w 0x1f0c38f8a97071a 0x105c225839d0f96 0x267c4b083fb07c2 0x1cc67c85d50c02)) (q (w 0x32c2b680ad039e 0xa41688055044a 0x5ac34680ad8016 0x105c50a855e8167) (w 0x18044cf896107f6 0x8940e78cf90baa 0x187402a800b0052 0x25e04080970166)))))) (q (q (q (q (q (w 0xd140f382af1ca5 0x19b447b86c30062 0x34e11288e711ca 0x1c3a06fc5d500a9) (w 0x4f636182af03ce 0x258409e866d1361 0x189459380df027b 0x34c0e78cf910d6)) (q (w 0x154040800b044a 0x15b404b816d019e 0x2042df80b48103 0x1d64005809702da) (w 0x19b4056816c8103 0x11ec0e788e501a6 0x14d4112813f093e 0x1543ac816b0016))) (q (q (w 0x2b60058cf9012f 0xd3406983f30279 0x9e459386010eb2 0x2b404086230386) (w 0x4fc24f847b044a 0x2d6005853500aa 0x1a4c08880b30a95 0x7a40cc81a511e2)) (q (w 0xc6421f843d083e 0x208c2318b3f1d22 0x155405a816d06f6 0xd340568279012e) (w 0xb4402a87590102 0x16ec04b40ad8052 0x9fc16a4097815a 0x22140f48af50212)))) (q (q (q (w 0x149c2958c751ca6 0x3afc204848d0a42 0x2041a68535044a 0x16fc01480550eb2) (w 0x185c35486970d92 0x2b604b800b198e 0x1a5c056893b039d 0xd3400582250d52)) (q (w 0x25c01480550102 0x2ce4ef83ec815b 0xc0205ac46d093d 0x522067c471001e) (w 0x336c06b81a511e2 0x2d406783ed0166 0x14d409f85551a12 0xb441bd80550016))) (q (q (w 0x1d6404b80ad0052 0xc6c18882250566 0x119a059c0810632 0x1c7c05980b58cd6) (w 0x1864411855f102e 0x15429a82250c02 0x1d6404b802905a2 0x2b40b6800b0102)) (q (w 0x2cc67c80b48167 0x1d6402a8535044a 0x33c68440b38016 0xacc18d8b0107ee) (w 0x2594300882307f6 0x73c153855519f2 0x89447b89a712ea 0xb4402a87590102))))) (q (q (q (q (w 0x2b40b680970052 0x16a059c0b30016 0x1864641852911e2 0x127c0e78e5316d6) (w 0x1b3c109873303ce 0x14d4112813f0166 0x16fc02a834d0016 0x2b401482d106f6)) (q (w 0x3a40408759012e 0x2041a680ad02da 0x16e00580550052 0x2c29a8b4700a9) (w 0x112c43b83fa8103 0xe142a083350a72 0x205c40a8771144e 0x25e1ac84cf0abe))) (q (q (w 0x25945e6839d07f5 0x1cc04b887d134e 0x5b434b83a4812f 0x15402d8029012e) (w 0x2c06f8cf90c02 0xb941638b00812f 0x17d40b6886b0f42 0x13c41fc8cf507f6)) (q (w 0x2f342c7839b073a 0x267c43c85e50992 0x25c37c84b712c2 0x1cc02d813f05a2) (w 0x37c67c86010aaa 0x154040847b039e 0x25e0058029044a 0x18041a583c502d9)))) (q (q (q (w 0x155467c86f91176 0x14d411284c30052 0x2c02d847b00aa 0x2b6040809711ca) (w 0x11e4233839b01dd 0x287c3f781491a02 0x1f2c3e087c50e3e 0x2b447984511506)) (q (w 0x132423d8535044a 0x16c43180e50016 0x20404b88e500aa 0x1dc4705400b8eb2) (w 0x13c41a683d080b7 0x1a8c25482e48103 0x25e33f86c3055e 0x1822056c6730015))) (q (q (w 0x22e450083bf0bea 0x18455c40b38da2 0x15409f800b057e 0x15546d58cf480c3) (w 0xfac5be40b58b76 0x2d47a4848d0bee 0x155403083e914ce 0x14345865f0b76)) (q (w 0xb4400582bf057a 0x19ec34f40058052 0x196400282e50bea 0x10c4ae8746800b) (w 0x29dc33a8241064a 0x1dc45858a9f070a 0xbf41ac855f102e 0x5b4317820d04be)))))))) (q (q (q (q (q (w 0xb942fa8a0107fe 0xa42b680050962 0x180400582bf00aa 0x1842dd855519f2) (w 0x137427282e4800b 0x21b4196864881a7 0x5b41ac867512c2 0x1554014847f1e42)) (q (w 0x34c25e84b70b76 0xa2002c00b000a 0xafc02a813f0d62 0x1cca002c0050016) (w 0x37e25b86cf0b82 0x125406f800516b1 0xb92002c00b00c2 0x2e842fa862f094e))) (q (q (w 0xafc01482d11a5e 0x8cc2dd85550016 0x33e45ac40e9846e 0x125400584a70c5e) (w 0x37c00282370aaa 0x11bc15d40ef80c2 0x136c67a81db0726 0x7fc07782e50bea)) (q (w 0x12dc030800501d2 0xa5c413400581be 0x2f433a8a7512c2 0xfe4208802b15d2) (w 0xb4423781b103b6 0x7a4435816d0052 0x7fc21f843316fa 0x12545b585870d12)))) (q (q (q (w 0x16ec2aa8055027e 0x1400582bf01be 0x6945df40bd80c2 0x50c0a380eb08d2) (w 0xb6c0ce875f0e3a 0x124c18b80ff0276 0x2f459e82bb1a12 0x10fc11d81ff0d06)) (q (w 0x7a413a8689087a 0x2d45be85870bee 0x37c00283e516d6 0xb442aa85bb096e) (w 0xa400582bf027e 0x16030849500aa 0x19d400280ad12b1 0x19bc0058b510016))) (q (q (w 0x19b44ad40058016 0xa61a783c88017 0x15600285110189 0x18603480e70289) (w 0x23d2056c5030461 0x353c35d40b582ca 0x14ac1e640bd8c3e 0x37e24488e6818b)) (q (w 0x892074c0f90449 0x93405c40ef856a 0x1b246a440b9833a 0x4f61b983048277) (w 0x1b5c10586570d49 0x4f6250813d06f2 0x2b1a0a2c0e3047d 0x345c52d808f1646))))) (q (q (q (q (w 0x11943698e8705be 0x5ac3c381ad116a 0x60c52984a082a3 0x258c3348225068a) (w 0x56c15582df0da2 0x5b60d6816b0f0e 0x9ac1ea85fb0279 0x16a405f8079009e)) (q (w 0x3dc529819502b2 0x8941a28425030a 0x22d40d6816b0f0e 0x13e2a386d1011e) (w 0x18c209ec6d11069 0x61c0c1829500ee 0x1e1c0d688b501f2 0x1de051834502d6))) (q (q (w 0x81400f85cf084d 0x11dc220805d1c8a 0x128424183c3026a 0x13c68b80a300ee) (w 0x153c2a3813d044a 0x13e0d686c70da2 0x154c04e8135033e 0x146415581630906)) (q (w 0x5440b58787035a 0x151c09284a080bb 0xab425040778da2 0xb944ad808f000a) (w 0x2584278851d151e 0x1da07cc16312aa 0x58c07c8553009e 0x5440b58787035a)))) (q (q (w 0x1741a28f4312ce 0x5b202ec09d044a 0x89402e81e70a9e 0x17407b829480bb) (w 0x5ac3c38225068a 0x3e44b3405d82a2 0xb7c2a9851f01ef 0x5ac3c381ad00ee)) (w 0x3bc09d02a2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,77380587638373577205080233),(2,2040039),(4,119860593524869),(5,15436062822),(7,119860593524871),(9,119860593524883),(10,9335065932723857768561),(12,138555177050236),(13,56831149707677812535844767440579002384),(15,127008962437301),(18,16979255381),(20,1751958533391704108),(22,138552827101237),(23,77077101530108795473338518),(24,9445881522747994726607),(25,4685981958110806482961),(26,136355549347945),(29,77078356138428422992339106),(30,16644751480),(31,108209191577182775023968263),(32,139104865665144),(33,153934245339143),(34,479136350120297424656264737148861141057567),(35,1720444884026351671),(37,4503227309703474267309133080502280),(39,42706581408499375267628606396642238548),(40,139102583455768),(42,9445881520549575532763),(45,29059702844),(46,76472859841617126744555572),(48,1261037034399776773),(50,572019281995628575),(54,8052963448264860111174443603304473),(55,139102583586856),(58,54500498020118270004728277602043838470),(59,42041399438759994073669911458591334484),(61,9150274186628532469809),(64,1148557009911275583),(65,9335083925129450070164),(66,1139543212379906269),(67,47193029724323313617874886896212115460),(73,115461566394155387459608638),(74,933476915841682148304714448951),(75,77078356174462170498187452),(77,9961593105315117785094),(83,72846562344937014544482485),(84,12101573063096387575833),(85,113260906021007),(86,13909417047010304344095),(89,631425893781144562225701896278),(90,16644374568),(91,16107118704),(92,36889910659587441266796815693953204360),(94,77380661420846272885686447),(98,77380661380299578292846751),(100,68010157743385838343037070),(101,1491011),(102,9408979012007419895970),(103,68312352539015470499979442),(104,66528037576796),(105,1139542661952815261),(106,139103590449315),(110,9408979025201693687970),(111,117659019157544),(116,86321931657268),(119,12013690932),(120,810733705034899477),(121,14906410433264178602025),(122,1261054627659587589),(123,345766766195641374328475931972721318092884),(128,16643711061),(131,871594416375427377095166386201),(138,14647106643980540108804),(141,1540282755446136839),(142,628940642055373859503874424974),(143,212945636025492529259076435972),(144,68009715098090362155139208),(149,3006815),(150,8301967182756440096913),(151,136903626850357),(156,1080982120351064196),(157,9408961006404130816159),(162,11807303344999421419545),(165,136904499978324),(168,76473450434666161174093908),(174,77076954032733892203765910),(175,75566055071188231870718099),(177,1013429776952729684),(178,11275280424),(179,10201374744),(180,508939745993367572),(182,626465670036366482419022438484),(184,9408807852129016660127),(190,34088887443478),(191,5111721884058499449252898944483468),(192,39881302521181483182598833949612605573),(197,231451358846998),(198,37480722248663321169739820),(200,423386195406520339),(201,3579082725447514112020),(216,131951194325124),(220,421967749342159459622661945971799740268548),(221,136351656902697),(222,1044961022799282325),(224,549710363957796167558068674705),(225,1966243),(226,1116972980930379861),(230,633902378470253114877692625053),(232,12101528030948404568089),(233,10773348923201055662093),(234,10773348927599370608644),(241,810742502202318980),(242,16912121909),(246,1080987620459790493),(250,13208364209916567019527),(252,77380587539285585618550941),(254,37480832969673354212917292),(256,963857185367072791),(259,819750800968704134),(260,1035923583082487942),(261,8191322758108935544991),(263,1148557009912430780),(264,1585335794821480533),(266,11274723368),(272,1787965337627672585),(273,544992736026787920),(274,1474612),(275,4058747622507218919465),(277,14906410433264648798261),(278,307041168527758110209454997532),(282,633902377990552182424838856854),(284,549700692145365843257385468049),(285,102266259734690),(286,1004420922860011550),(287,1441321209106374676),(289,13577312605488242360365),(291,138548666638360),(293,77380624486820780614983845),(294,105016045478050),(296,1860056472676524119),(297,138555176222816),(299,227057674862647),(300,77078355976275195363303572),(306,13503521126143398363185),(307,8892407117650882560162),(308,139103656788055),(310,594274089346039146732810502280),(315,10920936392636995239961),(317,138555175993397),(318,4169428079254102523912),(321,14610330271413866733609),(322,14362320982),(325,1783483730783207455),(326,1148557009375387855),(332,277330607474187983474303238160),(333,819741999438700567),(336,9408965508355497320607),(338,1085469776657268881),(341,1139531116677685405),(343,1148557009912176828),(347,6490685544094578573011241157541941),(348,2515281262251981731508037960089628),(352,130870057134768111030018056),(354,170986742202416),(357,1148550411634614491),(361,1022571721747150195295640870967),(369,77380661380303427321823394),(370,131956026753228),(372,572013781551865897),(373,572010484359217183),(377,16711606357),(385,72543150154257864512987270),(387,1585336894333091919),(388,247718872306884616),(390,15302574166),(393,11843246591219194896409),(398,170434436251703),(399,980554901272097694702830632989),(404,9408807866973765755030),(408,175924880678941),(409,309517049676330112222436499502),(411,11363433064927097757716),(412,67103315944335515105476743),(413,8560329707621384003716),(415,69825498677279),(424,207266465112086),(429,4169401036213244305413),(433,1720444882952609823),(434,1396185707164590121),(435,139103522553943),(436,860288145685758111),(443,77380661434346623051677854),(446,139103523487844),(447,9445872513900143747292),(451,980554901272097694701622673437),(454,15090697706923750776857),(456,1540300898059345987),(457,887298196832829572),(459,193522435891277),(460,124804368744580),(463,12101532542246559785030),(465,508960090515537961),(467,31433842382079911780335624),(468,812186592599971418775486529540),(469,100066833662005),(470,13691822212),(471,15302434948),(473,3837359668178327298056),(476,51682885181447),(478,3837386685925652897799),(479,9445881522747390787746),(485,126457663250566),(488,1148557009912316094),(489,131956831232041),(491,16643981399),(494,572013783363805206),(495,436899743067701265),(497,15053020595190753755202),(499,7637744768020833730696),(504,1261037035473543173),(505,508967237542461481),(506,436899745416683537),(513,126034501605920164077404172),(517,176480139534374),(520,1613965),(523,193520556744781),(524,628940642055360348704992313486),(528,633902378470253128074651156566),(529,3579091732646768836616),(532,4685981958660562739248),(534,1008927827197288604),(536,15302656096),(541,15436669071),(547,262463237744553761984097697801),(551,4169459613798484131888),(555,508960090381336593),(559,66523205148692),(565,32156158279432902574545803394912750932297896894482),(576,1261038134314082312),(578,1787965337157812228),(579,175926021529617),(580,712789),(584,139103657705574),(594,139103657795686),(597,11275313192),(598,15436030054),(599,16711606324),(600,1139534965237276850),(601,1441221707330674705),(602,47832782790687),(604,139102583488540),(605,2292169806060729590862042806558728),(613,4685981958111478120510),(616,1130507972356915350),(617,111225861386506744732450857),(618,3800421121490753363990),(629,138553499295900),(631,10920927384338698674184),(633,391846156621307929),(644,1148557008704381135),(645,138546787311701),(646,1860056470931300383),(647,105785658223679725256687646),(649,572019281995685929),(650,279793189258058012312113192982),(657,9150589481488032718968),(658,125358687567925),(662,154489907322959),(664,9261089779952412516502),(673,14906410425567597281333),(683,15436906723),(685,72845344585069535083765900),(686,8153843723933021536264),(687,210015244632119),(695,3837202013051022352392),(697,1724939137402593367),(698,4685968447862754172969),(699,139102583701558),(700,5192928280801130306443336580513926),(701,1153061707037786271),(702,76170812710020874381303895),(703,16912687228),(704,631425591254541697852643811367),(706,1867829),(709,8523364151436311257238),(711,3579091739244912386068),(712,2064437),(716,544974042382540825),(722,8412152194057900466201),(723,16644022392),(725,176480139878479),(736,77380587593332083372925090),(737,2031741),(740,563003285104361501),(744,175930383761463),(747,1139542110049312935),(748,5679337159514763458467752835473433),(749,46525130010744942251767831227258888217),(751,1026900988382969941),(752,193520556818511),(753,1261038133911388167),(755,76473450493253093336817872),(761,25233924137),(766,9335065932723589333078),(767,138549740085288),(771,77380661434348274533212244),(772,9408852910117939150934),(773,13577375657532561621039),(777,136353803968598),(778,13503584176538181550126),(782,16912810024),(788,1085494519158710445),(789,1867901),(790,1080995317645164718),(801,1139537711398125655),(806,1139532215585316948),(808,138555175993429),(830,9408956492909435781240),(839,16913186940),(840,9445881515601102069975),(841,2287643984011888607240),(853,139104327958615),(858,17046683769),(863,633901773896662832674883518516),(876,9335137994716411764893),(879,1751936540138848260),(881,10330568524685056909337),(883,77380587593326032367927453),(884,127558718431395),(885,16912449560),(886,1823994134176776196),(887,1842008532686258180),(888,15033376864),(889,1878051627853185044),(890,139103255052384),(891,16912924726),(893,227054990057503),(894,3481897),(895,15089733919008555704326),(896,2150158270771006118234128973406212),(898,3318029),(900,3481873),(901,3514641),(902,6004316231099598000573751083728900),(904,2629943),(905,307042076661112988414421516332),(908,3449113),(910,3514649),(911,3547417),(912,3318043),(913,3416349),(914,3547421),(915,136904231796832),(916,16711360564),(918,3252517),(919,136901479268376),(920,3350821),(922,711652309847171095),(923,16913186869),(926,1139534415615606868),(927,3449129),(930,8707908163812231250052),(932,1121528263039909912),(933,1783483730447679532),(935,1819512527466643500),(936,1842030525603495980),(937,154488296685655),(938,2213847999418284015624),(939,3547445),(940,16711491636),(941,16711491669),(944,154487222747158),(945,2031844),(952,3547457),(953,3252549),(956,3318085),(962,77380587521267887567216724),(963,1139534415614607388),(964,3481929),(968,14942340130748496445506),(969,14610298737421724516418),(970,3318109),(973,80273342496852),(974,1134987379439861884),(976,5172640921855136240223457207820450),(978,3837283093786361233416),(979,153934379556886),(984,1819512527667970077),(987,2555846082063747991168796903096350),(1000,77078356138419626764943519),(1001,9445872508951536099516),(1002,3449191),(1003,13577312605488242499632),(1007,31435871618512959398289416),(1015,3481969),(1021,3449209),(1022,77078356093389130666623135),(1029,4422080338314117699579800034803847),(1030,14130714927699797540944),(1031,1117012568181407864),(1046,463918594066292758),(1049,12214255669),(1050,16643686453),(1052,1148557009375518910),(1057,548888),(1058,170430141227039),(1070,5172640921854877449831331848855574),(1071,1261055727171264537),(1072,1148555357825917087),(1076,77078171666487937311948990),(1080,8264843990133075779605),(1098,77380144848951916751347888),(1107,9335178538108174434461),(1115,66528037576798),(1121,1585329197751640141),(1126,5132068668962635871980456785469597),(1130,13691822245),(1132,9445872508950931800237),(1137,1261055727171215367),(1163,66527433310268),(1167,72544035363768625735065624),(1170,4169401048307872243732),(1176,1867897),(1177,4685968444013859700798),(1178,74959046177398833338679416),(1179,13208332683068834242601),(1180,77380661380295180246335647),(1183,175926021627933),(1185,72845344589573134576918664),(1189,1116972980930379896),(1191,193528878342238),(1220,111225344864159680141066285),(1221,1842030525804879918),(1245,6198808653876867432469),(1246,188023401332823),(1247,1153061707238465599),(1249,9408979020804116619421),(1251,3468379737509561810952),(1253,77380587629366377950445736),(1254,3383639),(1255,2810185),(1256,9445881522749269713084),(1258,3383607),(1259,2547993),(1261,279253415144636436),(1264,2629913),(1265,1261055728110739476),(1266,1720444884228038718),(1269,1265559328744988697),(1270,131956831748201),(1271,1008928926910218396),(1273,139654889193525),(1274,77380587593326032837787810),(1275,1148557009039925468),(1276,3383679),(1278,4685864846374794895368),(1279,711638566623150140),(1280,1148557009912430812),(1283,1067421288924741716),(1286,77078356169959117942071416),(1288,1148557009912299708),(1291,4685981958111478136912),(1292,463918594066292761),(1293,111225640025578959729721392),(1294,631425893485978639896442847391),(1297,122414069709916001290829830),(1298,72240364846641241030844457),(1299,3514721),(1300,633901773896608808174005895252),(1301,176478126587984),(1302,4169419057209629024276),(1303,84120693014568),(1304,1153061709319864508),(1305,14906410421715883859997),(1306,77380661434356521609445582),(1307,1148557008301686972),(1309,30239791300639),(1310,67101249760377172994998414),(1311,77078356138428422857965727),(1312,61151627840759840220177423281523654704),(1313,9445872513899069612189),(1314,9445872508951536042172),(1315,1153060608666992819),(1316,193520556679197),(1317,463924094242054224),(1318,262470492037476332793191841836),(1319,175930383654953),(1320,21476401200),(1323,3416373),(1324,9445872508950931939516),(1326,1148522920622260386),(1327,572017632124321840),(1328,12101573076292473487368),(1329,3383655),(1335,66528037273641),(1336,136894835228696),(1337,136892821962776),(1338,69822679744550),(1339,170432825581606),(1340,14906410425567597264951),(1343,3514697),(1345,193521630584924),(1346,2515281262251981731506388558430236),(1348,4685936918815998140457),(1350,9335137994716412084412),(1351,572019281996005463),(1352,15301845092),(1354,1261030437598470149),(1355,3449161),(1357,4169432588352093732872),(1358,3837359668177857462280),(1359,175930383720496),(1360,1153061709319880926),(1366,9335097462319832735908),(1368,1139514621721690274),(1369,17046683701),(1370,227052842434582),(1372,14362001461),(1373,1010265461698437987236542169117),(1375,572023680109625399),(1376,14906410425567597223965),(1377,125354526810136),(1379,1139514621251829917),(1381,3514711),(1382,1657456611449176161),(1383,10200981528),(1385,10201571352),(1386,23689936956),(1387,436900847075967036),(1391,1396163716931960863),(1392,122113314206249756458860573),(1393,9334863232799689334808),(1394,66498484090639526938181777),(1395,175929444253737),(1397,1153061709319880894),(1398,77077212197062438848536726),(1399,175925887311889),(1403,13577312605488242360361),(1404,6715317457704702353462),(1405,1148557009375502556),(1406,31435023104310517017395208),(1408,1017933926738911410),(1411,103912372101158),(1412,3547433),(1413,3547447),(1414,81921736777753),(1416,194070715285591),(1418,9335137996365679403184),(1420,227057674412070),(1421,1148538315932745878),(1422,11990775497364351410180),(1423,9335137996365948010660),(1424,262463237855234218180017823750),(1428,3023201),(1434,1157562001888608368),(1440,1860056470931300377),(1441,180871340654600),(1442,3579082725447514095624),(1443,15034138649),(1445,93695551328666361425813529),(1446,176478126571600),(1448,16912449589),(1449,12214837302),(1450,1148557009375469775),(1451,15301509173),(1452,15033172021),(1456,1144014372185038888),(1458,4169180355983011160084),(1460,17047715966),(1462,10920940892388331929625),(1463,10920981424784978264089),(1464,6715317487940734992405),(1465,12101573076290661195793),(1466,72845455265533977341075592),(1467,1720444884228038750),(1472,711616575517696023),(1474,9445881522747591868575),(1479,876598),(1482,463918594536169494),(1484,2064505),(1485,9445872513900143747260),(1486,1080990362929848404),(1490,12101573076290526912520),(1491,1085494519158849702),(1493,7342659925882862485639),(1497,572004986129932319),(1500,3394583752915957219336),(1507,1130533264211607716),(1508,633902378470199082677146239135),(1511,1153061709319749822),(1513,77380144848943670346965168),(1514,14647012062339038109700),(1516,13208364209916567019561),(1518,1720444883154198590),(1519,1139530566855147724),(1520,1139540462862303411),(1522,1585320401255964703),(1523,1072087508416986776079123554312),(1524,175929444237353),(1525,16644866132),(1526,968373436358566035),(1529,14093884491595690663998),(1531,572010485097603134),(1532,1396149973036507155),(1533,1585336894333083677),(1534,1585336894333083733),(1535,9445881522746920779935),(1539,5132068656567198261872026637025328),(1543,7464798320405253933127126865420336),(1544,1148557008301646014),(1545,572010484359102495),(1546,14942159953224739758086),(1553,7464560636522284730386103480942672),(1557,76473708756679523212951740),(1562,1148550411634647175),(1563,1148557009375576286),(1564,9445881522747390484639),(1565,1540300898462031959),(1566,1148557009375445182),(1567,15053034108739421585474),(1568,13209454081026391023695),(1569,153934379556884),(1570,170427993546777),(1572,9298163434072474353694),(1573,10920940888539839889433),(1578,210015244607582),(1583,1720568580225638479),(1584,207993875794555024665588318212),(1588,10920940888539839766533),(1589,15301812324),(1595,7932955736241568268447),(1596,175925082054687),(1597,1396146123605008409),(1602,1148557009375428796),(1604,1819512527466668073),(1606,1148557009375109293),(1608,136894969708568),(1609,3837202016899514548232),(1610,119688342092277903713206338),(1611,77078356138423475190014114),(1612,25703202876),(1613,16643981413),(1614,279256163923689480),(1615,153933305790481),(1616,9335169515514481582200),(1617,1139540462862303419),(1620,227053312335894),(1621,1585320400517718047),(1625,9445872508951535780027),(1626,77078356174462170967818414),(1630,193520556818449),(1632,1139543212379906212),(1636,69825498415135),(1637,122408425186410819356295234),(1638,1148557009174143191),(1641,5192928280800835009900675947815069),(1642,238048428613670),(1646,227056064118871),(1647,196820165517391),(1649,202866405638224),(1650,34156213156237184021954608),(1652,8892375604550803300525),(1653,12101532543344930578500),(1655,1585320400987488287),(1657,77380661434356521609183406),(1659,9445818464107209556049),(1661,227054990180374),(1665,123314344747336099095494722),(1667,1148557009375502524),(1670,548917),(1671,3579051193654126551065),(1672,8120721449),(1674,77380661420845722727334094),(1676,382836208453279769),(1678,126457864577158),(1681,5172633491494854327299237135769750),(1682,175925551824927),(1685,9445881516150320652447),(1688,25233924209),(1690,8191322758109539254407),(1693,9445881521099398504670),(1694,1396149423549374502),(1696,76473265944715673285705885),(1697,1148557008301441183),(1698,131956831363177),(1699,9445881514501254660255),(1701,1697904892972556313),(1713,131957436235919),(1719,188023401275414),(1722,77078356138405333248000157),(1723,163286000001062),(1727,1148557009912447198),(1729,500916249433740747871160036878566971506754),(1731,77380661434346622716108958),(1733,1148557008301383839),(1737,1157562001754292308),(1745,85765463941141),(1747,103915929854108),(1748,119687567288493311217205314),(1750,1148550411634647206),(1754,11474343214599618478088),(1755,1396172513494884393),(1758,13691822229),(1759,1540282755446136851),(1760,860291444757594268),(1762,207262103035942),(1765,3837202016899514548249),(1766,1697926885419704361),(1769,1860056472676524094),(1770,1661898089072222270),(1771,314470926191642830307269787696),(1772,10920940892388331913241),(1773,4686017987458655248425),(1774,126457663250599),(1775,572019281996030046),(1776,572019281996030039),(1779,270242368672964628),(1782,2150098843603716468584700197396484),(1784,1720444883556900943),(1786,262463237744567271133242507268),(1787,10330559500991047294984),(1788,210015244632123),(1789,12101532530699741241369),(1790,13577312604388730732585),(1791,15089828501747556081668),(1792,13429788191944442781740),(1795,2292174755704676234238832788545585),(1796,2555858464788871334371309776289822),(1797,21476401212),(1798,1819524075560099884),(1808,108202919607636518030991401),(1813,508939744919584785),(1816,1387137825308483604),(1817,14093884491595489198127),(1822,1085497268072390852),(1828,1819512527802261548),(1830,111225861386504545709457449),(1831,1035947774888738918),(1833,981897982156013608),(1836,1148522919883980959),(1844,9445872513899338105005),(1851,1040457421158785193),(1856,77380587552798587014054061),(1858,9371648620262064889941),(1864,76775645027646455489609894),(1865,9150287705672744869909),(1867,9371648634557662142485),(1872,31435871731111196889497625),(1875,508960090515554321),(1889,138550679609398),(1891,138553498271829),(1893,125359358738517),(1895,9335169517714511872120),(1911,125355600551976),(1913,34156213174255431157792848),(1919,12101532540045590077457),(1920,1153061709319626942),(1924,15680241429891131383856),(1928,9445872513899338244253),(1929,32039855016569794759639046),(1931,6862963503626974257287),(1932,1139540462795194525),(1933,9150287688079015387221),(1946,616563357282479176532825481270),(1947,41210530509533317509903960959219826808),(1949,9445818463007429484711),(1951,77380144848956864553672879),(1954,1139547611097505980),(1959,202864056565808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751470 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b403b85190671 0x146407b4077813a 0x5b402785530a3e 0x5ac3c381ad00ee) (w 0x2e544ad404f82a2 0x4cc1a686431232 0x3240ce895501fe 0x15140b1815b0556)) (q (w 0x6b429a809d009e 0x2e2027c05d057e 0x60456380270142 0x258c0d888a70116) (w 0xc0c340878502be 0x153c22d854502c6 0x1e1c0d688b508c2 0x9e027815102d6))) (q (q (w 0x1b444b1866900b9 0x6b40b587870aa6 0x2a3c4ad4027804e 0x14644b389550c86) (w 0xafc01384f10a3e 0x5444b0853500ba 0x13e1a08224804f 0x89202ec2cf0449)) (q (w 0xb34112407781f6 0x32617c82248173 0x89207bc2ef0449 0xac411240f985e2) (w 0x49615f834881f7 0x892099c2b30449 0x764112413d867a 0x57e0ee822482a3)))) (q (q (q (w 0x78a0b1c1e10449 0xb24112416d857e 0x60e1a282248303 0x8920c2c3430449) (w 0x2fb411241879562 0x66664b8224832b 0x8920cecc8d0449 0x334c11241b38fa2)) (q (w 0x73e2eb8224837f 0x8920ecca430449 0x1b6411241db9386 0x78615f8da683bb) (w 0x3c20f1cd870449 0x39dc11240f1857e 0x7ae506822483cf 0x8920fbcbc90449))) (q (q (w 0x1e8411241ff943a 0x81651f82248407 0x370201dc03b0449 0xafc3214213857e) (w 0x87e15f8ae2843b 0x892118c9f50449 0x33a411242338676 0x20e0418224849f)) (q (w 0x89200fc01f0449 0x18a411240a7814e 0x956002895a844b 0x15c41d4426b92c6) (w 0xa565a18a6084f3 0xa9e16d83651bd9 0x17ac32984050ad5 0xb5c1b082a6855b))))) (q (q (q (q (w 0x29d20e4c1cb0392 0xa52153c1f3050e 0x293407380690742 0x27e45fc80470372) (w 0x13d427f859b13aa 0x6e630184511266 0x2a0c31b898b187d 0x1d9c3df87eb070a)) (q (w 0x24cc14784ff0372 0x180c2cd82a7089e 0x22420dcc45106b2 0x25a14ac88f004a) (w 0x21745a5851b058a 0x144b8896d0526 0x944b642a786ae 0x4cc33042b184d6))) (q (q (w 0x1c4463d42b38d0e 0xaee1468040856b 0x1c6403642bd9d9e 0x1b63b3876b139a) (w 0x1b41c283311c19 0x130427d87910f26 0x30540c8406d899a 0x38343a588e3090a)) (q (w 0xcc45278a9506a6 0x1b42d5852d070a 0x126c4b1406d89f6 0x259c6a1888e8323) (w 0xafe1a6835906ae 0xb1634285210d71 0x142a163c59f0cf1 0x7bc6e242c9804a)))) (q (q (q (w 0xb3e196817c859b 0x132a16ac49b12e5 0x218456342db86b2 0x19fc34f86a101a6) (w 0xb7e14b844e85bb 0x4fc170c6751921 0x7bc51d42ef92e6 0x93432542f18526)) (q (w 0xbbc394424d95d6 0x199c4aa42ef92e6 0x15a412d803885f3 0x80448d403983be) (w 0x1645d541df8536 0x17b40af856a80b3 0x1a6c79f81868403 0xa6e389864084b7))) (q (q (w 0x295c0b9801d0585 0x57c02e401d8e46 0xbee281836282e7 0xb3a17ecc9913c9) (w 0x23a208cc3570232 0x59447a84951bbe 0x12ac47282c911ce 0x18e412483828603)) (q (w 0x1b3c4e54303851e 0xc4647285ff060b 0x23d2180c30111e6 0xc0405a43198cce) (w 0x14842fa8e528603 0x3740378a010a4e 0x22940b288f50c3a 0x1ba180c30111f2)))))) (q (q (q (q (q (w 0x1be2ff88a5019a 0x38ca066c0050169 0x1dc0c4431b86ba 0x1418c41898116) (w 0xc06472830111da 0xe2219cc4110185 0x140448b84171c0e 0x289c401877109ee)) (q (w 0x360a19dc6791002 0x340c16d433d882e 0x239447088ef0ea2 0x9247a787d685b7) (w 0x180c2cd82db051e 0x9246ea86368493 0x166c35488df16c2 0x92622888ed0c06))) (q (q (w 0x92612482f311c9 0xb6e47284ff0632 0x23a4179c4950169 0x33418082db0683) (w 0x1fbc513833c85b7 0x1a346fc8813102a 0x114427a84ff0c3a 0x239447082f311d2)) (q (w 0xbce47686030b36 0x166c1ae82871bad 0xd04476833d8c06 0x3342ac82f305b6) (w 0xa1c31f42db8602 0x23cc188831885e7 0x23ca16dc8e505b6 0x37447a8afb01a2)))) (q (q (q (w 0x13c416d88f90c3a 0x1d2188c8a50602 0xb5c08981170ae2 0xcec07c88df05b2) (w 0x41c360883d069a 0x13146c187b70c02 0x289c3f78311097e 0x1ffc585871f14fe)) (q (w 0x114469888031002 0x37447989ed11ea 0x18743468afb0cfe 0x156447088a511de) (w 0x23b423d830109e2 0x239416d88f9019a 0x1fe45318cde80eb 0x37447988f51a62))) (q (q (w 0x23b427888a515f6 0xc0416d88f9019a 0x23a203ac61d00ea 0xb6c47c807500de) (w 0x1be47280df11ca 0xc64472849501bd 0x4c4249407591ca 0x10340bf40cd88de)) (q (w 0x2a0a06fc4eb0822 0x177430086371652 0x141078d7f13da 0x149c228816511ea) (w 0x76c0c18e5311e6 0x1bc25e84dd09ca 0x239c47b807511d2 0x41e47284ab0592))))) (q (q (q (q (w 0x17c29581b504d9 0xabc0a48a35030a 0x1c7c1f28415080e 0x2a0c34887cb09d2) (w 0xf7c40f80050c66 0x20f425e88e51376 0x44e47486c30932 0x17a40c3861f0499)) (q (w 0x44c47985c51736 0x1d403788a50d86 0xb2447388f70cfe 0xc6408388e50956) (w 0x922083c21511ca 0x23b43018df9067a 0x1fec69888f5000a 0x44e3df87c313f2))) (q (q (w 0x2d433b8215145d 0x27e427f8b76822f 0x23cc54187bf0226 0x41c47c806f097a) (w 0x23a405a800511da 0xc4c2e8406f80ea 0x44c0c188628227 0x60446f856b0736)) (q (w 0x17147a284af0646 0x45c41e806f0bd2 0x41c47c8215016a 0x1d447484ab11ee) (w 0xbcc526406f91ca 0x3bba03ac4ff0a6e 0x372037c8e500de 0x1b0c3488a35085a)))) (q (q (q (w 0x137c06740b5800a 0xefc2ab82b31602 0x6cc0f1861706ee 0x145c5aa8ccd0332) (w 0x5626c8014819f 0x393a083c4df14b1 0x142089c80f000a 0x9413581911432)) (q (w 0x368c0788846822f 0x4c6508883481e3 0x21b44f18b210709 0x1c5464f8827004e) (w 0xb440658ca90ece 0x9e012895d0222 0xd341ac8b8512cd 0x3a841de81f3004e))) (q (q (w 0x142013c025076e 0x199402041658936 0x4c20bfc75906fa 0x2ecc27989670646) (w 0x9c26a888f0f0e 0x1b4401283b70222 0x165424d80511572 0xdf402080050562)) (q (w 0x9e0bf866902fe 0xc340028a190561 0x9c037804100a2 0x4c408b82d48263) (w 0x28da013c02700de 0x9a08bc5090e7a 0xedc71041319262 0x194c30085b90922))))))) (q (q (q (q (q (q (w 0x209c36984650c9e 0xa4c14886ab140e 0x4c42ac868d04fe 0x17cc3fc8a630b6e) (w 0x9415f417f804a 0x200c3b8817f0712 0x324028417f8be6 0x6ce4b3821d1682)) (q (w 0xafc1c18323022e 0x200c3b887f90a6a 0x1cf20edc0250cf2 0x1b4c5468b9b0002) (w 0x28c42fb82348003 0x78e35a86c70a3e 0x1ad430086c71a8d 0x7ce1a6835905a6))) (q (q (w 0x124435586d30b81 0x9445a859f0b62 0x142439e8a28841f 0x2f7a10ac67f0c0e) (w 0x104401587850242 0x79c1198295155a 0x259c10e850d02a2 0x258414b8827042a)) (q (w 0x14d42aa85bd0b82 0x48613f8025116a 0x76c09086c70365 0x9433c87f90a6a) (w 0x19e40f987f88243 0x258412881e28367 0x3fc02880010356 0xe146b78d4b0646)))) (q (q (q (w 0xedc42282950366 0x2c2c4e681210922 0x19e440187f90ee2 0x4c40bf806f041e) (w 0x4441ee4001804a 0x33cc0f086a28243 0xc5c258417f8cfe 0x31469d83770aae)) (q (w 0x203c02089ef187a 0x234c15e82bb1942 0x17a420986950d32 0x3ca020c2d10be2) (w 0x211a079c3f10dda 0x14412341ab8cce 0x19a400f41b388f6 0x3de07b806e83b7))) (q (q (w 0x1b7a0f1c0710add 0x24620f3c103021a 0x3c6c13541f395f2 0x25da107c56d000a) (w 0x246210ac967004a 0x19d4135421d8cce 0x91e336826a8467 0x1b3c2b286550d41)) (q (w 0xeaa124c5e90b8a 0x96a128c20d05a2 0x171418285fd08b2 0x9c45c85e90492) (w 0x83433b82ef04a2 0x25b428989708493 0x1714013426d800a 0x19dc01342958cee))))) (q (q (q (q (w 0x179c6598266804f 0x92422c825b0496 0x17a418285fd04a2 0xbbc45c86a9004e) (w 0x83414a86cf0cee 0x10840134249800a 0x9e367824912ee 0x1bc124c75b12a9)) (q (w 0x2ae42574027804e 0x9e013891b0497 0x1d52128c5250b49 0x127a133c0e700ce) (w 0x9e013867705de 0xe1a14ac1811e89 0x50c524806917aa 0xabe38e8a270292))) (q (q (w 0xac61f283ef09d1 0x1c6a054ca970151 0x2d940a485711e12 0xa4c2ce8073124a) (w 0x22440ef82a68567 0x374059851f12d6 0x19dc17788491172 0x1bc013826d12ee)) (q (w 0x1452059c24b1236 0xd344b8829303be 0x9b44bb86c31e02 0x9c002896d03de) (w 0x92c48d80b30bfa 0x1bc33b82ef1092 0x7dc113896a83bf 0x1ae41a6860103be)))) (q (q (q (w 0x25543048f010cea 0x22e405984df0bfa 0x9b44bb86c30cfe 0x1bc013800512da) (w 0x2122059c24b1236 0x20425d41df84a2 0x20622880731b96 0x167433b82ef1092)) (q (w 0x7bc13689770526 0x246c037800512da 0x25c405989690496 0xa4c0404027804e) (w 0xb9478881248103 0x15ec1178237012e 0x1465a8f0107a2 0x9a04bc6c30cfe))) (q (q (w 0x203435740278492 0x4961ac82fc8167 0x9c113c2f912e5 0x5460a8806e846f) (w 0x48e09181291295 0x20c2124c33515ad 0x21ec3b881af090e 0x92e10882490f96)) (q (w 0x1b1464280411461 0xd5c12540418afe 0x11445158d248497 0x20c2128c9af0526) (w 0x121c13f807b1286 0x1f2c43d87711a4a 0x131c12582110492 0x1ee1ab82510082)))))) (q (q (q (q (q (w 0x13c403d80f91251 0x1ee295889d0cfa 0x1ec108c0c900dd 0x1040f5892880f7) (w 0x117440740418afe 0x1062d3804083d7 0xa4c3eb89bf0711 0x3243f7806f006a)) (q (w 0x15043e587c50ee2 0x131c36e89af08a2 0x26044b1807b0d1a 0xa4c1a68c068493) (w 0x2740378035033e 0x1314704424b8192 0xb7c22b8ea7097e 0x2bdc38587f284a3))) (q (q (w 0x1b0404c8601015e 0x1c4128834d033e 0x1144354806f006a 0x92c41880c9052e) (w 0x4a44d1813f1086 0x15fc33f89af08a2 0x258c03d80410492 0x227417784971302)) (q (w 0xa4c603407b829a 0xd5c064806f006a 0x9242bf867f00f6 0x24a402089af08a2) (w 0xbbc24b898101f2 0x255c27e888e806b 0x1ee39789628083 0x1d4204cc1ef15f9)))) (q (q (q (w 0xe141c583530512 0x632064ca4f1316 0x16c44cc412987fa 0x199c4c0414d8b36) (w 0x9266e987f8831b 0x2742083c6d3020d 0x149c172424b8cfe 0x199c49442518a42)) (q (w 0xa9e2ef879a84db 0x6c42e286e90759 0xe4c3cd866711a6 0x35415342bb875e) (w 0xca206ac79d0576 0x4406a42bd824e 0x156365805481ab 0x7da15fc0051a29))) (q (q (w 0x13e41d941f78d8e 0xb56002886885a7 0x80a00ec0ed0039 0x1b141264203895e) (w 0x70e0e182dc849b 0x33a12dc69d04b5 0xbfc03740cf8d8e 0xb6e2e5806e85b3)) (q (w 0x1ba151c2a300dd 0x16f403742dd8b8e 0xbce17a806e85bf 0x1ba14ec29d00dd) (w 0x1e4037407f80fe 0x7ee0fd806e80f3 0x1ba0ebc1d700dd 0x8a403742f58eb2))))) (q (q (q (q (w 0x81e106820680df 0x5b2104c20d0411 0x834154416d841a 0x83610683aa8453) (w 0x712040c5b50101 0xa9c2f485630b8a 0x1e6c0d882bb0732 0x5442b341c58f3a)) (q (w 0x1e6c33681c4854f 0x81e1388206838b 0x9c623d80010de9 0xaa61ba862505a9) (w 0xaee4d180051329 0xb56151829d0475 0x73217ec67512c5 0x146444741cd8d8a))) (q (q (w 0x27410442ff92aa 0x30c02480be8603 0x1cc14987de8093 0x12244ab40bf8b36) (w 0x56478b81c48187 0x55e0cd819f02ae 0xb5a0acc9d51b6d 0x1aba0cdc2891c92)) (q (w 0x2f4a16bc35d0c1e 0x22542494305885e 0x61c20380bc861b 0x19fc2f7824b0d3e) (w 0x148426e83be817b 0x1c00680d48623 0xc16182830c81ab 0xc363fc8a6317b1)))) (q (q (q (w 0x2400780130389 0x3e26f84d90013 0x158c58f8b1511a9 0xdfc18a865505aa) (w 0x17a434680d5148a 0x3c1df401385ba 0x236417140318062 0xb8e3e98b1e85ab)) (q (w 0x35416e815104b6 0xdc0b640d58d1a 0x17a400f80a6806f 0xc06050830082db) (w 0x1592189c51b0011 0x348a18ac5f703ae 0x3da18bc52b06e6 0x30c4b443198cd2))) (q (q (w 0xcd633482108653 0x2219dc6770946 0x22017c15d005e 0x382c608433d817a) (w 0x23c04f82e48683 0xb92024c0490182 0x126024846108b6 0x200c3b883411731)) (q (w 0x23e19d8d450cf2 0x18e4511828715c1 0x177448c8bf903ea 0x3dc1a686010f0e) (w 0x30446668a370d42 0x25744b286c70cfe 0x1fbc3318961125e 0x1dc4585871f14c6)))))))) (q (q (q (q (q (q (q (w 0x19e440187f90ffe 0x23c1918497108e 0x256c6a2833b0cd2 0x3dc48c408f8cce) (w 0x19a45cc89550002 0x23e19d8667011e 0x27e1df8b55001d 0xc44172c5ef0011)) (q (w 0xa3400780128623 0x27a067c6cd019e 0x33a04fc5170d9a 0xcec0478b990cd2) (w 0x33ea047c667116a 0x24645cc8d8b1702 0x211c1638d4b0ff2 0x23c4aa83b7066a))) (q (q (w 0x23e19d866712b6 0x32aa067c5ed0e89 0x137416a433b8892 0x7346ba80090a42) (w 0x7620e6c6c5051a 0x340e241d98cfe 0x2bea003c011000e 0xb14004400d810a)) (q (w 0x4614686c5017a 0xc628b86c70061 0xb163668b550679 0x19a4047801f1261) (w 0x1854095850e85ab 0xa1c2ee86370856 0xaa40c38a411856 0x289c3f78c45111e)))) (q (q (q (w 0x1ffc25e84f11616 0x34445b88031002 0x19dc22885b11a62 0x23c2b680070d52) (w 0xb5448c847b12c2 0x199c4ab8335108e 0x3465cc86690cfe 0x34606886770939)) (q (w 0x34400380311731 0x12d44474031811e 0x5408b87fd0646 0x258404780070a12) (w 0x255418c891901a2 0xc65cc86670062 0x24c2068c0111731 0x2e640478031001a))) (q (q (w 0x223c1028b98801b 0xc0405540318df6 0xc5c0ae819f09a2 0x822047c373026e) (w 0x16436082ed04ea 0x2ae139820880b3 0x1f7457b8e010c71 0x6bc57241178c02)) (q (w 0x5762fa89f68257 0xd3401481170d81 0xa614983890662 0x230c19d8be50bb5) (w 0x5ce0278172822f 0x762102c1331601 0x11d46fd41d98d8e 0x9ce2288a830566))))) (q (q (q (q (w 0x1fbc5378323181d 0x19e440087ff144e 0x258414989570b66 0x199c4b2867f001a) (w 0x1cac38642878cc6 0x79e63481e70282 0x52154c2931a49 0xc8c1a68a371e02)) (q (w 0x200c3b88be90712 0xa4c36385b30cf2 0x199c4b0828712ca 0x14c0554015801a) (w 0x56331801480a7 0x2ae6d68c35040d 0x341c008861f030d 0x21b41a6893e8023))) (q (q (w 0x1c0e68199187a 0x199c48c80151732 0x81e33c88030ee2 0x259436286690179) (w 0x198c3338015000e 0x81c29385210012 0x30dc300830c817b 0x3433c80151732)) (q (w 0x8f41ab82cc840f 0x199c3548679040e 0x199c4ad80bd001a 0x30e402089bc817b) (w 0x25544ad80150d8a 0x19e43fc89cd0cce 0x199c48c8b99017a 0x33bc1528cf68083)))) (q (q (q (w 0x121c2f8888f104e 0xdac35b8a5d06e6 0x81e3628007069a 0x19a430f894f0461) (w 0x2594362820715d6 0x1dc43338015000e 0x19e44008a271006 0x10433184f1001a)) (q (w 0x199c4aa89571232 0x5840044041817a 0x24e409983210496 0x67435f81871cb2) (w 0x19fc3628d2b0cd2 0x1bec4478015000e 0x255433c87f90082 0x1065cc8667017a))) (q (q (w 0x1fe402084f119b9 0x256c05e89550cf2 0x73443640418cce 0xd341038955127e) (w 0x1b1401d88391542 0x289c5cc8617000e 0x19e440188010ee2 0x540208957001a)) (q (w 0x255201dc6671232 0x185c333800701a2 0xc433480150082 0x1c33c87f90cd2) (w 0xec0208667002a 0xb1428881988063 0x5400386691732 0xee33389190062)))))) (q (q (q (q (q (w 0x223c0ff89390e79 0x67404f895515be 0x3400381ef0cd2 0x200c58580150d9a) (w 0xb12020c66712ca 0x1044ad82cb0cd2 0xc4333800712ca 0x198c01d8679002a)) (q (w 0x16b40ed89588063 0x3401885a112b6 0x20e45cc403b8cce 0x16b44ac803b0156) (w 0xc42d0895b002a 0x34d2006c667001a 0x1fc0d84031826a 0x15c249403b80f2))) (q (q (w 0x6bc4a140419bba 0x1e6742896680af 0x1fe2e9855f171d 0x2204fc4511c99) (w 0x65c294817b0ab6 0xd1c1b780a10382 0xaac0d28137158e 0x3241f140a1800e)) (q (w 0x55a055c4f50896 0x1c045808d1cb2 0xa341888a008117 0x8fa046c0070d9e) (w 0x335205ec7710eae 0x1acc52f881704c2 0x3261ac84ff0c22 0x13fc222860d1265)))) (q (q (q (w 0x1f2c3ed8c4081a3 0x14fc4c58ad4826b 0x13fc22280c90f6a 0x3261ac8a8509ae) (w 0x32f419583250531 0x1dc451383850712 0x13d45ee8817102a 0x1efc4fc8df082af)) (q (w 0x58622284ff0a7e 0x4d43ca87710455 0x281a09aca8509ae 0x24310864b0ce6) (w 0xfdc175888f0556 0x3440ab80c90572 0x9ac4b3895d06b2 0xa740658919011a))) (q (q (w 0xb6c37382f304be 0x1a3425e86330d9e 0x1c17e867502d6 0x1f2c02d8aea811b) (w 0x1144779853f0c02 0x13c419186c312c2 0x280406e8a110bba 0x285a02dc00712ce)) (q (w 0x326228813509ea 0x2462059c4510165 0x2cc1ac813585e6 0x24bc4ae80c90802) (w 0x2584135816b0d1a 0x1425e805b173a 0x2ce33a82fd011a 0x326135859b12c1))))) (q (q (q (q (w 0x2ca0abc59b109d 0x23633a808d0192 0x2ce2e882af0edd 0x288c38280c7010d) (w 0x1c9405e822b0286 0x18c03487710e3e 0x38ac29f84230f96 0x18e228832d01c6)) (q (w 0x23443d84c912c5 0x37429082e4810f 0x326003828d1402 0x368c06480b312cd) (w 0x21b44ae8847065a 0xb6406581f30cea 0x84a059c4bd05e6 0x1b0c128817f0bf6))) (q (q (w 0x1450080dd1422 0x4940f9417b800e 0xcb44b0826b00f6 0x2cc0bd807910da) (w 0x2340438675097a 0x37e4121807480f7 0x1d9c3b689f90fde 0x13342288063056e)) (q (w 0x258403d859b0982 0x21b4135895d125e 0x5ec03c8675173a 0x1404684bd0166) (w 0x3240bd4063810e 0x18e031859080eb 0x15e432b804109a1 0xdcc09b813b0d7a)))) (q (q (q (w 0x1f2a020c6c9000a 0x1144609407b8582 0x1c7c07940878526 0x38c414d408d8ee2) (w 0x1da43b68a570fde 0x181457b40b38526 0x16743b680b30fde 0x1b0c78882508167)) (q (w 0x496003867f01ba 0x195458f80370ac5 0x3ca01bc5e906fe 0x2c245b780db0086) (w 0x1fd439787710e3e 0x16c289809f1232 0x1674149892f12ba 0x4945ab404392c2))) (q (q (w 0x10c4b240f392ce 0xbf43378063097a 0xacc39740438466 0x3cc4b085131232) (w 0x2932079c4bd12ca 0x14dc18d8df9066e 0x2cc4fc8a570892 0xe2c51687670ed2)) (q (w 0xa4c26684c1065a 0x24bc4b08b9d10da 0x259403a807912ba 0x18c25e804301e6) (w 0x8cc17e80050cde 0x3244b340438cea 0x4dc298407592ca 0xdfc79d832313fe))))))) (q (q (q (q (q (q (w 0x25645038f450b8a 0x259436786e7041a 0xbf402180750c66 0x19cc25e80630cde) (w 0x18e17e8499000e 0x19543418e810475 0x3d142e2837f03c2 0x259400386cf12b2)) (q (w 0x19bc03184bd0ce6 0xda021c04305fa 0x10201bc6cf0b8a 0x19d402140418a56) (w 0x18e252897a8087 0x19d4021849512ad 0x1d6295808e8087 0x23e22d84610011))) (q (q (w 0x258a059c51304d5 0x278462140438086 0x19d402140f38712 0x10ec68e80ba8087) (w 0x2b340e48276824b 0x289c08b413b83de 0x3742fa8250822f 0x276a0bdc0071402)) (q (w 0x63c29d417f8212 0x39242a1418f815e 0x178c08180690dda 0x11440c980bd0292) (w 0x2a0c3e5871f0ee2 0xc3c0638446817b 0xe2c0c9814904c6 0x38c1c2814502ea)))) (q (q (q (w 0x112c2a040c7865a 0x2f543b78c95144e 0xd640be838515ae 0x72c0a98700828b) (w 0x1c8c3aa817502ee 0x52438b8a57066e 0x14c176415381c6 0x14e21d820b0cbe)) (q (w 0x2b1a0bac0070475 0x1c52e417d800e 0x61e00381868327 0x6fa0cbc0070d7d) (w 0x1c6a04199800e 0x6c60038368833b 0x80a0dfc00703ed 0x1c0fc41c1800e))) (q (q (w 0x76e00388cc8393 0x39620f0c0070471 0x1c15241f3800e 0x31600380c483ef) (w 0x3720fcc0070499 0x1c12d40dd800e 0x2d600380b483ff 0x420e6c0070399)) (q (w 0x14c0cf4007800e 0x14e2228cea8023 0x114c038818f0701 0x17a478c418f8522) (w 0x1c940634203931e 0x6e409a40c78eae 0x256c497895d12c2 0x19d417e8005108e))))) (q (q (q (q (w 0x2acc17e849516b2 0x14159895a826b 0xa0c17d811e8373 0x1fbc24287a70276) (w 0x2c2c38f8b0913f2 0x1f2c3df87c50776 0x1cc5418ce51536 0x6e407380db08a2)) (q (w 0x2574497895b07a6 0x211c4b08005173a 0x4dc00840db8cea 0x2ae4f080aa8023) (w 0x12545ac847b01b5 0x259c07582b281b7 0x216c4ce89851366 0x14021813501b6))) (q (q (w 0x246206dc2fd092a 0x257449782f3017a 0xbf4021867512c2 0x18041918c22817b) (w 0x149c1a68aa1070a 0x19343b887ef1e02 0x2a0c02d87cb0f8a 0x256c2cd86a90d86)) (q (w 0x7944b08451000a 0x10c05e8da301d6 0x11ec17080db05fa 0x17dc0e1405b85fa) (w 0x2ffc29581f3016a 0xbcc48e8d191126 0x212c76586c312ae 0x255c763849512ae)))) (q (q (q (w 0x36c17e849500b6 0xacc149807a80b7 0x1cc4ad89611506 0x2f62fb81f280f7) (w 0x141e9867500f5 0x1dc45288aea80f7 0x150467287cb0c02 0x11ec03d82e081b7)) (q (w 0x10c24a805b16b2 0xbdc48c405b85fa 0x47e005899a80f7 0x16e17e849900b5) (w 0x3d1209ac2f31065 0x1a464e40a18142 0x25744b38359028a 0x4ee33a82d10196))) (q (q (w 0x39c4ae814512cd 0xb44065813b01d6 0x3d141978b5081cf 0x4d4073c0e70646) (w 0x4d6567849516b2 0x1cc2c780ab0291 0x2ae0398b45088a 0x368c44780a1104d)) (q (w 0x343405540a181d6 0xc8c66483f50142 0x4d41068ab31e8a 0x2aa050c0e7171e) (w 0x19bc4a6896501d6 0x39c5c780a116d2 0x1614567812f026a 0x28602d82fd0086)))))) (q (q (q (q (q (w 0x3fc58d80030795 0x15ac4ed84e9075a 0xa8c0eb834d055a 0x17a414680c517fe) (w 0x223c1ab817e81cf 0x3c433a891901ce 0x17a40fc861f02fa 0x1b2400280c91e8a)) (q (w 0x164417982db0a6a 0x112c0a940c98b0a 0x63c1cd8dfb00a6 0x1e243b787cb0ad6) (w 0x1c7438f81c70e12 0x168c0a487550e36 0x24bc447886d00e6 0xc8c078867512b6))) (q (q (w 0x147a285e9039a 0xb445c780410b8a 0x16142c880c9041a 0xbf4021805b0142) (w 0x126456782fd025e 0xc040cf404185fa 0x2c4455d404385ce 0x1a41108dff1b52)) (q (w 0x135426681050f4a 0x14e1db845101c6 0x5241108b11063d 0x41407184fb0ea6) (w 0x1bfc2c7405b89aa 0x1a622582b907c6 0x1a461d808d0f59 0xee44e38a9d020a)))) (q (q (q (w 0xb4c1db82c909f6 0x37d2034c0730b46 0x1f449a408d86a6 0x114c1488c1280fb) (w 0x55426081768143 0x7439682c303a6 0x1bb43a580ed0ce6 0x1c841aa834f051e)) (q (w 0xe141c58dbf0236 0x1d5c39289cd14f2 0x1f2c3e087bf0ee2 0x7619684510a7e) (w 0x262064c2ad019d 0x36da04cc5a3076e 0x37844dc40cf9b6a 0x144ba89b11336))) (q (q (w 0x21d46f0887e81cf 0x44426a40eb90f2 0x39e33780e681db 0x144cb83a305e5) (w 0x267c02d40f1865a 0x13ec0788de1128a 0x1dc438f80c681e3 0x3c448f40c78f96)) (q (w 0x15f44d840f1800a 0xb417e80050cde 0x37844ad411b8082 0x27ca097c00512c2) (w 0x3c4490411b8236 0x14fc3e5871f0dc6 0x146f08451043e 0xbf4020802709f6))))) (q (q (q (q (w 0x267c02d885481e3 0x140788997128a 0x3ac17e8041004e 0xbf40028041004e) (w 0x14c0638a8280b7 0x26cc22880538b36 0x216c4ce89511356 0x9c00280eb00b6)) (q (w 0x1b8a02dc2fd0082 0x10419440c793d6 0x104073805b80b6 0xbf402d827b05fa) (w 0x9409782fc80b7 0x10410a804105de 0x16c17780c30236 0x25c44b405b8082))) (q (q (w 0x276c08c8987069a 0x87c07186730222 0x2a5c00d40c3800a 0x1f0c1498297139a) (w 0x31c2a08ce50f7e 0x35fc06e8601097a 0x6e2cd83b708a2 0x30c00d84f11495)) (q (w 0x14c490401b88a2 0x114400d89231082 0x249a00dc0cb000a 0x6c4cb885501da) (w 0x10417e8027000a 0x10400284908037 0x30440e405385fa 0x2a6c13f829700be)))) (q (q (q (w 0x12f40da843319ca 0x30e415f8601087e 0x13c427e8d7f01ba 0x292c228867f0d86) (w 0x114402983b70b36 0x6c02082fd004e 0x9c012896100b6 0x12e200dc04105fa)) (q (w 0xafa00dc01b0082 0x19fc36180dd0562 0xe8c4ae801c80a7 0xcb408c805309e2) (w 0x4fc421802500b6 0xbf402080270036 0x944b080410aee 0x12e417e8041004e))) (q (q (w 0xbf4020801b05ee 0x1cda00dc0410652 0xb200dc01b0082 0x7617e8041004e) (w 0x2122016c1cb04cd 0x25c4ce405385de 0xb3c44b834d06b2 0x248408881310232)) (q (w 0x16e17e8041000a 0x10426a81110aed 0x7429a825300b6 0x16e33782fd0036) (w 0x38c196816905e5 0xb244b040c385fa 0x19bc061804112e2 0x594129405b80b6))))))))) (q (q (q (q (q (q (q (q (w 0x19bc020853505fa 0x258202dc05b0036 0x12e412940c38912 0x6c17e80410a6a) (w 0x25d200dc66f00b6 0x1dcc1d44027804e 0x1e0c3c9806109de 0x141422687150e76)) (q (w 0x2a3c214827d19f6 0x16e03983b70b3a 0x142030c041168d 0x9c164896505b2) (w 0x25a063c2fd0082 0x70c339837d017a 0xbc410a888f0d86 0x14403d80c70a26))) (q (q (w 0x144b2849100c2 0xbf401382c90036 0x9c16489610082 0xc4a04bc04105fa) (w 0x85402a80dd02ba 0x24640908131017b 0x14d403184e305e6 0x25c00c801b000a)) (q (w 0x10417e80270592 0x209c0f0888e818f 0xcc4fe80ff09e2 0x24bc4ae805b151e) (w 0x2f403983b70526 0x15dc0a581c9045e 0x14d403184e31432 0x64368801b000a)))) (q (q (q (w 0x9c1648961012e 0x594063804105fa 0xbf402080970032 0xce03d88468037) (w 0x9a00dc66f0035 0x195458f405b850a 0x13543c3406386fe 0x10409884910026)) (q (w 0x44417e801b000a 0x14d417e827b003a 0xbf4179891900c2 0x1ee244801c8027) (w 0x10434740138026 0xbf400d80130d9e 0x4fc10680138cde 0x2f62bb86f6812f))) (q (q (w 0x38c196806d0155 0xde1a3803680db 0x742034c06d00d1 0x1b61c78391139e) (w 0x2ae2e9857318a9 0x1b4055866f00d1 0x3272034c5a309f6 0xcb46f3802d011a)) (q (w 0x47a016c07301c6 0x1402080690922 0x1a6009801d05fa 0xbf44368787006d) (w 0x43c01640378036 0x3d1401b84d5020a 0x256c00e80130036 0x52c497895d000a))))) (q (q (q (q (w 0x1a44ab82fd012e 0xb633a80410e6e 0x18201bc25505f9 0x362c39b40618a6a) (w 0x25c020802d12ce 0x217a016c06112ae 0xb4447810b0ec2 0x7401b83b70026)) (q (w 0xb6442340138cea 0xca00ec2fd0026 0xb6002895b1512 0x4c029801d05fa) (w 0x30f2030c9670082 0xbf400d8d7f144a 0x168c03084f10e6e 0xcc01b801d076e))) (q (q (w 0x104009805305fa 0x1cdc4a78afa803b 0x256400e8cdd0f7e 0x6c03080370ce6) (w 0x6e020801300a6 0x6c1948191108d 0x14a009c0410026 0x1ec009401b8912)) (q (w 0x9044c440138cd2 0x2e3c2af89aa803b 0x2c741d440338ba6 0x344dc40378282) (w 0x7a41d88ba68083 0x71c1cd82190b32 0x16dc2f48cc11c7a 0x17cc4018b0900e6)))) (q (q (q (w 0x1a600688a080c3 0xb8a036c00d1309 0xfc1d4407b85ba 0x1de437682210776) (w 0x1c7c2cf874f0e96 0x29fc3fc8a631006 0x4201fc2c71002 0x17843c840118a32)) (q (w 0x2365248bfb1996 0x71204bc1b118ed 0x3410a40318062 0x31e00689668157) (w 0xe7a06ec23712e9 0x376a071cda908fa 0x4c10240e78b6e 0x8401b40eb82ea))) (q (q (w 0x74422f83b7028e 0x29fc401871f00e6 0x922010c6791002 0x245a01bc67906b2) (w 0x23419887b11c1a 0x293c4008a271a22 0x16dc33c88030ee2 0xd6430183f281db)) (q (w 0x1b4c16e806281e3 0x32ca082c01302a2 0xbd2085c013027a 0xdb40e0410f8026) (w 0x2dd402b81ea8223 0x28f420c811d02b6 0xe5c19940578352 0x1f2c16b8bdd070a)))))) (q (q (q (q (q (w 0x1c7438f89f90ede 0x79a08cc1610e2a 0x46434981491aee 0xb4406581ef0b46) (w 0x466009835900e6 0x15d208dc60104ad 0x4662d181190ba6 0x1ac10c802307b5)) (q (w 0x215a011c7830e76 0x4c108806b8356 0x258c33686ea823f 0x259c073895a8243) (w 0x1bac5cc85a6825f 0x5b408d87f8826b 0x4c4b3812f0be6 0x4be0468a328237))) (q (q (w 0x186c0c08ca302e9 0x2140b68cc1044a 0x46a042c0130bd2 0xf9a08dc21d0cce) (w 0x3bfc0158831035e 0xe6c20883ad0f12 0x191c2728ca10eba 0x2f8453b8b1f0ad2)) (q (w 0x60c02e865d148e 0x4ee00985e901d2 0x1f40fb86450671 0x4cc5238b1f0ad2) (w 0x4c2f4865d01de 0x1f041ce86f281df 0x1324519812f0f22 0x102c09ec35917ee)))) (q (q (q (w 0x3bc02e414181ae 0x6a40a08b070026 0xcfc44e81e31062 0x4ec43d84c901a2) (w 0x7bc4b183591346 0x53c06040ef8b46 0x2414f80a508ba 0x2960d7812b033a)) (q (w 0x20c405284bd067d 0x148c02b40a18142 0x29403e809d09ca 0x28444e8195038a) (w 0x57c2f485590406 0x58c09181810172 0x78c41880cb01de 0x2144cc81ef0b46))) (q (q (w 0x4c49489b706b2 0xe74225840280af 0x1e440fe87c102de 0x4bc527813d064e) (w 0x13242e88a330662 0x66a050c35917ee 0x1cfc5138217011a 0x1d9c3b5876f13aa)) (q (w 0x15c43d80d10142 0x7bc2d180ef038e 0x26dc1ac80851332 0x46c4b189a31252) (w 0x32c2ac81350d1a 0x48202bc633023e 0x4c02b800d000e 0x258202bc06b044e))))) (q (q (q (q (w 0x200c3b8866715ce 0x15c1ac85b70cf2 0x58c018406b823e 0x34c02e86570a52) (w 0x6546158a470d42 0xc600980e90306 0x177401880790445 0x11446928dfd00d2)) (q (w 0x1ac42d89b30526 0x1dc429a800d0db6 0x19e43ff87ef1006 0x47c02b8b990b6e) (w 0x26ba034c21d05f2 0x1ae494835915ce 0x1774018820f0a81 0x289c04f8dfd1332))) (q (q (w 0x1ac3b6876f0fde 0x1b6c44e866d0dd6 0x215c29a86a9010e 0x26bc22889630b6a) (w 0xe406f8f368063 0xaf40e2814f0872 0x197432f80350d72 0x8d40b9804f0cb2)) (q (w 0x14ac09381950346 0xe600980e912e6 0xe444e8b4d1a49 0x1b7426385c910f6) (w 0x258c42b85350dd6 0x49201cc9af08a2 0x20c415e858b00fa 0x17424380910cbe)))) (q (q (q (w 0xbc0b1834d03e6 0xd412c81c50012 0x60c15581950346 0x4c4b9812701d2) (w 0x132467180288013 0x2274295800910f6 0x25cc4d185591a4a 0x11444b185b50526)) (q (w 0x21ea004c67f0d1a 0x150452084c90306 0x1dbc3f78a270026 0xe433f80090eda) (w 0x16d42288031136e 0x215c4b989af0526 0x15c03489631252 0x2541344009823e))) (q (q (w 0x16e41ac86791b9a 0x1a3c54485b704d2 0xa610e847b0cc6 0x47c01480ab1731) (w 0x842014c00908f6 0x16cc55f402f8026 0x11ec331868f0d56 0xbc10e86b509f6)) (q (w 0x6cc00680090052 0x2600483d70012 0x11c0f78c5f04c9 0x1fc54f8c890336) (w 0xa654f82930fd2 0xa2017cbfd0bb1 0x1c744ea89f90ede 0x105c0178ccb0e2a))))))) (q (q (q (q (q (q (w 0x25ca014c53d060e 0x258c16489b5000e 0x1c7408b40318026 0x2409f84a2806b) (w 0x4c53840098a6a 0x213c174885a8073 0x3d1400384990646 0x1bac3a48013000a)) (q (w 0xe41648053021e 0x2453980090cee 0x4c39440398026 0xe601c8ad30012) (w 0x259c1e583590095 0x25541d681c10006 0x196c158840d13de 0x15ac0f78a1900e6))) (q (q (w 0x60c17a8b1f00c6 0x25947a2810b052a 0x15641358a071b26 0x171433b80050a6a) (w 0x275c0cd404b8026 0x13146818791071a 0x1f2c58481e6809f 0x3c4c02780291772)) (q (w 0x1a4c6e58103021a 0x269c0f785a301a2 0xd645fb80731336 0x289c01440578026) (w 0xe14072876f10ee 0x60c19184bd193a 0x3d14367829500c6 0x142ac835900ae)))) (q (q (q (w 0x15e00980730b8a 0x3a5c034c39b1771 0x18c0c1856b097a 0x26e47a285e9052a) (w 0x1ae00985c5027e 0x6646e5827f04b9 0x343c35e887d069a 0x93c1cd84110caa)) (q (w 0x3140af85ed0402 0x168c184889f1892 0x1ac003899b0b02 0x140398057166a) (w 0x12c16480270b8a 0x1a2025c013021e 0x15ac25e8b7100e6 0xa54031818305ea))) (q (q (w 0x24ac7a285e90d9e 0x4fc065804b1232 0x4c00485c50072 0x124c0018d1c8097) (w 0x9fc07f80c90ca6 0x1af41a68dcb0d26 0x17b412786550cb6 0x8f436480c502be)) (q (w 0x25541848967111e 0x168c03981ef0232 0x1564135810f1432 0x4c2e28677000a) (w 0x2401c804b0cda 0xba025c04b16a6 0x1dbc38c8a27082e 0x2c2c69e402f8ed6))))) (q (q (q (q (w 0x2841c287cb045a 0xa24027802f0052 0x324c5fb80d10502 0x4c0f7807306b2) (w 0x2ffc29581108053 0x226c0148b351366 0xf4c03981ef0612 0x265c4cf8559021e)) (q (w 0xb2401389b1000a 0x249c336801312c2 0x258406580090072 0x29c400440298096) (w 0x3c4427402f8026 0xa4002810f0932 0x19dc01782c900a6 0x12f406d40398012))) (q (q (w 0x1144025c6c302f6 0xa4c24c863310b6 0x14c01c810f07a6 0x19dc00286eb0592) (w 0xa401786330012 0x22017c02f0cda 0x6c01788410932 0xbc48c80090cee)) (q (w 0x2fe45f9846a8037 0x27544fc8719144e 0x2fdc3b3876b0ede 0xbe1498359153e) (w 0x2201cc2c9004d 0x3182027c01305ea 0xe9c4b2810d0b92 0xacc039808106b6)))) (q (q (q (w 0x141e9896708a2 0x144c0f782930c66 0x1f2c13940578026 0x2fc0398be70f1a) (w 0x13c1e980570526 0x18cc00480050196 0x267202bc01b0052 0xf4c149802f0096)) (q (w 0x19b44cd8039021e 0x15c15d895b08a2 0x2433b80050196 0xbe014801b0c66) (w 0x33943f684750151 0x114448c8f35013e 0x13c15982930b36 0x6c00480051242))) (q (q (w 0xe200dc02f0052 0x2464319892b0096 0x14490859b08a2 0xa402782930012) (w 0x19b4017801b125a 0x211a004c02f1232 0x31c07380130422 0xa624d88468037)) (q (w 0x42c0ba861b02d9 0x4c11286eb0da6 0x258c00d895b0cc6 0x244b089570052) (w 0xbe009805c8037 0x4ca025c01301f5 0x4c0ea404f8026 0x176009815e80af)))))) (q (q (q (q (q (w 0x60a034c01302c5 0x4c0c2406b8026 0x1f600984ae80f3 0x65203fc013030d) (w 0x4c0cb40818026 0x21e00981ce810b 0x772046c0130b49 0x4c07c40918026)) (q (w 0x27e009870c812b 0x702050c013037d 0x4c04140a58026 0x7e009801e8107) (w 0x892053c013014d 0x4c03b40a98026 0x2ae009818880ef 0xa9a05cc01303fd))) (q (q (w 0x4c14a40bf8026 0x31600981508183 0x352064c01301ed 0x4c00340d18026) (w 0x4e00981d8800f 0x37424c84970319 0x34e004801b0592 0x14424a866710ad)) (q (w 0x1bac00480d31096 0x12544d740d38036 0x6c33680d281ab 0x25ec002818c8037) (w 0x29c30d817481a7 0x2437840a78152 0x21c41cd855c8153 0x1cc035856b00c6)))) (q (q (q (w 0x1b3c0878f450182 0x17144ab813f0bd2 0x260400489571d8e 0x2400d897f0152) (w 0x1cf422c80d080c7 0x3064b286d3020a 0x1ec00784590171 0xb7406286d3020a)) (q (w 0x1ec5cc89b480f7 0x62a03dc063092a 0x170a05cc3590212 0x1ee03d8063092a) (w 0x3a4c62181590e29 0x39c4b189b50122 0x3461ac813f092a 0x199c4b2806112b5))) (q (q (w 0x42c053406181a2 0x26644da85e90da6 0x18624a80d100c2 0x31c0488e9708bd) (w 0x3609f800d0082 0x1840068031136d 0x1ec331800d892a 0x12542d3801b00c6)) (q (w 0x6c031807b001a 0x2e640008236801b 0x9aa000c00d00c6 0x8dc01280c11432) (w 0x43c2d340258d1e 0x18c0068001004a 0x28644aa40318036 0x6c030c66d0083))))) (q (q (q (q (w 0x40128031048e 0x600d8063001a 0x403180d5016e 0x340618970801b) (w 0x125413640018002 0x2464004891d001b 0x7c404f401b8002 0x3b0a012c7310dde)) (q (w 0x448c801b0aee 0x6e28980d28003 0x24054810f1301 0x255c00d80008063) (w 0x125c00dc0090062 0x215a018c667108e 0xc424a8063892e 0xdc00040318036))) (q (q (w 0x12b400086331a8a 0xd640498000806f 0x1ee01b801b092a 0x714024809d0239) (w 0x204055831d0076 0x1464271806b0556 0x288c560403b835a 0x2e444e803b10f6)) (q (w 0x12cc5fc81f51062 0x1dc4585871f0faa 0xd6403d88171022 0x1aa431980cb136a) (w 0x266430180311346 0x12540008037029a 0x125401b85a70036 0x13c017403b8036)))) (q (q (q (w 0x7a458c404982ea 0x37b2027c6010b12 0x13c1818351008e 0x200c3b883590c16) (w 0x1ffc3f787f913f2 0x34c43fc89f90066 0x177401880cb0b62 0x159420783ad002e)) (q (w 0x2fc00086a9018a 0x5e01d855505be 0xf040fd80eb0225 0xce2b685870b12) (w 0x11e04381fb0091 0x11c748826f00dd 0x5c4da83150066 0xeb401581bd092a))) (q (q (w 0x1aa40628565081e 0x2fc00086330036 0x170c01d855505be 0x266200bc01b092a) (w 0x144c000402b892a 0xdc00d802b002e 0xae12989b48037 0x1400b813f0375)) (q (w 0x37da00bc01b0062 0x5c17c401b8206 0xc41388b988063 0xc600b803d0012) (w 0x144c2484033821e 0xcc01880050d1e 0x2ca00bc001002e 0xcc018866d0cee)))))))) (q (q (q (q (q (q (w 0x258a00bc0170002 0x1b44c04031818e 0xde33680308067 0xee00b86670061) (w 0x25cc00480630065 0xaa01ec0170076 0xcc4db8013006e 0x4e004803b002e)) (q (w 0x2841a6817f1139 0xaa01bc6c7179e 0x26dc00480370cda 0x4fc00b80311d26) (w 0x26dc28b803d0026 0x24019803b12e6 0x5c0188101002e 0x262015c10f0027))) (q (q (w 0x2602019c07108aa 0xaa200ac985002a 0x27842404037856a 0x1264009403b8552) (w 0x7bc01b8000807b 0xac009800512f6 0x11e004803d1096 0x1c0c383809b0111)) (q (w 0x121405883b5073a 0x11545b980af174a 0xa4c2ce882b01ea 0x3b1a024c84b00e6) (w 0x1240d28aed014a 0x5ac06580ff021a 0x224c2958a7f0e16 0x6c00b8985008e)))) (q (q (q (w 0x16745b687430e3a 0x4c002897b03de 0x255c03980010526 0xac004803d1096) (w 0x7bc5b6873b156a 0x4c002897b0b3a 0x24149803d1096 0x3b1a00dc02b0002)) (q (w 0x4319801b016a 0x224c29589570026 0x2400b8985008e 0x216a00dc013092a) (w 0xca400980170936 0x33a01ec0090036 0x4b405d834d00be 0x7bc0f6808b0146))) (q (q (w 0xafa023c1ad0a3e 0xf942fc840d178e 0x154c02e804709da 0x20640d6808f046a) (w 0x1cd428f82930066 0x1440ab882d01fe 0x1b2c02a849b109e 0x241948053007a)) (q (w 0x1401580010c66 0xce00d80130cee 0x6c00980090e4d 0x8543288966807b) (w 0x6c00980170012 0xdc50c8890802f 0x1cc01d403783de 0x94a01bc037112e))))) (q (q (q (q (w 0xcc01b80a100c2 0x401580050036 0x4c004803d002e 0xdc05082530016) (w 0x5c019801b0012 0x4c002802b007a 0x3448c40018002 0x160048001123a)) (q (w 0x2f2004c29300c9 0x324000c001000a 0x2e3318962800b 0xba006c0950001) (w 0x4002804b161a 0x7a46254013908e 0x12c0e3805d012e 0x7c4ad80050b42))) (q (q (w 0x3b443640178002 0x223c00b801300d6 0x19e440180ad1612 0x2e3c4ab800d108e) (w 0x1c4b3892f05a2 0x7c4ad80050b42 0x9e46fc40138002 0x71c01f877b0432)) (q (w 0xbc5278331004a 0x1dc458489f914fe 0x200406b80e101b2 0x17cc22f88030ff2) (w 0x2e3c025855900e6 0x1c4b3892f05a2 0x7c4ad80050b42 0x211c048886d0002)))) (q (q (q (w 0x10a00bc013092e 0x2bbc04b8827035a 0xd7c3b8888f05fe 0x19e448b8803069a) (w 0x4c00b832300f2 0x11ec002804b0b42 0x259c000801f12b6 0x4e4b28961000e)) (q (w 0x4009807d12c5 0x134c00e81288027 0x2fa45278df91436 0x1ffc3b889f90fde) (w 0xa4c2ac88030ff2 0x19e430180050b3a 0x4c2ce89630062 0x14000801f12b6))) (q (q (w 0x1f4005800100fa 0x4e333800b8002 0x7a406b8083012d 0x1cc0258c9301e6) (w 0x400f89990b46 0x342514017800a 0x26d400389b68037 0x42003c013135e)) (q (w 0x1164182401d8362 0x2a345cd800f0cae 0x1aba007c5e90da6 0x1194327860106be) (w 0x1b4c13f82911062 0x310c38a89f90bd2 0x125c42b80911d26 0x2f1a012c0050016)))))) (q (q (q (q (w 0x2e6c017802b9b7a 0x376419181c7020e 0x12c1af80250702 0x26642d185e90da6) (w 0x1dbc38d86fd003e 0x2447498c430e3a 0x4005849710ae 0x6b400e4025800a)) (q (w 0xa44007883100f2 0x4dc002801f04fe 0x41c015400f8002 0x8bc03c8083010a) (w 0x37640f481c7012e 0x9444e800f16da 0x310c2d1871b0dfa 0x125c749810b10ae))) (q (q (w 0x26d404886d30bd2 0x12c00989af1332 0x6c0058001003e 0x2d92003c007000a) (w 0x440f481a71d26 0x227400b834d18ee 0x6c00688570012 0x12c0098999136a)) (q (w 0xa4c0058001003e 0x112004c005000e 0x1c7c26483310f96 0x35c03b814310f6) (w 0x3fc09c8069005e 0xc2c63c86330096 0x2fa419182930712 0x2e3c4a480350ede)))) (q (q (w 0x1c000800b05a2 0x14009800d10ae 0x15c396828a801f 0x86c10b8067048a) (w 0xd3400782ed03d2 0x1dbc3a1838917d2 0x2e3c0258559006a 0x2524149800b05a2)) (w 0x400f89990b3a 0x3442b8007000a 0xf8026 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1876150),(2,1876008),(3,1117018616098685040),(4,1117018616098709628),(5,15369691220),(6,1876121),(7,9150616503080427724831),(9,15369691257),(10,1117024664016633952),(12,138555177050236),(15,15504023735),(16,2454429084703553076145591081574425),(17,15200585529583575810053),(19,136903559970902),(20,136904297840664),(22,75260318180902386599796760),(24,16644030548),(28,136903559970901),(32,7895670380492486942745),(37,1499315),(44,42374213537564627163338301114913308713),(45,16711860310),(58,631421964071191466391366787113),(62,2039991),(63,16980091054),(65,1139536611752910996),(70,1026874047126118425),(74,1499289),(99,8456708180),(102,999917328065290387),(113,65803438684178057583127307105281261591),(128,16643711061),(135,2039848),(138,14647106643980540108804),(152,1139536065151549495),(165,136904499978324),(179,10201374744),(184,9408807852129016660127),(201,140200551833772),(237,626473226191728011716364329117),(239,8412679151501206798377),(260,1035923583015108649),(275,16644751446),(276,1080961229026328617),(309,8053899348),(336,9408965508355497320607),(356,8322211925),(375,117658012811350),(435,139103522553943),(536,15302656096),(699,139102583701558),(777,136353803968598),(789,1867901),(790,1080995317645164718),(945,2031844),(1029,4422080338314117699579800034803847),(1046,463918594066292758),(1176,1867897),(1179,13208332683068834242601),(1246,188023401332823),(1292,463918594066292761),(1329,3383655),(1343,3514697),(1352,15301845092),(1377,125354526810136),(1381,3514711),(1421,1148538315932745878),(1525,16644866132),(1544,1148557008301646014),(1589,15301812324),(1608,136894969708568),(1613,16643981413),(1713,131957436235919),(1844,9445872513899338105005),(1893,125359358738517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751470 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x46000817903b5 0x6dc04182291015 0xf94219801101fa 0x8243168003009a) (w 0x9d458d80cd0342 0x1d415080591ac6 0x4dc1b981710a56 0x12c00a800f113a)) (q (w 0x18cc0008005003e 0x26dc006867f000e 0xe00989b50012 0xdc40c9807f1cd1) (w 0x19fc00186c71822 0x2400989b5136e 0x1f4005866d0002 0x25442340038002))) (q (q (w 0xc11340078002 0x1a001c00300b6 0x82003c0030202 0x256c2d08559125e) (w 0x40018963003e 0xc0808005000e 0x2fac000c00100fa 0x1600087628007)) (q (w 0x12003c0010c55 0x59c4264009821e 0x2424c8001011a 0x2e0008431000a) (w 0x2c17781df12d1 0x400286770012 0x4635898e8017 0x2c1648002801b)))) (q (q (q (w 0x24c2001c00d0cd6 0x43c001400d8002 0xb450c8918801f 0x11ec01c826b0296) (w 0xc00380010cee 0x4218800b001e 0x3424a898e8007 0xd9c000800312d6)) (q (w 0x454880011322 0x326a006c6650017 0xc006800b092a 0x2c0068c9a801f) (w 0x409885768017 0x9c309400d8032 0x19ac000800f12d6 0x3e000800f12d6))) (q (q (w 0x3c23d800d0005 0x52a001c00b000e 0xc005800f0592 0xe000862b0002) (w 0xe2003c4990009 0x38c4de400b8c56 0x29fc5658023022a 0x24dc1db87d914c6)) (q (w 0x25740188c91105a 0x7bc4ac8595125e 0xc00480c704d6 0x2864046400d8002) (w 0x9ac00680010012 0x2462006c003018e 0xc44ab800d0296 0xc2006c0030002))))) (q (q (w 0x3e00680030052 0x9ac48c84950081 0x340078031018e 0xc2006c0030012) (w 0xc000800d0296 0x11ec0468ac28007 0x3b2c00080030012 0x125400380010006)) (w 0xc002800b000a 0x2 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h36 h44 h58 h64 h92 h106 h108 h123
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2751470 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3863,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z980,(R u37 Z1913 37),Z2806⟩,⟨⟨(R Z191 u100 100),Z3961,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u32 Z1187 32),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u121 Z3137 121)⟩,⟨⟨Z513,(R Z4039 u106 106),Z513,Z513⟩,(R (R u92 Z1441 92) u96 96),Z2391,Z3372⟩,⟨⟨Z719,Z4138,Z719,Z719⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),Z2633,Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3901,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 Z1017 92),(R u37 Z1961 37),Z2842⟩,⟨⟨Z334,Z3980,Z334,Z334⟩,Z1220,(R u108 (R (R Z2273 u100 100) u106 106) 108),(R Z3206 u122 122)⟩,⟨⟨Z541,Z4058,Z541,Z541⟩,Z1496,Z2420,Z3447⟩,⟨⟨Z776,Z4155,Z776,Z776⟩,(R u36 Z1725 36),Z2656,Z3708⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3924,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1078 21),Z2009,(R Z2885 u64 64)⟩,⟨⟨Z404,Z4002,Z404,Z404⟩,Z1305,Z2333,(R Z3263 u123 123)⟩,⟨⟨Z567,Z4090,Z567,Z567⟩,Z1543,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3512⟩,⟨(R u85 (R u65 Z868 65) 85),Z1808,Z2680,Z3759⟩⟩,⟨⟨⟨Z149,Z3942,Z149,Z149⟩,(R u21 Z1130 21),Z2052,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z470,Z4020,Z470,Z470⟩,(R u92 Z1370 92),Z2370,Z3318⟩,⟨⟨Z660,(R Z4120 u106 106),Z660,Z660⟩,Z1566,Z2580,Z3579⟩,⟨Z929,(R u37 Z1873 37),Z2765,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,Z985,(R u101 Z1934 101),Z2814⟩,⟨⟨(R Z272 u5 5),Z3965,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u32 Z1193 32),(R u108 Z2197 108),(R u121 Z3150 121)⟩,⟨⟨Z518,Z4043,Z518,Z518⟩,Z1447,Z2399,Z3395⟩,⟨⟨Z723,Z4142,Z723,Z723⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2642 u123 123),Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3908,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1038,(R u37 Z1971 37),Z2852⟩,⟨⟨Z346,Z3984,Z346,Z346⟩,(R Z1230 u96 96),(R u101 Z2304 101),Z3211⟩,⟨⟨Z547,Z4062,Z547,Z547⟩,(R u32 Z1504 32),Z2426,Z3467⟩,⟨⟨Z808,Z4159,Z808,Z808⟩,Z1737,Z2660,Z3721⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3930,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1085 21),Z2019,Z2906⟩,⟨⟨(R u65 Z434 65),Z4007,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1325 92),Z2342,Z3295⟩,⟨⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z4097,(R (R (R Z591 u16 16) u28 28) u44 44),(R (R (R Z591 u16 16) u28 28) u44 44)⟩,(R Z1547 u96 96),(R u108 Z2472 108),Z3519⟩,⟨Z894,(R Z1813 u100 100),Z2688,Z3763⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3947,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1156 85),(R Z2059 u100 100),(R u58 (R u57 Z2950 57) 58)⟩,⟨⟨Z474,Z4025,Z474,Z474⟩,Z1378,(R Z2377 u106 106),Z3322⟩,⟨⟨(R Z670 u69 69),Z4124,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1591,(R Z2592 u122 122),Z3615⟩,⟨Z936,(R u101 Z1891 101),Z2790,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,Z996,(R u101 Z1938 101),Z2826⟩,⟨⟨Z290,Z3971,Z290,Z290⟩,(R u32 Z1199 32),Z2214,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z522,Z4048,Z522,Z522⟩,(R u85 Z1475 85),Z2411,Z3424⟩,⟨⟨(R Z747 u16 16),Z4146,(R Z747 u16 16),(R Z747 u16 16)⟩,(R u37 (R u1 Z1672 1) 37),Z2647,Z3663⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3915,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1061 85),(R u101 Z1986 101),Z2858⟩,⟨⟨(R Z379 u16 16),Z3992,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u121 Z1265 121),(R u101 Z2313 101),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z554,(R Z4082 u106 106),Z554,Z554⟩,(R u32 Z1514 32),Z2430,Z3496⟩,⟨⟨Z816,Z4163,Z816,Z816⟩,Z1765,(R u36 Z2664 36),Z3746⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3934,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1106 85),(R u36 Z2028 36),Z2910⟩,⟨⟨(R u65 Z449 65),Z4011,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1341,Z2347,Z3302⟩,⟨⟨Z618,Z4101,Z618,Z618⟩,(R u32 Z1556 32),(R u108 Z2479 108),Z3525⟩,⟨Z901,(R u36 Z1830 36),(R u37 (R u21 Z2710 21) 37),Z3784⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3952,(R u36 Z160 36),(R u36 Z160 36)⟩,(R u85 Z1166 85),(R u121 Z2109 121),(R u58 (R u57 Z2954 57) 58)⟩,⟨⟨Z478,Z4029,Z478,Z478⟩,(R u92 Z1423 92),Z2382,Z3328⟩,⟨⟨Z690,Z4129,Z690,Z690⟩,Z1597,Z2613,Z3619⟩,⟨Z946,(R u101 Z1896 101),Z2794,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3895,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1013 u28 28),Z1957,Z2838⟩,⟨⟨Z300,Z3975,Z300,Z300⟩,Z1205,(R u108 Z2259 108),Z3198⟩,⟨⟨Z531,(R Z4054 u106 106),Z531,Z531⟩,(R u85 Z1487 85),Z2415,Z3434⟩,⟨⟨Z772,Z4151,Z772,Z772⟩,(R u101 (R u65 Z1704 65) 101),Z2652,Z3670⟩⟩,⟨⟨⟨Z87,Z3920,Z87,Z87⟩,(R u85 Z1068 85),(R u101 Z1996 101),(R Z2881 u64 64)⟩,⟨⟨Z400,Z3998,Z400,Z400⟩,(R u121 Z1277 121),(R u101 Z2322 101),(R Z3258 u123 123)⟩,⟨⟨Z558,Z4086,Z558,Z558⟩,Z1525,(R (R Z2456 u44 44) u64 64),Z3506⟩,⟨⟨Z830,Z4167,Z830,Z830⟩,(R u36 Z1774 36),Z2674,Z3754⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3938,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1111 85),Z2045,(R u121 Z2941 121)⟩,⟨⟨Z460,Z4015,Z460,Z460⟩,(R (R (R Z1364 u25 25) u28 28) u59 59),Z2358,(R Z3314 u96 96)⟩,⟨⟨Z647,(R Z4116 u106 106),Z647,Z647⟩,(R u32 Z1560 32),Z2541,Z3572⟩,⟨Z924,(R (R u36 Z1840 36) u44 44),(R u101 (R u85 Z2745 85) 101),Z3791⟩⟩,⟨⟨⟨Z173,Z3957,Z173,Z173⟩,(R u85 Z1170 85),(R (R Z2139 u41 41) u44 44),(R (R (R (R Z3077 u28 28) u44 44) u59 59) u64 64)⟩,⟨⟨Z497,Z4033,Z497,Z497⟩,(R u92 Z1434 92),Z2387,Z3337⟩,⟨⟨Z701,Z4133,Z701,Z701⟩,(R Z1601 u96 96),(R Z2619 u59 59),Z3639⟩,⟨Z962,(R u37 Z1906 37),Z2798,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,Z981,Z1931,Z2811⟩,⟨⟨(R Z192 u100 100),Z3962,(R Z192 u100 100),(R Z192 u100 100)⟩,Z1189,(R (R (R Z2194 u41 41) u44 44) u59 59),(R u121 Z3138 121)⟩,⟨⟨Z515,Z4040,Z515,Z515⟩,(R (R u92 Z1443 92) u96 96),Z2392,Z3375⟩,⟨⟨Z720,Z4139,Z720,Z720⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2636,Z3652⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3902,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u92 Z1020 92),(R u37 Z1962 37),Z2849⟩,⟨⟨Z335,Z3981,Z335,Z335⟩,Z1221,(R u108 (R (R Z2275 u100 100) u106 106) 108),(R Z3207 u122 122)⟩,⟨⟨Z542,Z4059,Z542,Z542⟩,Z1500,Z2421,Z3452⟩,⟨⟨Z804,Z4156,Z804,Z804⟩,(R u36 Z1726 36),(R u36 Z2657 36),Z3715⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3926,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1080 21),Z2011,Z2887⟩,⟨⟨Z405,Z4003,Z405,Z405⟩,(R (R Z1309 u25 25) u28 28),Z2336,Z3291⟩,⟨⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z4092,(R (R (R Z588 u16 16) u28 28) u44 44),(R (R (R Z588 u16 16) u28 28) u44 44)⟩,Z1544,(R u108 Z2462 108),Z3514⟩,⟨(R u85 (R u65 Z873 65) 85),Z1809,Z2682,Z3760⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3943,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1131 21),Z2053,(R u58 (R u57 Z2947 57) 58)⟩,⟨⟨Z471,Z4021,Z471,Z471⟩,(R u92 Z1372 92),Z2371,Z3319⟩,⟨⟨(R Z666 u69 69),(R Z4121 u106 106),(R Z666 u69 69),(R Z666 u69 69)⟩,Z1569,(R Z2588 u122 122),Z3602⟩,⟨Z930,(R u37 (R Z1888 u5 5) 37),Z2775,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,Z988,(R u101 Z1935 101),Z2815⟩,⟨⟨Z284,Z3967,Z284,Z284⟩,Z1195,(R u108 Z2198 108),Z3155⟩,⟨⟨Z519,Z4044,Z519,Z519⟩,(R u21 Z1449 21),Z2400,Z3397⟩,⟨⟨Z724,Z4143,Z724,Z724⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2644 u123 123),Z3658⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3909,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1044 21),(R u37 Z1972 37),Z2854⟩,⟨⟨(R Z349 u69 69),Z3985,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1232 u96 96),(R u101 Z2307 101),Z3231⟩,⟨⟨Z548,Z4063,Z548,Z548⟩,(R u32 Z1511 32),Z2427,Z3488⟩,⟨⟨Z810,Z4160,Z810,Z810⟩,Z1757,(R u36 Z2661 36),Z3722⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3931,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1103 85),(R u36 Z2022 36),Z2907⟩,⟨⟨(R u65 Z437 65),Z4008,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1326 92),Z2343,Z3296⟩,⟨⟨(R u108 (R u92 Z601 92) 108),Z4098,(R u108 (R u92 Z601 92) 108),(R u108 (R u92 Z601 92) 108)⟩,(R Z1550 u96 96),(R u108 Z2473 108),Z3521⟩,⟨Z897,(R Z1814 u100 100),Z2691,Z3764⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3948,(R u36 Z157 36),(R u36 Z157 36)⟩,(R u85 Z1157 85),(R Z2060 u100 100),(R u58 (R u57 Z2951 57) 58)⟩,⟨⟨Z475,Z4026,Z475,Z475⟩,Z1381,(R Z2378 u106 106),Z3323⟩,⟨⟨Z671,Z4125,Z671,Z671⟩,Z1592,(R Z2593 u122 122),Z3616⟩,⟨Z941,(R u101 Z1892 101),Z2791,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1001,(R u101 Z1939 101),Z2829⟩,⟨⟨Z293,Z3972,Z293,Z293⟩,(R u32 Z1200 32),(R Z2222 u123 123),Z3186⟩,⟨⟨Z524,Z4049,Z524,Z524⟩,(R u85 Z1481 85),Z2412,Z3427⟩,⟨⟨(R Z749 u16 16),Z4147,(R Z749 u16 16),(R Z749 u16 16)⟩,(R u101 (R u65 Z1692 65) 101),Z2649,Z3665⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3917,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1062 85),(R u101 Z1987 101),Z2859⟩,⟨⟨Z384,(R Z3995 u106 106),Z384,Z384⟩,(R u121 Z1268 121),(R u101 Z2316 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z555,Z4083,Z555,Z555⟩,(R u32 Z1515 32),Z2432,Z3500⟩,⟨⟨Z818,Z4164,Z818,Z818⟩,(R u36 Z1770 36),Z2665,Z3747⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3935,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1107 85),(R u36 Z2029 36),Z2911⟩,⟨⟨(R u65 Z450 65),Z4012,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1358,Z2348,Z3304⟩,⟨⟨Z622,Z4102,Z622,Z622⟩,(R u32 Z1557 32),Z2485,Z3545⟩,⟨Z906,(R u36 Z1831 36),(R u37 (R u21 Z2716 21) 37),Z3786⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3953,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u85 Z1167 85),(R Z2112 u106 106),(R u58 (R u57 Z2955 57) 58)⟩,⟨⟨Z480,Z4030,Z480,Z480⟩,(R u92 Z1424 92),Z2383,Z3331⟩,⟨⟨(R Z692 u16 16),Z4130,(R Z692 u16 16),(R Z692 u16 16)⟩,Z1598,(R (R Z2615 u49 49) u59 59),Z3620⟩,⟨Z954,(R u101 Z1898 101),Z2795,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3896,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1014 u28 28),Z1958,Z2839⟩,⟨⟨(R Z326 u5 5),Z3977,(R Z326 u5 5),(R Z326 u5 5)⟩,Z1214,(R u108 Z2268 108),Z3200⟩,⟨⟨Z532,Z4055,Z532,Z532⟩,(R u85 Z1488 85),Z2416,Z3436⟩,⟨⟨Z773,Z4152,Z773,Z773⟩,Z1712,(R u36 Z2653 36),Z3672⟩⟩,⟨⟨⟨Z88,Z3921,Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1997 101),Z2882⟩,⟨⟨Z401,Z3999,Z401,Z401⟩,(R u121 Z1280 121),Z2325,(R Z3259 u123 123)⟩,⟨⟨Z559,Z4087,Z559,Z559⟩,Z1532,(R (R Z2457 u16 16) u44 44),Z3508⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1775 36),Z2675,Z3755⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3939,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1112 85),Z2046,(R u121 Z2942 121)⟩,⟨⟨Z462,Z4016,Z462,Z462⟩,(R (R (R Z1365 u25 25) u28 28) u59 59),Z2359,(R Z3315 u96 96)⟩,⟨⟨Z648,(R Z4117 u106 106),Z648,Z648⟩,(R u32 Z1561 32),Z2560,Z3575⟩,⟨Z925,(R (R u36 Z1842 36) u44 44),(R u101 (R u85 Z2746 85) 101),Z3792⟩⟩,⟨⟨⟨Z175,Z3958,Z175,Z175⟩,(R u85 Z1171 85),Z2170,(R u108 (R u92 Z3097 92) 108)⟩,⟨⟨Z502,Z4034,Z502,Z502⟩,(R u92 Z1435 92),Z2388,Z3339⟩,⟨⟨Z705,Z4134,Z705,Z705⟩,(R Z1602 u96 96),Z2626,Z3641⟩,⟨Z969,(R u37 Z1907 37),Z2799,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,Z982,(R u101 Z1932 101),Z2812⟩,⟨⟨(R Z193 u100 100),Z3963,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u32 Z1190 32),(R (R Z2195 u44 44) u59 59),(R u121 Z3143 121)⟩,⟨⟨Z516,Z4041,Z516,Z516⟩,(R (R u92 Z1445 92) u96 96),Z2394,Z3378⟩,⟨⟨Z721,Z4140,Z721,Z721⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2639,Z3653⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3904,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u92 Z1023 92),(R u37 Z1969 37),Z2850⟩,⟨⟨Z336,Z3982,Z336,Z336⟩,Z1224,Z2276,(R Z3209 u122 122)⟩,⟨⟨Z543,Z4060,Z543,Z543⟩,(R u32 Z1501 32),Z2424,Z3458⟩,⟨⟨Z805,Z4157,Z805,Z805⟩,(R u36 Z1727 36),Z2658,Z3716⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3927,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1081 21),(R u36 Z2016 36),Z2902⟩,⟨⟨(R u1 Z408 1),Z4004,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u92 Z1315 92),Z2340,Z3292⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4095,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1545,(R u108 Z2466 108),Z3515⟩,⟨(R u85 (R u65 Z875 65) 85),Z1810,Z2684,Z3761⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3944,(R u36 Z151 36),(R u36 Z151 36)⟩,(R u21 Z1133 21),Z2057,(R u58 (R u57 Z2948 57) 58)⟩,⟨⟨Z472,(R Z4023 u106 106),Z472,Z472⟩,(R u92 Z1373 92),Z2375,Z3320⟩,⟨⟨(R Z668 u69 69),(R Z4122 u106 106),(R Z668 u69 69),(R Z668 u69 69)⟩,Z1571,(R Z2589 u122 122),Z3613⟩,⟨Z931,(R u101 Z1889 101),Z2777,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3880,(R u65 Z26 65),(R u65 Z26 65)⟩,Z989,(R u101 Z1936 101),Z2823⟩,⟨⟨Z287,Z3968,Z287,Z287⟩,(R u32 Z1196 32),(R u108 Z2201 108),Z3158⟩,⟨⟨Z520,Z4046,Z520,Z520⟩,(R u21 Z1455 21),Z2401,Z3412⟩,⟨⟨Z743,Z4144,Z743,Z743⟩,Z1659,(R Z2645 u123 123),Z3660⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3911,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1983,Z2855⟩,⟨⟨(R Z352 u69 69),Z3986,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1233 u96 96),(R u101 Z2310 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z550,Z4064,Z550,Z550⟩,(R u32 Z1512 32),Z2428,Z3491⟩,⟨⟨Z812,Z4161,Z812,Z812⟩,(R (R Z1760 u100 100) u106 106),Z2662,Z3724⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3932,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1104 85),(R u36 Z2023 36),Z2908⟩,⟨⟨(R u65 Z441 65),Z4009,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u92 Z1328 92),Z2344,Z3298⟩,⟨⟨(R u108 (R u92 Z610 92) 108),Z4099,(R u108 (R u92 Z610 92) 108),(R u108 (R u92 Z610 92) 108)⟩,Z1553,(R u108 Z2474 108),Z3522⟩,⟨Z898,(R u36 Z1822 36),(R Z2698 u100 100),Z3776⟩⟩,⟨⟨⟨Z158,(R Z3950 u106 106),Z158,Z158⟩,(R u85 Z1158 85),(R u121 Z2102 121),(R u58 (R u57 Z2952 57) 58)⟩,⟨⟨Z476,Z4027,Z476,Z476⟩,(R Z1393 u123 123),(R Z2380 u106 106),Z3325⟩,⟨⟨Z677,Z4126,Z677,Z677⟩,Z1595,Z2594,Z3617⟩,⟨Z944,(R u101 Z1894 101),Z2792,Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3885,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1010 u28 28),(R u101 Z1940 101),Z2832⟩,⟨⟨(R Z296 u69 69),Z3973,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1201,(R u108 Z2255 108),Z3192⟩,⟨⟨Z528,Z4051,Z528,Z528⟩,(R u85 Z1482 85),Z2413,Z3432⟩,⟨⟨Z764,Z4148,Z764,Z764⟩,(R u101 (R u65 Z1698 65) 101),(R u36 Z2650 36),Z3666⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3918,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1065 85),(R u101 Z1988 101),Z2866⟩,⟨⟨Z389,(R Z3996 u106 106),Z389,Z389⟩,(R u121 Z1271 121),(R u101 Z2317 101),Z3252⟩,⟨⟨Z556,Z4084,Z556,Z556⟩,(R u32 Z1516 32),Z2435,Z3501⟩,⟨⟨(R Z826 u96 96),Z4165,(R Z826 u96 96),(R Z826 u96 96)⟩,(R u36 Z1771 36),(R u36 Z2666 36),Z3749⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3936,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1108 85),(R u36 Z2030 36),(R u121 Z2939 121)⟩,⟨⟨Z455,Z4013,Z455,Z455⟩,(R (R Z1362 u25 25) u28 28),Z2353,Z3307⟩,⟨⟨(R Z644 u5 5),(R Z4114 u106 106),(R Z644 u5 5),(R Z644 u5 5)⟩,(R u32 Z1558 32),(R u121 Z2516 121),Z3564⟩,⟨Z908,(R u36 Z1834 36),(R u101 (R u85 Z2736 85) 101),Z3787⟩⟩,⟨⟨⟨Z162,Z3954,Z162,Z162⟩,(R u85 Z1168 85),Z2135,(R u58 (R u57 Z2956 57) 58)⟩,⟨⟨Z484,Z4031,Z484,Z484⟩,(R u92 Z1429 92),Z2385,Z3333⟩,⟨⟨(R Z694 u16 16),Z4131,(R Z694 u16 16),(R Z694 u16 16)⟩,Z1599,(R (R Z2616 u49 49) u59 59),Z3632⟩,⟨Z956,(R u101 (R Z1904 u69 69) 101),Z2796,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3897,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1015 u28 28),(R u37 Z1959 37),Z2840⟩,⟨⟨Z331,Z3978,Z331,Z331⟩,Z1215,(R u108 (R (R Z2270 u100 100) u106 106) 108),Z3204⟩,⟨⟨Z533,Z4056,Z533,Z533⟩,(R u85 Z1490 85),Z2417,Z3437⟩,⟨⟨Z774,Z4153,Z774,Z774⟩,(R u36 Z1723 36),Z2654,Z3680⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3922,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1076,(R u101 Z1998 101),(R Z2883 u64 64)⟩,⟨⟨Z402,Z4000,Z402,Z402⟩,Z1282,Z2329,(R Z3260 u123 123)⟩,⟨⟨Z560,Z4088,Z560,Z560⟩,Z1533,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3509⟩,⟨(R u21 (R u1 Z842 1) 21),Z1785,Z2677,Z3756⟩⟩,⟨⟨⟨Z139,Z3940,Z139,Z139⟩,Z1128,Z2047,(R u121 Z2943 121)⟩,⟨⟨Z463,Z4017,Z463,Z463⟩,(R (R Z1366 u28 28) u59 59),Z2365,(R Z3316 u96 96)⟩,⟨⟨Z650,(R Z4118 u106 106),Z650,Z650⟩,(R u32 Z1562 32),(R Z2564 u49 49),Z3577⟩,⟨Z927,(R (R u36 Z1843 36) u44 44),Z2753,Z3810⟩⟩,⟨⟨⟨Z178,Z3959,Z178,Z178⟩,Z1180,Z2188,(R u108 (R u92 Z3098 92) 108)⟩,⟨⟨(R Z507 u106 106),Z4036,(R Z507 u106 106),(R Z507 u106 106)⟩,(R u92 Z1436 92),Z2389,Z3341⟩,⟨⟨Z706,Z4136,Z706,Z706⟩,(R Z1603 u96 96),Z2627,Z3644⟩,⟨Z971,(R u37 Z1908 37),Z2802,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,Z983,(R u101 Z1933 101),Z2813⟩,⟨⟨(R Z270 u5 5),Z3964,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u32 Z1191 32),(R (R Z2196 u41 41) u59 59),(R u121 Z3144 121)⟩,⟨⟨Z517,Z4042,Z517,Z517⟩,(R (R u92 Z1446 92) u96 96),Z2395,Z3385⟩,⟨⟨Z722,Z4141,Z722,Z722⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z2641 u123 123),Z3654⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3907 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u92 Z1026 92),(R u37 Z1970 37),Z2851⟩,⟨⟨Z343,Z3983,Z343,Z343⟩,Z1227,(R u37 Z2278 37),(R Z3210 u122 122)⟩,⟨⟨Z545,Z4061,Z545,Z545⟩,(R u32 Z1503 32),Z2425,Z3460⟩,⟨⟨Z807,Z4158,Z807,Z807⟩,(R u36 Z1728 36),(R u36 Z2659 36),Z3719⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3929 u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1083 21),(R u36 Z2017 36),Z2903⟩,⟨⟨(R u1 Z417 1),Z4006,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 Z1316 92),Z2341,Z3293⟩,⟨⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z4096,(R (R (R Z590 u16 16) u28 28) u44 44),(R (R (R Z590 u16 16) u28 28) u44 44)⟩,Z1546,(R u108 Z2467 108),Z3517⟩,⟨Z883,Z1811,Z2686,Z3762⟩⟩,⟨⟨⟨Z155,Z3945,Z155,Z155⟩,(R u21 Z1142 21),(R Z2058 u100 100),(R u58 (R u57 Z2949 57) 58)⟩,⟨⟨Z473,Z4024,Z473,Z473⟩,(R u92 Z1375 92),(R Z2376 u106 106),Z3321⟩,⟨⟨(R Z669 u69 69),(R Z4123 u106 106),(R Z669 u69 69),(R Z669 u69 69)⟩,Z1572,(R Z2591 u122 122),Z3614⟩,⟨Z932,(R u101 Z1890 101),Z2778,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3881,(R u65 Z27 65),(R u65 Z27 65)⟩,Z990,(R u101 Z1937 101),Z2824⟩,⟨⟨Z288,(R Z3970 u106 106),Z288,Z288⟩,(R u32 Z1197 32),(R u108 Z2205 108),(R u58 Z3176 58)⟩,⟨⟨Z521,Z4047,Z521,Z521⟩,(R u21 Z1461 21),Z2408,Z3417⟩,⟨⟨Z744,Z4145,Z744,Z744⟩,(R u37 (R u1 Z1666 1) 37),(R Z2646 u123 123),Z3661⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3914,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),(R u101 Z1985 101),Z2856⟩,⟨⟨(R Z378 u16 16),Z3991,(R Z378 u16 16),(R Z378 u16 16)⟩,(R Z1234 u96 96),(R u101 Z2311 101),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z551,(R Z4081 u106 106),Z551,Z551⟩,(R u32 Z1513 32),Z2429,Z3495⟩,⟨⟨Z814,Z4162,Z814,Z814⟩,(R (R Z1762 u100 100) u106 106),(R u36 Z2663 36),Z3742⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3933,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1105 85),Z2025,Z2909⟩,⟨⟨(R u65 Z447 65),Z4010,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1339 u122 122),Z2345,Z3301⟩,⟨⟨(R u108 (R u92 Z611 92) 108),Z4100,(R u108 (R u92 Z611 92) 108),(R u108 (R u92 Z611 92) 108)⟩,(R u32 Z1554 32),(R u108 Z2478 108),Z3524⟩,⟨Z899,(R u36 Z1825 36),(R Z2699 u100 100),Z3783⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3951,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1159 85),(R u121 Z2106 121),(R u58 (R u57 Z2953 57) 58)⟩,⟨⟨Z477,Z4028,Z477,Z477⟩,(R u92 Z1422 92),(R Z2381 u106 106),Z3327⟩,⟨⟨Z688,Z4128,Z688,Z688⟩,Z1596,Z2604,Z3618⟩,⟨Z945,(R u101 Z1895 101),Z2793,Z3829⟩⟩⟩,⟨⟨⟨⟨Z35,Z3886,Z35,Z35⟩,(R Z1011 u28 28),(R u101 Z1941 101),Z2837⟩,⟨⟨(R Z298 u69 69),Z3974,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u32 Z1202 32),(R u108 Z2256 108),Z3193⟩,⟨⟨Z529,Z4052,Z529,Z529⟩,(R u85 Z1484 85),Z2414,Z3433⟩,⟨⟨Z771,Z4150,Z771,Z771⟩,(R u101 (R u65 Z1703 65) 101),Z2651,Z3668⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3919,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),(R u101 Z1995 101),(R Z2880 u64 64)⟩,⟨⟨Z396,Z3997,Z396,Z396⟩,(R u121 Z1274 121),(R u101 Z2320 101),Z3257⟩,⟨⟨Z557,Z4085,Z557,Z557⟩,Z1517,Z2437,Z3505⟩,⟨⟨(R Z829 u96 96),Z4166,(R Z829 u96 96),(R Z829 u96 96)⟩,(R u36 Z1773 36),(R u36 Z2667 36),Z3752⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3937,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1109 85),Z2031,(R u121 Z2940 121)⟩,⟨⟨Z459,Z4014,Z459,Z459⟩,(R (R (R Z1363 u25 25) u28 28) u59 59),Z2354,(R Z3312 u96 96)⟩,⟨⟨Z645,(R Z4115 u106 106),Z645,Z645⟩,(R u32 Z1559 32),Z2537,Z3570⟩,⟨Z922,(R (R u36 Z1839 36) u44 44),(R u101 (R u85 Z2742 85) 101),Z3789⟩⟩,⟨⟨⟨Z172,Z3955,Z172,Z172⟩,(R u85 Z1169 85),(R u58 Z2136 58),Z3052⟩,⟨⟨Z491,Z4032,Z491,Z491⟩,(R u92 Z1430 92),Z2386,Z3335⟩,⟨⟨(R Z697 u16 16),Z4132,(R Z697 u16 16),(R Z697 u16 16)⟩,(R Z1600 u96 96),(R (R Z2618 u49 49) u59 59),Z3635⟩,⟨Z959,Z1905,Z2797,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3900,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1016,(R u37 Z1960 37),Z2841⟩,⟨⟨Z333,Z3979,Z333,Z333⟩,Z1218,(R u108 (R (R Z2271 u100 100) u106 106) 108),(R Z3205 u122 122)⟩,⟨⟨Z538,Z4057,Z538,Z538⟩,(R u85 Z1493 85),Z2418,Z3439⟩,⟨⟨Z775,Z4154,Z775,Z775⟩,(R u36 Z1724 36),(R u36 Z2655 36),Z3707⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3923,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1077 21),(R u101 Z2000 101),(R Z2884 u64 64)⟩,⟨⟨Z403,Z4001,Z403,Z403⟩,Z1288,Z2330,(R Z3262 u123 123)⟩,⟨⟨Z565,Z4089,Z565,Z565⟩,Z1536,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3510⟩,⟨(R u85 (R u65 Z862 65) 85),Z1791,Z2678,Z3758⟩⟩,⟨⟨⟨Z141,Z3941,Z141,Z141⟩,Z1129,Z2051,(R u121 Z2944 121)⟩,⟨⟨Z466,Z4018,Z466,Z466⟩,(R u92 Z1369 92),Z2369,Z3317⟩,⟨⟨Z651,(R Z4119 u106 106),Z651,Z651⟩,(R u32 Z1563 32),Z2574,Z3578⟩,⟨Z928,(R (R u36 Z1844 36) u44 44),Z2764,Z3816⟩⟩,⟨⟨⟨Z179,Z3960,Z179,Z179⟩,Z1182,(R (R (R Z2191 u41 41) u44 44) u59 59),(R u121 Z3132 121)⟩,⟨⟨Z512,Z4037,Z512,Z512⟩,(R u92 Z1440 92),Z2390,Z3352⟩,⟨⟨Z718,Z4137,Z718,Z718⟩,(R Z1604 u96 96),Z2630,Z3645⟩,⟨Z972,(R u37 Z1910 37),Z2803,Z3862⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
