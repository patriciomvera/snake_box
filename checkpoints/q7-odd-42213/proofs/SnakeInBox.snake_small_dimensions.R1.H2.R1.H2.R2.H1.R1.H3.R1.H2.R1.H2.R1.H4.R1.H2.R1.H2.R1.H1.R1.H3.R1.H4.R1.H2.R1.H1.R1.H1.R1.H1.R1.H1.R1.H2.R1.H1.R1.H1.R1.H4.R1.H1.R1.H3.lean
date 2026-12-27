import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2692195 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 131952670539816) (lf 155653) (lf 155653)) (lf 1433773) (lf 15906513101) (lf 1859763)) (node (node (lf 110510650499205) (lf 15772221512) (lf 110510650499205) (lf 110510650499205)) (lf 106114751733905) (lf 8043744303020015894674) (lf 3391749)) (node (lf 12282159251) (lf 106115557187765) (lf 15101321423) (lf 3293511)) (node (lf 1351843) (lf 125907840344261) (lf 9150666052578913616040) (lf 3187075))) (node (node (node (lf 2483101701) (lf 16912908340) (lf 2483101701) (lf 2483101701)) (lf 12684992677) (lf 100949364644900102929432590) (lf 1007675)) (node (node (lf 13892722831) (lf 131955757547606) (lf 13892722831) (lf 13892722831)) (lf 12282388627) (lf 1540282755446358086) (lf 3227927)) (node (lf 87970997764232) (lf 106115691405495) (lf 1153045214564941984) (lf 3391829)) (node (lf 125905692598437) (lf 12027628456416746422278) (lf 132507057823949) (lf 116557896908816))) (node (node (node (lf 13221666949) (lf 109964048269376) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 62128917192781) (lf 1139548160517701820)) (node (node (lf 1543675923) (lf 2031723) (lf 1543675923) (lf 1543675923)) (lf 30239992635415) (lf 16846135515) (lf 3457321)) (node (lf 6241624097) (lf 1441187618913386528) (lf 1062977070778040516) (lf 3473761)) (node (lf 96218610196615) (lf 44535120437257) (lf 1080995317913600174) (lf 1335363))) (node (node (node (lf 13355901063) (lf 15033172035) (lf 13355901063) (lf 13355901063)) (lf 35737416605713) (lf 132506252353737) (lf 141303956250849)) (node (lf 5704687637) (lf 94905178124558541550665754) (lf 139103322218701) (lf 3424567)) (node (lf 6510092321) (lf 811075) (lf 15638241449) (lf 3211631)) (node (lf 1333091880732491784) (lf 1794253) (lf 9445818463007429755056) (lf 2031651)))) (node (node (node (node (lf 1106053) (lf 105565196386356) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 13758931085) (lf 16712130775)) (node (node (lf 13490069641) (lf 117661971955796) (lf 13490069641) (lf 13490069641)) (lf 8855301943827497320616) (lf 12544200348022960848916) (lf 3522821)) (node (lf 1761431) (lf 139101174472885) (lf 1843297) (lf 3424585)) (node (lf 1351717) (lf 125908377247941) (lf 1007723) (lf 3383707))) (node (node (node (lf 2483200005) (lf 109963377180726) (lf 2483200005) (lf 2483200005)) (lf 15906349229) (lf 14966972615) (lf 1135045110511911098)) (node (node (lf 927837190414786694) (lf 15033262176) (lf 927837190414786694) (lf 927837190414786694)) (lf 1387141674136125476) (lf 1108007568553951430) (lf 3391773)) (node (lf 10738647176) (lf 12953575599) (lf 1859683) (lf 3359063)) (node (lf 99517413499013) (lf 113812943986823) (lf 139104127590605) (lf 16644177936))) (node (node (node (lf 1543577607) (lf 125357211287616) (lf 1543577607) (lf 1543577607)) (lf 16040452263) (lf 62128917192721) (lf 7449862207)) (node (node (lf 12013707411) (lf 16644964464) (lf 12013707411) (lf 12013707411)) (lf 1396146124410372118) (lf 9224371956933029675162) (lf 3244331)) (node (lf 10478164998020239884300) (lf 106115557105825) (lf 1062977070777794724) (lf 3228003)) (node (lf 11342766215) (lf 1477224663142137864) (lf 62129722499121) (lf 14227767331))) (node (node (node (lf 40134925950983) (lf 876611) (lf 40134925950983) (lf 40134925950983)) (lf 62125695639569) (lf 8855378520966094717072) (lf 1157563658807279808)) (node (lf 117110136283283) (lf 16845889723) (lf 53332690034775) (lf 3391803)) (node (lf 1843361) (lf 1859779) (lf 16712016073) (lf 3375473)) (node (lf 128104447402121) (lf 1925339) (lf 811091) (lf 98967321215016)))) (node (node (node (node (lf 1204359) (lf 116560312827956) (lf 1204359) (lf 1204359)) (lf 7315267629) (lf 5436465223) (lf 16577650871)) (node (node (lf 3020038157) (lf 15772319828) (lf 3020038157) (lf 3020038157)) (lf 3959857203) (lf 1531274456545656852) (lf 3293449)) (node (lf 12282159251) (lf 1564735) (lf 1585320401457348640) (lf 3162443)) (node (lf 55528894308389) (lf 7822338331541218279556) (lf 2056427) (lf 3506559))) (node (node (node (lf 9463472261) (lf 125356540198966) (lf 9463472261) (lf 9463472261)) (lf 7449485359) (lf 14966972559) (lf 139105067049149)) (node (node (lf 82209907429036952849055752) (lf 16913268832) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1387141674136010772) (lf 1108007568553853078) (lf 3309861)) (node (lf 6107127827) (lf 1581121) (lf 59930162520133) (lf 3490135)) (node (lf 8412490009117514285188) (lf 14430101703) (lf 1957999) (lf 12080021539))) (node (node (node (lf 4764917767) (lf 16644571200) (lf 4764917767) (lf 4764917767)) (lf 8781505959783715618958) (lf 114912858284177) (lf 210014103650366)) (node (lf 14161240211) (lf 1107989974220161190) (lf 6241869909) (lf 3375413)) (node (lf 855771900466610318) (lf 1153027620231151776) (lf 1108016365787955366) (lf 3391845)) (node (lf 1384489) (lf 1044949476249747652) (lf 1657386792527724592) (lf 15033172003))) (node (node (node (lf 9740061023700435124228) (lf 2031811) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 132503030849705) (lf 5704933395) (lf 3195139)) (node (lf 117110136283269) (lf 1548349) (lf 6510338127) (lf 3440961)) (node (lf 15100813457) (lf 42336097181701) (lf 132506789388489) (lf 3482023)) (node (lf 1044931881915957412) (lf 6241787981) (lf 2056439) (lf 13087604776)))) (node (node (node (node (lf 1597587) (lf 12080472116) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 7449731143) (lf 16712122600)) (node (node (lf 1216014783430647814) (lf 123159664394326) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 12282405043) (lf 990909030104334484) (lf 3457297)) (node (lf 14429642887) (lf 4362592311) (lf 123710025212113) (lf 3342667)) (node (lf 55528894275589) (lf 1630279) (lf 62129722466349) (lf 98965710602256))) (node (node (node (lf 10000375941) (lf 16644489270) (lf 10000375941) (lf 10000375941)) (lf 7449600047) (lf 53331750412361) (lf 139104127525053)) (node (node (lf 7674638247921714299016) (lf 16644866148) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 99517749035156) (lf 6376087635) (lf 3326247)) (node (lf 14698373275) (lf 1441187619047702576) (lf 1603336999258325028) (lf 3318163)) (node (lf 30239321546759) (lf 1646665) (lf 16175194319) (lf 12885426211))) (node (node (node (lf 13355786375) (lf 14227767363) (lf 13355786375) (lf 13355786375)) (lf 35737416622097) (lf 123709085556937) (lf 141304224751809)) (node (lf 5704425491) (lf 9076653868811560468630) (lf 6241820749) (lf 3506485)) (node (lf 999903581619536014) (lf 1597507) (lf 1108016365385072806) (lf 3178861)) (node (lf 1333091880732508196) (lf 1044949476249731208) (lf 9445818464107210014928) (lf 1925155))) (node (node (node (lf 11342520455) (lf 117661166649416) (lf 11342520455) (lf 11342520455)) (lf 97318390276241) (lf 14698586323) (lf 3293443)) (node (lf 47832446984199) (lf 35738221977645) (lf 123710025195735) (lf 3547567)) (node (lf 303139) (lf 55531042086981) (lf 128108474212521) (lf 3391859)) (node (lf 385069) (lf 7315628109) (lf 2056419) (lf 123156577386536))))) (node (node (node (node (node (lf 155655) (lf 16644374568) (lf 155655) (lf 155655)) (lf 1532077) (lf 14027432077) (lf 1728691)) (node (node (lf 11342520453) (lf 131954818023496) (lf 11342520453) (lf 11342520453)) (lf 132504104607913) (lf 1744981) (lf 3416479)) (node (lf 14429642899) (lf 139101174472891) (lf 14967070935) (lf 3342663)) (node (lf 1368227) (lf 125908377215173) (lf 893035) (lf 3219847))) (node (node (node (lf 4630585349) (lf 105565330604086) (lf 4630585349) (lf 4630585349)) (lf 11611185293) (lf 14027448519) (lf 16980599003)) (node (node (lf 11745222791) (lf 16644751446) (lf 11745222791) (lf 11745222791)) (lf 12550824083) (lf 1540282755446358038) (lf 3277079)) (node (lf 87970997764232) (lf 12953575611) (lf 9445746397716005126304) (lf 3473749)) (node (lf 99517145063557) (lf 12027664488512300269574) (lf 132507057823917) (lf 117657408552976))) (node (node (node (lf 13221798021) (lf 116561118134336) (lf 13221798021) (lf 13221798021)) (lf 16040468655) (lf 62128917192777) (lf 1153060608667254972)) (node (node (lf 1812127763) (lf 2031851) (lf 1812127763) (lf 1812127763)) (lf 34638307581975) (lf 16846151899) (lf 3506473)) (node (lf 6241624085) (lf 141300197744829) (lf 1062977070778040484) (lf 3490145)) (node (lf 11745435815) (lf 1477224663142154308) (lf 1974385) (lf 1597603))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (lf 62126769446957) (lf 123709085524113) (lf 141303956250817)) (node (lf 46732801122309) (lf 12819341499) (lf 139103053717709) (lf 3473719)) (node (lf 53330676293649) (lf 1614019) (lf 16712081641) (lf 3244399)) (node (lf 97318121824421) (lf 1695939) (lf 1007715) (lf 2031779)))) (node (node (node (node (lf 1204357) (lf 12080144436) (lf 1204357) (lf 1204357)) (lf 1053944579064430754) (lf 14832738445) (lf 16712130743)) (node (node (lf 13490266249) (lf 123159530176596) (lf 13490266249) (lf 13490266249)) (lf 8855234388183685070992) (lf 1531274456545771540) (lf 3547567)) (node (lf 12282159239) (lf 139101174472877) (lf 53332689952801) (lf 3457353)) (node (lf 29140078370853) (lf 117111747289221) (lf 1941739) (lf 3408255))) (node (node (node (lf 4630683653) (lf 116560447045686) (lf 4630683653) (lf 4630683653)) (lf 1433647) (lf 16040714439) (lf 141304224768221)) (node (node (lf 1187857) (lf 15772418144) (lf 1187857) (lf 1187857)) (lf 1387141674136125460) (lf 999917328870719638) (lf 3522845)) (node (lf 10738630792) (lf 12819325111) (lf 13060772240729089523746) (lf 3408215)) (node (lf 125906229502117) (lf 14430052551) (lf 139104127590573) (lf 16912613392))) (node (node (node (lf 2617319431) (lf 12885778496) (lf 2617319431) (lf 2617319431)) (lf 12819226767) (lf 101553901283135817486237712) (lf 210014909087838)) (node (node (lf 14161191059) (lf 16913399920) (lf 14161191059) (lf 14161191059)) (lf 1396149973036613654) (lf 1810525) (lf 3309867)) (node (lf 12819112091) (lf 141300197728417) (lf 15637995687) (lf 3309923)) (node (lf 12282355879) (lf 114912455614661) (lf 1657386792662171728) (lf 14228414548))) (node (node (node (lf 40133315338245) (lf 16107044931) (lf 40133315338245) (lf 40133315338245)) (lf 62126769446929) (lf 1728595) (lf 1157561459784024256)) (node (lf 12147925125) (lf 12550824091) (lf 6510338139) (lf 3350935)) (node (lf 12953329809) (lf 1613893) (lf 16712016041) (lf 3408241)) (node (lf 97318121808009) (lf 1053962173398220994) (lf 811059) (lf 100066832859176)))) (node (node (node (node (lf 1335431) (lf 117659824472116) (lf 1335431) (lf 1335431)) (lf 4094009381) (lf 6376005711) (lf 140754200477928)) (node (node (lf 112161729937549) (lf 131955623329876) (lf 112161729937549) (lf 112161729937549)) (lf 3557187603) (lf 120960574963908) (lf 3326217)) (node (lf 14429642899) (lf 35738356244535) (lf 12986944728738600452128) (lf 3195211)) (node (lf 55528088969221) (lf 8412634141899923931268) (lf 1941613) (lf 3539327))) (node (node (node (lf 10000343173) (lf 12214689846) (lf 10000343173) (lf 10000343173)) (lf 4228243495) (lf 16040714383) (lf 141304224653533)) (node (node (lf 79724190736521) (lf 15301697636) (lf 79724190736521) (lf 79724190736521)) (lf 103915996881045) (lf 9076798001593970114710) (lf 3211559)) (node (lf 6107389979) (lf 35738356260913) (lf 59930162274341) (lf 3539287)) (node (lf 8412526040113556504708) (lf 13893165191) (lf 7584211023) (lf 12080930868))) (node (node (node (lf 4765048839) (lf 16913006656) (lf 4765048839) (lf 4765048839)) (lf 1450033) (lf 132506252353743) (lf 1720442135247568958)) (node (lf 7748434236364146507923) (lf 1107989974220161174) (lf 53332555767885) (lf 3391797)) (node (lf 999887088542466190) (lf 9445602264933595480224) (lf 1071984269831225510) (lf 3457381)) (node (lf 22542605918217) (lf 936859236700815496) (lf 141303419363565) (lf 15033720928))) (node (node (node (lf 9740205138888510980100) (lf 2064451) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 106114751783057) (lf 6107619411) (lf 3227907)) (node (lf 954862087049461892) (lf 35738222026805) (lf 6376087639) (lf 3473729)) (node (lf 15101075617) (lf 55531042054213) (lf 132506789388457) (lf 3506545)) (node (lf 1044928033423917192) (lf 7315529805) (lf 2023651) (lf 109962437656616)))) (node (node (node (node (lf 873787397950718084) (lf 15772057652) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879686309) (lf 5302181903) (lf 17181909224)) (node (node (lf 9731956871) (lf 125358687682646) (lf 9731956871) (lf 9731956871)) (lf 12550840499) (lf 120960574849172) (lf 3522833)) (node (lf 14429905047) (lf 4362592303) (lf 141302345474209) (lf 3359055)) (node (lf 88253503491431971867082756) (lf 47834058006599) (lf 13429734148749316948012) (lf 105562780467216))) (node (node (node (lf 11074117765) (lf 16912924726) (lf 11074117765) (lf 11074117765)) (lf 7449468943) (lf 62127843434569) (lf 1153060609606910172)) (node (node (lf 7674638256168252850312) (lf 16913301604) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 846776247694688404) (lf 6376087579) (lf 3375401)) (node (lf 119859250946194) (lf 1441187619047702560) (lf 1603340847750348836) (lf 3375457)) (node (lf 10846892702916925472774) (lf 44535120453701) (lf 16175194287) (lf 12886237248))) (node (node (node (lf 11208351879) (lf 14228676692) (lf 11208351879) (lf 11208351879)) (lf 62126769446959) (lf 132505178579145) (lf 141304224686305)) (node (lf 46732801122323) (lf 1531963) (lf 139103322218715) (lf 3522869)) (node (lf 1318945) (lf 565315) (lf 16175145189) (lf 3195245)) (node (lf 10920688686960707141640) (lf 12175328519692063703106) (lf 8892402629997261095088) (lf 1925283))) (node (node (node (lf 13490004103) (lf 123158724870216) (lf 13490004103) (lf 13490004103)) (lf 132503030833321) (lf 14295916691) (lf 3318163)) (node (lf 1252030384766599174) (lf 4362575925) (lf 15101321435) (lf 3178821)) (node (lf 319523) (lf 55531042021381) (lf 136905372803273) (lf 3539315)) (node (lf 483373) (lf 7315496973) (lf 2056403) (lf 125355600674856))))) (node (node (node (node (node (lf 548871) (lf 16912810024) (lf 548871) (lf 548871)) (lf 1433763) (lf 14832738501) (lf 1126035161941164210)) (node (node (lf 13490004101) (lf 16644636744) (lf 13490004101) (lf 13490004101)) (lf 132503030800529) (lf 51132995510293) (lf 3449251)) (node (lf 1237127) (lf 139100906021045) (lf 14967038159) (lf 3375433)) (node (lf 1466531) (lf 117111478853765) (lf 909419) (lf 3416479))) (node (node (node (lf 2483134469) (lf 12214362166) (lf 2483134469) (lf 2483134469)) (lf 15906218149) (lf 14966989007) (lf 16980598971)) (node (node (lf 13892706439) (lf 16913186902) (lf 13892706439) (lf 13892706439)) (lf 1482805) (lf 1540278906820018198) (lf 3293463)) (node (lf 10738647188) (lf 106115691372719) (lf 1153045214564843680) (lf 3490133)) (node (lf 125906229469349) (lf 118211393167559) (lf 139104396091597) (lf 123154966773776))) (node (node (node (lf 7231862348606289805445) (lf 117660629778496) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12819226791) (lf 53331750363153) (lf 8255299647)) (node (node (lf 10134659219) (lf 2064491) (lf 10134659219) (lf 10134659219)) (lf 1396149973036711974) (lf 14967070875) (lf 3522857)) (node (lf 6241624077) (lf 141300197744817) (lf 1044961022799544484) (lf 3514795)) (node (lf 100616656707719) (lf 1477220814650114056) (lf 62129856946257) (lf 13422362659))) (node (node (node (lf 7305658333200028598407) (lf 15301640259) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416572945) (lf 132506252353681) (lf 141303956119745)) (node (lf 12147925139) (lf 16845873339) (lf 1135030266232520908) (lf 3506487)) (node (lf 1319057) (lf 1630403) (lf 16175145161) (lf 3285391)) (node (lf 92919941079177) (lf 1794255) (lf 1007699) (lf 2064419)))) (node (node (node (node (lf 1335429) (lf 13087703092) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 8707854109071898083468) (lf 2023639)) (node (node (lf 7379454313395251101828) (lf 125358553464916) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1466419) (lf 1531270608053633044) (lf 3383707)) (node (lf 14429642887) (lf 139100905971885) (lf 1585320401457348688) (lf 3490121)) (node (lf 55528357437477) (lf 125907840311429) (lf 1958123) (lf 3441023))) (node (node (node (lf 4630814725) (lf 117659958689846) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 13893165199) (lf 141304224768189)) (node (node (lf 82209907429036952849072140) (lf 131956428636256) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1387137825643986964) (lf 1108007568553951382) (lf 3178789)) (node (lf 1269787) (lf 12819292335) (lf 1876195) (lf 3424599)) (node (lf 125906229436549) (lf 118210990497927) (lf 8855504637150434525356) (lf 11274616867))) (node (node (node (lf 4764803079) (lf 15772155968) (lf 4764803079) (lf 4764803079)) (lf 16040583343) (lf 123709085573321) (lf 210014909087806)) (node (node (lf 12013723795) (lf 2064632) (lf 12013723795) (lf 12013723795)) (lf 11437260579116744491030) (lf 53332555817045) (lf 3326251)) (node (lf 14966595727) (lf 869299194305052832) (lf 16040648871) (lf 3342691)) (node (lf 12282290311) (lf 110514274869385) (lf 1657386792662171696) (lf 14362001443))) (node (node (node (lf 40134925950981) (lf 16107724912) (lf 40134925950981) (lf 40134925950981)) (lf 106114751783081) (lf 5839167571) (lf 3162371)) (node (lf 14295408773) (lf 16845856923) (lf 53332690001999) (lf 3375425)) (node (lf 15101075617) (lf 46734412161093) (lf 15638012073) (lf 3441009)) (node (lf 128104447385737) (lf 1679437) (lf 679987) (lf 105564391079976)))) (node (node (node (node (lf 1597575) (lf 123157382692916) (lf 1597575) (lf 1597575)) (lf 3020201997) (lf 7449747535) (lf 140754200477928)) (node (node (lf 112161729912964) (lf 16644735060) (lf 112161729912964) (lf 112161729912964)) (lf 3959873587) (lf 120960574963860) (lf 3293455)) (node (lf 118209782145171) (lf 4362592315) (lf 1585320401457250336) (lf 3244363)) (node (lf 55528894341157) (lf 8412670170696942895236) (lf 62129722662989) (lf 9663963152))) (node (node (node (lf 11074084997) (lf 15772074038) (lf 11074084997) (lf 11074084997)) (lf 7449468967) (lf 8781650092566125265038) (lf 141304224653501)) (node (node (lf 6493974569610265067656) (lf 15772450916) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103366241173668) (lf 6376104027) (lf 3227943)) (node (lf 12550627475) (lf 35738221944865) (lf 1603340847750594628) (lf 3359067)) (node (lf 1368103) (lf 14430036103) (lf 7584210991) (lf 12214255651))) (node (node (node (lf 10134560903) (lf 13422362691) (lf 10134560903) (lf 10134560903)) (lf 35737416622121) (lf 123709085573265) (lf 141304224751857)) (node (lf 1220629) (lf 1107986125593821334) (lf 6510321749) (lf 3424565)) (node (lf 999903581619568790) (lf 1153027620231053472) (lf 1108013066850189478) (lf 3506533)) (node (lf 26940786647049) (lf 1044945627757707400) (lf 132507192107217) (lf 15301640227))) (node (node (node (lf 9731907719) (lf 2064579) (lf 9731907719) (lf 9731907719)) (lf 132504104607919) (lf 5839151123) (lf 3252619)) (node (lf 1237015) (lf 4362575931) (lf 6376054863) (lf 3506497)) (node (lf 123708011454609) (lf 46734143692805) (lf 136904835899593) (lf 3539313)) (node (lf 1044931881915957384) (lf 6241755205) (lf 2023635) (lf 116559507521576)))) (node (node (node (node (lf 1089541) (lf 131953475846196) (lf 1089541) (lf 1089541)) (lf 11879686285) (lf 7449862223) (lf 2056315)) (node (node (lf 96216999387271) (lf 14362173526) (lf 96216999387271) (lf 96216999387271)) (lf 12148170899) (lf 1761367) (lf 3162391)) (node (lf 118209782145159) (lf 4228341815) (lf 1153045214564942032) (lf 3178833)) (node (lf 88255274378863047984037892) (lf 47833655336967) (lf 13429720636300764741676) (lf 9664225296))) (node (node (node (lf 13221601413) (lf 12885450816) (lf 13221601413) (lf 13221601413)) (lf 91277957943850287122137102) (lf 53331750395977) (lf 1153060609606910140)) (node (node (lf 7674638256168252833928) (lf 16107044971) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103366241058964) (lf 104576584825608357357961242) (lf 3408169)) (node (lf 4093911061) (lf 11806208975238779502624) (lf 130307766132933) (lf 3408225)) (node (lf 10846928735012479320070) (lf 40136939708425) (lf 132507191861423) (lf 548899))) (node (node (node (lf 13355835527) (lf 14362001475) (lf 13355835527) (lf 13355835527)) (lf 35737416605737) (lf 132506252353741) (lf 141304224686273)) (node (lf 3556941829) (lf 4228358203) (lf 139103053766869) (lf 3359031)) (node (lf 4362346513) (lf 581699) (lf 16712016101) (lf 3309933)) (node (lf 1333088032240467976) (lf 1695949) (lf 9445818464107209818288) (lf 16107044899))) (node (node (node (lf 110512261111943) (lf 125357748158536) (lf 110512261111943) (lf 110512261111943)) (lf 106114751766673) (lf 14698602707) (lf 3326211)) (node (lf 1252047976952643590) (lf 4362575917) (lf 123710025162959) (lf 3162439)) (node (lf 417827) (lf 97926681079912863791333380) (lf 136905372803241) (lf 3252619)) (node (lf 876591) (lf 14027432133) (lf 2056371) (lf 11275165736))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100067638165556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532079) (lf 15906480325) (lf 2040055)) (node (node (lf 11342585993) (lf 16913072200) (lf 11342585993) (lf 11342585993)) (lf 132504104607889) (lf 1531274456545771588) (lf 3514795)) (node (lf 1499287) (lf 106115557138605) (lf 1008928926708973774) (lf 3408201)) (node (lf 1859747) (lf 125907571875973) (lf 876643) (lf 3359103))) (node (node (node (lf 4630618117) (lf 13087719478) (lf 4630618117) (lf 4630618117)) (lf 12684992653) (lf 16040730831) (lf 16846119099)) (node (node (lf 13892968591) (lf 125359358771296) (lf 13892968591) (lf 13892968591)) (lf 33538661834789) (lf 1540282755446259734) (lf 3326231)) (node (lf 10067542152) (lf 12953575607) (lf 1153045214430625952) (lf 3539285)) (node (lf 125905424130181) (lf 13893181639) (lf 139104396091565) (lf 131951059927056))) (node (node (node (lf 1105927) (lf 123158187999296) (lf 1105927) (lf 1105927)) (lf 11745419407) (lf 62127843385361) (lf 8255168575)) (node (node (lf 10403094675) (lf 2064619) (lf 10403094675) (lf 10403094675)) (lf 1396149973036711958) (lf 14698569883) (lf 3195179)) (node (lf 10478020867438598586380) (lf 141300197744801) (lf 1062975421309026468) (lf 3539297)) (node (lf 12282306727) (lf 1477224663142154248) (lf 62129856946225) (lf 13423108168))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 62126769446953) (lf 8855446076609906966728) (lf 1157563659344281824)) (node (lf 14295408787) (lf 12819325083) (lf 1826911) (lf 3522871)) (node (lf 1581217) (lf 1728707) (lf 16175145129) (lf 3342703)) (node (lf 128104447402149) (lf 1794243) (lf 1007667) (lf 2064547)))) (node (node (node (node (lf 1597573) (lf 109963242962996) (lf 1597573) (lf 1597573)) (lf 4094042157) (lf 1695823) (lf 2023607)) (node (node (lf 1140957189) (lf 14227955796) (lf 1140957189) (lf 1140957189)) (lf 3691421747) (lf 12544200348022960848916) (lf 3178761)) (node (lf 14429905047) (lf 864795044787683500) (lf 12986944728738600452128) (lf 3539273)) (node (lf 29139809902597) (lf 125908377182341) (lf 1925347) (lf 3473791))) (node (node (node (lf 78582687194285503361908741) (lf 123157516910646) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4228259887) (lf 16040845519) (lf 139105067180221)) (node (node (lf 82209907429036952849072136) (lf 16644833376) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11363464594523139899412) (lf 1108003719927611542) (lf 3227941)) (node (lf 3959644179) (lf 864796144299327662) (lf 1876069) (lf 3473751)) (node (lf 6641602578041397330052) (lf 13490512007) (lf 9298240007368015970476) (lf 11275624488))) (node (node (node (lf 2617434119) (lf 131954281152576) (lf 2617434119) (lf 2617434119)) (lf 16040452239) (lf 132505178595529) (lf 210014908956734)) (node (lf 14161207443) (lf 855784546461073558) (lf 6510321755) (lf 3359023)) (node (lf 14966841505) (lf 1153027620231151792) (lf 1108016365787955398) (lf 3375461)) (node (lf 6715398561535624495238) (lf 128106595131529) (lf 1657386792661942320) (lf 14362632278))) (node (node (node (lf 40134926016521) (lf 2031683) (lf 40134926016521) (lf 40134926016521)) (lf 97318524493969) (lf 6107603027) (lf 3187075)) (node (lf 14295670933) (lf 9224227824150620029082) (lf 6510338135) (lf 3408193)) (node (lf 12953329809) (lf 55530505183301) (lf 136905372803301) (lf 3457393)) (node (lf 792726454291169416) (lf 5436448837) (lf 1666398938913718322) (lf 11274838056)))) (node (node (node (node (lf 1335443) (lf 125356405981236) (lf 1335443) (lf 1335443)) (lf 7315234853) (lf 6375989319) (lf 17181909238)) (node (node (lf 1171471) (lf 16913170516) (lf 1171471) (lf 1171471)) (lf 3691405331) (lf 117112082825364) (lf 3326223)) (node (lf 12282159239) (lf 35738356211759) (lf 1585320401323032608) (lf 3293515)) (node (lf 55528357404677) (lf 8412670172895966150788) (lf 62129722662957) (lf 92368640737296))) (node (node (node (lf 13221568645) (lf 131953610063926) (lf 13221568645) (lf 13221568645)) (lf 4228243471) (lf 1712209) (lf 141304224522429)) (node (node (lf 7674566190327676371080) (lf 131956697071716) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103366241173652) (lf 8255152219) (lf 3309863)) (node (lf 14698111123) (lf 11806208975238779502624) (lf 1603340847750594596) (lf 3211615)) (node (lf 30239724216359) (lf 7896134315035445444742) (lf 13503521126143666798638) (lf 12215148598))) (node (node (node (lf 11208302727) (lf 13423370312) (lf 11208302727) (lf 11208302727)) (lf 62125695688745) (lf 132505178595473) (lf 141304224751841)) (node (lf 3556941843) (lf 1107989974220062870) (lf 6510321741) (lf 3473717)) (node (lf 999903581619568782) (lf 1153027620096835744) (lf 1108016365787725990) (lf 3539301)) (node (lf 10920688686960707141640) (lf 1044949476249747592) (lf 141303419117745) (lf 15302156388))) (node (node (node (lf 110510650499207) (lf 116561655005256) (lf 110510650499207) (lf 110510650499207)) (lf 106114751766697) (lf 14430150867) (lf 3260675)) (node (lf 47832446984211) (lf 4094124085) (lf 12913153249393756520526) (lf 3522881)) (node (lf 1335331) (lf 55530236715013) (lf 136904835899561) (lf 3359091)) (node (lf 1044931881915941000) (lf 7315497029) (lf 2023603) (lf 117659019165736)))) (node (node (node (node (lf 1409359877) (lf 16644472884) (lf 1409359877) (lf 1409359877)) (lf 15906250925) (lf 7449731087) (lf 1007707)) (node (node (lf 11745239183) (lf 15772336214) (lf 11745239183) (lf 11745239183)) (lf 12550856883) (lf 52232641372183) (lf 3211543)) (node (lf 10805764245) (lf 4228309039) (lf 1013431976714698912) (lf 3375445)) (node (lf 99517413531813) (lf 47834057990151) (lf 139104396091621) (lf 109960827043856))) (node (node (node (lf 11074183301) (lf 13087801408) (lf 11074183301) (lf 11074183301)) (lf 11879702695) (lf 62127843418185) (lf 1153060609606779068)) (node (node (lf 1204243) (lf 16108052592) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 14967087323) (lf 3424553)) (node (lf 6241394709) (lf 1441187619047604256) (lf 128108474179749) (lf 3440993)) (node (lf 100617059377319) (lf 44535120453641) (lf 16040714415) (lf 1597475))) (node (node (node (lf 11208417415) (lf 14362894422) (lf 11208417415) (lf 11208417415)) (lf 62125695672361) (lf 123709085556881) (lf 141304224555201)) (node (lf 5704425477) (lf 8254890043) (lf 139103322218709) (lf 3408183)) (node (lf 6509830161) (lf 680003) (lf 15638241481) (lf 3342701)) (node (lf 1333091880732508168) (lf 1679555) (lf 9445818464106941382832) (lf 16107462768))) (node (node (node (lf 9731907717) (lf 13422649416) (lf 9731907717) (lf 9731907717)) (lf 132504104607917) (lf 14430134419) (lf 3350935)) (node (lf 1237139) (lf 4094074925) (lf 15101321431) (lf 3227975)) (node (lf 811043) (lf 117111747322053) (lf 136904835670185) (lf 3449251)) (node (lf 10994736881380318609442) (lf 14832771277) (lf 1859795) (lf 15771959336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb3e16785f705ad 0xb4a16bc77f0e7d 0x11b425148cf8532 0x234e2f2864e91a3) (w 0x1ca246ac7850ea1 0x236638288d78f12 0xb1246dc7890db9 0x6740ff831f036e)) (q (w 0x19bc33a86ad0d92 0x2376003866d0ce6 0x154246fc24f0151 0xe4a470c5f70c02) (w 0x124c24a859f0082 0x238e23c86230c76 0x239632785e7058d 0x1a14343878d0dca))) (q (q (w 0xfaa342c72d0e62 0x128a473c50109f6 0x17ec24a48e98bda 0x11b424548eb8c76) (w 0x23be3c4878691db 0x23c607f81050035 0x12ae25585f50961 0x12c6150829f0275)) (q (w 0x23ce34687870ca1 0x2074410859f102d 0x196432b884691eb 0x22c4332885291ef) (w 0x17c431d466591ee 0x23ee0b4812891f3 0x23f619183290415 0x1aa247fc1670251)))) (q (q (q (w 0x3bc24a46a98f0a 0x240e2bf861a9203 0x1ca4482c7890e3d 0x11b42508489120f) (w 0x24263c286ee8913 0x1cea485c7830e25 0x243e3c3890d8f12 0x1ddc2f749118a2a)) (q (w 0x1e1c32747778d1a 0x1b52489c6ed0d1a 0xeb403246d58efe 0x245e46d86d0922b) (w 0x1c8248cc5e90a71 0x247639e891b8f0a 0x1ca248fc5790a81 0x2486250890d921a))) (q (q (w 0x1d0a479c8f30e75 0x249637a89238e8a 0x24a619e89278a2a 0xb4a484c9090da5) (w 0x1b4c156492b8c22 0xeac257492d8d06 0x1a1c36c82ac925f 0x13fc25649318e4a)) (q (w 0x24d62f2864a9267 0x1cf428b49378942 0x124a49cc7210d06 0x1bbc1a0493b86fe) (w 0x24fe4938340927b 0x1bb24a0c3190c9d 0x1bb419f49438f12 0x3ea4a2c7870d1a))))) (q (q (q (q (w 0x236c37649478d3e 0x1bc436a82b09293 0x15ec30d4337866e 0x252e2fb82b68af7) (w 0xd5a4a6c2770415 0x1184293494f8506 0x254e188833e92a3 0x18624aac7890ed1)) (q (w 0x3bc44a49578c16 0x167c3214959903e 0x19ee33d86a492b7 0x1a9644b80ef1041) (w 0xf6c36587390e2d 0x182430b495d83fe 0x2586305861692bf 0x258e074829d056d))) (q (q (w 0x106e20d841f126d 0xd3a20fc57f0c31 0xeb400d49378506 0x259e178863e92cb) (w 0x1b360ff867f0d99 0xb3a4b4c4770929 0x17ac29c496b838a 0x25be312820a92db)) (q (w 0x1a824b8c927067d 0x1bd419f46a18efa 0xf5a343c7430d0e 0x1a9a3a1c3d507fa) (w 0x86c10546a78cfe 0x25d63c286d292e7 0x21c63f188710035 0x1b624bbc5a50c85)))) (q (q (q (w 0x12324bcc7250e8a 0x25ee14789319262 0x25f63a987710e45 0xb3a4bfc539091a) (w 0x250c3c34981837e 0x25164a286509287 0x12424c1c9090681 0x1d1439249859272)) (q (w 0x25961b289648e4b 0x261e0c0818303e5 0x12aa4c4c5930c85 0x187c327498b89fe) (w 0x17d430182d4931b 0x26462f3864e931f 0x12324c9c4e10a39 0x1b2c0ff49958bda))) (q (q (w 0x25564aa87868d97 0x17824cbc6510b9e 0x128a4ccc5a704f6 0x1ca43c3899b91a6) (w 0x1f2c478499d8d1a 0x184416a48f190b6 0x267e0c181850f6e 0xac24d0c9490675)) (q (w 0x268e0c882671306 0x1bbc4d2c3190675 0xa3c15586d30d06 0x26a60448122934f) (w 0x18124d5c15f0a25 0xc64162462b8c56 0xc644d082c4935b 0x1b4c3c286bc9343)))))) (q (q (q (q (q (w 0x1afc3bf86f08da7 0x26c62628506935f 0x26ce0ac81510852 0x18124dac3830a89) (w 0x13bc25046278c4e 0x26e63468729136f 0x18624ddc5ed0555 0x26fe2a589bd8c0e)) (q (w 0x16dc1ed890b0ec1 0x1dfc39649c18636 0xd024e1c78d0e5b 0x1dfc38449c585f6) (w 0xf1c4e3c73f0e13 0x1b824e5c5151393 0x19ca370c78d0efe 0x1c36489cd8efa))) (q (q (w 0x151411285ae939f 0xc3410549d18a82 0x1dfe3bf86be93a7 0x1c524e9c30513a5) (w 0x27361ed8007139a 0xae24eac28f0551 0x26e438f49d78532 0x1c843c2870693b3)) (q (w 0x27762d4854093b7 0xb124efc5a90a85 0x58419f49e1851e 0x27960c8853893c7) (w 0xcba4f3c90f0c9d 0xcbe0ac815305ce 0x14d233ec67f0cf9 0x1c843a884870bd2)))) (q (q (q (w 0x884105467f8d06 0x233c15c82b70656 0xa7c30247518532 0x1cc63a2873093d3) (w 0x6440ec49eb8dca 0x27be14f820a93db 0x122a4f8c31913c1 0x1c7c4f9c4d501c2)) (q (w 0x184a346c7290d1a 0x64429d47298c0e 0x1444492833a93eb 0x2486490851093ef) (w 0x27e642483731081 0xcea4fdc46d0941 0x27fe15589fd9212 0x1c324f5c9eb0591))) (q (q (w 0x1b0e361870d8e8a 0x99c22181df078e 0x280622485148e8b 0x1a501c373090d) (w 0x122a339c6750ce6 0x189a33ac46d13b2 0xdcc40b462788fa 0x1b343b349d9901e)) (q (w 0x20c41b98828940b 0x72c4f782d2940f 0xa6415a49ef8306 0xb5e16b86be9413) (w 0x1b9a35fc68b0d89 0x70c10546c58d16 0x282e22183c68dcf 0x7fa36dc68b0db5))))) (q (q (q (q (w 0x271c28b49cf939e 0x283e22183c2941b 0xf6a364c6c903fd 0xc0410547158e2a) (w 0x1dbe3b8876e9423 0x145c2e88a138e82 0x145c4e383c2942b 0xf0a50bc44306e6)) (q (w 0x13544c24a1986e6 0x287622189849437 0x27b250fc8d50e0d 0x1a2c3ba4a2184ce) (w 0xada345c6f70ba2 0x88415b4a23807e 0x1c2e3b8870a944b 0x2502513c9db0919))) (q (q (w 0x11243cf4a298bce 0x1c842484a2b8886 0x150a341c36b0d06 0xbec4d147218b56) (w 0x15141b5848c945b 0x28c626a8510945f 0x1a519c4d3090d 0x19d2336c66f0cda)) (q (w 0x1dc4360466f89aa 0x28d623689b68d83 0x129251bc9b90e75 0x3d42534a3993d6) (w 0x28f61b584869477 0x2812490c4ef1241 0x193c11c85b7062a 0x99c4e24a058c96)))) (q (q (q (w 0x29061c78544947f 0x772521c4e50931 0x3d44d94a458322 0x129c4868514948f) (w 0x29261c7849a921b 0x1812525c4ef0fed 0x145a526c47b0542 0x294619f8a4f924a)) (q (w 0x3843374a5389aa 0x29563828a188cdf 0x119a52bc07f016d 0x296605d80b50806) (w 0x1b7636e87890d75 0x27ca52dc0870175 0x297623684d51272 0x12b24fec9fd0551))) (q (q (w 0x224444f8a5f88ee 0xbb4175860494c3 0xf6c485873685d7 0x1cde045812a85db) (w 0xd02485c0f50949 0x59405d4a6384ca 0x28461838a1094cb 0x150a52dc28514b5)) (q (w 0x126a533c545080e 0x11dc24b4a6986d6 0x29b608382d294d7 0xab4537c5eb0a6d) (w 0xd441398a1094e3 0x86c15a4a7386aa 0x29d610f863d0bfa 0x185253bc09f0175))))))) (q (q (q (q (q (q (w 0x14b42aa4a798cc2 0xf2253dc6070aba 0x288c5044a7d93b6 0x11fc2574a238532) (w 0x122a53fc611022a 0x2842483c8d1120e 0x1232540c309118e 0x6c415a4a8393f2)) (q (w 0xb52542c2030536 0x1702543c06100c6 0x23641e24a898856 0x2a3629685509517) (w 0x173a547c5690c31 0x15c0944a918ed2 0x4ac01a82b89527 0x13ec09d4a9581d6))) (q (q (w 0x11642934a9782a2 0x25f429a4a9989c2 0x2a762c9863c9537 0x12823c3c9050f0d) (w 0x206c47349058e5e 0xacc2a348e7901a 0xd5c13f88fc953f 0x27642464aa186a2)) (q (w 0x1492551c3b908da 0x13fc2924aa588a6 0x267e087899e954f 0x16c4554c3990ab1) (w 0x152c16a4aab836a 0x178c3274aad895e 0x1d4e3b88752955f 0x2ac609480330249)))) (q (q (q (w 0x181c559c55d0c31 0x2ade2b1861a956b 0x23f455cc23f06a9 0x23f255dc3071422) (w 0x2af61a8835704fa 0x23f4139809f04a1 0x2af41838a111576 0x18fc2fe82b69577)) (q (w 0x121c24684cb01aa 0x17f454e853a957f 0x2a7615e82b70312 0xc84192827f0415) (w 0xb42560c35106ae 0xc841054ac38396 0x2b1e2cf863c958b 0x15524b9c24112e5))) (q (q (w 0xa6c4b94ac980b2 0x2b2e1ab82b7057a 0xad2566c0ef092d 0x111c1e44acf8c02) (w 0x2b4e30082b895a3 0x149a56ac4771599 0x19f40034ad78802 0x2b6610f85468cfb)) (q (w 0xb5256dc06f0791 0x9a43d44add839a 0x2b8604d80ba95bf 0xb42571c1ad0571) (w 0x91416a4ae58492 0x82c573c299119e 0x2b0a574c5f10c4a 0x183c4674aeb8c1e))))) (q (q (q (q (w 0x2bbe1d783d695db 0xf12512ca250571 0x9943d34af1944e 0xb943024af384ce) (w 0x2bde28d812a95eb 0x56237bc6f90ded 0x2be619682cf048e 0x8fc1674afb82d2)) (q (w 0x1d46573875095fb 0x2bfe3d082691125 0x2c060b688fd06a9 0x1252581c2bf133d) (w 0xc0c1054b0589be 0x14b42a74b078616 0xc9457e83549613 0x241e23689069617))) (q (q (w 0x125a586c5b10ab1 0x3b40958b0f806e 0xc9c1674b118bea 0x18ec2fc85469627) (w 0x17f42c5863c962b 0xc241a882b71596 0x221c1b988ba9597 0xec11181b0962f)) (q (w 0x237e21988de9633 0x18a258cc1811631 0xd941db45918b22 0x12061b38480876f) (w 0xe421cbc363072d 0xd8c1c9439186c6 0xe561b183948727 0x17020e7c183039d)))) (q (q (q (w 0x162c2d645c18b1a 0x162e2c585ae8b5b 0x6ba0d8c1810361 0x6040d941af8302) (w 0x16be30588ce8367 0x1862314c60b0c29 0x6044b94b1b8c12 0x2a262c68a8892e7)) (q (w 0x166a2cec5830b39 0x5ec0de459b8b06 0x6ee0bd81ba837b 0xe8a1bec35b06f9) (w 0xd741d043a386ba 0x66e0bc819a8743 0x14aa2dbc5850b6d 0x5e40ce452b8b0e))) (q (q (w 0x29b63058a6c833b 0x29d258ec607151d 0x183c4f74a75861a 0x2a161048a8493df) (w 0x238a55ec16b1579 0x13d420d48e387ce 0x2aee0b58aba8837 0x1a46ec17911b9)) (q (w 0x19c400346798cf2 0x1e33b80068ce3 0xba33bc681005d 0x1b1c0ff402f8d12) (w 0x8f6367823c83ff 0xf6a170c6e905c1 0x1c4c1ed46818e22 0x1b1e38b83da8d13)))))) (q (q (q (q (q (w 0x10821edc71907b5 0x1cd425e44218e36 0x1b3e3a4852a897b 0x14aa374c74d0a55) (w 0x1de42f7452b8e96 0x17be3bd85ee8e23 0x108211ec7890479 0x1e2425e44218f12)) (q (w 0x19de3c28676897b 0x1c42170c78505c1 0x1dc434c47118f0a 0x1aae37c86aa8d33) (w 0xba34dc6f90d35 0x1e0434e402f8df2 0x1be63c086fc8d3b 0x1d6a340c7810d01))) (q (q (w 0x1e0c33846fd8f06 0x7fe3c181fe8ce3 0x1aba344c7830d11 0x1df435a46af8efa) (w 0x1bfe3be86fe8d6b 0x1a367c77d0d9d 0x1ce434840078eca 0x1a5639c86948d23)) (q (w 0x19e2380c7390e01 0x1ce436346798e72 0x1a5e37586968d8f 0x1a4a35cc6eb0d71) (w 0xf8c00d46938dd6 0xd9e1b3801a87c7 0x6a1b1c3630035 0xd6400d46eb8f7e)))) (q (q (q (w 0xd961b2801a86b3 0x6a1b4c3690035 0xf9c00d43df87be 0x1c4e3f8801a87cf) (w 0x6a38bc8670035 0x216c00d471990ae 0x1cd641f801a8e37 0x6a39cc8750035)) (q (w 0x217c00d474990da 0x1d36413801a8e97 0x6a3adc8630035 0x641f5401b901a) (w 0x1d963e183ea8033 0xfaa007c00f07d5 0x1f6c3b24015802a 0x1bae0bb86ea87d7))) (q (q (w 0xda21acc7c106b1 0x5fc3744369830e 0x14ae0bf852a8dd3 0x1c4a367c17f0d9d) (w 0x1f5c38b47138f5e 0x1c663e387188e2f 0x1cd238dc7cb0e35 0x1f9c39c47358f76)) (q (w 0x1d263ef87488e73 0x1d323a5c7cf0e95 0x1f4c3ad474d8f6e 0x6e3d9801a8eb7) (w 0x238a3b2c9ef059d 0x644538477187c2 0x42c08087348ef3 0x6444b682a88ef7))))) (q (q (q (q (w 0x11ec1c283668efb 0x1e0626f84950936 0x1e0e1498291139d 0x1e1615882ab031e) (w 0xae451280350361 0x25d446a877c8f13 0x5400c88708efb 0xd8a3d7c8c3001e)) (q (w 0x21c23dbc10b0202 0xaa23dfc10b0202 0x183c2aa47c394de 0xb1a3f8c1c70fb7) (w 0x8a431f480d8d8a 0x101c2fd88278b5a 0x137c47584950936 0x39c0768712907f))) (q (q (w 0x11d41ce867290af 0xae242dc4a3094e 0x218e14c885f8346 0x1472413c8270c75) (w 0x11ec1b1451d88a6 0x2342433c49b1202 0x260c154486d8d0a 0x9cc13e8ac490eb)) (q (w 0xd52471c35706a2 0x2c1c13988eb864a 0xdac24c48e391c6 0x15642d8864c9307) (w 0x2624e7c5f90c3a 0x10dc05e46978d2e 0x29be01f82b493df 0x82c538ca850536)))) (q (q (q (w 0xd5c1a88a750482 0x11bc4e64a859596 0x110c1e449cd88e2 0x283650683c8958b) (w 0x17a415e81890a71 0x2c7e248848701aa 0x2c7a590c2250b59 0xaaa58fc91b11aa)) (q (w 0x26564ba891b132a 0x190c31f821f12dd 0x2a161848a8492df 0xadc01f82250361) (w 0x190c31f85fd056a 0x2c960da81d89647 0x29c614d8a71056d 0x2c9e13e82730415))) (q (q (w 0x14524c6c4eb1319 0xd02594c5cf0c92 0x5e40ec4b2b84ce 0x13341ed4b2d82f6) (w 0x230c59387a8965f 0x1dd45944b318fc6 0x1d742ce4b298e8e 0x243c2884b338d8e)) (q (w 0x2cd626684eb131a 0xb4a59bc297058d 0xa6408d8b39864e 0x144259dc8390c22) (w 0x234c2454b3d89d6 0x1cf439d891b11de 0x189431f4b3f8a22 0x2cf62678b3c9683)))))))) (q (q (q (q (q (q (q (w 0xe4a204c4090129 0x138c49d4b438086 0x2d1607884949277 0x2d1e28285030f5d) (w 0x3c00a80190e69 0x1884269895c9693 0x1944327850d0b66 0x6e41644b4b931a)) (q (w 0x2d3e2c985ca969b 0x5e40bf85370fa9 0x1b1447788e496a3 0xd4a472c7470e76) (w 0x14142554b538622 0x44c08c88708a0b 0x8bc118864c8233 0xd7c1ad84868463))) (q (q (w 0x1a043ac859a96ab 0x160c10883f30eb3 0x1d662c1875896af 0x112e22586810e39) (w 0x14da340c299056d 0x8bc162471d8b0e 0x5ec0bc81dc845f 0x2d6e184868096b3)) (q (w 0x1c525aec02b0a71 0xc245044b5f8872 0xfd41fc853a96c3 0x16242c2864a96c7) (w 0x2d9e310864e96cb 0xfe429a4b69862a 0x2dae1d5854e87f3 0x192a5b6c5930c75)))) (q (q (q (w 0x10562788515082a 0xd8a38ec5830e39 0x5438b4b6f8086 0x24ba5b8c00f0032) (w 0xc443274b7388ee 0x2dbe0c08b6e96eb 0x2d225bbc4e70955 0xfcc33f4b49909a)) (q (w 0xe645bb43ef87de 0x1d8e3b185b696ef 0x2de62c185870a69 0x13925bdc6210c99) (w 0x16da5bec497080a 0x97436547678ece 0x72c2a84b7f84aa 0x543a54b818b76))) (q (q (w 0x2e0e44f8019001e 0xf225c2c325069d 0x2e2628a8b87938e 0xcfc4d7c9af03bd) (w 0x2e3626a88949717 0xcea4e4c9c90a2d 0x2da44ae49139226 0x2e3e312864096d3)) (q (w 0x236c4778a29058d 0x2e4631187ae9453 0xf5a5c9c5b90f5d 0x1eba5cac5650756) (w 0xe4a22dc44f08b6 0x2e5e24a8497080a 0x18f25ccc00b01d2 0x3c1c94b9b8c4a))))) (q (q (q (q (w 0x125424b8405173b 0x13c427586c6973f 0x13c427587149743 0x2e9648d848c9747) (w 0x28425d3c9250a21 0x2af455d8a73049a 0x9d41054a1182d6 0x60415a427f84fe)) (q (w 0x2e1c2864a73830a 0x1bb446d82c69577 0x2ea61d584aa970f 0xe5e3a1839707a9) (w 0x73a514c3191451 0x2eae2aa854f0492 0xf425d6c91d0921 0x122a5d7c3d7006e))) (q (q (w 0x2ece2888bb1923a 0x1642537ca6f056d 0x47425545918982 0x11fc1b34bb5875a) (w 0x2b0e1968ac2976f 0x14525dcc4270b81 0x2eee21c83c3082e 0x6ea5aacb5510b1)) (q (w 0x21525dec6c90d6a 0x2efe1ae835b0786 0x6c25e0c1bf05a1 0x5845184bc38706) (w 0x2f1622685249463 0x92c0544bc78a02 0x13ec125c15502a6 0x195c30b4bc987ca)))) (q (q (q (w 0xe420580949797 0x102e05b80bb043a 0x2f3604280eb0255 0x126a5e7c60b1795) (w 0x167c31d4bd189be 0x3cc008808c97a7 0x2f5655881250252 0xc0c583827f11d5)) (q (w 0x1e240954ac19582 0x2f663078adc97af 0x24ca5edc423076d 0x15c56449338212) (w 0x2c3658686509593 0x1cec5eec8d70945 0x164c29a4bdf8a22 0x2b0632e8ac097c3))) (q (q (w 0x185a5f1c07f0255 0x195430b4be58cb2 0x43c4c784ae97cf 0x2fae22485d097d3) (w 0x18625f6c07b06cd 0x112450a4bef8aea 0x4140944bf184d6 0x2fd603a816517e7)) (q (w 0x2fde2e78a130a2d 0x4a25fcc07f024d 0x2f7a5fdc075021a 0x14fc0d84bfd8996) (w 0x1540954bff8086 0xe145e14c01824a 0x19b437d837c9787 0x19b651281b086fb)))))) (q (q (q (q (q (w 0x16ac32046fb8572 0x87e10f86409807 0x10642da862112b9 0x23bc25086510c9e) (w 0x9f41a64c0591ae 0x168c0d58542980f 0x13540b08b3e9813 0x30360b08a5c9817)) (q (w 0x303e2a789bf0aa1 0x1852608c52d0a85 0x14b42a04c138ade 0x9345724c158aba) (w 0x305e23b84ae95cb 0x29ea5e1cbc30935 0x19546094c19839a 0x279e4f385109827))) (q (q (w 0x306e31e84cb0c3a 0x181c2ae852d181d 0x181c2ae8614983b 0x30862d9864a983f) (w 0x16cc1cd841b0841 0x304a20dc8ef11ae 0x172a210c59f11f2 0x11dc24948f992aa)) (q (w 0x308e5128bfe92ab 0x5ae0b58b270699 0xf1a612c3830925 0x16c0ac4c278e0a) (w 0x2a6c246405b859e 0x5d60ba88e29537 0x1492471c3730921 0x12e4245446188c2)))) (q (q (q (w 0x5f416244b5896a 0xa3c1554c2982f6 0x30b618c82c69857 0x30be24980410929) (w 0x2dba618c28d1529 0x30ce15e82b7053a 0xc643424c358932 0x158c4354c3789de)) (q (w 0xd741e184431873 0x19ba61dc70b06b6 0x195c4394c3d86ba 0x31062d88c1c987f) (w 0x28c2621c1690a41 0x25e41554a3189de 0xd6c1ae8a0e988b 0x246c26a8b54941f))) (q (q (w 0x26960b089a496ab 0x11942914c4785f6 0xe9c2a74c498cb6 0x313621b851e9897) (w 0x492627c0e10555 0x18342574c5182ce 0xd841ad89e498a7 0x315611281ae93cb)) (q (w 0x49a62bc1670255 0x3842464c598116 0x24be306892e98b7 0x125a62ec38f0931) (w 0x20343994c5f8706 0x2efc221886a98c3 0x21942ba856f10aa 0x1c8c385875313ca))))) (q (q (q (q (w 0x318e1ad835f090e 0x1d5a632c4550a49 0x59c1a84c678db6 0x12b421484ae98d3) (w 0x31b630484ac98d7 0xaaa4d4c1651351 0x31c63bb8c6f8da2 0x482639c4e312d1)) (q (w 0x1ca263ac165010e 0x101424b4c778ad2 0x2df424a4c79892a 0x31ee5c3833a96fb) (w 0x1c4263ec265067d 0x11f400a4c7f851e 0x1d0c25784ab084a 0x15c02f860907ae))) (q (q (w 0x320e32a88729903 0x1512642c59f0a85 0x30ec4824c878722 0xd7c1ae856910aa) (w 0x30ee3038616920b 0x23ea644c56f0c35 0x1e40fa4c8b80f2 0x323e47e834c991b)) (q (w 0x1482648c3af07a9 0x190a649c1730cbe 0xe0c24d4ad795ae 0x167c5cd4c9581de) (w 0x317e23d8c5e9737 0x48a64bc5010a3d 0x31142464c9980ce 0x326e0b48526988b)))) (q (q (q (w 0x100424985fb0c75 0x2141e94c9d87fa 0x328617d89fe993f 0x1ef413182671779) (w 0x30b2002c00510d2 0x111c2e747bd851e 0x30ec437486984d6 0x30b64378bbd987e)) (q (w 0x186261fc0e706b1 0x99c2e74ca38ad6 0x13bc48289bc994b 0x329e6168861120b) (w 0x1552654c47f125d 0xeac3048bab1902 0x18245474c818ad2 0x26b2653cca710ba))) (q (q (w 0x173c2f3825b000a 0x209418c864d16f6 0xd6c2e38534800b 0xc644f14cab86c2) (w 0x30744328cab0dee 0x1c343b980050b62 0x1c3c362870511de 0x110c5df870711aa)) (q (w 0x329c616886110aa 0x21cc32c883d104a 0x244432840059876 0x24460768c3e904b) (w 0x30e25dfc08b0f11 0x320c4354c2d800a 0x21bc616861b000a 0x30b60b0833a800b))))))) (q (q (q (q (q (q (w 0x4aa61cc07b0245 0x7240f94c3f806e 0x32b607789689957 0x32be23e85030959) (w 0x77a658c14f0251 0x11f42564cb3836a 0x32de15082d4996b 0x31562a28c550a81)) (q (w 0x39c62f4cb98bfe 0x32ee03d812898bf 0x164c2e84cbd8216 0x23645074cbf8c82) (w 0x196c4ad4cc1936e 0x331634886b69987 0x33061af835d1981 0x21bc6608ca710a9))) (q (q (w 0x320c4b08004994f 0x330632a86149907 0x329c4358c8310dd 0x329c535885c994f) (w 0x16465882ce998f 0x12bc663891100c6 0x43c3088477095a 0x331e653885d000a)) (q (w 0x318a5aacb5510b1 0x18642b587ef09aa 0x43c30885af1016 0x53c5da4c63800a) (w 0x18445474bb5997a 0x283c5aa87069993 0x332442a856310d6 0x21bc00286110c32)))) (q (q (q (w 0x2d566638ca710ba 0x2182653cbcf10e5 0x124a5aacb55177a 0x2d544374cc789be) (w 0x33260e382d496ab 0x49a665c0ef0571 0x2fa2666c0370082 0x333e308805700b2)) (q (w 0xb4c25683cd1961 0x182c150847f14fe 0x11ec63c43cd821e 0x7341c983591222) (w 0x32c65aa80050ad2 0x297a668c4ad10b9 0x3bc5ad4a5f8c22 0xa840e6835899a7))) (q (q (w 0x33560028b55199a 0x24a427384ef19a1 0x2fd43ce826b0892 0x58466a82cf0622) (w 0xa84405835905f6 0x2d5466686030532 0x2f9441e8bcf10c2 0x143058be710d6)) (q (w 0x2ad46584cd190e6 0x3334002860b0c32 0xb52658c86f16aa 0x21bc3058cb119a2) (w 0x182c6514cb1800a 0x3356437800519a3 0xf140b2806f0f39 0x1fbc4f287550e1a))))) (q (q (q (q (w 0x275c095880b19aa 0xdc1c2886510aa 0x1edc5b78911071e 0xd74658810b0202) (w 0x2d54002835b0f82 0x333455a83948e1b 0x242c3868b55072b 0x21aa3cec35f06ba)) (q (w 0x21823e0ca0f1906 0x1cbc38587c1194e 0x1e7642a80050f3a 0x1e7442e810f0729) (w 0xe56002870d16aa 0xf346318bb506b1 0x3334386885910c2 0x329c5aa8005021e))) (q (q (w 0x21721acc395000a 0x2ef44308359120a 0xe563058bee86b3 0xae21acc35910dd) (w 0x4a21e6c1a501ca 0x5a4092470d8116 0x1f065df81268f3b 0xf4a09ac13505dd)) (q (w 0x23a416440818102 0x3c00c871a90ab 0x1c6a42cc891002a 0x2eda435c0e501d6) (w 0x183425584ad076a 0x90e12185c09123 0x24160d2829b0569 0x7d2485c26d1299)))) (q (q (q (w 0xb42488c1c304e2 0x18345b9494d8c1e 0x27a630789e893cb 0x283e18e831f12b9) (w 0x1fc25aac043035d 0x38c33e4b738a5a 0xb9c09d4bb581b6 0x113422c801485cf)) (q (w 0x17ec54f8640976f 0xb8c1054a9f8bfe 0x2ef631f863b0452 0x7ba5dfc107059d) (w 0x7ba018c03b0062 0xaaa019c03f0066 0xb9c0a9403b8f06 0xec421884b285cf))) (q (q (w 0x3ac51247838152 0x2dce2b08b7298c7 0x1abc07c8b4d0339 0x320e36586c90cf2) (w 0x99c4d686dd1659 0x13bc4cd4ca78fba 0x19643f24cb18632 0x1ed42d787b099ab)) (q (w 0xcfc4d682fb0622 0x5ec37b86c50682 0x2243e24cd782fa 0x280428a87950886) (w 0x4940ad8cd70e8e 0x1eb266bc4ef024e 0x9ac1338795010e 0x3540938cd719b3)))))) (q (q (q (q (q (w 0x1afc5944cd78f72 0x5e40bd81d71716 0x1e54224856b0f5a 0x56c304861902ca) (w 0x49c66c8067024a 0x335c3e6479581aa 0x1f9432a87dd0f2a 0x1f923caccd50f72)) (q (w 0x1e563ca87d10cae 0x1b8c3d686c103ad 0x1ed437582c90106 0x5f40bd810701fe) (w 0x15403380f502f2 0x1f7432a87e483af 0x33543dc81d719b2 0x335465887b883af))) (q (q (w 0x1b143c986e50e62 0x1b960be817b0592 0x1f44658c1690255 0x4243da87cd0dca) (w 0x1e540eb80f5020e 0x1cec51841d781aa 0x1b9627788d111ae 0x1baa3cac0eb15c5)) (q (w 0xa6415b80c50216 0x1f6419689d31446 0x3943754cd582ee 0xcb44e98a23056e) (w 0x73414c81770fb2 0xa643058cd505aa 0x5dc08385ae82ef 0x1bae1928bc082ef)))) (q (q (q (w 0x12ba0bbc1770fc9 0x3c442f47d9821e 0x33561b9853890bf 0xb5266bc17f02f2) (w 0x3ac4314cd98236 0x2b0e3078ac299b7 0x2a320bbc1770fc1 0x24d42514a8d8396)) (q (w 0x337632b895e926b 0x337e0be817b1359 0xae2670c6071795 0x33843f04ce38c06) (w 0x13842d6863c99cb 0x27ae4f584a299cf 0x1c82674c56b0c35 0x59c1ab4ceb8356))) (q (q (w 0x1f72676c2530612 0x33b43dc82670ac6 0x1eb437186c1165a 0x31a2676c61b19d2) (w 0xc4466f87b90612 0x5dc3da8ced1852 0x14b45b54ced8fc2 0xc643718c2896d7)) (q (w 0x99c65187ac99df 0x2a3c3e284430b9e 0x33943e88cef0ede 0x1ee432a87dd0c0e) (w 0x5dc3da8ced0cb2 0x236c37689e299df 0x1f440be817b135a 0x5dc3da831919ca))))) (q (q (q (q (w 0x19643dc8b510b8e 0x307467686550fba 0x30a25a8ccef0b62 0xc645a887570d8a) (w 0x5dc3da86590f72 0x57c500417799da 0x5de0bb87e096a3 0x196432a8ca70f71)) (q (w 0xe42653c17d02f6 0x5dc3f24ce5880e 0x18642fb8cca82ef 0x33be222851699db) (w 0x2412647c167191d 0x19c0934cf18602 0x154421583b699e7 0x33de03c812099eb))) (q (q (w 0x158c30c4cf98216 0x1b6c1544cfb8c0e 0x2626178898899fb 0x143267fcb730fa9) (w 0x1c9462d4d0189de 0x1ec466b83730eaa 0x15743ea475582ee 0x11b43f087550fab)) (q (w 0x1d542b487c48eab 0x1d563f0861b0fc2 0x5e40be81d70559 0x2cb262dc1770f62) (w 0x99c62d86d70d82 0xdcc67f4cd78fba 0xe64305841f0f8a 0x27c451a848d0f6a)))) (q (q (q (w 0x1b6446d88d70e4a 0x5ec62d81d70da2 0x1eb40bb87b108da 0x19543e887b919ae) (w 0x1f843aa86570cb2 0x196430d47558fca 0xbec15447c58fca 0x1ed44d686df12ea)) (q (w 0x5e40be817b0c16 0x1f143dc81770f62 0x35453447d18c26 0x26b449686de94d3) (w 0x1ec40bc817d02f6 0x255c3da4c5b82ee 0x1ee43e881d718b6 0x1f462b587c58f8a))) (q (q (w 0x99c596892d0d79 0x1ee40eb87d10f5a 0x2f9c5f286170fba 0x5dc3d8817902fa) (w 0x1f7630581d78fca 0x35409181670f71 0xaa407a80670666 0xb245ac8b2d055a)) (q (w 0x1b1435f86db1852 0x1ec40bc817d02f6 0x1eb43ee87b502ee 0x17d430b417b8fa2) (w 0x1ed43e887ad194e 0xd52199c7e50fba 0x94c66f87b902ce 0x1b046148b2d0622))))))))) (q (q (q (q (q (q (q (q (w 0xab436886d711b6 0xdac199849701aa 0x5f40bd87570a72 0x1d543e4817f02f2) (w 0x1ed43e887ad194e 0x5dc3d887e50fba 0x5e60b7835482ef 0x5de3e281770fa9)) (q (w 0x149a0bdc26f14ed 0x187c388417d884a 0x5de0bb87e082ff 0x105420885e5136d) (w 0x1c463078a8c8667 0xcfa3aac9790915 0xbec15847ad9652 0x1f3430481d68f63))) (q (q (w 0x5bc1ab417782ee 0x1ed6041812a83af 0xe423dcc1031951 0x11742f047c58086) (w 0x138456b45e18b4a 0x5de0bb87e08f93 0x1b3a295c3610a55 0xd8437446cf86c2)) (q (w 0x1ba623b8c6c86c3 0x303a3e6c0ef10d5 0xffc64e47d18c0e 0x108632a84208fab) (w 0x1dc23eec5671221 0x17245ab477189ba 0x1f863088be88b93 0x2cca3f2c0ef10cd)))) (q (q (q (w 0x197c0ba48678b06 0x1e0e306878282eb 0x2ab2435c5f1139d 0x13d420d49118c1e) (w 0x154c2f985568837 0xf3614e83cc8aa7 0xfba2abc47b1731 0x10ec20d43ef87e2)) (q (w 0xf5402083968837 0x2ed45978486925b 0x10f421c8069139a 0x5dc07183c3078a) (w 0x133426983da939f 0x2a360cc82ac94ef 0xdcc53eca7d090d 0x5dc1be4aad88da))) (q (q (w 0x122c4bc82b086fb 0x18ec31e84cb05e2 0x17dc3c48cb092f3 0x2cb62be8cc095af) (w 0x332a597c4070c85 0x17d42fb8acd1846 0x2152599c0ef0c2e 0x1f1242ac8db11ae)) (q (w 0x195455b47c5880a 0x12345da8a7696af 0x14e25acc1771406 0x1dea5ccc2ad18ce) (w 0x14fc1c94be981d6 0x1e41b3453f8086 0x60430180350f12 0x2dc645a8b70981f))))) (q (q (q (q (w 0x308e2d3830d0c85 0x30a6008800901e5 0x17a41b785950a69 0x3dc14b82c898b7) (w 0x2f8e0758be298db 0x327608180e50249 0x19b6077866d1995 0x329e077808318ad)) (q (w 0xf7c1f383631485 0x6040778c0f1487 0x32a60af87a8981f 0x155a660c1c103dd) (w 0x32346074cd7879a 0x6941848ca703ea 0xd240f5812a981f 0x303c04585568693))) (q (q (w 0x3bc1a481a503ea 0x242c660820a8693 0x2df452183e900f2 0xc040c28603053a) (w 0xaf415c83070612 0x315a180cca701de 0xfa618080ef03ca 0x125c1b181671801)) (q (w 0x329c15b829d0c06 0x155e07783010302 0x155c1a481ed18ad 0xc06077830107d2) (w 0x30820bec17d0a41 0x23543bc43498bca 0x173c108886687d3 0x2e1c19c42118b96)))) (q (q (q (w 0x185a2abc319051e 0x13c07e4a438cd2 0x12aa07ec2c7058a 0x224202ac05500b2) (w 0x2c27f81138226 0x165c4ae4b7d802e 0x5dc29c853707ee 0x2061c2808087ef)) (q (w 0x2e1e30f84f30c95 0x2572607c7030741 0x30860bb84f309ea 0x315e22f8455001d) (w 0x323641385ab0c75 0xfc628a83f10a21 0x2d2a502c1771409 0x5dc3c24b4b82ee))) (q (q (w 0x1e0bb80068f0b 0x2732338c1770ce1 0x5dc33e49cd82ee 0x19ce0bb86728cfb) (w 0x1b2a33cc1770cf1 0x5dc36646cb82ee 0x1b260bb86c88d9b 0x216a0ffc17703fd)) (q (w 0x5dc5b4485b82ee 0x25760bb895c96d3 0x30125bfc17716fd 0x5dc5074c0582ee) (w 0xee0bb803a941f 0x320a5dac1771769 0x7140fa417782ee 0xdbc29a4c8380f2)))))) (q (q (q (q (q (w 0x1adc0dd4ca792ba 0x157c5b54cdf8cf2 0x33fe33c86ca96d7 0x340e225826112b9) (w 0x1542682c8e105a9 0x341e29681c70ac2 0x342644384450f55 0x173a685c443132d)) (q (w 0x543ad4d0d8886 0x343e4558019001e 0x1044688c67d07b5 0xac1bc80c100a2) (w 0x121c25088d10a1a 0x246c39689230916 0x11b43c5878d0f22 0xc4c5bf441189de))) (q (q (w 0xf0a189c33b0682 0x2cba689c4390736 0x6441564b2f880a 0x7d401a81f09a2b) (w 0x34660b985269a2f 0x154c373c1830dcd 0x344263813a9a37 0x17d408782d29a3b)) (q (w 0x43c52f4d1f8c06 0x251e338894694bf 0x34861008207061d 0x3442627c2fb189d) (w 0x183c6644d2386da 0x34963058be69993 0x349e1c280ed0935 0x34a63038be5118d)))) (q (q (q (w 0x341a695c1cf0ab1 0x6440f04d2d8c1e 0x1c5437f83a09a5f 0x4a4062812a8743) (w 0x3dc07c8d109a63 0x34d62ba861a9a67 0x4aa69bc10f059d 0x1b4c0f04d3981da)) (q (w 0x78436982a89a77 0x34fe0c8828f1a7b 0x303a6a0c095016d 0xe6451d4c0f8cfa) (w 0x2f2c4634a3b85b2 0x350e0378d2e918f 0x35162a18b550a81 0x4926a3c0f70945))) (q (q (w 0x4926a4c0e501fe 0x17c0e74d4b81ce 0x2a4e02f8a929a9b 0x16362c7858d0fa1) (w 0x1c522c7c2990cd9 0x1f4633984d109b2 0x28620e9c1d31359 0xbec19c4d4f8732)) (q (w 0x354e23b8cc69aa3 0x23ea6aac98f0959 0x66a6abc08b020e 0x86429b419b8052) (w 0xbe436642138426 0x242419c4d5985e6 0x356e33e87029213 0x78436086f31389))))) (q (q (q (q (w 0x357608484aa938b 0x35526afc5f70569 0x3bc15b4d558c22 0x358e4918a309ac3) (w 0xac26b2c6510f22 0x196461d4d678312 0x35ae2218d009ad3 0x287e29a8a1f0785)) (q (w 0x1ffe2c6856b0ffd 0x22fe45f85630b19 0x2f725d3cba70681 0xbec43a4bdd81ea) (w 0x15a42c648758322 0x1afc37987ac9adb 0x288440d47ad8d82 0x41c16785af036a))) (q (q (w 0x21341888319106a 0x16be45f87ff1a52 0x4245308d4f0955 0x13bc378889f0e12) (w 0x16bc4b8833f09ce 0x110c3d688b50c0e 0x1ffc1338d6d1102 0x1574694884d117e)) (q (w 0x16544ae458d8b1a 0x16323d6c5970b5f 0x1636694884d02c2 0x4243ffcab11121) (w 0x174241ac1691037 0x231c455484d887e 0xbc419c458d8b1a 0x1636303858c9103)))) (q (q (q (w 0x123244fc1910551 0x6242a348ab86e6 0x22fe01f81ae916b 0x782463c67916fd) (w 0x14e2530c18d04ba 0x2dea694c19306f6 0xfbc2e84d4f862a 0x118c28f4d6d8b2a)) (q (w 0x1b240dc86729adf 0x35ce2da86c89ae3 0xf0a0ffc1ff0d65 0x6ea209c413082e) (w 0xc54365441783fe 0x16344614d758636 0x220613388808b1b 0x1e12461c08711f5))) (q (q (w 0x145a6bbc2b10316 0x3e43394d7982c2 0x35f607681269af7 0x1a8a64cc0d51931) (w 0x19e2003c0fd000e 0x8642e846a38372 0x35fe221850c8433 0x24626c0c373163d)) (q (w 0x58c63e491986e6 0x36160c686ca9b07 0x50419c4d878d8e 0x4f609e83389b13) (w 0x121a6c5c0f90cf9 0x6f21fcc37907f2 0x8b60ee81e1045a 0x1ec2029c05303b9))))))) (q (q (q (q (q (q (w 0x179c5ba4d8d8322 0x36464778b649b1f 0x364e17c81950561 0x1d6a6cac65b12a1) (w 0x34426cbc1cd01ca 0xd5a6ccc3750736 0x1dda6cdc3090cbe 0x163457442df85be)) (q (w 0x36760e6855495d3 0x17c430e8b7505a5 0xc940c1820a96eb 0x163416982d50642) (w 0x1f4606f87d09b3f 0x368600f802903c1 0x366a6d1c36d07b5 0xbe41584da582e6))) (q (q (w 0x187c1ed4da78316 0x36a6328864f0832 0x36ae0288359128d 0xd426d6c0f50249) (w 0xc745b34daf864e 0xa3c0c588dc96cf 0x26c03248dd8322 0x188416e864e9b63)) (q (w 0x97c12b86c885bb 0xf6c35c81bc9b67 0xfd41be4db58736 0x121a1bec48b091a) (w 0x8dc04c4da39b46 0xdb41ce8d988133 0x14e0268052846f 0x1294027804903b9)))) (q (q (q (w 0xa9c3bb405380a6 0x6140c182d0854f 0x62c17f82b08eef 0xe7403483c49b33) (w 0x36e62fc85409b6f 0x1f426ddc1070f39 0x156c2a047d181b2 0x2cde07b8b369b7b)) (q (w 0x36f26dfc5ab035d 0x16341054dbd8a5a 0x23f62c688fc8417 0x1d423b2c58d0ec9) (w 0x16344e847518b1a 0x2a862c68aa093a3 0x2af24b9c58d12e5 0x16345804abd8b1a))) (q (q (w 0x2c1e2c68b069603 0x3a4e9c58d13a5 0x1634542400f8b1a 0x25be2c6896e950b) (w 0x52593c58d164d 0x163400c40158b1a 0x2e7e2c68b9e8033 0x28425cec58d1739)) (q (w 0x163413f4a118b1a 0x2b062c68ac084ff 0x5d20b5c58d02d5 0x16345de41758b1a) (w 0x32062c68c80977b 0x2eda485c58d1215 0x163462b4bb78b1a 0x323e2c68c8e98af))))) (q (q (q (q (w 0x1b9a68dc58d1a35 0xa5416f458d8b1a 0xd64060894685bf 0x251e07f87388dcf) (w 0x17426e0c00f0035 0x29cc5424dc384ce 0x2f3439c4dc58612 0xad26e3c0ff020a)) (q (w 0x2f5a6e4c28d0312 0x6439c4bd78532 0x361633c8d849b97 0x2a026e6c91b1405) (w 0x546e04dcf837e 0x168c2a44dc18032 0xd526e8c5730342 0x18946734dd39216))) (q (q (w 0x29d4485896f19e2 0xc246cd894f04da 0xd44190890a929f 0x242c4754ce786ae) (w 0x23ae6738303160e 0x41405282e702b1 0x98c2cb85d085cf 0x3c00a8dca99cf)) (q (w 0xbcc17c86ca9b97 0x375e1ce84a49bab 0x37660c281810571 0x2dca6ebc0f91bad) (w 0x42c4b54ddb8732 0xcb4195820a92d7 0x3776224879a8657 0x377e17c81950551)))) (q (q (q (w 0x1142d485ab0125 0x24e190820a808b 0x33226f0c37b1a21 0x8cc0dd4de38532) (w 0x31b66368b370467 0x26024a7c65f129d 0x368a6f2c9d30656 0x8426d1c7d10cfa)) (q (w 0x4140904de78776 0x3646d14de980f2 0x9dc47e4da381be 0x2c02634cc6906ae) (w 0x31a418583031216 0xc940494deb8cbe 0x37b6539894e8127 0x7bc0fa85730365))) (q (q (w 0x37be11a81ba8367 0x348a6f8c60f15cd 0x368c2464d2386ea 0x1ae635c81ba9be7) (w 0x379408881170eb5 0x1f4c4318681144a 0x16d432648638532 0x37d61958bbe9bcb)) (q (w 0x25ac504819f0655 0x15840f9496b93a6 0x4c4b54df78392 0x37e604588fa92d7) (w 0x5fa6fdc61f1b45 0x2a24683417f86c2 0x27625b9c60f16e6 0x59c5604d079bb6)))))) (q (q (q (q (q (w 0x37ae0b48dea9bfb 0x37fe32d84530a45 0x1732700c2310671 0x38c67f4e038b6a) (w 0x167c6dc4cff81b6 0x19426dccbd30ae6 0x5fa6f7c9e11bde 0xdd41b98d230cfa)) (q (w 0x381613f835282ff 0x381e0c089d70f65 0x1552704c1070ea1 0x382e2b58cf599ea) (w 0x22c2706ca890aa1 0x2bec4e9486390c6 0x35415b88cd0f7e 0xcac0d18a6d0532))) (q (q (w 0x35414c8a250572 0x207c5e7882095f7 0x3547038afb1c1f 0x2bec431881495f7) (w 0x218e27380d509de 0x1efa509ca130b9d 0x1ce257dcde319b6 0x336e0858101179e)) (q (w 0x381c3a889d70346 0x1d6a708c0d50c16 0x384408581011462 0x3d446888d70e76) (w 0x182c4eb87510346 0x218c06a8e0715f6 0xae0158ac490c7 0x246c20f8d07090d)))) (q (q (q (w 0x13540b0873d1242 0x182c70788151462 0x218e2368863103e 0x4441688dcf0e69) (w 0x44614c81170656 0x214408bcb5b1199 0x2d6c39c42d181aa 0x68c3bd810b0202)) (q (w 0xb44305875113ae 0x18a2168c0d51c0e 0x202441086590ad6 0x2a02168c2d1103e) (w 0x218c16846eb8dd6 0x28c426a8bb085a3 0x372a431c46d0ef7 0xf8c4318d0f179e))) (q (q (w 0x3ac07283e707be 0xb540c181c50ea2 0x182c14c82d1020e 0x3ac43842d195f6) (w 0x214408b80c50216 0x2a04049898095f7 0x31c4384307860e 0xb3c10581c505de)) (q (w 0x367c04985f11302 0xc1c5378a09033e 0x1f8c428811715f6 0x68c08841178532) (w 0xa644eb82b7144a 0x44608b8be90c16 0x289454080931781 0xc1e3058299056e))))) (q (q (q (q (w 0x1ce2375c2990dd5 0x42c3758a2317ca 0x182c0888307018a 0xd0c30b4111822e) (w 0x4443dd877714e6 0xb446f181170c16 0x45e26a89068223 0x4460888cd1103d)) (q (w 0x3fc168c10510e1 0x1bae2dd8550860f 0xc1a3bbc16319dd 0x26064428169179a) (w 0xd3405d809f1501 0x10dc22487a90502 0x274c4bb4afb8fc6 0x140427d809f0f5e))) (q (q (w 0x312432d846514b6 0x117c04a49778fc6 0x70c05d80b50062 0x274c186809f04de) (w 0xad40cf858c8063 0x9be2fe862510d6 0xb3432685b50375 0x164c29a85eb0bc6)) (q (w 0x1ad4018826f0c82 0x104c1cc87150632 0x1d4c6eb84a511a2 0x1b1446b88ef0e16) (w 0x1234393871f0e46 0x1f8c0e8846d06e6 0x26046fc4413915e 0x104c435c8850b1b)))) (q (q (q (w 0x1ea404389771192 0x4fc26c84d102ba 0x132c45788cd02b6 0x296e28087ae9303) (w 0x16ec68d8bdb0bbd 0xa7407282b903da 0x1f74041807910e2 0x12744e9830504e2)) (q (w 0x14046ff47dd8fc6 0x188c2d287af16b7 0x308c3ee863f0c86 0x2ec60b48d950cb6) (w 0x106c48d8dd71be5 0x11b437686ef11ae 0x2f6e3f180309783 0x5a413587a9010e))) (q (q (w 0x2f0419e4be99192 0xbc45f48bc18632 0x2fa644283731192 0x2b44ae823b10d1) (w 0x1c8c34d841b0ede 0x51424687270e3e 0x2f040a182fd05ea 0x1364236844704d6)) (q (w 0x68c18340ad89a2 0x51663a8143857a 0x51404380d50825 0xdcc5f480ad0f52) (w 0x232426884d9110a 0x22bc26581691762 0x8ec1dc858c8477 0x8ee4668981115e)))))))) (q (q (q (q (q (q (q (w 0x3ac1598cc110e1 0x2f22159c12101ca 0x7b42f04413826e 0x39420982b90f5e) (w 0x20c03c8871053a 0x1f8c4e982710566 0x7b6466865b02d2 0x190c31185a50f5d)) (q (w 0x196c5ad81ed0c7e 0x23220f6c169119a 0x1ea40ae81ed015a 0x37e444283731186) (w 0x14265823b01ea 0xad211dc8af1072 0x154c3ee829b03c6 0x16e44cc8d1b0bbe))) (q (q (w 0x235c25283990ace 0x11844428a030e3e 0x13843d7850108a6 0x11b432d8bb109b6) (w 0x2f6c0a241e382d2 0x21c461830701d6 0x16d42d7414582d2 0x174417e82f509e6)) (q (w 0x1dbc19e88d110d2 0x1c8c37b88d70836 0x280c22387270e3e 0xc64135815d08da) (w 0x140a287a90567 0x78c464886b1072 0x23344bb81ec828b 0x16f42ee41e382d2)))) (q (q (q (w 0x7b64e9863904e2 0x39407582e710e1 0x114c0f68a9d08c3 0x136c27087af0a02) (w 0x5a43f1865b03c6 0x9bc32041e3919a 0xf0c17885930732 0x9ac223833d0ba2)) (q (w 0x230c3d4831902ba 0x7b6464886b1072 0x4843d4806715a1 0x1ebc280846118ea) (w 0x23240f684db09c2 0x1dbc0a280f503c6 0x1bdc477870b0ea6 0x280c393871f0e46))) (q (q (w 0x11b40b4886b06e6 0x51611d88af119a 0x78e50184431271 0x2f7a0a1c1430249) (w 0xfe46d441ed89de 0x178c33e891b11aa 0x248432780df0e7a 0x28c459a84ef0822)) (q (w 0x1354236831910c6 0x3dc07c823b82c2 0x30dc468426f8dca 0x9bc0a243f989de) (w 0x253a0a2c839000a 0x21443f188af02e6 0xb3435c8a7684df 0x19444c885b30b6a))))) (q (q (q (q (w 0x3540ad8142859b 0x13bc236890717be 0xd1457044118612 0x57c21b8afb0f52) (w 0x1e439e85110a1a 0x122c43888c91236 0x3ac32e84d509de 0x50c63480d501ca)) (q (w 0x2144184826f02ce 0x1f8c23688cd028a 0x13cc6d141438222 0x4840418870828b) (w 0xe6c613426f9bd2 0x196c5e9458d8836 0x1f8c01887a88b4b 0x1142a3403182d2))) (q (q (w 0x2ac0ae80ad06d6 0x9bc18380830062 0xaf41e6816910d6 0x17f42d288c915a6) (w 0x22e426581a50572 0x21c403c8df6808b 0x69402280ad81d6 0x11645c83cd119a)) (q (w 0x16be2cf85730a85 0x23446eb81450915 0x1bbc46b841b1236 0x574135833d0dda) (w 0x9bc18380830062 0xf34236816910d6 0x232415e82f10632 0x22e40d28ad30b5e)))) (q (q (q (w 0x23340d28045015a 0x20e400288b9079a 0x33c44858da48063 0x22e43f1803110a2) (w 0x5840f64031919a 0x11b426a841110a2 0xc64668031115e 0x21c2022c4610f5d)) (q (w 0x5a413780eb1916 0x246c51e41ed879a 0x145c2c9873d0a8e 0x1ea4464844917e2) (w 0x13545698c750b5e 0x82a208c1a502c2 0x2b420845e18e42 0x7b445783cd08da))) (q (q (w 0xe42056c1a501ea 0x19042a381ed880a 0x17f439085ab0af2 0x2b3c15a8c8f01d6) (w 0xc24678890b057a 0x233401880ad10a2 0x120c0a188b9034a 0x32aa018c1110fc6)) (q (w 0x2b3c2f040ad8ada 0x7dc11f89d3120a 0x694045857903e6 0x1e408288fa8287) (w 0x15f4330861a879b 0x20c03c87388823 0x151467285428bc3 0x13540b081e28d73)))))) (q (q (q (q (q (w 0x20bc411883703c7 0x181c65146e59052 0x21ae37b87748fbb 0x2afa461c65719d1) (w 0x1e92482ca9d12fa 0x2474501493982ba 0x213c26a8a31129f 0x1dac673497788da)) (q (w 0x1d3e3a788d5180a 0x280c4bec91d1ad5 0xc63ee80309303 0x35aa51ec4d51ad5) (w 0x124251bc8b7146e 0x3dc48d8d231b46 0x5845ef873d166a 0x21242778d6b0632))) (q (q (w 0xe742b586150cb2 0x11b426a8a370736 0x2f2c4538b2d116e 0x150a51bc60710fa) (w 0x2a7615e8ad30c6a 0x203253cc57d14f1 0x162a406c7270bd6 0x17dc114840714f2)) (q (w 0xae415e85450a86 0x29e60d2857715a6 0x15142a1804119c9 0x17cc2fb82b9157f) (w 0x2b2570c1a50c32 0xc4410407d80fa 0x21ae435833e815b 0xc440f88c30159)))) (q (q (q (w 0x28641ce82cc95f7 0x207440484430632 0x181c6748b2d0cb2 0x246c38587911406) (w 0x1cac39787310d8a 0x74423688d10e66 0x2b40888807000a 0x13bc4078817103e)) (q (w 0xb360188afb102a 0x31d45c481630f31 0xfda5d8c0d5003e 0x7ec0fc81970bc6) (w 0x1c7c4778c051282 0x29dc33e8bb11546 0x3e407b80f513b2 0x110c266874f059a))) (q (q (w 0x134c18c84ef101e 0x205c4038afb102a 0x11b408880050062 0x106c3828d1283f3) (w 0x7ec0fc898083f7 0x2cb432c881d1012 0x2b4236860719d2 0x205c57d8815103e)) (q (w 0x2c7401889d9101e 0x7b20fcc031103e 0x17cc2d78541034e 0x207447a84211826) (w 0x8420f6c5770a5e 0x134c2668c1d0b62 0x235c3b7873b1ad6 0x110c297881f0e5e))))) (q (q (q (q (w 0x1e62166c80f03f6 0xcbc685816504d6 0x202421784330632 0x70c2d886590b82) (w 0x3d453d8c1d19d2 0x201c51a88d10732 0x207c0f685c3101e 0x2d3a210c4ef0906)) (q (w 0xdac60e8c150b62 0x108439782cd0ede 0x207c0f68443000a 0x7e458e880f0906) (w 0x20540568111103e 0x14e2018c03115f6 0x2a2a056c487101a 0x348a088cdd7073a))) (q (q (w 0xe444e841ed89ea 0xb36072887083f3 0x108626d84e11b81 0xa846418d1710e1) (w 0x41c6fa8cc904f6 0x25ea2d7c1c70fc6 0xc6c700474f8332 0xac46c981990076)) (q (w 0x1bbc3c587270db6 0x1d22406c48d132a 0x96c70148f581fe 0x25741cf84a09517) (w 0xa44545803b1842 0x4144a3439f8556 0x2a2e2d88552928f 0x12344bf82a70e3d)))) (q (q (q (w 0x2bee3ee88cc854f 0x20c0f48cb710e1 0x34420f4c12119f2 0x1b543b64b2d873a) (w 0x1b7c4ba8c4e8dab 0x2d3e18c876d858e 0x17cc2a24bb1851e 0x2f2654383649783)) (q (w 0xc45edc0e110c5 0x2fc62bb861897d3 0x56c0b28ddd14b9 0x2976420808b0252) (w 0x2d62609c5b3181d 0x7ec56283c3009a 0x3d434688d083f7 0xa84664468d88da))) (q (q (w 0xb62613c07910e2 0x24742864c49865a 0xbec622491d8916 0x320e3038e0a98eb) (w 0x3ca651c0e10061 0x33240f482a11562 0x120c307810702d2 0x7a64578031054a)) (q (w 0x18044708a890fe1 0x71c6fa8cc90402 0x2a2a3f8c7e3020e 0x7a43f84a8b8732) (w 0x7a657d88af0cb6 0x1fc60e38b130cd5 0x7a408385090ace 0x41c2d787f09957))))))) (q (q (q (q (q (q (w 0x7a60f48cab0a12 0xa3c1b9846d18e9 0x197c4288ca30fe3 0x32ae57d8031115e) (w 0x354513ca271589 0x1a3447f812500ce 0x232465bc46d02ce 0x13bc5ed88510cba)) (q (w 0x7a441c8cab06e6 0x7a64428afb0062 0x5a447d8ab1184d 0x9341674c27820e) (w 0x32ae0e38d2d16e6 0x32ac32e8bdb10a1 0x309e61388af020e 0xf6c59b8dd70cf9))) (q (q (w 0xdd41b688db11ae 0xbec6278c450da2 0x21bc23684f509e6 0x22140708319051e) (w 0x23bc3598dee9983 0xdd4368867111b6 0xc64147897b055a 0xe44005826e8d67)) (q (w 0x6242a289df157e 0x21b407c80f70d66 0x38429685611982 0x21bc0e8846d0906) (w 0x21440b483191172 0x22140188afb0cbe 0x1db607a876c92f7 0x197c428831912f6)))) (q (q (q (w 0x25ee018828f15f6 0x25ec4efcbdb115d 0x2bec45c8c271072 0x323a660c1e90062) (w 0x151431a85ab03d6 0x32dc47f836b0a82 0x197446487e30d1a 0x3304428852d0ac2)) (q (w 0x22144bd88af09de 0x7a445c8c271072 0x37e20f4c03115f6 0x20e414783190eda) (w 0xc432f88511aae 0x2fa445741eb95f6 0x15b40fb476d83d6 0x5ec5838c8f0446))) (q (q (w 0x10dc3d48281017a 0x1cf4288850d02be 0x59c4f984d51236 0x1f8c57d803108da) (w 0x214445784ef0116 0x20e20bdc1eb0eda 0xb424641eb9762 0x25d448d82ad06fa)) (q (w 0x58c135833e805b 0x5ee0bd81e88edb 0x6720f4c68b0671 0x1a2e15582ad05f2) (w 0x1d3a4bdc3791bc1 0x3184468474f86f6 0x58c493876c984f 0x13bc457476d8892))))) (q (q (q (q (w 0x2032630c8510cbe 0x25ec2f585e7054e 0x376c25242a78526 0x9e446f8152901b) (w 0xcc2ac8c290962 0x9bc1cc84db01e6 0x180415084a5177a 0x235c6fa8bbf0bfa)) (q (w 0x1c7c30781c71992 0x41c1b98af9091a 0x11b42418d57110a 0x5ec27387e3054a) (w 0xce0b4803115f6 0x54e4bf85eb055d 0x7ac6518033115d 0x13843d740338062))) (q (q (w 0x37ac42841eb89b6 0x37d246fc7e304df 0xcf40ae87a904f2 0x54c0c481ef04a6) (w 0xb3c033831105f6 0x1b6c38581c7078a 0x123439387230dee 0x11b4386888506e6)) (q (w 0x38424f80f50fc6 0x1eba0a9c8af11be 0x2a642908bc709b6 0x31d41b98279910a) (w 0x5a40a98839051e 0x22bc46f803301c2 0x5ec57d803108da 0x1562019c4ef09ce)))) (q (q (q (w 0x355c4424153876e 0x123441c8373067b 0x1cac362891b0f7a 0xc423688d10e66) (w 0x22bc54c888491bf 0xcc65188de92f7 0x1f8c57d826f115e 0x180458648df915e)) (q (w 0xb3c188860f1992 0x23bc25081c70732 0xdcc246871f11ae 0xcf607a833d08da) (w 0x2c365e384fb0f5d 0x23bc33e8da913f5 0x1b441bc837b11ae 0x3dc17d8c4f188a))) (q (q (w 0x20e4147831901f2 0x21bc018846d067a 0x328c46f88af0066 0x1f8c57d88af04de) (w 0xc0c47e8dd28067 0xcf60b38c690616 0xcc5f488df90a2 0xce0bd87e315f6)) (q (w 0x2ec45dec1071071 0x132c6dc8b72977f 0x2be4246848b06d6 0x11b4406872b1236) (w 0x5ec0b4883909ce 0x2ec457d80331172 0x22bc0188ca3177e 0x169422e8b90901b)))))) (q (q (q (q (q (w 0x22e42918b7316b6 0xcac219815896b7 0x167c22989990bb2 0x13843d78b730ae6) (w 0x1f8c57c8b5b09b6 0x20e40b484e71172 0x5a413c499981ea 0x12d40f64279915e)) (q (w 0x1ac434586d90e4a 0x31d413c83750cf2 0xa3c07c80f71946 0x11b4273880d1332) (w 0x5ec437803103a2 0x7b64578afb0066 0x132c1b58db91955 0x246c0708907091a))) (q (q (w 0x20e423688d10e56 0x15cc2d744b5977a 0x20e425a80f51956 0xa3c18c8c26896b) (w 0x9e44bd8b0c8b5f 0x9e64578169110a 0xbec2a2836b1889 0x1acc29685610312)) (q (w 0x21bc0e8846d1946 0x9e407b80f9051e 0x22e40f684b50b5e 0x2bec0bd80310066) (w 0x3843aa8c4e8067 0xcc13741ed8996 0x2fa43f18afb115e 0x14342208c048067)))) (q (q (q (w 0xcc46f426f931a 0xce0bd87e315f6 0x1c3443d417b99a2 0x31144ff8d2302b6) (w 0x3d407c80f705f6 0x21842368ca31762 0xc414784f309ea 0x19940bd882f0632)) (q (w 0x12d60198afb0cae 0x21ec1cd861f1a45 0x23bc38689fb1282 0x27fc368815b11ae) (w 0x328c17d8c4f188a 0x21b407a80f901ee 0x5ec417828f0632 0x11b43328861096a))) (q (q (w 0x2bec01986570062 0x280225ac4ef02f7 0xe741e1468b82c6 0x1ace66888228d63) (w 0x328c25a811702f5 0x12d65f4817a822f 0x2bec01986590d66 0x1d565448c1c8d67)) (q (w 0x203648d873d1479 0x164c20d87690b95 0x307460a8d230b62 0x122c541836b099a) (w 0xee4221880d091a 0x328c52e835908da 0x3e407b84b5109e 0x1964018811701ea))))) (q (q (q (q (w 0x5ec57d80330caa 0x1ac45ac41178d66 0x1cac397891b0e16 0xca0bdc37308da) (w 0xd8208bc11719d2 0xdd41b983618cfa 0xd4225acc4518e2 0x62451746b191fa)) (q (w 0x20360c788dc8d67 0x1fe246ec24112dd 0xdcc49848df99c2 0x307c453497b8322) (w 0x235c11b89b69333 0x311425a86d10c3e 0x203225ac46d0556 0x1c9c38f86c505be))) (q (q (w 0x1b6439289f285bf 0x63c1b082de9403 0x1c9c36d82ab055a 0x280415642df851e) (w 0xb5e16b81e086c3 0x28e2500c5690c25 0xeda517c1b9073a 0x10cc1974a3980ba)) (q (w 0x29ea197c5bf085e 0x924126824f1366 0x1446094a3d8b82 0x253e4a7850c94bb) (w 0x151c541c36b14f9 0x2b460378ad0961b 0x122a5acc44515b5 0x26024bec46d12fa)))) (q (q (q (w 0x2d6e26a898188da 0x2a12482c3731209 0x29d447e4b7382ce 0x2ef66cd83511723) (w 0x15745dfcb5b1091 0x18544208b57109e 0x31dc3038bcb108e 0x3841b04be99ad2)) (q (w 0x28f61978a3c86c3 0x2c7455a8bbf1081 0x23dc32c8655109e 0x31416a4bbf97d2) (w 0x304e2f5897e97d3 0x6540ff497b92f6 0x6d453d41bb8376 0x1b0425081dd0732))) (q (q (w 0x309e36886d711ae 0x25ee0c8837312f5 0x1de2614c35b1a45 0x2a6a3bcc2b11312) (w 0x2a6e459898986e6 0x154a358c16d0d61 0x169c47e4c698b72 0x27ea63ac63d069e)) (q (w 0x25ea46cc3c511b2 0xd844574ca381c2 0xcc4018191051e 0xb7a655cbbf08da) (w 0x19bc483805101ee 0x19be07089f309aa 0x200c1ac846d09de 0x19be236866e996f)))))))))) (q (q (q (q (q (w 0x2d541c8830b165d 0x156c2a085430086 0x379a5aac52d0b3e 0x2344252864909ea) (w 0x33061b6846d058e 0x27ae07c81b913d5 0x200c63083590cdd 0x22bc6558bbf0066)) (q (w 0xa3c1b0466f8cbe 0x36ba1b0c46d0322 0x1a343b24cab82ce 0x32ac18580930d1b) (w 0x20e427787e31957 0x2efc019880306c2 0x33960e6887086c3 0xcc1b08b73103d))) (q (q (w 0xd862978bbf0fc6 0x2a1440f8ca304f1 0x14bc1b088af02e6 0xcc40187e308da) (w 0xcc65b8361977e 0x32ac41c4a85977e 0x2efc27787e3150a 0xd445c88356950b)) (q (w 0x207c0b383090fc6 0x492542cbbf150a 0x2dce06a873b17ba 0x1bc22384cb1505) (w 0x86c3d4896f0a8e 0x1ac455e82410b56 0x2a0e3f1835106ae 0x134466080f7046d)))) (q (q (q (w 0x1dbc39283c711da 0x1b6446d88d70e16 0xaac62286d10dae 0x2cc4037844701c2) (w 0xbc418583031602 0x1f8c236828f1506 0x8de01988031172 0x16ac10d84cb1619)) (q (w 0xd5c120809312de 0x41c5854a8386a2 0x111c5418b07157b 0x20e40ba87a900de) (w 0xa945aa88c9046e 0x14b43f1846d0906 0x5cc01988031172 0x29d435842378772))) (q (q (w 0x8dc40f83091b4a 0xd8454288af04f2 0x8de5df87e306b2 0x25721b0cbbf0cde) (w 0x57c5d9466f8b6a 0x80c59880e109aa 0xc9c083834d0eca 0xd0c185868c8d63)) (q (w 0x9ba1a1c65f115e 0x1c7c48d88ef0e7a 0x1ac2137c46d090e 0xd8441c81670686) (w 0x197c4578c6108da 0x29721a1cbbf046e 0x26dc25185cf0182 0x235c3b7848b06f6))))) (q (q (q (q (w 0x1cec3a0891b163e 0x1124236850d0e7a 0x1a361298b3106c3 0x14340448b1913dd) (w 0x35439d87a9057a 0x2f7c48388d702be 0xd82358c46d11a2 0x1e1c6d4436184d2)) (q (w 0x19f406a86750916 0x3d407c80f7024a 0x9bc1bc837b0d62 0xc9c6478839041a) (w 0x14bc26a87e308da 0xc241a68311115e 0xd843d4816f0066 0x14bc53884d50d1a))) (q (q (w 0x221445780331006 0x8fc2a9426f8612 0x173c0d585b10516 0xe642c9876f0a86) (w 0x14344908a150e82 0x14b4055844902be 0xf746a040ab84a6 0x26c0ac8507084a)) (q (w 0xadc063830710e2 0xa6c177813914de 0x2cc4044827d0c4a 0x232424e80ab0f52) (w 0xc2432f88af0cba 0x23f2055c3450abe 0x2ac1a640c78fc6 0x11b406381670612)))) (q (q (q (w 0x1354296855f19d6 0xd0c40f826f1172 0x31840198359110a 0x197c457865d1192) (w 0x25f2055cbbf046e 0x13542368d6b16e6 0x232445780ab02ce 0x8dc32e865f18c2)) (q (w 0x36fc2a240ab977e 0x6b42a240c78a82 0x17c2aa4139870e 0x8de045898680bf) (w 0x2ae5df88c10155 0xb3c12981b503b5 0x59c55e41db869a 0xd0e019880284df))) (q (q (w 0xca1b0ce0d0aa9 0x23f470243799182 0x3c00a87188ceb 0x1b6c6b3468d8032) (w 0x1e1e5cd827e8d63 0x2d224c3c3a718d1 0x27724f7c4db09c2 0x2ac42849dd8702)) (w 0xab977e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(3,6287759922768338584462920419164164),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,810728206269186100),(21,99136086609449548123275269),(22,567607605098280528745254893184366885879814),(23,130868728892618215167950853),(24,761166616981053492),(25,1116985623434682453),(29,51177427936563469212387987540404125700),(34,74961592152372616973516949),(41,103374078441400680801665031),(42,122060220211335),(45,8191210153272293900423),(47,9076843043636752081031),(62,110512261333127),(64,7859249834636969386117),(73,869299743725289634),(76,1216014784571498502),(85,139094060081216),(86,59152694563605385090681321257835986966),(99,626467786025566774630070681732),(126,93702007797182400056147986),(136,26297162171446432800768007),(137,999917325649076356),(139,92915846799445),(140,136353871487108),(154,9224227824150620029075),(156,8560320698774204096645),(158,11806208975237974073365),(161,9335083936124767641762),(162,462801633210464800051949072153440669573126),(169,609138438753566370586359545990),(181,7121298999747663904913),(186,9335065917328345809041),(187,28317776298909169624835092882556359134184931999748),(188,1153027620231053457),(189,466885021735235278640778896873508726915125),(190,1153045214430617760),(191,567608602019277369245806626945029936136198),(205,10773132750418941878293),(206,10773348923201055662084),(215,810742502202318980),(216,1026915284316102788),(217,596741507091464576815783280772),(221,2150185499406392658225450214268934),(222,1324087980348203014),(231,819750800968704134),(233,93694149344588813329276937),(235,1153027620096835729),(237,49185350819569433264028064466948358152),(241,34155881083312062117519425),(244,34156139261156903927382064),(245,1139547060267884750),(246,8153843731632287555634),(252,5111761501465225093730987721425028),(253,254448167070265263734746372566974427492813095626620981),(255,1328620168083259436),(261,102266259734690),(264,7464206541841843005539712053641282),(265,1603336999258267693),(268,13577312588992682000429),(271,9335178522162772713645),(278,89471357580214822426968070),(279,11437229051170506792998),(280,210014908588079),(281,1324092927747874822),(283,127556839088291),(285,17614319707706769028872419579923677190),(286,124825649438156246720233486),(289,131957436039345),(293,67102983767830900373586054),(311,140750441865391),(316,1153060609471545416),(319,1085473625552068770),(339,1182076984553898246082989165493461736971468806),(345,1260136400223924329300634605172637555197394961),(358,1116992223390515332),(359,104465886920854),(360,136349576478852),(363,1589797059492610056),(366,210013029638203),(367,464162762779548216780274188943100154626054),(368,126035017979635242799349786),(371,8191336267255999774855),(373,1108009767241474203),(374,12950091770787864870978),(384,1008923427472842921),(387,16644235396),(393,1000352269719158943043713048608),(405,105015642783906),(407,8818476017921362755734),(409,945892588104166460805685567520),(411,160950945671151468505186172948),(414,1153060605781156002),(417,1116950987543322664),(420,1720437186371412047),(428,67),(432,9076879075734185164966),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(444,136350783955029),(446,56494218272293882079899336603882012676),(456,954875284611965060),(457,1026932878649892996),(458,136904567234743),(459,70126110207819738898301060),(463,151403595312018046688649623727083202711744859090228717784920129540),(464,262470492037476336092599304198),(465,1468220762757849094),(475,963883583378350214),(486,15100878983),(493,15053020595190753755202),(495,923326993851793540),(497,932334193106534532),(499,986377388634980484),(500,126041880375618785197236244),(501,119860593524899),(503,1878056575655616589),(504,1585320401457225760),(507,484580867991042345405566264820243863289892),(508,3579060210200840953878),(516,108313439215748),(517,66800826099900788803485832),(520,136905372737705),(521,68010157747885589478375558),(522,14094897806459651350560),(523,32038674249289998237229062),(525,1860048774350102601),(527,136905708085417),(528,9335065932723052249140),(549,2271892346101135253292025345753104),(557,1117025213370474697),(560,74961592152374266240958613),(576,981902380739747986),(580,28413151353713249686683668),(597,122060220711062),(600,119859049816219),(602,1182071539537566990361682593150152613975703558),(606,124826092304153396034289690),(642,118211393142934),(654,9445818456959444811983),(661,27112800355),(671,1049450876786745509),(681,130857454583974),(683,2398346975800010866710),(701,140754200436937),(709,1135039063399170220),(710,4169356017811707207688),(711,8412674664949647474820),(712,138555311235258),(717,1639371844329504812),(718,1639370194458083372),(722,9335178533710396661980),(726,1080994217999302828),(727,28412966877254317213392918),(731,1648379043718479918),(736,131957436039342),(740,4021795576570601553969),(752,138549807693961),(759,1945622115810689074),(787,9076816018191838306482),(788,140754200363191),(789,77682819070750989487849650),(818,141303955062848),(822,8412674663849934520452),(823,2292187139941215097370564656316460),(824,1769950938648330244),(825,1787965337157812228),(826,633898145016036473604085661856),(827,126033025614159698469126149),(828,1823994134176776196),(829,3318039),(830,1842008532686258180),(831,15385071001765033975876),(832,103366375415956),(833,1878109352683544596),(834,1544786353395785750),(835,1589806406750830624),(836,14499618272979467206722),(837,12987016787982039916561),(838,981897982156275784),(840,3318025),(841,3350793),(842,3318031),(843,1842015131635146758),(844,3481873),(845,3547409),(846,3186967),(848,3252503),(849,122406174453919455710953476),(850,138548465008692),(851,3350807),(852,3416349),(853,3547421),(855,3252517),(856,1950149352387682324),(857,841869352861222881433045213204),(858,3252519),(860,70126147164364328548991108),(863,3547433),(864,3481897),(865,2695465),(866,3547447),(867,14942340130748496445506),(868,1783483730447679532),(869,1819512527466643500),(870,1842030525603495980),(871,26643038307),(873,2531625),(874,3023157),(877,3547445),(878,2548009),(880,3137847),(882,4868332962467376102276921542983734),(883,243207025671061508),(884,1121518367436087446),(885,9076883579333812543654),(891,3547457),(892,3187015),(893,8412530547011919970436),(894,3219821),(895,3252551),(896,3318087),(900,3449161),(901,3481929),(902,110512261300374),(904,1071984270032429231),(905,756685010740740136),(906,14610298737421724516418),(907,1026900988382969956),(908,900800198816596040),(909,954843394345042004),(910,195720251220004),(912,9335097462319832473764),(914,3514709),(916,17181909224),(918,3449175),(920,3514711),(922,864771401797632064),(923,110512261300372),(924,138548264091780),(929,1044947826982305928),(930,279803768023161519357078847496),(932,1080944183911415920),(933,963850593599782998),(934,819735405523927094),(935,30528513261087326856183813),(936,9076622342513583374484),(937,3481957),(938,1121528263980146862),(940,33853944744784538091667500),(941,1008886589873487968),(945,1783487032539594798),(946,104465886970006),(947,1837530228068040750),(950,4169401061503622692881),(951,3481969),(952,9445872508950864896200),(955,12986944727637813633041),(956,59156893428488453847937601113900220436),(957,3579060210201981886484),(958,15385039458423552778281),(959,3449129),(960,76472860084835697019748486),(961,64987511220506084351533190),(962,51177427936563469212387987541813526534),(963,633901773564567400001813487778),(964,8412530547011919970441),(970,125906229543045),(974,15100723348),(982,2292182188181463838263381710028846),(983,136354073264332),(984,1387144422915080212),(986,92919471177861),(987,887309742778802308),(988,14430052499),(990,1396151622304178198),(991,136351724003460),(992,8412620620654405927060),(993,107605761626495690752827428),(994,995412079304810661),(996,9445872500153832145056),(998,99515802632276),(1000,32039965697034236815646726),(1002,1153060607123661005),(1004,1108003719927611575),(1005,1044959371652948134),(1006,2039977),(1008,118210789040294),(1010,8117526758669507674244),(1016,250090185208498724755414097940),(1023,999917325649182870),(1030,51509734935509093791522631834990166022),(1037,122060220416160),(1042,4058720597062372016160),(1043,77380587633869427754893516),(1050,123709958054050),(1055,77380587588826834210037908),(1062,13577312604386918735920),(1066,15237433991081509568534),(1067,959359089606967336),(1068,981901280825409620),(1069,983027757818548728225922727940),(1071,959366238378991749),(1073,436896998315532308),(1075,32946918338680239438708780),(1076,13577312605486161862673),(1077,1661864000788758560),(1078,3468379745758382317590),(1080,136349240836228),(1082,30527775260717240165933088),(1088,11806767449630455611433),(1096,999917325649100932),(1103,11363649245956354228265),(1109,12544240880419607224340),(1114,1062975421309026341),(1119,810742502202318997),(1121,139104932864169),(1123,2150098845719447346883892655210500),(1127,1107989974220185750),(1128,1540282755446382614),(1129,210013029818430),(1130,3416421),(1131,3383639),(1132,28412966877258716266659848),(1133,3383607),(1134,77380587498734498214191266),(1135,1139547606197469224),(1136,130857454428326),(1137,12544240884268099248148),(1138,1589822349669490710),(1139,1013432525396541492),(1140,1540282755446104086),(1141,77380587377132908953485472),(1142,1531274456680013844),(1143,3383679),(1144,116558367064148),(1145,194071185047614),(1146,1080946932690485360),(1147,1157564209166024768),(1148,1724940787072729168),(1149,15100723336),(1150,106115691282594),(1151,12953239688),(1152,120960574963893),(1153,140754200109225),(1154,5192923313020897940780125247914057),(1155,3468402264857574031380),(1156,1391648023146627120),(1157,869296994543542434),(1158,29319919505397767626555414),(1159,3137889),(1160,8597151127729539006614),(1161,4501428928088392564768),(1162,64987179143083960426365063),(1163,2548021),(1164,13134536690778379984932),(1165,3416405),(1166,29319919527918515348176916),(1167,8707894651363880632489),(1168,3579082729299630407712),(1169,3514721),(1170,2892097),(1171,1445708813008764960),(1172,240188780329896536974230421536),(1173,968378385771675798),(1174,70126110207819738898407560),(1175,118211594494102),(1176,25692699239112873404039188),(1177,135255031472338),(1178,14094852763866106617878),(1179,9445818439365111021737),(1180,1008885487811174433),(1181,1139527817807634633),(1182,1873533183140954144),(1183,29319919473864323226796064),(1184,1720442134173589559),(1185,3137857),(1186,4058707070319363227680),(1187,16912670852),(1188,2629943),(1189,135802303979668),(1190,104465887019174),(1191,250093207855174734044971270217),(1192,9445818456959310438560),(1193,1441256888481480736),(1194,120960709206212),(1195,16712007863),(1196,136349441753140),(1197,9445872508951536042172),(1198,262470492037476332793191841836),(1199,17181909207),(1200,17181909175),(1201,117110606307475),(1202,7933005284632488460420),(1203,1153060609606778941),(1204,120960709206164),(1205,9334876759546322559111),(1206,1603336997244919844),(1207,77380587498732848208527522),(1208,29319919473864323361013792),(1209,105015844151461),(1210,3416373),(1211,594269251428849623557422620745),(1212,5192923331761277002917761473871892),(1213,30528513261097222461005844),(1214,34155733486842574017208340),(1215,30528992889958886600376340),(1216,34155881083315910743859273),(1217,990909030103941189),(1218,29319845709414273399390228),(1219,1085495067438293158),(1220,32644723813297375276507156),(1221,123709488152726),(1222,210013231210558),(1223,116010759012502),(1224,210013029646387),(1225,9445872500154973159629),(1226,15384967400829514850324),(1227,4169459608299785142320),(1228,1153058408837709920),(1229,14094852755069543628822),(1230,1860038328989499414),(1231,118209782243382),(1232,2398346975799809458208),(1233,279804976653788186213557207060),(1234,1441205211435073591),(1235,2398346975800010735636),(1236,110510986133649),(1237,12986944728738600452113),(1238,1396151622304153638),(1239,1445681871416770568),(1240,1008928926440472731),(1241,67707742001203571661652110),(1242,8560320698775009566884),(1243,1540284404713799750),(1244,1860039978257104966),(1245,1387154318989631508),(1246,2040040),(1247,16711737511),(1248,2271904730337563426946617405087807),(1249,3137879),(1250,19647000139804861819781128),(1251,2892105),(1252,29319845686892427106058248),(1253,29319919473868721944264712),(1254,262468981064678267941168398340),(1255,3791573151829844753678697739414803464728158229),(1256,76171182117838041390874820),(1257,1139514621721690274),(1258,1387141674270367780),(1259,100617461989524),(1260,8412616116498780954676),(1261,2793801),(1262,9335097462319832735945),(1263,9150593914710929186869),(1264,1396149973036736550),(1265,1441205211435089968),(1266,118211795820694),(1267,4501442454832206561312),(1268,1126024165750956215),(1269,28412966863738020437499911),(1270,10920927384338698674214),(1271,9335065932723052347456),(1272,1396151622304178214),(1273,1531277205324841013),(1274,13134568224770857803817),(1275,29319919527907518889558048),(1276,8412616123095850721344),(1277,1540282755446382662),(1278,19647332235247982129479712),(1279,19647332235247982129446932),(1280,140754200477897),(1281,12544240884268099321929),(1282,945823066384076881966481809452),(1283,8412616117598292582454),(1284,103366375415972),(1285,12101573072442572193800),(1286,29319845686892426971840520),(1287,262470492037476332793527459884),(1288,1153027619626958993),(1289,1589832798251384880),(1290,34156139337732942207516704),(1291,279804977834523939713378205728),(1292,12101519022650443767878),(1293,3579051200253008281620),(1294,279803768724205352552310767636),(1295,32644723813294625893433412),(1296,89464680070542517336350758),(1297,103366375415941),(1298,99517749108884),(1299,279803768465937424721494835208),(1300,1860038327513047062),(1301,900799097895395409),(1302,34155880939179279103819796),(1303,215426352508430627962171342855),(1304,1585320400987529281),(1305,12544222866021097775172),(1306,1540284404713824326),(1307,344407132170243147260801281355139852550199),(1308,963883583378350223),(1309,6937193211099269804917620864696407),(1310,41377089738914940991722671921035477142),(1311,11806425149669690908704),(1312,8560320698775009263749),(1313,9298280544712867446976),(1314,10920927384338228887560),(1315,67707742001203571661586455),(1316,1031445275242299525),(1317,963862685744357416),(1318,9224480046622218576019),(1319,1445708812874547232),(1320,29319845686888028522807328),(1321,29319587432470996589084704),(1322,15200572027033648439366),(1323,7674566190327676371077),(1324,4868332964281059952614886513688712),(1325,1117016417613070540),(1327,122060220833975),(1328,10920927390935567114248),(1329,11806208974137992675345),(1330,936845489248256136),(1331,1044961022799618212),(1332,120960573808661),(1333,118211795779732),(1334,136901949841586),(1335,103366241173637),(1336,1026924081684324520),(1337,12617949347),(1338,1153060604975915181),(1339,123314344747336099095494722),(1340,76171514145718367237251220),(1341,136904567210150),(1342,27808430166968156451012616),(1343,118210789040275),(1344,869298644079460514),(1347,1107994922022486151),(1348,131957435981998),(1349,127554489802823),(1350,11363649242107861958661),(1351,16712122569),(1352,1855545176266244144),(1353,11208491143),(1354,99517749002373),(1355,557140422303465144792414044302),(1356,9445872500153832251552),(1357,564533302859307631613791772692),(1358,77682819007702241287372948),(1359,626468994951359375908892221589),(1360,9445818439364976591008),(1361,841868142126996347231526092820),(1362,9445818456959444705440),(1363,1153045214095081632),(1364,1108016365384810567),(1365,1108009760596746279),(1366,30528771538038851413549064),(1367,210013365452862),(1368,10738647173),(1369,16712122597),(1370,2040037),(1371,17181909233),(1372,9445602264932722991264),(1373,29319919527915765965029384),(1375,70126147164364328548991125),(1376,9335137974922383736992),(1377,12282380463),(1378,12101573072442572177416),(1379,9445872513900143747260),(1380,1108013066849689735),(1381,77380587377131808972079252),(1382,117112082825397),(1383,124807187701924),(1384,12101573059248096878609),(1385,124806717800596),(1386,118211795779765),(1387,9113718516834765176980),(1388,8449626707038779580580),(1389,12101424440460393652241),(1390,1107986125593690247),(1391,1116971880008785961),(1392,75264192591701743681052841),(1393,1031423832416747653),(1394,1108016912255041711),(1395,1107986125795221654),(1396,76473819180408546650243222),(1397,104465887019183),(1398,104465887043734),(1399,1044949476249239687),(1400,25692699261640218597556232),(1401,1080943079768596521),(1402,9076816013242291151026),(1403,1157548814124613768),(1404,999899734335553686),(1405,2064553),(1406,855784546394038422),(1407,8855391997672062066729),(1409,14429905059),(1410,1139534415078768788),(1411,1139516821281816738),(1412,1108016365787979974),(1413,9445602261084432236694),(1415,959382179284066437),(1416,135803981529221),(1417,106115154362518),(1418,77380587570812985120686244),(1419,1135032463845400645),(1421,16712007895),(1422,2040009),(1423,126037453485803870320500804),(1424,1080994217999302821),(1425,77380587534779238151790760),(1426,1333157302144147492),(1427,869296994543485073),(1428,130568157919433757775233056),(1429,11806425149670160670752),(1430,17614096576439607659686152916426702852),(1431,1153060606586691772),(1432,1116998822943662096),(1433,9445854490153905987752),(1434,436899197338763296),(1435,1396163717401862163),(1436,1107991623487602838),(1437,1117010918041362486),(1438,193520556793888),(1439,29319919527918514005606420),(1440,1153060607593251003),(1441,1026932878649893029),(1442,990909030104211589),(1443,136354408882380),(1444,981897982156210240),(1445,4259921469269469317458582917785848017274126380),(1446,11437229051169969717255),(1447,3136239256746529800214),(1448,1585329197751713809),(1449,9445602263833278414911),(1451,16980582641),(1452,12101501001654058950673),(1453,4169419077552876200009),(1454,13134536697922051022853),(1455,980480551227314684194674253890),(1456,1139516820879220900),(1457,1603336998922854436),(1458,25636462686),(1459,210013029621815),(1460,63472786966907651102848931733105393708),(1461,1108016365586538697),(1462,1153060609606778989),(1463,108312969494662),(1464,1026940575633997924),(1466,14094442976437827977310),(1467,118207567093831),(1468,195720251220036),(1469,210014103388219),(1470,15101255827),(1471,14905446628855839596585),(1472,9076883579333812609199),(1473,981902380337037398),(1474,9445602263833748308143),(1475,210014103625815),(1476,29319919473868721810046984),(1477,19647332181198188725927944),(1478,136353669718109),(1479,1139540462862303419),(1481,1117025214779834572),(1482,1085485721656565896),(1483,8412674679794329354372),(1484,30528992813381748808515604),(1486,8412697195593711812805),(1487,68916815457832183499653268),(1488,14942340134597927993410),(1489,14610298741271156064322),(1490,1878047779361161236),(1491,29319919527907518755242016),(1492,122060220735638),(1493,74357498213472275128451206),(1494,1589821251701473300),(1495,1044949476249747589),(1496,382841706145816598),(1497,29319919527918515347783700),(1498,15089819494550180372486),(1499,1013429776953188487),(1500,131957436063918),(1501,106397573627092320303743008),(1502,633901772974109457307273543840),(1504,1112516666678870180),(1505,66498779297098099254927508),(1506,9445746397715132653728),(1507,1153045213558153376),(1508,74356280534697629862477956),(1509,139104933036257),(1510,110513066606725),(1511,139104932864183),(1512,1139534415078654100),(1513,9445872513900143747292),(1514,64080447947945132722143376),(1515,8412539555860442251412),(1516,100617260548231),(1517,436896998315532341),(1519,29319919527919614859411478),(1520,1603411766250586180),(1521,99516540919941),(1522,139104933036225),(1523,139104933036273),(1524,9076622340864584360083),(1525,13577312604388260708369),(1526,7785431311700773118084),(1527,136905708314825),(1528,136905708314793),(1529,10738532487),(1530,1187975),(1531,34156213124709237045723168),(1532,82473305383045),(1533,118208238592135),(1534,66796730625444760787353622),(1535,1049447026616762533),(1536,10738630791),(1537,9335178527112722612397),(1538,562165247648998981496703378317034425663532),(1539,7121298999746791473297),(1540,8892375604550803300525),(1541,3579091735398232604692),(1542,3579060210201847668789),(1543,23576710133423741717233668),(1544,129757943210148),(1545,30528513261094473547677716),(1546,136905037226180),(1547,1108003720128938134),(1548,1121522214585688199),(1549,5192923327529483695823358783897632),(1550,16712057061),(1551,17181909221),(1552,262472003526792244406432153644),(1553,9445872508950931742893),(1554,1031445275242807497),(1555,6267881130882401833058228368605192),(1556,262470492295739760873408970758),(1557,1387141674270367764),(1558,1441205211435089980),(1559,120960574963845),(1560,99516540821555),(1561,887312492832915590),(1562,66498779337639292866560134),(1563,12654903331561725681686),(1564,905311496099233927),(1565,2097401),(1566,436896998315548725),(1567,108312633966725),(1568,16711983215),(1569,140752589668572),(1570,25692699239116721896177684),(1571,1441205211435032629),(1572,9076622340865188479126),(1573,9076870068534930694345),(1574,1013431976714305617),(1575,1387155418836803634),(1576,12953239700),(1577,118211594469526),(1578,70126147164355531113824388),(1579,1013429776952729733),(1580,110512261218452),(1581,13134590742770001485897),(1582,8449599694789078581381),(1583,125908377215123),(1585,99517749108869),(1586,9445746397715132317841),(1587,2924853),(1589,1108003719927685270),(1590,93702598097492509091586054),(1591,1855516035382657044),(1592,36875853429412795251048468),(1593,1139528917520588948),(1594,633901773896662836524113854626),(1595,17181909193),(1596,117112082899092),(1597,19647332235249081641074710),(1598,11806208975237504303121),(1599,15385134050509878386741),(1600,9187496480434132795560),(1601,75263971163212265605611654),(1602,9335137996365948010660),(1603,574473397570472581674774593668),(1604,140754200436965),(1605,123706400751751),(1606,77380587633869427217891501),(1607,869298093988085922),(1608,1044945627622998151),(1609,1139534415682830529),(1610,1031445275242733749),(1611,1013430876397756576),(1612,87970996723721),(1613,140752589652176),(1614,118209648001171),(1615,936859236700815493),(1616,2398355981899552522260),(1617,3726625153942532038697),(1618,13577312605486631624745),(1619,3969679664935280474793129573946818688950059052),(1620,136349106315297),(1622,120960709206197),(1623,135254628819094),(1624,15100706952),(1625,1333157302144147464),(1626,1108007568822427798),(1628,70126147096801536703266948),(1629,110511657238663),(1630,110513200824455),(1631,911200342696493439755529879600),(1633,9335137994716412084412),(1634,2416905),(1635,1139534415078768836),(1636,100617260703894),(1637,117110136520868),(1638,13221675141),(1639,118209782030471),(1640,16711606441),(1641,1139527816666603701),(1642,13134536697925339783204),(1643,959376683940782227),(1644,1108003718115508390),(1645,1121520014555537540),(1646,139104932864215),(1647,19948973304261589440970756),(1648,16980582625),(1649,116010624778388),(1650,1116993324110200964),(1652,17181909161),(1654,1121523864859746468),(1656,1031430430090764457),(1657,10067542025),(1658,74357498213481072429416582),(1659,761196308023378055),(1661,2040049),(1662,1950091627557437476),(1663,2150145887743171664255145149112326),(1664,1585320401323090000),(1665,1248986025796747394734326425294449235749904430),(1666,9076870068532044677270),(1668,1135017066924613713),(1669,34156213124710336087703600),(1670,13577312605487772540976),(1671,1008926177124515936),(1672,262470492037476332790507159556),(1674,11363649242107862130708),(1676,1153045214430625985),(1678,14161494171),(1679,118211661512887),(1680,105565801316527),(1681,2150158272886700121074969509773318),(1682,139104932995255),(1683,120960574890117),(1684,13134536697925339521029),(1685,609138438753494299796437270662),(1687,10920927384338698674184),(1688,10738622600),(1689,2150158273491163044391432973639684),(1690,140754200338633),(1691,118210252169382),(1692,117108726890629),(1693,1391638675888308232),(1694,18135842874297623232413704),(1695,30527590802285351592599560),(1697,89464237222577361335427089),(1698,71335183677961894102401192),(1699,12617996332616565317651),(1700,12148015251),(1701,117108727005331),(1702,819750800968704151),(1703,210014103412795),(1704,1441187619047645232),(1705,1139534415213011140),(1706,999917327058518166),(1708,15089914069593136472110),(1709,1472713363241877508),(1710,14899929286),(1711,135802303979684),(1712,117110606307506),(1713,1932097572295057473),(1714,33249039131138801390854206),(1716,16980582593),(1717,12987016787981905879113),(1718,126044094007425630628061232),(1719,8302034753246343725201),(1720,17613609726801645310645872814238875652),(1721,14610330274165867102252),(1722,1819512527936544812),(1723,6247244621162532862840330308976646),(1724,1585320401323032641),(1725,119989097627488584571437060),(1726,117108055801989),(1727,12987016787982040137801),(1728,126037453485803870320500809),(1729,11806353092076256960529),(1730,17614319630945720442027993338986151940),(1731,17614319690372888063741565640026431525),(1732,11806335077677747535905),(1733,123615875086332472095555588),(1734,11363649248705133223956),(1735,210019539468339),(1736,27716837470),(1737,11363649248705133256724),(1739,67706598221993563254718560),(1740,1387137825308483604),(1742,9076843043636752343175),(1743,9076667379610442629270),(1744,1333091880732368901),(1746,1139534413736353968),(1747,11363487112520941248532),(1748,1010274528383776625181474701374),(1749,319785261900906500),(1750,10738630679),(1752,7305658333200229924999),(1753,14610330271413866733609),(1754,144294679154188313281223648958407906746374),(1755,12101455965657785245703),(1757,15100993684),(1758,132506990715076),(1760,981897982156111924),(1761,13577312604387119996969),(1762,77380587534764394274947232),(1763,1135017619163971735),(1764,103366240133157),(1765,138553096519884),(1766,15385039471619370270793),(1768,1085493417432424617),(1770,14905446628856040955950),(1771,12617964804669790674951),(1772,12148039828),(1775,11363649248705133297709),(1776,17614319690375003757757909580850020358),(1778,1720442135448633391),(1782,76472859994756558921998496),(1784,100617462079638),(1789,56494684819709154781658723718304800774),(1790,1139543209829392546),(1796,1107986125795115156),(1798,74357793388414446549188774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2692195,get4 s2692195 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2692195 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x207a52ec72904f1 0x2ac52e8c7717b6 0x1c9c36d87b094bb 0x2a0e26587b18916) (w 0x2212542c5a70415 0x2212394ca5d0e52 0x1ca452ec5630aca 0x26e61cc89b88e53)) (q (w 0x207a55ec60f1a09 0x1ca432a865b13be 0x16e462547298156 0x2c365ed80aa9603) (w 0x264258cc5bd0bb1 0x268419d89439286 0x58c0394b558632 0x2a2e0da8a8a96e7))) (q (q (w 0x1cbc48d870b139d 0x29dc1cd89b70e56 0x3dc25a8bb5090a 0x13bc14789eb07f2) (w 0x11b4651448588da 0x273e3688c4e896b 0x2d5c40f89df0155 0x6242ad854293bf)) (q (w 0x122c39386db0562 0x17e426580e105f6 0x2ac2368ac712b6 0x196c25a88b90b3e) (w 0x2e462ad8c1092b7 0x11b431889790312 0x196c25a88b90b3e 0x8845c8463192b6)))) (q (q (q (w 0x18c45e98625061e 0x22e42cf80ab0662 0x3844ad865b096a 0x2d5c40189df103e) (w 0x31dc43e44b58e52 0x5463b87188c63 0x1ec2394c00f0032 0x31dc43d47b188da)) (q (w 0x2ac0c887b109aa 0x1ca2318c0e10c62 0x1484293845f09f6 0x56c0ae879f02fa) (w 0x64417d89a31506 0x181c500888310fa 0x18c405584b508da 0x31dc3f9463181c2))) (q (q (w 0xcac3b246318c62 0x1e7e08381288e53 0xce40db86791ba9 0x1bbc4f88b3700a6) (w 0x25d446d88d70d82 0xc6415686d10dae 0x644236828f0e9e 0x1e94044879e8e9f)) (q (w 0x268c417815b02ba 0x22a413382fb0e9e 0x22b443d88a710c2 0x195c05584b5161a) (w 0x1b744f047b18c62 0x1b7618b81b71442 0x256e35e872b00a5 0x1ec24bcc6ef0671))))) (q (q (q (q (w 0x2f6c3fc47b181c2 0x18c432b87b113bf 0x8ac4ae46318156 0xbec05547b1881e) (w 0x1e1618d87849403 0x3e401686ef1aa1 0xa3c18c8bb101ee 0x99c5e78829005b)) (q (w 0xd6469a888310f6 0x2c3429780ab08da 0x1fca541c4b50c62 0x3843188a831a6a) (w 0x2e6e51e8c1c9507 0x17345d8c3f310cd 0xe5443d4bbf994a 0x2f74016882e97bb))) (q (q (w 0x22b43fc886104ce 0x14bc055846d161a 0x18c454180e10cae 0x218c055402d896a) (w 0x2a0e58e880e8c63 0xdcc0fd402d805a 0x1cf448d844308da 0x209a0fdc73f0e12)) (q (w 0x259a413c63b0802 0x369c4ae49678c3a 0x2efa5eec6db0836 0x1c8c36d876f1b4e) (w 0x26625dfc2670e4e 0x3046236897b161a 0x313a624c1cb1891 0x312e14783191212)))) (q (q (q (w 0xbec1338bcf1062 0x2ac4bd8c1f116e 0xce2608cc1108da 0x1c9c5df86f70c92) (w 0x8842a34c6184ce 0x328e1478c4e98d3 0xe6c21d841b14a9 0x30460708c1094ab)) (q (w 0xa9c36d8a8d00e1 0x234402487270d26 0x289c246868b14ee 0xdcc0fd8a5502f6) (w 0x133422184ef08da 0x307c3fd404992fa 0x1fbc3fe87f90092 0x1fc43fd40499002))) (q (q (w 0x1245e78c1f0fd6 0x12607080ab1822 0x195c0558bdb1159 0xc6c5ee417b8092) (w 0x265c3ba8769062a 0x110c27782671a1a 0x219c6ba81e883f7 0x20c40838729041a)) (q (w 0x16cc3638dd5090a 0x22cc3eb81fb0b6a 0x134c266844304ce 0x11b44bd8c3d12fa) (w 0x36443b442a78156 0x13bc1338d0d03f6 0x16c460e82a683f7 0x25f426984cd03f6)))))) (q (q (q (q (q (w 0x25720fdc0ab187a 0x369c1b682a7970e 0x1b6c4ca88ef0836 0x1dac3b483150636) (w 0x99c2e789970eea 0x62461382b0890b 0x15741b583c10a8a 0x1e2c5c3468b8a5a)) (q (w 0x1a2c2468995177e 0x25ec05584850876 0x1b54158448588da 0x15142c981890b9a) (w 0x2efc246836b182a 0xbec24284f509e6 0x1574454886104ce 0x25ec0fd88a70a5a))) (q (q (w 0x762242c46d0156 0x1cac35f891b0d66 0x219c1cf468b8e66 0x1dbc26c83751b4e) (w 0x1bcc476848d12ea 0xbec19c8c610dde 0x1a2c25084f30c92 0x153c2a88399036a)) (q (w 0x14b424285b10b66 0x218413386070aba 0x195c0fd88a71152 0x7ee23680ab12f6) (w 0x10ec20d85b31521 0xefc6598a7a873f 0x1dbc2508ca50732 0x1e343c786bf0e5a)))) (q (q (q (w 0x12161338b870f26 0x7ea345c43f0785 0x277c024817b01c2 0x12605580490cae) (w 0x2d2a0bdc52f1545 0x370c2da85971aea 0x23bc3b7873d1a1a 0x1c7c391891b0d8e)) (q (w 0x26040bd84d3099a 0x99c1cf880b1032 0x1dca0fdc44309de 0x16c4266cd0d1ac6) (w 0x99c0fd8817183a 0x2b120fdc81d0156 0xe7437344d38d86 0x235c6d089b711a2))) (q (q (w 0x1dd43b483190d7e 0x30742d88d0d1a16 0x99c0fd8b5b102e 0x11b440e84ef0156) (w 0x149422a842083f7 0xbc43e488e70a42 0x5c440383190672 0x1c2c5688799179e)) (q (w 0x5ec39387230dee 0x195c055826706e6 0x1a4e60f881682f7 0x205432b881d02f6) (w 0x5ee02487e903f6 0x239a359c7d11559 0x195c293852509c2 0x19c35946c382d2))))) (q (q (q (q (w 0x35407a80f90246 0xacc22a87988d67 0x139c29084cb0842 0x1b0c21b86b310da) (w 0x2f3c403831902d2 0x99c1cf880b1032 0x205432b80ab103a 0x195c0bd869303f6)) (q (w 0x1243f481fb102a 0x6f2016c4b5005a 0xdec18d8073198a 0x28840f0848d0672) (w 0x1b0439286ef12b6 0x57436b86d912ea 0x11b417d89a30562 0x21bc133874f0322))) (q (q (w 0x12d446488031182 0x126055802d103e 0x1702039c9090561 0x15540e58bb9192e) (w 0x207a0bdc60f0a9e 0x1c9a0fdc02d1402 0x18cc24585430d62 0xfc2a242b38996)) (q (w 0x108604283870246 0xf2c00c84fb0a3d 0x108406388710702 0x41c0bd83af074e) (w 0x5ee0b4855f0a5a 0xacc0bd8c4b1071 0x99c23681fb04f2 0x2ac58688af1192)))) (q (q (q (w 0x14b425a881f1006 0x221402488b90abe 0x250c4ff4049805a 0x207c070804882f7) (w 0x183c6244049805a 0x34426384808567 0x25d44c882aa81a3 0xce437686ef11de)) (q (w 0x140406881548843 0x138414687af0c0a 0x127424181ed09b6 0xbba0f6c0ab08da) (w 0xbbe14f89e901a2 0x1dbc25083bb1b85 0x311436886d711ae 0x82c159828d189e))) (q (q (w 0x19042c985ab05de 0x2ac236849d0906 0xdac4ca42ef8a5a 0x2cc0ef840d0d7a) (w 0x117c065812300ce 0x2a43d784810b52 0x5540a8850109f6 0xb6406881b5039a)) (q (w 0x183c29684830c0a 0x31a2054c169020e 0x3114187836b0b56 0x3484054828d053e) (w 0xcc424e81ed05de 0x25ec45c852d0fc6 0x41c188860f08da 0x2324133842102d2))))))) (q (q (q (q (q (q (w 0x1240fd8b0d115e 0x12d440f88030156 0x1a40ef40a9805a 0x241c39380fb0d7e) (w 0x136436340b391da 0x31c414980b309a2 0x35d4364867b0d9e 0xb6410581b5041a)) (q (w 0x17f430e86250566 0xc5418d81070152 0x21bc46084210622 0xe7c236897b0fc6) (w 0x7ec133860f057e 0x207c40184b51192 0x2a601680ab0092 0xcac03985ab1169))) (q (q (w 0x191c4bc40738622 0x2ce6278c7112ea 0x308435d85b50479 0x1a410681df1aea) (w 0xb64691820b036a 0xa3414982910566 0x25c06880b305d6 0x14ac039815902aa)) (q (w 0x12341b5836d0d8e 0x13cc630810702d2 0x120c30780a909ce 0x1f8c43788c1093a) (w 0x14b44648267073e 0x22bc236897b1172 0x2ac02481fb161a 0xb425a881f1006)))) (q (q (q (w 0xc6448482aa8093 0x12441c4073851e 0x99c40f81fb00e6 0xb446488030156) (w 0x3e45174049896a 0x207c0708048812f 0x93c0a940a9805a 0x1022059c0a70146)) (q (w 0x18345b540d1807a 0x7b614c879482a7 0x35ba0fdc565130d 0x183c5c0423d82e2) (w 0xace2b28b008527 0x303a175c35f1399 0x4420942ef86ba 0x102627f8834861f))) (q (q (w 0xb9a1d0c35d0741 0x160c3d640118022 0x2ce12380b285cf 0x2dd2123cdd90ea1) (w 0xc636440d8bfa 0x104e21d858c8007 0x36a221dc39d1b69 0xf9423044b586ba)) (q (w 0x131e5b28a0488c3 0x5fa1fbc71d07ed 0x15ec2d6417f86b6 0x30bc1c9863f0452) (w 0x124c203861b0a7a 0x17c426f863b0bea 0x37b21adc6570c2e 0xf9400844078612))))) (q (q (q (q (w 0x10ee1ae843a8023 0x31da25acb650969 0xfd41d0452b8cae 0x2f1a2c6c1b90a7b) (w 0x218c43d45ad82d2 0x2c7405586071796 0x1a4e43187f88c8f 0x365a358c9771159)) (q (w 0x1ca412382d518c6 0x1ace3e98299020e 0x1acc055846d03c5 0x2ac30583310d62) (w 0x1bdc4a98a6c8d67 0x99c0b08a310e8e 0x2ac35988a7116e 0x1dec45646b38532))) (q (q (w 0x2ad435946c388da 0x1dec41746b396ae 0x3384055846d0d66 0x29dc036867c8d67) (w 0x1ac635888b68d9f 0x1a1e0b086871461 0x262236ac2670632 0x16d42f1861f05ce)) (q (w 0x1c7c47786510c9e 0x1b4688471d9156 0x2bc43a8c43f0e9f 0x1c8c38583731432) (w 0x372416347739156 0x13cc3b9849f015a 0xbc417a81410e3a 0xce419f8b371bae)))) (q (q (q (w 0x1bdc36288d70ea6 0x22ac393871f0e46 0x1b5445488a706e6 0x11b43588267073e) (w 0x2d5c18c83590662 0x342a056c0ab0d66 0x2c9236ac4ef1882 0x16c43c985510d7e)) (q (w 0x187c24281891282 0x11b41b58c290a8a 0xe7c296855d0c0e 0x21b407b80f904ce) (w 0x50424844858632 0x1e2c37b891b0672 0x1c7632889450f26 0x236426c84d10e9d))) (q (q (w 0x16c42a783990912 0x3e407b84850e3a 0x1574303831910da 0x1216133839f0a5a) (w 0x235c59b80531851 0x1dd43b486c50d7e 0x375c614448988da 0x1aec46d88d7166e)) (q (w 0x12246e183c103c2 0x15042a285930312 0xf06133846d06d6 0x1dbc2e68bb10b9d) (w 0xbf40a084910e46 0x1bba244c339067e 0x291a244c489174a 0x1b1419f82cb02b6)))))) (q (q (q (q (q (w 0x19c53244d18dee 0x1c3c56883c50f4a 0x10b411f824509a2 0x18c1db81cf0846) (w 0x153c2a88399036a 0x13cc1e084890b62 0xe7c36a88a9090a 0x157429686c304ce)) (q (w 0x127430380ad0a5e 0xafc1ac83b908da 0x2ac3598b570632 0x25fc0db8d84815b) (w 0x178c31089ad1a52 0x17ac0e943c18bce 0xf6c1f989890a76 0x2bc41e1806d0cfa))) (q (q (w 0x1c2c39386c506e6 0x74e45587230ea6 0x2aa056cce10159 0x142446f43f38d26) (w 0xb432380ad07e6 0x190c3128a84815b 0x20cc08b43f38c7e 0x122640c8030890b)) (q (w 0xc2268c8a90061 0x161c54d403190fe 0x45a26cc1170b06 0x22ac391875316f2) (w 0x13622e6c46d06e6 0x20ca26cc46d0aee 0x2d92349c11719a2 0x22a463f84ef0f16)))) (q (q (q (w 0x45c2c485871032 0x161e056869308da 0x13642c386570c35 0x28da2c3c0ad0c8e) (w 0x45a2c4c8651166 0xee457085cd1166 0x191c2c384d90906 0x28f42a840ad815a)) (q (w 0x1ef44f880f5036a 0x136629686070662 0x1222c3c4fb14b5 0x12605688c10066) (w 0x22ba1bcc0ad06f1 0xf5a2e6c0ad0c62 0x2b413c43d780f6 0x17341dc865b0a12))) (q (q (w 0x29bc0728ce48c8f 0x183c4e9824705aa 0x1f8c25180f51be2 0x11840f546938532) (w 0x2be44e989051646 0x1a4c273810702d2 0x22ac38f88d706f2 0x1243f1846d0a5e)) (q (w 0x22142e6865b1072 0x2ba21bcc0ad0c8e 0xa6456382b50356 0x17744b98afc8d67) (w 0x1ebc2a384530b7a 0x2f4c27084db0722 0xc345738ae90be6 0x1efc35989d3060a))))) (q (q (q (q (w 0xde445c859f03da 0x1f8c241865b0c8e 0x173405688390092 0x114e2d982ee86f3) (w 0x36ec5588cbd0599 0x114a166c10702d2 0x246c250848d06f6 0xb34024437b91ae)) (q (w 0x114e2e680ad1072 0x181407281cd06cd 0x1efc206824705aa 0x22ac45c81ed0a5a) (w 0x1cc448d87910c1e 0x1f8c23686930e56 0x221402488390532 0x2af2206c0ad08a6))) (q (q (w 0x1a4e2978581039a 0x22e40d5832b00b5 0x21c42e0896b0d26 0xadc53780e508c2) (w 0x5a457c89d3056a 0x114c20684e7020e 0x20e414c85cd06f2 0x16e05680490fc6)) (q (w 0x18c4457865b04f1 0xde605688c90772 0x2514376837b0ddd 0x3dc18c846d067e) (w 0x90454b437b81f2 0x874144823d040e 0x26c05d840b016e 0x118c07280eb10e2)))) (q (q (q (w 0x81e0b480891352 0x1dbc2468d6d1bc1 0x1bcc27a84f31236 0x57419f837b0dde) (w 0x3dc07c82070f52 0x21bc460846d01ea 0x170c1dc83190092 0x2ac1bc833104ce)) (q (w 0x2b440185cd00b6 0x35b40dc83a0847b 0x235c3b782cb094a 0x1bb437786f311b6) (w 0x21b427984f508da 0x12940dc82ee8513 0x235c00e82cb166e 0x1c9c38f83070d8a))) (q (q (w 0x5043d4848b040e 0xa2419f833902ba 0x173411e886d09ea 0x2304236880304ce) (w 0x16c18c80490662 0x2ac1bc85c30772 0x2b44608033015a 0x122c25b853c847b)) (q (w 0x246c4fd8941091a 0x1bbc2d988d711de 0x57419f89450dda 0x3d407c82070f52) (w 0xc64460846d10da 0x200c46482670772 0x313405842ef8662 0xdf401184cb004e)))))))) (q (q (q (q (q (q (q (w 0x246c34c848d0916 0x57419f86ef0de6 0x3dc07c82070f52 0xee4437846d01ea) (w 0x200c46482670662 0x1634245402782d2 0x246c16584a5091a 0x1bb437788db11ae)) (q (w 0x81c3d4815d067e 0x14b42af8139060e 0xcc41dc88c108da 0x9c40188c904ce) (w 0xbbc27384f509e6 0x191c2e688b90632 0x1f8c11e88b90286 0x2b4055805b0092))) (q (q (w 0x17642dd89d2804f 0x6b41c8845d165e 0x156c2968b910a82 0x1ea20a1c59f0cb6) (w 0x81e21b846515b6 0xaec26d85870089 0x166c4e9896f07da 0x1b242ee875d0456)) (q (w 0x6342c986790ce6 0x14e44c48d290312 0x230414685eb052a 0x1d4c32d87e310de) (w 0x22ac391870b040e 0x1160b488c906e6 0x298429d83fb0b35 0x19c40368193005e)))) (q (q (q (w 0xb12017c6bf0dfa 0x16c42db8235008a 0x1244fd86530736 0x23041e088ef0b9a) (w 0x235c6eb802f0ec2 0xc643628b370e3e 0x1c9c391875300b6 0x22141b9846d1156)) (q (w 0x2b443780ab004e 0x136c5c98044805f 0x127c29182c709c2 0x13d427981d302d2) (w 0x21bc460802f09ce 0x1b1459b865b0092 0x375c05583190e4e 0x81c02d871f11ae))) (q (q (w 0x11b445587230e16 0x22142e688c906e6 0x23041a180ad004e 0x50c45c402f815a) (w 0x1243f18483005e 0x2b446485cd004e 0x27ec1de81de805f 0x1afc0bf872d0582)) (q (w 0x25043c9878b0f1a 0x3dc2368c290c3e 0x11618c886d01f2 0x10fc339806d14f9) (w 0xbf460286c90093 0xb7430f85b50282 0xcfc19c89410ca2 0x1c9c38f86f711de))))) (q (q (q (q (w 0x3dc07c8045091a 0x21bc460846d10da 0x2214133839f0632 0x2ac02d8027005e) (w 0x1a2c1ed4045815a 0x1b4391867d0e16 0x127c6148af1091a 0x50e23680f701f2)) (q (w 0x1bb42458d89067d 0x5fe36f88db1236 0xbf436480491841 0x1bdc19f83390282) (w 0x6dc614848d0e4e 0xb1c16582950372 0x13cc0a1817f166e 0x21bc460846d008a))) (q (q (w 0x99c1cf805b0632 0x9c442802f0156 0x1d441e24027815a 0x9c1a1402f8786) (w 0x21c2013c0ad1182 0x1edc0944045808e 0x1c842a383cf070e 0x25cc2d5863d0bf2)) (q (w 0xd5c1a883210126 0x16e0bd833a8093 0xb4056c107048d 0x50e305802701aa) (w 0x1af20bdc1650249 0x1a8c6ea417f8efa 0x20c20e9c6dd1442 0x2ac198846d0dca)))) (q (q (q (w 0x21fc11d887c840f 0x21b407c80c106b2 0x8ee05584ef0632 0xcc435882670d0d) (w 0x81c11d80ab0632 0x78c3fd420796ae 0x11b410387f31002 0x1332103cb570156)) (q (w 0x20a441b8c4104ce 0x16c46b2423b8156 0x13bc11d8319183a 0x5943cb423b8156) (w 0xc6407a876d1736 0x8ec40087eb07f2 0x12742778b57040e 0xcfa103c0ab0662))) (q (q (w 0x1f44501413d827a 0x1bbc46b891b1bae 0x11b4453813d0dda 0x8ee05588a906b2) (w 0x9340b28a470949 0x1e941cc8a89049e 0x6d40378a7b0aa2 0x2a740c481d903c2)) (q (w 0x181c296855d1332 0x235c3bf852f093a 0x8ec09e86ed0de2 0x2d5c4568267073e) (w 0x21ec3fc882f0632 0x2ac0168143040e 0x9c06a846d163a 0x24846d58bde8287)))))) (q (q (q (q (q (w 0x37c06c816109aa 0x13bc013846d057e 0x2dfc09e42078156 0x1d1c4fb86f705ea) (w 0x28c40b084d50cf2 0x30407c84ef01be 0x81c41c831910da 0x200c45784ef0156)) (q (w 0x9c0a188c110de 0x81e1828a708287 0x2f2a11dc4d303c1 0x1a4088423d95ae) (w 0x1f446e686ee8223 0x35411e42dd827a 0xb60168143004e 0x21b2017cc29005d))) (q (q (w 0xafc002846d028a 0xb655a802c828b 0x23544778aaf0a71 0x2a9211ec6bd0d76) (w 0xbbe27081eb0b0e 0x149c290845d0b0d 0x49a177c16905de 0xbbc0a143218f12)) (q (w 0x44416e4343805a 0x4461b9846d0632 0x44441c816917ad 0x23040a180d514aa) (w 0x9c05488b910de 0x2ac016880304ce 0xd0c46482790223 0xb7601681430a12)))) (q (q (q (w 0x14d21bcc1731b89 0x4cc38a437b85ce 0x2dec31082e10b66 0xa7415d86c905e2) (w 0x21c40c481b70582 0x2140f08a6103be 0x30e4091867300ce 0x1dbc07a80f91ada)) (q (w 0x1bcc14488ef0efe 0x4f437686ef0de2 0xb340b488390632 0x37c43788c101aa) (w 0x444442826701b2 0x214401380a91172 0xb7432d88c90cbe 0x44601688030286))) (q (q (w 0xa640838a250e51 0x127c01741338fc6 0x5146fd864f09e6 0x23bc48d87091bae) (w 0x1bb437786f111ae 0x4cc41c8319027a 0x2a41cf80d9005f 0x2ac1a188c904ce)) (q (w 0x9c06a846d04f2 0x21bc46081430a12 0x1b8a099c02d1006 0x29c0e7413d8ede) (w 0xcbc1d384350aa6 0x21c41878019089a 0xc1c2c389a91872 0x14b42af813913ba))))) (q (q (q (q (w 0x51606a82cd02d2 0x514442839f005d 0x21bc46080d508da 0x197c42882670222) (w 0x4cc32d88c91006 0xb406c80a90286 0x384013402d804e 0xbe3148484804f)) (q (w 0x13bc22188f916c9 0x160c2c288a9117a 0x9c24440a9822e 0x2c740184027805a) (w 0xc6013802d054a 0xc401786550151 0xcc4358402f805a 0x120c1dc8ae116ae))) (q (q (w 0x11b42c481e30156 0x120c1dc8ae1005e 0xb401380ab0062 0xb401382a509a2) (w 0xb4461802d0ad6 0x98c12d86cc804f 0x2304019802c805f 0xff41c84027804e)) (q (w 0x13ec290402d8796 0x1804169403189b6 0x8846a240338be6 0x1942054c52d1722) (w 0x18042d882d90622 0xe6407a85550aa6 0x235c47789b70946 0x82a055c4ef0c1e)))) (q (q (q (w 0x2702088c9d31682 0x2d94469864b082a 0x17943a3879307e2 0x23543bc411786be) (w 0xea099c19112ea 0xee6c982b10332 0x229a0a1c97507d1 0x6f20a2c8b90a56)) (q (w 0xfc5e141bd8096 0x150406382250c66 0x77e1c189b50c26 0x26d4063803f17a1) (w 0x886296855f0706 0x2932131ca130a29 0x1dc6d842798c46 0xa2601f849a80ef))) (q (q (w 0xb060c2818305a9 0x1da166c3330a29 0x379203bc1cd075e 0x138442c42dd8636) (w 0x109405d430f89b6 0x151a199c0a102b2 0xd5a1a1c5a90712 0x1eba1bec35111ba)) (q (w 0x1eba1c3c4dd09c6 0xe462fd86231276 0x33a21d0c43f0b95 0x238451d43bd8cb2) (w 0x192c18885b10aa6 0x13bc05585e511a6 0x2ae47788d70c1e 0xf0617a82fd0d95))))))) (q (q (q (q (q (q (w 0x2e1c1ed85950741 0xbdc17f86ca8743 0x2a341bb896c878b 0x316c38a43cb8332) (w 0xfa6251885b08e6 0xfee46b84ef0836 0xcd61788335197d 0xc442ac86011299)) (q (w 0x24d446983990b62 0x235c47784a3094e 0x2aa4250440b8c1e 0x103632888d30b62) (w 0x29ea20aca8b1269 0x315c1c944359c1a 0x114e1fe842308d2 0xd8a230c1910f85))) (q (q (w 0xe241f580150032 0xd9c24c4463871e 0x540078b9d0032 0xdbc596446587d6) (w 0x1282242c3c9078e 0x1d8a1aec35d06be 0x129c49a885b0832 0x128c11c88d28833)) (q (w 0x5da20cc419126a 0x229a0bbc1910316 0x12262ae81e10322 0x1ef461b86e11335) (w 0x106224fc4ef0632 0x118a20cc8d711de 0xa3c0bb44a588f2 0x21a20bbc2bf000a)))) (q (q (q (w 0x138c6e044b78b62 0x11cc25144cd89ba 0x35ca269c4f309a3 0x10fc2e885cf0b32) (w 0x35aa21fc7151b66 0x11d46a344f3827e 0x145459e8b5e89eb 0x654364452387e2)) (q (w 0x129c02787448a7b 0x27822c4c39d00d2 0x24fa2c6c31f036e 0x10822ccc44304ce) (w 0x27fa2e5cda70f0a 0xa34188812902b6 0x21c466482cf00f2 0x1ea22e6c1c70f7e))) (q (q (w 0x39c438815d17ea 0x2fd423445d981da 0x139c0b480110a3e 0x3b4073887109be) (w 0xac40c483430b96 0x1bbc45c89750a5a 0x99c2ec83411346 0x23044388803008e)) (q (w 0xbec2e683b906b2 0x232406a80e701da 0xb762f382dc8687 0x268c0ae80770f51) (w 0x200c4428221028a 0x173446487bf10e2 0x3b4457834305f6 0x147a03bc0d501ce))))) (q (q (q (q (w 0x315c2328a570862 0x126c1c5803d071e 0x1e5a0a2c49508f2 0x2002110c26704d6) (w 0x22ba1a1c22115e6 0xdf203bc0771b76 0x5cc32f8b0b160e 0x41c26f87e310a2)) (q (w 0x1de40f88af00ee 0x322c401826700e5 0x232441c887105f6 0x1e7406a80e701da) (w 0x27405a407380ee 0x149c3ea8586813b 0x21440b9865f1926 0x1ce40f807309be))) (q (q (w 0xb4607380ed05a1 0x111c2ab8335067d 0x1ea43b786ed04d6 0x51437188db110a) (w 0x21c43de87810632 0x5a43f188c91072 0x11ec2fd80f509be 0x1dc08282d1160a)) (q (w 0xe3c41f407780e6 0x2f4442888710cbe 0xb440828b0508f6 0x1ce40f807300ee) (w 0x22ba03bc0f91699 0xd8c663407380e6 0x3c00c83eb06ce 0x5f43b8845d002a)))) (q (q (q (w 0x196c26f89510a4e 0x1ce039816904d7 0x4cc3be80d51305 0x1df453482b08267) (w 0xe2e3668766866b 0x19d2232c0930ec9 0x18fc32186250b4e 0x35c06e86788b0f)) (q (w 0x1ce03988ae8b97 0xac22e6c393198d 0x19c06a81e10da6 0x41c2ecc129024a) (w 0x229c133819105f6 0x255c2b5855d11be 0x2f944238b57115a 0xbec42346138c0e))) (q (q (w 0x1362318c60717ca 0x25d444f88a70aba 0xce437686ef11b6 0x184c417828f0632) (w 0x1fe4133849d0c62 0x181c5f288470fba 0x2b4226ccb57115a 0x33cc244461386d6)) (q (w 0x1bc406a877f020e 0x229c17d83411346 0x1fe413389570aba 0x181c5f288470fba) (w 0x13640ad8b57115a 0x154425b887a8913 0x229c296855d03be 0x59417d87a5113e)))))) (q (q (q (q (q (w 0x25d43b789f1036a 0x1bb437786f311b6 0x20bc1478319067e 0x99c26c815b0912) (w 0x22b442387dd0ff2 0x2d5c5f2835b102a 0xf12039c0730c0e 0x163403b81df8b96)) (q (w 0x9c03988948913 0x1366484889e896f 0x338425b45cb85f6 0x12de01380731116) (w 0x186a318c28f113d 0x11e424946339666 0x39c3a4464789ba 0x132626487ae8ca7))) (q (q (w 0x29c2ee842502b1 0x16f61c386390b7a 0x5640a884c50275 0x125407383630146) (w 0xcf2338c493185e 0x4ec0ab46758fc6 0x29c2ee80ff084a 0x13741c386390b7a)) (q (w 0x116c23c8670814f 0x159469385df060e 0x2a22b2c5bb0fc6 0x1212054c59f0ab6) (w 0x143c1bb839b099e 0x1bc2228b59078e 0x19c468e8150890b 0x9440da82c901ea)))) (q (q (q (w 0x1ea40af848484a3 0x248c27a8251013e 0x1b6446d88d70e16 0x22e444f86d10dae) (w 0x29c2b288850152 0x59c6fe8839051e 0x16ec47e86751006 0xc2c1818b0704fe)) (q (w 0x230443782a505e2 0x34aa053c4ef0fc6 0x17e421284230022 0x169c31e85dd0be2) (w 0x59c1a988fd0652 0x562054c5b91bfa 0x27c19981511362 0x17f40cf82b484a3))) (q (q (w 0xa0c49b8c7511fa 0x3bc56543538612 0x2c8431e448582ce 0x9aa287c2bd0bfa) (w 0x22fc24c456582e6 0x10c66545bd8a8e 0x3bc14c858f17a2 0x64c1bb85388bbb)) (q (w 0xfce58383f28a73 0x173626f8c2f0b99 0xf9c04ec0750139 0x17c60b9817c8bbf) (w 0x2741b1463d89be 0x2c1c06880e704e6 0x18fc6468495185e 0x1ebc31184790c8e))))) (q (q (q (q (w 0x17c429387d508d2 0x2763f184df02e6 0x209c3ea85fb0b99 0xfac1b340d189be) (w 0x17c60b98ac08b9b 0x562323cc230221 0x9d4583405d80ba 0xc4c11583c08ce3)) (q (w 0x133c3638c230222 0x14441f884390996 0xc4a088c1610a2a 0x135c28b43138782) (w 0x95419f4675887a 0xc4e18983170d0f 0xc5e077816517ad 0x14ec1e485c903c1))) (q (q (w 0x36dc33c819300da 0x2fb22e4c6c706de 0x349c24a812308f6 0x1a4e07f83628d17) (w 0x349c345849b020a 0x1a1e18d86868d17 0x5e2137c26f160d 0x41c589417984e6)) (q (w 0x193c1298b5284e7 0x18fc2c9861d0ba2 0x110c6b584cb0c86 0x29cc3d9464389de) (w 0x11842fd8b6c8d33 0xa9a099c8d50266 0x227c2ca85c70522 0xa9e12f825708c2)))) (q (q (q (w 0x1186077850f1ac1 0xac2287c0ef1c11 0x5aa09fc141027e 0xddc56245c78406) (w 0x13d46c546a380da 0xf6c1fd86b186ba 0x106c35184d7099e 0x2d9446b835d1ad6)) (q (w 0x235c16646b391de 0x183c28742cd91de 0xbf412e83408d77 0x192c11c85b68d87) (w 0x16de2f288d30473 0x171e19385c70ec9 0x164c0c4852d0a8d 0x2b6c2e881e106d6))) (q (q (w 0x171a325c26900de 0x1b4e08387290616 0x194a1e5c0dd0795 0x41c47f465381da) (w 0x17ac5ae86e68dc3 0x1446ef8d93032a 0x187c25184a1098e 0xe6c1f4405188e6)) (q (w 0x1b9607b8d7a88e7 0x26d21a9c65d06a5 0x8c29d46fd8af2 0x234c4db40218042) (w 0x1c7600783668047 0x32e22decc690b79 0xb74155472981da 0x55a16ec2fb0076))))))))) (q (q (q (q (q (q (q (q (w 0x2eac47e8429085a 0x129a0abc0090352 0x11c16e41a988e6 0x1ff43fd880110ae) (w 0x1cd216ec0d506b2 0x2b24091447381ce 0x195432e88508e5b 0x34540ef889e8e63)) (q (w 0xbec0b089fc83bf 0x137c0688c9a8e8b 0x12163f184848e9f 0xc2423084e31645) (w 0x252c31b849488c3 0x1d4607786190bea 0x25723aec43916d1 0xb5c28a4763862a))) (q (q (w 0x11140af82d780de 0x2a412982870f52 0x13bc0b38587070e 0x207c0c887e3014e) (w 0xc643a240a79006 0x1b6c09940a9851e 0x161e3a3873d0267 0xe741dd817f0459)) (q (w 0x4cc395417f8322 0x33f408b41338e66 0xefc0bf422d8bda 0x1ad4099822d136e) (w 0x161c59e85150a46 0x4ce17d84ef0322 0x23bc1b7805116d1 0x1b6c46a877d11ae)))) (q (q (q (w 0x9743a3873d0e76 0x2e9c288840f04aa 0xbec09984cb070e 0x170c27788c110de) (w 0x22e440f81910152 0x29c4288161110a 0x14640188b9110a 0x23bc19d89671281)) (q (w 0xc643a3873b0dee 0x2da41df8a60814f 0x235c477877f136e 0x1bc437b81170872) (w 0x2cf428a83f10dda 0x191c11580a70222 0x29e27781610b86 0x3dc189898d0b91))) (q (q (w 0x1afc46a88ef0e12 0x1cec39f88e50dee 0x144420787470e7a 0xc6405384cb070e) (w 0x5843f188c110de 0x1f8c28740a789de 0x29c41c81118c1e 0x200c45c848510a2)) (q (w 0x12f2028c88500a2 0xb9c23a8131099e 0x1a8c6e186730c8a 0x1dbc364833f0b12) (w 0xbd437b88d70e12 0x1cfc3a085b505fa 0x98c2cc87470e76 0x13bc22181610a2a))))) (q (q (q (q (w 0x21bc053c267073e 0x45e46488b91182 0x110c6b5813f0a29 0x23bc011413189de) (w 0xe64098873b11ae 0x1b6c4f681b50aa6 0x342c2d881910d7e 0x18841fb402389de)) (q (w 0x1e4c327898d0bc6 0x342c2da80230eae 0x8e0c8839f09de 0x190c3d48179160d) (w 0x1e4c594815b02be 0x110c3f187470eea 0xb0c1fd41338622 0x1cec05588d51072))) (q (q (w 0x4c40da806d0e7a 0x1afc36d89ed03c2 0x207c0c880230266 0x2142011c8c110de) (w 0x4ce401811708c2 0x106c15382f103ad 0x1cec36d88d511de 0x230443787470e7a)) (q (w 0x4fe13487a904a6 0x1acc321826f1071 0x23bc38587530ede 0x4fc09886d10dae) (w 0x64413487a902de 0x13bc099881f0046 0x214446488b90fc6 0x1442c08803022e)))) (q (q (q (w 0xe82011c885115e 0x16c427a86a30cfa 0x235c47787090ede 0x1cec39f87410a9e) (w 0xe1c6b5840f0766 0x11c11286410996 0x230443788710362 0x14627788031172)) (q (w 0xe1c09d816702ad 0x1440048c3509ba 0x17f43008603053a 0x20e4103894b057a) (w 0x9c66989591ac2 0x19ac18482a50fc6 0x2cc2028c8af1192 0xc9c1a681db00de))) (q (q (w 0x3d4232820302ce 0x72c3518b0707f6 0x1afc46a80ab0e12 0x1d1c39e873b0e7e) (w 0x2ae3f188c110de 0x14540af86d30f51 0x13bc22187e30156 0x1d4c49186b28157)) (q (w 0x1b4436b86d90e16 0x1b14244411789de 0x4c444f8d150e8e 0x20e408bc28f022e) (w 0x21bc457866b0156 0x207c0c888c91182 0x200c2c080511172 0xb5a028c023110a)))))) (q (q (q (q (q (w 0x2ae0b18265088a 0xc540de82f903fd 0xcfc0f089ed0682 0x1bdc34386bf0322) (w 0xbec37382b08263 0x13bc03680690832 0x1d1c36d873b0322 0x10ec30f84c68267)) (q (w 0x272c522836f0736 0x4c412e81331712 0x1afc37b84ef0d0e 0x145439d88ef0e8e) (w 0x187c5b4413389de 0x1a1c12e813f898e 0x1cec37b813111de 0xa444fe41578e8e))) (q (q (w 0x5e612e8b7f1aea 0x1ccc3be83bb136d 0x5e41a081310dde 0xbec59e822d0d8e) (w 0x4cc21c843d02ae 0x230443782bf02c2 0x22e427781910b86 0x2a441c4131910a)) (q (w 0x200c45c81910262 0x23bc343813e8153 0xdbc1cd81318dee 0x634099c7470e76) (w 0x2ac28a8b891396 0x4fe277844500de 0x14545c481331395 0x4c439d413389de)))) (q (q (q (w 0xf0419d41318e8e 0xc5c41c41578d0e 0x1bb446b84190d62 0x1b1c1ed8d7502ae) (w 0x10e421e8131167a 0x13bc0c9818d0266 0x200c0b0813f0f52 0x4fe43788c11172)) (q (w 0x145459e82550eb9 0x248c0f08a610cea 0x1bc437a88ef0efe 0x55a0bcc1610dda) (w 0x4c459e86c71aea 0x13bc0998439087a 0x4fc0bc86c302c2 0x200c45c88c110de))) (q (q (w 0x20e2098c16109de 0x4ce3f183190d76 0x1b2427a86e5186d 0x55c19d867905ea) (w 0x58427786870d86 0x248c3728522827f 0x4fc37686f50832 0x1a409981111072)) (q (w 0x2304437813100da 0x22140b084ef1006 0x170c39880a9103e 0x8e457802300a2) (w 0x14cc0f0405196ae 0x110c1338ac51b86 0x2a63b7870b0d82 0x1662088c16110e9))))) (q (q (q (q (w 0x8a098c16105f6 0x31e45a1413f9876 0xaf415b8603159a 0x2ffc665415781de) (w 0x18dc480849b0c06 0x55e0778157061a 0x4fc303861900e6 0x2aac68641798046)) (q (w 0x1c1c3b589ed0786 0x24f20bfc4430d7a 0x1d420dec2fb0efa 0x13bc098415782ae) (w 0x49403f88f48263 0x5945fa86530256 0x22dc0c880ab0f4e 0x2072098c4ef0262))) (q (q (w 0x4c440b8819014e 0x3d40bd40a786b2 0xf2c1f482dd0442 0x235c477841b0682) (w 0x1cec37b86db11aa 0xbec28a87470e7a 0x292c3fe835902c2 0x200422187fb093a)) (q (w 0x5e40ab80a70fd2 0x29e011813f00a2 0x20a44778d8f14d9 0xd04146828f0dda) (w 0x99c0b082fb0222 0x1fcc407888309de 0x5e40ab80a710fa 0x1460118051027e)))) (q (q (q (w 0x345452280690dcd 0xb4c167828d036a 0x106c1e583e901ea 0x1afc36d88d511ae) (w 0x14543a3873d0e76 0x1cd2053c44309de 0x1e7c5fa807f0542 0x56c0af879b14da)) (q (w 0x208c425883d014e 0x1fc2398124814f 0x1e6c083879f17ea 0x1b9a098c15b02be) (w 0x26444698d1500a6 0x23bc20d83cb07d2 0x1afc36d88d511ae 0x14543a3873d0e76))) (q (q (w 0x208c05383110262 0x110c277884b107a 0x212c41e81170322 0x14e42788490322) (w 0x1fb430381571012 0x14401186591082 0x1fb40298840814f 0x29c3198be51012)) (q (w 0x14e02880230c0e 0x2d5c0298be5108d 0x8e011860700a2 0x1d3c011405186b6) (w 0x8c02882ee80a7 0xc1c396405380a6 0x5743d481450fca 0x17d407787e302b6))))))) (q (q (q (q (q (q (w 0x29e26f89010bfe 0x17d401b8ac90fc9 0x147a08bc9010bfe 0x28a45d584e708a6) (w 0x45c09180f5020a 0x29c19f86ed02d2 0x17d42ff84791072 0x24042ee813317a2)) (q (w 0x16043f184df01de 0x232432f885104ce 0x14440180530cb6 0x8c28480730046) (w 0x23c03586768047 0x14e0cc837701ba 0x25fa035c10f125d 0x6441b98b990bda))) (q (q (w 0x23e0428d7c80e7 0x12ba053c4770951 0x2c2208bc603137e 0x26ec24541238b72) (w 0x4fe0db8d708263 0x51645886611195 0x55e24d87290925 0x14520bcc2670221)) (q (w 0x18c0e7417b82c6 0x24c20ebc5510a9e 0x2ae20edc18f06ea 0x136c62141ff848a) (w 0x6140c38604845b 0x8b627c822c848b 0x95640880271025 0xa460b9865f0061)))) (q (q (q (w 0x197c44a85650139 0xa9e01387ca813b 0x24c1a842d78f9e 0xb765b083090356) (w 0x122177c4fd1789 0x1260b9865f04de 0x9c0248b030f9d 0x137c5e788948093)) (q (w 0x6407940498092 0x43c17781251562 0x9c451431782e6 0x2f3c1d0c89506ef) (w 0x137c1488a99062e 0x5cc32f80491b8a 0x34c400680f28093 0x22c39b88eb080e))) (q (q (w 0x5cc32f84df0092 0xc5e30887d88093 0x331c42c80271706 0x3c1b1836506ce) (w 0x1240be83eb0032 0xa4432f8cbd1532 0x9bc3e4404982e6 0x197c0be852708d2)) (q (w 0x5d42f8804902e6 0x2e0c013885884df 0xb5e58182d68523 0x120c04e426f84de) (w 0x2760248bcf04de 0xde2137cbcf06ed 0x137c16b88eb05ba 0xb760b9865f013a))))) (q (q (q (q (w 0xb7425b826f1111 0x9be284809d09be 0xb74137810f17a9 0x137c16b88eb02ea) (w 0x197c0b98049013a 0x3cc046812a8093 0x2760ff8d4c811b 0x183425485ff0ab1)) (q (w 0x14942118427013a 0x40c046800f09fa 0x12432f8bd5021a 0x23626d84e102e6) (w 0x223458a81891a79 0xa3c1788aff1a7e 0x117420083fd00de 0x1e84408882b0f92))) (q (q (w 0x12443b88590fea 0x148427c817d1a32 0x30aa024c65f02e6 0x13fc290409d81c2) (w 0x197c0b9808d02eb 0x197c0b9817483ff 0x9be084889082eb 0x115428c8c5707d6)) (q (w 0x2a9a16bc4db09c2 0x23216ec65f02e6 0xb740ba848305ae 0x13f463281fe811b) (w 0x5cc32f84df061e 0xd8c6a94175811a 0x216400a801907d6 0x11a20ffc45f18ae)))) (q (q (q (w 0x7fc024826b0faa 0x3464290817d09f2 0x5cc32f808d02ea 0x7ac27e8c648093) (w 0xd441be82410516 0xc2434c8a750f0e 0x1241528da506f2 0x12632f895f02e6)) (q (w 0x12432f82050679 0x1f243f18b06811b 0x5d60b9865f12be 0x2340ba83eb0679) (w 0x126024865f045a 0x13f429284231ab9 0x12632f81730092 0xbbc1168a990f5d))) (q (q (w 0x197c4af81730092 0x13c42d986508093 0x5d60cb8536811b 0x24aa0cbc30b11f9) (w 0xc0c09a41ff864e 0x96c22541358c4a 0x111c325424184b2 0x1b343af859c84b3)) (q (w 0xa2e330896084b7 0xb5e30587cb1c11 0xb5c3e6810b15b9 0x225a16bc2990c16) (w 0x1b0451088931a4a 0x2ce44218d8d0dae 0xb540da82d71022 0x223466487f50c16)))))) (q (q (q (q (q (w 0x2f9444b42dd956a 0xb7606a82dc85df 0x225c5f28a2d1085 0x1fd42b1815b1126) (w 0x1f744ab8ab1111a 0xb5c408860b156a 0xa8406a82d701e6 0xbba079c10705ba)) (q (w 0x271216ec8430c16 0x49c092806702b6 0xb74133819101e6 0x15ac3fa855d111a) (w 0x158c44982d71022 0x22aa079c957020e 0x155216bc0730bd2 0x315216ec183030e))) (q (q (w 0xa466f42ef8ade 0x5c4cf874c867b 0x2a7a1bbc013001a 0x145c3eb873d0d06) (w 0x584221846b03c6 0x1f4c3ef824509aa 0x18d431b80d50f9a 0xae466e8be70c5a)) (q (w 0x4c0c2895f056a 0x1c4a0c2c6090302 0x2ad438b856b02f2 0x2f9c30c87d30fbe) (w 0x6c147860919ba 0x340098719030a 0x29ea0c2c377002e 0x91610281830eaa)))) (q (q (q (w 0x1cd458e81850fcd 0x616009800d002e 0xedc2bd86550fcd 0x158c2aa85510b72) (w 0x6140c381830c0e 0x8da1bbc0130fc6 0x60c0098c830ad6 0x15a41b04237830e)) (q (w 0x181c10281870306 0xde62ae843486c3 0x9c38d836100a2 0xddc30382370fce) (w 0x60c3f181850f9e 0x3400b8205030e 0x167c5c841858026 0x60c0098cf4840b))) (q (q (w 0xbb427b4237830e 0xbae03482ea85db 0x151a1bbcc790725 0x38c003437d8b52) (w 0x26d2003c28f01b6 0xece0c381810ae2 0x1f9a1ddc42d02b1 0x1a621dfc60917ca)) (q (w 0x299a1e0c7b30612 0x34320c3c1870302 0xcc40c243cb90d6 0x91402882a687d3) (w 0x170c3f387e3077a 0x1461f487bb0772 0x1f8a122cbad0a19 0x5c028874b077e))))) (q (q (q (q (w 0xfa43dd8013001a 0xa9e32c895e80a3 0x4c006801710e1 0x170c02887c706c2) (w 0x14630383788027 0x12ba1b0c1091315 0xd9c1b283798212 0x182443843bd8026)) (q (w 0x1be41d143bd877a 0x153c12485c0877f 0x25405c43e98aaa 0x1ce4663829087d7) (w 0xf8c1de836706c6 0xfee00983e707be 0xf8c1de82910e71 0xff600983e707be))) (q (q (w 0x1d34305862b12c1 0x101e1b4828d051e 0xf7c0bc8d691691 0x10d600983e707c6) (w 0x10d45b88575018d 0xff42498739080e 0xa941b3836306d2 0xf8c1fd8d0f03a2)) (q (w 0x21c400983e707be 0xf7c1f183e70d1a 0x22c1ea40c78026 0x31c38987af0afe) (w 0xf9c346836506c6 0x31e00983df07c6 0xd8c39c8acd0521 0xf8c1f383bd06ce)))) (q (q (q (w 0x6c148c01307be 0x15ac1f440c7818e 0xd941b485c30c0e 0x1ce21fdc01307c6) (w 0xf8c1de8b83004e 0xff600983e707be 0x1ce210dc21b15b1 0x181c1f4855d0046)) (q (w 0xee41b283690b86 0x2e0c1fd83fd0e36 0xf9c1ef83e3077a 0x1602063c0c70026) (w 0xfee2ac854f038e 0x42063c0c710e1 0x125a1fec50102d2 0x42c3a5440781da))) (q (q (w 0x14fc24b44358202 0x111e15e843b98f2 0x121a225c16314c5 0x114e48d88d51232) (w 0x48a1bbc3771599 0x10c14444558762 0x117e2d085408513 0x112a1e5c2670795)) (q (w 0xa22230c445149e 0x11ce076803515ee 0x121627684391219 0x12266cf829f0415) (w 0x12bc25f842908c5 0x12a630684771122 0x12f61e18b770a19 0x322202fc05f1755)))))))) (q (q (q (q (q (q (w 0xe1420344c78cc2 0x11ec0748494870b 0x125c28d8c3e880f 0x14445d44f7985e) (w 0x201457984d9065a 0x1d414686010622 0x4a416a82cf00f2 0xbec330860b1526)) (q (w 0x120c35285090cca 0x39c39c896119b6 0x1460b4835b01da 0x644196cab51175) (w 0xbec132815d066e 0x199461d43378632 0x1d440287ab066e 0x39c35287390bc2))) (q (q (w 0x4a40928ab101aa 0x1424241835b02d2 0x39c39c8105066f 0x2ada27cc35b01da) (w 0x143e28488cb028a 0x1364196451986b6 0x4aa292c28f04ce 0x3fc299c1690bc2)) (q (w 0x14fe1ad84f9066e 0x146440282fb0a49 0x14661ad83190a7e 0x146441d80511b75) (w 0x335c299405186b6 0x1443528821083e 0x240a28cc48306b6 0x217c1c987370a36)))) (q (q (q (w 0x17dc63c8495159a 0x208453c85190bea 0x120c1ad80510d4a 0x33421d8cca8727) (w 0x30040958363079e 0x1254566851b024a 0x2ffc28d849a879f 0xd9c5128ccb1802)) (q (w 0xf3e1e7860308f6 0xf3c2398ce309ed 0xe4c31986070c32 0x120c02888210d4a) (w 0x1a4a028c35b0fce 0x13e419b84971802 0x185c41d8b110bea 0x214c332896102e6))) (q (q (w 0x14241ad87e700a2 0xbec070842080a3 0xe4e08184ae866f 0x20844af805104a9) (w 0xf3e40a88210cae 0xee43ee8ab50045 0x208424e82551506 0x954084881284ab)) (q (w 0x39c1da801a8843 0x31ac2668969185e 0x208423b8421095e 0x6e12a88130c12) (w 0x1a8c2ca82eb1589 0x307440b89d903c6 0x1cfc2d885b30e12 0x99c28b8bf7142a))))) (q (q (q (q (w 0x13545ab881d0886 0x20240b0801b1022 0xee4410881917ca 0x95440986091506) (w 0x2e8a00dc7dd0fd2 0x6c1e742558d5e 0xbae22489aa8037 0x193a1e7c295027d)) (q (w 0x2ada210c1dd0586 0x2c1c3c344738cc6 0x130c302427584ea 0x32606280c9095a) (w 0x130425480cd0c09 0x11dc0648495092e 0x1152064c52d0c1a 0x16846de40cd8c1a))) (q (q (w 0x322254c46308ab 0x184425940c98016 0x42465a44c18236 0x182405344c38c12) (w 0x13362738d5c814f 0x23fa13ac65d04e9 0x9242aa44f78212 0x18341d5852d0abe)) (q (w 0x1ec1e942498b82 0x13e60428bec87a7 0x28ca28ccc070ec9 0x156c066451b86da) (w 0x8e611c864e819b 0xf0c1e4804d0745 0x13c421c850c8a4b 0x89e11380948a67)))) (q (q (q (w 0xb5229fc3b518a5 0x151e30882a1022a 0x1b2a2b2c0ed161d 0x26ec4f94235846a) (w 0x246c3a386db01c2 0x9342e0456b8e7a 0xb3627782cc8adf 0x1ef407e80c10559)) (q (w 0xc6414786e30dae 0x183c1d78d9c8af7 0x150c1148a088aff 0x1ae42af852d0356) (w 0xb622c0c52d0356 0x183c0e58711049a 0xb8e17186808b0f 0x32c17180cf15d9))) (q (q (w 0x1a040628aec8197 0x32c30282e505d2 0x31614c852d0c1e 0x8a415d80e90b01) (w 0x72c10581ab0a86 0x5c00582990a5a 0xa645f4400b818a 0xaea065c60f0016)) (q (w 0x33e0d585430452 0x32c0678ae50415 0x5c062800b0aa2 0x2e14c852d0c1e) (w 0x6b409c8abf15c5 0x82c2408af4802f 0x2afc2d183e50576 0x6b409c8543076e)))))) (q (q (q (w 0x8143ef40c58012 0x1f9c065c1810026 0x162c182820a81d3 0x2afc1c680cf0576) (w 0x4e406285450a86 0x60c0e68365035a 0x183c2a8854f0e22 0x31600582990a5a)) (q (w 0x10455f857f06c5 0x14b40d580cf0a8a 0x1f6a067c00b0532 0x14b430781cd150e) (w 0x18a443841838532 0xfa42a082298ba6 0x60c1b283e306c6 0x314005852d0c1e))) (w 0x3a414c852d002e 0x2f 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,11438305431822816051219),(2,1491011),(3,6287759928510883833112947195027462),(5,1044961019913740435),(7,119860593524869),(8,122059683528839),(9,1335409),(10,119860593524871),(11,8560320692177872543925),(12,119860593524883),(13,16711581748),(16,1603340847749865477),(17,9335079439123485098071),(19,16979255381),(21,99136086609449548123275269),(22,954878033323925636),(23,15089945617330784911409),(24,1153060607929049248),(25,124807321936022),(29,51177428023221085793878941840464576518),(34,136349240819719),(36,139103322169537),(40,16711950549),(41,15385039461171861790725),(42,122060220211335),(45,28412155116929533650141204),(46,8191250689517230932103),(47,74357498213472275128451223),(53,118211594494135),(57,30528992889953937791459348),(59,11437373169107428777991),(62,110512261333127),(64,7859249834636969386117),(70,1720437186572705854),(71,117111478468741),(73,869299743725289634),(75,26297162171439285639913479),(76,1216014784571498502),(78,1387155418501275701),(83,1121518367436087494),(84,1052283189273656539128162230280),(85,29319919442339124560035857),(86,135252212621460),(89,9076816015442052505743),(99,80273342496881),(100,8449595192289164279955),(101,16980418723),(102,132506520838351),(103,70126147101297989572206754),(104,633901773527669425848631042248),(121,136903426236500),(126,93702007797182400056147986),(136,30528955906382802507399209),(137,999917325649076356),(139,9187586552425203687574),(140,136353871487108),(145,9076883579334014132422),(152,102770058275970783923052564),(153,1117009817723478079),(154,9334921800491271078035),(156,8560320698774204096645),(158,3023159),(159,2150098843603716459575852614696964),(161,15385071001762416369684),(162,1157563659410341984),(169,130857253396681),(171,70126147137343280272277672),(181,7121298999747663904913),(186,13134568224772871004165),(187,421967749017621098016838501415330152333316),(188,34155881083301065054896169),(189,12986944728737795022865),(190,1153045214430617760),(191,566270736901416364769259093007617982070825),(194,1573027),(195,127558718431395),(203,1139516821416157346),(205,10773132750418941878293),(206,10773348923201055662084),(212,484618917284410936155224662267531169546244),(215,810742502202318980),(216,1026915284316102788),(217,596741507091464576815783280772),(221,2150185499406392658225450214268934),(222,30527885995226527219130400),(231,819750800968704134),(233,3300664114626700120080608365352217005864927236),(235,74357719601438150570131624),(237,210474592351280099663320088581),(239,6247244631740855145399419461246982),(241,34155881083312062117519425),(244,34156139261156903927382064),(245,1139547060267884750),(246,125906363785349),(252,5111761501465225093730987721425028),(253,132505044328614),(255,968380035039117462),(258,139104396026020),(259,1139536062601142440),(261,102266259734690),(264,7464206541841843005539712053641282),(265,1603336999258267693),(268,13577312588992682000429),(269,1031448572636569773),(271,9335178522162772713645),(272,756683909819277361),(275,112162870763652),(276,596759340998076893261556924548),(278,1153060607929049303),(279,11437229051170506792998),(280,210014908588079),(281,1324092927747874822),(282,14905469169393964777511),(283,1108013066044899491),(284,14094960856855441293390),(285,279803768023152502811975254024),(286,10957820895027448496164),(288,17614096561584327188257083269163917359),(289,131957436039345),(290,29319919527918515213860884),(291,1107986125795016852),(292,8855513641600037798089),(293,67102983767830900373586054),(296,4543789646985258791548578461524104),(298,10810269462086988431426),(300,911223011752752159996109987857),(301,32947139744644019507281964),(305,34156213124710336557350944),(309,1139543211977121952),(311,122060220416132),(313,12953510054),(314,9335137994714264248482),(316,76473634906643487004221587),(319,1085473625552068770),(324,120960574595205),(325,136905372737719),(328,815231805896556657),(329,1085495068713214127),(339,139104932782273),(345,1108018014652588233),(352,135252212474006),(358,15238595925285077114912),(359,104465886920854),(360,136353737269397),(363,102762421292392473237463060),(366,135255501095075),(367,464162762779548216780274188943100154626054),(368,126035017979635242799349786),(371,279807395833728110513388732462),(373,12987016787982040137745),(374,262472306053458114634320543810),(375,616566985794377865346520776836),(384,1008923427472842921),(387,16644235396),(391,9335065932723455115348),(393,122113314174702019078856736),(395,118211594469559),(400,8412530547011919986836),(405,105015642783906),(406,16913473636),(407,8818476017921362755734),(409,62568921720526574835605640),(410,8458527442285725207711897794977828),(411,3468370727564011282480),(414,163421989308510951146799644678),(417,1080956279209861169),(420,1720437186371412047),(425,9335137974922249576610),(428,67),(429,139104932864213),(430,188022797295683),(432,15101255878),(433,887298196832829572),(434,896305396087570564),(435,950348591616016516),(436,124804368744580),(443,68916630976875148285739140),(444,135254360342726),(445,59152937974807478921969945592753242158),(446,9335083949870273822884),(450,117112082866309),(451,1139547059999383758),(453,33854018603818425759678508),(456,9335183041157240832201),(457,1108003719927611539),(458,136904567234743),(459,70126110207819738898301060),(463,508954591950872624),(464,139104865665236),(465,1468220762757849094),(473,1085493418573504675),(475,963883583378350214),(477,8191286723264065568918),(478,968354193227153521),(479,1751947539282190342),(480,139101174259764),(482,1819512527668027438),(485,279807697917532493240246542368),(486,15100878983),(487,2150098842696874520912291057254404),(489,936859236700815495),(491,1044949476249747591),(493,15053020595190753755202),(495,923326993851793540),(497,932334193106534532),(499,986377388634980484),(500,9076879075734185427142),(501,515044718053547153251739172996),(503,1878056575655616589),(504,1585320401457225760),(505,77380587593326033643094178),(507,59152937974807478921969944492704645156),(508,3579060210200840953878),(509,5030646720749273526235978194796727),(510,15101190279),(515,120960574726291),(516,15101255842),(517,15237834854881672486934),(518,945889562248423569864027463742),(520,136905372737705),(521,508954591950872584),(522,945889561731320217217093918742),(523,32038674249289998237229062),(524,1022572325841053055845149097988),(525,1860048774350102601),(527,136905708085417),(528,7748613365973900780923159406895112),(538,963870935705747542),(541,8597142120531425009812),(543,65804249997893968256935446047940362281),(547,70427788251393435224154260),(549,11806353092076122742801),(553,126034243351505880654315556),(554,132506520756420),(557,1117025213370474697),(559,8892375604550803497156),(560,240188175608732311526922518545),(561,1031444175731146949),(562,869295344940499094),(569,16712081601),(578,29319661214948090383171606),(580,74356059173766546995822742),(591,3579060199205053571094),(594,1031441426817859781),(596,8892362087703735025869),(597,122060220711062),(600,119859049816219),(602,15054263590886797008958),(603,139100301295703),(606,7140220334136456463097944043233348),(608,999917328870719671),(609,136904097620183),(611,136905372770529),(612,619044981234851520566003335322),(614,14430027871),(616,1540282755714834454),(617,188022595969046),(620,250083535267882063511752671273),(633,106389641527145023242772501),(634,1540282755446136851),(635,14429986952),(636,950370033166598281),(642,118211393142934),(647,138555177050224),(652,58337681405931213307429009),(653,12544222866021097775177),(654,9445818456959444811983),(657,980554900497293909559706402848),(658,99143944872889204607623236),(661,139104932864201),(665,1585320401323024457),(668,13134536697924534214661),(670,119687567306487366479626277),(671,118211594076295),(675,118209782268051),(681,130857454583974),(683,2398346975800010866710),(690,117112082342021),(693,1589824000480477237),(695,131957436039359),(701,128156393656200980802740260),(703,1044959371854274695),(707,8560320675133160546454),(709,1135039063399170220),(710,1396146124611772457),(711,8412674664949647474820),(712,138555311235258),(716,279803768797938281253037219872),(717,1639371844329504812),(722,9335178533710396661980),(726,140752589545673),(727,28412966877254317213392918),(731,14094960851356675104846),(734,39216871107069651019518920144669016232),(739,7121289989798019383441),(741,30527775301251286213984297),(742,65894242622850078675615876),(748,48362567078052397775659044),(751,4442283510990026350577335271522436),(752,138549807693961),(759,1945622115810689074),(777,12101951383607364100113),(787,9076816018191838306482),(792,11363649245956488470569),(798,9445872500154369171649),(809,1080981018557595760),(818,141303955062848),(822,8412674663849934520452),(823,2292187139941215097370564656316460),(824,9335137974922786513058),(825,1787965337157812228),(826,1585320400316342304),(828,1823994134176776196),(829,3318039),(830,1842008532686258180),(831,15385071001765033975876),(834,1544786353395785750),(835,1441187618040913952),(836,14499618272979467206722),(837,8117526769664624165012),(840,3318025),(842,3318031),(843,1842015131635146758),(845,3547409),(846,3186967),(848,3252503),(849,99136086627477144262221829),(851,3350807),(852,3416349),(853,3547421),(858,3252519),(863,3547433),(864,3481897),(865,1441187617906696224),(866,3547447),(867,14942340130748496445506),(868,1783483730447679532),(869,1819512527466643500),(870,1842030525603495980),(871,144295842350401367136460660665649945714694),(874,616563354736693372075884658736),(877,3547445),(878,34155880939180379420876841),(880,12953510024),(882,14647106643980540108804),(883,243207025671061508),(884,1121518367436087446),(885,9076883579333812543654),(891,3547457),(893,8412530547011919970436),(894,8449626716386238996644),(895,3252551),(896,3318087),(900,3449161),(901,3481929),(902,110512261300374),(906,14610298737421724516418),(910,65894242622850079749456006),(912,9335097462319832473764),(914,3514709),(920,141304224686144),(924,138548264091780),(929,1044947826982305928),(930,3578961118363849736228),(932,1080944183911415920),(934,819735405523927094),(937,3481957),(940,33853944744784538091667500),(941,1008886589873487968),(945,2150158270771006118245676999884844),(951,3481969),(955,12986944727637813633041),(958,15385039458423552778281),(959,3449129),(961,64987511220506084351533190),(964,8412530547011919970441),(983,136354073264332),(984,512560070679870683213390626860),(986,92919471177861),(988,14430052499),(990,1396151622304178198),(992,8412620620654405927060),(994,995412079304810661),(996,9445872500153832145056),(998,99515802632276),(1002,1153060607123661005),(1005,1044959371652948134),(1006,2039977),(1008,118210789040294),(1010,8117526758669507674244),(1023,999917325649182870),(1030,51509734935509093791522631834990166022),(1037,122060220416160),(1042,4058720597062372016160),(1062,13577312604386918735920),(1066,15237433991081509568534),(1069,983027757818548728225922727940),(1078,3468379745758382317590),(1080,136349240836228),(1088,11806767449630455611433),(1096,999917325649100932),(1103,11363649245956354228265),(1123,2150098845719447346883892655210500),(1127,1107989974220185750),(1129,210013029818430),(1130,3416421),(1131,3383639),(1133,3383607),(1136,130857454428326),(1137,12544240884268099248148),(1138,1589822349669490710),(1140,1540282755446104086),(1142,1531274456680013844),(1143,3383679),(1144,116558367064148),(1145,194071185047614),(1147,1157564209166024768),(1149,15100723336),(1150,106115691282594),(1151,12953239688),(1152,120960574963893),(1153,140754200109225),(1157,869296994543542434),(1158,29319919505397767626555414),(1159,3137889),(1160,8597151127729539006614),(1161,4501428928088392564768),(1162,64987179143083960426365063),(1163,2548021),(1165,3416405),(1166,29319919527918515348176916),(1167,8707894651363880632489),(1169,3514721),(1170,2892097),(1171,1445708813008764960),(1172,240188780329896536974230421536),(1174,70126110207819738898407560),(1175,118211594494102),(1176,25692699239112873404039188),(1177,135255031472338),(1178,14094852763866106617878),(1180,1008885487811174433),(1181,1139527817807634633),(1184,1720442134173589559),(1186,4058707070319363227680),(1187,16912670852),(1188,2629943),(1189,135802303979668),(1191,250093207855174734044971270217),(1192,9445818456959310438560),(1194,120960709206212),(1195,16712007863),(1196,136349441753140),(1198,262470492037476332793191841836),(1199,17181909207),(1200,17181909175),(1201,117110606307475),(1202,7933005284632488460420),(1204,120960709206164),(1208,29319919473864323361013792),(1209,105015844151461),(1210,3416373),(1218,29319845709414273399390228),(1222,210013231210558),(1223,116010759012502),(1225,9445872500154973159629),(1229,14094852755069543628822),(1230,1860038328989499414),(1232,2398346975799809458208),(1233,279804976653788186213557207060),(1234,1441205211435073591),(1235,2398346975800010735636),(1236,110510986133649),(1238,1396151622304153638),(1239,1445681871416770568),(1241,67707742001203571661652110),(1243,1540284404713799750),(1244,1860096054021251154),(1246,2040040),(1247,16711737511),(1249,3137879),(1251,2892105),(1252,29319845686892427106058248),(1255,1855529780083335218),(1256,76171182117838041390874820),(1257,1139514621721690274),(1258,1387141674270367780),(1259,100617461989524),(1261,2793801),(1262,9335097462319832735945),(1264,1396149973036736550),(1265,1441205211435089968),(1266,118211795820694),(1267,4501442454832206561312),(1269,28412966863738020437499911),(1270,10920927384338698674214),(1271,9335065932723052347456),(1273,1531277205324841013),(1274,13134568224770857803817),(1275,29319919527907518889558048),(1276,8412616123095850721344),(1277,1540282755446382662),(1281,12544240884268099321929),(1283,8412616117598292582454),(1284,103366375415972),(1285,12101573072442572193800),(1286,29319845686892426971840520),(1287,262470492037476332793527459884),(1288,1153027619626958993),(1291,279804977834523939713378205728),(1292,12101519022650443767878),(1293,3579051200253008281620),(1294,279803768724205352552310767636),(1295,32644723813294625893433412),(1296,89464680070542517336350758),(1297,103366375415941),(1298,99517749108884),(1300,1860038327513047062),(1301,900799097895395409),(1306,1540284404713824326),(1308,963883583378350223),(1311,11806425149669690908704),(1312,8560320698775009263749),(1313,9298280544712867446976),(1314,10920927384338228887560),(1316,1031445275242299525),(1317,963862685744357416),(1320,29319845686888028522807328),(1321,29319587432470996589084704),(1324,4868332964281059952614886513688712),(1326,16175145032),(1327,122060220833975),(1333,118211795779732),(1334,136901949841586),(1335,103366241173637),(1336,1026924081684324520),(1338,1153060604975915181),(1339,123314344747336099095494722),(1341,136904567210150),(1343,118210789040275),(1344,869298644079460514),(1348,131957435981998),(1350,11363649242107861958661),(1351,16712122569),(1353,11208491143),(1354,99517749002373),(1360,9445818439364976591008),(1368,10738647173),(1369,16712122597),(1370,2040037),(1373,29319919527915765965029384),(1375,70126147164364328548991125),(1376,9335137974922383736992),(1377,12282380463),(1378,12101573072442572177416),(1380,1108013066849689735),(1382,117112082825397),(1383,124807187701924),(1384,12101573059248096878609),(1385,124806717800596),(1386,118211795779765),(1391,1116971880008785961),(1395,1107986125795221654),(1397,104465887019183),(1399,1044949476249239687),(1401,1080943079768596521),(1405,2064553),(1410,1139534415078768788),(1411,1139516821281816738),(1419,1135032463845400645),(1420,77380144848956864553672879),(1421,16712007895),(1422,2040009),(1423,126037453485803870320500804),(1427,869296994543485073),(1429,11806425149670160670752),(1432,1116998822943662096),(1434,436899197338763296),(1437,1117010918041362486),(1438,193520556793888),(1439,29319919527918514005606420),(1442,990909030104211589),(1443,136354408882380),(1444,981897982156210240),(1447,3136239256746529800214),(1448,1585329197751713809),(1450,3468280652822214918176),(1451,16980582641),(1452,12101501001654058950673),(1457,1603336998922854436),(1459,210013029621815),(1463,108312969494662),(1464,1026940575633997924),(1465,653661659850430338636724617220),(1470,15101255827),(1473,981902380337037398),(1474,9445602263833748308143),(1477,19647332181198188725927944),(1478,136353669718109),(1479,1139540462862303419),(1480,132506990715044),(1482,1085485721656565896),(1483,8412674679794329354372),(1486,8412697195593711812805),(1487,68916815457832183499653268),(1488,14942340134597927993410),(1491,29319919527907518755242016),(1492,122060220735638),(1493,74357498213472275128451206),(1495,1044949476249747589),(1497,29319919527918515347783700),(1498,15089819494550180372486),(1499,1013429776953188487),(1501,106397573627092320303743008),(1502,633901772974109457307273543840),(1504,1112516666678870180),(1508,74356280534697629862477956),(1509,139104933036257),(1510,110513066606725),(1511,139104932864183),(1512,1139534415078654100),(1516,100617260548231),(1520,1603411766250586180),(1521,99516540919941),(1522,139104933036225),(1525,13577312604388260708369),(1527,136905708314825),(1528,136905708314793),(1529,10738532487),(1530,1187975),(1531,34156213124709237045723168),(1532,82473305383045),(1533,118208238592135),(1534,66796730625444760787353622),(1536,10738630791),(1537,9335178527112722612397),(1540,8892375604550803300525),(1541,3579091735398232604692),(1542,3579060210201847668789),(1545,30528513261094473547677716),(1546,136905037226180),(1547,1108003720128938134),(1548,1121522214585688199),(1549,5192923327529483695823358783897632),(1550,16712057061),(1551,17181909221),(1554,1031445275242807497),(1556,262470492295739760873408970758),(1558,1441205211435089980),(1559,120960574963845),(1560,99516540821555),(1561,887312492832915590),(1565,2097401),(1571,1441205211435032629),(1576,12953239700),(1580,110512261218452),(1582,8449599694789078581381),(1583,125908377215123),(1587,2924853),(1589,1108003719927685270),(1591,1855516035382657044),(1593,1139528917520588948),(1595,17181909193),(1596,117112082899092),(1597,19647332235249081641074710),(1598,11806208975237504303121),(1600,9187496480434132795560),(1602,9335137996365948010660),(1603,574473397570472581674774593668),(1607,869298093988085922),(1608,1044945627622998151),(1610,1031445275242733749),(1612,87970996723721),(1614,118209648001171),(1615,936859236700815493),(1616,2398355981899552522260),(1617,1387155418836820021),(1619,3969679664935280474793129573946818688950059052),(1620,136349106315297),(1622,120960709206197),(1623,135254628819094),(1624,15100706952),(1626,1108007568822427798),(1628,70126147096801536703266948),(1629,110511657238663),(1630,110513200824455),(1631,911200342696493439755529879600),(1633,9335137994716412084412),(1637,117110136520868),(1638,13221675141),(1639,118209782030471),(1642,13134536697925339783204),(1644,1108003718115508390),(1645,1121520014555537540),(1646,139104932864215),(1647,19948973304261589440970756),(1648,16980582625),(1649,116010624778388),(1654,1121523864859746468),(1656,1031430430090764457),(1659,761196308023378055),(1661,2040049),(1663,2150145887743171664255145149112326),(1664,1585320401323090000),(1665,1248986025796747394734326425294449235749904430),(1668,1135017066924613713),(1670,13577312605487772540976),(1672,262470492037476332790507159556),(1674,11363649242107862130708),(1679,118211661512887),(1683,120960574890117),(1687,10920927384338698674184),(1688,10738622600),(1689,2150158273491163044391432973639684),(1691,118210252169382),(1692,117108726890629),(1693,1391638675888308232),(1695,30527590802285351592599560),(1697,89464237222577361335427089),(1700,12148015251),(1701,117108727005331),(1703,210014103412795),(1704,1441187619047645232),(1706,999917327058518166),(1708,15089914069593136472110),(1709,1472713363241877508),(1710,14899929286),(1711,135802303979684),(1712,117110606307506),(1717,12987016787981905879113),(1721,14610330274165867102252),(1723,6247244621162532862840330308976646),(1724,1585320401323032641),(1726,117108055801989),(1727,12987016787982040137801),(1728,126037453485803870320500809),(1729,11806353092076256960529),(1731,17614319690372888063741565640026431525),(1740,1387137825308483604),(1742,9076843043636752343175),(1744,1333091880732368901),(1750,10738630679),(1752,7305658333200229924999),(1753,14610330271413866733609),(1757,15100993684),(1758,132506990715076),(1761,13577312604387119996969),(1763,1135017619163971735),(1765,138553096519884),(1766,15385039471619370270793),(1768,1085493417432424617),(1770,14905446628856040955950),(1775,11363649248705133297709),(1778,1720442135448633391),(1790,1139543209829392546)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2692195 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c3ef83b3046d 0x118c22f8014818b 0xb64174860508f2 0xa642a683b700c2) (w 0x14b41498c090416 0x16e43078017018a 0x1514520836281d3 0x6b42cf87388307)) (q (w 0x3a42aa81cd0306 0x5c062852d0016 0x60c5b785410c1e 0x14b40748555039a) (w 0x183c00b80c50016 0xd940d6818281d3 0x14b42a8854f039a 0x183c00b80c50016))) (q (q (w 0xa4e0638748846f 0x2a22171c183035a 0x7343ed80610b0e 0x2c14c852d05c6) (w 0x8dc3078017018a 0x15042ea83d085c7 0x15fc09c838306ca 0x31411b82e301d2)) (q (w 0x2c296860f002e 0x60c5b78ad4802f 0x31629680170016 0x82406585911959) (w 0x5c23b8605018a 0x316307852d0532 0x32e30783b51b39 0x3c18285b90b15)))) (q (q (q (w 0x2dbc1c682bb0a86 0x3a629683630082 0x6b41de82290e91 0x189c07485450a82) (w 0xb740e580cf0416 0xa6430785550a9e 0x5c06580c50016 0x18bc2c540e98a5a)) (q (w 0x82c30281cb0dd6 0xaec007862708fa 0x15142a18abf071a 0x183c0678365035a) (w 0x32c062800b0532 0x3a41d883ab0a5a 0x61c643400b802e 0xeac005800d0302))) (q (q (w 0x5c06580c501d2 0x4c3ef400b8a5a 0x3c1c6837c801b 0x10bc2b74013835a) (w 0x3160858bd8802f 0x33e3078101048d 0xa640f680c50525 0x33c005c00b0ab6)) (q (w 0x33c072800a819f 0x1fd401387f68017 0x3a62318540819f 0x4e64fd89c31281) (w 0x60e07380ed07c5 0x21c20c3c29f12e5 0x2ef2104c0e701da 0x5b60b683090cbe))))) (q (q (q (q (w 0x8a61ee83e10a0d 0x167c6de87c50409 0xb1c11982c8840b 0x8de1d883608467) (w 0xc3a16ec3b30019 0x43c21a42e389be 0xba628184c285cb 0x4d208dc11b03fd)) (q (w 0x156c09141358646 0x7fe23f83928247 0x96a187c65d07e5 0x16141c5425b8b06) (w 0xdf608385c68647 0x12121bbc0ef06ed 0xdcc229438b8736 0xe4e1ae885a871b))) (q (q (w 0xfea0fec1fd0481 0x38c0ed42418c1e 0x58e0b1846083b7 0x6a20fec1fd1a05) (w 0xd6400341a986ba 0xd766f286ca800f 0x11521d9c0e11041 0x8fc0eb43818702)) (q (w 0xa4a0ebc5db0aa2 0xc5c3a6423f801e 0x185218bc36506ce 0x7621dec57d0cc6) (w 0x4343ad422f845e 0x3ac15e43e18206 0x69401681d687cb 0x14b4306854f035a)))) (q (q (q (w 0xb62ad8dbd1722 0x32820ebc15d18f9 0x56c0b9885301c2 0x14444b43f3851e) (w 0x10d63ee880487f7 0x155a229c2fb18f5 0x2b44287445585f6 0x1c8c03a870b0f56)) (q (w 0x354072848d0e72 0x3d447d8ab1024a 0x6c55a8b1710da 0xc6427383b9086a) (w 0x128222fc46d02d2 0x273c46b88ef096a 0x14046e583ed0632 0x27ac07b867d09f6))) (q (q (w 0xa3c0ed887309ce 0x16bc21a846d08be 0x117e1fd84e708be 0x2ad43848b170791) (w 0xee421b833f0de2 0x10d4132806f0632 0x11f60b4851e88c3 0x1bbc48d8a030659)) (q (w 0x9942368319067e 0x14444b847d0996 0x225c230843508be 0x1ce2028c15d00a2) (w 0x5c45f18bf51a92 0x11f2028c0510f56 0x132c60a89d10802 0x157424688ed06d6)))))) (q (q (q (q (q (w 0xecc16f852d098e 0x25c43988c501ee 0x10d42368821051e 0xa3c22f8b4f1176) (w 0x166a0b8c0511042 0x377c4fa81d316c6 0x23543be838d0d82 0x231436f86e312ea)) (q (w 0xdcc0c8828f10e6 0xb7c6d687bc85bf 0x35406d8bb50ebe 0x5c40c883731262) (w 0xa3c04b81db02d2 0x21cc23680511042 0x1ce2028c3fb086a 0x115441d40979562))) (q (q (w 0x25e65e809681b7 0x221c02881091149 0x30ec28486651b8e 0x336c14c8a9482e3) (w 0x5c441d41db8036 0x5c60b4801b03b6 0x3d40b8810701b5 0x30ec332814504ce)) (q (w 0xcda06dc4350a12 0x1ce423f84ad09ce 0x199418c843504ce 0x36c2848c3b028a) (w 0x4a20b8cab10c12 0x199418c83f301b6 0x5c20edc5091876 0x36c0ed836100b2)))) (q (q (q (w 0x30ec332831907e6 0x172c45d41718a12 0xc64147843504ce 0x142461d81450cca) (w 0x144443860717de 0x30ec3328171114a 0xa342e541718a12 0x99c16782d50622)) (q (w 0x142461d8665028a 0xe5445d860b086a 0x1bcc1338d5083b7 0x76c0da8a210d82) (w 0x19941ca88bb086a 0x76e2848c3b028a 0xb4c1508169012d 0x25e30581db0622))) (q (q (w 0x5a45588a930e71 0xc4416982cf0542 0x2c5c0c8893083b7 0xa342368c191176) (w 0x16466782d5114a 0x354094860b00ae 0x26bc19c42df824a 0xa8416a82fb036a)) (q (w 0x2ac403382df0e72 0x5a430582670252 0x20ec305809703b6 0x30ec332814502e2) (w 0x25e06d84350a12 0x3ac39c805711f5 0xa6412382d501ca 0x25c00d80db0c16))))) (q (q (q (q (w 0x1441b088a4828b 0x1ce402c807b110e 0x4a40928ab101ca 0x6c0a2883b02d2) (w 0x142433280db012e 0x24c2028c3fb1876 0xa8453640979826 0x51602888cc81b7)) (q (w 0x5c607580e50e71 0x23340a2866918ed 0xedc03089b283b7 0x2a2421580b3049a) (w 0xf7400481f880c3 0x2ce29683e91756 0x1884362813f1359 0x28d409c87330bce))) (q (q (w 0x12d209cc3f901ee 0x253c38f843d11de 0x4e41cd8a771406 0x11b40c9818d0cfa) (w 0xfe407b80f90632 0x64e67d88cc8273 0x253c11e86cf03c1 0xe7c45d8b170272)) (q (w 0x3e407b84430daa 0x13bc1fc8319110e 0x2314198826703b6 0x514458846d10e6) (w 0x64c46588cd100a 0x76e221894e8273 0x11b40ed8a8f110d 0x22ec0c988cb0c0e)))) (q (q (q (w 0x51445888cd09de 0x76e0a288b109aa 0x214c059816700c1 0x120c24e8b1d0272) (w 0x15740c98607057e 0x23340ed8c1d0a5a 0x35ac4434061828a 0x27cc48d8b1d0e7a)) (q (w 0x514458846d09aa 0x29b2059c8cb119a 0x233400d8299064e 0x214c030883b0166) (w 0x2ce42988cd08e6 0x182c30c85631199 0x4e646680611076 0x1d4c0bf852919a9))) (q (q (w 0xdcc0c887231236 0x20ec4b088cc82ff 0x2cc198866900c2 0x18657d81450272) (w 0x251c2b286031529 0x4e6092812b0167 0x40e08681030e71 0x2ad41bb86030cd9)) (q (w 0x2cc0924145963a 0x22c407781691962 0x4e607781388167 0xc4c05786950131) (w 0x1d1c37b869b1b06 0x9944868515073a 0x3424277806f0716 0x1eac42988c5110e))))))) (q (q (q (q (q (q (w 0x5940ad80b3163a 0x2014083883b01ea 0x59c08488a515f6 0x338a04cc8cd0272) (w 0x5140778565006a 0x2bec04c8127119a 0x3945e4409981de 0x2452059c29901d6)) (q (w 0x69449681e7029a 0xeb4255870d0116 0x229408180e50e72 0x3ac04c889700c2) (w 0x22940848c588273 0x51604c889700c2 0x3ac072807d0e71 0x40a03ec1450272))) (q (q (w 0x19a40b381250f6a 0x14458d895f0afa 0x225c03088a5119a 0x2c5c50e41398132) (w 0x15f42bb84d51196 0x22940288b1b1162 0x221c04c889700c2 0x233409c80d500fa)) (q (w 0x11c4614407d82b6 0x1f4094414588de 0x3ac07281030bc2 0x225c03088a50272) (w 0x514245407d8132 0x43465d41038922 0x51626a88968273 0x2eca0a6c18d19a9)))) (q (q (q (w 0x12bc273815f08d6 0x16402a87ab09aa 0x4a406a817100ea 0x1444588609024a) (w 0x225c03088a5119a 0x18445281090132 0x2c5a0b8c099112e 0x34240378a0d156a)) (q (w 0x201426a81650f56 0x22c40b8815b00fa 0x221c04c889700a2 0x1bdc33c831280fb) (w 0x145c506874700d2 0x2c7403e88cc8133 0x248c166407d919a 0x290a0b8c6ed0dea))) (q (q (w 0x14520c9c60719f6 0x283c6f241db8872 0x6c40f41e792ba 0x4241dd89ee8037) (w 0x109400841f98092 0x2ec05a840308ce 0x9fa008c09b00ea 0xa0c184827514e2)) (q (w 0x1b1435f822e816b 0x33c400d422f836e 0x136c2708b82847b 0x9d6184801a849b) (w 0xb1c6d080c103a5 0x1bc446d81430efe 0xc6413386ed0dde 0x110c5b94143851e))))) (q (q (q (q (w 0x7846e181b90042 0x1b043a9876f03b2 0x21740a1833f0af6 0x375433d86910322) (w 0xc64133828f09b2 0x3452010c6dd113a 0x1b1436d82c70182 0x16cc173898d0f26)) (q (w 0xbcc0e98b731a1a 0xa3c26c8dd50d22 0x6e40f086dd0632 0x3060c8826703b2) (w 0x368407e89171519 0x1b043b780c10002 0x19ec0c8885d0af6 0x99c14784d91baa))) (q (q (w 0x8436e889d0632 0x23bc4c682e68003 0xcfc4a286ed0b66 0x842ca8ba10002) (w 0x1b7426c82f31baa 0x99c42e889d051e 0xbd417040018632 0x188407e80c30043)) (q (w 0x26b416381b705ce 0x1a2434f88db0dde 0x23444e885d131a 0x99c19f86ed11de) (w 0xd72060c5950632 0x1b1c06085e7052a 0x217444e898d011a 0x1bb447785970b2a)))) (q (q (q (w 0x23618c8267067e 0x4fc33c80691715 0x1b2c29588790a72 0xa5c14a8de51146) (w 0x217444e85e70bd6 0x1bb447788a50b2e 0x99c19f86ef11aa 0x14c41e140c18632)) (q (w 0x25741d184b90bde 0x193c326841d0b8a 0x23bc37b859510ba 0x1bfc37887090dda) (w 0x30e2cb889d0d92 0x18ec173840f0499 0x2174061861d0c3e 0x14ac43c86570b26))) (q (q (w 0xbb2061c8a51146 0x50e2ca885d113a 0x16cc0a184bb0041 0x30c3108d4f16ce) (w 0x3044d681b9036e 0x23bc46d86ef0a12 0xc64133833f0dda 0x8404688988043)) (q (w 0x3022010c89902c2 0xb82046c52d0ab6 0x3063108295063a 0x283a061c65b1325) (w 0xa4a0a1c8d30692 0x43429f41b78a7e 0x76614b83ce83a7 0x2fca126c2991995)))))) (q (q (q (q (q (w 0x3fc149427f80f6 0xadc08f88ce852f 0x258414c83470696 0x394149411f8c16) (w 0x18444b42df8df6 0x2d41ab42e1914a 0x9c44940b58612 0xeac1e9829285db)) (q (w 0x4e4149432d8f72 0xcde0b38bcd193a 0x5421a3cc3314d5 0xa4a0aac1550862) (w 0xd9a08ac11d022a 0x47624a84070512 0x22c21a5c07d0035 0x23cc288435780a2))) (q (q (w 0xdde013806086bb 0xddc4168cdd1075 0xc5418d82e68717 0x1c1447788d30692) (w 0x139c1cc8a19143e 0x11bc08484ad095e 0x78c22180050bd2 0xd2423581e28693)) (q (w 0x20bc41d82a71046 0x2c744148a070716 0x20dc3038377105a 0xc5a1a4cab51062) (w 0xc5e23b8b9701ce 0xc5c66680ed14d5 0x11dc58e8ab50a7e 0x20ac18bc00d0212)))) (q (q (q (w 0x8c41d438b8692 0x1f7455a838b105a 0xd261a4882b163a 0x3941728bd9018d) (w 0xd221c5c29901d6 0xcd21cac051179e 0x1f219ac19112ea 0x47c09543098612)) (q (w 0x2c7407980230326 0x91c08788a10f12 0xa6406282df01d6 0x9c03e411f8c0e) (w 0x91c08788a1023e 0xa6406282df01d6 0xc94575411f8c0e 0xc9658e802285bf))) (q (q (w 0x1f7446580271126 0x4540db43ad956a 0x3545fc87a6836f 0xd9c27380970156) (w 0x12bc25581cd08d6 0x6440068a7f0fc2 0x1d12055c10f06e6 0xb54167828d0622)) (q (w 0x43c4ab80ab0a96 0x2c7444181910c0e 0x2ac18b88928157 0x200445688b7109e) (w 0xd241ca811f0036 0xeb44508ab50fba 0x6dc15089108157 0xa9c4654115822a))))) (q (q (q (q (w 0x2ae1d688a10156 0x181c5368117059d 0x26fc2a34117821e 0x263a08fc60703fe) (w 0x6de0db80c7039a 0xeb6087838b048d 0x43c6aa89bf0955 0xecc0a781168767)) (q (w 0x43c08f81b71562 0x45208bc3490156 0x2a0208ac1b708fe 0x47e14c8a2305be) (w 0x6de013802301e5 0x28fa16fc879110e 0x1dfc6a143b382b6 0xecc0b286f10f46))) (q (q (w 0x99c0c881070bb2 0x3cc011884505f6 0xe5408b82df0326 0xd240558ab50fba) (w 0x258401186688767 0x45c07983b31136 0x2ad43ee8349072a 0x2124606889a8767)) (q (w 0x38416b43bb8886 0x9c422826702fe 0xecc24183bb05c2 0x2ac08b82df0c0e) (w 0x5fe55a87dd0692 0x1ce03985e9012d 0x25e0c8837301c2 0x2ac416781cd018d)))) (q (q (q (w 0xc9c083816701b6 0x2c741a480ab02fe 0x1fdc19280ce81b7 0x1f7455a80db100a) (w 0x8c03e40db822e 0x18dc08e4117963a 0x9346b089610326 0x31614c838b018a)) (q (w 0x45c062811f0b1d 0xe2c05640c5801a 0x6dc03040ad8c0e 0x3140568b1d01e6) (w 0x1f7455a80db0036 0x18605583950692 0x22c401383251115 0x12741d640ad9132))) (q (q (w 0x6f2056c607015a 0x4541338ab102b6 0xa9c0878957108e 0x226458e887b06e6) (w 0x1fe445388b1004e 0xd5a056c0ad0036 0x2c7418b88990046 0xd2405580ad1116)) (q (w 0x1841ca8ab50fba 0x1845ab883a80c3 0xdcc0c880728157 0x16e41d8855280e7) (w 0x1842b18956815b 0x3d411940618156 0x11c403680988157 0x58426a81e3141a)))))))) (q (q (q (q (q (q (q (w 0x26622182bf000a 0x1342062c28f02f1 0xa5c09240db89d2 0x3e41ce84a681e7) (w 0xb140278006822b 0xa4a003c28f058e 0x2f941ab4117821a 0x16cc1bd411d8c0e)) (q (w 0x2d9c2f1861f0b6a 0xafc00289410ca2 0x1bbc46a86ed11de 0x13fc0fc8520823f) (w 0x210a0bcc16906c2 0x5e442280270046 0x211c47b852b183e 0xc44030831906ae))) (q (q (w 0x8c013888a82f3 0x5e20c9c89902ff 0x32620bcc11d0fba 0x1ef46978d1501ea) (w 0x75c3d241b7851e 0x4a4558829100ea 0x6f6133833f02b6 0x3d41f08c31058d)) (q (w 0x6dc00d8c9d037a 0x6de133833f02b6 0x15a42ae88a70326 0x1b1435f86db137a) (w 0x1fe403087930dee 0x15a42ae80228327 0x181c013888b0c32 0x2574173884c837b)))) (q (q (q (w 0x187c2da85b30426 0x2d9c32786510bc6 0x206a0ebc2bf000a 0x21ec45381d709ce) (w 0x56c4de85690aba 0x23543b786ed067e 0x22a436f86e311b6 0x6f444c819300c2)) (q (w 0x1fe45ab88ad04ce 0xa3453741d7908e 0xf843de82c70036 0x6e467f41f981ea) (w 0xbe44f686dd1a2a 0xafc002828f05e6 0x29bc00d423384ce 0x25d43bf8233052f))) (q (q (w 0x222c19f86ef0de2 0x12b4374815b0c06 0x22a430387ff1122 0x229c178826700c2) (w 0x84c65342338aba 0x1afc36d81b68427 0xb9c10987570dee 0x178c30f85b50b66)) (q (w 0x139c5b3864f0ca2 0x157443d88a70466 0x22a415f80050ad2 0x186403082f103f2) (w 0x64c0de889903ae 0x211c5ab88ad0c0e 0x18dc22341938ff2 0x257c656847701de))))) (q (q (q (q (w 0x22440758320836f 0x17ac0a681d8837b 0xf8416582c7003a 0x22a415f800501ea) (w 0x12b430181bc829b 0xdcc08f84e7029a 0x5fc44c81b71116 0x6c58e887b0c32)) (q (w 0x235455a88a70c62 0x1bb437788db12ea 0x18430381930672 0x211c5ab88ad04ce) (w 0x6143ee83570ff2 0x149a08ec179023a 0xa4a068c4df01a2 0x45c448411f97f6))) (q (q (w 0x4746708356822f 0x39c0e98362823b 0x11dc4b48955185e 0x5341928844829b) (w 0x21020bcc7dd030a 0x1b6439288e3163a 0x18414780e11a2a 0x135442487dd0fda)) (q (w 0x2f8c148417f823a 0x56c0af8c9d0f36 0x13541cc83b5142e 0x6c58e884106f2) (w 0x213c424860702fe 0x5fe08e8027108a 0x1c2c39e81090979 0x110c50187231236)))) (q (q (q (w 0x17fc640884113f2 0xafc26a817f08d6 0x213c424811d00c2 0x5fe01388450fba) (w 0x5e642981791086 0x1b6c117807703bd 0xa3c15f80050d8a 0xd1c00d40778322)) (q (w 0x11dc0848c6a8327 0x138c0118b49108a 0x181c0bf884309ba 0x214c0bc8b1d0fba) (w 0x45a0bcc6071566 0x2d5c42941138226 0xe34383411782f2 0x39c063417996b2))) (q (q (w 0x5fe0848504818f 0x74c55880c70249 0x31e23b81670212 0x6de45d8097110d) (w 0x6c0db80c7112d 0x2ad4402807d1196 0x1f741538b1d08e6 0x3d46d985d8818f)) (q (w 0x59c0d486730282 0x13d4680851516ce 0x1d5c3c986a3022a 0x1dc38787330e8e) (w 0x644443844309de 0x232c45d8b1d0036 0x2294402807d118a 0x181c5f28473156a)))))) (q (q (q (q (q (w 0x1f7403082bf000a 0x1de08b80c7023a 0x182063cac915dd 0x3ca08bc0770632) (w 0x3ce0b28bf517c6 0xcba0dbc0231119 0x19342f382c701ea 0x1da40ad86c511de)) (q (w 0xafc68683cb0eea 0x47413383190662 0x6f62d8806100ee 0x2514277826f10f1) (w 0x2eac197800902b6 0x21f4296855d00be 0xafc3038267037a 0xc643ee8331030a))) (q (q (w 0x16c408e807700c2 0x292a0dec42b085e 0x594110894502fe 0xc64198832f02b6) (w 0x17c2d8811d00ee 0x181c03082bf0a5a 0x1f743fd855d0856 0x88c39041bd837a)) (q (w 0x94c57980b907d6 0x13bc0bf88a083af 0x75c197815b128a 0x17c5d580570012) (w 0x22dc296855d14f6 0x109c0de88cb1002 0x16c42dc84330856 0x1f7419882bf0c0e)))) (q (q (q (w 0x47403b80610632 0x9c0db400987ba 0x6de1d8817e80bf 0x307445d805f1136) (w 0x294a004c7dd0012 0x99c43e84430632 0x1843fd8b57116e 0x1f7445d811d00ee)) (q (w 0x6f608e807702c2 0x6f444684e30299 0x22ec5b8805f1136 0x1dc19881850fba) (w 0xba458e8ab50012 0x226c58e805e8013 0x2acc3ee88bb0012 0x45c3a240098c0e))) (q (q (w 0x1841478077023a 0x2403e801b0322 0x1fd202fc7dd100a 0x1e9a03ec7f306e6) (w 0x1b1a079c16301e6 0x1cf41898bbb0cea 0xbc458f86ef0e0e 0x6c18c8b3501e6)) (q (w 0xdcc26a8161012e 0x22f440088831126 0x1dc08e82bf000a 0x2d5c00480610fba) (w 0x424093409780be 0xaf208bc06701e7 0x2a40c486f31102 0x99c1b981170476))))) (q (q (q (q (w 0x4bc07e40a98632 0xa5417a80c10d4e 0x370c2ca82e707b6 0x236c477876f131a) (w 0x16cc37686ef0de6 0x5841e5833f0b6a 0x6c18c80a9111e 0x127403082bf000a)) (q (w 0x99c004811d0886 0x47403080c500ee 0x2a6004809700ee 0x12bc36286b70155) (w 0x13406f87470cf2 0x17b423584710732 0x285c4c28a0d0a2e 0x1f40b084d503c6))) (q (q (w 0x181c22180a90fea 0x1843ee82bf000a 0x1dc08e80970012 0x144c03f8a2a8153) (w 0x12b429f84e70522 0x49c3c48603053a 0x236c49182c701ea 0xc6419f86ed0dea)) (q (w 0x18430381110036 0x1fcc13380090a5e 0x1dc0b080970fba 0x2a443b811d09aa) (w 0x6c3c480f2812f 0x1f7404b828d051e 0x25e004852f00c2 0x278c12980b90685)))) (q (q (q (w 0x10c418c8a290dda 0x29c07a84e7084a 0x2e7401b83b118d6 0x31cc5cb803d09ba) (w 0x25c23b8a6b029a 0xcc40c2811d0c0e 0x14bc03087dd00ee 0xde02f8b570012)) (q (w 0xf623b81d30ca5 0x44c18c84e71815 0x224c039801b01d6 0x4744008883007a) (w 0x1f7403b8331030a 0x17c5ab800900c2 0x361a01ec03701aa 0x178c2e885370882))) (q (q (w 0x26344a08b6705ce 0x16cc47788d50ede 0x1bbc37985850b6a 0x1419f89450dda) (w 0x25e18c8267057e 0x2408e80a782c2 0x2a603b8061007a 0x3ac00d828f0221)) (q (w 0x61405484e70226 0x47401b80610662 0x99c02f8b570012 0x286a054c03d00ee) (w 0x1fd403e844302c2 0x243ee80a90fe6 0x47401e803701aa 0x74c149403d80ee))))))) (q (q (q (q (q (q (w 0xf423b80ed01ce 0xde02f8b57006e 0x1fdc45080c50035 0xf6297802301de) (w 0x227444483730131 0x58404b84ef10f2 0x1f7401b80cf00c2 0x1dc08e805f0012)) (q (w 0x47403b803d00fb 0x243ee803700c2 0x228204cc05f16ae 0x18401e809905da) (w 0x2403b811d0fba 0xf601b805f16ae 0x2d5c013807d1125 0x1f4450409980be))) (q (q (w 0xdc02f8b570132 0x111c3018d6080fb 0x7a400d82f10c32 0x99c18c80010042) (w 0x1fdc43c88a10886 0xdc01e807d0046 0x1424303805f16ae 0x1843ee8077023a)) (q (w 0x658e80090a5e 0x11642268bb70e39 0x8600785cc8013 0x2d14078828919c5) (w 0x2dc10e8094806f 0x5411f403d8176 0x16cc41240198032 0x8600a802080bf)))) (q (q (q (w 0x18626e84e30031 0x21e203bc4590031 0xd6c66e8877004e 0x22c27b407d80a2) (w 0x2662318492812b 0x5fa054c10918a1 0x19c41a840ab874a 0xe0c0ab40b786aa)) (q (w 0x306480801a8173 0x76a061c45d0185 0xa7400d40cf89da 0x16d411885ce81bf) (w 0x3ce2d682e281e3 0x6a088c19f0035 0xae400d4117856a 0x4be467801a823b))) (q (q (w 0x6a0a6c2b70035 0xaec00d40ef81de 0x58e15e801a82af 0x6a072c0e50035) (w 0x68c00d40eb81d6 0x64614c801a82ff 0x6a0cfc29b0035 0x69400d41a3860a)) (q (w 0x6ae0d5801a834b 0x6ba0d6c1ad0035 0xc3400d41af854a 0x75e504801a837b) (w 0x6a0ecc9d70035 0x2b5400d41df959a 0x7a653a801a83c7 0x6a0fcca250035))))) (q (q (q (q (w 0x91c00d421393a6 0x886573801a843b 0x6a111ca950035 0x2b4c00d422f959e) (w 0x8ce59d801a8463 0x6a11dc7e50035 0x2f3400d423f9422 0xa2664a801a848f)) (q (w 0x6a146c7cd0035 0xa9465c42918f82 0xa66656801a852b 0x6a14dcced0035) (w 0x327400d429d8602 0xade6af801a856b 0x6ca0f6c1ed0035 0x252c00d41b3854a))) (q (q (w 0x81e103801a8573 0x12da15dcd610035 0xd4c00d42bd854a 0xb2e15285bc858b) (w 0xbba099c1330035 0x101c00d42d7854a 0xb864b1801a85bf 0x6a0b6c16d0035)) (q (w 0x2c00d40138026 0xb6016801a8017 0x6a174cce30035 0x2cc00d42ed87ca) (w 0x936126801a8167 0x6a05ac0b50035 0xc2400d42ef866e 0x236046801a85e7)))) (q (q (q (w 0x6a17ccd810035 0xa9405c401b806e 0x2e60008894806f 0x62152c31d1019) (w 0x5f632f87c902fa 0xcb203bc44d00ed 0x2922180c3ab193e 0x1054253430581da)) (q (w 0xc2647788d710aa 0xc3632e81670169 0xc5e105829f05a5 0x4c2190c5f70239) (w 0x114a098c9751236 0x8940d74325851e 0x2f042a08497007e 0x2a8201fc5f30bea))) (q (q (w 0x2de32e80b7032e 0x228a0cbc3210c2d 0x17d421d41af8002 0x3bc30b861b032e) (w 0x1a1c3618762832f 0xf62112c161185a 0x317c27c83830abe 0xffc272432d85ba)) (q (w 0xdc2ba88cc865f 0x11e41968009065e 0x162a004c2dd18be 0x247c0d0845b0802) (w 0x17d41c186fd083e 0x2419684790bfe 0x3e211800e8013 0xf5420084230041)))))) (q (q (q (q (q (w 0x17fc1c18579123e 0x317c16e84f908f2 0x27740074037865a 0x157c2ff83d5052a) (w 0xcb427c83830012 0xdc62f847905ba 0x108c2af83d48013 0x2414483ff0042)) (q (w 0xb7423c84f9065a 0x3242004cc5f0706 0x317c149807b0abe 0x3e1c18009070a) (w 0xde224815f0a2d 0xf641e8807b06c9 0xf5404582d68513 0xb741b2887106d2))) (q (q (w 0xe141c181df18be 0xa5600785710012 0x374448185d70365 0x6cc01f86188367) (w 0x317c1c2828903be 0xf54031800905ba 0xe0c007857100f6 0xa5400a84dd119a)) (q (w 0xa242278c2507fe 0x317c00483850ae2 0x2600782dd0706 0x3e23d84790041) (w 0x84a00ac1b50aa5 0xd02010c6371632 0x23bc49a403f83fa 0x94158406391ae)))) (q (q (q (w 0x963548975028e 0x23bc46b84ef1269 0x6ce026867c828f 0x1b2a0bdc44502f5) (w 0x200a0fec67916ce 0x110c41242898002 0xdb421e83c2852b 0xb7617d89a685af)) (q (w 0x11c402680e31ab5 0xb5c2488ac50a4a 0x38e221836d0a36 0x1902052c0a500c9) (w 0xb5e30e85e317c2 0x1da196c027035d 0x197c4a885270062 0xcb432f80f302e6))) (q (q (w 0x197c31e40318092 0x12419680b880ef 0x1eba03bc07701e7 0x9c05c432f8002) (w 0x188c23182ca866f 0x330c2d285f90bf6 0xb8c19b80230b3e 0x1dc01881af004e)) (q (w 0x104413583a08597 0x9ae02482cb02e6 0x197c31f862302f9 0xcb4171826b02e6) (w 0x177a0bec0770092 0x3c5938b0501ce 0x1f5423482270032 0x3cc0688527060a))))) (q (q (q (q (w 0xb8c0be8303160e 0x340248173065a 0xc432f807704d6 0x3c1e0816c801f) (w 0x6613a814c801f 0x5fc0b1403181be 0xb7c1e6836680ef 0x6e26f80c10036)) (q (w 0x5a411188f10249 0x2f2c1e685f7051a 0x3c0c2801b0742 0xaf2007c1af004e) (w 0x3e00781af0a12 0x6bc01380230171 0x42007c00f0772 0x224011401b82ca))) (q (q (w 0x7c0d94023810e 0x2e200fc3c90786 0x1bbc4d2402789aa 0x3bc054408992ea) (w 0xae413a84e481a3 0x16402a8c17097e 0x434600812702e6 0xa640f1840501de)) (q (w 0x16607580a880ab 0x6ba079c1f70511 0x1241a5405980b2 0x6600c834a8093) (w 0x53645782a706ad 0x6ba0b6c1a50511 0x1260d78049029a 0x53607280df0239)))) (q (q (q (w 0x26c008834502b1 0x2d632e80b482e7 0xc20b9c16f02e5 0x6b4176403181ca) (w 0xc413a811f02fb 0x47e1e0816f016a 0x64a0d2c16f0021 0x33da02ac0ef00aa)) (q (w 0x9d403b8293021a 0x7240f740778062 0x1e40068c8f0222 0x4614080108327) (w 0x242c14982750325 0x9d4006823d02fa 0x4465441938062 0x56c03b80eb0526))) (q (q (w 0x22e417c873d0a2e 0x232444284430326 0x9d41538031112a 0x254284829d0696) (w 0x2e32008c1af0092 0x514284829d054e 0x142414e81af0022 0x18241de40118092)) (q (w 0x1f8c162834a80ef 0x460d7801100ee 0x96a03bc7e30619 0x98c05885b50122) (w 0x9a40af806f17d6 0x47c3d440918886 0x23bc3b78b670122 0x1d1c39d87410d36))))))))) (q (q (q (q (q (q (q (q (w 0x139c5a3850d07da 0x221422182331172 0x2560b9823e8123 0xe8c05786970e05) (w 0x1d1c2d985b50d36 0x1bc28b8bf71392 0x2543d4826902be 0x1f8c28484d50122)) (q (w 0x2324221810d008e 0x1240d782ef110a 0xa24018887100ee 0x225445c817d0022) (w 0x21c2023c1af00aa 0xd2a02ac139056a 0x882023c2f3008e 0x2594257406f821e))) (q (q (w 0x21c408687e3110a 0xdcc222898480ef 0x1dc30181168123 0x39426a815f0122) (w 0x12415b816301aa 0x1de0d780d1112a 0x152048c37302f1 0x624048888502ce)) (q (w 0x225426a828900ee 0x11c0d7805901a2 0xbcc3d480490022 0xa1c103866680ef) (w 0x8fc47e8c8f02d6 0x2d40d288708123 0x24413e834b0062 0x15417987e30a12)))) (q (q (q (w 0x164297807702de 0x6bc0248011008e 0x44153834a8023 0x115c3d74011835e) (w 0x11e5f882888063 0x300409580350525 0x58c0b3801901be 0x60405a834a8033)) (q (w 0x660b381630032 0x62024c0010fc5 0x59c13f401985e6 0x461bb801080ab) (w 0x2e202cc0790511 0x4600c80ef0022 0x1b3200cc1f30511 0xcec1a0831504ba))) (q (q (w 0x232203bc6871ab2 0x5843ad4079852a 0x182c0ae87a88123 0x64403a805705aa) (w 0x41c0ad8129020e 0xf9c14587ae812b 0x3941ef829307c6 0x2546dd818501d6)) (q (w 0x58449c40958662 0x56c075812100fe 0x872057c107012a 0x25408388af0c16) (w 0x3945fa80908163 0x2540ae87a50162 0x142048c161015e 0x4438405199ba))))) (q (q (q (q (w 0x2be1518134812b 0x1222058c3dd0951 0x3408940b58582 0x3460008132801b) (w 0x9206fc0010481 0x18e4010402581ba 0x4360c781768043 0xa22089c35f0285)) (q (w 0x9ec144411f84ee 0x44608882888267 0xa2209ac26d0511 0xa0c14441398502) (w 0x5162bb82888287 0xa220aec5730511 0x159c144416b8ac2 0x5de2b6828882e7))) (q (q (w 0xa220bcc2850511 0x21c144417d84e2 0x22e0458288810f 0xa22041c0830511) (w 0x6fc144417f82fe 0x6160e082888303 0xa220c9c1c30511 0x71c14441a58392)) (q (w 0x6860d08288835b 0xa220d3c1a70511 0x71414441b383ca 0x7060f88288837f) (w 0x73a0e1c1f50511 0x7440d841c583a2 0x71e03488c68363 0xb3a0e4c1910575)))) (q (q (q (w 0x151c04a41cf835a 0x184466c41d18106 0x7be00088c083cb 0x7c6099817d0415) (w 0x71e52281c713d9 0x34c4094810b0129 0x7d60808d4a83e7 0xb5418886010819)) (q (w 0x6b420580f5059e 0x7de47788d70c1e 0x252103c05909ed 0x2ebc04a422181ce) (w 0x14b41248427018e 0xeac30681530abe 0x41407f8094818f 0x4160bf824c81ff))) (q (q (w 0x29020a9c0831af9 0x69e0b5852d034e 0x7c2111c38f14d5 0x7960f281c3053e) (w 0x78a063c7b9018d 0x34e40f941f1871e 0x89e0b6829a83e7 0x8ce075817f02c5)) (q (w 0x89a0e8c1ad03a1 0x61c0e14145828a 0x3ca0c3c2cf05aa 0x40404a41338266) (w 0x445741018216 0x61e0c380188217 0x15c105811101e5 0x13f428e4057830a)))))) (q (q (q (q (q (w 0x167c005802c844f 0x5740b68548805b 0x15e02b81c0847b 0x7062d581a10a85) (w 0x8fe02c80830129 0x4440eb42418542 0xbc1ed41bd837a 0x83e1078218805f)) (q (w 0x61a088c1110265 0x32c0d6810f03a2 0x45a065c16b0a5a 0x64c0e14117833e) (w 0x19ca099c17302fa 0xc02001c6b50006 0x43c09741c386d6 0x74626e832e825f))) (q (q (w 0x86623b80ef18f1 0x6b40f28547047d 0x59c05b41e582e6 0x604583423f8092) (w 0x1241938d37069a 0xd342fe821e8493 0x142c03b83da843f 0x343212dc4eb087a)) (q (w 0x17a12bc5b504ae 0x2094337805f89e2 0xcec4a4800684bb 0x1240f240078632) (w 0x1e00389a683cb 0x11dc07381d30129 0x124195831684d7 0x33405887ae84db)))) (q (q (q (w 0x336617826a8163 0x132c44a8477092a 0xcba135c00109aa 0x196c061822d044e) (w 0x12420440c389fe 0x9ac00088af044f 0x9ae09a8b84845b 0x88202ec05d0981)) (q (w 0x11dc24a8c2f040e 0x32bc1974221912a 0x56402e878284e3 0x82e024820a80bb) (w 0x2c1a13ac04911f9 0x12410942778092 0x9ee0248ac08427 0x323a13ec0491121))) (q (q (w 0x12404942818092 0xa0e024832a8127 0x37f2142c049061d 0x12434542878092) (w 0xa2e02484648513 0x9ba146c04906f9 0x124064426f8092 0xa5602484f88193)) (q (w 0x2ca0c1c0490305 0x12411d40b38092 0x2de02480b68477 0x2592010c0490041) (w 0x12402b429b8092 0x1840c180a88093 0x214444a8221040e 0x44c12a819c80af))))) (q (q (q (q (w 0xa3c1578149042a 0x44c27881e68153 0x11bc05482ff05ee 0x246c477848b0bca) (w 0x1cf439d86db0d56 0x145c1ba836d0e8e 0x2a60708443130a 0xa040d0816b01e5)) (q (w 0x27c1998a588293 0x4240a482770652 0x57c3d480870272 0x8b441c80a902b6) (w 0x22bc464886f1182 0x2d204fc52f110a 0x59c124811f026a 0x27c054c611021e))) (q (q (w 0x1a3a04fc85100ae 0x1340cc8071077e 0xbdc07882e6809b 0x3354157853b0bc6) (w 0xdc29984eb009a 0xa3c437849d0a1a 0x1c7c47787270db6 0x246c39e876f0ea6)) (q (w 0x1c2c56284431432 0x38411688e30e46 0x221446488b906e6 0x15c0548839013e) (w 0x26201bc8af10a2 0x11dc6358caf00c2 0x2254084860d009b 0x1c6064809480af)))) (q (q (q (w 0x18404cc0cd173d 0x11dc3068c6b195e 0x225402b80618212 0x6e432489e080af) (w 0x13ac07181030422 0x1b7c383876b0e4a 0x4c436c850d0a66 0x384221809d0ad6)) (q (w 0x12444ed8524813b 0xf144ae870106da 0x27e17b82ff01c2 0x2a62c6813d04ad) (w 0x27e27584f1013d 0x1cec23788ef0225 0x914286891d06da 0x110c04e82ff013e))) (q (q (w 0x8b424e80a901c2 0x14bc442886f1182 0x86c2028b46813b 0x300c28c834d00ba) (w 0xcc14581cb0616 0x34dc08d85fd064e 0x43c0b383271a3e 0x22e202ec09d1072)) (q (w 0x15c070805d00e6 0xdc44288c9115e 0x88a01bc8cd10a2 0x2ac404a405781da) (w 0x2144084816700aa 0x145a01bc0370f72 0x134030405d8ad6 0x1c46688950212))))))) (q (q (q (q (q (q (w 0x183417d8161093a 0x2252026c8af006e 0xed450b809502a6 0x5c2ac40618732) (w 0x263c30080610966 0x22e42a382cf05aa 0x20e408780cb035a 0x584464822d009a)) (q (w 0x183444288af006e 0x20e406288b8802f 0x139c0068a5f00ae 0x1bd444a89230a26) (w 0x5c133834100ba 0x232411688850886 0x22bc01b82fb02c2 0x1d0c5a38d5c801b))) (q (q (w 0x5e1d5808b02ee 0x244ba8ca31129 0x31459588b90dde 0x70a026c2fb02c2) (w 0x384289848f086e 0x2ea4235889509ce 0x1ac48d892313ca 0x20e437786f5021e)) (q (w 0x3400b804d1656 0x22bc01b816105f6 0x3611388c9045a 0x5e4668851047e) (w 0xde23b83870131 0x74c058805700e1 0xa1c466404d88ee 0x14cc377825a80af)))) (q (q (q (w 0x15ac098805d0a22 0x176070816105f6 0x1340568caf006d 0x268444a81b50212) (w 0xa3c306849d000e 0x22bc0b082fb001a 0x20e2003c8cd002e 0x340b9800703ca)) (q (w 0x22e4044863080c3 0xbec00680070ab6 0x1e00b8061115e 0x305c6578429006d) (w 0x17444a8a5f009a 0x34460886f045a 0x18344578017110a 0x1c41c810f00c2))) (q (q (w 0x8dc0f54007919a 0x2334003800d0186 0x116c14a8b94800f 0x18340848caf125e) (w 0x3400380178f72 0x2cf401f40078002 0x1bbc28a83f1059a 0x1b4436c89751246)) (q (w 0x16c18d83150076 0xea4052400d85f6 0x11d419e8854806f 0x20e42da82ab0552) (w 0x7dc03188e90946 0x1d1c39d86db11ae 0x13bc4868515073a 0x110c00388a310de))))) (q (q (q (q (w 0x9dc1a6403b910a 0xb6c0e5816f1662 0x964364840b0f52 0xa40c586731072) (w 0x11d418882a51172 0x16d444f82ab0552 0x1dbc47484a31336 0x235c47780630e12)) (q (w 0x1d0436286bf0db6 0xe743a3873b0e7e 0x21bc277890d0a2a 0x1c45188cd1182) (w 0x214401d88850886 0x82c05782928053 0x154c3908193034a 0xee0b581a70a5a))) (q (q (w 0xec45c81990351 0xe8445188c10312 0x48201fc8c9000e 0xec2a983070366) (w 0xee0b3816b034e 0x86a026c3f71171 0xd343d480df0c26 0x59c146828b0066)) (q (w 0x9dc44288c9020e 0x266c2d881cb0622 0x235c46680630816 0xa4464403391de) (w 0x5ac1848c6e8053 0xfc1fb405b851e 0x2d9c2d885b50bd2 0x18c3a984d30946)))) (q (q (q (w 0x1b4436b88d711de 0x21bc02d88b90556 0xe6c1cc828f1192 0x16e44280071146) (w 0xc2402ec73b09e5 0x18600388a302d6 0x6640ba8c6713a9 0xb9c2f48cdf082e)) (q (w 0x128c27a8b670b6a 0x23bc031885509a6 0x18445c805d11ae 0x21bc1cd839d00b6) (w 0x228c46684ef1182 0x16e44288c9000e 0xf1c154804b0375 0xb2415580611172))) (q (q (w 0x1b6c385831f063a 0x1ccc39786850d8a 0x2304147805b094e 0x1c45184ef0886) (w 0x9ca025c8851192 0x12e0258839035a 0x154c07381a50129 0xee0d3816b0076)) (q (w 0x16e4d9842d1471 0x12e428804b0051 0x215427a8b67027d 0x63c63788d711de) (w 0x186277828f0316 0x2b1412f83f5141d 0x10fc1c9806d03c2 0xb1c2698b671ad6)))))) (q (q (q (q (q (w 0x1b04385876f1246 0x1b6446d88d711de 0x18415886d10dae 0x18e277828f0736) (w 0x1ccc36d80610561 0x1862778063094e 0x10fc1c9806d0055 0x275436b870b0ede)) (q (w 0x134c27a8b67054a 0x236c46b88ef058e 0xa3c1cd839d00ba 0x172015c06109de) (w 0x228a02ec4a711ae 0x21bc46080070056 0x221403084ef00ba 0x21bc46080071146))) (q (q (w 0xae02580291192 0xc2c1a6815f1661 0x41c193828b0406 0x2334428802b1072) (w 0x4aa014c02902b6 0xae0b388ff05a2 0x23341d080290116 0x32fa025c851000e)) (q (w 0xe44224826904ee 0x19401b87a90146 0x39c43883af1b62 0x59c6938289060e) (w 0x204050803c80bb 0xe9c21b87a900c3 0xe1c271851305d6 0x18e0b3805d0996)))) (q (q (q (w 0x19c0118adf1a7d 0x22e400383a11146 0x1ea4228806080cb 0xe1c271815f074e) (w 0x13bc0b3805d00c6 0x248c16481b500ca 0x1b5c36c88db0ede 0x214414786310da2)) (q (w 0x2445c88c91146 0x1c46683a10052 0x59c0fa404b8096 0x1b84042807b0526) (w 0x20e400388cd0742 0xa642880290096 0xa4025c23f10a1 0xac44a4029919a))) (q (q (w 0xc1c6a5887080bb 0x59c0158055010a 0xd5409a82768057 0x1314074405586a2) (w 0x93c2df815902a2 0x18629682770c6a 0x90c219842f02b1 0xec02a8061069a)) (q (w 0x5ac0e0827500b6 0x1560b383a10a5a 0x27540018b670a79 0x1b1436d805311de) (w 0x2d443a3873d0e76 0x18604382508007 0x8ac03080030f51 0x2304437834d04ee))))) (q (q (q (q (w 0x2334277850901ea 0x228c0b380f9110a 0x165c3654003800e 0x1dbc2da86790ba2) (w 0x1cf43a0826300a6 0x82c5a8815f05b6 0x4e409a811f0f52 0x110c460886f04a6)) (q (w 0x8240904061910a 0x7f200dc0870036 0x209402988ef0b6a 0x2d440af873d0e76) (w 0x9d4106801b0f52 0x21bc03080030622 0x110c27783a11182 0x22e40b380f901ee))) (q (q (w 0x233445188c900aa 0x2214003850901ea 0x20e419381ce8007 0x233411f80f50006) (w 0x172001c02910a2 0x22c00388a306ee 0x432001c8510006 0x108202ec9d516ce)) (q (w 0x1b4436b88ef0d82 0x1b40c780dd0562 0x135c26787150dca 0x7544ea406389de) (w 0x106c209839f0da2 0x97c69d8d9880cb 0x1b2c036818f01ba 0x1c5436386210dca)))) (q (q (q (w 0x135c267806500c6 0x228c01488c110de 0x221400180a9000e 0x1b6c477805c80c7) (w 0x35fc3a3873b0d8a 0x230427780a900c6 0xa407b8003110a 0xe46480071146)) (q (w 0x59c193821f05a5 0x3d4145830b0c1e 0xb4c258815480bb 0xe1c26e8167064e) (w 0x3d4307806380ba 0xc41c80070742 0xe0148851119a 0x59c014c0b71199))) (q (q (w 0x15e02b885080cb 0xe42880650005 0x1c466802b0741 0xab2001c00310a2) (w 0x83c09f810d01ba 0x21543b7831d09ea 0x239436286db11ae 0x13bc3a3873b0e82)) (q (w 0x106c39d4065851e 0x135c26785150d8e 0x110c2778141078a 0xdc416184b480cf) (w 0x1b455d81dd1416 0x1b34365810d0cf2 0x1c243b78b67041e 0x1d0436286bf11de)))))))) (q (q (q (q (q (q (w 0x35ac3a3873b0e7e 0x3dc054844309de 0xc7c12e406b81f2 0x19c0a084d7099e) (w 0x110c27782f705fe 0x1b600188c110de 0x221400388a31192 0xfc01d804c80e3)) (q (w 0xc7c2d885e90732 0x51c06d84a3094e 0xddc44a886f133a 0x2d9c44288c90836) (w 0x1c45188ef09de 0x1b946b9403b91ae 0x1ea418880530ca2 0x21bc030801b069a))) (q (q (w 0xddc44a82f11182 0x13bc5b3811509ea 0x15410788b902ce 0x1cf446a803b01ea) (w 0x214439d88d711de 0x1dbc00184430a12 0x23240388d6b0e82 0x233400388a3110a)) (q (w 0x6c02588cc8037 0x35ac0a085148037 0x232422181f70e76 0xee45184ef110a) (w 0x24c14285a71835 0xd3c135815b0622 0x13bc466873104f6 0x20e401d88510286)))) (q (q (q (w 0x228c00182f10036 0x1b4451401b800e 0x19201dc885000e 0x21bc01d8d6b00d6) (w 0x1c45180031182 0x221400d80a90886 0x21440b380291192 0x19c2da81468053)) (q (w 0x13bc0a085150e76 0x21bc265805d0886 0x20e400188511182 0x233444288c90052) (w 0xca001c0071146 0xce46b84a70732 0x1c2401980f500c5 0xc6b5873b0e7e))) (q (q (w 0x13bc42888cd0742 0x228c464860f0036 0xa441c8885000e 0xe014883900ae) (w 0xe84001802b10a1 0x311a001c007119a 0x344200dc161124e 0x5c421e80dd0c3e)) (q (w 0x311c00d82dd1226 0xc64277816105f6 0x221424f80f901ee 0xc45188c110de) (w 0x8d4328401b800e 0x13c31088ef0cf2 0x1bb40cc819501ae 0xb745aa83251226))))) (q (q (q (q (w 0x58417d8c470e8a 0x2445c8319051e 0x21bc46683a10036 0x228c27780031182) (w 0x16640fb401b800e 0x58417d85150e76 0xc464844309de 0x228c442801b1072)) (q (w 0x9040c34029800e 0x183c0b981ad05aa 0x6c41c8029020e 0x1314018803c8057) (w 0x26c0ac81510452 0x59407380ed10e2 0x2cf406783da8063 0x1bb439d80770cea))) (q (q (w 0x2494225403382c2 0x35c07d403b82f6 0x128c2f3839d0556 0x16dc11c8975136e) (w 0x1a8411287610dde 0x148c59e80cf0d12 0xbec0b084ef0cea 0xf601988ef11ae)) (q (w 0x22e201fc6e71aed 0x1284522846b18ba 0xfc1ce8069009e 0x1b6c35f801d0832) (w 0xe1c01888d70d0e 0x41c61683110666 0x1bdc1a082531072 0x170c019803d0e8e)))) (q (q (q (w 0x21bc460801b0052 0xbec01d87a902ca 0xddc44a88850056 0x14240018161119a) (w 0x7600388a309de 0x22e2019c1cd1b61 0x6d40128463038e 0x126416c812d026e)) (q (w 0x2fc23d82a101a6 0xe1c00e8033012a 0x233444a80310666 0x1afc39e860f06ee) (w 0x5841a08253062a 0x1bdc616831100b6 0xa42e1803d0e8e 0x20e4083886f1182))) (q (q (w 0xec3d481650036 0x13bc442802b05f6 0x1c28480031146 0x118c13c8094803b) (w 0x167c6de852d0246 0x74011807f00ea 0x1bdc616831100b6 0x1ea40b2803d0e8e)) (q (w 0x2334083860f0076 0x21bc17d8377112a 0x6c41c84ef1182 0x142400388a3110a) (w 0xc01580290b86 0x52c49d84c8803b 0xb3c4c78391029e 0x23340df8037070e)))))) (q (q (q (q (w 0x7cc09380e710e2 0x228c1bb8895011e 0x41c00e808b000e 0xcd2012c01b1072) (w 0x112c5d386ef0996 0xbec0b084ef04ca 0x268c022800c8053 0x26a406a80e701da)) (q (w 0x2445c80290f52 0x58417d8377112a 0x228c27788c110de 0x9400e83b9000e) (w 0x6c41c81070006 0x361bb88948007 0x1c00182bd1145 0x1c0a001c001119a))) (q (q (w 0x1b1a003c525003e 0x19d459e8ba103b6 0x138c0e8401b82c2 0x4240558270803b) (w 0x2f442528b04803f 0x5741188c84804b 0x252014c00302da 0x18340e983b103fe)) (q (w 0x11dc14c801d03e2 0xae001834b0006 0x512018c0471109 0x64c47040338006) (w 0xc6441285b102d6 0x84c0b0844309de 0x137c06040378006 0x232441c8037115e)))) (q (w 0x58c19080310066 0xa40ec82e9023a 0xc00480ef02da 0xc632a81968053) (w 0x1d1c19186f70d0d 0x144420782fd05ea 0x132c00e89f706ba 0x3382c2))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,249),(1,53),(2,1491011),(3,6652843299865899397630223878103058),(4,15369674953),(5,15369429044),(6,16644735063),(7,1139536065151549513),(8,1581108),(9,76473007717344430653481012),(10,130857454583847),(11,136355616841929),(12,1044926384022028328),(13,122416726221243987178045505),(14,139103053717710),(15,135254360293577),(16,626470506219318860588716105780),(17,9335079439119793856599),(18,9335083949321054961812),(19,14227873885),(20,9335083942715528323112),(21,15369691349),(22,76473450493251443129745460),(23,2292174755704676234238833057022001),(24,9335174030109695344692),(25,5131996863600669157392519744962601),(36,70124560519167615516966952),(40,16711950551),(44,9195020328),(47,4169401053807980822560),(55,1108003718115483700),(60,614090799093446091162350239776),(62,136904298790984),(65,9195003944),(67,9731907624),(69,13490004008),(70,132506520494132),(72,100609676443681),(74,9798992004),(75,279804977834532935916308471840),(83,34155881083317008778846249),(89,1107994922022248500),(92,1736788),(96,120960574963764),(99,131956765024457),(104,117102350950452),(114,10000425012),(117,10000310324),(119,14295408692),(121,1044931881580167208),(126,93702007797182400056147986),(127,1237124),(128,12282159236),(130,959367334869762088),(133,1835104),(136,8892375573758436868136),(139,103366643712052),(140,136353871487108),(151,1108003718585311284),(153,132502896312360),(166,11007057972),(171,846774597487591476),(174,132506789388328),(177,103365100077108),(181,15638241320),(182,125905154768936),(184,1445708812538994720),(185,16175145000),(187,15638011944),(188,132503030603816),(190,132503030849576),(191,90718635196456),(192,100617059360808),(194,96218475716648),(200,12282388532),(201,11745419304),(205,10773132750418941878293),(207,12550823988),(209,139100906020916),(213,125905692565556),(215,1753174),(216,1026915284114505769),(219,1761487),(222,1139511322648936488),(223,100616522227752),(226,819750800901324841),(228,117110606323764),(235,103366375276596),(239,117112082825268),(241,118211795779636),(244,1153060604707446836),(246,125906363392052),(247,107),(252,97868145918004),(253,132505044328614),(258,9335137994716143583432),(261,12483674284),(265,139100905914420),(268,118211795853364),(270,1107986123714625588),(279,124807187562548),(280,124805576818740),(281,103363018915880),(285,990909025003536436),(286,8892393618947298459688),(291,110511657099316),(293,67102983767830900373586054),(294,117110270623796),(310,1107986125325435030),(311,14899929220),(318,122060220317828),(319,13490192519),(321,12819292332),(324,990909029500059796),(328,8412620619003259420724),(331,103366039478324),(333,968384434159108228),(345,1108018014652588233),(349,117110606282804),(359,104465886920854),(363,107603732989098573951705156),(368,117110606028852),(370,100615448461398),(371,279807395833728110513388732462),(386,125908847075461),(387,16644235396),(393,122113314174702019078856736),(401,4132570614954423861292),(407,14631420108),(421,2064436),(427,16913473632),(428,67),(432,15101255878),(443,712789),(448,132506520756425),(450,117112082866309),(454,15385039471619370197028),(459,70126110207819738898301060),(475,963883583378350214),(491,1044949476249747591),(503,1878056575655616589),(510,15101190279),(597,122060220711062),(614,14430027871),(668,13134536697924534214661),(681,130857454583974),(826,1585320400316342304),(831,15385071001765033975876),(846,3186967),(866,3547447),(891,3547457),(940,33853944744784538091667500),(951,3481969),(955,12986944727637813633041),(983,136354073264332),(984,512560070679870683213390626860),(1042,4058720597062372016160),(1130,3416421),(1143,3383679),(1159,3137889),(1161,4501428928088392564768),(1165,3416405),(1169,3514721),(1172,240188780329896536974230421536),(1177,135255031472338),(1184,1720442134173589559),(1196,136349441753140),(1208,29319919473864323361013792),(1222,210013231210558),(1234,1441205211435073591),(1244,1860096054021251154),(1251,2892105),(1265,1441205211435089968),(1267,4501442454832206561312),(1275,29319919527907518889558048),(1320,29319845686888028522807328),(1326,16175145032),(1377,12282380463),(1434,436899197338763296),(1439,29319919527918514005606420),(1450,3468280652822214918176),(1459,210013029621815),(1470,15101255827),(1479,1139540462862303419),(1483,8412674679794329354372),(1495,1044949476249747589),(1532,82473305383045),(1534,66796730625444760787353622),(1597,19647332235249081641074710),(1602,9335137996365948010660),(1623,135254628819094),(1626,1108007568822427798),(1638,13221675141),(1689,2150158273491163044391432973639684),(1724,1585320401323032641),(1758,132506990715076),(1766,15385039471619370270793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2692195 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x1bb400a85e51371 0x26945aa89130b76 0xc6427782f10426 0x1ec200ac00302c2) (w 0x135c26782fd05ea 0x279c48987af0416 0x190430e86230c4a 0xe240b08033002a)) (q (w 0xd642ad808d1b7a 0xc642cf85c309de 0x56001802903de 0x2a018c0030061) (w 0xc400a88390006 0x5844b8400b8012 0x2324133844301a2 0x13bc0148009110a))) (q (q (w 0x6bc00080030016 0xc141fe823a8013 0x2408584df004a 0x2142004c00301de) (w 0xd2c01580090002 0x252004c0030022 0x1040be804901ca 0x8bc11882130346)) (q (w 0x5b42cf8c85047a 0xc1a5800302ba 0x84c08b820a8017 0x3cc00c81e9030a) (w 0x84a00ac00300b2 0x20c11980190326 0xc0a68015012a 0x5b41a5816b002b)))) (q (q (q (w 0x1424198800b0cd6 0xe0400f400b8006 0xc1a540198c1a 0x58400d8312804b) (w 0xa65c7820a8037 0xae37b89230035 0x2342dd82130051 0x942cf8205005a)) (q (w 0x228c00180090032 0x6406388a28033 0x232413389e28053 0x35e2016c8390632) (w 0xb437a8923004e 0x221446484430012 0x2e00580190052 0x1e24880d9000d))) (q (q (w 0xc005801110a1 0x2c004800c8017 0x361bb81ae8017 0x55a005c0010015) (w 0xc0b140198006 0xa600180e4804f 0x642016c00301d5 0xc0cf40318006)) (q (w 0xee00181a2806f 0x30201ec0030355 0xc4ac403f8006 0x11600181d68083) (w 0x78a023c00303bd 0xc0fc40498006 0x13600182128097 0xa5a027c003048d))))) (q (q (q (q (w 0xc14840538006 0x15e00181ec80ab 0xaea02dc0030439 0xc170405d8006) (w 0x4e001801280c3 0x2ca031c00301dd 0xc12640658006 0x86001802080cf)) (q (w 0x5fa008c0030021 0xc04840698006 0x1b6001806e80d7 0x6f2037c0030391) (w 0xc08840718006 0x1d6001819a80e7 0x86203bc0030209 0xc097407b8006))) (q (q (w 0x25401481248007 0x13e13f804f01fe 0x2212005c00b0215 0xd5c466407d80fa) (w 0x9bc657801280ff 0x14b408484ff036e 0x2e012800b0c1a 0x34004c0090171)) (q (w 0xa404a400b8016 0x13e0b4804e8027 0x134022803d04d9 0x127402b82e500da) (w 0x6bc012800b0c22 0x2c1bb80088017 0x2e159832e8013 0x2e5c00f85f700a9)))) (q (q (q (w 0x12403d8109199a 0x2254004847700c6 0x14c04a401f835e 0x6040df804d00c2) (w 0xc40388283059e 0x3f434e86ac807b 0x17b4238821700ea 0x121c248867f071a)) (q (w 0xe5a022c3731236 0xa4016829b02ee 0x24084808b024e 0x25c1d584cc8053) (w 0x58445c84830052 0x5c00488c9115e 0x1b1402240179072 0x4a014c7470e7a))) (q (q (w 0x2f4090809b0072 0x5e40b280870176 0x145c3bb84370f52 0x42445c84d50052) (w 0x20e418c81610012 0x1cf42f28dcc8027 0x1a01cc9e70a22 0x1d641f78675138e)) (q (w 0x246c1c6867f031a 0x6a003c4d506e6 0x1c00dc6ef0e7a 0x2cd426a803909e2) (w 0x20e418c88c1000a 0x2446480131172 0x99c014400782c2 0x13540b0851714a2)))))) (q (q (q (q (q (w 0x5c44280070886 0x20e418c88b9003e 0x2d9a003c009115e 0x2142009c515121e) (w 0x1942554007800e 0x2cfa00bc61100b6 0x5c02d84e701aa 0x18440018311021e)) (q (w 0x22bc428806b09aa 0xe451801f000e 0x18c04a8069004d 0x44001400780c2) (w 0x2445c40038002 0x82c01b805c802f 0x5cc0998073009a 0xc8c20783b6803f))) (q (q (w 0x64c2dd82610aa6 0x4c41289290456 0x221422282f1009a 0x16404587a9000e) (w 0xc640b9801f0046 0x13bc24e885102c2 0x9444a80090006 0x1e464800306ee)) (q (w 0x20e403b81010079 0xc0128377112a 0x6c2003c001000e 0x840e280190402) (w 0xe9c227801f87ae 0x12541c2801d03f6 0x8600485f50bee 0x17fc23c837f0015)))) (q (q (q (w 0x7a005c03f0936 0xacc2278601175e 0x2c00e81fb074e 0xee452e80090042) (w 0x62400c400b857e 0x164c24985370c06 0x178c16b864106d6 0x5c4699401d8c3a)) (q (w 0x27dc19d8c7b09ae 0x187c00e853905e2 0xc6427785e70bc6 0x6e00d88d502c2) (w 0x25043c9802b0f21 0x2c44280330036 0x22e446084ef0632 0xc1bb80411192))) (q (q (w 0x3d45fe400b8012 0x126c023812708d6 0x12c0d88043006a 0x20e4018806b00ce) (w 0x9442880410016 0xddc00384ef06b2 0xddc44a80090006 0x1e00880010006)) (q (w 0x5dc00a8069060d 0x18c442808b024e 0x9400385c30cd6 0x14d41b7802e8017) (w 0x26342f182e70ba2 0x2354477876f1282 0x16d439e873b0e82 0x1e402f85150026))))) (q (q (q (w 0x23040b0800b0886 0x1c2e184ef002e 0x214418c82bf000a 0x214400b80a70006) (w 0x2254003800309de 0x132002c00306ee 0xc4012806f1586 0xddc44a80051072)) (q (w 0x2e2000c0010006 0x2001c49d001a 0x9f2000c10b0022 0x3c43c40058232) (w 0x18c14440078012 0x2005c16909be 0xec09d400d809e 0xd4301824b0032))) (q (q (w 0x4a44998cb517f2 0x18345be83b5005a 0x4241b08005036e 0x400384ff02d2) (w 0x6ba002c025001a 0x16000800500a2 0x1274007800b00f9 0x1fc0048001000a)) (w 0x1400180010a12 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h28 h44 h52 h58 h59 h62 h63 h64 h76 h79 h92 h108 h115 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2692195 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4030,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1060 85),(R u101 Z1934 101),(R u121 Z2943 121)⟩,⟨⟨Z180,Z4109,Z180,Z180⟩,Z1225,Z2112,Z3330⟩,⟨(R u76 Z541 76),Z1527,(R u79 Z2417 79),Z3649⟩,⟨(R u85 (R u65 Z862 65) 85),Z1750,Z2699,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4048 u62 62),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1107 85),Z1983,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨(R u79 Z335 79),Z4129,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1277 121),(R (R Z2191 u44 44) u59 59),Z3425⟩,⟨(R (R u76 Z612 76) u92 92),Z1580,(R Z2484 u108 108),Z3708⟩,⟨Z922,(R Z1788 u51 51),Z2791,Z3907⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4067,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1157 85),Z2025,(R Z3209 u122 122)⟩,⟨⟨(R u1 Z408 1),(R Z4156 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1355,(R u101 Z2310 101),Z3512⟩,⟨(R u14 Z687 14),(R (R Z1632 u28 28) u64 64),(R Z2588 u122 122),Z3761⟩,⟨Z968,Z1831,(R Z2856 u127 127),Z3991⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4085,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1196,Z2054,Z3307⟩,⟨(R u14 Z478 14),Z1470,Z2369,Z3575⟩,⟨(R u14 Z793 14),(R u37 (R u1 Z1678 1) 37),(R u115 Z2677 115),Z3820⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1891 101),Z2911,(R Z4011 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4035,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),(R u101 Z1938 101),(R u121 Z3028 121)⟩,⟨⟨(R u76 Z185 76),Z4114,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1230,(R Z2139 u44 44),Z3338⟩,⟨(R u79 (R u76 Z545 76) 79),Z1539,Z2435,Z3654⟩,⟨Z883,Z1755,(R u37 (R u21 Z2720 21) 37),Z3881⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4053,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1111 85),(R u101 Z1995 101),(R Z3155 u127 127)⟩,⟨⟨(R Z349 u69 69),Z4135,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1310 u28 28) u58 58),(R Z2217 u108 108),Z3452⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R u79 Z1587 79),Z2488,Z3716⟩,⟨Z926,Z1798,Z2796,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4071,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1168 85),Z2031,(R u63 Z3231 63)⟩,⟨⟨(R u65 Z440 65),(R Z4162 u60 60),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1365 u28 28) u59 59),Z2325,Z3521⟩,⟨(R u14 Z697 14),Z1646,(R Z2593 u122 122),Z3769⟩,⟨(R u115 Z972 115),(R (R Z1844 u44 44) u52 52),Z2875,Z3995⟩⟩,⟨⟨⟨Z151,Z4091,Z151,Z151⟩,Z1201,Z2060,(R Z3314 u127 127)⟩,⟨Z495,(R u85 Z1488 85),Z2383,Z3591⟩,⟨(R u79 (R u76 Z810 76) 79),(R u101 (R u65 Z1704 65) 101),(R u115 Z2681 115),Z3826⟩,⟨Z1025,(R u101 Z1901 101),(R u57 Z2926 57),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4039,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u121 Z3041 121)⟩,⟨⟨(R u14 Z261 14),Z4119,(R u14 Z261 14),(R u14 Z261 14)⟩,(R u57 Z1242 57),(R (R Z2143 u44 44) u58 58),Z3357⟩,⟨(R u79 Z550 79),Z1553,(R (R Z2458 u44 44) u64 64),Z3661⟩,⟨Z898,Z1760,(R u101 (R u85 Z2746 85) 101),Z3885⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4057,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1133 21),(R u101 Z1999 101),Z3194⟩,⟨⟨Z379,(R Z4139 u62 62),Z379,Z379⟩,(R (R Z1314 u28 28) u58 58),(R Z2221 u108 108),Z3495⟩,⟨(R u14 Z625 14),Z1606,Z2547,Z3722⟩,⟨Z932,(R u115 Z1808 115),Z2806,Z3983⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4076 u60 60),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1180,Z2044,(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R u65 Z450 65),(R Z1389 u92 92),(R u14 Z2336 14),Z3563⟩,⟨(R u79 Z771 79),(R Z1655 u92 92),(R u115 Z2642 115),Z3776⟩,⟨Z989,(R Z1865 u108 108),(R (R Z2885 u52 52) u64 64),Z3999⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4098 u60 60),(R Z162 u12 12),(R Z162 u12 12)⟩,Z1215,(R u57 Z2074 57),Z3319⟩,⟨Z505,Z1500,(R u63 Z2390 63),Z3616⟩,⟨(R u76 Z821 76),Z1725,Z2685,Z3830⟩,⟨(R Z1037 u92 92),(R u37 Z1907 37),(R u121 Z2935 121),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4044,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1085 21),(R u37 Z1970 37),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4124,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u121 Z1265 121),(R Z2168 u122 122),Z3395⟩,⟨(R u79 Z556 79),(R u63 Z1560 63),Z2463,Z3670⟩,⟨Z903,Z1765,Z2769,Z3901⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4062 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1144 21),Z2016,Z3204⟩,⟨⟨Z402,(R Z4145 u60 60),Z402,Z402⟩,(R (R Z1338 u92 92) u122 122),(R u37 Z2287 37),Z3506⟩,⟨(R u79 Z660 79),(R (R Z1628 u28 28) u64 64),(R (R Z2565 u52 52) u58 58),Z3756⟩,⟨Z944,Z1818,(R u115 Z2838 115),Z3987⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4081,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1190,Z2048,Z3303⟩,⟨(R u14 Z466 14),Z1393,(R u14 Z2347 14),Z3569⟩,⟨(R u79 Z775 79),Z1659,(R u115 Z2646 115),Z3810⟩,⟨(R (R Z1011 u28 28) u52 52),(R Z1870 u108 108),Z2906,Z4006⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4104,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1220,(R u121 Z2096 121),Z3325⟩,⟨Z532,Z1511,Z2409,Z3620⟩,⟨(R u21 (R u1 Z836 1) 21),Z1729,Z2689,Z3835⟩,⟨(R u21 Z1044 21),(R u37 Z1913 37),(R u121 Z2939 121),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4031 u60 60),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1062 85),(R u101 Z1935 101),(R u121 Z2944 121)⟩,⟨⟨(R u76 Z181 76),Z4110,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1226,Z2117,Z3331⟩,⟨(R u76 Z542 76),Z1530,(R u79 Z2421 79),Z3651⟩,⟨(R u85 (R u65 Z868 65) 85),Z1752,(R u37 (R u21 Z2710 21) 37),Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4050,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1108 85),(R u101 Z1985 101),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z343 79),(R Z4130 u60 60),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1280 121),(R (R Z2193 u44 44) u59 59),Z3427⟩,⟨(R (R u76 Z613 76) u108 108),(R u79 Z1582 79),Z2485,Z3712⟩,⟨Z923,(R Z1791 u51 51),Z2792,Z3908⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4068,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1159 85),Z2028,(R Z3210 u122 122)⟩,⟨⟨(R u1 Z417 1),(R Z4157 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1358,(R u101 Z2316 101),Z3514⟩,⟨(R u14 Z690 14),Z1636,(R Z2589 u122 122),Z3762⟩,⟨(R u115 Z969 115),(R (R Z1839 u44 44) u52 52),Z2859,Z3992⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4086,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1197,Z2055,Z3308⟩,⟨Z479,(R u85 Z1475 85),Z2372,Z3577⟩,⟨Z797,(R u101 (R u65 Z1692 65) 101),(R u115 Z2678 115),Z3821⟩,⟨Z1016,(R u101 Z1894 101),(R u57 Z2923 57),(R Z4012 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4036,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1940 101),(R u121 Z3029 121)⟩,⟨⟨(R u76 Z187 76),Z4115,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1231,(R (R Z2140 u44 44) u58 58),Z3339⟩,⟨(R u76 Z546 76),Z1541,Z2444,Z3656⟩,⟨Z894,Z1756,(R u101 (R u85 Z2736 85) 101),Z3882⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4054,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1129,(R u101 Z1996 101),Z3187⟩,⟨⟨Z353,Z4136,Z353,Z353⟩,(R (R Z1311 u28 28) u58 58),(R Z2218 u108 108),Z3458⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u79 Z1591 79),(R Z2511 u51 51),Z3718⟩,⟨Z927,(R u115 Z1799 115),Z2797,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4073,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1169 85),Z2034,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨⟨(R u65 Z441 65),(R Z4163 u62 62),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1366 u28 28) u59 59),Z2329,Z3524⟩,⟨(R u79 Z753 79),Z1648,(R u115 Z2630 115),Z3773⟩,⟨(R u115 Z980 115),Z1845,(R (R Z2880 u52 52) u64 64),Z3996⟩⟩,⟨⟨⟨Z154,Z4095,Z154,Z154⟩,Z1202,Z2064,(R Z3315 u127 127)⟩,⟨(R u76 Z499 76),(R u85 Z1490 85),(R u63 Z2385 63),Z3613⟩,⟨(R u79 Z811 79),Z1712,(R u115 Z2682 115),Z3827⟩,⟨Z1027,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4040,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1081 21),(R u37 Z1960 37),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4120,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u57 Z1245 57),(R (R Z2164 u108 108) u122 122),Z3359⟩,⟨(R u79 Z551 79),Z1554,(R Z2459 u64 64),Z3663⟩,⟨Z899,Z1761,Z2753,Z3886⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4059,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1140 21),(R u101 Z2000 101),Z3198⟩,⟨⟨Z380,Z4142,Z380,Z380⟩,Z1331,Z2222,Z3500⟩,⟨(R u14 Z628 14),Z1608,Z2560,Z3724⟩,⟨Z934,(R u115 Z1810 115),(R u63 Z2814 63),Z3984⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4077 u62 62),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1182,Z2045,(R u63 (R Z3237 u59 59) 63)⟩,⟨Z455,(R Z1390 u92 92),Z2340,Z3564⟩,⟨(R u79 Z772 79),Z1656,(R u115 Z2643 115),Z3780⟩,⟨Z992,(R Z1866 u108 108),Z2887,Z4000⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4099 u62 62),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1216,(R u57 Z2076 57),Z3321⟩,⟨(R Z510 u78 78),Z1501,(R u63 Z2394 63),Z3617⟩,⟨(R u76 Z822 76),Z1726,Z2686,Z3831⟩,⟨(R Z1039 u92 92),(R u37 Z1908 37),(R u121 Z2936 121),Z4022⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4045,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1103 85),(R u37 Z1971 37),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨(R u79 Z331 79),Z4125,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u121 Z1268 121),(R (R Z2169 u108 108) u122 122),Z3399⟩,⟨(R u79 Z557 79),(R u63 Z1562 63),Z2477,Z3680⟩,⟨Z904,Z1770,(R Z2777 u62 62),Z3903⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4063 u62 62),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1145 21),Z2017,(R Z3205 u122 122)⟩,⟨⟨Z404,(R Z4146 u62 62),Z404,Z404⟩,(R Z1339 u122 122),(R u37 Z2291 37),Z3508⟩,⟨(R (R Z669 u69 69) u78 78),(R (R Z1629 u28 28) u64 64),(R (R Z2567 u52 52) u58 58),Z3758⟩,⟨(R Z959 u51 51),Z1819,(R u115 Z2839 115),Z3988⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4082,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1191,Z2049,Z3304⟩,⟨Z469,Z1447,Z2358,Z3570⟩,⟨Z777,(R u37 (R u1 Z1666 1) 37),(R u115 Z2674 115),Z3811⟩,⟨(R Z1012 u52 52),(R u37 (R Z1888 u5 5) 37),Z2908,Z4008⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4105,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1221,(R u121 Z2100 121),Z3326⟩,⟨(R (R Z533 u12 12) u15 15),(R u14 Z1512 14),(R u79 Z2412 79),Z3632⟩,⟨(R u21 (R u1 Z842 1) 21),Z1732,Z2690,Z3841⟩,⟨(R u21 Z1046 21),(R u37 Z1915 37),(R u121 Z2940 121),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4032 u62 62),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1065 85),(R u101 Z1936 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u76 Z182 76),(R Z4111 u60 60),(R u76 Z182 76),(R u76 Z182 76)⟩,Z1227,Z2135,Z3333⟩,⟨(R u79 (R u76 Z543 76) 79),Z1533,(R u79 Z2426 79),Z3652⟩,⟨(R u85 (R u65 Z873 65) 85),Z1753,(R u37 (R u21 Z2716 21) 37),Z3875⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4051,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1109 85),(R u101 Z1986 101),(R u121 Z3138 121)⟩,⟨⟨(R u79 Z344 79),(R Z4131 u62 62),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1288,(R (R Z2194 u44 44) u59 59),Z3428⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z1584,(R Z2486 u108 108),Z3713⟩,⟨Z924,Z1796,Z2793,Z3909⟩⟩,⟨⟨⟨Z87,Z4069,Z87,Z87⟩,(R u85 Z1166 85),Z2029,(R u63 Z3226 63)⟩,⟨⟨(R u65 Z434 65),(R Z4158 u62 62),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2317 101),Z3515⟩,⟨(R u14 Z691 14),Z1641,(R Z2591 u122 122),Z3763⟩,⟨Z970,(R (R Z1842 u44 44) u52 52),Z2862,Z3993⟩⟩,⟨⟨⟨Z139,Z4087,Z139,Z139⟩,Z1199,Z2057,Z3309⟩,⟨(R u76 Z488 76),(R u85 Z1482 85),(R Z2379 u78 78),Z3578⟩,⟨(R u79 (R u76 Z808 76) 79),(R u101 (R u65 Z1698 65) 101),(R u115 Z2679 115),Z3823⟩,⟨Z1018,(R u101 Z1895 101),(R u57 Z2924 57),(R Z4013 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4037,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,Z1957,(R u121 (R u115 Z3039 115) 121)⟩,⟨⟨Z190,Z4116,Z190,Z190⟩,Z1235,(R (R Z2141 u44 44) u58 58),Z3341⟩,⟨(R u76 Z547 76),Z1544,(R (R Z2456 u44 44) u64 64),Z3658⟩,⟨Z896,Z1757,(R u101 (R u85 Z2742 85) 101),Z3883⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4055,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1130 21),(R u101 Z1997 101),Z3188⟩,⟨⟨Z377,Z4137,Z377,Z377⟩,(R (R Z1312 u28 28) u58 58),(R Z2219 u108 108),Z3488⟩,⟨Z618,(R u79 Z1596 79),(R u121 (R u115 Z2516 115) 121),Z3719⟩,⟨Z929,Z1800,Z2802,Z3981⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4074,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1170 85),Z2042,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R Z4165 u60 60) u62 62),(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1367 u59 59),Z2330,Z3525⟩,⟨(R u79 Z759 79),(R Z1653 u92 92),(R u115 Z2639 115),Z3774⟩,⟨(R u115 Z982 115),Z1848,(R (R Z2881 u52 52) u64 64),Z3997⟩⟩,⟨⟨⟨Z157,Z4096,Z157,Z157⟩,Z1213,(R u57 Z2067 57),Z3317⟩,⟨(R u76 Z500 76),(R u85 Z1493 85),Z2387,Z3614⟩,⟨(R u79 Z813 79),Z1723,(R u115 Z2683 115),Z3828⟩,⟨Z1031,Z1905,(R u57 Z2928 57),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4041,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1082 21),(R u37 Z1961 37),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z4121 u60 60),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u57 Z1248 57),(R (R Z2166 u108 108) u122 122),Z3388⟩,⟨Z554,(R u63 Z1557 63),(R (R Z2460 u44 44) u64 64),Z3665⟩,⟨Z901,Z1762,Z2765,Z3898⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4060,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1142 21),Z2009,Z3199⟩,⟨⟨Z400,Z4143,Z400,Z400⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2278 37),Z3501⟩,⟨(R u79 Z656 79),Z1620,(R (R Z2562 u52 52) u58 58),Z3733⟩,⟨Z936,(R u115 Z1811 115),(R u63 Z2815 63),Z3985⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4079,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1187,Z2046,Z3301⟩,⟨Z459,(R Z1391 u92 92),(R u14 Z2342 14),Z3566⟩,⟨(R u79 Z773 79),(R Z1657 u92 92),(R u115 Z2644 115),Z3782⟩,⟨Z1001,(R Z1868 u108 108),Z2888,Z4001⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4100 u62 62),(R u76 Z172 76),(R u76 Z172 76)⟩,Z1217,(R u57 Z2080 57),Z3322⟩,⟨Z512,(R u14 Z1503 14),(R u63 Z2399 63),Z3618⟩,⟨Z823,Z1727,Z2687,Z3832⟩,⟨(R Z1040 u92 92),(R u37 Z1910 37),(R u121 Z2937 121),Z4023⟩⟩⟩,⟨⟨⟨⟨Z35,Z4046,Z35,Z35⟩,(R u85 Z1105 85),(R u37 Z1972 37),Z3105⟩,⟨⟨Z332,Z4127,Z332,Z332⟩,(R u121 Z1271 121),Z2170,Z3422⟩,⟨Z558,(R u63 Z1566 63),(R Z2482 u108 108),Z3689⟩,⟨Z906,Z1774,(R Z2778 u62 62),Z3904⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4065,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1154,Z2022,(R Z3206 u122 122)⟩,⟨⟨Z405,Z4154,Z405,Z405⟩,(R (R Z1340 u92 92) u122 122),Z2299,Z3509⟩,⟨(R u14 Z683 14),(R Z1630 u64 64),Z2579,Z3759⟩,⟨(R Z962 u51 51),Z1822,Z2842,Z3989⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4083,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1193,Z2051,Z3305⟩,⟨(R u14 Z476 14),(R u21 Z1449 21),Z2361,Z3572⟩,⟨(R u14 Z791 14),(R u37 (R u1 Z1672 1) 37),(R u115 Z2675 115),Z3816⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1889 101),Z2909,Z4009⟩⟩,⟨⟨⟨Z177,Z4106,Z177,Z177⟩,Z1222,(R u121 Z2102 121),Z3327⟩,⟨(R (R Z534 u12 12) u15 15),(R u14 Z1514 14),Z2413,Z3642⟩,⟨(R u21 (R u1 Z847 1) 21),Z1735,Z2691,Z3854⟩,⟨(R u21 Z1052 21),(R u101 Z1932 101),(R u121 Z2941 121),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4034,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1066 85),(R u101 Z1937 101),(R u121 (R u115 Z3027 115) 121)⟩,⟨⟨(R u76 Z184 76),(R Z4112 u62 62),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1228,(R (R Z2138 u44 44) u58 58),Z3337⟩,⟨(R u79 (R u76 Z544 76) 79),Z1537,(R Z2429 u127 127),Z3653⟩,⟨(R u85 (R u65 Z875 65) 85),Z1754,(R u37 (R u21 Z2719 21) 37),Z3880⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4052,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1110 85),(R u101 Z1987 101),(R u121 Z3150 121)⟩,⟨⟨(R u79 Z346 79),Z4133,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1293,(R (R Z2195 u44 44) u59 59),Z3430⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u79 Z1585 79),(R Z2487 u108 108),Z3715⟩,⟨Z925,(R u115 Z1797 115),Z2794,Z3914⟩⟩,⟨⟨⟨Z88,Z4070,Z88,Z88⟩,(R u85 Z1167 85),Z2030,(R u63 Z3227 63)⟩,⟨⟨(R u65 Z437 65),(R Z4159 u62 62),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2320 101),Z3519⟩,⟨(R u14 Z692 14),Z1642,(R Z2592 u122 122),Z3764⟩,⟨(R u115 Z971 115),(R (R Z1843 u44 44) u52 52),Z2863,Z3994⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,Z1200,Z2058,(R Z3311 u127 127)⟩,⟨(R u76 Z489 76),(R u85 Z1487 85),Z2382,Z3579⟩,⟨(R u79 (R u76 Z809 76) 79),(R u101 (R u65 Z1703 65) 101),(R u115 Z2680 115),Z3825⟩,⟨Z1019,(R u101 Z1898 101),(R u57 Z2925 57),(R Z4014 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4038,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1078 21),Z1958,(R u121 (R u115 Z3040 115) 121)⟩,⟨⟨(R u14 Z258 14),Z4118,(R u14 Z258 14),(R u14 Z258 14)⟩,(R u57 Z1239 57),(R Z2142 u58 58),Z3351⟩,⟨(R u76 Z548 76),(R Z1547 u78 78),(R Z2457 u44 44),Z3660⟩,⟨Z897,Z1758,(R u101 (R u85 Z2745 85) 101),Z3884⟩⟩,⟨⟨⟨Z61,Z4056,Z61,Z61⟩,(R u21 Z1131 21),(R u101 Z1998 101),Z3193⟩,⟨⟨Z378,(R Z4138 u60 60),Z378,Z378⟩,(R Z1313 u58 58),(R Z2220 u108 108),Z3491⟩,⟨(R u14 Z624 14),(R Z1601 u127 127),Z2541,Z3721⟩,⟨Z930,(R u115 Z1801 115),Z2803,Z3982⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4075,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1171 85),Z2043,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R u65 Z447 65),(R Z1388 u92 92),(R u14 Z2333 14),Z3536⟩,⟨(R u79 Z760 79),(R Z1654 u92 92),(R u115 Z2641 115),Z3775⟩,⟨Z983,Z1860,(R (R Z2884 u52 52) u64 64),Z3998⟩⟩,⟨⟨⟨Z160,(R Z4097 u60 60),Z160,Z160⟩,Z1214,(R u57 Z2070 57),Z3318⟩,⟨(R u76 Z501 76),Z1496,(R u63 Z2388 63),Z3615⟩,⟨(R u76 Z820 76),Z1724,Z2684,Z3829⟩,⟨(R Z1036 u92 92),(R u37 Z1906 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4042,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1083 21),(R u37 Z1969 37),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z300,(R Z4122 u62 62),Z300,Z300⟩,(R u57 Z1251 57),(R (R Z2167 u108 108) u122 122),Z3390⟩,⟨(R u79 Z555 79),Z1558,(R (R Z2461 u44 44) u64 64),Z3668⟩,⟨Z902,Z1763,Z2766,Z3900⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4061,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1143 21),Z2011,Z3200⟩,⟨⟨Z401,Z4144,Z401,Z401⟩,(R (R Z1337 u92 92) u122 122),(R u37 Z2284 37),Z3505⟩,⟨(R u79 Z657 79),(R Z1627 u28 28),(R (R Z2563 u52 52) u58 58),Z3752⟩,⟨Z941,Z1813,(R Z2829 u51 51),Z3986⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4080,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1189,Z2047,Z3302⟩,⟨(R u14 Z465 14),(R Z1392 u92 92),(R u14 Z2344 14),Z3568⟩,⟨(R u79 Z774 79),(R Z1658 u92 92),(R u115 Z2645 115),Z3783⟩,⟨(R Z1010 u28 28),(R Z1869 u108 108),Z2905,Z4002⟩⟩,⟨⟨⟨Z174,Z4103,Z174,Z174⟩,Z1219,(R u121 Z2093 121),Z3323⟩,⟨Z528,(R u14 Z1506 14),(R Z2404 u15 15),Z3619⟩,⟨Z830,Z1728,Z2688,Z3833⟩,⟨(R Z1041 u92 92),(R u37 Z1911 37),(R u121 Z2938 121),Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4047 u60 60),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1106 85),(R u37 Z1974 37),(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨(R u79 Z334 79),Z4128,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u121 Z1274 121),Z2188,Z3424⟩,⟨(R u76 Z592 76),(R u63 Z1571 63),(R Z2483 u108 108),Z3707⟩,⟨Z920,Z1783,Z2790,Z3906⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4066,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1156 85),Z2023,(R Z3207 u122 122)⟩,⟨⟨Z406,Z4155,Z406,Z406⟩,Z1341,(R u101 Z2304 101),Z3510⟩,⟨(R u14 Z684 14),(R (R Z1631 u28 28) u64 64),Z2583,Z3760⟩,⟨Z967,Z1825,(R u115 Z2851 115),Z3990⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4084,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1195,Z2052,Z3306⟩,⟨(R u14 Z477 14),(R u21 Z1456 21),Z2367,Z3574⟩,⟨(R u14 Z792 14),(R u37 (R u1 Z1677 1) 37),(R u115 Z2676 115),Z3817⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1890 101),Z2910,Z4010⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4108,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1223,(R u121 Z2106 121),Z3328⟩,⟨(R u79 (R u76 Z539 76) 79),(R u14 Z1517 14),(R u79 Z2415 79),Z3645⟩,⟨(R u21 (R u1 Z849 1) 21),Z1749,Z2693,Z3861⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),(R u121 Z2942 121),Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
