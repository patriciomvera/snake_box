import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 7583834161) (lf 121510599237781) (lf 3227907)) (node (lf 110512261111941) (lf 4362575925) (lf 53332690034775) (lf 125353990062096)) (node (lf 963853893275631750) (lf 56630687948871) (lf 128108608413863) (lf 126457259802696)) (node (lf 30239321546759) (lf 6375989263) (lf 9445818464107210014928) (lf 30239321546759))) (node (node (lf 13221601413) (lf 1466419) (lf 999917878962077846) (lf 3326241)) (node (lf 114910844559501) (lf 140200686117039) (lf 140202699579599) (lf 1376296)) (node (lf 972861642219094152) (lf 1035945575462789254) (lf 132506789159081) (lf 131956428636256)) (node (lf 819750800968704134) (lf 62127843418185) (lf 1859795) (lf 819750800968704134))) (node (node (lf 10134610055) (lf 4026966052) (lf 1008925627771322520) (lf 3227973)) (node (lf 117108257235091) (lf 1153027620231151776) (lf 9445746397716005191840) (lf 117659019165736)) (node (lf 35736342700049) (lf 8560226109437932765320) (lf 69826572574823) (lf 35736342700049)) (node (lf 128104447385737) (lf 114912724066449) (lf 8188166204) (lf 128104447385737))) (node (node (lf 40134926016521) (lf 105015642742935) (lf 6510321755) (lf 3195235)) (node (lf 47830433718291) (lf 117111747322053) (lf 130307497681061) (lf 125356540198966)) (node (lf 123708011454609) (lf 14027432133) (lf 1144046262788341966) (lf 123708011454609)) (node (lf 11879702695) (lf 5839151123) (lf 1153061709118554334) (lf 11879702695)))) (node (node (node (lf 1106053) (lf 62126769446929) (lf 990909030104334484) (lf 3326211)) (node (lf 110512261243017) (lf 12953559227) (lf 69825498701903) (lf 1245208)) (node (lf 2147688470) (lf 118211393167559) (lf 1044962122311188646) (lf 123159530176596)) (node (lf 1324087979945549830) (lf 14027448463) (lf 9445818464106941382832) (lf 1324087979945549830))) (node (node (lf 7231862348606289805445) (lf 1378131176279400466) (lf 119311441764505) (lf 3309863)) (node (lf 7674638256168252850316) (lf 1144019871287689390) (lf 53332690051105) (lf 1638472)) (node (lf 12550627475) (lf 44535120437257) (lf 1080992018976014504) (lf 131956831289446)) (node (lf 22542605918217) (lf 53331750363153) (lf 2056315) (lf 22542605918217))) (node (node (lf 13355901063) (lf 846776247694688404) (lf 8255152219) (lf 3293511)) (node (lf 10268876933) (lf 1613893) (lf 1859683) (lf 131952670539816)) (node (lf 1297089471455625232) (lf 181425459019852) (lf 1648379043718676558) (lf 1297089471455625232)) (node (lf 1044928033423917192) (lf 132506252353737) (lf 69827243663455) (lf 1044928033423917192))) (node (node (lf 79791760605864921497911300) (lf 104465886920854) (lf 6510321741) (lf 3285391)) (node (lf 47832446984211) (lf 125907571875973) (lf 1044961022799544484) (lf 109964048269376)) (node (lf 2751766533) (lf 14832738501) (lf 1974385) (lf 2751766533)) (node (lf 12819226791) (lf 14698602707) (lf 1148555359906676926) (lf 12819226791)))) (node (node (node (lf 2483101701) (lf 132504104607919) (lf 51682885648454) (lf 3326217)) (node (lf 13758472325) (lf 69823350956087) (lf 12913288357932669026382) (lf 109961363914776)) (node (lf 88520954929301) (lf 118210990497927) (lf 128108608659657) (lf 139652204838996)) (node (lf 96218610196615) (lf 16040845519) (lf 1007667) (lf 96218610196615))) (node (node (lf 4764803079) (lf 12550856883) (lf 123709622493385) (lf 3326259)) (node (lf 369322658980085779) (lf 35738289143856) (lf 53332622835744) (lf 1867876)) (node (lf 12684894349) (lf 43985364615176) (lf 925805) (lf 12684894349)) (node (lf 22542538801160) (lf 123709085573321) (lf 17114816731) (lf 22542538801160))) (node (node (lf 22541666164743) (lf 34638307680279) (lf 16846135515) (lf 3244363)) (node (lf 117108257235077) (lf 55531042054213) (lf 1876069) (lf 116560312827956)) (node (lf 12953329817) (lf 14631420108) (lf 132507192058063) (lf 12953329817)) (node (lf 1523886) (lf 8855446076609906966728) (lf 69827176546398) (lf 1523886))) (node (node (lf 92919001325703) (lf 16845873339) (lf 15101305051) (lf 3187075)) (node (lf 100615582834835) (lf 954875284611965060) (lf 61029808365639) (lf 125357211287616)) (node (lf 55528088969221) (lf 15906480269) (lf 62129789829200) (lf 55528088969221)) (node (lf 16040583343) (lf 1744981) (lf 141303419248833) (lf 16040583343)))) (node (node (node (lf 10000343173) (lf 132503030800529) (lf 119311441649815) (lf 3326235)) (node (lf 113811198713999) (lf 106115691405495) (lf 123710025162959) (lf 125354526933016)) (node (lf 119307280490633) (lf 127007486173319) (lf 128108608430249) (lf 131955757547606)) (node (lf 127004935774343) (lf 53331750412361) (lf 67076786634802) (lf 127004935774343))) (node (node (lf 9597689991) (lf 33538661834789) (lf 1008925627905638600) (lf 3326271)) (node (lf 14161207443) (lf 35738154827808) (lf 141302345474257) (lf 100066832859176)) (node (lf 990895282853200020) (lf 119310502125705) (lf 132507057823949) (lf 990895282853200020)) (node (lf 92919941079177) (lf 123709085573265) (lf 8255283293) (lf 92919941079177))) (node (node (lf 22541666164741) (lf 34088551858198) (lf 16846119067) (lf 3178845)) (node (lf 14295670933) (lf 55531042021381) (lf 59380406698052) (lf 109963377180726)) (node (lf 15101075617) (lf 7315529805) (lf 140203773452495) (lf 15101075617)) (node (lf 499749) (lf 5839167571) (lf 141304358887615) (lf 499749))) (node (node (lf 92918464454789) (lf 16845856923) (lf 15101305037) (lf 100065222246416)) (node (lf 118209782161559) (lf 47834058006599) (lf 60480052543526) (lf 116561655005256)) (node (lf 125906229436549) (lf 7449747535) (lf 141303419363565) (lf 125906229436549)) (node (lf 4362477609) (lf 6174711876) (lf 141303352131776) (lf 4362477609))))) (node (node (node (node (lf 155653) (lf 35737416572945) (lf 990910679573217476) (lf 3252619)) (node (lf 92919001391241) (lf 532541) (lf 69825498701915) (lf 126453501706256)) (node (lf 963870385950048390) (lf 56630687883271) (lf 131407143297191) (lf 131954818023496)) (node (lf 56628540153895) (lf 14027448519) (lf 9445818464107210014896) (lf 56628540153895))) (node (node (lf 11074183301) (lf 3691421747) (lf 999917328870719638) (lf 3162407)) (node (lf 6493974569610265067656) (lf 140200551866551) (lf 1008928926708973774) (lf 1474612)) (node (lf 972865490711134344) (lf 1035945575865442438) (lf 1080992019110461640) (lf 139653010145376)) (node (lf 1035923583082487942) (lf 62128917192781) (lf 1859763) (lf 1035923583082487942))) (node (node (lf 11208351879) (lf 103366241173668) (lf 1794139) (lf 3342661)) (node (lf 12147925139) (lf 9445602264933595480224) (lf 9445746397716005126304) (lf 123156577386536)) (node (lf 53328528744465) (lf 8560262138234951729288) (lf 62129856897103) (lf 53328528744465)) (node (lf 792726454291169416) (lf 132506252353741) (lf 8188035132) (lf 792726454291169416))) (node (node (lf 40134926082057) (lf 104465887019174) (lf 6241869909) (lf 3309923)) (node (lf 30238247673863) (lf 125907840344261) (lf 130307497435301) (lf 126456051843126)) (node (lf 1008911880453030032) (lf 14832771277) (lf 1080995317645164718) (lf 1008911880453030032)) (node (lf 12819243183) (lf 14430150867) (lf 1153061709118554302) (lf 12819243183)))) (node (node (node (lf 1204357) (lf 106114751783081) (lf 990910679573102740) (lf 3350935)) (node (lf 7379454317793297612932) (lf 12685107381) (lf 69825364451415) (lf 92369177608216)) (node (lf 1677901832) (lf 127007486189767) (lf 1071984270166769830) (lf 125358553464916)) (node (lf 1324114368224616454) (lf 14966972615) (lf 9445818463007429755056) (lf 1324114368224616454))) (node (node (lf 1105927) (lf 12282405043) (lf 123709622509769) (lf 3326247)) (node (lf 7674638256168252850312) (lf 1581121) (lf 53332555735073) (lf 1736788)) (node (lf 14698111123) (lf 43985364631620) (lf 1941613) (lf 139653412798566)) (node (lf 26940786663433) (lf 62127843385361) (lf 1040507) (lf 26940786663433))) (node (node (lf 13356032135) (lf 103366241058964) (lf 6376087635) (lf 3342663)) (node (lf 12147957909) (lf 46734412161093) (lf 6913040483) (lf 139649252048936)) (node (lf 1297089473536073752) (lf 1695949) (lf 1648386740367253582) (lf 1297089473536073752)) (node (lf 1044931881915957384) (lf 123709085524113) (lf 69827243663423) (lf 1044931881915957384))) (node (node (lf 84122371432583) (lf 855784546461073558) (lf 6241820749) (lf 3309935)) (node (lf 47832446984199) (lf 125908377247941) (lf 1062975421309026468) (lf 116561118134336)) (node (lf 6778331173) (lf 15906480325) (lf 62129856946257) (lf 6778331173)) (node (lf 11745419407) (lf 14430134419) (lf 141304358904033) (lf 11745419407)))) (node (node (node (lf 4630585349) (lf 132503030849681) (lf 51682885648406) (lf 3227927)) (node (lf 112159850864772) (lf 174826644299830) (lf 12913288357382577635406) (lf 116558433779736)) (node (lf 119307280507029) (lf 127007083520135) (lf 128108608659625) (lf 123159664394326)) (node (lf 127005338443943) (lf 16040714383) (lf 811091) (lf 127005338443943))) (node (node (lf 2617434119) (lf 12282388627) (lf 123709622493337) (lf 3162431)) (node (lf 10134659219) (lf 35738289143840) (lf 53332488618016) (lf 1884262)) (node (lf 14832607393) (lf 114912455614661) (lf 7584194637) (lf 14832607393)) (node (lf 26391030841352) (lf 132505178595529) (lf 17114816699) (lf 26391030841352))) (node (node (lf 40133852209159) (lf 30239992635415) (lf 14832853147) (lf 3293515)) (node (lf 117110136316053) (lf 46734143692805) (lf 59930162520133) (lf 123157382692916)) (node (lf 15100813465) (lf 1679437) (lf 132507192058031) (lf 15100813465)) (node (lf 401445) (lf 8855446076609906933904) (lf 69827176546366) (lf 401445))) (node (node (lf 110511187370119) (lf 12819325083) (lf 14832853205) (lf 3219847)) (node (lf 118207768879251) (lf 1026932878649892996) (lf 56631493189671) (lf 126456722931776)) (node (lf 99517145063557) (lf 1695823) (lf 62129789829168) (lf 99517145063557)) (node (lf 16040452239) (lf 50583239802948) (lf 141304291786976) (lf 16040452239)))) (node (node (node (lf 11074084997) (lf 132504104607889) (lf 999917878962176198) (lf 3211553)) (node (lf 113261375774854) (lf 140200686117051) (lf 140202833862871) (lf 126454038577176)) (node (lf 720660063086346376) (lf 127008023044231) (lf 132506789388489) (lf 139652339056726)) (node (lf 127005875364007) (lf 62127843434569) (lf 2056419) (lf 127005875364007))) (node (node (lf 10134560903) (lf 32988906012708) (lf 1008925627905638552) (lf 3350935)) (node (lf 7748434236364146507923) (lf 141300197744801) (lf 141302345441489) (lf 105564391079976)) (node (lf 990895282853200012) (lf 119311039013001) (lf 16108069068) (lf 990895282853200012)) (node (lf 128104984289447) (lf 132505178595473) (lf 8255152189) (lf 128104984289447))) (node (node (lf 40133852209157) (lf 30239925518358) (lf 9224371956933029675162) (lf 3211615)) (node (lf 117110136283269) (lf 11953868503918762827780) (lf 59380406698020) (lf 116560447045686)) (node (lf 106113677861009) (lf 6241755205) (lf 140203773452463) (lf 106113677861009)) (node (lf 892965) (lf 6107603027) (lf 141304358756543) (lf 892965))) (node (node (lf 110510650499205) (lf 9224227824150620029082) (lf 14832804045) (lf 105562780467216)) (node (lf 118209782145171) (lf 56630151028807) (lf 56631426072614) (lf 117661166649416)) (node (lf 98967322140804) (lf 6375989319) (lf 132507192107217) (lf 98967322140804)) (node (lf 3288670225) (lf 121510599237843) (lf 3162371) (lf 3288670225))))) (node (node (node (node (lf 155655) (lf 62126769446953) (lf 990910679573217428) (lf 3260675)) (node (lf 110511187435657) (lf 499765) (lf 53332690001999) (lf 131951059927056)) (node (lf 1253401) (lf 12027664488512367419398) (lf 1071984270166999238) (lf 139651399532616)) (node (lf 56627600613383) (lf 14966989007) (lf 8892402629997261095088) (lf 56627600613383))) (node (node (lf 13221666949) (lf 3557187603) (lf 123709622509781) (lf 3211559)) (node (lf 7674566190327676371080) (lf 140200551833775) (lf 1843297) (lf 1490998)) (node (lf 972865490711117960) (lf 1646665) (lf 1049465172316979368) (lf 131956697071716)) (node (lf 1035927981531652230) (lf 53331750395921) (lf 1728691) (lf 1035927981531652230))) (node (node (lf 13355835527) (lf 103366241173652) (lf 6376104027) (lf 3211591)) (node (lf 14295408787) (lf 1153027620231053472) (lf 9445746397715736690848) (lf 125355600674856)) (node (lf 53330676293657) (lf 8560262142083443769480) (lf 69826572574799) (lf 53330676293657)) (node (lf 1044931881915957412) (lf 123709085556881) (lf 7248511036) (lf 1044931881915957412))) (node (node (lf 79790579942186610048679940) (lf 104465887019158) (lf 53332555767885) (lf 3342691)) (node (lf 47830433718279) (lf 125908377215173) (lf 1062977070778040516) (lf 131953610063926)) (node (lf 1351717) (lf 15906513101) (lf 1144046262788145326) (lf 1351717)) (node (lf 11879702671) (lf 14698586323) (lf 1153061709118423230) (lf 11879702671)))) (node (node (node (lf 1204359) (lf 132503030849705) (lf 1761367) (lf 3178761)) (node (lf 9731940485) (lf 12953559221) (lf 69825364418639) (lf 100065759117336)) (node (lf 17593863946248) (lf 113812943986823) (lf 1071983720075411622) (lf 126458065109076)) (node (lf 1324114369164140550) (lf 16040714439) (lf 1007715) (lf 1324114369164140550))) (node (node (lf 1543577607) (lf 12550840499) (lf 123709622509721) (lf 3227955)) (node (lf 7674638256168252833928) (lf 35738356260897) (lf 53332622934096) (lf 1753174)) (node (lf 119859250946194) (lf 40136872591368) (lf 7584194661) (lf 139654083887216)) (node (lf 26940786647049) (lf 62128917192721) (lf 1007707) (lf 26940786647049))) (node (node (lf 7305658333200028598407) (lf 1499191) (lf 14967087323) (lf 3162443)) (node (lf 14295441557) (lf 55530505183301) (lf 194620404039779) (lf 100067638165556)) (node (lf 1297089473536073744) (lf 1794253) (lf 1648386740300070990) (lf 1297089473536073744)) (node (lf 1044931881915941000) (lf 132505178546321) (lf 69827243532351) (lf 1044931881915941000))) (node (node (lf 92918464454791) (lf 12819341499) (lf 12839366271999406669900) (lf 3342703)) (node (lf 10256632912558071889926) (lf 125907840311429) (lf 1062977070777794724) (lf 117660629778496)) (node (lf 29139809902597) (lf 13758931085) (lf 62129856946225) (lf 29139809902597)) (node (lf 16040452263) (lf 14698569875) (lf 141304358904001) (lf 16040452263)))) (node (node (node (lf 4630814725) (lf 106114751733905) (lf 47834259308566) (lf 3277079)) (node (lf 96216999387271) (lf 174830805057599) (lf 123710025195735) (lf 117657945423896)) (node (lf 88520954929289) (lf 127008023109831) (lf 132506789404873) (lf 125358687682646)) (node (lf 100616656707719) (lf 8781650092566125265038) (lf 811059) (lf 100616656707719))) (node (node (lf 4764917767) (lf 12550824083) (lf 119311307448473) (lf 3211583)) (node (lf 14161191059) (lf 292768064666468384) (lf 123710025212121) (lf 1966192)) (node (lf 846764701211852940) (lf 119310502125765) (lf 7315693645) (lf 846764701211852940)) (node (lf 26391030824968) (lf 114912858284177) (lf 16846119099) (lf 26391030824968))) (node (node (lf 40134925950983) (lf 34638307581975) (lf 14967070931) (lf 3342667)) (node (lf 12147925125) (lf 55531042086981) (lf 55531981545509) (lf 139650057355316)) (node (lf 12953329809) (lf 5436448837) (lf 140203907735759) (lf 12953329809)) (node (lf 499761) (lf 8855446076609772716176) (lf 69827176415294) (lf 499761))) (node (node (lf 110512261111943) (lf 16845889723) (lf 123709890928845) (lf 83572547584016)) (node (lf 100615582834823) (lf 1026937276964839556) (lf 61029808136231) (lf 131954281152576)) (node (lf 125906229469349) (lf 5436465223) (lf 62129789599792) (lf 125906229469349)) (node (lf 8781505959783715618958) (lf 6174711890) (lf 141304291786944) (lf 8781505959783715618958)))) (node (node (node (lf 13221568645) (lf 1080969475564880040) (lf 999917878962176150) (lf 3244321)) (node (lf 44533509529617) (lf 106115691372719) (lf 140202833862863) (lf 131951596797976)) (node (lf 7969714099905612644488) (lf 963883583378350214) (lf 132506789388457) (lf 125359358771296)) (node (lf 127005338427527) (lf 62128917192783) (lf 2056403) (lf 127005338427527))) (node (node (lf 11208302727) (lf 4026966066) (lf 977398781112287384) (lf 3178821)) (node (lf 10268876947) (lf 869299194305052832) (lf 9445746397716005191888) (lf 109962437656616)) (node (lf 990895282853150860) (lf 8560262142083443769540) (lf 15906668748) (lf 990895282853150860)) (node (lf 97318121808009) (lf 123709085556937) (lf 7315628093) (lf 97318121808009))) (node (node (lf 22541666230281) (lf 34088551759894) (lf 1810525) (lf 3318163)) (node (lf 1237015) (lf 11953940561512800755716) (lf 55531914428452) (lf 117659958689846)) (node (lf 123705863905425) (lf 7315497029) (lf 131407143362735) (lf 123705863905425)) (node (lf 499725) (lf 5704933395) (lf 140204578824383) (lf 499725))) (node (node (lf 92919001325701) (lf 1548349) (lf 1008927827197329612) (lf 109960827043856)) (node (lf 118209782145159) (lf 56630687899719) (lf 60480052314150) (lf 123158724870216)) (node (lf 125355601207428) (lf 7449731143) (lf 132507057660081) (lf 125355601207428)) (node (lf 7583703081) (lf 119311307530389) (lf 3187075) (lf 7583703081))))) (node (node (node (node (lf 141838207991812) (lf 62125695639569) (lf 972894631594852500) (lf 3293443)) (node (lf 110512261177481) (lf 106115557187765) (lf 69825498701911) (lf 139647641436176)) (node (lf 18143619768329) (lf 12027736546106405347334) (lf 1071984270166999206) (lf 117661971955796)) (node (lf 56628540137479) (lf 16040730831) (lf 9445818464107209818288) (lf 56628540137479))) (node (node (lf 13221798021) (lf 3691405331) (lf 119311441764553) (lf 3227943)) (node (lf 7674638247921714299016) (lf 864796144299327662) (lf 53332690051153) (lf 1572928)) (node (lf 18925436955) (lf 40136939708425) (lf 1080992019110232232) (lf 139653278580836)) (node (lf 1384489) (lf 62128917192777) (lf 137454121795762) (lf 1384489))) (node (node (lf 11208417415) (lf 99517749035156) (lf 6241869907) (lf 3227975)) (node (lf 117110136283283) (lf 1153027620096835744) (lf 9445746396616225063072) (lf 126455112319016)) (node (lf 53330676293649) (lf 8560262142083443753096) (lf 69826438291535) (lf 53330676293649)) (node (lf 8560081976655523119240) (lf 132505178579089) (lf 2089087) (lf 8560081976655523119240))) (node (node (lf 79791760533807327459983364) (lf 100617260679318) (lf 6510321749) (lf 3211631)) (node (lf 47832447000599) (lf 117111478853765) (lf 1062977070778040484) (lf 139650191573046)) (node (lf 3557105701) (lf 14027432077) (lf 1144045712428351662) (lf 3557105701)) (node (lf 16040468655) (lf 14295916691) (lf 1153061708313116862) (lf 16040468655)))) (node (node (node (lf 9798992004) (lf 106114751783057) (lf 52232641372183) (lf 3211529)) (node (lf 13758505101) (lf 1564735) (lf 12913153249393756520526) (lf 105563317338136)) (node (lf 2147688456) (lf 127008023060679) (lf 132506789404901) (lf 131955623329876)) (node (lf 100617059377319) (lf 13893165199) (lf 1007699) (lf 100617059377319))) (node (node (lf 2617319431) (lf 12148170899) (lf 119311441666201) (lf 3309875)) (node (lf 3422740499) (lf 35738221944865) (lf 53332622934048) (lf 1835104)) (node (lf 14832607387) (lf 43985364631560) (lf 7584194637) (lf 14832607387)) (node (lf 26391030841380) (lf 101553901283135817486237712) (lf 8523833435) (lf 26391030841380))) (node (node (lf 1122313) (lf 34638307680295) (lf 14832853203) (lf 3195211)) (node (lf 99516071190661) (lf 42336097181701) (lf 15504023779) (lf 105565196386356)) (node (lf 10805780625) (lf 1794255) (lf 140203907735783) (lf 10805780625)) (node (lf 1532079) (lf 132506252353681) (lf 69826438225983) (lf 1532079))) (node (node (lf 110510650499207) (lf 12685107355) (lf 123709890978005) (lf 3252619)) (node (lf 10256777044238822162438) (lf 125908377182341) (lf 1892455) (lf 123158187999296)) (node (lf 55528894308389) (lf 15906611405) (lf 62129722499121) (lf 55528894308389)) (node (lf 12819226767) (lf 981902380739747986) (lf 141304358772929) (lf 12819226767)))) (node (node (node (lf 9463472261) (lf 132504104607913) (lf 51682885550102) (lf 3326231)) (node (lf 113809185431687) (lf 174830805049398) (lf 140202833862875) (lf 123155503644696)) (node (lf 119307280507017) (lf 118211393151111) (lf 132506789404841) (lf 126458199326806)) (node (lf 127005875314855) (lf 1712209) (lf 679987) (lf 127005875314855))) (node (node (lf 4765048839) (lf 1482805) (lf 123709622395033) (lf 3309887)) (node (lf 10403111059) (lf 35738289045536) (lf 141302345474265) (lf 2080894)) (node (lf 990879889287708812) (lf 119311039013063) (lf 893029) (lf 990879889287708812)) (node (lf 97318121824421) (lf 132506252353743) (lf 139654822838458) (lf 97318121824421))) (node (node (lf 40133315338245) (lf 34088551858214) (lf 14967070875) (lf 3211601)) (node (lf 14295408773) (lf 46734412128261) (lf 59930162274341) (lf 105565330604086)) (node (lf 15100813457) (lf 6241787981) (lf 140203907735727) (lf 15100813457)) (node (lf 892977) (lf 1728595) (lf 69826371108926) (lf 892977))) (node (node (lf 84122371432581) (lf 12550824091) (lf 15101305045) (lf 1179664)) (node (lf 118207768879239) (lf 1630279) (lf 60480052543558) (lf 139650862661696)) (node (lf 125905424130181) (lf 6376005711) (lf 62129655382064) (lf 125905424130181)) (node (lf 1450033) (lf 5704925252) (lf 141304291655872) (lf 1450033)))) (node (node (node (lf 11074117765) (lf 1080961229026295952) (lf 972895731106496662) (lf 3293473)) (node (lf 2951695242168969052172) (lf 140200686117047) (lf 140202699612375) (lf 139648178307096)) (node (lf 972865490711134356) (lf 1035941177416278150) (lf 128108474212521) (lf 126458870415456)) (node (lf 127005875298439) (lf 53331750395977) (lf 2056371) (lf 127005875298439))) (node (node (lf 13355786375) (lf 3557179428) (lf 1008925627905540248) (lf 3195205)) (node (lf 99516071190675) (lf 1153027620231151792) (lf 8302034753247350751392) (lf 116559507521576)) (node (lf 1318945) (lf 7969930299079227113608) (lf 1957999) (lf 1318945)) (node (lf 128104984289445) (lf 132505178579145) (lf 8188166236) (lf 128104984289445))) (node (node (lf 40133852274697) (lf 100617327796375) (lf 53332555817045) (lf 3162467)) (node (lf 30238247673875) (lf 11953940565911115702276) (lf 59380406452260) (lf 123157516910646)) (node (lf 123708011454617) (lf 7315628109) (lf 140203773255855) (lf 123708011454617)) (node (lf 892989) (lf 6107619411) (lf 140203773386943) (lf 892989))) (node (node (lf 110511187370117) (lf 4362575925) (lf 1826911) (lf 123154966773776)) (node (lf 819738705199775878) (lf 47833655336967) (lf 131407277777063) (lf 125357748158536)) (node (lf 1368103) (lf 7449862223) (lf 141303419314385) (lf 1368103)) (node (lf 4362477585) (lf 121510330785941) (lf 3195139) (lf 4362477585))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd42397c2fd0821 0x8ac1324731893e 0x3540b9824a8e67 0x1cde2d585d48e6b) (w 0xfca39cc3d90825 0x74239dc5bf0b1e 0x175214dc29b0542 0x88c11e473d8b1e)) (q (w 0x1d0614682448e7f 0x96a3a1c4a10835 0x105a3a2c4fb0b2a 0x168c283474785fa) (w 0x1d2e07381088e93 0x4b23a6c59d0bc1 0x9be09b813d04de 0x104a3a7c59104b1))) (q (q (w 0x88c12c47518b2e 0x1d561ec83f48ea7 0x10823abc5ab0b85 0x101a3acc4990612) (w 0x13da3adc0db05ce 0x34c202475d8996 0x1d86339864e8ebf 0x13023b1c15f0d5d)) (q (w 0x10d438447658bde 0x10cc37c47678dfa 0x13723b3c767086e 0x147c37847698b26) (w 0x1baa3b5c6bb0dd2 0x13923b6c6e9086a 0xc3c284476f8a3e 0x1dce187841e8ee3)))) (q (q (q (w 0x8fa3bac5ab0ba1 0x163c2e847778446 0x1dee17084028ef3 0x1df637484370ddd) (w 0x1dfe38284370e45 0x1e0635484370d5d 0x17523c1c5ab0ba5 0x443bb47858522)) (q (w 0x1e26170840a8f0f 0xada3c5c217058d 0x15042ba478d851e 0x1e462ab81d08f1f) (w 0x9123c9c19504cd 0x1e5e0638795845e 0x3a3ccc217057d 0xf8c202479b8622))) (q (q (w 0x1e7e1ec83f68f3b 0x1b42309c66f0c25 0xd12368c0cb019a 0x185a3d0c34306c2) (w 0x31420546178c16 0xada3d1c2e108f6 0x8cc00747a58522 0x1ea60c782688f4f)) (q (w 0x10223d5c2a303a1 0x5d417282490b4a 0x1ebe10b81cc8f5b 0x1bba3d8c4cb09b9) (w 0x1aba3d9c15302a2 0x169413347b582a6 0x1ee62cb83f68f6f 0x159a3ddc5410bad))))) (q (q (q (q (w 0xda41a84567871a 0xfb4095845a8f7b 0x54406581248f7f 0x3dc079800e8f83) (w 0x3d4078800e8f87 0x148410b81ca8f8b 0x1f2623d87888f8f 0xae23e5c29104ad)) (q (w 0x32409247cd8412 0x1f4617284e88f9f 0x8f22dac5b50b4d 0x1d8433347d38b2e) (w 0x1f5e2a487d58692 0x18023ecc0610ce9 0x14ec27247db8cde 0x1c3ed86508fbb))) (q (q (w 0x88c11d47db8692 0x1f8633786508fbf 0x10423f1c58d09b5 0x88c12b47e5890e) (w 0x182630586088fcf 0x1362305c22f0175 0x1fae1f987e98b26 0x1e523f6c2310b4d)) (q (w 0x8c40e847958186 0x1fc61ec84108fdf 0xfda3f9c5ab0b7d 0xa6416047f58b26) (w 0x1bc416886e88fef 0x1b8429686e48ff3 0x1ff61d384b28ff7 0x7423ffc53d0b01)))) (q (q (q (w 0x39c20b48018b66 0x201629885c09007 0x1a403c2d107e5 0xfd2300c6030c02) (w 0xb0a301c23f0b2e 0x1c0a404c1e903c2 0x432405c6ff0a5a 0xfa42da480d80ba)) (q (w 0x2046031832c901f 0x422409c2810b85 0xb4436c481581ba 0xd742df48178dc2) (w 0x66c3f782649033 0x207611582429037 0xcba40fc28f0ba5 0x208e0318821874e))) (q (q (w 0x209616c82d30dfd 0x8f2413c3a90965 0x204c14088298b22 0x20ae1d3832a9027) (w 0x16fa416c59504ad 0x1362417c3f50b1e 0x19441a448318b1a 0x20ce14381d08ca3)) (q (w 0x170a41ac28b03a1 0x20e61f988378b1e 0x20ee1d383ad0cf9 0x1a41ec5910ba9) (w 0x12ba2fdc5fd0bf6 0x38c08645fd88fe 0x2106111825a907f 0x16fa421c2ef09d1)))))) (q (q (q (q (q (w 0x16442e148458a5a 0xbbc2054847847a 0xf9c11985a69093 0x213603b80a49097) (w 0x169a427c3e30839 0x170213bc27904ee 0x196a428c531050a 0x124c3b0c3490ec2)) (q (w 0x2136046884c8927 0x16cc0d082a30bd1 0x2240924853839e 0x215e1f1840690ab) (w 0x216611f859509b5 0x216e2c483650b05 0x6ca42ec1eb0135 0x164c27b485f80c6))) (q (q (w 0xb02431c41510c3 0x219e14688658536 0x1742434c3ab065d 0xa740e8486b8a82) (w 0x24080486d8532 0x156c0e8486f8016 0xb140f3821e90e3 0x21d624c841a90e7)) (q (w 0xb0443bc28903a1 0xfa424a841a90f3 0x21f61f5841e90f7 0x126c2f2487f81f6) (w 0x17433e4881853e 0x132c27c488380c6 0x18fe339863e910b 0x221e116817d0485)))) (q (q (q (w 0x99a444c159058d 0x92a445c0490096 0xe342b2488d82ca 0x22462c984fa911f) (w 0x48a449c4cf0a0d 0x6c1234895807a 0xb1244bc0cf024a 0xa7443b48998422)) (q (w 0x1fda44dc2c5058e 0x226c10881d110ee 0x22762c684f68fef 0x131244fc3bd098d) (w 0x3d40d148a1876e 0x228e131826503c2 0x1702452c07f0f9d 0xbdc28648a78a5a))) (q (q (w 0x1782455c53f1153 0x14b426f48ad8a7e 0x22c6024850c915f 0xb02459c1e10589) (w 0x66c13148b590da 0x22e629f84f6916f 0x1d5a45dc8910829 0xa640e848bd88ba)) (q (w 0x22fe14f82628533 0x92a460c425109d 0x2202461c0190036 0x224420848818bde) (w 0x11c0d048c585fa 0x1c32463c1e904c2 0x1052464c70f0a82 0x78c0e848cb85fa))))) (q (q (q (q (w 0x233e01f8508919b 0x178a468c0d3080d 0x90a469c50d0b36 0x168c12348d58b46) (w 0x23661f188d091af 0xa6c16281e70bc5 0x1826304800691b7 0x108246ec4950841)) (q (w 0x143c28448df8936 0x18419848e1899e 0x2396108883291c7 0x98a473c3ab0aed) (w 0x99a459c29d1166 0xa7441948e9833e 0x23b616382c511d7 0xaa2477c2fd09f9))) (q (q (w 0xa943d548f184da 0x23ce0bc82468f57 0x99a47ac1ed04c5 0x23de115873303d2) (w 0xd12478c73311e2 0x126c20e48f98626 0x2c004810291f7 0x223613e888c91fb)) (q (w 0x1a1247fc53f0bd1 0x169a480c2050406 0x784134490384e2 0x241e3d58732920b) (w 0x13ea484c01f0279 0x23c4122490b8996 0x81c34e48f18456 0xa7c399490d8cea)))) (q (q (q (w 0x244640085e2921f 0x1ad2489c2e502f9 0x167c2f149158a5a 0x24662678504922f) (w 0xa7614e89050589 0x1bd2482c01d080d 0x200248dc67b040e 0x24762f385e50aae)) (q (w 0x19061a487e10c81 0x14b429787e185ba 0x23b447288b4923f 0x8ac1178102916b) (w 0x23b600f817c91cb 0x1d62021c04310b9 0x10a446c47598856 0x1d06065874090bb))) (q (q (w 0x1a426c14f1099 0x17fc00346078c0e 0x1e30280068bff 0x8a2302c62d0451) (w 0x18c4114462d8c5e 0x18be32683488453 0xd22318c64f0691 0x19541a4464d8ca6)) (q (w 0x193e33284cc8693 0x1332329c6610999 0x197c26646558cc6 0x18ce3388632899b) (w 0x18ba311c6710c45 0x19c4266462f8ce2 0x17fe33985fe899b 0x194a318c6730c61))))))) (q (q (q (q (q (q (w 0x19bc31346538ce6 0x191e33786468c4f 0x1a302c66f0c09 0x197430f40078cd2) (w 0x192632e86488c3f 0x1932303c65d0c0d 0x18ec31c464d8cba 0x186631d86188c73)) (q (w 0x1842315c63b0c55 0x18ec31046118c76 0x8a631d82288c43 0x216231dc81b04d1) (w 0x12741a8465d82de 0x91c00d817c8cbf 0x14e41e185808cc3 0x199624b865e8cc7))) (q (q (w 0x19a60ba822f048d 0x3a337c7ab04c9 0x239a338c0c101a2 0x136a339c2090a5a) (w 0xbfc300481b83ae 0x2166209841707c2 0x236639382d10e09 0x3a473c209056d)) (q (w 0x5cc123492181ea 0xedc25e49238456 0xf9c0074925893a 0x81c02e81b4924f) (w 0x24ae15082c49253 0xb1c160820f0531 0x1ff60a287fc8533 0x24b60f181ef0145)))) (q (q (q (w 0x8b4497c0230485 0x18f416d4887910e 0x92c476813c9263 0x136c2c685be9267) (w 0xf741ed87da926b 0x24e61d38330926f 0x6ba3dcc7b90479 0x221c122493b82fe)) (q (w 0x83c0e84887845a 0x6d402780ac927b 0x24fe0d3816511da 0xaf24a0c0df0c01) (w 0xe8c1a44943851e 0x9540854945873a 0x2526061800e928f 0x3be003861501dd))) (q (q (w 0x24f24a5c2050571 0x89c12c4887910e 0x16624a7c0df129b 0xa7c35b44d389a6) (w 0x165c12c49518d4a 0x25560a286a692a7 0x136426d817105b5 0x256606d800e92af)) (q (w 0x10124adc18309f5 0xc243a1495d81b2 0x258606d840492bf 0xcc40da84d70aed) (w 0x18224b1c063074e 0xed405649658302 0x1ee046807b06a2 0x25024b3c1550ced))))) (q (q (q (q (w 0x18c086494181c6 0x25ae031810e92d3 0x12ca4b6c52d09b1 0x16ac453496f88ce) (w 0xaf414f85f292e3 0x14b44174973858e 0x25de358897588ce 0x19044ab49798d56)) (q (w 0xb0a320c58d0b5a 0x841794957851e 0x36409e840906da 0x364213840486db) (w 0x137c02c82da92f7 0x18bc31e816b036a 0xe8c32085bf08c2 0x14b44b18577073a))) (q (q (w 0xa6c2f442db8d62 0xfc40fe82da8c83 0x18c432b42db92f2 0xb4435443af875e) (w 0x258e187841a8caf 0x9124bcc30906a1 0x109c20e497d8456 0x164087497f87c6)) (q (w 0x17b414f891c9303 0x26162ca84fa9307 0x261e07e80fb001d 0x26264a8828d0579) (w 0x17124c5c4cb0b31 0xb543f5498d83aa 0x94c2cc498f8a6a 0xd5441885be9323)))) (q (q (q (w 0x25fc35449938a6a 0xd427d49958d56 0x266626584da932f 0xfd41fc82d5126d) (w 0x26761bf84f69337 0xcc4cb499f86f6 0x26861478256932f 0x13624d1c54f0b11)) (q (w 0x8ac13149a58996 0x26a6146824a934f 0x179a4d5c35f09b1 0xc3c28249ad8a9e) (w 0x26c62a78515135f 0x10224d9c4cb132d 0x6ac08749b587c6 0x26e6031832e936f))) (q (q (w 0x17424ddc53709bd 0x26f624484b106f2 0x26fe29b81d50b81 0x17024bdc3e312f5) (w 0x9c00748319062 0x1aa44bd86aa9383 0x25ac22e84671387 0x271e03189c2938b)) (q (w 0x74c29b87e3137d 0x27260cd826a937f 0x1ac241fc051107d 0x75c4c649cb937e) (w 0x17a42a785f8931b 0x153c28549cd8bca 0x274610881d0939f 0x274e1f180d90811)))))) (q (q (q (q (q (w 0x270c19882c90d56 0x271422e84ab138e 0x271614785d48957 0x266a255c4670955) (w 0xddc4c0810f00a2 0x266e25584b3095e 0x18c4e3c16b0369 0x270e4e589c313ab)) (q (w 0x275e2df81df0b85 0x270c4ecc3f50b1e 0x20544ca49c38956 0x18c25584af08fe) (w 0x257c1a84995821e 0x26564cd899493b7 0x7424cdc36f06a1 0x25544ca49dd8426))) (q (q (w 0x1aa421389da93bf 0x11cc23d86b707c6 0x12ac4ec89d50d56 0x2aa4edc9cb1386) (w 0x3c0378351012e 0x1ec49f8249045e 0x1aa433b8887079a 0x364239847b034e)) (q (w 0x14fc40f407b8be6 0xf3410d85870586 0x1ec35a86a90cee 0x171c2d585bf0a56) (w 0x1ee0a1813f094a 0xa3403d89d90d55 0x26544ef89db13aa 0x272c16d84ab1386)))) (q (q (q (w 0xd6439d407b8d62 0x119c257409786aa 0x12ae2d685c285b7 0x207e28a854f0a0d) (w 0x221e2a9819b0a0d 0x17a203dc07b0d59 0x3f420f493f8b36 0xf8c21149958622)) (q (w 0x272e1ed83f29387 0x27562f6829b1239 0x17b4108829b1221 0xa3406c897c9223) (w 0x276e0c181b093b3 0x277e21383e312c5 0xd124f0c2f70841 0xda417949e3861e))) (q (q (w 0x31c4f2c405080e 0xb2419649e78016 0x10143de840693d3 0x122424186508f7b) (w 0x27ae29685768907 0x12ca4f6c38d0bd1 0xea425843a5874a 0x27c62cf824693df)) (q (w 0x27ce06e82f70845 0x27d621185a10a11 0x1fae233852d0fd5 0x2a24fbc8670d6d) (w 0xf8c3ad42138426 0x27e62d685be8eb7 0xd0a4fdc2830571 0x256217ac7a105ea))))) (q (q (q (q (w 0x7419e4959818e 0x31c20349fd868a 0x24be497824493ff 0xcfa500c1f10ac5) (w 0x37412e4a038076 0xfac0074a058842 0x1ffe2aa87fe940f 0x282606c88350489)) (q (w 0x282e47685a50491 0xe64195837b0961 0xb3429a84d8941b 0x267e4cf84b089b3) (w 0x267c1bc837509ed 0x283e333854a933f 0x5e05580170151 0xae2508c54f0b09))) (q (q (w 0x127c20d4a1383fe 0x285e14085c0942b 0xd4250cc38d063d 0x100c23a8a1b88de) (w 0x1c30a80ec943b 0x18560a189ee800f 0xc8a4f7c2910565 0x1cc0074a1f8716)) (q (w 0x1fc06781249443 0x289623f84109447 0x20c2513c2d107f1 0x21e2514c2d10a5a) (w 0xa762f7829f053a 0x233a43cc54f1221 0x14e42c548cf807a 0x28ae07c841c9223)))) (q (q (q (w 0x492516c3a70961 0xeb42bb4a2f80ee 0x236e46d88769463 0x13da519c38b063d) (w 0x17f217dc54305f6 0xbf41954a35827e 0x47c01d8124946f 0x244e17389129473)) (q (w 0x28ee2fd863d05b9 0x102251ec13f095d 0x22443974a3f87ca 0xa3c06e826902fe) (w 0x1d1e17e87370e8e 0x2f605e80c9001d 0x23d2448c4cf09cd 0xf8c20f48f583e2))) (q (q (w 0x244e489840a9483 0x3a521c0470345 0x15142e84a45808e 0x3840728608948f) (w 0x19441a488591493 0x55449e82c690b3 0x179447a88009497 0x100a526c7ab0bce)) (q (w 0x244a527c43105ca 0x10943ce49138862 0x244e489824694a3 0x23ca529c1e10345) (w 0x3544a44a5581aa 0xa0c4c682b89293 0x10ac1e484c494af 0x111422583f494b3)))))))) (q (q (q (q (q (q (q (w 0x296e07384148897 0xb1c16082731199 0x100c012840494bb 0x91411789c094bf) (w 0x5140844a618496 0xa34530840894c7 0x10cc3af4a6581b2 0xf2421584bc94cf)) (q (w 0x35c173840a94d3 0x29b61e784c294d7 0x1564537c30b0a09 0x29ce0ba824a94e3) (w 0x9ba53ac54f0bc1 0x12742f340918122 0x48253cc55514ef 0xb942034a7b8112))) (q (q (w 0x29fe26787d094fb 0x2a0620e838b083d 0x101a541c145095d 0x1d0a542c40506d2) (w 0x9cc2f24a87862a 0x16ac3c2427984f2 0x2a2e23a840a9513 0x2a3620d80490839)) (q (w 0x107a547c2810e7d 0x17c0864a91808e 0x178450085e49527 0x2a262438a889403) (w 0x97254ac0710395 0xecc1a34a9782fe 0x2a6e047826e9533 0x12fa54ec59d1519)))) (q (q (q (w 0xb942054a9f877a 0x126c25e4aa181a6 0x2a961f384049547 0x116a553c3e714f9) (w 0x142a22dc4970b62 0xa0c4024aa9861e 0x2aae1f48a8c900b 0x8ea556c2050ae9)) (q (w 0xfac3b94aaf8502 0x2ace065811e9563 0x2b2330c0890cc1 0x2ade1e38ab5811e) (w 0x4d255cc3b30b11 0x5942764abb811a 0x14960d38524957b 0x162255fc30b0689))) (q (q (w 0xc7c20d4ac18aaa 0x54406581389587 0x2a8621a8aa0958b 0x1e7606984290f39) (w 0x13a2563c3e90839 0xd1a564c5a102f6 0x3045534acb8792 0x2b360398122954f)) (q (w 0x99a567c29f04d1 0x34c1234ad1832e 0x2b56115824695a7 0x2b5e21b80890245) (w 0x2b52330c6610241 0xa041594ad982ea 0xd2c1db87fe95b7 0x1d4412d47ff8bd6))))) (q (q (q (q (w 0x2fc067800e95bb 0x107418d8a0695bf 0x23c09b4a078842 0x8b41214ae188f2) (w 0x82c0e84ae382ea 0x2b9e1ec841495cb 0x2ba61af84450691 0x19da575c18909f5)) (q (w 0x5143444aed828e 0x2bc6233883895df 0x2bce1f380c70c15 0x2bd61d883bd06a1) (w 0x1d46073875104b1 0x11ec57bc47306a1 0x28561f48a1495f3 0x88c1128015000d))) (q (q (w 0x108257dc23d0482 0x1dea57ec0f9085a 0x2bfe2d0877b88ea 0x158a580c1db0b89) (w 0x8ea581c1f30726 0x22ca582c2851602 0x21dc46d8b078b3e 0x236e14f85ef0582)) (q (w 0x3ac12d80370829 0x2c2e1ba83069613 0x91413e88bd0811 0x109c3ad48bd81a6) (w 0x2c3624d8afc8eb7 0x104a449c19b1125 0x169412347798ef2 0xf8c2138a7c961f)))) (q (q (q (w 0x2c4e26789ae9623 0x2c5629f847f0bcd 0x108a58bc36b05e1 0x121c2e84b198b3a) (w 0x119c3aa4b1b8b56 0x2b8e1438ae2963b 0x2194419829b1131 0x3d4038811a9133)) (q (w 0x2c861728408963f 0x139255cc5551571 0x8c41314b2386ca 0x215621b8854964b) (w 0x47c08d80890871 0x2ca62d78598964f 0x211a541c4871505 0x3cc558484788ce))) (q (q (w 0x1dce21787729563 0x2a9a595c3710a75 0x10c457f4aa7886a 0x2ac62178ab095ff) (w 0x2b12492c5eb1249 0x55c5704ac5851a 0x263e235898e95c3 0x236a44cc5ed1131)) (q (w 0x8044fd48db82a2 0xa760ac829c965b 0xf4e1ea834b07a5 0x264a1eac3e713cd) (w 0x11ac04b499386ae 0xd0c01282f4812f 0x21f6059887c93cf 0xd22597c16f0eed)))))) (q (q (q (q (q (w 0x1a42232c45f08ca 0x16623ecc8830fb2 0x3a412886090c9e 0x104c39b82ff05fa) (w 0x17ac53648838822 0x2cc60c1825a94db 0x1052599c3cb098d 0xbf459ac3e101c2)) (q (w 0x130c1e4843c966f 0x20b427c4b398982 0x132c17e84f6905b 0x2cf6073810a9677) (w 0x2cfe1e484310979 0x131a5a0c59307e9 0xf24218847702b2 0xc043ed4b438be2))) (q (q (w 0x1ce420880e1168b 0x18c432d8490968f 0x102419a84049693 0xfa4211433592b2) (w 0x3a4113825a9697 0x11ac40c83f2969b 0x1fc41bb832e969f 0x33c51747f185f2)) (q (w 0x3cc05f811e945f 0x2d4e0738adc96a3 0x26a606981731351 0x1ada5aac2f30811) (w 0x121c35b4b578e6e 0x1d5c35b4b598d5a 0xd342268b5496b7 0x14b44cc4b558946)))) (q (q (q (w 0x8bc54a800e96bb 0x2a5610580d3048a 0x9141178191001d 0x156c2f44b5f81a6) (w 0xa6c23f8b5916c3 0x22c25b1c4af16b2 0x46c15e810303e2 0x2d545b085f28207)) (q (w 0x117420482f30696 0x40c09f82bb16c6 0x2d7c54a81c10a46 0x10a421a89a90416) (w 0x168c2cf897d14e6 0x92c122822f0b4a 0x8b40e880d3051a 0x40e069828d048a))) (q (q (w 0xa6c0e0cb5916ad 0x8b457282bf051e 0x10a4069828d048a 0x271415e41038206) (w 0x10a42f681c09163 0x54410b82bd051e 0x1e2a0e0c28d0206 0xa3408181c102a2)) (q (w 0x7060c881c28207 0x1aba3f1c7e3114d 0x7040e841038206 0x8bc007807115ca) (w 0x34c1258247050e 0x6e43e041c19352 0x24d20dcc1030382 0x11740b286b1122a))))) (q (q (q (q (w 0x5d417987c70ebe 0x3c03881b9150a 0x8bc08185a5080e 0x34c0e089a9048a) (w 0x21c42864103851a 0xeb41d487028373 0x1d7e23384ac8383 0xfd41fc82d3126d)) (q (w 0x108a438c5bd0a5e 0x11e426149158936 0x163c52349a98786 0xec424e84c2938b) (w 0x291e0a08a128763 0x2a56023804b0841 0x2d5601d803f0841 0x174243dc30f10f5))) (q (q (w 0x174a5abc5af0916 0x192c183474f8e9e 0xb5e16b83f68c97 0x2d7e1e283b906a1) (w 0x12ba5b0c5a10811 0x128a5b1c4b106ae 0x3140074b65889a 0x181c314818a96cf)) (q (w 0x1c5453f871696d3 0x14445894a7f8df6 0x2d8c0ff83ae9627 0xe9c37d41ff8962) (w 0x17ee2fd860c96d7 0xae2306c3a70ae9 0x21dc4444b6d83f2 0x2dbe0aa82c29113)))) (q (q (q (w 0x2dc612d859509f1 0x2d5408e4b738306 0x3e41324b7581ee 0x3e44274b778b4a) (w 0x18bc32c846c909f 0x17441bb857096f3 0xb441fb4b7b8a8a 0x1214240865096fb)) (q (w 0x19bc0c787ee96ff 0x33c4794b8184d2 0x2e163d585e89707 0x102a5c3c2cb0fb5) (w 0xb9c0688b89886a 0x2e2e06d840885cf 0x962454c17f1151 0xfd25c6c22301ce))) (q (q (w 0x121c39b4b8f88ce 0x2e4e28785069723 0x91453085a511a1 0x1412468c0d31472) (w 0x2cf25cac5070096 0x191c1834b9780c6 0x60c12b4b998ca2 0x2e760c181b29737)) (q (w 0x4925cdc2231735 0x9925cfc1230166 0x6ca521c2631486 0x173c12e4ba180ba) (w 0x2e9617b850a9747 0x296a325c6090c95 0x39c5d3c25b0b2e 0x2eae2e685989753))))))) (q (q (q (q (q (q (w 0x22525d6c0c90235 0x3040904895808e 0x1c20a4baf81e6 0x2ece23b84c29763) (w 0x296a41ec83d04ad 0x9725dac0e712a6 0x77c26d4bb7881e 0x26143e54bb983b2)) (q (w 0x17ec03347cb8306 0xc0c07588ba80cf 0x22ee0a282b68bf7 0x26162d684630b7d) (w 0x9725ddc47f1079 0x18c0da4bbd8306 0x1f2c5db883c977f 0x2a425dbc1830522))) (q (q (w 0x12c18f4a918096 0x6ec0db84ec9783 0x204e23388128377 0x2f0e296816f1331) (w 0x208a5e2c5ab0b81 0x12b25e3c41b05ee 0x33408f4bc9890e 0x2f36022831e9797)) (q (w 0x200a5e7c02302f5 0x119c5134803890e 0x1d1e243874697a3 0x272a5e9c2d10f71) (w 0x89407749cb88c6 0x2f5627a81b081df 0x5ac5ebc1f90369 0x2f6e070810a97b3)))) (q (q (q (w 0x5c60b882d909b9 0x6160c283031215 0x42a26ec9410211 0x11ac2df494180c6) (w 0x2f7e2a2857497bb 0xac25f0c3cb097d 0x39c39c4be3840a 0x2f9e0c18adc97cb)) (q (w 0x2fa62d684450b7d 0x12bc25884611289 0x2fb614785e697d7 0x2fbe26582d112d9) (w 0x2fc614182010561 0x2fce2ba81d70ae1 0x2e9a56dc14515b5 0xbe0738031005e))) (q (q (w 0x15c2058c1270161 0x49e29785bf06ae 0x2fd61bb837b0655 0x14b42b84bf78592) (w 0x2fee1ec8b4e97f3 0xb6a424c0d71091 0x32c5934bfd827e 0x21ac2c684f897ff)) (q (w 0x184197486b8a82 0x15fe2bf80aa9803 0x17ea1d2c4690749 0x3440904187830e) (w 0x29ee2178a7a8bf7 0x2f2a601c1df0aed 0xb443b44bcb82a2 0x30162d284228ed3))))) (q (q (q (q (w 0x15d2603c1650eed 0x1914585830706fa 0x104407080e50bfe 0x42a585c3d90e72) (w 0x6ca604c05101ca 0x10541838031006e 0x18c41a486451492 0xdfc1bb85749817)) (q (w 0x2d22605c44b1816 0x302c5854c0d97d2 0xf641fa83f706b6 0x302e5cc84149617) (w 0x1052607c0150369 0x304652486090606 0xb5616a89ab07e5 0x2214485837d0a95))) (q (q (w 0x26ae22485989217 0xd245a383011339 0x26624cec3d91822 0x6a60d48b478a6e) (w 0x2f6c0d4816b035d 0x6142658463133a 0xfdc16c83f506b6 0xdf43ba41a987b2)) (q (w 0x304e24684111823 0x206a034c14100d1 0x118c4ce8bdb035a 0xfd41ad84cb030a) (w 0x6b61ec83f705b2 0x1aca0d4c1a90d65 0x10ea0d4c1a9035a 0x6b61a183410792)))) (q (q (q (w 0x3942ff86250319 0xb645ed810b0366 0x105408389fa8877 0x10ec02781ad05ee) (w 0x41420683f10a2a 0x13bc1ec83f70592 0x6b458586b4835b 0xf641fb82d905a2)) (q (w 0x6a60d481f909de 0x6a41ec865707ed 0x118c25541a98d42 0xdd422f8650835b) (w 0x12c42088b63095e 0x14dc2e0443b87b2 0x60c5a687da8957 0xb4416c802f1732))) (q (q (w 0xfdc59e844b06b6 0xf6452d837b07ea 0x1a8432bc0e70e72 0x118c1fa41a98352) (w 0x5c416a899d07b2 0x39407083d90996 0x1ccc352481b8e72 0x1dd4353895113f7)) (q (w 0xb4416c864b06fa 0xf6420881a907ee 0x1ce407280e101ba 0x6340d8481b9036) (w 0x2d8e23c83509617 0x18840a64c1588e2 0xdec2548c178692 0x2f6c20a810900ba)))))) (q (q (q (q (q (w 0xfd4225899d01c2 0x5c40c2881b0352 0x6161ec84cb05aa 0x292430480510215) (w 0x1054002830685ab 0x18c452482d50c8a 0x3744fd42d58692 0xdec246841512a2)) (q (w 0x1a9c16a864587b2 0x112c1ad82d105b2 0xb561ec83f507ee 0xb524cec0370361) (w 0x195c0d4881b030a 0x89c05841858d42 0xbc1a486190c12 0x2cf4225835b05b2))) (q (q (w 0x296c1bd83f507ee 0xbe073873907b2 0x2164224862d0b31 0x28ec303864f05f2) (w 0x39407080e71492 0x2f5a058c35b0822 0x28ec0d4c013002a 0x2c216ac35b05fa)) (q (w 0xfdc35382d50352 0xf64208823707ea 0xb5639c80e501c2 0x2c2c0e9818d0365) (w 0xb560c282d48c33 0x38405882fd1475 0x2c61ad841101ca 0x2c2a32bc7751311)))) (q (q (q (w 0x13d41be83490c56 0x4fc0fb84630cae 0x544c081b1036a 0xfdc1ad80b10026) (w 0x394073823707ea 0x2c61ec84110e72 0xb5232bc5ef0dbd 0xd22058c1850162)) (q (w 0x292451d89b906ee 0x1a9a16ac40f01c2 0x4c00a81b503f2 0x112c604835b05aa) (w 0xf641fa818507ee 0x7ec0a6481b8162 0x6d425483490c42 0x7dc09f8989091a))) (q (q (w 0x260440d82ab036a 0x39c16a8013002a 0x3024058844b030a 0xf641fa83f706b6) (w 0x18c02c87e083f7 0x7ec20a810b06f6 0xfd41fb844b06b6 0x2c6058818507b2)) (q (w 0x18620c2c1590d5d 0xd220fdc5ff0c4a 0x74c0d9481b8916 0x28ea4fdc1b11313) (w 0x1f825ebc013064e 0x42c1bd8013064e 0x2c43504bdb882a 0x1ce42258bda8163))))) (q (q (q (q (w 0xf641fa83f706b6 0x5bc2de82409833 0xfd460dc6a30cba 0x118c42c4c1d87b2) (w 0x38460e8a3b05f2 0xd6c208873901ca 0x21661ec83f507ee 0x1a8c60ec2850481)) (q (w 0xf6442c83f7002a 0x302416a48598162 0xfd41fb835b0896 0xfd460d8c1907b2) (w 0xb5642c80b107b2 0xd2242cc6070c59 0x122c24685ab17f6 0x2c605886a29813))) (q (q (w 0x2c460dc1d50481 0x1641fb8015036a 0x12ca058c3d905aa 0x2c435042d5828a) (w 0x4240188068983f 0x184452484150216 0xd2431c829280d3 0xa0c255461186fa)) (q (w 0x2bc4c583068957 0xd2432886090c8e 0xd43ba85ab06fa 0x10441fa835b08c6) (w 0xfdc16882d90e72 0x1eac2f1498b87b2 0x308e60f86889843 0x309628a83c90679)))) (q (q (q (w 0xf2419e85150d65 0x309e35486b5086e 0x16ec0fc82970561 0x2bc2cc86a71853) (w 0xc041a486390c12 0x2aca615c0350996 0x1df63be8c2d82a6 0x23643958c250e59)) (q (w 0xb4426882c90efe 0x30be48386d891b3 0x236461784371859 0x2e641ba837d155a) (w 0x3741ec8c2b0efa 0xb6401a82f706b6 0x2fe4613477d85a2 0xd241ba837d0602))) (q (q (w 0xb243be80e90c12 0x104401a82f706b6 0xb4416c873907b2 0x308c35784630d46) (w 0xf641fb83f51316 0x236624b83508efb 0x1ecc065828d1265 0x1a24351898b8556)) (q (w 0xfd422e8c1f0efa 0x18623bec3d909a2 0x18625fcc6510c4e 0x1f8419382fd1106) (w 0x220e1a4862b0b56 0x4c00a8bd51731 0x1dd41be888305a6 0x94c4fd4c2b88c6))))))))) (q (q (q (q (q (q (q (q (w 0x18ac30c4c2d8b32 0xd6c61546198c9e 0x1ce41ec8411006a 0x16642248bf89857) (w 0x7ee0fd80af0c32 0x112632784491859 0x1c7c3908511139d 0x186638e86fd0e46)) (q (w 0x1b3c37b89070dad 0x133461485988d9f 0xc04057863d0c66 0xd6c3f08a3b05ba) (w 0xbf40fd4633806a 0x6a431982f9064e 0xd6c06e83d90d9e 0x6c20fdc463006a))) (q (q (w 0xbf40c18a3b002a 0xbe43ed463397ae 0x309c30c46cf85a6 0x6c40bf86a7155a) (w 0x2e6400a837506fa 0x2f5c31986cf1476 0x30ac23181fb01d2 0xfd41fb835b0592)) (q (w 0xf64208803505ee 0x307c3be86890e72 0x1b3c304844883f7 0x18cc5eb83d905a6) (w 0x11261ad803501d2 0xb4c00a8bd5060d 0xdf432888830c8e 0xf6420880350eea)))) (q (q (q (w 0x195c37346198e72 0x2b141468a5d12fa 0x195e15587b30196 0x1b4c36a829d0d99) (w 0x1dfc559429d8cae 0x1b3614d82c48caf 0x195e0af86570bde 0x1c7c28884cf0a11)) (q (w 0xbdc4c586570dfa 0x5fc35183d90822 0x540da81b103ee 0x3a422486331476) (w 0x117406e8619053a 0xf64208803506b6 0xa72224c4630e72 0x1f84074837d0eea))) (q (q (w 0x1124009832717ae 0x307c34481fb08c6 0xfdc1ad845d01ba 0xf64208803507ea) (w 0x3b20fdc77d0e72 0x11943f086170006 0x303a14ec45f06b6 0xa7c13244498026)) (q (w 0x185e0a882bc88cb 0x7ea30cc22b0e81 0x7ee1ec83f508ce 0x992319c19f0a11) (w 0x8ac133465790da 0x1df628a89ce8dab 0x9020aec15d0ced 0x59c60d477f84fe))))) (q (q (q (q (w 0x220e2d783488f67 0x262e19382fd1615 0x7740da809f00cd 0xdf4326409f83aa) (w 0x7762c885d10c5a 0x18b6287854f1231 0x5bc51d84630d9d 0x1972559c35b02da)) (q (w 0x18944c58a3b0b7a 0xfd41fb835b0bfe 0x1ce41ec8411006a 0x1ecc0da498b8482) (w 0xfdc559898b0026 0xf64208803507ea 0x193432a47b38e72 0x13324c5c2f905fa))) (q (q (w 0xb743f0863d0602 0xd6c2dd85991316 0x8f40b783d908c6 0x1ecc0018225047e) (w 0xf6420883f507ee 0x118c328400383f6 0x19544d544cd88d6 0xfdc0b7835b0d9e)) (q (w 0xf64111877707ea 0xd6c51d45bb85fa 0x1dda3d9c3f507ee 0x16ec3d9498b82da) (w 0x262c30383d9165e 0x262e1ae85c48b77 0x16ee07580e90b75 0x7ea4d5c5910b7d)))) (q (q (q (w 0xc39c84110b76 0xbfc367400387b2 0xc44ce41fb8596 0xcc01681b08b77) (w 0x18222ddc5bb082a 0x8fc16c8ae9044a 0x5bc1fa83f70cba 0x8941bd8bb0933b)) (q (w 0xfdc11f899d05b2 0x5bc2dd816f07b2 0x2ace0748414933b 0x2ec2574c54f0bc5) (w 0xf641128a3b0d9e 0x2c2e0b3823e9477 0x112c1fa846b1476 0x16ea51dc3d907ee))) (q (q (w 0x28ee1ec8a3b02ce 0x5b651d816d1839 0x28ee267854f1725 0x26740018c1f02d9) (w 0x5b60018c1f07b2 0x13f24cec1670eed 0x26740b64b938306 0x1a5c59c869c82db)) (q (w 0xb401989fa9763 0x10525eac37b082a 0xbfc02a89fb0066 0x60008bd50fc2) (w 0x253202ac50f09c9 0x89c5d582ff81d2 0xc1c1298414929b 0x5416980130362)))))) (q (q (q (q (q (w 0x19544a685990c12 0x6c24a6c48d07b2 0x2d3430480150026 0x2f560af88649757) (w 0x60420a803113f5 0x1a8a018c5ff01d6 0x8142bb4bd782da 0x303e0c1830697f3)) (q (w 0x14fc2ca89a10bcd 0x306e0c18b9309f6 0x15c202ac4cf00a9 0x22cc5214c1d8a9a) (w 0x22d2459c22b053e 0x18643524a438be2 0x191c0c1894c8c33 0xcbc3c0494d9756))) (q (q (w 0x54408d811f009e 0xddc20a80dd0196 0xc2258b4906f6 0xf641fa8b1d08d6) (w 0x15d25d5c6a7034e 0xd4448685b1115a 0x10f41d883bd0796 0x2ce426184c1072e)) (q (w 0x1a7c2f781591762 0x10341f88bab0d2e 0x69c001847f0162 0xfd422e8b1d0d4e) (w 0x69c5eb43b187b2 0x186434443b18762 0x44a643bd8d46 0xf6460484cd0c9a)))) (q (q (q (w 0x69c001848d0916 0xef430cc46b0b56 0x2c41ec875507ee 0x69c1d886a702da) (w 0xb7460081488763 0x18d431b863f0c3e 0x7e415882b9052e 0xa0c5a4837b06ee)) (q (w 0xc22583f70162 0xf641fa846b163a 0xfda14bc1a70762 0xb761ec83b10352) (w 0xae40da80610291 0xa0c2e081f903b6 0x16ac60487e10c42 0x2c416e8297091a))) (q (q (w 0x2c74001844b07ee 0xec41ec83f508d6 0xa0c5b64297834e 0x186c030814905bb) (w 0x43d980310fe2 0x2d241bd841501d2 0x2c7422583f70c32 0xc05883f508d6)) (q (w 0xa5c1ec81a70762 0xec41ec83f70352 0x24d444685c48003 0x11145a440318a5a) (w 0x6a62dc84d28293 0xa14bc6450d4d 0x1a8a1d8c1a71692 0xc22283b1052e))))) (q (q (q (q (w 0x5b43aa846708d6 0x135c5a34297834e 0xec62658bb90b82 0x13540c689bf035d) (w 0x2e6420a80af0b32 0xec62d580050762 0x16ec26a82290b31 0x302431583b10c12)) (q (w 0xb4414b848d0b56 0x111423583f705b2 0x5b400183d90eaa 0x1702114c001034e) (w 0x136c2c682978506 0xef639986a28763 0x6a41d8c16b0761 0x5241bd8415015e))) (q (q (w 0x69c4c7800307b2 0x41148755163a 0x1c0168bd88293 0x5245a4837b082a) (w 0x263c05883d905b2 0x1d542228b1d0002 0xfdc0d380030452 0x2d1c5cc400787b2)) (q (w 0x6a414b4149800a 0x16ac0a48415015e 0x12341ec82d102d6 0xc2228001131e) (w 0x1d541ec83f7034e 0x16620a4c229000e 0x18042dd84d50c0a 0x19440a483f705b2)))) (q (q (q (w 0x1114003848d0b56 0x5b400183d90eaa 0x1e0d38001131e 0x2e64168816b1375) (w 0x2d3420a818306f6 0x263c1ec800501d2 0xc2228001000e 0x27c2e04005834e)) (q (w 0x52c29b84db0b1a 0x187426683770702 0xc1ec85bb0c02 0x140d380b108ce) (w 0x416882d90eaa 0xf641fb800102d6 0x429b83b08007 0x5643c540018006))) (q (q (w 0x82c43b4003851a 0xa7c2f782c50582 0x1e00086a0800b 0x219204fc2231611) (w 0x2c6366820b1066 0x52604485211595 0xb120a5c7ab1239 0x17a20b6c29b15ca)) (q (w 0x6a62cf822d0f22 0x1712114c99715d5 0xa042e243818a6e 0x8ee2c8823a8763) (w 0x62a266c1470d0d 0x8ec2e144d389e6 0x52621b81488477 0x19da26ac53f0bcd))))))) (q (q (q (q (q (q (w 0x12cc1d685b9829e 0xf6452d45bb827e 0xdec34486a50c0b 0x1d5423584451692) (w 0x18fe1ad83f68c33 0x2d2230ccb1d0c31 0x11141ec86458c7e 0x1b0a366cb1d0eaa)) (q (w 0x1fc4354478b964e 0x1c42a811b009e 0x10341f880cb0f16 0x2b9c06e87b50002) (w 0x186458e86cd06f6 0x86429081ca8c33 0x1e4658e86ae8f17 0x10dc51187c5023d))) (q (q (w 0x2fbc0cd86c68fc3 0x1b243628933106a 0x1f1413185eb14aa 0x1af448387ab149a) (w 0x308c06581530fc2 0x1aca35ec22b0002 0x99c568817f09fa 0xdec1bf8ae701ba)) (q (w 0x1d5423584451692 0x11fc3aa845d0d7a 0x18643c88b1d0456 0x20d439a800e8c33) (w 0x1ccc13180f1031e 0x54c58f822b0f56 0x10dc09046bd8196 0xdec36646c58112)))) (q (q (q (w 0x186435146058c0a 0x2194144816c8c33 0x39c60c416d8bde 0x1114322402f805e) (w 0x19160ac86a68513 0x1914002c0050d4d 0x1b1e3528c230f22 0x1644364c1db0b81)) (q (w 0xa04366c23d0482 0x1b1e30c86c70fc3 0x1fc635c816d0dad 0x1fc400288db0d75) (w 0x1b1c00084a50f6a 0x144427640058f22 0x135c37186d90dc2 0x170427b832f0a56))) (q (q (w 0x16442ca8165005a 0x8f412082c915f6 0xddc1bf841507ee 0x11141ec8b4906f6) (w 0x1e443638105094a 0x1864140875508d6 0x2fd414446bb800a 0x2b4427b86b28513)) (q (w 0x1a8411e82210b2a 0xdec1bf841501ba 0x111400083d91692 0x11ac35d8791094a) (w 0x1430c82810eaa 0xa241428afa800b 0x105406e8ad70d52 0x12942228b4906f6))))) (q (q (q (q (w 0x54c23583d9013e 0x186400286050d12 0x1600387910eaa 0x2072144c4d30b31) (w 0x132c57544d382ea 0x1600286b68c0b 0x1a2230cc90f0d4d 0x1eac5c046bb97ca)) (q (w 0x1b4c56c871c8d8f 0x1a8c06e86188da7 0x1fc61b283408c33 0x37461186c70d49) (w 0x1435d80050e72 0x1b0c3da8bfe8d8f 0x1ae240ec40d07e2 0x144c28246b9920e))) (q (q (w 0x1b8c46b88350ab6 0x205c17e817514e6 0xbdc36286bd0db2 0x1e4a35cc0010d72) (w 0x32c35c46bd8456 0x1ae606e83d907ee 0x1b141fb86cf0d51 0x11ac01a80dd07b2)) (q (w 0x32c35c80e908c6 0x7dc3c646b9800e 0x435c881c8d9f 0x1ce41ec841101ba) (w 0x2c7436386a30eaa 0x135c3d946b9800a 0x89400a81fb0b82 0x8f412083f70b22)))) (q (q (q (w 0xd414081ad07b2 0x5b435342258822 0x1e4400086a102a6 0x89439c46c78d8e) (w 0x141ec86b90d8e 0x8ac56840058d6e 0x1ae605b800e844b 0x2e62363ca491811)) (q (w 0xb4401586b516ba 0x1abc358800f1486 0x1a941158657016e 0x92c39a813902ca) (w 0x1234245828d14e6 0x1e3600285ab17f6 0x195a3c8c4cb1771 0x37435287938456))) (q (q (w 0x1174003878d082a 0x6141ec83f707ea 0x1e443638c0a8f1b 0xb6401586b5114e) (w 0x1ac40078a4305a2 0x35435284d30d5e 0x1c1ec828d0186 0x122c2d58bfb091a)) (q (w 0x1a243c68005030a 0x1e3658e83d907ee 0x1a9c3c6802f0d11 0x1734144478d8d46) (w 0x2e62144c25904b6 0x20760fd859909e2 0xf6420886110ba1 0x3a4128881c8c23)))))) (q (q (q (q (q (w 0x174401a837d0c22 0x11ac23183f70822 0x16ac39b87550e72 0x9463c6800507b2) (w 0x22bc35a85f10005 0x215435886a905a2 0x92c53981650d5e 0x14243828d0ec6)) (q (w 0x2b940e640038196 0x18460ba8ae30a3e 0x1a9c1288003000d 0x54412840038d46) (w 0x92c0de82bc8ec7 0xa3c06e811b051a 0x1d8c00287370e72 0x32c00382510006))) (q (q (w 0xe35186a704a2 0xdc0c5862b1811 0x10543a7825d09ea 0xb4c1fb425187b2) (w 0x1e361698b868ec7 0x189431882d70bfd 0x16bc1be84f50316 0x1e1407485d7107a)) (q (w 0x104401a80010522 0xb5e002873907b2 0x41ec82d900d1 0xf64604848b17b6) (w 0x1a600285ab17f6 0x2df41ec83f70006 0x1a243528ad90d62 0xae2312c3d9000e)))) (q (q (q (w 0x2bac371478583a6 0x147c27484c9099e 0xb6436c86e102ea 0x18ac1fb82c90f1a) (w 0x41ec8c090d8e 0x103c002848d0916 0x1a3440ec0e501c2 0x181241ec625000e)) (q (w 0x181634c869b1366 0xb6442acad90d61 0x302431586050d8e 0x1400083d907ee) (w 0x3741128ad9081e 0x1816003883d0c4a 0x14148800104a1 0x189641a824884a3))) (q (q (w 0xc12880e70d11 0xc9c08546058c0a 0xf641fb841500d2 0x1e2c2fa84c280d3) (w 0x252404383cb032a 0xb6438e88250d02 0x13245758700864f 0x14ac27684eb0a3e)) (q (w 0x5d4269827d0b82 0x43c09f8141064e 0x1e34115801315a2 0x384072881d1492) (w 0x1a2403480dd081e 0xaac2e380010b56 0xb2422e848708fe 0xd6c32686290692))))) (q (q (q (q (w 0xfdc246848b0eaa 0x2642034c00507b2 0x1a6c27b84fb0b92 0x5d427484c9099e) (w 0xb6434886990a3e 0x103c07586090f1a 0xa44128802f05fe 0xb241ad834900d2)) (q (w 0xf64302875507ee 0x123424580070006 0x2154352402f800a 0x1f14362406985a2) (w 0x39649186af0d52 0xf641fb80690d4a 0x1c0178005090e 0xfda193c02f0196))) (q (q (w 0xbfc1ec84f78f1a 0x3ac00180050522 0x1bfc362871c81d7 0x4fc473815c85ff) (w 0x52404481230d6a 0xb2435786a90f02 0x94406e80eb07ee 0x123401783270522)) (q (w 0xc1ec84870916 0xcc2017c007000a 0x1b4c36f40eb86ae 0xf6403483f68293) (w 0x1b62034c0cb000e 0xbfc0a48ad90d8a 0x1b7c36288168293 0x3740a484d101ca)))) (q (q (q (w 0x7fc5dc82b481cb 0x62444241498996 0x1eec0a441898b96 0x2bc26585990312) (w 0x2e6422f80ed053a 0x10ec1ba86130c4e 0x117c593813f0962 0xfdc1ad80e5094a)) (q (w 0x420683f10eaa 0xf64208803501ba 0x14001802f0e72 0x32c0348007020a) (w 0x1a34112869a80d3 0x21643278b2881cb 0xb4c16881fb1492 0xbf4072879f01c2))) (q (q (w 0x104401a80dd000e 0x14017873907b2 0x2bc0ee400780d2 0x118c5cc84f10b32) (w 0x1dd45fd837d0eaa 0xf6420880350b56 0xbc00380050e72 0x1a8c001802f05ae)) (q (w 0x1e2a485d28007 0xbe14086c90481 0x90201ac5f10fed 0x214435a406983b6) (w 0xbc3538645006a 0x1abc00180050b56 0x2be3528005090e 0x18c431a802f0525)))))))) (q (q (q (q (q (q (q (w 0xdf42d58bfb08c6 0xfd41ec84110eea 0xc00283d90e6e 0x2df4327402f815e) (w 0x96431585cd0b32 0xf6420782fd0512 0xd5c19540af8446 0x18243c6834901c3)) (q (w 0x2bc20a876301d2 0xbc1ec809f0002 0x14246848b0006 0x16642798306815f) (w 0x96431485cd0c92 0x1234207828904b6 0xd6c00a87da81cb 0x105407483f7047e))) (q (q (w 0x122c24680af01ca 0xf6404f82230002 0x60178003000a 0xfdc57d81d9047d) (w 0x88c08280010e72 0xbc00183d9013e 0xc00086ba8007 0x61ec83f5005e)) (q (w 0x98a001c88f0a0d 0x11fc47f40058f56 0x27e2a98506805f 0xaf2057c147104d) (w 0x20d412540e582aa 0x9458b40e98196 0x15ca012c4e909ce 0x2a4a076c57706f2)))) (q (q (q (w 0xb8c27641498282 0x14fc28541898a72 0x7ee445800e83bb 0x7240ffc1e10349) (w 0x9f44a14251839a 0xa760a087cc8513 0xd0215ac3c3098d 0x2482169c04f05ee)) (q (w 0x99a16bc123173e 0x5640b642ff81e2 0x54443b82c682db 0xc0e1818b44864f) (w 0x28c20eec2f703b9 0xf0c1a842098412 0xcba21dc3b706eb 0x7c09a445f8752))) (q (q (w 0x17260a1880c89e3 0x142a2e5c1ed04d1 0x5e427445cd8aa2 0xc284460585d2) (w 0x182607386a48007 0x184e3bb81d90e7d 0x29ba2e6c30b0b99 0x7842c146278aa2)) (q (w 0x5fc0ee463583da 0x193e287889083bb 0x2b405281e50439 0x1b160ab80aa8d77) (w 0x224a363cb5f002d 0x115c09646c98ab6 0x1ce6215887a8da7 0x213a3aac49f1695))))) (q (q (q (q (w 0x8ac5c147638852 0x62628d81888f17 0x2eba2e6c5150b99 0x1454313479f8852) (w 0x1eee0ac80348c4f 0xd023e6c5ef17a9 0x167c13547db861a 0x15142a0864a901b)) (q (w 0x205e0c08b988c97 0x2076086804f0681 0x4da412c0770239 0xd84178445788ae) (w 0x168c13243338666 0x20f617b89e8904f 0x1aaa427c0230815 0x66c0e848558002))) (q (q (w 0x21962188b3290b3 0x21ee26785110fa1 0x22160ed81d30aed 0x43c350805d0ced) (w 0x224610082b8911b 0xa3c28685a304c5 0x1de439e82f70a7e 0x2ed2456c413082e)) (q (w 0x39c3a7853f174a 0x1de246dc0e7152e 0x1e1412041dd83ba 0xe0c1a8427f84fe) (w 0x239e10181b48f0b 0x432486c2eb06a1 0x18f416f4921827e 0x24d63df83509247)))) (q (q (q (w 0x128e1a5834d0945 0x250e010801d0149 0x122c4a6c3df0825 0xe842998576931f) (w 0x1042299c65103fa 0xe4c02648ab9156 0x175a026c3190a1a 0xd4218cc73d1156)) (q (w 0x9022ebc361070e 0x21b431d416f82de 0x1cf61118b308c77 0x98a455cb2f0d61) (w 0x2ae41a849918b4a 0x19dc1d486a89367 0x23160c188c49377 0x169a2e4c0e70b91))) (q (q (w 0x165c3f249bf87ca 0x28c624b8a7493d3 0x1cba521c0d30489 0xa8453b4a6f87be) (w 0x2a5e0c18ba894e7 0x2b2e0c182fd1751 0x1352539c55f14e5 0x39c5da8863051e)) (q (w 0x135423f841689ab 0xa3c58a44d581ce 0x2b5e4dd84b095a3 0x98a473c06111cd) (w 0x7dc4ab4ad9833e 0x21ae0c1886a92af 0x1022573c43514f9 0x2e8c5a94aeb81a6)))))) (q (q (q (q (q (w 0x88406e826495f7 0xdb4505813c962b 0x2c5e06986a29417 0x1d7258ec0591491) (w 0x25aa3aec5430602 0x15242e84b1f828a 0x10d4066840a8a93 0x13b426785268ba3)) (q (w 0x14ac0b2852789d6 0x238c2bb81b50592 0x238e192820700c2 0x105a593c5a109d5) (w 0x1cbc17e85930452 0x1cbe035800e8453 0x2072594ca2d0d51 0x2e22207c2f7081e))) (q (q (w 0xf941a8481d85ca 0x2cce0a786789663 0x283a081c1030d45 0x2aca507cb3b0c62) (w 0x19430785ff07c2 0x61c195832f0026 0x166c286406585fa 0x135617e84d48c1f)) (q (w 0x18a2559c0e714c5 0xb941a046298c92 0x2b2c35946498a3e 0x254e4a988ca9673) (w 0x2cee1d983bf06a1 0x13f25a2c15717c1 0x105a27ec86304aa 0x39c5da88630b9e)))) (q (q (q (w 0xb3c02d832c968f 0x12445a4865b0bfe 0x218c20b83df06fe 0xbf4073818714b6) (w 0x5d435142cf966e 0x124614888da865b 0x269a2ffc0630d51 0xbbc275465b832e)) (q (w 0xe342b1486382f2 0x108c0f68503134f 0x17942f3859d101a 0x1fae16887ea901b) (w 0x106a3b9c0f90ee5 0x167459bc49b0856 0x142a5aec8811697 0x9a24fac9f50bbe))) (q (q (w 0x1fc2fd4b6d9782 0x2e0e06d88f29703 0x106a5c3c4670b85 0x42a5c4c3e3084a) (w 0x24625cfc42301ba 0x27f400749198aa2 0x285e2958a169747 0x6825d2c52d0ae5)) (q (w 0x2ea628385050096 0xcba5d5c0010d59 0x3ba5d7c10d13e6 0x8f4016805b0446) (w 0x19da077c109021e 0x2ec635381418282 0x106a5eac04b04d5 0xd941a84bd78612))))) (q (q (q (q (w 0xb444d24bd98706 0x12642158bd697b7 0x133c42c850c97af 0x17fe2ff810a97c3) (w 0x16842864be581ba 0x168420d4bf58836 0x237646e835097f7 0x14125ffc4190641)) (q (w 0x19da600c559062a 0x12c51d4c09810a 0x235c4214c0b8c5a 0x14ac2e24c1982f2) (w 0x308e0ec81ae983f 0x24da613c4610691 0xfe41fa802d0026 0x2942009c109021e))) (q (q (w 0x3ec05d402d81b2 0x106a05dc3eb0466 0x436d4a518b4a 0x43764c298dba) (w 0xeae1d588e29857 0x8dc13e86d10489 0x30b6059810091c7 0x5942c88a1709d9)) (q (w 0x285e1408241047a 0x2e8a398c4a10e61 0xc3c558842f1522 0x26640eb81ae9523) (w 0x1d3459b4c2f82d6 0xa041584c318936 0x30d621684c49867 0x38261bc477097d)))) (q (q (q (w 0x1d8424740e186b6 0x1d3e148874e891f 0x17123b0c2051749 0x107a5d2c40b08ba) (w 0xf8c07c87631466 0x135c5d24a338852 0x11e454f44d78592 0x2e961ee83f4953f)) (q (w 0xc7a61cc31f0845 0x11d444f4c3b8706 0x20de41b83f4913f 0x30d62f7849b1869) (w 0x30f6165852f0e75 0x27e261fc0ff0845 0x119c41749f988c2 0x310623b840a905f))) (q (q (w 0x1072460c49b1181 0x14ac3f94c4381fe 0xb623b802c988b 0x310c1c6829f0bcd) (w 0x310e2f7849b063e 0x101a61ec46b1879 0x7b42b24c47884a 0x2112624c5090a0a)) (q (w 0x233416348458b56 0x14b432e4c4b8582 0x11744ac84088cbb 0x313e11585a6989b) (w 0x31461d384810959 0x2a32620c4331881 0x12545464c538932 0x1d960af876498ab))))))) (q (q (q (q (q (q (w 0xd4262bc58f0829 0x133c18a85a708b2 0x316e11588f298b3 0x1f7262ec5b1137d) (w 0x6c1a04b239646 0x1f74272836502f6 0x201e2c7880686cb 0x8ac4878047117d)) (q (w 0x1af607a86bc921f 0x12ca1f9c76907e5 0x317e1cf876988d2 0x213a48cc3151231) (w 0xe24051484f804e 0x13921c4c155015a 0x83c43b4c618a72 0x318e10281ae841f))) (q (q (w 0x2aba619c2051865 0x1fbc32b4c658446 0x11bc23a87848caf 0x1caa3c2c4c1098a) (w 0x18c4ed47ef91c2 0x21d618a887491c3 0xae215ac4750569 0x1d4a4edc1df03ae)) (q (w 0x2dc09a4c67851e 0x114c0964c698166 0x27fe1f389fe88a7 0x12fa5ccc37b1731) (w 0xd5416f4c6b8862 0x125624a8ac685bf 0x1012612c30f1849 0x3342024c6d88e6)))) (q (q (q (w 0x31060668c4098df 0x249a635c47718d5 0x28e40928405003a 0x249e0a984771882) (w 0x12ca638c5eb1345 0x101204bc467012e 0x1b461f8845d0da2 0x242545c2eb1515)) (q (w 0x472048c34d08f2 0x7cc04d4c738192 0x21ce43985e283e7 0x6ca63ac38f1099) (w 0x1f5460e4c778406 0x5444958326983b 0x201e40385be9257 0x15da103c2071741))) (q (q (w 0x83c14c4ba183fa 0xefc488420f9136 0x226e29c80548533 0x244650a8aab063d) (w 0x18020f9c39303e5 0x106a029c05b00a6 0xc7202dc3e30852 0x29d21c9c62d1816)) (q (w 0x1d343a14c798bda 0x25b23a1c3870706 0x97c2114c7b8996 0x7b4284425f8b4a) (w 0x159418784cf0a22 0x1fc51045618ac2 0x2dbe10d8b6e98fb 0x16fa48cc50f1231))))) (q (q (q (q (w 0x16ac3ab8c7f83be 0x320e18d841e9903 0x99a4f7c14513dd 0x1922642c23301f6) (w 0x2412324c075061a 0x35c5b3490581a2 0x137e0ec84de990f 0x16ac2ea82830525)) (q (w 0xada2eac64d0c6e 0x50c54942b783aa 0x28062d88a009527 0x26b2644c2ef1369) (w 0x2c13749ad8bda 0x32360ab84be9917 0x242647c1f10ac9 0x32460a9800b0192))) (q (q (w 0xb4429687e916f9 0x6401d800e8fd3 0x167c1314c938166 0x9b44664c958bd2) (w 0x32661f580fe992f 0x2c2e40285911615 0x27b618e838b13d9 0x21960ab847710c9)) (q (w 0x16d264dc3130c65 0x7c413543ed87da 0x32760cd88930b6b 0x1cca64fc26d12f9) (w 0x2d605a8c9f0172 0x9d44be80b30e65 0x133c05a85a704e2 0x1cce42c80b58456)))) (q (q (q (w 0x2d643ba84170e35 0x23d40e848598d5e 0x133c05a87330a0e 0xfbc48140b58456) (w 0x941a7824903a2 0x240bc8605063a 0x43c187108e67 0x67c135828f0d5a)) (q (w 0x1892481c0dd0456 0x3c0bc8605004a 0x37464e8903193f 0x2d411584cf10b2) (w 0x66c0cf8c9e90b3 0x133c42c82f70a12 0x3a42cc0b50456 0x1414449819f0e66))) (q (q (w 0x2d411584cf0a0e 0x270464d82f08e67 0x14ec3ee84e702f2 0x20042d383ef069a) (w 0x153c05a822b099e 0x222c28442f18e66 0x3c11584cf033e 0x113c25e43ef816a)) (q (w 0x15ec2d3835108aa 0x14ec13885510af2 0xbb41248859087a 0x181427484e7004a) (w 0xbc41f7878b02f2 0x14fc11584cf03a2 0x181418e42f18e66 0x32742848049001e)))))) (q (q (q (q (q (w 0x133c178819b0aba 0xbc639980b50456 0xf944868c6106a1 0x12413582750b4e) (w 0x7441158503063a 0x154417884cf110e 0xc760bc800e84eb 0x210c00743ef833e)) (q (w 0xfbe0cf83ef087b 0x133c05a82750a12 0x5e421e427585e2 0xfbc283443d801e) (w 0xfbe17880b5099e 0x327413587ab111d 0x10f40cf85090092 0xbc405a822b099e))) (q (q (w 0x181400742f187de 0xfbc17882751936 0x18ca13ac0b5099e 0x154429d42f18636) (w 0x270417684e706a2 0x13a21f7c4cf001e 0x74440783ef063a 0x8ac28485050336)) (q (w 0x133c13a82f1016a 0x66c04f853a863b 0xbb41a8880f03a2 0x3c0bc84e909ce) (w 0x133c17880b50456 0x2d613a831d062a 0x9d605a850f0d69 0x7ea176c3c50d89)))) (q (q (q (w 0x14041158c8514aa 0x40413342f1816a 0x105218ec22b1116 0x190c3178a4907be) (w 0xb7c1d0839b0c7a 0x20445df89b9002a 0x21b413143ef840a 0x1a4c1f786eb089f)) (q (w 0x115638382f70456 0x11543c587c504cd 0x8ac26886bf0df2 0x2d428085130a22) (w 0xbfc0fd445585e2 0x1bea17fc22b0f16 0x43608695177e 0xbc45d584548aa3))) (q (q (w 0x1a5440886fa88ab 0x438c455d8d82 0xbc422a870f0af3 0x98a178c0b50a1e) (w 0x8ac18e879711d6 0x1a841f786a8863b 0x144c28884d10d12 0xbfc17883f105ee)) (q (w 0xfbe05a850104ea 0x188c0c680330215 0x26e400a82df0c7a 0x814031885f177e) (w 0x1b0434a86fb0aba 0x13bc268824d07de 0xfc417b85130a22 0x2d428082ff05e2))))) (q (q (q (q (w 0xbfc18e86a704ea 0x63617880b50a02 0x322443184511335 0xbac23d840885bf) (w 0x3c07d8af318b2 0xf8c4ac85a705be 0xbc40c6831b062a 0x16d20c6c22b099e)) (q (w 0x8ac0e88be10336 0x23d45f042df831a 0xbfe143883305e3 0xc760c6822b12fa) (w 0x9c4178c2f103a1 0x212c0c6822b0f2e 0x16cc0dc43ef899e 0x63411582f088a3))) (q (q (w 0x6d40b2862485e3 0x1a243548063040a 0x8ac35086a70d6a 0x2d4289850f0a22) (w 0x3d422ac2f1039e 0x14342b287ab04d6 0x2d4287822b033e 0xbc40e7834b031a)) (q (w 0x11520e7c31d099e 0xc740e7800f0f16 0x323a0e7c0d907de 0x26fc1a842f18f56) (w 0x1e0c37b85590bba 0x323a22ac28f0a7e 0x1c8a280c35118ba 0x17d41d3813f1766)))) (q (q (q (w 0x1cb43828aad12d6 0x15641c387830d96 0x21b422a85010722 0x143c289822b051e) (w 0x67c286853f039e 0x2d4288818d099e 0x144c2ff86a0839f 0x9ac06e80b50a22)) (q (w 0x1a24115819f039e 0xe4607a88e8839f 0x316a0e7c22b039e 0xfbc0e7800f01b6) (w 0x8ac4368ad8839f 0x3c17f892e87df 0xc741f787930166 0x16da17fc18d0456))) (q (q (w 0x110413b8459122a 0xfac43f80bb0b4e 0x9ac0f888348177 0x5940bf82490a1a) (w 0x2ec34a855110be 0x2ee10280010456 0x405d80fb0d59 0x7c648388f08177)) (q (w 0x144426780bb01e2 0x73c0c680b50a26 0x3a05dc27505fe 0x9de115878b0722) (w 0x59400780fd0aa1 0x1444115824711e6 0x2d42898275040a 0x9aa18ec0bb04ee)))))))))) (q (q (q (q (q (q (w 0x5fc026850d05e2 0x6d40d7800f009e 0x8ac267816502f2 0x1360c680b50a1e) (w 0x134124828b05bd 0x81411580bb063a 0x1444354404d84ea 0x17e2026c04d016a)) (q (w 0x67c42985e30936 0x1eac2d9826b09fe 0x143c289822b05be 0x1a8205dc2ff016a) (w 0x13605a8513009a 0x13602681cf0d55 0x15cc158839b10e1 0x9ac29f828f155a))) (q (q (w 0x2524015819f0a1a 0x1aac35482050456 0x9de05f82768057 0xa3c3c180bb0d95) (w 0x67c286826b0a7e 0x1afc00086c11292 0x144411584cf0056 0x144c13a81cf031a)) (q (w 0x2522015c04d016a 0x45f2869501fa 0x1be44a086928177 0xac06e86a10176) (w 0x144c288804d04ee 0x1a9a015c1cf016a 0x1aaa015c02b05fe 0x240448d404d9756)))) (q (q (q (w 0x14342ef826a816b 0x63623d83508177 0x2c920e7c467106d 0x58c13742758f56) (w 0x9de21a8b8082c7 0xb7e17083bf068d 0x62e18386290315 0x1704003835f0fa9)) (q (w 0x170c22285ab0eae 0x1e0c39b837f0b56 0xbc60ab8a6c800f 0x1aba17fc02d0d45) (w 0x17a2016c6a3005a 0xc1e2d4858d1172 0xa0c15881d70b81 0xefe2f78a72863b))) (q (q (w 0x30621f7c04917fd 0x10c43bd445581b6 0x15460af8c348a03 0xa622aec3e918a9) (w 0x10ac61242998a36 0x15ee1f18c468acb 0x2422dac4a10e85 0x166c228400b8016)) (q (w 0x62e01b818a8123 0x282a1f9c2d107e5 0x310c190445181b2 0xeae0d383aa8643) (w 0x26a2dbc0c50f11 0x26e05680a503ca 0x226a0f2c3c918e1 0x7845d445dd85c6))))) (q (q (q (q (w 0x28c22efc5850a0e 0x1a7a2fac5eb0b62 0xa0c52346239366 0x20040f085068c4b) (w 0x206c2a446298b36 0x1f7a2a4c8830cda 0x18ce1428bc503b6 0x1964298846d0fe5)) (q (w 0xb8c1a8446d8c5e 0x15962b289190e72 0x30e226dc1d309b5 0x1baa31ec00d01f6) (w 0xba427446439856 0x3dc00746598a22 0x133c28887708d7f 0x1b2e24d8a8c8d8b))) (q (q (w 0x177a399c0c51549 0x14140bc81750666 0x143c02a864f099e 0x296c5cc841282eb) (w 0xf3c109433381ce 0x177e225848e8427 0x1dd2327c37b1821 0x7421bcc37906ee)) (q (w 0x1d0e13282310f52 0x20023b8c48705b5 0x1fc639477b8ab6 0x1e4e23b8a6a8f17) (w 0x1d122bdc2ef0af5 0x2a7c4bc47a98306 0xf942378a4e8fab 0x121c27a87788fbf)))) (q (q (q (w 0x2f9a40dc0e7168e 0x87a41bc0e7090e 0xa7c1628873160e 0x142c02281f4843f) (w 0x225a429c50f033a 0x3a42cc9050b4a 0x17b44d148719472 0x2c8419a8bce90e7)) (q (w 0x21ec17283649107 0x2bd44fe4365899e 0x1392445c739110f 0x299a3f8c2e30fe2) (w 0x2812447c3e508de 0x7ea3e5c7cb05ee 0x7ee11580cf017e 0xfd41ed83dd0f19))) (q (q (w 0x10bc566478d87f2 0x6c007489381ee 0x224c5a8800e9173 0x23ea449c42f1446) (w 0x23a621680f307d6 0x1e92475c4690b7d 0x1e964f7814503aa 0x43a47dc30d0689)) (q (w 0x1da2480c109163a 0x12142408349128a 0x334092476997d6 0xdc61b8853c9207) (w 0x14de29b8bb91789 0xbe256802f0ae9 0x24c248dc5eb167d 0x1f0c50349318c5e)))))) (w 0x25f60a2896e928b 0xcc2457c2c9115d 0x11f24cdc2cd1326 0x23ec34b069e)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(1,76775645027646455489609894),(2,140200014921894),(3,572018732172820540),(5,1013422626838839429),(9,3394583758416938008601),(11,7674638256168252850309),(18,70126147164364328548991125),(21,127008962437301),(22,118211794960436),(23,631424984909541562621983588400),(24,815232903998644316),(26,1085491218207924384),(33,13825794191),(38,1753300),(41,1787969185918369801),(42,1085497268072390852),(45,999917329072046233),(50,255041945181172799619350069264),(51,21761550277852453192908804),(52,7315357749),(61,8412530502476195242009),(72,1148555909192532134),(75,53332018831392),(77,62871743399174749788635270),(79,8892375605650314879142),(87,436899746289295377),(88,9445881489759290073248),(90,1080969473349263401),(93,5172586445541862751690318784282774),(94,10268876934),(112,51132458672198),(114,869299194305052817),(116,99517480599705),(117,418877101442629640),(118,62129655373872),(119,3173168776439746789401),(129,8265100717856723771444),(147,67077793497165),(160,79169199546393),(164,328798508603850769),(165,1153061708514443447),(174,123705863905296),(177,4543804510728801145635251411878028),(182,140202833617065),(183,55529364168745),(184,454917444138770437),(186,596759038729724023150413791413),(194,12953329760),(195,56630687752199),(196,1085493418036633764),(197,3763487111394867085351),(198,121510666346702),(212,9408924967160610463923),(214,6107603004),(220,9408879933363896926374),(221,8707894634869595381927),(224,1080973868241920017),(231,6510256188),(238,574473998380395573308752715798),(242,77077913376038260135502000),(248,864791745917010068),(249,16040190086),(253,896316943308628117),(255,1035927981732978822),(259,508929300431577105),(260,508966138030858257),(263,1153027619761160337),(265,72846082454832482526281868),(271,633902377990421584083495944336),(274,1040432131384615062),(276,88859848194340627136561192),(285,50581561843748),(296,70126183859670450447646854),(303,8191322751510859112615),(311,8117549265121833009292),(314,140200283398310),(315,959377231817392261),(316,1153061707239088283),(319,4362510368),(324,869291495843684413),(331,8188166209),(332,9445818459157327061168),(333,17114341567),(334,508942496047505425),(346,77380144799408472895103136),(347,35738289152032),(359,38084963779533401053650969),(361,8560226109437797523465),(362,436899746759057433),(363,7969817686545534091396),(365,53332622876704),(366,4362412064),(367,72846340893926240267346056),(371,990909029500002437),(374,8301958167859664371848),(376,9408924968812025708689),(378,574473094970082794893887996036),(381,508963389319012425),(383,123709488275508),(385,31133160660864922755940356),(387,9408839381171007447110),(396,69823804758733514997424190),(398,8187813950),(400,347126234128313063458570337420229009883270),(403,1153027619291512985),(406,125905424130100),(409,2069028635076703936651532179808262),(410,66498779337646440900370566),(420,224306412503116),(434,4868352778878544969102722153742504),(438,564567156693471051244407005344),(440,15906668685),(442,1085491219885859022),(444,8523489359),(448,6778748988),(452,7637821338010592051336),(456,1040432131183157383),(457,77077913371533560258347208),(466,53331481591825),(469,8855468541822558871569),(471,33853243727977340482420752),(472,59379802447925),(478,104465886789684),(479,1148541613930717359),(489,1080987069898621072),(490,8412688192242479177875),(502,1017933924859789459),(503,1035947224730230935),(505,454914145604149284),(519,4706034071859284243751928628248601),(541,132506252427473),(542,70126147164364877029589126),(548,37936372719621),(549,6376087637),(551,106115154460838),(552,564567156693426008650593665184),(553,121508518387858),(554,1044961021927006341),(555,8228238769199743402124),(557,9408852908469007302810),(559,436889300727111688),(562,1148524020133937302),(566,38387564169320182544187468),(574,123160135106767),(577,1783495277937418316),(583,3542202753600629358668),(584,70126220505415531740192793),(585,4649007398023202455628),(586,1013430327178879126),(593,123160269340877),(597,8188108865),(614,9371594577066536214561),(617,1031427681043259561),(618,77380660758732454326886425),(619,65289853238753650522161189),(620,55531914502217),(621,59380406698033),(622,1787959290783539204),(623,59380406452285),(632,6936718953624573739141),(635,27203967257159742351622150),(638,4058747614811174461495),(640,1013427028241260745),(658,1049465172316979241),(659,72544257071514820376068260),(665,14610330262619116085289),(667,8523653218),(676,123315119578146137243762764),(680,9408852905719489896601),(686,1013430327178879111),(688,76775645059170552631640265),(690,8892371100951109099721),(691,1144045712428294318),(700,131955757547605),(701,8449622213886928388229),(703,636374026570292702559656329352),(730,9445881502405955821775),(731,8117540287063462060179),(732,10805780496),(733,725163660230271068),(740,3579060193706555678737),(741,1076464776828543126),(742,1085494517682479270),(744,990909029500354713),(746,38386863166017186210226230),(747,131406270963909),(750,1085494519158907081),(751,3542202751401538994252),(762,1148550411634614491),(765,7969952790685863182469),(766,122602056810528),(767,109953914445846),(768,218254266122244),(769,50583239565348),(770,8560320698774204096645),(771,222652312633348),(772,100061396803607),(773,7748447747163028619411),(774,508967237542551600),(775,1130534363857469606),(776,8449514115399096279176),(777,450613),(778,436900845800595473),(779,869299194305052825),(780,1148518514588811287),(783,3318049),(784,3350817),(785,42540184500301860198256344425569435672),(786,4362280977),(787,1085494518957596873),(788,9408970011955796172977),(789,3350823),(790,1148550411634647238),(791,213861052039244),(792,216060075294796),(793,8523276341),(794,9445818463007429484711),(796,3350847),(797,127006546518166),(798,569519521387309359252769267859),(799,51132995616845),(800,1148555359906676929),(801,117661972824128),(802,15100813376),(803,3252551),(804,69218862422775455957721223),(805,314470926228392185669124931588),(806,222657145061452),(807,8523472967),(808,217709342736460),(809,216060880781411),(810,222108194734179),(811,106115154428054),(812,8523427210626784854149),(813,1040435979809628329),(814,62129185398825),(815,1148541615004664012),(816,564565947324798962360032346260),(817,77380144857964065217847501),(818,140202833862860),(820,1031423831812767891),(823,140200014921878),(824,117108257235078),(825,508962288129548305),(860,85222285688964),(861,594274090083908909681192566920),(862,824258248953766023),(863,968358042658816132),(866,1040457422434017446),(867,68010120926460533521105029),(868,9408884439714383716527),(869,9408852906269715611783),(870,491573),(871,105015239254048),(872,7969952822022145548340),(873,122608030015634),(874,100617462005910),(919,689131017068421252),(920,140202699579596),(921,120960776315027),(922,103366241099909),(923,8523595838),(924,1040455223679312073),(925,59379802611780),(926,463901001746030614),(927,4026982453),(928,106115020243097),(929,104465886945430),(930,463909248217432086),(931,6752080344761731047497),(932,1071984270166614182),(933,47832447057945),(934,1153061708313116883),(935,572017630178107414),(936,423386197889835033),(937,34088551882774),(938,1148538315932745878),(939,8523579452),(940,1013428127551529110),(941,968391031363379333),(942,508963389520404559),(943,53332622876752),(944,508967237810921513),(945,999917329071923353),(946,77077323035185857238147225),(947,977365238222061640),(948,1837530776884404256),(949,8597047484457519939624),(950,8006751703236677795904),(951,8707894651363880632489),(952,572010484829167648),(953,8523364151435908800665),(954,8523726942),(955,3691421732),(956,572017632124526614),(957,140204578824423),(958,9408924972109151125670),(959,4362510372),(960,119307280056392),(961,8523726910),(962,77379554490087315307290784),(963,30240126607365),(964,8117540287063462060180),(965,7969898751338826875013),(966,414377900197355526),(967,572019281995890736),(968,6913040445),(969,1013428677709996165),(970,12617949331),(971,117110606307475),(972,9445818439365111021737),(973,968384434159108228),(974,990910129817165977),(975,968391028141875336),(976,8560262140434176327816),(977,972894631259349139),(978,572010483352526873),(979,100617327526020),(980,463909248217456662),(981,17114325175),(982,567043036772001272800019292308),(983,8892375584755768656008),(984,56631627382820),(985,30226281806193013062418436),(986,10805780576),(987,116010759012502),(988,46733808074805),(989,132506252222647),(990,8043753310768959438996),(991,1126021967399051411),(992,972883634532065416),(993,118207768879236),(994,100615582834820),(995,8892235973167320187016),(996,972894631259349140),(997,36890458415858408321700548460476178470),(998,1148541612991152281),(999,972865490711019653),(1000,8560320698775009566884),(1001,5570527285),(1002,557140121105163047491669123232),(1003,4132570628150711140428),(1004,900803498021822473),(1005,70125372315538792245166215),(1006,8855482116403384385732),(1007,1031448024424554697),(1008,532533),(1009,508966138299252772),(1010,572010484829143110),(1011,34088551882790),(1012,62129185661001),(1013,508962289740324937),(1014,1126024165750956215),(1015,76775681907605658057818214),(1016,70126147164360480325681288),(1017,8523710556),(1018,6644473924),(1019,1153054008711504032),(1020,8412616123095850721344),(1021,1080989267109191734),(1022,4169401060404647960601),(1023,9408924972660719100111),(1024,17114816686),(1025,4685909891719534927897),(1026,8188207169),(1027,486444291267928137),(1028,9445602263833211363488),(1029,1080989268317151304),(1030,633902377990552206066352316566),(1031,1017933926738911410),(1032,328801260268757017),(1033,53332018733109),(1034,10133700633),(1035,2069028632356399463574783756935207),(1036,67076383940677),(1037,38387195238940656766607385),(1038,8449599694788474642580),(1039,9408924972110828871846),(1040,508960089106333704),(1041,4169401049959085973529),(1042,65287897906426778783719557),(1043,124807321936022),(1044,8254881845),(1045,508960089106333764),(1046,495452588020785190),(1047,7248552021),(1048,59380406452284),(1049,106115557138606),(1050,12685058222),(1051,38387195238940656766623769),(1052,50583239688252),(1053,900799097895395409),(1054,109414628007944),(1055,247720521641435143),(1056,30240126844950),(1057,8560320698775009263749),(1058,69826572492892),(1059,53332018692149),(1060,1031445275444158597),(1061,1126024165952250003),(1062,936832844864536709),(1063,990910679572848773),(1064,8188207157),(1065,596759038545247553771170816135),(1066,1736791),(1067,972895731307806868),(1068,65289853387404879456182405),(1069,9445818464106941358256),(1070,968391031027835033),(1071,328789163828887577),(1072,60480052420678),(1073,8707894651364685815941),(1074,1153045213960806545),(1075,1153061705292882080),(1076,508946894765039624),(1077,4685981958111276490793),(1078,12953575607),(1079,117657945956485),(1080,7969714099905478410372),(1081,77077913376038258994585776),(1082,8523409190731657134287),(1083,12953559214),(1084,1148550411634352305),(1085,1040457422299799716),(1086,972895730300788883),(1087,972895730301067411),(1088,9408965501208202059959),(1089,4645216557236566526727775508013190),(1090,7583957029),(1091,70125999554385140944257157),(1092,1153045212618424494),(1093,574474001996506921287833665669),(1094,92368640671769),(1095,1013430326977274009),(1096,62126769537056),(1097,968384432951263385),(1098,972869339471618183),(1099,7969808689242353901701),(1100,1148550409084117152),(1101,1085494519158907076),(1102,67627347927110),(1103,77379554463064067738771616),(1104,77380144799411771631329440),(1105,69520245214845787398537369),(1106,972888031169290373),(1107,67077793423420),(1108,1071983720074371111),(1109,125348016988201),(1110,69822218338743175975985174),(1111,108309479464996),(1112,58337607564899076342235230),(1113,633902377621486702610177392800),(1114,9445818439364641202336),(1115,1040435979809603759),(1116,90719508308102),(1117,436884902143983641),(1118,64383048409795006278344831),(1119,1148524020133937318),(1120,1148541614467752086),(1121,103366240837765),(1122,3800452665382795665449),(1123,105014636109975),(1124,8855473099851636269140),(1125,463918595878494230),(1126,12819316913),(1127,1044962122310688903),(1128,7969952809929397239961),(1129,77380661366797577248817318),(1130,124807187701924),(1131,124806717800596),(1132,1148541615004565708),(1133,70126220505415531538866201),(1134,68010047315149916877668502),(1135,9408852906269715513494),(1136,3800358072196287201305),(1137,815249399357276221),(1138,963869838073323654),(1139,328798509677707281),(1140,1148541614467260563),(1141,67077457846349),(1142,125355601207437),(1143,495452589698654246),(1144,9371810781190369230996),(1145,1031423832416747653),(1146,131403921899695),(1147,100617462079638),(1148,70126220906302428157116551),(1149,70125667467950870095790215),(1150,117659959222405),(1151,1148555358832672879),(1152,1842020079102066713),(1153,972894628239057032),(1154,7969952822022145908869),(1155,140200014946454),(1156,8117414159882596286597),(1157,13503584177088004661286),(1158,1031444175731146949),(1159,1148524020133961863),(1160,631418941461512557183219908808),(1161,557139516457718226752334266516),(1162,9408852905719624155286),(1163,1153061708312854707),(1164,1085494519158989007),(1165,77077913344508114606137545),(1166,1153061708514443454),(1167,34156176199688195116933124),(1168,88512363937800),(1169,14315123807345938309124),(1170,9408924968811891458255),(1171,1013428677709602964),(1172,508929300297359377),(1173,1153061705292841113),(1174,7047444454062500708488),(1175,103366241173637),(1176,27203930345656096844718084),(1177,68916889132202542184530068),(1178,9224371956932157210771),(1179,3136320334185749331972),(1180,508960089106317320),(1181,91812442480676),(1182,106115355779217),(1183,1148548762098712766),(1184,40134926082070),(1185,7674732831760427630725),(1186,8523395679932774555780),(1187,283757015711555592),(1188,12147925126),(1189,508942496047636512),(1190,51683154124822),(1191,34088551653395),(1192,106115690905654),(1193,3800421132488084480022),(1194,105559626096665),(1195,9445602263832203878449),(1196,117110136283270),(1197,463924642386993193),(1198,990910679573217461),(1199,9408812373322977894601),(1200,8117540287063797440645),(1201,8523395679932775022793),(1202,15089684372816524361732),(1203,12953329680),(1204,328785314934104086),(1205,40134926139417),(1206,62129185767492),(1207,53332018855968),(1208,69826572492860),(1209,72543814187520866819375264),(1210,62129185759317),(1211,125351909662805),(1212,981902929958609095),(1213,990910129817329845),(1214,436895898468360217),(1215,999917329072070806),(1216,22542136057861),(1217,1148550411030372535),(1218,7248502869),(1219,118209782145156),(1220,22542538809352),(1221,50582702825532),(1222,753713),(1223,69825095983126),(1224,116011228913830),(1225,6778658893),(1226,7969961829224622252167),(1227,56631425687559),(1228,59380540940324),(1229,55530505183240),(1230,3691421737),(1231,463924644199129120),(1232,105007051849766),(1234,59380540940356),(1235,1080995317645107374),(1236,9445818456959444689056),(1237,7248511027),(1238,9408924972110560370878),(1239,8781695141208057897161),(1240,9408924972110828986569),(1242,990910129817288852),(1243,220698924347031577),(1244,360328107062009881),(1245,109960827248721),(1246,572024229395554336),(1248,108312969494662),(1249,999917329072046230),(1250,572019281391935567),(1251,55528558764040),(1252,8523251546600273993878),(1253,6107603012),(1254,77078245412924138787963070),(1255,9408924972660920205478),(1256,132504104681649),(1257,990910129817288885),(1258,140203907596481),(1259,999516),(1260,117110941868213),(1261,7315398688),(1262,132503634845841),(1263,1040453574143418569),(1264,999917878961684551),(1265,70126220906306276918108296),(1266,68916741670855888258367620),(1267,574473094970082794893888102536),(1268,572010484829044787),(1269,62129185620016),(1270,77078245336349749439611014),(1272,138000857333908),(1273,999917328869679127),(1274,631419546256445733528854118550),(1275,1153027619626942590),(1276,7248552027),(1277,2751774728),(1278,8560262142083443769477),(1279,972894630655205523),(1280,77380661375804228358594766),(1281,65289669010057028514799751),(1283,8523395679932774531204),(1284,117110136520878),(1286,436892599463739424),(1287,2555860939762476901350322098241609),(1288,77077913394053208803508400),(1289,35738154696721),(1290,1148538315999994054),(1291,1044961020785205301),(1292,1076486768202145926),(1293,1013431426489106636),(1294,8302007727800893161668),(1295,1035950524204638342),(1296,905307647540011140),(1298,122601385640006),(1299,55531511914569),(1300,508962288934920252),(1301,8191327264458147291289),(1302,508960090515644448),(1303,7969808679346279424133),(1305,69521167687169556727668870),(1306,122606351818844),(1307,463918595744276548),(1308,972865490711117959),(1309,1148550411634647206),(1310,88517196365916),(1311,990912328840544404),(1312,972895731307823254),(1313,959370086871089305),(1314,91819355553924),(1317,1153027620096917649),(1318,1153061707239055538),(1320,999917878962077875),(1321,1035925232349929606),(1322,125906229543045),(1323,6174548000),(1324,77380144799411771564171424),(1325,391858252256043033),(1326,1153027620096704667),(1327,990910679573217413),(1328,887312492832915590),(1329,53330676228118),(1330,8117526774614507036806),(1332,77380144799411771899830473),(1333,990910679573143685),(1335,463922444773285961),(1336,9408884439714182586569),(1338,9445881521099398504670),(1339,9445881514501254799550),(1340,9445881516150522241214),(1341,7933005268139210096788),(1342,8449581680390569533588),(1343,574468863618817452035002777672),(1344,972895731106570390),(1345,4685909894469454929945),(1346,972894631594926228),(1347,9408879927867479834831),(1348,572010484829003831),(1349,8449622214436684669076),(1350,999917878962176135),(1351,4362526773),(1352,574474001627545014367587459225),(1353,436889297707253777),(1354,999917878961823879),(1355,3800421130838347161625),(1356,72846340893922941463986312),(1357,66498963782546636447826065),(1358,1130525566757953671),(1359,8302034751047589240992),(1360,8449599694788474871961),(1361,77380661308244735987212496),(1363,1031441426146336915),(1364,8781695141207319584934),(1365,999919528296767623),(1366,508967236401635369),(1367,35737685082148),(1368,1040449724912705683),(1369,436896996973273113),(1370,7674768869354546274440),(1371,8892253978219376681096),(1372,77380661380308926490812592),(1373,6936696432327499325573),(1374,1062977070777794597),(1375,70126220906302428560302216),(1376,77380661380308926557970608),(1377,569519521424225367597751271558),(1378,990898033041555609),(1379,999919528296767638),(1380,70126147096801536703266948),(1381,3800421132487614603289),(1383,1148524020133838998),(1384,1153061699789250623),(1385,959366238378950809),(1386,100617461989524),(1387,900799096821628960),(1389,436884902144024601),(1390,423386197419933718),(1391,99516071190662),(1392,1013422626436186257),(1393,1031430430090764457),(1394,106115355779241),(1395,8449568167941815607444),(1396,9445881521099398504638),(1397,8117526774614708363417),(1398,79171347292193),(1399,83569393803297),(1400,53332018757692),(1401,959366236768223379),(1402,123709689569481),(1403,121510330745036),(1404,14832804046),(1405,38387490341792246518718486),(1406,8302034750497363517593),(1407,1022440824767094985),(1408,6174507045),(1409,131957436235919),(1410,6174449714),(1412,391858251249369095),(1413,62126769479721),(1414,9408852905718818726041),(1415,116010624778388),(1416,1031442526463664276),(1417,1071983720276877513),(1418,104465885978647),(1419,117108257234996),(1420,1130525566690705558),(1421,69826371133527),(1423,436889300391763993),(1424,8449599694789079015572),(1425,8855482116403384426692),(1427,1062975420302393508),(1428,900782054391398432),(1429,16108069005),(1430,7583834144),(1431,55529028624425),(1432,117112150016204),(1433,819743653135564816),(1434,47833453633555),(1435,9408852905719624179910),(1436,8485894127209840713753),(1437,132505782591689),(1438,47832447000584),(1440,6644531285),(1441,1085491219550249153),(1442,8302034753247350694033),(1443,4685936913317299150873),(1444,4649011904371877331020),(1445,9408970004807829496006),(1446,47832447107091),(1447,67075914219597),(1448,7969961813278951940243),(1449,423386197419933721),(1450,999917878961578119),(1451,69826371084375),(1452,139652338819167),(1453,17046405180),(1454,77077323003650213278130359),(1455,123709689569425),(1456,1022438075987951764),(1457,123709890969806),(1458,1008928926910300366),(1459,117107988676740),(1460,3763315956463528099844),(1461,7896107245602079424593),(1462,69520835587228885514117270),(1463,9445818439365111021713),(1464,495452587550883862),(1465,495452587550908438),(1466,67103352950413652806238343),(1467,968389931113570457),(1468,3542193746401240399948),(1469,572024230469533775),(1470,55531042127945),(1471,1783478785128718412),(1473,1031441424804364421),(1474,1148555359906676919),(1475,67076719550524),(1476,1013431976379195590),(1477,8117526774614708363397),(1478,391847256133115929),(1479,6510256210),(1480,69825498636350),(1481,495452588557656105),(1482,1071984270166999175),(1483,391853303446970393),(1485,463904850171043881),(1486,463901001410486280),(1487,8191322758108934250504),(1488,62129655382057),(1489,70125667467947571359662214),(1490,6174711827),(1491,3210048751038498021398),(1492,71939646596776408078729384),(1493,1753173),(1494,720660063086248069),(1495,549710364953505967435875033096),(1496,105562780213273),(1498,391851654649405465),(1499,4685936913316963606569),(1501,1004372540053184550),(1502,463904850170945558),(1503,328789163828871193),(1504,1035941177416278183),(1505,508963389520125993),(1506,8523710524),(1507,4503229787095153064152411465392153),(1508,572010485164728400),(1509,972894630453649558),(1510,1035941177416278159),(1512,55531847458889),(1513,454910296508039221),(1514,7342659925882862485639),(1515,1013428127752904905),(1516,130306759336135),(1517,486445391383535689),(1518,67077457748045),(1519,572019280452378672),(1521,508942496182009897),(1524,7248535643),(1526,1153061708313116735),(1527,508963389520388169),(1528,7583834174),(1529,7584202832),(1530,71939609662750368669941926),(1531,108308271325257),(1532,508966136890007593),(1533,1022439175701061830),(1534,88517196365909),(1536,9408884439714182652111),(1537,62127776178224),(1538,999917328065257622),(1539,11073413173),(1540,110511187370000),(1541,1148550411634647175),(1542,4649065948117497135180),(1543,807160482324201356930176049158),(1545,69824827506767),(1546,15101305038),(1547,29017540436006924584230928),(1549,77380661294669605875671081),(1550,311995046039276079115412291660),(1551,15905554492),(1552,1153061709118554295),(1553,33538326208550),(1555,1837521980522872908),(1556,117661972742198),(1558,963853893275656326),(1559,56631627161638),(1560,77380661366794279854874822),(1561,508942496181952553),(1563,8302034751048126169248),(1565,1035942826683719814),(1566,62128111853641),(1567,549710364954037452123342520454),(1568,123709353918617),(1570,15905841244),(1572,76775645027646455489872070),(1573,1153027620096917664),(1574,7859258839086304116829),(1575,1126024165750923445),(1576,4169401060405856100425),(1577,8302007728900404797575),(1579,67625804152854),(1583,53331481927712),(1585,508942494772543524),(1586,35737819324452),(1587,105007051874326),(1588,846764701010518156),(1589,8302034749398523125920),(1590,986407079945846932),(1591,990910679573217433),(1592,77077913376038260135559344),(1594,7674777889197714972805),(1595,292756518317727752),(1596,9408965510005369061569),(1597,62129320009796),(1598,110511187443849),(1599,8188035133),(1600,1040476),(1601,8523368657784918950023),(1602,118209782268051),(1603,14295408774),(1605,8117549265121832960133),(1606,8302034753247350751377),(1608,123708816695429),(1609,10134659209),(1610,9408911456361728368806),(1611,12819341489),(1612,7933050311282242281606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1684564801b0fa1 0x26ce1cc84b09347 0x26fe2b188010bd1 0x2bf24f7c9db1789) (w 0x27d2502c3150932 0x28942f449f5861e 0xd42505c59d07ae 0x153c2fa85eb0cc6)) (q (w 0x74440087ec8cc7 0x108c28185e88fdb 0x32606488248a07 0x11a425683590b7d) (w 0x5b4107821e86b3 0x27cc27d416d8bde 0x165c1eb859304b6 0x87e2988ba0841f))) (q (q (w 0x2b721b2c51106c9 0x60c3e5481b9036 0x2fec4d747cb8522 0x26be01e81a4904b) (w 0x28024f9c4771919 0x10ac3ea4a01869e 0x288e0738afa8fab 0x1cda1c7c38f1799)) (q (w 0x2f641a14a2596b2 0x22823b7c51f0ede 0x226435148a1893a 0x133c2878ba89133) (w 0x20cc3514a318a9e 0x291e57186a29067 0xd421adc35b1031 0x14ca2aec55d18a6)))) (q (q (q (w 0x16c42f245338c02 0xc3c21588249033 0x9c613881d0904b 0x3a3afc3a70ebd) (w 0x45442c4a499906 0x8ac5694115822e 0x293e24f8a0090b3 0x1e6a533c1e90349)) (q (w 0x1efe2d8849f0f7e 0xd6432686370529 0x105c2c783df0602 0x29b60738b8d0826) (w 0x29ce0ac84770981 0x472307c60f0bd1 0x2b1a3c5c78b1442 0x11d43c44a21893e))) (q (q (w 0x34e21b80d30f13 0x215a552c30d0679 0x3cc53d4ac794c2 0x126c0a54acd817e) (w 0x2b661b7853c8297 0x2b8e18484990729 0x1c4257dc4310f25 0x2af238dc71b0002)) (q (w 0x2bf62958abd8592 0x9a245ac8b50d45 0x25e2583c03d0076 0x10ac07d887f092a) (w 0x1e262188788963b 0x1ad2592c0010e19 0x276435147bb8f76 0xa140348bc4967f))))) (q (q (q (q (w 0x2e060ef87f280d3 0x320423389d90d55 0xa243ab49d98d46 0x276435742898e6e) (w 0x21e452947bb8f76 0x243c45f82bf0f32 0xa3435b829f0bda 0x1a8c11586b50f76)) (q (w 0xfb61f683508f77 0x1fb21e8c38707a1 0x125c40c46c98d92 0x27662968806921f) (w 0x1f4a1b3c36707a1 0x5640b643d18502 0x1f4e15288b682db 0x1da2524c9871491))) (q (q (w 0x67c3db47699202 0x1a8a3dbca49001e 0x14b43f1407b80f6 0x2e3641a813c8fc7) (w 0x2df252fcaf914bd 0x31c12443d187a2 0x3243974b7d845e 0x12044a640c9823a)) (q (w 0x142c2eb83448e5f 0x156453b45d78686 0x54c60a84c0929b 0x2b1e56386a294ef) (w 0xa345a888c310e1 0x21c60a887c10196 0x1f8a5ccc3e518d9 0x135e296883109ae)))) (q (q (q (w 0x2bc2467c8cf11f1 0x39c35648f984fa 0xec02385d695e3 0x36c4278b0e8baf) (w 0x119c3fe484f92c2 0x7060e0868492c3 0xfb226ec98109b9 0x17c4b34235846a)) (q (w 0x273a1f6c13f021e 0x18bc491498182fe 0x248e1648a168c5f 0x1cca4e7c1530989) (w 0x2bd447d4b0f88ee 0x60c63148fb86a2 0xa3614686a29743 0x5a468c8d10d45))) (q (q (w 0x3343e44ba983ce 0x55410d8ab49767 0x11ec21385b6956b 0x2ee662686a28b6f) (w 0x101a497c92f0d45 0x145455444078b3a 0x2f362468b789553 0x1dd4093848d08d9)) (q (w 0x22a093c5ab16ae 0x7925abc0ab002e 0x36435141e58a2a 0x26ce24289b2979f) (w 0x2442065c0cb0d45 0x1a8a488c34f093e 0x3645c6422f845e 0x2d1e17e8b4681b3)))))) (q (q (q (q (q (w 0xcc210fc3a7043d 0x16d2198c35b0742 0x1a8a2dac5510bde 0x91c35142438486) (w 0x91612286a2848f 0x1a8a143c2870d45 0x92c35142498492 0x1cd639a86a28497)) (q (w 0x1a8a06ac0d50d45 0x2fc35140c38186 0x31e06386a2817f 0x1a8a067c0cf0d45) (w 0x5cc35140db81b6 0x8ae11586a282e7 0x1a8a116c22d0d45 0x5e4351428b8516))) (q (q (w 0x5ee11b817a82f3 0x1a8a3e0c7c10d45 0x20d435147ad8f5a 0x230e46186a2906b) (w 0x1a8a42ec85d0d45 0x241c35148f191e2 0x23de47b86a2920f 0x1a8a44bc8970d45)) (q (w 0x235435148f391e6 0x235e46b86a291ab 0x1a8a472c8e50d45 0x274c35146698cd2) (w 0xdb61b686a293a7 0x1a8a1eac3d50d45 0x2824351495992b2 0x27de4fb86a29413)))) (q (q (q (w 0x1a8a499c9330d45 0x2a84351497b92f6 0x25264a486a29543 0x1a8a489c9130d45) (w 0x29543514a6194c2 0x299653286a294ab 0x1a8a56fcadf0d45 0x2b4c35148bd917a)) (q (w 0x198633086a295a7 0x1a8a562cac50d45 0x2bcc351460b8c16 0x2b2611b8ac895e7) (w 0x1a8a3adc75b0d45 0x1e743514ad595aa 0xcd619a86a28f3b 0x1a8a5a8cb510d45))) (q (q (w 0x2e2c3514a2f945e 0x1b5636a86a29717 0x1a8a018c0310d45 0x22cc35141a98352) (w 0x1d063a086a29167 0x1a8a308c6110d45 0x134c3514225844a 0x2c605886a289a7)) (q (w 0x1a8a074c0e90d45 0x181435147958f2a 0x290e52186a28c0b 0x1a8a32dc65b0d45) (w 0x218c351445188a2 0x238e47186a290c7 0x1a8a22ac4550d45 0x2bac3514b8d989e))))) (q (q (q (q (w 0x1af635e86a295d7 0x1a8a4ffc9ff0d45 0x7c435147978f2e 0x10f621e86a283e3) (w 0x1a8a5c1cb830d45 0x223c351402b8056 0x5d60ba86a2911f 0xd924f8c9f10d45)) (q (w 0x8dc4d14365846e 0x7ee0fd86a2846f 0x1a8a42cc8590d45 0x2df435148939126) (w 0x45608a86a29347 0x1a8a566cacd0d45 0x21c435140d381a6 0x219e43386a290e3))) (q (q (w 0x1a8a427c84f0d45 0x364351495d92ba 0x1a8e216891081b3 0x123a32cc4cf0cb1) (w 0x16ac2e9873706fe 0xde4327832e8ba7 0x247e224891e96fb 0xcba1d5c5690755)) (q (w 0x2802454c1b31152 0x13e2096c12d0da6 0xd842764bd98b26 0x15ca5f0c5390b16) (w 0x196a5f2cbc503aa 0x2dc522465b8f56 0x8ac1de82630e6a 0x23d42b14a458f56)))) (q (q (q (w 0x23d621589e28ac7 0x278e116828b0491 0x296457a87391401 0x29f252cc49b098a) (w 0xfc4ac843d0b42 0xcf64ff833d068e 0x249a21ec8d709d1 0x231c2f449278866)) (q (w 0x29c42ac851917ea 0x106c2d0859d0842 0x13fc4fe4be7861e 0x2a54463800f0bd2) (w 0x106c1f5859d0842 0x109c4af44ff861e 0x29ac5b348c787c6 0x26543c9800e92bf))) (q (q (w 0x2c723c9c42b07c6 0x29022dbc7930b6e 0xf8c28047939406 0x12544bc841e8a03) (w 0x1256215855d01fe 0xc44215875911b9 0xb9c060800f01ee 0x31424a40c18a02)) (q (w 0x14042db83e30182 0x11dc1f1842b080a 0x2b740ee84168183 0x60c5118b70818b) (w 0x236c2e780c483bb 0x2c6c093449581ce 0x14062ca895a824f 0x136a2aec0cf0495))))))) (q (q (q (q (q (q (w 0xaec2f441d783ae 0x127c2f042bb8bc2 0x11745a244db8b62 0x95c18285008b6f) (w 0x1ea280c183107e 0x158458947598056 0x27f607c81f091bb 0x1d92501c3cf16ad)) (q (w 0x154624d855106c6 0xb8c29c851b09c9 0x10bc07b811c8ecb 0x7c0494a9580e6) (w 0x17b410882be95bb 0x146c59d8346963b 0x2dc61f389e496af 0x6e25f5c2af035d))) (q (q (w 0x2dac25941b9845a 0x2fd6065812496d7 0x2b9a5fdc5b106a1 0x23f40904ae7819a) (w 0xa043764bff970a 0xa0462086ee9823 0x11743ab8c110fca 0x207417b83d70d6e)) (q (w 0xe2c338800f17fe 0xb9419f838d061a 0x16741f18aa718fa 0x54409247e5886a) (w 0xc3433887e5103b 0x2a9c63e8435067e 0x14ec43147e585ca 0xd2c186800f0fca)))) (q (q (q (w 0xd1c28d833f0b42 0xb945538c7d086a 0xb942e883e5031a 0x207621a881c8fcb) (w 0x15d42a085e10d6d 0x1dac37985f9016a 0x8ec140881d0d6a 0x14ec2758165064a)) (q (w 0xe5c63e859d09a2 0xe1c57a83ff08ba 0x16843ee8385076a 0xecc1c1836505ca) (w 0x2a9c1f2836306a2 0xd9617285d10fca 0x168421a82e50edd 0x1f945538c7d07ca))) (q (q (w 0x1e3a1b2c36507ff 0x1c7c3908723016a 0x133437b40b58d86 0x1d0405a84b31792) (w 0x2d6356845d072e 0x2d42f087410bf1 0xe0c1c283430a22 0xd441d98387076a)) (q (w 0xffc1b28aa106c6 0xf8c63e87e515ea 0xb942ce85a507ca 0x2d65738435154e) (w 0x20400c823714f9 0x1774191423785ca 0x2a641a8434b8696 0x2b24007876500ea))))) (q (q (q (q (w 0x212439985a107ca 0xd8e28d82e50806 0x2b2400783b30c91 0x146c17283e706a2) (w 0xd441d98aa486cb 0xd945b38a7c870b 0xd8c23d8473070a 0x2d5a1dac2e50a36)) (q (w 0xd8c23983b5046e 0x3a11bc51b05ca 0x2e642d083850c0a 0x146c5e787c914fa) (w 0x8de172823713fe 0xd8e3048af10db9 0x2d434481430ced 0x22343444385879a))) (q (q (w 0xe1605a83cd070a 0x2c84011817b179d 0xcb21dac4b308ba 0x285a034c38500d2) (w 0xa6c3cc43cd85ca 0x90413e86a70bda 0xcb40b2851b079a 0x1a603486b7070a)) (q (w 0x1a4276857d0399 0xb941c2833b0a36 0x8dc21886af046e 0x8dc21886ae80d3) (w 0xcee03a87da8483 0x2e141284385801e 0x155419d83410716 0x85c2f6829884a3)))) (q (q (q (w 0xcee23f89d48533 0xd0401e803b04d5 0xffe0248bd4807b 0x744007819d013d) (w 0x193c27a87d6833b 0x11845a988030ef2 0x39c24387f308d2 0x308a266c52b0ad2)) (q (w 0x6ba2bec18303aa 0x59412a85d183aa 0x15f434d887b018a 0x1cdc24380b50a36) (w 0x121c266868b178a 0x31605a852b0482 0x2cc45908777179d 0x29fc3eb816506e6))) (q (q (w 0x146c2b4832509a2 0x1dd42be8237084e 0x2e4c2e7850084ab 0x2cc2182c83f060a) (w 0x29fc26783b50c4e 0x146c19284d10e2e 0x8dc21385390482 0x120c2548647060a)) (q (w 0x2f1412a84a70912 0x1fcc22e846908c2 0xc9406286950d82 0x90411b8427016a) (w 0x1eb2062c5390a56 0x2f1413e8633179e 0x31429587f308ba 0x31460384ec818b)))))) (q (q (q (q (q (w 0x13ea12ac51b05ca 0xb4e0c181b105a6 0x2d820eec0e703b9 0x954640845d179e) (w 0x146c17280c509ca 0xb9416986b2818b 0x95635080690a36 0x1cbc27988eb0665)) (q (w 0x16540738a5b04b6 0x1702169c5930b1a 0x1a2c34d81830ba2 0x2c24272852b05a6) (w 0x16542c685930992 0x146c172832504aa 0x262212ac0b50482 0x256c17b8341009e))) (q (q (w 0xb4e345869b0306 0x26ac52d84a9081d 0x39c5a9825b0b2e 0x1a840c186b2860b) (w 0x1324169852b060a 0x9540b287d109da 0x1a428d80b505ca 0x6a42d342558482)) (q (w 0xd4455785a9089a 0xc144d585bf0d1e 0x7840f4845d10e6 0x28ec598888302fe) (w 0x29c4605862d1462 0x1540b286b70a56 0x954267887b0bba 0x904034851b05ca)))) (q (q (q (w 0x1ab405a824d018a 0xcb212ac237084e 0x1ab2169c16518ca 0x1a22199c237084e) (w 0x85c0e343b595e2 0x42c53186a7009e 0xed4344830502fe 0x1a428d84ed0a56)) (q (w 0x109c12082550666 0xc1617280b5046e 0xb4c353833b14d9 0x1a2419684cf0d66) (w 0x31412080b5060a 0x1ada169c33304aa 0xd92062c2d3018a 0x301c19642d387ca))) (q (q (w 0x31412a851b0fa2 0x59460f84ec818b 0x146c172877f0502 0xa64311425588ba) (w 0x2d42e384730bda 0xa22182c2170a36 0x1a7c24384af027e 0x9543478217060a)) (q (w 0x8dc21380b50d2a 0x1ab212ac45d0482 0x14ac2c2853f1636 0x146c35b82170fe6) (w 0x9040348237084e 0xa6455c8af6860b 0x117428d83050bda 0x159c1a04299842e))))) (q (q (q (q (w 0x162c2c081bd041a 0x1dfc36b43058bee 0x6ee0dd82628667 0x6ec2c285550319) (w 0xc1419987ab08e6 0x15427685a302ca 0x1a4218851b09ca 0x8dc14c82e5018a)) (q (w 0x6362d485be80ab 0xe1457b41bb88ba 0xccc0dd84e11096 0x14e40bb80c502ca) (w 0x1a414c80550a56 0x12ba0ddc2e50a36 0x21c5c2847f1762 0x11cc1a882510aaa))) (q (q (w 0x12ba128c59b08ba 0x109c1288b5912aa 0xec436b425188ba 0x6ec43d87d104a2) (w 0xa6402a852b0a72 0x8dc28d82e504aa 0x1174062824100d2 0x6ee2f686a680ab)) (q (w 0x11cc1a885550bc6 0xec435b859b0f56 0x14ac352845d0fe6 0xb940c487d109da) (w 0x17da0c4c0c50a36 0x16042d18a53089e 0xe3462284e50b0a 0x6c1a080090616)))) (q (q (q (w 0x1a428d82e502f6 0x62435b845d00aa 0x94657c82370862 0x17a42cf886f04c9) (w 0x11cc1a8838d0716 0xd041a582510f56 0xb940bd80090036 0x2d403484270a36)) (q (w 0x15602a8189046e 0x1a920c4c3590ba9 0x1b9a02ac0c500aa 0x94622e80c51902) (w 0x160429f8b590ee9 0x1adc22e87f30a56 0x15a412887bb0bee 0x9040348431084e))) (q (q (w 0x94628d8055046e 0xfec22e818d1719 0x6362958055046e 0x1384125827d0b89) (w 0x117402a8401031a 0x24fa0c6c52b046e 0x2bbc2aa84af08fe 0x1a9c23d847306a2)) (q (w 0x1eac0c684e508ba 0x1eec05a82e50a36 0x94412080550ad2 0x1a9202ac0c50d4a) (w 0x155449f40c5818a 0xffc01e418d943e 0x7d40228340807b 0x155c106818f00ea)))))))) (q (q (q (q (q (q (q (w 0x8c43e881d102f6 0x146c172803d0b46 0x11606287ab00d2 0x3143d5874302f5) (w 0x8dc2138045185a 0x63419141f5816a 0x7d441387d0831b 0x146c05a8045185a)) (q (w 0x3143d58237084e 0x1f440c68340808b 0x11400480230032 0x8dc213851b05ca) (w 0x11606287ab00d2 0x146c02284cf0d91 0x11611b83fd018a 0x2d9a0c6c9e9047d))) (q (q (w 0x7d628d87d10046 0x6341e687c70dd9 0x65403a834105ee 0x8c35b817b03ea) (w 0x146c17287d102ca 0x114062824100d2 0x1bda011c237084e 0x5ee147886d144a)) (q (w 0x285c0bd803d16cd 0x11401185a301ae 0x8dc213851b05ca 0x8e062824100d2) (w 0x2e1435b82851789 0x6c1a08a1f071a 0xb4c29586270012 0x13943b2859d1662)))) (q (q (q (w 0x8c5b08b210fa2 0x8dc213851b05ca 0x8e062805500d2 0xd04037809302c5) (w 0xf9c598800f061a 0x2c8451f87650c0a 0x1a421880b516c2 0x1eec172851b00aa)) (q (w 0x8dc06280230ad2 0x2dfa011c023179e 0xf630084b1074a 0xef2022c86d04d1) (w 0x31c0074055930e 0x2272034cb110eb6 0x24e2e285c30ad6 0x150c18088610821))) (q (q (w 0x121c3bc40c5890a 0x121c2a0877882c7 0x6362f58a7882f7 0x18e420980e70525) (w 0x7d63eb854907be 0x2e0211bc2831425 0x9062d58b8708ce 0x94614089230f71)) (q (w 0x95604680d50279 0x13fa149c50f0cc5 0x1ce424d842b15ea 0xb4e1cd85708533) (w 0xaca180c42d1455 0x3ec21142b7856e 0xcc3a9430587d6 0xd5400940338fce))))) (q (q (q (q (w 0x16ac402401387f2 0xc8e0ef84de8617 0x92a199c5bd07f1 0x14fc1ca433b82e6) (w 0xd2e04c81d08683 0x19821aac2fd1835 0x121b2cb170456 0x6442b43858456)) (q (w 0xec628a8824874b 0x1a821dac42b1689 0x200401743cd89a6 0xf9623386da805f) (w 0x2cda1f3c4670d55 0x156c15343fb861e 0x51c14189ee87fb 0x21741468a608803))) (q (q (w 0x3dc5e5440f962e 0x1a82208c40f0852 0xa3446141cd839a 0x57c21681250907) (w 0x122635680cf0d5e 0x10b40af8b51001d 0x1336146824a894f 0x1ab424484a70d5d)) (q (w 0x129e43680548913 0x1a82269c5a30489 0x844163432d865a 0x2e7435942118be2) (w 0x13860658a3889bf 0x1224357815f085a 0x1dc34344898d5a 0x12b4144809d001e)))) (q (q (q (w 0x103c1f381f7095e 0x3a04ecb5109c2 0x27423f8b550906 0x8bc3a0409d96a2) (w 0x912207c483001e 0x9f423f84230b4a 0xa261f387570512 0x12b43a0847f1809)) (q (w 0x1c1434384670752 0x1ac01f82890e22 0x10a408c8117081e 0x2760a881f7013a) (w 0x544146829b0579 0x21c204ec1f7013a 0x1224356809d085e 0x46606584cc813b))) (q (q (w 0x13c35081b502ca 0x8bc123409d813a 0x1082207c0bf0513 0x1d5c39344838bfa) (w 0x120e3cd848289c3 0x274356842f0f81 0x13ee07b86b889e7 0x149a208c4110d55)) (q (w 0x20e42e282c90a56 0x1ac40bc824b04fa 0x13fe5e884671132 0xa3408c8a5d09e1) (w 0x1fba278c4a50be6 0x96c3ab817f0306 0x23cc125822104fa 0x13fc27886b102f2)))))) (q (q (q (q (q (w 0x119c3508bd1001e 0x3cc07b84190d52 0x104408d812501ba 0x70641d81c08443) (w 0x4fc0ad89bb0965 0x88620884670442 0x10463548bd10d61 0x1a9407c886d0779)) (q (w 0x27427980cb0442 0x46a04ec4890d5a 0x8b42d9827b09f6 0xa6c15e8ae5037a) (w 0xa340a881190676 0x70425941bd8196 0x33c08884828383 0x8862178acd027e))) (q (q (w 0x18440b9879b05e9 0x10bc04485210f5e 0x6f4356427b959a 0x5cc08c41bd813a) (w 0x106651386b085eb 0x32c0a887c30235 0xbd6356809d05ea 0x1aa435583f30d61)) (q (w 0x2fc334811902ca 0x1294081827b001e 0x27417a807d00e2 0x40c1f386ad0912) (w 0x9ee24484a5013a 0xa340a88a5d1589 0xbd622e84a50be6 0xcee19d86bf14f5)))) (q (q (q (w 0x56e09f815b0381 0x1c4438788c90c19 0x6fc00141c18832 0x32c08c84d3036e) (w 0x70457282870416 0x7dc5728a470d52 0xe252810305ea 0x2d6a081c15b058d)) (q (w 0xbd4001810304fa 0x1382001c4a50be6 0x1ad419d827d0062 0x224c04486110442) (w 0x9ec17a8003159a 0x1224356809d037a 0xb0411688cc8007 0x54404ec741058e))) (q (q (w 0x4662d282428207 0x1ac20adc59f0489 0x22bc20441b78062 0x2d435441bd88ba) (w 0x4d449e8adc837f 0x176c25186d3057a 0x10340a886411896 0x92c3e6815b0006)) (q (w 0x706122822f045a 0x8b40e881e70c2d 0xc9a110c1c1048a 0x88415088cd0bb2) (w 0x706122822d0382 0xa081c1030be6 0x912110c43310aa 0x103451c811f11ca))))) (q (q (q (q (w 0x884081815f0006 0x22e409241038206 0x103451242219472 0x274415e828f0d5e) (w 0x10e452186b7045a 0xc08181c1081a 0x9ec468885484f7 0x1d0213dc1510006)) (q (w 0x2ff445889d1045a 0x1b4451e42878b56 0x290c21a85a511a2 0x1abc5ac82870d56) (w 0x10340e0810304f6 0xe0e086b70006 0xc0af85f10139 0x22ca001c28d0206))) (q (q (w 0xa04ec5ef0162 0x1c435040038196 0x2c6115839080e3 0x1a82081c0cd124d) (w 0x1f1c350415f8392 0x21e41c185888383 0x17b4316854f0726 0x166c63c41c98a1e)) (q (w 0x2e9a13dc4a11802 0x141428382f702fe 0xbdc4c0428781ce 0xa3c5da825d0583) (w 0x153c0738287127e 0x178c367885a858f 0xc9e4ac824885eb 0x241a19dc7a106a1)))) (q (q (q (w 0x10b42da43e781f2 0x98c0c7883487e7 0x11ac2e944098456 0x1adc000875708c6) (w 0x23403b80a28833 0x3d407881eb001e 0x241c20488a304c6 0x91411588350f56)) (q (w 0x2bbc06586770456 0x280221cc13f028e 0xf3c1a88b990976 0xbb405586650772) (w 0x79c22c8b8485db 0x36409b826f0cca 0x11dc00680a1078a 0x2fec5c2400d979e))) (q (q (w 0xbc410e81e7072a 0x34052808f0cca 0x3623b8bcf05da 0x1022050c431161d) (w 0x157408d800504c2 0x8ac067817300fa 0x3c44834005827e 0x1a2435e8005001e)) (q (w 0x2c34219804c800b 0x1b540d1804b112a 0xf64355404b91ee 0x1abc21987811196) (w 0x19dc0278c7681b3 0x5fc06c8a2f024a 0x1ab400787ab04c6 0x37407c80f501e2))))))) (q (q (q (q (q (q (w 0x1abc359804b0196 0x1a2400286a10456 0x4f2002c13f0872 0x1eac135404b9292) (w 0xfbc635885481b3 0x2642af84bf072a 0xd4441a849d0772 0x2e4570813908b6)) (q (w 0x21bc0078c2d016e 0x3442a40b78d5a 0x2dc02080490076 0x11dc42a400d8d5a) (w 0x28240c78384816f 0x2dc00680010d56 0x36155822b0d5a 0x17a425d81f31751))) (q (q (w 0xa2c09685b11222 0xbc409b826f106a 0x35424d8255076a 0x13ac35840b7811a) (w 0x24fc354801b13b2 0x157c5718943014a 0x63435a849b0132 0x87400b40998f56)) (q (w 0x4d42f48a4503e6 0x14ec04c88351002 0x11c460a8b5f031a 0x2c3d580b708ba) (w 0x1aac00780d5011a 0xbfc24d80fb01fa 0x241c3578141001a 0x4fc0028105028a)))) (q (q (q (w 0x2bfc29440058556 0x2e14285850d0cca 0x1aac3b080910a7e 0x1ac435686b50002) (w 0x11c35080050056 0x9e2005c1010092 0x4d40e884b5096e 0x20d4110801f1266)) (q (w 0x32c3e9800f01d2 0x4fc115800b0722 0x3082005c0050056 0x32c3e9883502b6) (w 0x1eac469400d8456 0x3408080470092 0x14005854f0bd6 0x92a005c0050cb6))) (q (q (w 0x1f4c41a8c6911da 0x2cc32d802b0456 0x2e002813f0016 0x24cc46184b90d75) (w 0x1f4c52688350bd6 0x23432d802b0456 0x1a24007814101aa 0x3e424d80fb01fa)) (q (w 0x1409f82ab0016 0x3657786ae8017 0x2c006401781f2 0x273415184528093) (w 0x11f44768b65026a 0x2824074815b1266 0x32c3e9865b106a 0xaac115804901e2))))) (q (q (q (q (w 0x5c002802b027e 0xa64354400b8016 0x1aac00088070d5a 0x3a00bc45d08ee) (w 0x4e40e882550252 0x252441a852d002e 0xac358819f0336 0x89411580d90d6a)) (q (w 0x1409f800b0282 0x1262f5814a802f 0x11443d589c91069 0x4355847710ca) (w 0x5c2f580490d5a 0x894015822b0282 0x1a2409f80050016 0x2bb43574005801a))) (q (q (w 0x24606581f0802f 0x16155800b000a 0x47c219842d0099 0x132005c0cb027e) (w 0x2c07c87c5022a 0x46c07c804c8017 0x4fc00581250866 0x270445e400b8196)) (q (w 0x104c35583d710b2 0x1abc3568b590002 0x3e407a80f10d6e 0x2c002822b01ba) (w 0x2c15580908017 0xef4147831c8017 0x24635b85ab01fa 0x217c35a83b10d51)))) (q (q (q (w 0x1ab435081a30616 0x182a04cc17f0002 0x1cd400780c307d6 0x435686d50132) (w 0x3c06a8aba8133 0xaa4139809901f6 0x1ab40a0813f0556 0x1064157827d0002)) (q (w 0x11fc3c1853f094a 0x2c344828f0e6e 0x28a04cc0050d6e 0x3ec007808d1186) (w 0x26447b81ef03c6 0x4fc147841904fa 0x1ab40488141094a 0x1400586890002))) (q (q (w 0x84c18586b48133 0x2fac3ab40a583d6 0x92c350845d02ca 0x29441a873504aa) (w 0x5fc00780d5011a 0x2641de826301f6 0x8ac00086ad0122 0x2c3448141027e)) (q (w 0x1ad2048c0050d6e 0x784489830b1406 0x98c204804703d6 0x11dc35b8141027e) (w 0x23c411582451412 0x1aac00282ab179e 0x26600586890122 0xa3c39b848b1799)))))) (q (q (q (q (q (w 0x1d5c5e2835f0132 0xbfc12286ad04fa 0x8ac04886ab179e 0x3400286b7094a) (w 0x30435540058016 0x24601186a88017 0x42a04cc235001d 0x19443c68053132e)) (q (w 0x112c17d83dd0596 0x14e5a083f507f2 0x1e32052c2d50d19 0x17ac55140b38066) (w 0x2e629086a0816f 0x227a061c0030d11 0xf1c55a40d98862 0x4062508be681eb))) (q (q (w 0x1542094c42b14b1 0xa8458e412d885a 0x52e115844e826f 0x214a0f0c3eb0c79) (w 0xc4fe41e38aa6 0x84e14088e283cf 0x206210ec0b506c9 0x261c3db42218536)) (q (w 0x3260a780c8844b 0x1a8211ac27102b5 0x854350420b8416 0x85e10b86a0842b) (w 0x1a8212ac51d0d41 0x147c35042618a26 0xa2e28b86a084e3 0x1a8214cc5190d41)))) (q (q (q (w 0x83435042198432 0x20e04186a0841b 0x1a82043c0870d41 0x1f435040898112) (w 0x1e603c86a080fb 0x1a82036c06d0d41 0x5cc350407580ea 0x63e0c786a082e7)) (q (w 0x1a820c8c1910d41 0x66435041938326 0x65e0cb86a08333 0x1a820bbc1770d41) (w 0x65435040818102 0x7160e286a0832b 0x1a820e1c1c30d41 0x71c35041cb8396))) (q (q (w 0x6860d381a0838f 0x5f20d1c1a70345 0x69c294417d834e 0x22e0d3808a8543) (w 0x13a2093c001024d 0x65c28441a7865a 0xaa60ca800e8547 0x24aa165c91704c5)) (q (w 0x68216ac5ed042e 0x8ac52142ed83d2 0xd7e12a81a685e3 0xb445ed833317a5) (w 0xd960cb82688667 0xf8c24d83211711 0x124a190c4250182 0x7d21c2c9f90fe6))))) (q (q (q (q (w 0x2c6c401835906fa 0x16ac2438a891722 0xdf62d584aa83eb 0x140a1c8c0890395) (w 0x2ddc56784650b3e 0xec65d28606872b 0xd121dac20d03a1 0x22fa1dcc0890172)) (q (w 0xbac27643bd832e 0x150c16942eb8a72 0x2b401c80a885a7 0x179c3bd85e48073) (w 0xf165e784cc815b 0xc621ecc0190115 0x9a4133828f0b46 0x99e0cb88ad01ba))) (q (q (w 0xb5e16b8071001d 0x9a218ccb0b0d4d 0x2db21eec19501fa 0x10261f18a411502) (w 0x15841c388cf1745 0xc3c5898511099e 0x106657c8a6a870f 0x106450a84730f7d)) (q (w 0xa940d14439918e 0x2ac41198c8504ca 0x1fc0448073001e 0x1082039c0f90242) (w 0xc3c2d285a10176 0xcea05dc0f90ee6 0x266219dc101142a 0x1022227c52d02d6)))) (q (q (q (w 0xa3c4e6440981f2 0x16544d085e888a3 0x60c5c9895b0a7e 0x229c4148b1688b3) (w 0x664285447d89ae 0x5cc42c44838626 0x122e03e85fa8913 0x98426781771085)) (q (w 0x15614f805482ef 0x2172251c2ef10ad 0x2eec3e544b585de 0xfc52044b78306) (w 0x7600e83a48973 0x91a1d2c03b0971 0xf561ea822f065a 0x47c09180710179))) (q (q (w 0x7340ff815e823f 0x9a40c781d083ff 0x8c633787ab0462 0x2b521abc3571691) (w 0x8cc23244b9865a 0x119600a87768467 0x105620a837b0825 0x38629780e10b7d)) (q (w 0x68a119c0f10465 0x274413a8657008e 0xa7c15f8137042e 0x20cc0c7814a826f) (w 0x288419b87548297 0x270c220842084eb 0xa7c1ee4337863e 0x2e42a7848287bb))))))))) (q (q (q (q (q (q (q (q (w 0x13360c881d08977 0xb2a270c4a113a9 0x1072165c557031e 0x27a275c4290f86) (w 0x20b204fc28b0326 0x80c5ce44f18306 0x7ec0f3406180c2 0x2dc492837483cf)) (q (w 0x273a05bc42d0d46 0xcb427644f3876e 0x1b2c56144ed84aa 0x155461844fb8936) (w 0x11e4238835112f2 0x13b223cc49b14d2 0x31c2276c90d0a72 0xd4227fc54f0c52))) (q (q (w 0xd42280ca4f025a 0x126c1f9812d0442 0xefc11a82ba825b 0x1b2c1c689590f0a) (w 0xf8c2128b8909f6 0x2a1450d42218936 0xd4211ac959080a 0x1b8215dc94d121e)) (q (w 0xcce36d86e30666 0xefe0c68bfb0bc9 0x14fc06e874d1229 0x306c278825d05ee) (w 0x712278c49b0306 0x125c26144cd899a 0x2f841a8449788de 0x13042378af48987)))) (q (q (q (w 0x3643328431098a 0xc3c2cf856281b3 0xa7c5ae88810bce 0x126c4ea446f8936) (w 0x2ac1b380a28983 0x14fc581857503ee 0x131603e800e86cf 0x2fc0f8450380e2)) (q (w 0x225c16b40bf81e2 0x33c15440f18456 0xaa605f81f10daa 0x1b5216bc173048d) (w 0x25ba07ec19501fa 0x141635486b5074e 0x1abc35388130d55 0x144c1f386a48a27))) (q (q (w 0x119c5b5871887cf 0x1435786ab0002 0x144c1f386431852 0x1aac577850487cf) (w 0xf9e1f386af0d4e 0x148a0eac1d51805 0x14160e181cb065a 0xcb428bc9f10bc1)) (q (w 0x1ac4065808306ce 0x12cc23f813f0cee 0x2bc5e883a70ebe 0x1aa42fc86b508ce) (w 0x1abc35385130d56 0x14664b086888a27 0x146434e814514ad 0x1466354851308ce))))) (q (q (q (q (w 0x124c16985bd1121 0x111423485f909aa 0x1c3c3fe8145145a 0x146437c86930e1a) (w 0x1a9c28983e70b8e 0x2a7450c841a87cf 0x144e2f285e70b3a 0x295a1f3c3e70d5d)) (q (w 0x444078451988ce 0x12e415480bf0226 0x4465e886a881e3 0x10f412582c911f1) (w 0x32c3588255065a 0x4461f388130222 0x446088800d0a31 0x44e0a280050d19))) (q (q (w 0x267c16484c9034d 0x13140e642a9941a 0x3a44f1820d099a 0xcb420782550196) (w 0xa0c0eb82b881d3 0x44608886aa83af 0x11fc06e89e108bd 0xf9e30a8a9300be)) (q (w 0xfe2088c1110d4d 0x180c21ec82f15fa 0x44608886ae88bf 0x132611e859110a1) (w 0xbec16985bd1681 0x132614284c885f7 0x492266c7e10dea 0x32c0a98b75098a)))) (q (q (q (w 0x133424d88e9085a 0x24d461f44c58222 0xd342d883e9063e 0x3f4352434d869e) (w 0x12e4358434f9292 0x1ad4514834f0d4a 0x15cc27a825a869f 0x20142988591060e)) (q (w 0xb4c27b4307851e 0x14c407180df0b1e 0x8040d68307100a 0x1a241a7849b0d66) (w 0x131414186b517e2 0x38e5d584cd0222 0x1a9a0d6c32907ed 0x38e35586a901c6))) (q (q (w 0x1a8c05b84f316c5 0x2de24d85eb085a 0xccc1648255142d 0xb4e14080e30f72) (w 0xca6088804901c5 0xa04194873f05a5 0x1cfc02486d885a7 0xa0408880e305a6)) (q (w 0x38a169c0010d5a 0xa9a05bc111016e 0x136c22d855704f2 0x126c2f583e908e2) (w 0xd441db8ac084f3 0x17ac12a832d17c2 0x44402486a48653 0x15542c3404981c6)))))) (q (q (q (q (q (w 0x2dc34443338a7a 0xca41998350816f 0x5040fb89a9079e 0x9e415982b1027e) (w 0x126c2f5891d051e 0x93408882d301c6 0x2eac14180b70092 0x2eb2024c6a70d56)) (q (w 0x8cc07c800f0a06 0x2de352815107ba 0xaf40fb820b005d 0xa3c17d80b2805f) (w 0xe9c39f827d005e 0x54435786b508ce 0x1aa435980b70006 0x55433f402f8092))) (q (q (w 0x119c029875e8167 0x1a2435786a90d6a 0xb54017c02f0d66 0xb2c43b40538092) (w 0x1a3414f8137016f 0x259c3fb40e38bda 0x17b407186a507ce 0x119c1118b048223)) (q (w 0x14c22081110283 0x130a088c049005e 0x1a642708255065a 0x8ce48885ed042e) (w 0x8cc1f3896713ed 0x17b42e3811117a2 0x12401780530882 0x1b92017c6af0d52)))) (q (q (q (w 0x219a029c16d0992 0x14c088c5ef02b2 0x14c309811080a7 0xbc2608049005e) (w 0x23fa017c6ab0092 0x7dc105860d1002 0x1e1c49c4049857a 0x5443e7405388ca)) (q (w 0x1aac0178baa82db 0x8ce2f58478805f 0x2cca13cc7e10d4d 0x1b7c1f284b3075a) (w 0x2b7c03942bd827e 0x10bc44982bd01fa 0xb6c1bb8012857b 0xf940a2896f0597))) (q (q (w 0x1462169c68d0dbe 0xaf416986af000a 0x3a15ec279005e 0x3dc07981ff02e6) (w 0x7fc065812083ff 0xb2a169c089085e 0xb4c34680a5028a 0x279a052c6df07ca)) (q (w 0x10bc078807303f6 0x4c34440738112 0x119c25984af06ee 0x29403986af000a) (w 0x9e401786b50172 0x224a039c6a7057a 0x2cb2052c4670b76 0xbc35780a5001a))))) (q (q (q (q (w 0x7fc09140a584f2 0x4fc0068089085e 0x93435a80b90a32 0x9e401780a50d5e) (w 0x1ce5d586a700e6 0x224a052c1e71619 0x1f52078c4a50f6a 0x2d140ab834508e2)) (q (w 0x21e21583cb010e 0x1cc01780f10d11 0x16dc2e240f184f2 0x21c31286768247) (w 0x14b4091408784e2 0x126c14e86b10cee 0x1e4435841238856 0x3c404381230d66))) (q (q (w 0x1a9c039802f0936 0x21c11986b4810f 0x2fd2039c073005e 0xb8c29d408782a6) (w 0xcb413881a709ce 0x1aac0398baa81e3 0x10dc044808680e7 0x5b43e1811e810f)) (q (w 0x47e217808902a2 0x1dda091c3e508bd 0x9c40918467087a 0x1ad20a8c6af005e) (w 0x25d434c415792ee 0x79e0ab86ae834f 0x564094415182a2 0x17bc00086ad03f7)))) (q (q (q (w 0x546039802f02a2 0x73a0ffc0f90461 0x8540724231850a 0x8ce11886ae81cb) (w 0x17bc5ae830908dd 0x544039802f0466 0x235407841519756 0x544017832d051a)) (q (w 0x54408881e700e6 0x422017c6ab00e6 0x1a22088c23d162a 0x5462f682171256) (w 0x50635281410d5d 0x2eac12681ff01c5 0x4440398141005e 0x4dc162827d027e))) (q (q (w 0x17b410b8141053e 0x2eaa071c073005e 0x1cc01780e30982 0xa6c15f40e38d56) (w 0xa342f682170223 0xbe039802f01c6 0x141c284831b03e5 0x98412840738086)) (q (w 0x2a3c34640e3805e 0x38c1e886b0826f 0xcea071c6a70d52 0xc3c14c8089085e) (w 0x79e30986a48283 0x1a2440a89f504d5 0x65c15185a3001a 0x504187829903ce))))))) (q (q (q (q (q (q (w 0x2eac01780e30d4e 0xfac2eb800e83e7 0xc3c1fd88df110e 0x1ab40ffc42b0e72) (w 0x401780e30532 0x204c35740e383e6 0x2a4450a8b3a83e7 0x153c554828b085e)) (q (w 0x8ce4d885a1061e 0x166c27f8c0106e9 0x17d42f5849b14ea 0x1a743f5869884a3) (w 0x9840ab42798d22 0xa762ad87ec82af 0x26442d181570e92 0x1a9414f8197077a))) (q (q (w 0x55e35780e3005e 0x73a029c05316d1 0x1d7c23f804904fa 0x119c1d384b3027e) (w 0xcc5d280528093 0xa3c02440338fce 0x38c01784ef0066 0x1aa40ab86b508ce)) (q (w 0x168c15140338d5e 0x48c3fd4049877a 0xa641878049105e 0xcc309802f01c6) (w 0xd42019cbab0d5e 0x153c2f684db04f6 0x16a423f8c788093 0x14ac23385bf095a)))) (q (q (q (w 0x1abc4398583072e 0x85c2f6854f0516 0xce071802f0066 0x2202029c5ef0259) (w 0x2b2091c3bd0b3e 0x126c2f785c712a2 0xbc07180331756 0x38e14c81fe8067)) (q (w 0x1ad4096c7e90d61 0x184c01941578d52 0x13a41b5853a8067 0x73e130832d09ce) (w 0xb2439d41ff899e 0xcb427384e90a56 0x278c0e8427b899e 0x133c196809f004a))) (q (q (w 0x20400742a38516 0x98413d408180ea 0x119c06581b684f7 0xe744058384836f) (w 0x25f43fe82db012e 0x10340db8279028a 0x289c39241b788ce 0x6de23381b70e06)) (q (w 0x5144be839d0025 0x50435a8467034e 0xcc017827b036e 0x25d4378401388ce) (w 0x119c00986f504f6 0x4e3578033005e 0x506233827b0821 0x83445d880108a1))))) (q (q (q (q (w 0x2614295858503ee 0xe5c23f83770926 0x5144be84af012e 0x119c145854f0b8e) (w 0x5041198688834f 0xcc353840d034e 0x72a009c02f0026 0x506145820d0326)) (q (w 0x4e5d580130d5d 0x27c538809903a1 0x133c19685dd0cb2 0x1b7a04cc4bb0516) (w 0x69e267802b050e 0x1ac451389750e05 0xbc019846703fe 0x25dc26780f0836f))) (q (q (w 0xbc01981b70d6a 0xa2c42d804881e3 0x12610b85ed0a9e 0x4c02480f10d5d) (w 0xba009cbab005e 0x38c0ab40f183fe 0x4c019802f01e2 0xa8a071c0010d5a)) (q (w 0x4fc09d40998132 0x9b42f5864305ea 0x2b64574837104e6 0x216c27f8581076a) (w 0x2643ff83510786 0xa2c2fa85eb04a2 0xcc01780e30a9e 0xa6c05640338026)))) (q (q (q (w 0x17bc5d5849b0133 0x1aac01780130066 0x51c4ed82088027 0xce0a2827e805f) (w 0x2b615285cb1709 0x9942f489a704bd 0x1792056c0ad04d2 0xa3c06e82f71632)) (q (w 0x38e5cd873d1836 0x3c611f8abd07f1 0x9d43aa83390155 0x1d7c354413b9442) (w 0x167c056415788fe 0x6de298882e815b 0x1162104c20f171d 0x1074210859d05ee))) (q (q (w 0x8260c182088467 0x6de35781b70d69 0x17a413581ed0345 0xa3c61941a387fe) (w 0x16742d281a30d4e 0x1a94586830101f2 0x68e00981b70936 0x68c1f985ef0a01)) (q (w 0xc6400941a3836e 0x1a441d5867483db 0x8fe3ec810b0d32 0x5860b0893d0d8d) (w 0x2c0c0b081fb047d 0x20342f380dd130e 0x126c440829f0b66 0x2f0c0db85ef149e)))))) (q (q (q (q (q (w 0x1a9400981a303da 0x68e54786a682c3 0x126c0b080e30bde 0x8ca0b0c013036e) (w 0x1ad20dbc73d01ba 0x5865d586b302c2 0x20320f6c29f0729 0xaac61985f9051e)) (q (w 0x1a9c07c81ec83f7 0x26a0f6c0f903f6 0x10bc04280bb033e 0x18ec374867b011e) (w 0x12bc1cb83ad027e 0x3e4233875f095a 0x2ec31d86ee8177 0x128424f835103e6))) (q (q (w 0x1a9407c81ed08fe 0x4c4ce801302c2 0x67e0068a2c8177 0x11040ab8bc70d51) (w 0x8e41eb80f10a22 0x180c5c7852b0d62 0x1a24423882f0cba 0x4c05d816108ce)) (q (w 0xd4205dc6b50d5e 0x281407c8a211922 0x68c35240f1885a 0x251402980f10347) (w 0x2ec24d8161085a 0x3c6585801280a7 0x12940c281290bfd 0x203434480dd0bde)))) (q (q (q (w 0x1a9435385ef053e 0x4c05d849b01e2 0x1ab435a861300a6 0x5ac5d040538002) (w 0x23fa05dc6b30d62 0x60c12e8b73051e 0x96c11387b281e3 0x217c02c8051020e)) (q (w 0x124a028c183173a 0x12cc1bb81078896 0x10342e38097095e 0x824359409788ce) (w 0x25c00286a50253 0x26a0b0c01300a6 0xf0404280cb152a 0x55c0068017011e))) (q (q (w 0x4fc0b084a10e62 0x1a9a00bc053012e 0x5c02980858006 0x8ac52a805482af) (w 0x4c03d81618d4a 0x7b6344840d00a6 0x4a400b81570d4e 0x15ac5ec41298026)) (q (w 0x5840c1882f171e 0x1034256868900f6 0x21435386b308ce 0x14c00b812908fe) (w 0x15bc48f40178026 0xe9c233882f07f2 0xdfc29781068253 0x119c5568bf9095a))))) (q (q (q (q (w 0x2e3c1ed812882af 0x171c0ab8129873a 0x4c0298085081a 0x1a3c3ac86d682af) (w 0x55c206811303da 0x4c0298017012e 0x55e0ab86888227 0x30f4411837b020d)) (q (w 0x1fc41a84107881a 0x7dc03780470276 0x156c03985750342 0x2c4c288853f0ab2) (w 0x41c354830f0d8a 0x133c00985c70cee 0x934233813f095a 0x25c0a180170226))) (q (q (w 0x4c206815700f6 0x5e009812900a6 0x922037c2831295 0x1aba039c0d51212) (w 0x113c0284017802e 0xff42f04051840a 0x25e2cf822d139a 0x17a2045c08b0135)) (q (w 0x114c2ac85b304e6 0x126c0258135182a 0xd42004c08d0012 0x12e2ce85b110ea) (w 0x20d42ad892d0bd1 0x126c03b808d0012 0x324402580cf11d2 0x4041a84009885a)))) (q (q (q (w 0x13c434404b8e72 0x5c05286a48137 0xbdc5a540a580a6 0x37424d87a901e2) (w 0x26a067c49b0466 0x474380868305ee 0x26e11984210192 0x1a9c102830717e1)) (q (w 0xc04d80dd0d66 0x14c0658013014a 0x5c474849b085a 0x19cc1d586b08137) (w 0x1a9c35480090cee 0x3c00980030136 0x10b402980cb16ea 0x2600b88e90936))) (q (q (w 0xbdc5958b27166d 0xba40bc87450052 0x12c35980bb0306 0x1e2c03f80dd0d4e) (w 0x2dd40078009153e 0xc24d80130196 0x5c21680a511d2 0x2600b815300a6)) (q (w 0xa62158a9f0095 0x1a94025c00500dd 0x1a9a03fc01300a6 0x14c03f86a5013a) (w 0x4b4354407f802e 0x14c03f86a50056 0x6400d82468057 0xda419f803b001e)))))))) (q (q (q (q (q (q (q (w 0xfac57a8351097e 0x1ce40808a5111be 0xac215830f07f6 0x5c24d805300fe) (w 0x16cc49e86748033 0x1a642f282c30756 0x1a442788bef051e 0x17bc009849b0d36)) (q (w 0xae00486888037 0x64102806309bd 0x14203fc02b0026 0x1fc3808183041e) (w 0x4c00c849b00de 0x146353802b002e 0x60c278895710bd 0x6c2f786b30d52))) (q (q (w 0x240298051051a 0x2600b80130032 0x2421580cf0d65 0x2600980170032) (w 0x59455681ad0369 0xf5c2f482430a7e 0x6e102859d0b4a 0x17640b2893b0a19)) (q (w 0x8142d2801b0486 0x42c18d80dd122a 0x126c46a824b1292 0x8145df816500c6) (w 0x9f44a38be28037 0x14c031885f0036 0x81400480170032 0x46448a40198026)))) (q (q (q (w 0x2524085831b01ba 0x156c5f6401b8496 0x6c13e883517c6 0x18c5df801902ca) (w 0x126c02982050d52 0xac0098009002e 0x6e116880e8033 0x26200cc0190d4d)) (q (w 0x2424d80190bde 0x5c24d8029002e 0x4fc03740098012 0x4c00b80090c8a) (w 0x263558bab0d6a 0x28dc5fc835d16fd 0x19c30083a7118a 0x2e845ce8b4d0022))) (q (q (w 0x5e1028183030e 0x440a383ad0079 0x2e845ce8017169a 0x461028183030e) (w 0x16fa00bc1450ed1 0xc0c2c884a90a5e 0x2d3412d80590212 0x60c5ce8a9716a6)) (q (w 0x104a00cc0e70e5e 0x2fe407685c506ae 0x2014298858f0b5a 0x2cf2014c2050506) (w 0x39c014402b80b2 0xf6585804a8053 0x295a025c2830701 0x7cc23386a5000a))))) (q (q (q (q (w 0x59c11d40518d5e 0x1a32029c467050a 0x22d2033c6d70006 0x242f68983146a) (w 0x8c4037c6a50d4e 0x146357846700a2 0x60c0d782831601 0x1acc51d86b080ff)) (q (w 0x17140ed81af02fe 0x144233807f0506 0x30ba03fc0130012 0x12c03f40998306) (w 0x11241fc404b88ce 0xa541d8863680ff 0x17140ed81af0302 0x20ba03fc46700fe))) (q (q (w 0x4c2e3807f03be 0x12e357804b00a2 0x1ab42f5849b1239 0xa3c02580518002) (w 0x302c176404b8012 0xa0c158407f9476 0x14c009409b8096 0x14c233806e80a7)) (q (w 0x1a9a029c09b0d5e 0x6ec574406f8536 0x60c03780090d66 0x275c2c885a904ae) (w 0x4c04d804b08ce 0xefa025c6af00a6 0x22029c49b0bd6 0x13cc53b405180a2)))) (q (q (q (w 0x1be24d85eb085a 0x2204dc09b0d4d 0xa6c04d406f80de 0x4a025c04b00a2) (w 0x12a028c04b03f2 0x26e3578467131a 0x126c35289830d4d 0x26c02880010d5a)) (q (w 0xa3c029409d8012 0x191435989a909e2 0x4c04e849b0bd6 0x400480510d5a) (w 0xbdc40840538136 0x7a4037850d0d1e 0x130437487f91002 0x29d42f3850f0b36))) (q (q (w 0x7dc2a7825103ca 0x126c00985eb0096 0x400480510d5a 0x2635580530136) (w 0xb72009c14505b9 0x374633404b828e 0x241f18513083a 0xe344e0851680a3)) (q (w 0x1cc41a8805b151a 0x1e7458b836907aa 0x24442fc81a310ba 0x14e004842907c6) (w 0x17e45278bb306a1 0x242148053118e 0x283416489d280a7 0x1b403c800e80df)))))) (q (q (q (q (q (w 0x14e029868880f3 0x103462f806f0925 0xada037c44508ba 0x16a4402409b828a) (w 0x11fc04d828f0bca 0x14c0a285f9145a 0x1a9c35786a90d6a 0xf8c57c840280a7)) (q (w 0x293c1a882e1084e 0x2402988c70bf2 0x26e3b1868880a7 0x10a4204409d8012) (w 0x1a740cf8690814b 0x32604e80528177 0x3e41d280cd0241 0x32e0048a330852))) (q (q (w 0x14c064847f0176 0x2ee02980cb0d2e 0x514206828101dd 0x8ac52640c98d52) (w 0x2ec02985f90192 0x51423f8b288193 0x2ec06480cb8d6a 0x261a05dc6a70d5e)) (q (w 0x109c4bf80c98832 0x1e6a066c009118e 0x22413b841f0f3e 0x33e21383e301f2) (w 0x12bc22e895f0815 0xb841f18427132a 0x11fc35380cf001a 0x17e45278351019a)))) (q (q (q (w 0x2402980bb118e 0x213457640538d5e 0x30ec079800f04fe 0x16c20e8a8d071e) (w 0x2ee00483e30852 0x7409240cd826e 0xf54563800f0266 0x10a43ce8b17151a)) (q (w 0x24066868907c6 0x1aba00ec6a70d5e 0x108a066c01d0066 0x71a067cbc1008e) (w 0x2b5a06ac32d04aa 0x354221806d0926 0x278c17583b506a2 0x171c19682550552))) (q (q (w 0x3be0048bcf0d52 0x514078c4cb03ad 0xd3406780ee8203 0xf8c206835108e6) (w 0xcb4004825505d6 0x11c01d80d481df 0xc9a083c3170846 0x6a405380ab0262)) (q (w 0x69453381eb0776 0x13c02f80d50cee 0xed40778107021e 0x404358832d13c6) (w 0xf8c3548c5f179e 0x1acc0a28009020a 0x1abc066801d00a6 0x3c2bd86e0803b))))) (q (q (q (q (w 0x1a3423e88e90ce2 0x10941f186cb0dca 0x26c00482810e7e 0x31ec37840a78012) (w 0x17a420382c905de 0x3c36b8753051e 0x1a3c51988e90ce2 0x1b2c05386f50de6)) (q (w 0x13ec1c688c101ba 0x245c4842507c6 0x1a7413e8092814f 0xbbc00788e91346) (w 0x101422e8857065a 0xf8c21286cb12b2 0x26940ed87b08127 0xcac4748690819b))) (q (q (w 0x1ac41778093001e 0x256442b82c9019a 0x241f184250d96 0x8ac16b40938d66) (w 0x29c04940cd930e 0x240298b8905ee 0x13ac03e816c8127 0x1a2400483e30852)) (q (w 0x63c64a40938126 0x101a053c36710ee 0x9941f7898701ae 0x20ac2f482c90b3e) (w 0x26fa06ac2f7071a 0x1412077c20b0536 0xfe18f8bc1007e 0x108c067803b0a09)))) (q (q (q (w 0xf4c1a040cf807e 0x14140fb82150c1a 0x108c02380410076 0xee00483e3062e) (w 0x152020c5ef0441 0x11e115814b125e 0xa3c2f485a910a1 0x230406e86a50ea6)) (q (w 0xf8c27d8b89071a 0x1ad40048053084a 0x212426b86808203 0x52423b89f301ae) (w 0x37421286a70502 0x4044c386b50d52 0x2e241c188c10126 0x2421283e309f6))) (q (q (w 0x2402982ff00a6 0xe9c0ea823c8203 0x1a9435781078446 0x2542087c6a90d6a) (w 0x10942f7851300a2 0x40400485c7021e 0x25cc03c80a6821f 0xe9c54989670cee)) (q (w 0x3bc19b80dd0d5e 0xa7c049810503c2 0x29e080810f07ba 0x85403c808d0711) (w 0x3c06e8a930cee 0xf8c06a83050846 0xf7414f80930012 0x1e6053810f0202))))))) (q (q (q (q (w 0x1aba053c0ad04c9 0xc8435486b500f2 0xa7c1ee80a701f6 0x24c0828009021e) (w 0x1f8c35840798202 0x91c13e8165065a 0x29e063822f0f2e 0x3bc01f80cf187d)) (q (w 0x190201fc00907c6 0x5cc21189f1071a 0xec00780ff01b6 0x4141f180a7007e) (w 0x40403c80410126 0x1e402086af0012 0x11c35a80090202 0xee354810100f2))) (q (q (w 0x10e407f87a306a1 0x244638427023e 0xf8c2138a8d12fe 0xec00480c100a6) (w 0x109c463897f0192 0x1ba201dc0090076 0x5fc307403f951e 0x3743a98841051e)) (q (w 0xf8c2ac83150846 0x41c35440418012 0x1ad401d800913be 0x12f2023c6af0d4a) (w 0xaec23a8a1d06c2 0x1d4c14781a30bde 0xf8c21288750d4a 0x11c46080dd0076)))) (q (q (q (w 0x2404d80478012 0x9ac18d87a680f3 0x24e0cb89870846 0x16a40bb88a70d61) (w 0xa0414789cd0126 0x1e401d83e315b6 0x1ad435380470012 0x168c14e40798d5e)) (q (w 0x1e414f83bd192a 0x11c01d819707c6 0x35c26b40798012 0x5dc35a82810d62) (w 0x23044c381230d4e 0xec0238079084a 0x5cc56940478012 0x25c3448429128a))) (q (w 0x11c2fc80090076 0x28b203cc0470186 0x242e387fd00de 0x3435786a90d6a) (w 0xec4ef806f820a 0x1a9c0048079008e 0xf3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,712789),(1,12953264180),(2,100609676443681),(3,572018732172820540),(4,2089172),(5,123709488177236),(6,123155503390753),(8,279805582297411218033504231448),(9,53330676359193),(11,4169401057655331823641),(12,279805582297411212535476330521),(13,1017933926738911284),(14,42373807874517274248846110174147518504),(17,132506520821961),(18,70126147164364328548991125),(20,311995045596486653606399123481),(21,391843406902665221),(22,118211794960436),(23,62128917061649),(24,666594874036551732),(25,53330676457497),(26,1085491218207924384),(28,7674638256168252833927),(29,9408920467961177366568),(30,100612897775657),(31,900825483422654517),(32,77077544396111992368586805),(33,13825794191),(34,106115154362518),(35,9408920463562659766312),(36,9408924972110090608680),(37,53330676359185),(38,1753300),(40,5192928277476289127576329903333429),(41,77077876473539064499798056),(42,9408807857626910064692),(45,999917329072046233),(48,3800358077694784905233),(50,255041945181172799619350069264),(51,819690320177823768),(52,8449577176790337634356),(54,79723788034088),(55,631421963849830546846324785177),(56,84121834545192),(57,8117414167029421744180),(58,110510113611816),(60,631421963849862080298577477672),(61,8412152194057900466201),(62,84121834528808),(63,77077913371533558714646569),(64,110510717607976),(65,84122371432488),(66,10268180532),(67,1013420427345035304),(68,110511187370024),(69,34564106562010543295006309156171841577),(72,132506520821832),(76,56631627276329),(77,999917329071923224),(78,1148539965200064536),(79,1085494518957334568),(80,123709353959571),(82,69521167687169557197676697),(83,959347542318284840),(87,436899746289295377),(88,1040432129505288244),(89,1008912430208385040),(90,125908377215129),(91,633902378027315076080615219240),(92,132506789158952),(93,5172583968452563222400661602181173),(94,10268876934),(95,864791744037937204),(96,123709488275657),(97,12952436760),(98,508963389251969103),(99,117107988783156),(101,8855441568055161266201),(102,7932924193449976430632),(105,8301994212603360124980),(108,9445881507353623863456),(109,117107988668468),(112,549501282114150470),(113,633902377326437832633704947753),(114,869299194304798760),(116,1085493414545752104),(117,418877101442629640),(118,62129655373872),(120,56631627358240),(122,1085480223091335304),(126,968374534258720808),(129,15101239449),(136,1153061705292939440),(138,7859002109165579575348),(147,69826572566615),(160,1085494515534463016),(168,1148550409082961944),(173,138001326964788),(174,123705863905296),(175,1044926384022028328),(177,572017632325853206),(182,972883632652877957),(183,55529364168745),(184,454917444138770437),(185,90718635196456),(186,596759038729724023150413791284),(187,1040457422299242536),(188,125905155432500),(189,4685981958111478079510),(190,125355399610409),(194,12953329760),(195,56630687752199),(196,314473645795076574162090172470),(197,3763487111394867085351),(198,1148550411231813822),(199,100617059360808),(200,96218475716648),(201,127005338427432),(202,100616522227752),(203,127005875298344),(204,127004801294376),(206,72846340961487380227965060),(208,819750800901324841),(211,4827787959671241677736691741655065),(212,9408924967160610447412),(219,631416523388494322508700753961),(220,77077544414117043151093812),(222,64383048193584835601342500),(223,125908376821832),(224,8892235973167118614568),(225,792724804889280552),(226,1044931881714614312),(228,77077913371533560258298049),(229,1044931881714384936),(230,1044931881580167208),(231,8855477612803755769896),(238,4685936913316292403225),(241,72846304058972241673969799),(243,1490997),(248,864791743836618804),(250,38387527302857481381142553),(255,1080990919530283048),(259,508929300431577105),(261,106114751782952),(262,132503030849576),(264,8892344059559652221088),(265,801724851949150269),(266,106114751537192),(267,132504104607784),(268,132503030603816),(270,65289853477489516387418164),(271,62128917127209),(274,8523368657783106977924),(276,88859848194340627136561192),(277,12282388532),(278,12550823988),(279,12013690932),(282,68010047306144916779876404),(283,4362338321),(288,8523620437),(290,103366039601204),(291,97867541938228),(292,846774597487591476),(293,103365100077108),(296,9408924972660920426711),(298,132506789388328),(304,128108608659496),(307,8523219990610918957096),(311,8117549265121833009292),(312,128108474212392),(319,4362510368),(324,90169886793780),(325,132506789404712),(326,12953559092),(329,9408924972111030395086),(331,8188166209),(332,128108608430120),(336,1080992018976014377),(337,72846304058984337911480360),(346,77380144799408472895103136),(347,4362584096),(352,9408924972660919164967),(355,631422266376505425373113540633),(359,38084963779533401053650969),(366,4362412064),(367,72846340893926240267346056),(371,990909029500002437),(376,959370087005102132),(383,123709488275508),(389,8523751489),(398,8187813950),(401,6778552381),(406,125905154768936),(408,549501282114150408),(410,66498779337646440899985460),(414,574473397201542205999301558324),(420,224306412503116),(421,113811936911503),(426,633902377325933420680554405929),(428,67076719624269),(429,8187912261),(431,8892362092100639424552),(433,117659958190103),(434,1040435979809374248),(438,564567156693471051244406833204),(444,8523489359),(446,8523653185),(451,628946084029577262529404018834),(456,8560194570494497988648),(457,77077913371533560258347208),(469,1031386441974095889),(471,33853243727977340482420752),(474,132503634845736),(476,72845750562080487002808360),(482,117110941712436),(486,1031427681042202664),(490,65289853472966674903105576),(492,7379382258549992243241),(494,9408807857626910089256),(502,106113677205529),(512,69825498456081),(519,90170222338100),(522,47834259382294),(524,972894631326457989),(540,9408825884671951413449),(541,132506252427473),(549,6376087637),(554,1044961021926613044),(555,8228238769199743402124),(566,38387564169320182544187468),(574,7969952790683379867708),(577,8781695141206379520040),(580,7859137218253643218984),(581,7969952790685863157800),(583,3542202753600629358668),(584,70126220505415531740192793),(585,4649007398023202455628),(586,70126220505428727356121113),(587,77380661308244186030014624),(593,8449581681490282053765),(595,968380035038740532),(597,8188108865),(602,8449577176787116400692),(603,534855081420025466296696496169),(604,1031424929914322984),(617,124807187431476),(618,77380660758732454326886425),(619,7969952787934600798268),(620,55531914502217),(622,1787959291387576345),(630,596756317982466026143079628840),(637,631418941572179510276503748808),(638,4058747614811174461495),(639,77078282351452681131532496),(658,1049465172316979241),(665,279801652587458132096317440004),(667,8523653218),(690,8892371100951109099721),(700,131955757547605),(703,636374026570292702559656329352),(732,10805780496),(740,3579060193706555678737),(742,1085494517682479270),(745,4685905389770248912958),(751,3542202751401538994252),(768,218254266122244),(774,508967237542551600),(778,436900845800595473),(780,1148518514588811287),(783,3318049),(784,3350817),(788,9408970011955796172977),(789,3350823),(790,1148550411634647238),(791,30226466282644251840389124),(792,216060075294796),(794,9445818463007429484711),(799,51132995616845),(800,1148555359906676929),(801,117661972824128),(803,3252551),(805,314470926228392185669124931588),(806,222657145061452),(807,8523472967),(808,217709342736460),(809,216060880781411),(810,222108194734179),(814,62129185398825),(815,1148541615004664012),(869,9408852906269715611783),(870,491573),(872,7969952822022145548340),(874,100616455241780),(909,139652339761278),(919,53332421566486),(921,120960776315027),(923,8523595838),(924,1040455223679312073),(931,6752080344761731047497),(933,47832447057945),(935,572017630178107414),(936,423386197889835033),(937,34088551882774),(942,508963389520404559),(944,508967237810921513),(945,999917329071923353),(947,977365238222061640),(950,8006751703236677795904),(952,572010484829167648),(954,8523726942),(958,9408924972109151125670),(961,8523726910),(964,1013427027905683604),(966,414377900197355526),(969,534855084593338399711531925639),(970,12617670708),(971,117110606028852),(973,968384434159108228),(974,990910129816936500),(977,972894631259349139),(978,572010483352526873),(980,463909248217456662),(981,17114325175),(989,106115153920052),(990,8043753310768959438996),(994,100615582834820),(996,972894631259349140),(1003,4132570628150711140428),(1004,900803498021822473),(1006,8855482116403384385732),(1007,1031448024424554697),(1012,62129185661001),(1018,6644473924),(1022,4169401060404647960601),(1024,17114816686),(1025,4685909891719534927897),(1026,8188207169),(1028,9445602263833211363488),(1029,1080989268317151304),(1035,2069028632356399463574783756935207),(1037,314467903397433403022699077654),(1039,9408924972110828871846),(1040,508960089106333704),(1041,4169401049959085973529),(1045,508960089106333764),(1048,59380406452284),(1050,12685000756),(1051,38387195238940656766623769),(1054,109414628007944),(1056,30240126844950),(1057,8560320698775009263749),(1058,69826572492892),(1063,990910679572586548),(1066,1736791),(1068,959367336950964276),(1070,968391031027605556),(1071,328789163828887577),(1077,4685981958111276490793),(1082,8523409190731657134287),(1083,12953559214),(1085,1040457422299799716),(1086,972895730300788883),(1087,972895730301067411),(1090,7583957029),(1092,1153045212618424494),(1093,574474001996506921287833665669),(1095,1013430326977044532),(1100,1148550409083945012),(1101,1085494519158907076),(1104,77380661380305078804144288),(1106,972888031169290373),(1107,67077793423420),(1108,589329282504212405109125357576),(1109,125348016988201),(1115,1040435979809603759),(1117,436884902143983641),(1120,1148541614467752086),(1121,103363288014900),(1122,3800452665382795665449),(1123,1148536116775346377),(1125,463918595878494230),(1130,124807187562548),(1131,124805576818740),(1132,1148541615004565708),(1133,70126220505415531538866201),(1134,76775645023141755612676297),(1136,3800358072196287201305),(1139,328798509677707281),(1140,1148541614467260563),(1143,495452589698654246),(1146,70126220946838673564442760),(1147,100617059221556),(1149,574472188349523076264823423111),(1150,117659959222405),(1152,1842020079102066713),(1153,972894628239057032),(1154,7969952822022145908869),(1157,13503584177088004661286),(1158,1031444175731146949),(1164,1085494519158989007),(1165,77077913344508114606137545),(1168,88512363937800),(1170,9408924968811891458255),(1172,508929300297359377),(1174,7047444454062500708488),(1175,103366039478324),(1176,27203930345656096844718084),(1179,3136320334185749331972),(1183,1148548762098712766),(1184,40134926082070),(1186,8523395679932774555780),(1187,283757015711555592),(1188,10000318516),(1190,9445881510652964102334),(1191,34088551653395),(1193,3800421132488084480022),(1194,105559626096665),(1196,117107988676660),(1197,463924642386993193),(1198,990910679573217332),(1199,8117540287063193198726),(1201,8523395679932775022793),(1202,15089684372816524361732),(1203,12953329680),(1204,328785314934104086),(1205,40134926139417),(1206,62129185767492),(1208,69826572492860),(1212,981902929958609095),(1213,990910129817329716),(1217,1148550411030372535),(1218,7248502869),(1219,118209782145156),(1221,50582702825532),(1223,69825095983126),(1224,116011228913830),(1225,6778658893),(1228,59380540940324),(1229,55530505183240),(1230,3691421737),(1233,959370085729984564),(1236,9445818456959444689056),(1238,9408924972110560370878),(1239,1035927981531652233),(1241,436896997912944672),(1242,990910129817288852),(1243,220698924347031577),(1244,360328107062009881),(1246,572024229395554336),(1250,572019281391935567),(1251,55528558764040),(1253,6107603012),(1254,77078245412924138787963070),(1257,990910129817288756),(1258,140203907596481),(1259,999516),(1262,132503634845841),(1263,1040453574143418569),(1265,102815344263220),(1266,68916741670855888258367620),(1269,62129185620016),(1270,77078245336349749439611014),(1273,8302034751048126169233),(1276,7248552027),(1277,2751774728),(1283,8523395679932774531204),(1284,117109935161396),(1285,9408911450314413629510),(1287,2555860939762476901350322098241609),(1288,77077913394053208803508400),(1297,4685972942113311342617),(1302,508960090515644448),(1307,463918595744276548),(1316,69823436044574058253271172),(1317,1153027620096917649),(1322,125906027847732),(1327,972894631594934405),(1328,887312490618208308),(1330,8117526774614506651700),(1335,463922444773285961),(1337,9445746397715736731841),(1338,9445881521099398504670),(1343,574468863618817452035002777672),(1344,972895731106570390),(1345,4685909894469454929945),(1346,972894631594926228),(1347,9408879927867479834831),(1348,572010484829003831),(1349,8449622214436684669076),(1350,999917878962176135),(1351,4362526773),(1357,66498963782546636447826065),(1365,999919528296767623),(1369,436896996973273113),(1371,8892253978219376681096),(1375,70126220906302428560302216),(1381,3800421132487614603289),(1384,1153061699789250623),(1387,900799096821628960),(1397,8117526774614708133940),(1401,959351393092788276),(1402,123709689569481),(1404,14832804046),(1405,123709353959557),(1411,104465886683271),(1416,1031442526463664276),(1419,117108257234996),(1421,69826371133527),(1423,436889300391763993),(1425,8855482116403384426692),(1426,126458065109079),(1429,16108069005),(1431,55529028624425),(1432,117112150016204),(1434,47833453633555),(1436,8485894127209840713753),(1438,47832447000584),(1439,117110941868084),(1441,1085491219550249153),(1443,4685936913317500477465),(1446,47832447107091),(1447,67075914219597),(1449,423386197419933721),(1450,999917878961578119),(1455,123709689569425),(1456,1022438075987951764),(1463,9445818439365111021713),(1464,68916741670850387210559620),(1465,495452587550908438),(1468,3542193746401240399948),(1469,572024230469533775),(1470,69824290562056),(1473,1031441424602669108),(1476,1013431976379195590),(1477,8117526774614707970100),(1481,495452588557656105),(1482,1071984270166999175),(1483,391853303446970393),(1484,120411020501140),(1486,463901001410486280),(1487,8191322758108934250504),(1493,1753173),(1495,549710364953505967435875033096),(1497,972894631259349145),(1498,391851654649405465),(1499,4685936913316963606569),(1500,7859258839083149664308),(1502,463904850170945558),(1503,328789163828871193),(1506,8523710524),(1511,14295408692),(1515,1013428127752904905),(1518,67077457748045),(1519,572019280452378672),(1522,69826572566636),(1524,7248535643),(1528,7583834174),(1529,7584202832),(1531,108308271325257),(1540,110511187370000),(1541,1148550411634647175),(1542,4649065948117497135180),(1543,807160482324201356930176049158),(1545,69824827506767),(1547,29017540436006924584230928),(1550,311995046039276079115412291660),(1555,1837521980522872908),(1556,117661972742198),(1559,56631627161638),(1563,8302034751048126169248),(1572,76775645027646455489872070),(1576,4169401060405856100425),(1579,67625804152854),(1583,53331481927712),(1589,8302034749398523125920),(1591,990910679573217433),(1594,7674777889197714972805),(1599,8188035133),(1600,1040476),(1602,118209782268051),(1603,14295408774),(1605,8117549265121832960133),(1609,10134659209),(1611,12819341489),(1612,7933050311282242281606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x134c0cc831b0371 0x2f3c57c8a65048a 0x1902049c3e3051a 0x2f3c049815b0ab2) (w 0x11c01d8009051a 0x2fdc249407980f2 0x3c06d80cc8127 0x65c07e8c850daa)) (q (w 0x1b2c43a8234812f 0x25c03c83e3084a 0xee004803b008e 0x25e200ec01d0d4d) (w 0x106421c879b0f46 0x106c023c8c7084e 0xf8c00e8079884e 0x275401d401d8012))) (q (q (w 0x24fc283401d803a 0x964420828f02fe 0xf8c214841d01ba 0x1a9a04bc2230012) (w 0x1a9404b86890066 0xec024828b0a9e 0x1e2019c01d0d5e 0x2e641a840ad87c6)) (q (w 0x10a458b8a87150a 0x27c40040c987c6 0x3362a789cd127e 0x124066828f056d) (w 0x124353800d0076 0xec019801d0192 0x3413f401d8012 0x7400487630067)))) (q (q (q (w 0x1244ea86a68093 0x5cc4c340498076 0x8ac4ac81f1048e 0x74024898301fa) (w 0x94200ec03b0012 0x11dc49240498516 0x304212804909f6 0x241f1803b003a)) (q (w 0x1a942fc8050803b 0x5b201dc0090852 0x1074079800f120a 0xec1f18429151a) (w 0x2402d80470012 0x12617b8b9e8077 0x1a34028c82300c6 0x26741f186e50db2))) (q (q (w 0xec357801d0012 0xee00483e300f2 0x326372865d0dc1 0x1bfc30681ab1041) (w 0x25c29f86b50cba 0x16c17b80c91082 0xa841f1841d01ba 0x10a44a280d10946)) (q (w 0x2401d89df003a 0x1c7432e8720812f 0x251406884a3012e 0xec00e80090852) (w 0x241f180510d12 0x244ef86a9003a 0xee35786b50076 0x142024c0491045))))) (q (q (q (q (w 0xec04e86a907c6 0x1e435a801d0012 0xee357800907c6 0x1ef2028c0bb0de5) (w 0x14402089cd0b62 0x1a940db8753051e 0x3c06880dd003a 0xf8c546841d01e6)) (q (w 0xec4ea80090852 0x1fc59786988083 0x17b4071869b135a 0x1043468a8f0d1e) (w 0x72020c03b003a 0x1b62028c6a7163e 0x1aca01fc051007e 0x17b400e86a501c6))) (q (q (w 0x1fc45586a4812f 0xfc00e8097135a 0xf8c03c803b0082 0x144344403f8012) (w 0x1aa4004803f0ec6 0xf8c03c803b13aa 0x25aa01dc6af0012 0x20ac35a403f800a)) (q (w 0x16c42e82f70592 0x1aa401d86890012 0x241f180488083 0x10435a801d00c6) (w 0xe5c63a40418d52 0x3c195867914be 0xbdc16480af01e6 0x2174368841d151a)))) (q (q (q (w 0x1a34033842900b6 0xc5457c404987c6 0xbdc06e87a90d66 0x10a402d879d083a) (w 0x7401d800907c6 0xec00480490d12 0x1244ea80508093 0x26c020c6a90082)) (q (w 0x72024c009015a 0x15201fc6a7007e 0x12403d803f1706 0x104115801d081a) (w 0x1aa401d8009015a 0xee3578009015a 0xa042f58a730dad 0x1b8432e816f0dca))) (q (q (w 0x23a400780d10946 0x10941f186cb0d1a 0x7401d8009133a 0x230406e801d1282) (w 0x2417f80090076 0xec06086a90076 0x30da01fc09d0012 0x4344dc813f072e)) (q (w 0x109400e803f00c6 0x2e2417b88c101ba 0x304354803b0012 0x29200ec0090076) (w 0x26d201dc0f906ca 0x3214524403f921a 0x10a407c81970916 0x241f1868900a6)))))) (q (q (q (q (q (w 0x3212020c01d0936 0x3941378877031e 0xec3444049811e 0xc940048041053e) (w 0x32c353403b83ce 0x10600e803b064a 0x2a413780431909 0xe5c10a808f02aa)) (q (w 0x321c30a84b10d0a 0xd4423f8a2d15f2 0x2400e84a1093e 0x321c024404387ba) (w 0x4fc0a1867715f2 0x1041ee829f0086 0x128424f83510012 0x1abc01d81e7003a))) (q (q (w 0x31ba01dc01d0936 0x11ec1f186890852 0x74250849f06a2 0xcc35340418012) (w 0x10400e81050936 0x17b405b82be8067 0xec019829f042e 0x2c5c542403383ce)) (q (w 0x1a9a01dc3e30852 0xc9424d868900de 0x127c1a880330076 0x10e004801d0942) (w 0x1a22024c28b1421 0x127c1a880330076 0x146004801d0942 0xdac02480f10d65)))) (q (q (q (w 0x11741cb821913a6 0x3425784b115ae 0x126c23f86a70d62 0x10c276803b064a) (w 0x128424f83510066 0x126c3578009003a 0x2be454d4043803a 0x50c0538677179e)) (q (w 0x14435a8a2d027e 0x128424f835108fe 0x1260198009003a 0x12444c83ed02a1) (w 0x126c35780330086 0x87c35a4033803a 0x322a024c0330087 0x11ec01c808b07b2))) (q (q (w 0xf1c10d80f5011e 0xd4409f89550cee 0x10430a896b020a 0x128423f80090092) (w 0xcc192801d093e 0xce00e849b0d5e 0xe605c808905bd 0x107a024c0330d51)) (q (w 0xf8c08480dd008e 0x2402484270082 0x257c1e087928093 0xb8423d80470f92) (w 0x50c3548677084e 0x124250849f06a2 0xcc00e80090082 0x7600e849b0d5e))))) (q (q (q (q (w 0x98427340338d6e 0x11e187888a8083 0x12600780f71501 0x1460e289af0399) (w 0x246a020c4cf0081 0x10d4481405388ee 0x16e2f780d880ab 0x1c9a033c4871035)) (q (w 0x632037c7050046 0x2dc400740798f56 0x12042428a0e8117 0x185423f8bae811f) (w 0xe9c2a08bf2812f 0x27600e86ac8137 0x29617c839b1371 0x98a053c46118a1))) (q (q (w 0xea404b40a9831e 0xcc35640978286 0x1b7400e86e6815b 0x142c41e8b60815f) (w 0x7437640b78a0e 0x17c04b40bb8dee 0x1c4c00e872280bf 0x30614286cc812f)) (q (w 0xe7c234898b0655 0x253403c807e8193 0x23d203cc5eb0726 0x32e14c873915ea) (w 0x336393801d0e29 0x33e38c801d0e59 0x309a068c0090e21 0x56402d40d588d2)))) (q (q (q (w 0x14c49288d880b7 0x1e2421884770d6e 0x2435b40538d6a 0x12344e28c1281af) (w 0xe1c1f58bd681b3 0x29d206dc42b11ba 0xde419540e389fe 0x127407140e58c9e)) (q (w 0x22402a40e3876e 0x17ac071829280ab 0x3be54486a681c7 0x1adc354881f0d65) (w 0x3ce5cc890c81e3 0x228415a849706a1 0xa4425b40f58bd6 0x2c5c1ea804881ef))) (q (q (w 0x12d41f18429016a 0x30400d40498182 0xd7c48681d10037 0x3042678919013e) (w 0xdc299864a813f 0x2ed44a7825d0a8a 0x39c148874f131e 0x2c8c19e40378056)) (q (w 0x133c17284310a22 0xa2400740f98182 0x3040ff40fb92b2 0xc4403a834281ff) (w 0xb94034842704e2 0x30401640698182 0x3c2268aaa805b 0x1e7425a840f06a2))))))) (q (q (q (q (q (q (w 0x30419680490852 0x3a201dc0c10076 0x40c34440498182 0x30406141018d5e) (w 0x10c457a833c8187 0x30417282710fbe 0x43e2d5831c820f 0x46635381138522)) (q (w 0x3040e7411d8186 0x48602486b4823f 0x32419780570c5d 0xbf40628a3700ca) (w 0x48405386b3074e 0x1ab41f884d1037e 0xec08186af04fa 0x235c1258049023e))) (q (q (w 0xee0608b17065a 0x199c31882830191 0x23bc24284810a96 0x15e0c188c505fa) (w 0x18a42c2852b052d 0x153c1c189ed0b52 0xe4c3168c0b00fe 0x15c35986b70a1e)) (q (w 0x2b420680b5049a 0x31fc06440c58ad2 0x152c333863108d2 0x1214240895b0b1a) (w 0x60c46282fd11de 0x2ee427182488193 0x14ac2e085bf04fa 0x6a42d486290b0a)))) (q (q (q (w 0xe2c1c189ed1416 0x302c03f854f05ee 0x1bcc28783930c5a 0x15a406286f70192) (w 0x2d40018b17049a 0x10c06080ad081a 0x10e08e803b037e 0x1ada03fc0c10109)) (q (w 0x10cc030815d01ea 0x1e43594061876e 0x103405a80610d6e 0x2c5c2198a8b06a2) (w 0x1bca030c0c1111e 0x127403c85eb06aa 0x2d400180610dee 0x10cc5458351081a))) (q (q (w 0x186060888f162e 0xeac33b8b5f13e5 0xd4435b849d0d6a 0x223c58b84331516) (w 0x10c35781bf00c2 0x30408e803b015a 0x3040bc88428077 0xee01d86888087)) (q (w 0x24438c80690e05 0x15042988be480c3 0x1a407f870080f3 0x1bec1388a7e80d3) (w 0xcb4268807900d2 0x2b406080610ad2 0x8bc063824680c3 0x1440c880fa80d3))))) (q (q (q (q (w 0x46410b8455038a 0x304196824d04aa 0x1bca028c4ef0d6a 0x27c3d28085878a) (w 0x304028803b065a 0x2d407f8728816b 0x27c39040b580a2 0x14602880b50e3e)) (q (w 0x1c4c3d283c50dd9 0x30401d832d00a2 0x3040424051815a 0x26c3d280ff010b) (w 0x1abc0608569065a 0x26e01d805100c2 0x1174230809313a5 0x5143fe8a2d18be))) (q (q (w 0x3041e240938182 0x124c1b980f2813f 0x1174230843f0816 0x1ff40498a2d18be) (w 0x2f3c04f80bb028a 0xc94028809b012e 0xec196810500c2 0x19c0fa40518182)) (q (w 0x24435a406181ce 0x7340278b3c80cf 0x3041968255042e 0x200c0c58b528127) (w 0x39c06c848702f6 0x2acc04f86a68137 0x30401d8051065a 0xbfc37d40518d5e)))) (q (q (q (w 0x30417f86ac816b 0x3165e782488177 0x1c0a063c0bb00a1 0x1aca064c091020e) (w 0x954079c6b701c6 0x12940648113059e 0xed40f181d081f7 0x46411680c48233)) (q (w 0x2f1413e89a3001e 0x5dc46d852b051e 0xcb45a386f30082 0x1bca020c0c104aa) (w 0x1bdc07185eb09aa 0x95404980fb0082 0xec06386b50192 0xc2c056404180a2))) (q (q (w 0xbfc04f86ec8127 0x30419680930182 0xb3c07f86b28127 0x15a408381130d52) (w 0x49a062c4a50126 0x27c37440c7892a 0x150c5bc89d68193 0x13f462b80e107be)) (q (w 0x38617e89531196 0x3ee060856903fd 0x3ec1f880e10109 0x24c07380c50192) (w 0x1442528041020e 0x106060832d0076 0x2e72028c0c100d1 0x1a603188e103a6)))))) (q (q (q (q (q (w 0x1bf2042c1130159 0x303a049c0c1016a 0xf845a68b35082a 0x2d607386470c02) (w 0x1ad4014c0370051 0xde3a581450122 0x143c391854f034d 0x143c24880f30182)) (q (w 0x2b2c3a581451672 0x51401486b5006e 0x10401d80850e96 0x19c03486b2806f) (w 0x2464b58066810b 0x4e400d812b0339 0x2f3c1468af9007e 0x2464267850f0086))) (q (q (w 0x1ab409f86a70182 0xfe35a80850122 0x3045e78b110d51 0x87c01640438d5a) (w 0xdc02186ad007e 0x3aa016c03b0082 0x1846408b7906b6 0xfc4033806316fa)) (q (w 0xfe073898f0b56 0x121c5118359102d 0x16ac07381631006 0x1bf428880c68087) (w 0x21607c86a880cf 0x10c2b486b300ce 0x39c4c7803f01b2 0x87c60b406783ba)))) (q (q (q (w 0x18c1d5810d0662 0x263c01f80d900ce 0x39c01b80410b56 0x2d4a01fc03b005a) (w 0x60c5de8b7315a2 0x1ba40e485ed0e02 0x134435a802300de 0xfc5cb80e7081a)) (q (w 0xec0168041006e 0x660fe80188047 0x1f74595836f0279 0x133c172851109ca) (w 0x1aa4033c0c1179e 0x1acc3538967051a 0xb402085c90032 0xdc01185690076))) (q (q (w 0x2d430e40198182 0x1d2c0858059029a 0x39c0c18187040e 0x1bcc02d871e80b3) (w 0x2ca02dc7010e56 0xa340b280671252 0x15a437e86ef10f6 0x16402d80850182)) (q (w 0xb401b80190ad2 0x104011803f0076 0xec020802d172e 0x18ac11487d68033) (w 0x12bc4d980d508c2 0x16ac2438b1b06b2 0x6600c86a48047 0x8a016c00505b9))))) (q (q (q (q (w 0x2c1a01bc487145a 0x6540e2815f192e 0x3045e784b88077 0x1a9c0608019005a) (w 0x660608019167e 0xb60608b3f0d4d 0xfe060847712b9 0x119c020c0190d55)) (q (w 0x6406b40599902 0x3a02cc05900b7 0x30414687951186 0x19c03a802480cf) (w 0x85c12588d5039a 0x9541968019051a 0xb244e540258182 0x1c1c21680f680cf))) (q (q (w 0x1bac06880e9176e 0x30400c86930006 0x1be00c80590e12 0x1e1488283000d) (w 0x6400186eb01a2 0x1a4c387806f0182 0x304123406f8032 0x2460608244810b)) (q (w 0x92a059c0c10491 0x3045e740b58182 0x31e060822e818b 0x8b2064c0c10455) (w 0x30441a40d58182 0x386060836c81b3 0x282203dc0c100f5 0x30449740e98182)))) (q (q (q (w 0x3ce060897a81d7 0x295207cc0c114c1 0x30457940fb8182 0x4660608334820f) (w 0xc208ec0c11715 0x30430c40318182 0x4860608948823f 0x1e52091c0c111ed)) (q (w 0x30417f41258182 0x4ae0608aea8253 0x7c2096c0c10f2d 0x3040ba41318182) (w 0x4de0608858826b 0x45209cc0c10f75 0x30406941158182 0x4ee0608b3e81a7))) (q (q (w 0x2c5a09ec0c1111d 0x304427413f8182 0x526060828c8287 0xcb20a5c0c113c5) (w 0x30400141518182 0x55606084d28007 0x5ca058c0c10161 0x30400241578182)) (q (w 0x56e060821c800b 0x12e20aec0c10799 0x304253415f8182 0x58e06082f082c3) (w 0x2fa043c0c1010d 0x30407e40bf8182 0x59e060848881fb 0x1ca0b6c0c10545)))))))) (q (q (q (q (q (q (q (w 0x43c34f40738182 0x1a7c14880190012 0x30602480190012 0x12406080250d1d) (w 0x30602c86ae8093 0x1fc21680f70065 0x1c6c089864281ef 0x3dc00c80030012)) (q (w 0x6ca024c0490182 0x2dbc16187d903ee 0x3de2f881590292 0x33a024c0490d11) (w 0xc37a840d0226 0x1a7403780010d5a 0x2b400380498092 0xc353806f0002))) (q (q (w 0x33e00c816c800f 0x141c5ca88090341 0x6c4d48350821f 0x154c3ba81d108fe) (w 0x5640a4810f0a7e 0x44c34780cf0be2 0x1a7c34a85651232 0x133c28780e30002)) (q (w 0x12403780070d36 0xfd2003c6b50182 0x7640d840498c7e 0x141c295817f178a) (w 0x143c2678019026a 0xce089803280df 0x177a026c0190099 0x132067c597169e)))) (q (q (q (w 0x9435340338066 0x61426340258066 0x38e2f88c8108ba 0x2b4353842b0792) (w 0x103401980c100b2 0x6403486f8821f 0x95c2a380ce8227 0x60c2d587830e6e)) (q (w 0x33c14780f6819f 0x60c08980690dd2 0x103401980c100b2 0x1c0128105021e) (w 0x226c033848e80d3 0x74400d835106a6 0x1bc29f85530eea 0x24640318b7d0037))) (q (q (w 0x16437986e9099e 0x11ac2ef4067881a 0x1cdc4fd81810f1a 0x3da037c06316fa) (w 0x1c040318105128e 0x1be380806f051e 0x6a067c10f0d51 0x2464267840d00b2)) (q (w 0x1bc067806316fa 0x43c034804100ce 0x304019840d004a 0x10340568059000e) (w 0x1dd2003c6b5009a 0x11ac231848f0fae 0x1e00386a48037 0x123a012c1490121))))) (q (q (q (q (w 0x112c1bd85930092 0x15044358b9309f2 0x1e400340338306 0x3540e840498d66) (w 0x15a407f804880cf 0x36c3544049800e 0x1be1cd8bde80d3 0x33e30f814d12d5)) (q (w 0x5342cc82530219 0x24dc328861d0b5e 0x22140b483a10c02 0x1bc5df885f0302) (w 0x42a037c06303fa 0xa445f840db81be 0xcc35940df800e 0x103402c80190d56))) (q (q (w 0x1ba019c0070092 0xca037c0cf0caa 0x15a406085c700d2 0x15b44544069800e) (w 0x174c29f8be90ad6 0x16ac19887830e6e 0x166412781b28183 0x111c30d865303fa)) (q (w 0x11b42d58c81029a 0x25ac1988b7d0182 0xc34983ab00c6 0x16400c84d10dd6) (w 0x12406f85ab081a 0x1c01984cf09de 0x1fc34440c180d2 0x18c06d806e80ff)))) (q (q (q (w 0x1a406083ab00fe 0x164268803309de 0x1e06f80070092 0x132019c0c7001d) (w 0x1e352805b000e 0x1a4c05e82550075 0x5740a880190e1e 0x482024c00702be)) (q (w 0x136003815f01fa 0x12602480599756 0x1c3c12a803b0241 0x5740af81510032) (w 0x63c06c403b800e 0x374159828f04d2 0x140ae827d0212 0x712024c049000e))) (q (q (w 0x190c10b8877031e 0x5740a8801904aa 0x15e40268049000e 0x34201dc03b009a) (w 0x16400c803b0616 0x70c64980448077 0x1bac43b820b031e 0x57c0ae81510032)) (q (w 0x6602c803b000e 0x1c01dc00505b9 0x402040198032 0x6600c86a68083) (w 0x1ab400c80fb02c1 0x1e02080070192 0x66003837d0d61 0x1c35840418d4e)))))) (q (q (q (q (q (w 0x3c0ab80b4808b 0x702024c12d190e 0x1ad2026c0750322 0x3cc026845d0062) (w 0x24406a81d10d62 0x27c0ab800f018a 0x1360038149024a 0x2542f9857f0395)) (q (w 0x19dc4b38a4b00da 0x64402686a900be 0x3540e8800f0416 0x524092809102ae) (w 0xf8c2e380c5013e 0x13602080c30d56 0x1aba012c0c50049 0x1ec061404d809a))) (q (q (w 0x1abc003804d0082 0x1660618040809b 0x1a92026c2410099 0x134357405b8272) (w 0x81c06d8964809b 0x188426e814d00ba 0x5c202ec3490ca2 0x1ab202fc2d90fea)) (q (w 0xc34007404d809a 0xee463787331662 0xe621a803905ce 0x19e0a0806701d1) (w 0xe42034c0ef0099 0x1bfc0c7820d0172 0x1b84064874701d2 0x132c29b406d800e)))) (q (q (q (w 0x1a64036870a80df 0x1c9437080050ee2 0x3a036c00700de 0x1d60588167017e) (w 0x19e436c81470045 0x1b8c03380830112 0x3a43e281228047 0x8e01180c902ce)) (q (w 0x8c39480750dc9 0x121c1338b248047 0x1b434480230d4a 0x59c3e2815a8047) (w 0x432186e90eda 0x1bca036c40d0e8e 0x1a3c36b806d04ce 0x1a402684870046))) (q (q (w 0x100423083ae8047 0x26f454184b1006e 0x134243814506b2 0x8c03486a70b56) (w 0x229409981428047 0x1425586e0806f 0x16ac0268a8905ba 0x18d44c8406d800e)) (q (w 0xb9c08e85250a56 0x5f445b8bc5004e 0x58c09b80e904fa 0x117403486d70192) (w 0x1a3c39b828f1902 0x8c243806d0dea 0x1c2e385f7009a 0x9c00986a6804f))))) (q (q (q (q (w 0x1461440138046 0x1342068a8905ba 0x13420680130c86 0x16944f240138046) (w 0x27c062802502ae 0x4a011c43f000e 0x16c02680610186 0x27e40c440138026)) (q (w 0x16ac2438b7b12e2 0x1a402280278a5a 0x26a02dc013009a 0x13400980c3064a) (w 0xc206802300b6 0x10a011c04d00b6 0x320409384610a8a 0x30c0118837172e))) (q (q (w 0x8e026801300b6 0x9c003813b0dc1 0x16c009804d0046 0x4e357804d10aa) (w 0x4a011c1290d55 0x2ec355400b8016 0x38c35340278026 0x4c1e4842b094a)) (q (w 0x6c64040438032 0x1aa416880e500de 0x9c0228013094a 0x844444401b8086) (w 0x85c2f881590292 0x6c35640278026 0x2d5464c401b8d6a 0x2f72021c963140e)))) (q (q (q (w 0x9c020404d8a6a 0x16e2d280e0804f 0x186039817d0165 0x5245a180e10b4a) (w 0x12940c28477018a 0x1a60208013000e 0x18600380c500c1 0x6c00080690d55)) (q (w 0x5f4042401b804e 0x6c35a4027800e 0x11dc02d80248037 0x1be202dc0070292) (w 0x3ac11240698126 0x4c215830f10fe 0x1e400d406d8192 0x12640aa8c4880df))) (q (q (w 0x11c040804310fa 0x171c14c830f0196 0x4c215801b0ad2 0x4a021c0030d66) (w 0x1fa435440238046 0x2f1413e80430046 0x104022801b0a5a 0x17c02e404180de)) (q (w 0x4c252804d130a 0x16ac2968b7b0032 0x7f40da40438036 0x2c034806302d6) (w 0x16400984a50086 0x1a9400d8041008a 0x1aa403686b28017 0x9f42a080230fd2))))))) (q (q (q (q (q (q (w 0x1142968bc517ca 0x120a005c00b0036 0x564024805b0532 0x10621880e08047) (w 0xc8a005c00b0d59 0x4252846d06b6 0x14b42d58b7b0026 0x39c4c7801b0016)) (q (w 0x2c00d852d178a 0x30a401186e28087 0x14fc2a080430dae 0x2f1413e807f17ca) (w 0x6c00980450a5a 0x8e00c800b081a 0x64022804300fd 0x169402084048087))) (q (q (w 0x106062815900c2 0x117402186d71852 0x1144b8884504fa 0x103400d80130046) (w 0x4e00380190016 0x1aac06480c50121 0x1142968bc504fa 0x4c00580010036)) (q (w 0x52423b80408017 0x2c4854013800e 0x6e00580ac8033 0x3e2011c00b0d6d) (w 0xee41a38133061a 0x2e641a883b30072 0x10d45d980550112 0x1a2401cc0b9018a)))) (q (q (q (w 0xe8c44240418d6a 0x26644fc80151262 0x104296875d12da 0x1a7200ac0010996) (w 0x1a7c164892512da 0x21c5cc840b06a2 0x1abc21884770f12 0x34406284cb002a)) (q (w 0x2c00d80450002 0x1060a38236802b 0x29ba00ac0150d51 0xe641d38a0f011e) (w 0x132c26c804100ca 0x34400a81010016 0x2c022801b0002 0x14c35740158d4a))) (q (q (w 0x10e0058ab3018a 0x17142d6899316f1 0x14b41418805110a 0x10c29689990eba) (w 0xb3c3548ab30002 0x54352800b1566 0x6c022800101a2 0xa9405440018016)) (q (w 0x8c07480158192 0x2c06b80010192 0x5406480e88003 0x20447d800e802b) (w 0x2845cc87c915f6 0x2be408c4043818a 0x1ad2023c77d0b9a 0x1abc0a78677005e))))) (q (q (q (q (w 0x1a2404380550072 0x1aa2017c0230012 0x41c0c9812f016e 0x22c00780d9022e) (w 0x13c03e80710092 0x4fc145854f00ce 0x27aa01cc0070012 0x1ac435a83a70402)) (q (w 0x1acc01c80070d52 0xbe011802f0002 0x2401781030d5d 0x1df2017c6890046) (w 0x2d4c20b817f05ee 0xe607382c708fe 0x2acc35784310085 0x1a9400486b30532))) (q (q (w 0xbc011801b0002 0x2d4c16084168087 0x39c14582c708fe 0x1d441d08c0c8093) (w 0xabc156857701da 0x10545bc404d8016 0x1714166858f0b5a 0x1d2c0268831114e)) (q (w 0x39c35886b50a5a 0x12455986a9000e 0x400483f10d66 0xbc00d80430046) (w 0x54004402f8d4a 0x8a00ac00b0e56 0x540cb82630f56 0x1a9c01780c90002)))) (q (q (q (w 0x17b40a481108003 0x1ad40118001042e 0x5940de8030802b 0x9404f80c50b4a) (w 0x540688001008a 0xc8c41840018016 0xfc400440158a5a 0x342000c0230002)) (q (w 0x26400040258016 0x104353402f808a 0x302428a8abe8063 0x2e641a883b30d66) (w 0x1aa421a8bb3018a 0x1a24012802f0062 0x1a9406186af0d6a 0xc621a8036805f))) (q (q (w 0xc433e814f0145 0x4fc01380e903d6 0xae40fb82030002 0x7c0b1827d000a) (w 0x4dc064813f004e 0xc437440378002 0x9c08a8163006e 0x1eac13180030262)) (q (w 0x3240118025027e 0xe3448001005e 0x34c57a865f18d5 0x3d2017c153027a) (w 0x54c01787030876 0x8c2528767027a 0x169401340038006 0x9400186888063)))))) (q (q (q (q (q (w 0x60c61786b08007 0x428a80378d66 0xe401b4041800e 0x1c000807b0082) (w 0x1abc01180030d4a 0x26dc45d40378d6a 0x3240bf826b051e 0xe600080dd028a)) (q (w 0xe400c89010cd9 0x403d86b1028a 0xc4c0234019800e 0x1acc078877d0b42) (w 0x7e40d740398016 0x66c06c80b302ca 0x64359803902fe 0xc01180c50192))) (q (q (w 0xc0a281090002 0xdc09c86a7006e 0xe35486af0d6a 0xfc3c489251661) (w 0xc21880c508ee 0x34435486b50046 0x115c4e640038016 0x4ac2d882f30042)) (q (w 0x4fc57c83511662 0xd2c0554019800e 0x277455b80190776 0x1ac028800e8033) (w 0x2cc4095400f80ee 0x2ac17983bb15f2 0xa9c49681ef011a 0x27740078ab70032)))) (q (q (q (w 0x3e003813f0296 0x1dc0358033004d 0x4fc08d40198002 0x8447e817c8043) (w 0x16e433b800f0032 0x1a24359813f0096 0xc9400e82ab00ae 0x1c00086af013a)) (q (w 0x8c00186a50016 0x19dc2dc80a2801f 0xae413181f703d6 0x239c3d58115003e) (w 0x4c401380e90426 0x324155813702ca 0x1a2400080c5000a 0x3e0118003001e))) (q (q (w 0x4141b1800d12d1 0x8c001801d0002 0x25ac001400d801e 0x3c0068001000a) (w 0x1a92007c07f001b 0x1ab400cc001172e 0x8c001800f003a 0x2c068800d005a)) (q (w 0x54c07a400d8d6a 0x1a2409e84330876 0x3e0068023004a 0x3c00180190035) (w 0x76000803b0033 0x1a9c01a811f1241 0x64011800100c6 0x34001800f003a))))) (q (q (q (q (w 0xa0c23e40038d6a 0x1c34486b1086a 0x1934335854c801b 0x1d844fc80ed0746) (w 0x3437f880b13d6 0x6c10285690022 0x1c00580010d5e 0x1ea006c0030d4a)) (q (w 0x3e0008007002e 0x40078029012d 0x5c057400f8016 0x2c000800f0dbe) (w 0x401d800c801f 0x1a22006c00b01a2 0x1aa4011800d005e 0x1ec04b400d804a))) (q (q (w 0x460058001000e 0xc007803d0001 0xa4352400f801a 0xc252801b002f) (w 0x36007800d0002 0x3400282dd0001 0x2c00380cc801b 0x3410f8002801f)) (q (w 0x135a00cc6af0002 0x1a2409f84330506 0x34400c8003008a 0x8144e3401d8016) (w 0x3e007800100c6 0x3c00084a5002d 0x640068003003a 0x144b58000801f)))) (q (q (q (w 0x16006800f003a 0x14353400d80fe 0xac1d18930801f 0xc29689eb01da) (w 0x1cbc00a81fd0002 0x34000800301ce 0x11400680110d5e 0x4ec00740158d4a)) (q (w 0x54005800f81a2 0x345cb86e0802b 0x3072003c0070002 0xbf4003852d1336) (w 0x18c05383a71046 0x4001800d014a 0x2cf436f40038016 0x5400880630006))) (q (q (w 0x2c0078001001a 0x2bec018803e8007 0x43748431018a 0xc06880050026) (w 0x1b5a003c0010016 0x34003801b172e 0x3440098001000a 0x3c000800b0006)) (w 0x8a000c3f10016 0x10012 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h10 h14 h15 h22 h28 h44 h52 h58 h59 h60 h62 h64 h79 h92 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u23 := (R u22 (R u21 Z1044 21) 22)
  have u17 := (R u22 (R u21 Z1045 21) 22)
  have u29 := (R u22 (R u21 Z1046 21) 22)
  have u53 := (R u22 (R u21 Z1048 21) 22)
  have u86 := (R u22 Z1076 22)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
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
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u22 Z1197 22),Z2156,Z3321⟩,⟨Z183,(R u62 Z1513 62),Z2383,Z3910⟩,⟨(R Z560 u79 79),Z1782,Z2630,Z4107⟩,⟨Z944,(R u37 Z1973 37),Z2906,Z944⟩⟩,⟨⟨(R u65 Z68 65),Z1235,(R Z2221 u123 123),Z3475⟩,⟨Z395,Z1588,Z2425,(R (R Z3963 u15 15) u79 79)⟩,⟨(R Z615 u92 92),(R Z1815 u97 97),Z2692,Z4137⟩,⟨(R Z983 u81 81),Z2023,(R u121 Z2942 121),(R Z983 u81 81)⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R Z2275 u124 124),Z3635⟩,⟨Z489,(R Z1655 u92 92),Z2484,Z4024⟩,⟨Z794,Z1867,Z2811,Z794⟩,⟨Z1031,Z2050,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),Z1031⟩⟩,⟨⟨Z160,Z1384,(R u62 Z2332 62),Z3767⟩,⟨Z516,Z1749,Z2574,Z4057⟩,⟨Z823,(R u101 Z1932 101),(R Z2853 u117 117),Z823⟩,⟨(R u85 Z1156 85),(R u57 Z2080 57),(R Z3258 u123 123),(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1202,(R Z2168 u122 122),Z3327⟩,⟨Z187,(R u78 Z1529 78),Z2390,(R (R Z3919 u15 15) u79 79)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1796,(R Z2644 u123 123),Z4115⟩,⟨(R (R Z957 u17 17) u23 23),(R u101 Z1988 101),Z2910,(R (R Z957 u17 17) u23 23)⟩⟩,⟨⟨Z87,(R (R Z1256 u17 17) u29 29),Z2253,Z3505⟩,⟨Z403,(R Z1603 u79 79),Z2439,(R (R Z3969 u15 15) u79 79)⟩,⟨(R u78 Z650 78),Z1831,(R Z2699 u124 124),Z4150⟩,⟨Z992,Z2029,Z3105,Z992⟩⟩,⟨⟨(R u65 Z129 65),(R Z1339 u122 122),(R u37 Z2284 37),Z3649⟩,⟨(R u78 Z496 78),Z1712,Z2488,Z4030⟩,⟨(R (R Z799 u14 14) u15 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z2829 u23 23) u53 53),(R (R Z799 u14 14) u15 15)⟩,⟨(R Z1039 u92 92),Z2054,Z3225,(R Z1039 u92 92)⟩⟩,⟨⟨Z164,(R (R Z1392 u92 92) u123 123),(R u62 Z2343 62),Z3823⟩,⟨Z528,Z1754,(R Z2591 u122 122),Z4067⟩,⟨(R u22 Z895 22),(R u101 Z1936 101),Z2859,(R u22 Z895 22)⟩,⟨(R u85 Z1166 85),(R u121 Z2102 121),(R Z3263 u123 123),(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1217,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3359⟩,⟨(R u78 Z291 78),Z1560,(R Z2406 u15 15),Z3928⟩,⟨Z592,Z1800,Z2676,Z4123⟩,⟨Z968,(R u101 Z1998 101),(R u57 Z2925 57),Z968⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1274 121),Z2260,Z3561⟩,⟨(R (R Z429 u10 10) u137 137),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3973 u15 15) u79 79)⟩,⟨(R u78 Z711 78),(R (R (R Z1844 u44 44) u52 52) u164 164),(R u62 (R u22 Z2768 22) 62),(R u78 Z711 78)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2042,(R u121 Z3143 121),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z149,Z1353,(R u101 Z2310 101),Z3665⟩,⟨Z500,Z1726,Z2541,Z4039⟩,⟨(R u78 Z815 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2838,(R u78 Z815 78)⟩,⟨(R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u86 86) u117 117),Z2058,(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R u85 (R (R Z1075 u69 69) u81 81) 85) u86 86) u117 117)⟩⟩,⟨⟨Z175,(R u85 Z1482 85),(R u78 Z2359 78),Z3866⟩,⟨Z541,(R Z1760 u97 97),Z2606,Z4071⟩,⟨Z899,(R u101 Z1941 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z899⟩,⟨(R u85 Z1170 85),Z2117,Z3310,(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1227,Z2205,Z3449⟩,⟨Z336,Z1580,Z2413,Z3932⟩,⟨Z606,Z1810,Z2683,Z4129⟩,⟨Z972,Z2016,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z972⟩⟩,⟨⟨(R u65 Z115 65),Z1293,(R Z2270 u124 124),Z3612⟩,⟨(R u65 Z447 65),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2475,Z4018⟩,⟨(R u78 Z720 78),Z1853,Z2791,(R u78 Z720 78)⟩,⟨Z1018,Z2046,(R u62 Z3166 62),Z1018⟩⟩,⟨⟨Z155,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u101 Z2322 101),Z3742⟩,⟨(R u78 Z504 78),Z1732,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4053⟩,⟨(R u78 Z819 78),(R u37 Z1908 37),Z2849,(R u78 Z819 78)⟩,⟨(R u22 (R u21 Z1081 21) 22),(R u57 Z2067 57),Z3246,(R u22 (R u21 Z1081 21) 22)⟩⟩,⟨⟨Z179,(R u85 Z1493 85),(R u78 Z2370 78),Z3902⟩,⟨Z548,Z1770,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4103⟩,⟨Z929,(R u37 Z1961 37),Z2887,Z929⟩,⟨(R u22 Z1193 22),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R (R Z3316 u124 124) u126 126),(R u22 Z1193 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1199,(R Z2164 u122 122),Z3322⟩,⟨Z184,(R u62 (R u22 Z1515 22) 62),Z2385,Z3911⟩,⟨(R Z564 u79 79),Z1785,Z2639,Z4110⟩,⟨Z945,(R u101 Z1985 101),Z2907,Z945⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1239 57),(R Z2222 u123 123),Z3498⟩,⟨Z400,Z1592,(R Z2430 u79 79),(R (R Z3964 u15 15) u79 79)⟩,⟨(R Z616 u92 92),(R Z1817 u97 97),(R Z2694 u124 124),Z4140⟩,⟨(R Z985 u81 81),Z2025,(R u121 Z2943 121),(R Z985 u81 81)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1336 u92 92) u122 122),Z2276,Z3641⟩,⟨(R u78 Z491 78),Z1656,Z2485,Z4025⟩,⟨Z795,Z1868,Z2812,Z795⟩,⟨(R Z1036 u92 92),Z2051,(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R Z1036 u92 92)⟩⟩,⟨⟨Z161,(R (R Z1389 u92 92) u123 123),(R u62 Z2335 62),Z3773⟩,⟨Z520,Z1750,Z2586,Z4058⟩,⟨(R Z828 u79 79),(R u101 Z1933 101),(R Z2855 u117 117),(R Z828 u79 79)⟩,⟨(R u85 Z1157 85),(R u121 Z2093 121),(R Z3259 u123 123),(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1213,(R Z2169 u122 122),Z3328⟩,⟨Z191,(R u78 Z1532 78),Z2394,Z3922⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1797,(R Z2645 u123 123),Z4116⟩,⟨(R (R Z959 u17 17) u23 23),(R u101 Z1995 101),Z2911,(R (R Z959 u17 17) u23 23)⟩⟩,⟨⟨Z88,(R u121 Z1265 121),Z2254,Z3506⟩,⟨Z404,Z1606,Z2450,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u78 Z651 78),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2753,Z4153⟩,⟨Z995,Z2030,(R u62 (R u57 Z3106 57) 62),Z995⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1340 u92 92) u122 122),(R u37 Z2287 37),Z3651⟩,⟨(R u78 Z497 78),Z1723,(R u57 Z2490 57),Z4033⟩,⟨(R (R Z800 u14 14) u15 15),(R u101 Z1889 101),(R (R Z2830 u23 23) u53 53),(R (R Z800 u14 14) u15 15)⟩,⟨(R Z1040 u92 92),Z2055,Z3226,(R Z1040 u92 92)⟩⟩,⟨⟨Z172,(R Z1393 u123 123),(R u62 Z2346 62),Z3824⟩,⟨Z532,Z1755,(R Z2592 u122 122),Z4068⟩,⟨(R u22 Z896 22),(R u101 Z1937 101),Z2862,(R u22 Z896 22)⟩,⟨(R u85 Z1167 85),(R u121 Z2106 121),Z3298,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1218,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3425⟩,⟨(R (R Z296 u69 69) u86 86),(R (R (R Z1574 u15 15) u23 23) u29 29),(R Z2408 u15 15),Z3929⟩,⟨Z595,Z1801,Z2677,Z4124⟩,⟨Z969,(R u101 Z2000 101),(R u57 Z2926 57),Z969⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1277 121),Z2262,Z3606⟩,⟨(R u65 Z434 65),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z3974 u15 15) u79 79)⟩,⟨(R u78 Z713 78),Z1845,(R u22 Z2769 22),(R u78 Z713 78)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2043,(R u121 Z3144 121),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z150,Z1355,(R u101 Z2311 101),Z3668⟩,⟨Z501,Z1727,Z2547,Z4041⟩,⟨(R u78 Z816 78),Z1905,Z2839,(R u78 Z816 78)⟩,⟨(R u22 (R u21 Z1077 21) 22),Z2062,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u22 (R u21 Z1077 21) 22)⟩⟩,⟨⟨Z176,(R u85 Z1487 85),(R u78 Z2362 78),Z3868⟩,⟨Z542,(R Z1761 u97 97),Z2610,Z4072⟩,⟨Z923,Z1958,(R (R (R Z2881 u52 52) u64 64) u184 184),Z923⟩,⟨(R u85 Z1171 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3311 u124 124) u126 126),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1228,(R Z2217 u123 123),Z3470⟩,⟨(R (R Z352 u69 69) u79 79),Z1583,Z2414,Z3933⟩,⟨(R Z612 u92 92),Z1811,Z2685,Z4132⟩,⟨Z980,Z2017,(R u121 Z2939 121),Z980⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2272 u124 124),Z3613⟩,⟨Z455,Z1642,Z2478,Z4019⟩,⟨(R u78 Z721 78),Z1862,(R (R (R Z2803 u86 86) u117 117) u126 126),(R u78 Z721 78)⟩,⟨Z1022,Z2047,(R u62 Z3168 62),Z1022⟩⟩,⟨⟨Z156,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2325,Z3752⟩,⟨Z505,(R Z1734 u33 33),(R (R (R Z2563 u52 52) u58 58) u178 178),Z4054⟩,⟨Z820,(R u37 Z1910 37),Z2850,Z820⟩,⟨(R u22 (R u21 Z1083 21) 22),(R u57 Z2070 57),Z3247,(R u22 (R u21 Z1083 21) 22)⟩⟩,⟨⟨Z180,Z1496,(R u78 Z2373 78),Z3903⟩,⟨Z554,Z1771,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4104⟩,⟨(R (R Z930 u81 81) u86 86),(R u37 Z1969 37),Z2888,(R (R Z930 u81 81) u86 86)⟩,⟨(R u22 Z1194 22),Z2144,Z3317,(R u22 Z1194 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1200,(R Z2166 u122 122),Z3323⟩,⟨Z185,(R u62 (R u22 Z1518 22) 62),Z2387,Z3914⟩,⟨Z565,(R Z1787 u33 33),(R Z2641 u123 123),Z4113⟩,⟨Z946,(R u101 Z1986 101),Z2908,Z946⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1245 57),Z2250,Z3500⟩,⟨Z401,Z1597,Z2435,(R (R Z3965 u15 15) u79 79)⟩,⟨(R Z617 u92 92),Z1818,(R Z2697 u124 124),Z4144⟩,⟨(R Z988 u81 81),Z2026,(R u121 Z2944 121),(R Z988 u81 81)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1337 u92 92) u122 122),(R u37 Z2278 37),Z3644⟩,⟨(R u78 Z492 78),(R Z1657 u92 92),Z2486,Z4026⟩,⟨Z796,Z1869,Z2814,Z796⟩,⟨(R Z1037 u92 92),Z2052,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R Z1037 u92 92)⟩⟩,⟨⟨Z162,(R (R Z1390 u92 92) u123 123),Z2340,Z3774⟩,⟨Z521,Z1752,(R Z2588 u122 122),Z4061⟩,⟨Z883,(R u101 Z1934 101),(R Z2856 u117 117),Z883⟩,⟨(R u85 Z1158 85),(R u121 Z2096 121),(R Z3260 u123 123),(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1215,Z2170,Z3351⟩,⟨(R u78 Z284 78),(R u78 Z1538 78),Z2399,Z3924⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1798,(R Z2646 u123 123),Z4117⟩,⟨(R (R Z962 u17 17) u23 23),(R u101 Z1996 101),(R u57 Z2923 57),(R (R Z962 u17 17) u23 23)⟩⟩,⟨⟨(R u1 Z90 1),(R u121 Z1268 121),Z2256,Z3557⟩,⟨Z405,Z1609,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z3971 u15 15) u79 79)⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u62 Z2764 62),Z4164⟩,⟨Z1001,Z2031,(R u62 (R u57 Z3111 57) 62),Z1001⟩⟩,⟨⟨Z139,Z1341,(R u101 Z2304 101),Z3661⟩,⟨(R u78 Z498 78),Z1724,(R (R (R Z2511 u17 17) u33 33) u53 53),Z4034⟩,⟨(R (R Z801 u14 14) u15 15),(R u101 Z1891 101),(R (R Z2832 u23 23) u53 53),(R (R Z801 u14 14) u15 15)⟩,⟨(R Z1041 u92 92),Z2056,Z3227,(R Z1041 u92 92)⟩⟩,⟨⟨Z173,(R u85 Z1475 85),(R Z2351 u14 14),Z3825⟩,⟨(R Z533 u15 15),Z1757,(R Z2593 u122 122),Z4069⟩,⟨Z897,(R u101 Z1938 101),Z2863,Z897⟩,⟨(R u85 Z1168 85),(R u121 Z2109 121),Z3299,(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1225,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3427⟩,⟨Z332,(R (R (R Z1577 u15 15) u23 23) u29 29),Z2409,Z3930⟩,⟨Z596,Z1808,Z2679,Z4125⟩,⟨Z970,Z2009,(R u57 Z2927 57),Z970⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1280 121),Z2264,Z3608⟩,⟨(R u65 Z441 65),(R (R Z1630 u64 64) u160 160),Z2462,(R (R Z3977 u15 15) u79 79)⟩,⟨(R u78 Z718 78),Z1846,(R u62 Z2770 62),(R u78 Z718 78)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2044,(R u121 Z3150 121),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z151,Z1358,(R u101 Z2313 101),Z3670⟩,⟨(R u78 Z502 78),Z1729,Z2551,Z4049⟩,⟨(R u78 Z817 78),(R u37 Z1906 37),Z2840,(R u78 Z817 78)⟩,⟨(R u22 (R u21 Z1078 21) 22),Z2063,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u22 (R u21 Z1078 21) 22)⟩⟩,⟨⟨Z177,(R u85 Z1488 85),Z2366,Z3895⟩,⟨Z546,(R Z1763 u97 97),Z2613,Z4075⟩,⟨Z924,(R u37 Z1959 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z924⟩,⟨Z1180,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R Z3312 u124 124) u126 126),Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1230 u86 86),(R Z2219 u123 123),Z3471⟩,⟨Z373,Z1584,Z2416,Z3936⟩,⟨Z613,(R Z1813 u97 97),Z2686,Z4133⟩,⟨Z981,Z2019,(R u121 Z2940 121),Z981⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R Z2273 u124 124),Z3632⟩,⟨(R u78 Z486 78),(R Z1653 u92 92),Z2482,Z4022⟩,⟨(R u78 Z723 78),Z1865,(R (R (R Z2804 u86 86) u117 117) u126 126),(R u78 Z723 78)⟩,⟨Z1027,Z2048,(R u62 Z3178 62),Z1027⟩⟩,⟨⟨Z158,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2329,Z3756⟩,⟨Z512,(R Z1735 u33 33),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4055⟩,⟨Z821,(R u37 Z1911 37),Z2851,Z821⟩,⟨(R u22 (R u21 Z1084 21) 22),(R u57 Z2074 57),Z3252,(R u22 (R u21 Z1084 21) 22)⟩⟩,⟨⟨Z181,Z1500,(R Z2376 u126 126),Z3906⟩,⟨Z558,Z1773,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4105⟩,⟨(R (R Z932 u81 81) u86 86),(R u37 Z1970 37),Z2901,(R (R Z932 u81 81) u86 86)⟩,⟨(R u22 Z1195 22),Z2147,Z3318,(R u22 Z1195 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1201,(R Z2167 u122 122),Z3325⟩,⟨Z186,Z1527,Z2388,Z3917⟩,⟨Z570,(R Z1788 u33 33),(R Z2642 u123 123),Z4114⟩,⟨Z956,(R u101 Z1987 101),Z2909,Z956⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1251 57),Z2251,Z3501⟩,⟨Z402,(R Z1600 u79 79),Z2437,(R (R Z3966 u15 15) u79 79)⟩,⟨(R (R (R (R Z642 u5 5) u14 14) u15 15) u29 29),Z1822,(R Z2698 u124 124),Z4147⟩,⟨Z989,Z2028,(R (R (R u121 Z2945 121) u122 122) u123 123),Z989⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1338 u92 92) u122 122),(R u37 Z2281 37),Z3645⟩,⟨Z495,(R Z1658 u92 92),Z2487,Z4027⟩,⟨Z797,Z1870,Z2823,Z797⟩,⟨Z1038,Z2053,Z3211,Z1038⟩⟩,⟨⟨Z163,(R (R Z1391 u92 92) u123 123),(R u62 Z2341 62),Z3820⟩,⟨Z522,Z1753,(R Z2589 u122 122),Z4064⟩,⟨(R u22 Z894 22),(R u101 Z1935 101),(R Z2858 u117 117),(R u22 Z894 22)⟩,⟨(R u85 Z1159 85),(R u121 Z2100 121),(R Z3262 u123 123),(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1216,Z2188,Z3352⟩,⟨(R u78 Z288 78),Z1553,(R Z2404 u15 15),Z3925⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1799,Z2674,Z4120⟩,⟨Z967,(R u101 Z1997 101),(R u57 Z2924 57),Z967⟩⟩,⟨⟨(R u1 Z91 1),(R u121 Z1271 121),Z2258,Z3560⟩,⟨(R u1 Z420 1),Z1620,(R (R (R Z2458 u44 44) u64 64) u176 176),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u78 Z707 78),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u62 Z2767 62),(R u78 Z707 78)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2034,(R u57 Z3117 57),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z141,Z1352,(R u101 Z2307 101),Z3663⟩,⟨Z499,Z1725,(R u121 Z2516 121),Z4035⟩,⟨(R u78 Z814 78),(R u101 Z1895 101),Z2837,(R u78 Z814 78)⟩,⟨(R u85 Z1066 85),Z2057,Z3231,(R u85 Z1066 85)⟩⟩,⟨⟨Z174,(R u85 Z1481 85),Z2356,Z3854⟩,⟨(R Z538 u15 15),Z1758,Z2594,Z4070⟩,⟨Z898,(R u101 Z1939 101),Z2875,Z898⟩,⟨(R u85 Z1169 85),(R Z2112 u97 97),Z3300,(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1226,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3430⟩,⟨Z333,(R (R (R Z1579 u15 15) u23 23) u29 29),Z2411,Z3931⟩,⟨Z600,Z1809,Z2680,Z4126⟩,⟨Z971,Z2011,(R u57 Z2928 57),Z971⟩⟩,⟨⟨(R u1 Z104 1),Z1288,Z2267,Z3611⟩,⟨(R u65 Z443 65),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2473,(R (R Z3980 u15 15) u79 79)⟩,⟨(R u78 Z719 78),Z1849,(R u62 (R u22 Z2771 22) 62),(R u78 Z719 78)⟩,⟨Z1016,Z2045,(R (R Z3155 u117 117) u126 126),Z1016⟩⟩,⟨⟨Z154,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u101 Z2317 101),Z3690⟩,⟨(R u78 Z503 78),Z1730,Z2560,Z4050⟩,⟨(R u78 Z818 78),(R u37 Z1907 37),Z2841,(R u78 Z818 78)⟩,⟨(R u22 (R u21 Z1080 21) 22),Z2064,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u22 (R u21 Z1080 21) 22)⟩⟩,⟨⟨Z178,(R u85 Z1490 85),(R u78 Z2368 78),(R (R Z3897 u15 15) u79 79)⟩,⟨Z547,Z1765,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4078⟩,⟨Z925,(R u37 Z1960 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z925⟩,⟨Z1182,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R Z3313 u124 124) u126 126),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z1231 u86 86),(R Z2220 u123 123),Z3473⟩,⟨(R Z377 u136 136),Z1586,Z2420,Z3939⟩,⟨(R Z614 u92 92),(R Z1814 u97 97),Z2689,Z4134⟩,⟨Z982,Z2022,(R u121 Z2941 121),Z982⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R Z2274 u124 124),Z3633⟩,⟨Z488,(R Z1654 u92 92),Z2483,Z4023⟩,⟨Z777,Z1866,Z2806,Z777⟩,⟨Z1028,Z2049,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z1028⟩⟩,⟨⟨Z159,Z1381,Z2330,Z3765⟩,⟨Z515,(R Z1737 u33 33),(R (R (R Z2567 u52 52) u58 58) u178 178),Z4056⟩,⟨Z822,(R u37 Z1913 37),Z2852,Z822⟩,⟨(R u22 (R u21 Z1085 21) 22),(R u57 Z2076 57),Z3257,(R u22 (R u21 Z1085 21) 22)⟩⟩,⟨⟨Z182,(R u22 Z1511 22),Z2382,Z3909⟩,⟨(R Z559 u79 79),Z1774,Z2627,Z4106⟩,⟨Z936,(R u37 Z1972 37),Z2902,Z936⟩,⟨(R u22 Z1196 22),Z2150,Z3319,(R u22 Z1196 22)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
