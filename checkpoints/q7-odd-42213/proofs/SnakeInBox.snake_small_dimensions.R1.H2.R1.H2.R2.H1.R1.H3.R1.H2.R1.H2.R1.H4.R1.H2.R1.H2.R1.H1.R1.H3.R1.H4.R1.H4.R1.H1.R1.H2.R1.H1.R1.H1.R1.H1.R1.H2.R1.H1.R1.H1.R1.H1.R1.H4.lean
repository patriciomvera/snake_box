import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138554572243056) (lf 57349) (lf 57349)) (lf 16040583343) (lf 62128917192783) (lf 2056315)) (node (lf 110512261243017) (lf 1499191) (lf 123159665344712) (lf 3211553)) (node (lf 1270064576834265106) (lf 69823216705591) (lf 15504023779) (lf 3211631)) (node (lf 127005875314855) (lf 12027736550504854511622) (lf 139104396091597) (lf 139649252048936))) (node (node (lf 13221568645) (lf 62126769446929) (lf 132506252353741) (lf 8389615677)) (node (lf 7674638256168252850316) (lf 4094124083) (lf 8389353557) (lf 3309867)) (node (lf 53328528744465) (lf 35738356260897) (lf 1044961022799544484) (lf 100065222246416)) (node (lf 792726454291169416) (lf 44535120437257) (lf 69826438291503) (lf 123157516910646))) (node (node (lf 11208302727) (lf 132504104607913) (lf 14430150867) (lf 69826371108926)) (node (lf 99516071190661) (lf 35738222026805) (lf 69825498701915) (lf 3342661)) (node (lf 55528088969221) (lf 106115489988768) (lf 1044962122311188646) (lf 116558433779736)) (node (lf 4094042157) (lf 5436448837) (lf 1974385) (lf 117661166649416))) (node (node (lf 22541666230281) (lf 12282388627) (lf 47834259308566) (lf 3318163)) (node (lf 10256777027746147745798) (lf 106115557187765) (lf 1008928926708973774) (lf 3211615)) (node (lf 1368103) (lf 125907571875973) (lf 1080992019110232232) (lf 1867876)) (node (lf 3288719399) (lf 7449731143) (lf 1085498367650955440) (lf 126458199326806)))) (node (node (node (lf 1106053) (lf 35737416622121) (lf 62128917192777) (lf 8523833435)) (node (lf 9887797121270329483268) (lf 34088551858214) (lf 123159531028632) (lf 3309861)) (node (lf 14631256219) (lf 11732696719070832541742) (lf 55531981545509) (lf 3342703)) (node (lf 127005875298439) (lf 127007083520135) (lf 139104127590573) (lf 116560312827956))) (node (node (lf 13221666949) (lf 106114751783081) (lf 132505178546321) (lf 16980590828)) (node (lf 3422740499) (lf 8254906427) (lf 8389402709) (lf 3309873)) (node (lf 106113677861009) (lf 35738289143840) (lf 61029808365639) (lf 123154966773776)) (node (lf 1044931881915957384) (lf 43985364615176) (lf 140203907735783) (lf 138550679928886))) (node (node (lf 11208417415) (lf 8855234388183685070992) (lf 14430134419) (lf 140204511707358)) (node (lf 954846693886673028) (lf 68723570860085) (lf 69825364451415) (lf 3293511)) (node (lf 10773348927599370608644) (lf 42336097181701) (lf 128108608659657) (lf 126454038577176)) (node (lf 7315234853) (lf 7315497029) (lf 62129722499121) (lf 131954818023496))) (node (node (lf 79791760533807327459983364) (lf 32988906012708) (lf 14967038103) (lf 3211529)) (node (lf 100615582834823) (lf 139101174472885) (lf 6510338129) (lf 3342687)) (node (lf 56628540153895) (lf 954875284611965060) (lf 62129722662957) (lf 2080894)) (node (lf 3154436111) (lf 4058707078566841466894) (lf 1007667) (lf 125359358771296)))) (node (node (node (lf 1089541) (lf 62125695688721) (lf 101553310987325458780586000) (lf 16980599003)) (node (lf 113809185431687) (lf 105015642841239) (lf 1007707) (lf 3227943)) (node (lf 1318945) (lf 140200686117047) (lf 55531914428452) (lf 3219847)) (node (lf 1384489) (lf 963883583378350214) (lf 1135037413527748780) (lf 126455917625396))) (node (node (lf 1543577607) (lf 132503030849681) (lf 1728595) (lf 16980476092)) (node (lf 12013707411) (lf 12685107355) (lf 1024097) (lf 3211583)) (node (lf 105563922038928) (lf 106115691421857) (lf 60480052543526) (lf 138548129792016)) (node (lf 483375) (lf 745549) (lf 140203907735727) (lf 117660629778496))) (node (node (lf 1122313) (lf 3557187603) (lf 117112149942421) (lf 1148555359906676926)) (node (lf 30238247673875) (lf 68723839311925) (lf 12913288357382577635406) (lf 3244363)) (node (lf 99517145063557) (lf 55531042086981) (lf 128108608430249) (lf 1376296)) (node (lf 15906250925) (lf 15906480325) (lf 62129655382064) (lf 123159530176596))) (node (node (lf 110510650499207) (lf 4026966052) (lf 14430150809) (lf 3211535)) (node (lf 963853893275631750) (lf 1135012671898730668) (lf 53332622835744) (lf 3309923)) (node (lf 56628540137479) (lf 56630151028807) (lf 68726792429645) (lf 109962437656616)) (node (lf 4058562945784431820814) (lf 14966972615) (lf 67076786634802) (lf 139653010145376)))) (node (node (node (lf 4630814725) (lf 62126769446957) (lf 132506252353743) (lf 16846119099)) (node (lf 113261375774854) (lf 100617260679318) (lf 1126021967331868826) (lf 3162411)) (node (lf 4362346513) (lf 864796144299327662) (lf 128108474179749) (lf 83572547584016)) (node (lf 26391030841380) (lf 1646665) (lf 62129856897071) (lf 105565330604086))) (node (node (lf 4764917767) (lf 106114751766673) (lf 6107619411) (lf 69826438225983)) (node (lf 12013756563) (lf 12550824091) (lf 1024077) (lf 3350935)) (node (lf 24741763391493) (lf 106115624304816) (lf 128108608413863) (lf 98966247473176)) (node (lf 1532079) (lf 1794253) (lf 131407143362735) (lf 131954281152576))) (node (node (lf 13745036271621) (lf 12282405043) (lf 47834326425623) (lf 3227907)) (node (lf 47832447000599) (lf 4094074925) (lf 140202833862871) (lf 3178833)) (node (lf 125906229436549) (lf 11953940561512800755716) (lf 132506789159081) (lf 1638472)) (node (lf 12684992653) (lf 5436465223) (lf 1085498367919587536) (lf 138552693194836))) (node (node (lf 92919001325701) (lf 103366241173652) (lf 15101239497) (lf 3293463)) (node (lf 2147688470) (lf 69823350956091) (lf 123709957996704) (lf 3244397)) (node (lf 100617059377319) (lf 56630687948871) (lf 13429788191944442740780) (lf 125355600674856)) (node (lf 16040468655) (lf 8781650092566125265038) (lf 1859795) (lf 139653278580836))))) (node (node (node (node (node (lf 155653) (lf 139654083887216) (lf 155653) (lf 155653)) (lf 16040452239) (lf 62127843434513) (lf 8523849851)) (node (lf 7379382255801213173892) (lf 34638307680279) (lf 123159665344664) (lf 3178789)) (node (lf 120409073868947) (lf 69823216672815) (lf 15436906723) (lf 3244399)) (node (lf 127004935774343) (lf 127007486189767) (lf 139104396091565) (lf 100067638165556))) (node (node (lf 10000375941) (lf 91880723694654925561987088) (lf 123709085556881) (lf 8389500989)) (node (lf 7674638256168252833928) (lf 8254890043) (lf 745557) (lf 3326251)) (node (lf 53330676293657) (lf 35738356162593) (lf 1062975421309026468) (lf 105562780467216)) (node (lf 1044931881915957412) (lf 43985364631620) (lf 13503521126143398363182) (lf 125356540198966))) (node (node (lf 13355786375) (lf 132503030800529) (lf 14698586323) (lf 140204578824415)) (node (lf 117110136316053) (lf 4362575931) (lf 53332690001999) (lf 3162439)) (node (lf 55528894341157) (lf 1613893) (lf 1071984270166769830) (lf 117657945423896)) (node (lf 7315267629) (lf 663629) (lf 62129856946257) (lf 123158724870216))) (node (node (lf 40133852274697) (lf 12550824083) (lf 51682885550102) (lf 3326211)) (node (lf 10256777044238822162438) (lf 139101174472891) (lf 1144037465621479638) (lf 3277151)) (node (lf 30239724216359) (lf 125908377247941) (lf 1941613) (lf 1884262)) (node (lf 4228259887) (lf 5302181903) (lf 1085497268139327664) (lf 131955757547606)))) (node (node (node (lf 1204357) (lf 62125695688745) (lf 53331750363153) (lf 8523833403)) (node (lf 112161729937549) (lf 34088551858198) (lf 1794139) (lf 3326245)) (node (lf 499739) (lf 106115691405495) (lf 59930162274341) (lf 3252619)) (node (lf 819750800968704134) (lf 127008023109831) (lf 130307497500845) (lf 117659824472116))) (node (node (lf 13221798021) (lf 132503030849705) (lf 132506252353681) (lf 139105000063164)) (node (lf 5570224147) (lf 4501284810151336230938) (lf 794709) (lf 3227955)) (node (lf 123705863905425) (lf 35738289045536) (lf 56631493189671) (lf 125353990062096)) (node (lf 1044931881915941000) (lf 114912455614661) (lf 132507192058063) (lf 139650191573046))) (node (node (lf 13355901063) (lf 1466419) (lf 1744981) (lf 140204511707326)) (node (lf 954862087250813074) (lf 8389107771) (lf 69825364418639) (lf 3342663)) (node (lf 99517413531813) (lf 55531042054213) (lf 128108608659625) (lf 131951596797976)) (node (lf 7315365933) (lf 893005) (lf 62129789829200) (lf 138551887888456))) (node (node (lf 79791760605864921497911300) (lf 4026966066) (lf 999917328870719638) (lf 3326217)) (node (lf 118209782161559) (lf 139101174472877) (lf 6510338081) (lf 3162467)) (node (lf 56627600613383) (lf 1026932878649892996) (lf 68727060930637) (lf 98967321215016)) (node (lf 7449468967) (lf 14027448519) (lf 811091) (lf 126458870415456)))) (node (node (node (lf 2483101701) (lf 35737416605737) (lf 101553901283135817486237712) (lf 16980598971)) (node (lf 113811198713999) (lf 105015642742935) (lf 6376087635) (lf 3260711)) (node (lf 2214797329) (lf 140200686117039) (lf 59380406452260) (lf 3277179)) (node (lf 26940786663461) (lf 1035941177416278150) (lf 1957999) (lf 131953475846196))) (node (node (lf 2617319431) (lf 106114751766697) (lf 5839167571) (lf 2089087)) (node (lf 14161191059) (lf 16845873339) (lf 8389304397) (lf 3277119)) (node (lf 123156108083344) (lf 106115691323553) (lf 56631426072614) (lf 139647641436176)) (node (lf 163831125229612) (lf 745551) (lf 132507191861423) (lf 123158187999296))) (node (node (lf 22541666164743) (lf 3959873587) (lf 117112082825364) (lf 3162371)) (node (lf 47830433718291) (lf 4362575917) (lf 123710025195735) (lf 3260747)) (node (lf 125906229469349) (lf 46734412128261) (lf 132506789388489) (lf 1474612)) (node (lf 12684992677) (lf 15906480269) (lf 132507192107241) (lf 125358553464916))) (node (node (lf 92919001325703) (lf 103915996995733) (lf 15101255881) (lf 3211543)) (node (lf 1253401) (lf 1135011022429913260) (lf 15101321425) (lf 3342691)) (node (lf 10846928735012546469894) (lf 56630687899719) (lf 68726792429613) (lf 116559507521576)) (node (lf 11879702695) (lf 16040714439) (lf 2056419) (lf 126459138850916)))) (node (node (node (lf 9463472261) (lf 35737416572945) (lf 123709085573265) (lf 1144052860663316666)) (node (lf 2951623176328392572936) (lf 104465886920854) (lf 6510305365) (lf 3195179)) (node (lf 6509830161) (lf 1144019871287689390) (lf 130307497435301) (lf 1179664)) (node (lf 22542538801160) (lf 44535120453701) (lf 69826572574799) (lf 109963377180726))) (node (node (lf 4765048839) (lf 132504104607917) (lf 5839151123) (lf 69827176546398)) (node (lf 7748434236364146507923) (lf 16845856923) (lf 12839492374438240485452) (lf 3178821)) (node (lf 55528357437477) (lf 106115624304800) (lf 131407143297191) (lf 100065759117336)) (node (lf 12483674284) (lf 1794255) (lf 140203773255855) (lf 138551351017536))) (node (node (lf 22541666164741) (lf 12550840499) (lf 52232641372183) (lf 3252619)) (node (lf 47832446984211) (lf 68723570810925) (lf 140202833862863) (lf 3211601)) (node (lf 810742502202318980) (lf 11953940565911115702276) (lf 1080992019110461640) (lf 1736788)) (node (lf 15906349229) (lf 6376005711) (lf 1085498367919587504) (lf 139652204838996))) (node (node (lf 110512261111941) (lf 99517749035156) (lf 15101239449) (lf 3326231)) (node (lf 1677901832) (lf 35738356211759) (lf 1859683) (lf 3309933)) (node (lf 96218610196615) (lf 56630687883271) (lf 139104396091621) (lf 126455112319016)) (node (lf 12819226791) (lf 1712209) (lf 1859763) (lf 131956831289446))))) (node (node (node (node (node (lf 155655) (lf 139654889193596) (lf 155655) (lf 155655)) (lf 8781505959783715618958) (lf 62127843418185) (lf 8389615707)) (node (lf 7379454317793767399558) (lf 30239992635415) (lf 117661972889752) (lf 3195173)) (node (lf 12483518610) (lf 11732417495893935570990) (lf 1876069) (lf 3285391)) (node (lf 127005875364007) (lf 113812943986823) (lf 132507057627309) (lf 105565196386356))) (node (node (lf 11074117765) (lf 91882494582086001678942224) (lf 132506252353737) (lf 68727664902204)) (node (lf 1204243) (lf 4228341811) (lf 1024091) (lf 3178801)) (node (lf 53330676293649) (lf 292768064666468384) (lf 1062977070777794724) (lf 109960827043856)) (node (lf 8560081976655523119240) (lf 40136872591368) (lf 13503584177088541343790) (lf 126456051843126))) (node (node (lf 10134610055) (lf 132504104607889) (lf 14295916691) (lf 140204578824383)) (node (lf 117110136283269) (lf 68723839311931) (lf 69825498701911) (lf 3211591)) (node (lf 55528894275589) (lf 46734412161093) (lf 1071983720075411622) (lf 123155503644696)) (node (lf 4094009381) (lf 7315529805) (lf 62129856946225) (lf 125357748158536))) (node (node (lf 40134926016521) (lf 837769598330101906) (lf 14430134471) (lf 3350935)) (node (lf 100615582834835) (lf 139100906021045) (lf 1144037465621446862) (lf 3293535)) (node (lf 56628003282983) (lf 125907840311429) (lf 68727060930661) (lf 1966192)) (node (lf 7449485359) (lf 7449862223) (lf 1007715) (lf 138552827412566)))) (node (node (node (lf 1204359) (lf 35737416622097) (lf 62127843385361) (lf 13946306041455445753914)) (node (lf 112161729912964) (lf 30239925518358) (lf 778331) (lf 3162407)) (node (lf 499745) (lf 140200686117051) (lf 59380406698052) (lf 3162491)) (node (lf 1035923583082487942) (lf 127007486173319) (lf 1080994217999302828) (lf 123157382692916))) (node (node (lf 7231862348606289805445) (lf 106114751783057) (lf 8855446076609906933904) (lf 16980590780)) (node (lf 369322658980085779) (lf 12819341499) (lf 8389402701) (lf 3309875)) (node (lf 123708011454617) (lf 35738154827808) (lf 61029808136231) (lf 126453501706256)) (node (lf 385069) (lf 8560226109437932765320) (lf 132507192058031) (lf 109964048269376))) (node (node (lf 13356032135) (lf 3691421747) (lf 5704925252) (lf 140204511576254)) (node (lf 954862087250813060) (lf 35738221977645) (lf 12913153249393756520526) (lf 3162443)) (node (lf 95119098552453) (lf 46734143692805) (lf 132506789404873) (lf 138548666662936)) (node (lf 11879686309) (lf 14027432133) (lf 62129789829168) (lf 139651399532616))) (node (node (lf 84122371432583) (lf 3557179428) (lf 15101255893) (lf 3178765)) (node (lf 118209782145171) (lf 139100905971885) (lf 53332689952801) (lf 3195235)) (node (lf 30239724199943) (lf 1630279) (lf 68727060930605) (lf 100066832859176)) (node (lf 4228243471) (lf 14966989007) (lf 811059) (lf 131956428636256)))) (node (node (node (lf 4630585349) (lf 62125695672361) (lf 101553901350691461298487312) (lf 17114816731)) (node (lf 113259362508934) (lf 104465887019174) (lf 8255168603) (lf 3309863)) (node (lf 4362346521) (lf 140200551866551) (lf 130307497681061) (lf 3309947)) (node (lf 22542605918217) (lf 1035945575462789254) (lf 69826572574823) (lf 138550545711156))) (node (node (lf 4764803079) (lf 97318390276241) (lf 6107603027) (lf 69827243663455)) (node (lf 10403111059) (lf 12819325083) (lf 696397) (lf 3309887)) (node (lf 1351717) (lf 106115557105825) (lf 60480052314150) (lf 1245208)) (node (lf 1433773) (lf 181425459019852) (lf 140203773452495) (lf 125357211287616))) (node (node (lf 40133852209159) (lf 3691405331) (lf 1761367) (lf 3187075)) (node (lf 30238247673863) (lf 68723839311917) (lf 140202833862875) (lf 3293515)) (node (lf 125905424130181) (lf 55531042021381) (lf 132506789388457) (lf 1490998)) (node (lf 11611185293) (lf 1062963875027648652) (lf 132507192107185) (lf 126458065109076))) (node (node (lf 110512261111943) (lf 103915996881045) (lf 15101255833) (lf 3227927)) (node (lf 18143619768329) (lf 1564735) (lf 15101321377) (lf 3178861)) (node (lf 10847144907794660253702) (lf 47833655336967) (lf 13429734148748914294828) (lf 117659019165736)) (node (lf 12819243183) (lf 16040845519) (lf 2056403) (lf 131956697071716)))) (node (node (node (lf 10000343173) (lf 62126769446953) (lf 132505178595473) (lf 2072701)) (node (lf 114909770817679) (lf 855784546461073558) (lf 8389402715) (lf 3244331)) (node (lf 6510092321) (lf 1581121) (lf 1062977070778040516) (lf 92368640737296)) (node (lf 26391030841352) (lf 40136939708425) (lf 69826572574767) (lf 116560447045686))) (node (node (lf 9597689991) (lf 132503030833297) (lf 6107586579) (lf 69827176546366)) (node (lf 99516071190675) (lf 9224227824150620029082) (lf 1826911) (lf 3227973)) (node (lf 29139809902597) (lf 869299194305052832) (lf 1071984270166999238) (lf 105563317338136)) (node (lf 1417261) (lf 14631420108) (lf 1080995317645164718) (lf 139650862661696))) (node (node (lf 40133852209157) (lf 12148170899) (lf 51682885648454) (lf 3260675)) (node (lf 47832446984199) (lf 8389107765) (lf 140202699612375) (lf 3277139)) (node (lf 1026915284316102788) (lf 125907840344261) (lf 1080992019110461608) (lf 1753174)) (node (lf 8707709976289488437388) (lf 7449747535) (lf 8892402629997261095088) (lf 123159664394326))) (node (node (lf 92919001391241) (lf 846776247694688404) (lf 14295834777) (lf 3244315)) (node (lf 17593863946248) (lf 69823350956087) (lf 6913040483) (lf 3342701)) (node (lf 127005338443943) (lf 12027664488512367419398) (lf 132507057823949) (lf 131952670539816)) (node (lf 16040452263) (lf 53331750412361) (lf 1728691) (lf 138553901154406))))) (node (node (node (node (lf 141838207991812) (lf 1450033) (lf 62128917192781) (lf 8389615675)) (node (lf 7379454317793767399556) (lf 34638307581975) (lf 123159665246360) (lf 3227941)) (node (lf 14631002258) (lf 11732696719620923932718) (lf 59930162520133) (lf 3309935)) (node (lf 127005338427527) (lf 127008023060679) (lf 139104127590605) (lf 109963242962996))) (node (node (lf 11074183301) (lf 91882494649641645491191824) (lf 123709085524113) (lf 139105067180221)) (node (lf 1812127763) (lf 4228341787) (lf 6510256205) (lf 3211569)) (node (lf 10625756967207516176400) (lf 35738289143856) (lf 1892455) (lf 117657408552976)) (node (lf 1044928033423917192) (lf 43985364631560) (lf 13503584176538181550126) (lf 131953610063926))) (node (node (lf 13355835527) (lf 8855301943827497320616) (lf 14698602707) (lf 140203773386943)) (node (lf 810731505810817156) (lf 4094124085) (lf 69825498701903) (lf 3227975)) (node (lf 10773348923201055662084) (lf 55530505183301) (lf 132506789404901) (lf 125354526933016)) (node (lf 3020201997) (lf 630853) (lf 62129856716849) (lf 126457259802696))) (node (node (lf 40134926082057) (lf 1482805) (lf 14967038151) (lf 3178761)) (node (lf 118207768879251) (lf 106115557138605) (lf 1843297) (lf 3318163)) (node (lf 30239321546759) (lf 125908377182341) (lf 62129722662989) (lf 2064508)) (node (lf 4228243495) (lf 7449731087) (lf 1007699) (lf 139652339056726)))) (node (node (node (lf 9798992004) (lf 62126769446959) (lf 62128917192721) (lf 17114833147)) (node (lf 1216014783430647814) (lf 34088551759894) (lf 745555) (lf 3211559)) (node (lf 32987496529932) (lf 106115691372719) (lf 59380406698020) (lf 3187075)) (node (lf 1035927981531652230) (lf 127008023044231) (lf 1135039063399170220) (lf 125356405981236))) (node (node (lf 1105927) (lf 132504104607919) (lf 8855446076609772716176) (lf 139105000063164)) (node (lf 10134659219) (lf 12685107379) (lf 794701) (lf 3162431)) (node (lf 123708011454609) (lf 106115691421873) (lf 60480052543558) (lf 131951059927056)) (node (lf 483373) (lf 647245) (lf 140203907735759) (lf 116561118134336))) (node (node (lf 7305658333200028598407) (lf 3959857203) (lf 14295916693) (lf 140203706269886)) (node (lf 1237015) (lf 4362575925) (lf 12913288357932669026382) (lf 3195211)) (node (lf 125905692598437) (lf 55530236715013) (lf 132506789404841) (lf 139648178307096)) (node (lf 12685025453) (lf 15906513101) (lf 62129789599792) (lf 117661971955796))) (node (node (lf 92918464454791) (lf 32988906012708) (lf 14430150857) (lf 3244301)) (node (lf 118209782145159) (lf 864795044787683500) (lf 6510223393) (lf 3228003)) (node (lf 56628540203047) (lf 47834058006599) (lf 62129722466349) (lf 105564391079976)) (node (lf 7449600047) (lf 16040730831) (lf 679987) (lf 138553498501216)))) (node (node (node (lf 4630618117) (lf 35737416605713) (lf 132505178595529) (lf 17114816699)) (node (lf 113261375783055) (lf 104465887019158) (lf 16846119067) (lf 3326247)) (node (lf 6509830169) (lf 140200551833775) (lf 130307766132901) (lf 3342715)) (node (lf 26940786647049) (lf 1035945575865442438) (lf 62129856897103) (lf 139650057355316))) (node (node (lf 2617434119) (lf 132503030833321) (lf 5704933395) (lf 69827243532351)) (node (lf 14161207443) (lf 16845889723) (lf 1024085) (lf 3326271)) (node (lf 29140078370853) (lf 869299194305052832) (lf 131407277777095) (lf 92369177608216)) (node (lf 1532077) (lf 1695949) (lf 140203773452463) (lf 126456722931776))) (node (node (lf 40134925950983) (lf 11289668611578937106450) (lf 52232641470487) (lf 3195139)) (node (lf 47830433718279) (lf 8389140541) (lf 123710025162959) (lf 3342667)) (node (lf 125906229502117) (lf 11953868503918762827780) (lf 128108474212521) (lf 1572928)) (node (lf 15906218149) (lf 1695823) (lf 132507057856721) (lf 131955623329876))) (node (node (lf 92918464454789) (lf 103366241173668) (lf 14430052505) (lf 3277079)) (node (lf 17593863946248) (lf 35738356244535) (lf 15101206689) (lf 3195245)) (node (lf 10847144912193109417990) (lf 56629748359175) (lf 13429788193594314162220) (lf 123156577386536)) (node (lf 11879702671) (lf 16040714383) (lf 2056371) (lf 138553766936676)))) (node (node (node (lf 11074084997) (lf 62125695639569) (lf 132505178579145) (lf 8389615725)) (node (lf 7674638247921714299016) (lf 4228358203) (lf 794715) (lf 3260715)) (node (lf 35736342700049) (lf 35738356260913) (lf 1062977070778040484) (lf 98965710602256)) (node (lf 26391030824968) (lf 44535120453641) (lf 69826438291535) (lf 117659958689846))) (node (node (lf 10134560903) (lf 106114751733905) (lf 12470404365078758055954) (lf 69827176415294)) (node (lf 117110136283283) (lf 1548349) (lf 53332690034775) (lf 3293509)) (node (lf 55528894308389) (lf 106115624206496) (lf 1071984270166999206) (lf 109961363914776)) (node (lf 3288703013) (lf 1679437) (lf 1144046262788145326) (lf 116561655005256))) (node (node (lf 40134925950981) (lf 12550856883) (lf 51682885648406) (lf 3293443)) (node (lf 10256632912558071889926) (lf 8389107757) (lf 140202699579599) (lf 3342685)) (node (lf 1026919682631049348) (lf 125908377215173) (lf 1049465172316979368) (lf 1835104)) (node (lf 1433647) (lf 6375989319) (lf 1085498367919390896) (lf 125358687682646))) (node (node (lf 110512261177481) (lf 103366241058964) (lf 15101141145) (lf 3277083)) (node (lf 2147688456) (lf 69823350956079) (lf 194620404039779) (lf 3162479)) (node (lf 100616656707719) (lf 12027736546106405347334) (lf 132507057823917) (lf 138549740404776)) (node (lf 12819226767) (lf 62127843434569) (lf 137454121795762) (lf 139653412798566))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1172403c37308b9 0xa5a404c3790986 0x180c31f480b84b2 0x203e219845e901b) (w 0xc3618683130375 0x9aa408c5e70c7d 0xdcc2314813849a 0xc0c0b18288902b)) (q (w 0x1a0c34e81470366 0x194c32c86550cb6 0x17ec29f4817800e 0x206e06c80f89033) (w 0x163240ec5950c79 0xf4413e81530296 0x27a40fc5fd08a2 0x2361de808d0122))) (q (q (w 0x117a048c5e90515 0x93414548218bde 0x209630786289047 0x17bc413c2cf04d5) (w 0x1a4e38286929053 0x1e4c3ca857b0f1d 0x20b627e852e9057 0x20be3c3847d0f11)) (q (w 0x2092418c60f0c59 0x1ee43da88338af6 0x1de241ac7bb0f7a 0x1df43c0877f1066) (w 0x20e638886ce906f 0x404783b50ce2 0x19c6096875e811f 0x1d3c41dc2e91061)))) (q (q (q (w 0x18b241ec73d0e9a 0x1efa41fc60f05da 0x1f72420c47f08f6 0x1f02421c7c308ee) (w 0x210e421847508fe 0xc44422c5a90c95 0x1d9c3b487650c1e 0x1ed2423c7550ec6)) (q (w 0x21263b787ad0aae 0x212e3d6847d0f5d 0x18ea426c3870a81 0x934136484f8c06) (w 0x214e2f3863a90a3 0x1314278485588ba 0x1eb423f87b290af 0x1d6423f875e90b3))) (q (q (w 0x2176301863c90b7 0x1e7242fc60f0c55 0x18fa430c79b08fa 0x52c0dd486385fa) (w 0x219e11981ba90cb 0xa22434c01310a1 0xd020f4c1ed03d2 0x158c31741ed8482)) (q (w 0x93c31d830890d7 0x15ec318486d8bd2 0x1986330867890df 0x19e63cb80c30fb5) (w 0x1b52438c6010c7d 0x6cc1da86a10dce 0x21d60bf829890e7 0x21de05f825d04f1))))) (q (q (q (q (w 0xf8e1f183e710a9 0xa5a1f3c2410671 0xba4316487985ea 0x6cc33286a290f7) (w 0x21f60bf829a8d47 0x144243fc4330899 0x184c0dd48818bda 0x19d638586749107)) (q (w 0x6ea33dc6650cf5 0xbf41954885839a 0x22260bc829a910f 0x18c218ac3150375) (w 0x182431f488b8ac6 0x223e2bd85d8911b 0x1262448c5fd0531 0x17bc22648938c22))) (q (q (w 0x1a8635081b2912b 0x14ba44bc5950c81 0x178a44cc4fd0b2a 0x117a44dc583046e) (w 0x394007489d9022 0x9040d4489f81d2 0x227c3d548a18ab2 0x229609f82709147)) (q (w 0x229e10381110659 0x1482454c2fd0511 0x18642ff48ab86be 0xed441c87008c33) (w 0x218a457c5a3115b 0x22ce45488b18bd2 0x1c6245ac60f0c91 0x1c2c32c48b780ca)))) (q (q (q (w 0x22ee003869d1173 0x147429081d70b1d 0xb9417681ba917b 0x1c45c86d0917f) (w 0x93413448b9876a 0x230e38586d09183 0x1172462c5e50a1d 0x184c2ff48c7898a)) (q (w 0x934144426384c6 0x232e09f85109193 0x2ea331c6650cc5 0x17ac286466584ba) (w 0x233e0e981ba919b 0x21c2468c25f0bfd 0x97c0dd487185ea 0x2356219845c91a7))) (q (q (w 0x17fa46bc2fd1191 0xd2c3d648d98c22 0x7442ec48db8f6a 0x17642c888dd8bc2) (w 0x238630b81ba91bf 0x1892471c0d908c5 0x81c19648e58ada 0x23a62e2862491cf)) (q (w 0x1a475c40f09e1 0xce232cc65b0cb2 0xcf232dc1fb03e6 0x1642476c1fb03e6) (w 0x16462ed85e1079e 0x1862477c3fb0bc1 0x19c1d24619888e 0x23ce351870891e3)))))) (q (q (q (q (q (w 0x1e6a47ac0cf01f1 0xa5a47bc7a30696 0x9da47cc18511a6 0xadc2ff48fb84b2) (w 0x6140dd88f904be 0x23fe0be81ba91fb 0x9aa45dc8bb0365 0x1a740d949018bd2)) (q (w 0x240e2f682888d3b 0xed2482c5e50a19 0xb840dd46d18da2 0x24260e98278920f) (w 0x1c72485c0b904c9 0x147a38ec06700c6 0x17a431f490d8b12 0x19543298006921f))) (q (q (w 0x195606784628ca7 0xaf2488c0d501f9 0x183c325491384be 0x245e02e80fe922b) (w 0xa3248cc24d0519 0x148248dc4610bde 0x17bc230491d86ce 0x248609f819a923f)) (q (w 0x248e3ac80670ea1 0x1e02490c0671241 0x17fa492c775098a 0x1dba493c44504c2) (w 0x9aa494c7990302 0xae42ff492b85ba 0xb6c31242bb8576 0x20e4370492d8ada)))) (q (q (q (w 0x13462688839876a 0x241a497c0cf08c1 0x167431d490785ce 0x24ce2b185cc9263) (w 0x24d616b81150659 0x9b449bc5ed0a1d 0x17841e785da9273 0x24f6033819c9277)) (q (w 0x24fe23085eb0a5d 0xcfc19d822d120d 0xd0411c830c9283 0x73413b49438676) (w 0x25160e8862b0bee 0x18ea4a3c40d074d 0xc3c0dd49498b2a 0x24078494b8616))) (q (q (w 0x16dc0dd494d8016 0x25462ca85ce929f 0x254e18884d90c99 0x255603380610e49) (w 0x14c24abc8db0899 0x57413b495989fa 0xa624adc1b704b6 0x16fa4aec04b009a)) (q (w 0x1684439495f87e6 0x17ac29949618b3e 0x2596280853e92c7 0x14ba4b3c22f067d) (w 0x159431249698bca 0x164c1b6854492d7 0x25be20683a892db 0x6ea4b8c1f3067d))))) (q (q (q (q (w 0xd04185830f0476 0xdb42a049738676 0xdcc299497582c2 0x258c230497789fa) (w 0x25ee18581ba92f3 0x11724bec3110529 0x18aa4bfc37312c6 0xdcc23049818af6)) (q (w 0x22160fa88849307 0x22124c2c0430a81 0xd0413c827f04b6 0x26262ca884e930f) (w 0x17824c5c5fb04ed 0x1a4c6c553084a 0x151c2a046638cc6 0x744291498f8a02))) (q (q (w 0x264e03283a89323 0x17424cac22f120d 0x25c414a4997881a 0x62414c4971861e) (w 0x266e18789069333 0xc6a4cec341067e 0xc5c18a431b855a 0x267e0dc82f0862b)) (q (w 0xa524d0c15904f5 0xc5c32589a383fa 0x7ec14c49a58c1e 0x6ec4d3c2591016) (w 0xdb422e49a98c26 0x269c18d49ab809e 0x242413d49ad9016 0x58417a829a9213)))) (q (q (q (w 0x26c62ca85cc935f 0x202a4d9c1f30535 0x13f429949b5862a 0x26e6300862a936f) (w 0x26b612c89ad04f1 0x26ee38c821f0e95 0x22fa4dec3111015 0x192a4dfc259134a)) (q (w 0x87c39249c191c2 0x12414a49c38f92 0x271e2068718938b 0x272617582e30375) (w 0xbce0da81b905e5 0x272e4e481f91229 0x14f24e6c5f70c95 0x26cc19f49cf8a02))) (q (q (w 0xb5c3d449b3861e 0x19342d888e093a3 0xb5c3fe49d38c9e 0xed446186bc93ab) (w 0x26544b948c386b2 0x8ec1a04995933a 0x17cc291499d85ce 0x261c19d49d78c52)) (q (w 0xd2c3fb498785d2 0xae448549d98f96 0x242e17689448573 0x21b21f1c4cb07c5) (w 0x197c003486d849a 0x195e32b80068cbf 0x6ca003c65d000d 0x1a6c0d9465d8d32))))))) (q (q (q (q (q (q (w 0x6ce34f81b28d33 0x95a34dc6ab04ad 0x1b341da42578d5a 0x1aae36783b48d3f) (w 0xed2356c6d30769 0x1b5c1da46cd8daa 0x10fe36e843e876b 0x13fa367c6ef09fd)) (q (w 0x1bb427f46d38de6 0x1b5e37884fe8dab 0x183227fc6eb09fd 0x1c5c30646dd8e26) (w 0x1bb638a860c8dd7 0x1aba306c70d0c19 0x1c3c34646af8e1e 0x1b0e38786c28d1b))) (q (q (w 0x1972377c70f0dfd 0x1c3c34f465d8e1e 0x13fe38784fe8d3f 0x1a12306c70f0c19) (w 0x1c4437b46858e22 0x195e38886568de3 0x1aaa34cc7110d31 0x1c4436a46ab8e22)) (q (w 0x1a1e38586868dab 0x1af2348c70b0d21 0x1c2c36346bd8e16 0x1a6e385869a8d8f) (w 0x1a367c70b0d9d 0x1c140d940078e0a 0x1ab638286ac8367 0x1b2235fc6e70d7d)))) (q (q (q (w 0x1b9c37246c98dce 0x197e373865e8dcb 0x1ada366c6e70d99 0x1ae434546b78d72) (w 0x1a5e35c86968d17 0xa6a335c6b90cd5 0xcbc4e546b991f2 0x236004808c865f)) (q (w 0x24e2373c5ed04d9 0x136c1de46f3827e 0x94412788ba8def 0x9c4135813d0dff) (w 0x1c2e167832c8e0b 0xbba386c1810a81 0x18a42f18613046e 0x1c3e2aa857b0c62))) (q (q (w 0x1c462be84210bb1 0x18b237bc4d50ded 0x1c562c6871383b6 0x185c48482f104f1) (w 0xc5414b42f18bee 0x70c1e488728e2f 0x1e4247cc50f0a22 0xc6249cc78706e6)) (q (w 0x183c45a864d0402 0x10ec1ba86588633 0xcaa4a2c45f08c6 0x54413d49cb8442) (w 0x3a4eec25913b7 0x1c5431449df82fe 0x278609f82688e2b 0x27241978313067d))))) (q (q (q (q (w 0x8b411c897a865f 0xcfa4bdc3410676 0x272411689e3861e 0xd0c22949e592f6) (w 0xcbe197833a93cf 0x25ac4f4c5e913c1 0x27b6013827693d7 0x6ec4adc95b04b6)) (q (w 0xd0419d890b03ea 0x10d445c49ef930e 0x10241d449f1886e 0x225644a826a93e7) (w 0x18c431681d11105 0x5940b588ba9107 0x27de307864c93eb 0x5724f7c2e913dd))) (q (q (w 0x9dc13c802703ae 0x27e6318862d0bee 0x256e12d895b04f1 0x8e611c822d0375) (w 0xcda4fdc0d10cb1 0x130444649fd85ea 0x100420383b493ff 0x172a501c6631403)) (q (w 0x5a44ac4a058ace 0x1c33b80e2940f 0x21ae43585d09413 0x282e34c86b10611) (w 0x15e2506c21d0659 0x3e2507c6cd0df6 0x9541454a1181a2 0x17c250ac0d11427)))) (q (q (q (w 0x44419d4a178a0e 0x286e0bb81989433 0x28763aa83110ed1 0x18b250fc5ef0515) (w 0xb4c1964a218c26 0x2896015836a9447 0x2892513c0c5001d 0x5a42994a2587a2)) (q (w 0x28ae2f482889453 0x28b614781670cc5 0x28be033834b0751 0x172a518c1670519) (w 0x182c1824a338ac6 0x20c43b44a358d6e 0x28e6255875a946f 0x3fa4fdc0d513f5))) (q (q (w 0x11bc3e64a3b80ce 0x28fe2378758947b 0x45c51c875d1476 0x290e2b2850c9483) (w 0x6ce18381b30d65 0x197c34446b3853e 0x78c0f2863c948b 0x78c0f28640948f)) (q (w 0x292e35586da9493 0x104a526c5830619 0x18407f44139496 0x29461a58758949f) (w 0x294e34f86f50aed 0x78c0f08a2b148d 0x295632e86a49457 0x70c2bb4a57844e)))))) (q (q (q (q (q (w 0x296e33186c094b3 0x96413c4a5d86ae 0x1d8c2d488b494bf 0x16c07f4a618eca) (w 0x64449180fe94c7 0x299620587ac9247 0x3a533c5ed0a65 0xa3a534c0ef01da)) (q (w 0xa22535c1e303c2 0xe42994a6d83c6 0x7940f0895894df 0x29ce27e850e94e3) (w 0x297a53ac3e50a5d 0xdc5374a7785d2 0x29e62d485e094df 0x1b4253dc4fd0a19))) (q (q (w 0xba447d4a7d87fa 0x2a06188833894ff 0x2a0e1e383cb0a25 0x18b2542c3050c79) (w 0x2a2613e8a878bee 0x12bc4394a8b85d2 0x296435186fc951b 0x2a3e305863e94b3)) (q (w 0xf2c2864a9185f2 0x2a562d4864e9527 0x29ba54bc3870a79 0x11042294a9989fa) (w 0x2a7621483ac9537 0xe9a54fc2c30651 0xf7431d4aa180ce 0x1892551c4c709e2)))) (q (q (q (w 0xca2552c5730382 0x24143124aa785f2 0x2aa6015800e920b 0x23162b988c51549) (w 0x197a552c1850539 0x16c0cf4aab80b6 0x6541464aad8282 0x2ac62d48542955f)) (q (w 0x18fa559c22f0375 0x1342354ab585ea 0x2ae609a8512956f 0x22d255dc60b0c79) (w 0x160c42f4abd8b5e 0x8c40dd4abf85da 0x33c0b0829c9583 0x1b3437d85749587))) (q (q (w 0x2b1e38485a2958b 0x1a82553c2c5154d 0xcaa564c2090426 0x61429f4acb85fe) (w 0xc3c19c4acd8b5a 0x2b462f98650959f 0x18ba569c3150c99 0x22c41454ad58c26)) (q (w 0x274e18689d29163 0x8ec117830d1381 0x2b5e1a783a49383 0x14ca56cc2530515) (w 0x5a427e8a0707c2 0x2b761a183a495b7 0x2b7e26384c10d99 0x2b8626384c10da1))))) (q (q (q (q (w 0x2aca571c5930c81 0x102c278423b8476 0x33c1b6846a9567 0x11ac2fc854095cb) (w 0x2ba61e0850c95cf 0x289a575c2d50659 0xbf44584a27817e 0x27b64f682789163)) (q (w 0x209246fc5af11bd 0x15c42864aed8b02 0xf441b54aef868e 0xdf601d837c95e3) (w 0xa22579c0510349 0xa3257ac2fb02de 0x1a7432f89fb02e2 0xf642974af78d42))) (q (q (w 0x1c042d24af987ba 0x2bf610b832c95f7 0x189257fc1790529 0x1bd42ba4b0185a2) (w 0x19dc06f4b038cba 0x4845594b05800e 0x2c1e06e81749567 0xa6a584c2fd0651)) (q (w 0xfc41cb4b0b819e 0x2c3e2bd8628961b 0xcba588c1d10491 0x2c44318432f8622) (w 0x8ec4f14b118682 0x2c4e4b982e31392 0x144a4e0c5a91381 0xd2c1d24b158696)))) (q (q (q (w 0x261258cc373162f 0x175442f49858082 0x24542d889c90672 0x2c6e20484f08bab) (w 0x2c762cb83710a5d 0x267458fc30d0675 0x2c8e0b789589643 0x1466015851902b9)) (q (w 0xd62592c0cf101d 0xdfa593c6530d76 0x55c28f4b2987c2 0x140428f4b2b8afe) (w 0x268e10089a2965b 0x6142db89cd12f9 0x636024818c939b 0x198a597c59b0c75))) (q (q (w 0x2514598c0d301ae 0xce2599c6d1076a 0xf8c1f44b3583a2 0xfa62cd836f07c7) (w 0x193c32689a311c1 0x20ec3bf4b37862a 0x2cee031896e9673 0x2cf647d830b1109)) (q (w 0x27924a3c063128d 0x36423049e5825e 0x2d0608b80f8967f 0x18f25a1c12301f1) (w 0x10ac27c48e991d2 0xe0e1c1853c968b 0xef2324c5a90c91 0x136c3274b478832)))))))) (q (q (q (q (q (q (q (w 0x209a5a5c5af1693 0x75c0ad4b4d849a 0x2d4628d8452969f 0x162430782eb0c55) (w 0x2d56301886296a7 0x3f25abc57b0a3d 0x4844754b5980c6 0x2d760b0828e96b7)) (q (w 0xca25afc5f50c59 0x2d8e16b8b61822a 0x178a5b2c59510b9 0x112405d4b678482) (w 0x39e07380bd04ba 0x148256ac57b15a9 0x134c4494b698a02 0x2dae17e83269127))) (q (q (w 0x126626a86150931 0xb544724b6d8886 0x2dc617e828a96df 0x76c2c74b73849a) (w 0x2dde10e85ce96eb 0x176a5bcc2d104d1 0x4741944b7b8b66 0x254e307895296fb)) (q (w 0x17e42908b4f0a39 0x2dfe1678328969f 0xa6a5c0c1eb0b49 0x60414c4b838622) (w 0x2e1e1038326970b 0x9ea59acb3510bd 0x2f413d4b8984b2 0x136c55e4b8b82a6)))) (q (q (q (w 0x7560ea815a957b 0xca25c6c1531711 0x106446f4b8f85a2 0x208414648df876e) (w 0x2f4060800e9723 0x2e560fc85be9727 0x2e5e0a9825b04ed 0x6a2433c22910cd)) (q (w 0xed25ccc17d0456 0x21ca5cdc3cb091a 0x56a5cec3010606 0x7ac0b94b9f8056) (w 0x1c325d0c52f0a66 0x48c39a4ba38a02 0x111405f8664974b 0x4fc16885788ccb))) (q (q (w 0x224e2238892974f 0xa2a5d4c3151229 0x6ea5d5c0d91042 0x18b431481db055a) (w 0x9400d81a0975b 0x1bfe37f826a8037 0x93412880191609 0x148a5d7c26b04e2)) (q (w 0x152c5d14bb18b16 0x37451881469747 0x1a8434e865f0d0e 0x80c1fb85bc9767) (w 0xa3401d8460976b 0xf641bf4bb781ba 0xbf4262889c9773 0x276e06289da913b))))) (q (q (q (q (w 0x277243ac0ef10e9 0x45407c4bbb8182 0x2efe02881aa977b 0x2f060bf80b501e1) (w 0x1c0a4b2c18512c9 0x214c22f4bc38d8e 0x2f162d4891490a7 0x158c5e3c2bf0c5d)) (q (w 0x103c09285d1065a 0x140454b42218442 0x164c25e864e952f 0x2f2e1e883689793) (w 0x11aa5e6c2e70619 0x44c07f4bcf819e 0x241c186896697a3 0x16924b3cb21133a))) (q (q (w 0xfcc1c8499d915a 0x164c2e54b218a7e 0x2f561af845297a7 0xa52386cb210e19) (w 0xafc4454b2184be 0x2f662d889c897af 0x231a5edc6090be1 0x2f7655183d90bce)) (q (w 0x12f45efc3fb09e1 0x2f8e091832c97c3 0x178a015c02b06d1 0x2e625f2c5810842) (w 0x183c1784b998a9e 0x2e9e0e28ba685e3 0xfa2462c1bf1189 0x2404343e98996)))) (q (q (q (w 0xedc2164085810a 0x2c0664087885e 0xeec27240cb8196 0x9745c540cd89c6) (w 0x10be18b89cc885b 0x21421f4c3ff07d1 0x52c53f44e3827e 0x126c25383b489cb)) (q (w 0x273627e88ca894f 0x18c454485f516a1 0x22dc39f4b518c5a 0xf4c2c648b792aa) (w 0x163636985f087a7 0x66a4aac14504d9 0xa325c5c16b00a6 0xf443184be782d2))) (q (q (w 0x23be2c988ee97d3 0x2fae21d80d308c1 0xa841444bed86e6 0x240c2984bef853e) (w 0x3a481c1e503c6 0xdcc2974bf180e6 0x3ea5fac4fd17e7 0x183c2ff4bf781b2)) (q (w 0x160c176863097f3 0x2ff6019817297f7 0x69a5ffc0d308bd 0x22e2600c07302fe) (w 0x11740698c0386f2 0x1b842674c05901e 0x159c2864c078d56 0xa32604c5eb068e)))))) (q (q (q (q (q (w 0x169a605c0db04aa 0x6fc0a44c0d83d6 0x304606c8b90981f 0x1da2609c36b08a5) (w 0x13143b44c15901a 0x1d9a60cc75d182f 0x12c43b34c15982a 0x1d9260ec2e91837)) (q (w 0x21ec60a4c1f9636 0xce417a830d1832 0x9e412d85f710ce 0x30c60e827f0296) (w 0x1c6a60ac75f08e2 0x253c2a24c1d8236 0x103c20587c8929f 0x308e26c846a9843))) (q (q (w 0x30960f081eb0b9d 0x283a597c5e7165d 0x309e2e585cf0386 0x2bf221fc493087d) (w 0x132431d4afd823e 0x24431e4c298c12 0x30ae365837e8123 0x30b626484cb10e5)) (q (w 0x18a2617c24f04d5 0x17e42294c318b12 0x30ce1e184f08bf3 0x30d632f869502e9) (w 0x5ca54bc549152d 0x21ca61bc65f0d2a 0x14fa10bc413042e 0x30e628081810a96)))) (q (q (q (w 0x30ee3ef813f0ee9 0x199e03586530ccd 0x5ca522ca45028d 0x190261ec69d0d22) (w 0x10242e74c3f8996 0xcb417b8ac89883 0x17b42984c438652 0x311e0b48c45851a)) (q (w 0x2452624c13f04d9 0x7c0d14bd997b2 0x17dc3144c4b8352 0x1d2c4e3873e989b) (w 0x313e47f8542938f 0x166c31d83db0b95 0x314e1a5844c98a3 0x3156265836f08b9))) (q (q (w 0x315e0da81b905dd 0x150262cc14304d1 0x12fc3684c5b871e 0x7942d14c5d8986) (w 0x1c5c0bc88d298bf 0x3044d048d38536 0x318e18a865098c3 0xa2a632c3451171)) (q (w 0x2032633c24d01b2 0x10c1c84c69898a 0x31b62a3853e98d7 0x14f2637c13f033d) (w 0x2fda638c53f009a 0x25742a24c7380ce 0x1b44363837e98eb 0x31de0b489768d8f))))) (q (q (q (q (w 0xa2263cc0eb0531 0x22e263dc24d02d2 0x15b44394c7d81ba 0xa540c6829698ff) (w 0x320631c828e831b 0x150a641c2c91025 0x198c6154c8586da 0xa741b686549857)) (q (w 0x2cfa643c5450cab 0x364644c28d0bde 0x147c5cf851c9917 0x323631b85f0973f) (w 0x1182647c0db08bd 0xbd43254c91960a 0x325648782889927 0x325e06c8a1f167d))) (q (q (w 0x30f462cc2cd18b1 0x326e12c82949933 0x143a64ec45b051d 0x27d264fc1c50396) (w 0x22a2650c24f04a2 0xa72533c16914ce 0x25e2651c2f5019e 0xcaa4bcc37b01ba)) (q (w 0x1a1c34e4ca58246 0x32a616b8326994f 0x67a655c169051d 0xbd45854cad80ce) (w 0x299c64e8c949617 0x29ca64ec16905fa 0x180c3124caf827e 0x32ce2628b1a9963)))) (q (q (q (w 0x1a5265ac2fd16c9 0x32e65d08cb78cbe 0x9c265dc49d12c1 0x159c4394cbd826a) (w 0x27ec34e4cbf8ad2 0x330e013815a9983 0x205a471c4c511c5 0x93c1344cc581a2)) (q (w 0x131c2cf863a998f 0x332e1a588949993 0x2822666c4c91171 0x84c0cf4ccf84a2) (w 0x292c20a413b8276 0x334606980fa9497 0x334e0a083550a21 0x33560b5837b136d))) (q (q (w 0x2aea66bc3471525 0x19c07d4cd985f2 0x2aae55580fe99b7 0x67266ec0670751) (w 0x59c32c4cdf83ce 0x3644074ce18d3a 0x13c424e8a0099c7 0x181c164862499cb)) (q (w 0x33a62ce869c99cf 0x21ca675c2bf0c61 0x8641934ced8382 0x173c0e185ca99df) (w 0x2e3e0918b8e99e3 0x3222679c20f0d41 0x33d606c80350066 0x1aa67bc6990d1d))))))) (q (q (q (q (q (q (w 0xf0c2e54cf995fa 0x33dc0ba4cfb8ad6 0xbfc17c86a099ef 0x16544b4881c99fb) (w 0x34061f083b499ff 0x14c2681c42b0bbd 0x16544a48d058bca 0x25e60b889789a0f)) (q (w 0x34260f381ef0a61 0xc9c464819304d1 0x1b9c4654d0b849a 0x1742465c13f0696) (w 0xf842e74d0d8396 0x1b145dc837f1a1f 0x117406980d70cae 0x3ea688c433101e))) (q (q (w 0x672689c05301ae 0x34561bf80350076 0x1b1468bc4a30d55 0x3466219845d1a2a) (w 0x1b145988d1508c1 0x343a68dc6ab076a 0x10cc22e8d1907b2 0xf941ed85ce9a33)) (q (w 0x346e2468d1b1a3b 0x33f268fc11f1395 0x348e1968d2185a6 0x17341e185691859) (w 0xbe417f86390b9e 0x349e2468c069a4b 0x11341e38d1b1a21 0x2ee46874d118866)))) (q (q (q (w 0xe433186cb1a2a 0x343e219880f08ba 0x2cc4331837b08c1 0xa9415083269a2b) (w 0xd445494d1b84ae 0xed42648a909527 0x34ae24885f09a53 0xed4602837914e9)) (q (w 0x34b62198d1514eb 0x128c07c8b3114e9 0xf1c27e8cd5022a 0x29d6219844d06aa) (w 0x1174697c3e1109d 0x47c0354d318996 0x29d653a87629a67 0x120e1d684250905))) (q (q (w 0x1d9c67e8bc50ed1 0xcac19682f505a6 0x34c06b81150cbe 0x112c241836d08c2) (w 0x11341a180f308aa 0x3fa69ac54d0866 0x34e60288d37822a 0x18841934d359a6a)) (q (w 0x346c0bb85f103ce 0x142432b865f0d1e 0x3ec0ce819f01ae 0x34ee1aa843319a2) (w 0x142435081e70331 0xa7c31082d50be2 0x197c195832d1a36 0xdb423080d301ea))))) (q (q (q (q (w 0x34ec02880530906 0x1154225854d1a6a 0x11341aa834301e6 0x1d9207ac5270866) (w 0xd2c13380f51a22 0x149c219844d06aa 0xdb469c848281eb 0x43a310c0f308aa)) (q (w 0x1a841618329054e 0x197c329866d0112 0x118406980d7022a 0xf1c1a1844b0c42) (w 0x86c219844d06aa 0x1d942a682090426 0x3d653a80f5043a 0x3d42198a510899))) (q (q (w 0x19c58c40f58ea2 0x132c62f8aba854f 0x8743b2462199fa 0x29d62b9862494a3) (w 0x1b1c0b48c0b1171 0xf1c1a5835519ea 0xf7c2268bf7091a 0x3644078433167e)) (q (w 0x3d607a87511633 0x34b22aec55d0759 0x13f46698a930946 0x344640780d701a6) (w 0x2874418880b0f55 0x95a68dc75705d2 0x22fc3164d35854a 0x182c320830503be)))) (q (q (q (w 0x3d468d863b0c02 0xf8432b86b1019e 0x11341a583551856 0x344440780d301ae) (w 0x1d5269cc43308ba 0x1d5c50e8d3b9016 0xf8469c8767109e 0x11341a583551856)) (q (w 0x33c219845d01ea 0x344440780d701a6 0x67c0f081769a23 0x109c2ae4d398336) (w 0x255c39187b3168a 0x29fc01380c88abb 0x109c27c4d3d94ee 0x1e6c39087a1084f))) (q (q (w 0x1576225855d1a7a 0x1f2c39884270fdd 0x444275855d096e 0x3e4028806106da) (w 0x2940698cd108c2 0x113424683431a5a 0x12f407a850501e6 0xa9c66a85271a22)) (q (w 0x10cc27e8a9319a6 0x109e02980fa854f 0xdfa2aecb310cc6 0x15743628461000a) (w 0x2a4e1da86ab1662 0x132c23080cf1a35 0x33c69d4cd187be 0xf7c2658461143a)))))) (q (q (q (q (q (w 0xd543ab8a930866 0x113424683c70696 0xec0cd4a938866 0x34441538a9299a7) (w 0x3d63a88b1901ea 0x1aa153c2e913f1 0x6bc12b4a938226 0x34e42f88b198292)) (q (w 0x2ccc34786890922 0x197c369806706de 0x3645988b270cae 0xf1c22e80d701a6) (w 0x34b608a8a629a23 0x344269dc373164e 0x11741338d3b1a5a 0xf1c06b80d30866))) (q (q (w 0x181e30386249a5b 0x10cc2268d2d0ead 0x6b40bb4d2d901e 0x34e46078149033a) (w 0x71418483249a77 0x303c0a481af035a 0xc9607a8d2c8613 0x81c696c2e90681)) (q (w 0x64531819f0222 0xdcc5938d3f802a 0x117440780d701a6 0x3506219844d078e) (w 0x99c6a08d3f1a21 0x3446219844d101e 0x1d9a69fc6971a71 0xc946888d41896e)))) (q (q (q (w 0xf6c1da432581ea 0x34c5988b271542 0x4543ab4d1188b6 0xf1c6888a631a87) (w 0x3d4226848d1a26 0x1d9a6a2c3250866 0x351425b8d479a5a 0x298c0cf8111040e)) (q (w 0x3d468880150032 0xf1c6898325091a 0x230a6a2c433089a 0x3ec1ef806700b6) (w 0x12341e38d4508c2 0xc9407a8433089a 0xc9610e819c81eb 0x3516305852d0c79))) (q (q (w 0x34ea376c6ed0be1 0x195c32f868f0d12 0xed41a28c2a9a93 0xbf464e828f02ce) (w 0x10cc23083df0992 0x66c607819c9a97 0x2f4e5e9864e981f 0x353600a839d164d)) (q (w 0xf7c00a839d1185 0x3fa6a7c46101f6 0x3d43a84d51802a 0x203c2468d4e81eb) (w 0x354e219844d078e 0x2446aac52d051d 0x4fc31182709aaf 0xcaa6acc7530de6))))) (q (q (q (q (w 0x356e5648d239a46 0xb3c1384d5d9522 0x128c5994d5f827e 0x4341384d6186de) (w 0x82c6028d189ac7 0x93c2bb86a10946 0x4fc13682710396 0x1bf41a587530de6)) (q (w 0x35c069865f1662 0x10cc22683c7101e 0x34646b08b269a33 0x203c06b845d01a6) (w 0x3466219844d078e 0x3564593836f1665 0x11341e38d190942 0x117440780d701a6))) (q (q (w 0x358c3a94d198866 0x35962968d389ac3 0x359e42783e110e5 0x35826b4c37910e5) (w 0x3464531844d0032 0x344268cc0f50866 0x11341e3848d1a26 0x3472688cd530866)) (q (w 0x1bf41da85770416 0x327c2ae865f0d42 0x9b41388251049e 0x1d4c379813f0a0e) (w 0x11341e3848d1a26 0x34446ac8d110866 0x95a283cd1901ea 0x3d43a9455d8cbe)))) (q (q (q (w 0x1a3c2978d3881eb 0x784439869907ca 0x93c0e0819b033e 0x3d413682710bda) (w 0xf1c00c845b033e 0x11342468bf701f6 0x3464283800100b6 0x1a5c6b240f58866)) (q (w 0x141e0cd83b5184e 0x2cc4593836f0769 0x9c2688c0d701a6 0x340268cc2cd0286) (w 0x340631f86410922 0x2cc46acc65f19fa 0x34c1e383551a32 0x23b414e4d6181ae))) (q (q (w 0x359a476c33d1106 0x3596427880d03de 0x34ca6b3c0f50ea1 0x118407d80f9006a) (w 0x2a4a699c66b1662 0x118407d80f9006a 0x132c1da866b1662 0xd2c1aa848d078e)) (q (w 0xc12549c433089a 0xf840f783b50d6e 0x29d616a8a749ad7 0x192a6b6c8310f99) (w 0x359c39a4d6f862a 0x35ce0c989589ae3 0x27e26bac83f1369 0x35de3d589a7117e))))))))) (q (q (q (q (q (q (q (q (w 0xd2c6bcc47f0eb1 0x1d7c219844d1ae2 0xdfc29485f09af7 0x35f61d984911852) (w 0x357469d811900d1 0x19ac6be88c306f2 0x1afc34686c30d16 0xd6405486bb0d82)) (q (w 0x117401c83c7164e 0x1a0c3488d3a9abb 0x178a6bfc69f0da2 0x34ea6c0c57b0aa6) (w 0x1a2c34b866301b6 0xdbc1ce8373076a 0x17c41428c0e9b07 0x1a0c34b8d3a9b0b))) (q (q (w 0x17c46c3c4ff0da6 0x3574054839d06e6 0x117401c8863160a 0x2c9c06d8d5c9b13) (w 0x360c22e8039078e 0xe41e38d890922 0x10cc407875708ba 0x360e12c82989abb)) (q (w 0x2b8c2a14d8982c2 0xa1c0b487b70a92 0x1ed43d68d890f32 0x11741b680cf0f0a) (w 0x35a2571c1610866 0x1a7434d81771afa 0x19026b4c6990d1e 0x35a417e8c9d1652)))) (q (q (q (w 0x2a441098ac90d92 0x67c0cd81e115c6 0xc1a680150032 0x117401c83c71aba) (w 0x230a571c80f0866 0x2ca61e383790946 0x183418481b11435 0x1a42f8821b0232)) (q (w 0xdfc69d86d70766 0x1afc05484331652 0x1abc01c8b2701b6 0x1a2c35d86c30d1a) (w 0xf1c1ac86c10cd6 0x17c42488d7e80d3 0xc266a480a91b0e 0x1b4c34484911b09))) (q (q (w 0x198c32f83b50d5f 0xe741b9830901b6 0x10cc3ab806906de 0x37a034c039078e) (w 0x1b4a50dc6d10cea 0x2ca60cd852b1a7e 0x34fe34a866101bd 0x128c50d83791a72)) (q (w 0x1b2436b4a1b8072 0xecc248837f0be2 0x1fb42a48ab09a93 0x1fa43e187f10fd6) (w 0x87450d81691af2 0x67c0cd81610eae 0xc1a680150032 0xdb41e3880f00d2))))) (q (q (q (q (w 0x1a6571843308ba 0x66a50dc2c50c0d 0xdcc0b48b270032 0xdbc45c4ab19a9a) (w 0x12dc0344ae3869a 0x35ec39a8433089a 0x14ac60740699ace 0x124436085f10d16)) (q (w 0x2c9c46183590152 0x1ea26aec039078e 0xd0417489071366 0xba44374d69825a) (w 0x1fa43f787ed1af3 0x87c2084d699ad2 0x1e1a283c19f0a0e 0x35a66b4878d08fe))) (q (q (w 0x30a434f86d90a0e 0x67c0cd82070a5a 0xf1c0678d5d0032 0xde41b9880f0072) (w 0x30a2283c43308ba 0x2a424885f10a52 0x141c00a8d4d1186 0xe41e3837306f2)) (q (w 0x141e407843308ba 0x1b04346868b1a75 0x172a36cc3590d76 0xf846b482150af2) (w 0x1bc4364837f1772 0x34e4103868f0d2a 0x1b6636c8019033e 0x1b641a6836f0611)))) (q (q (q (w 0xe41e380cf0866 0x1d4c43d87668613 0x1aec27f85f10c02 0xe746a683590152) (w 0xf1c2838309002a 0x203c219845d0072 0x1b1c1f08c3e8613 0x66c14382851a92)) (q (w 0x2ac46a68b270032 0x13fe1e3803901b6 0x2b8c331865f0d5d 0x2ac46a68433069a) (w 0x141e1e3803901b6 0x10cc22e830909fe 0x346c3a94309901e 0x13fe18e80cf0ece))) (q (q (w 0x1fc2357c12d1a8d 0x1d4c35787ef1076 0x2c9c00c819f040e 0x13fc06d85071a9a) (w 0x117401c83c70612 0xcfa184c80f0866 0xc2227fc341179a 0x359c39a8069096e)) (q (w 0x1a66bd8433089a 0x21ca184c6631ab1 0x37a283c37902ca 0x129c461867b0006) (w 0x1b1a253c49b078e 0x12ac03446af87c2 0x341c4d7889680d3 0x1bc60c485408db3)))))) (q (q (q (q (q (w 0x21c631688710675 0x26be3008ab5052d 0x2ae2558c94b052d 0x2ad63188a890ac6) (w 0x1c6a55ccd830f51 0x1a3c69c412b8256 0xf641f085ca9773 0x117401c8b04987f)) (q (w 0x9c268dc80f0866 0x243a6a3c137059a 0x9b4138819f063e 0xf1c18480150032) (w 0x9c26a4c44d1a8e 0x67a6acc1370382 0x30a44614d5d8386 0x35a61b983790b2a))) (q (q (w 0x346c12888270ead 0x2b8c180888c9af7 0x4fc09b8b27102e 0xe412680db10a2) (w 0x11341e3880f08ba 0x35ee6bd888d8866 0x1ee434889491a71 0x7040f0886f0d3a)) (q (w 0x1ed42f4824f057e 0x9b4138819f0336 0xd5400a8d4910a2 0x11346bd8003027a) (w 0x203c219845d0072 0x15da6a4cd6700d2 0x4fc37982710396 0x214409e888c9af7)))) (q (q (q (w 0x1e8c4b987f4911b 0x1e9c2fb8ab092e7 0x25cc43785890c5a 0x1a724b9c631025a) (w 0x24c431f86cf053e 0x35a431686010be2 0x4fc09b82bf12e6 0x346c128826d04d6)) (q (w 0xf1c22e880f019e 0x5da498c433089a 0x1a644b9868f1292 0x93c15f81c103c2) (w 0x9c40cf819b0bd2 0x4f41aa801504da 0x117401c80cf1262 0x2234219844d101e))) (q (q (w 0x1e8c58987f49263 0xe741b98d3892e7 0x35f61808a8e9ad3 0x35fe1268137102d) (w 0x35246b389311ae1 0x4fc6bf493180d2 0x24c6498875e9a93 0x1d9c25082c91ac9)) (q (w 0xf1c22e825104d6 0x141a6b2c433089a 0x1a743488d390946 0x93c6acc1e11ab2) (w 0x54136819b033e 0x203c22e8039027a 0x35fe219844d078e 0x94413681371ac9))))) (q (q (q (q (w 0x1a44468d7f1a36 0x18fa446cd671262 0x2232498c60b053e 0x20cc3d3488d8956) (w 0x273a68dc7ab11ee 0x2b8a6b2c5470b52 0x4f409f8b270946 0x141c6874d7f878e)) (q (w 0x1a7410584a30332 0x1bcc64f86230aee 0x1bf43478d69164e 0xf1c33186590cae) (w 0x10cc22e8039089a 0x93c2f68271101e 0x35640cf450784da 0x93c28380150336))) (q (q (w 0x11341e38d7f04da 0x203c219845d0072 0xdcc36686d68a0f 0x1b34376457786de) (w 0x17c2376c36f0aee 0xde43068d0f8dae 0xd6446186bb0d7e 0x12dc25182c70dda)) (q (w 0x944136826b027e 0x11341e385070006 0x2234034843308ba 0x854105869c8a0f) (w 0x1bb61e585788c1b 0x223625984a10da1 0x35662bd85530a49 0x1eb26bfc2c9198d)))) (q (q (q (w 0x36163d9873d08fe 0x34aa511c2131445 0x4fc1e38ae30dae 0x10cc1268851089a) (w 0xf1c5934d8786e6 0xa8c3754b27889a 0x4f442842a38922 0x138c6c38b268923)) (q (w 0x36c248865f0866 0x203c22e806901ba 0x1ed2034c4330a0e 0x29dc3d5450792e6) (w 0x27da4b9c8050f2e 0x18a43d38589062a 0x2b226c4c60f161e 0x36243b04d8b849e))) (q (q (w 0x275a6c6c4bd0ece 0x15ec43782bf197a 0x20143fc8803197b 0x10cc22683431b1a) (w 0xd141ba8ae29b1b 0x363e30883bc95c7 0x334a6c8cd8d00d1 0xc40cd4cd3806a)) (q (w 0x334e6698461006e 0xc9a6c8cd5f1b21 0x33f416788271b16 0x351c1e38d8b8d9a) (w 0x1a426484cb089a 0x1ed26c8c4331b22 0x1d1c28387e9025a 0x36244014507997a))))))) (q (q (q (q (q (q (w 0x1d926c9c8010fea 0x11341a187670a0e 0x141e2198d8d098a 0x9446bd86590df1) (w 0x11341368a8306aa 0x141c09f8cd3027e 0x10cc6b380691b22 0x13a46c584ce8a0f)) (q (w 0x283c35585d10dc2 0x11342468d47078e 0x75237cc21d1a3a 0x10cc37c4025804a) (w 0x27da0eac50700d2 0x27dc3b446f98622 0x1d9c25e8757143a 0xe9a6a3c1d500d2))) (q (q (w 0x198c5718d7b80ae 0x165436785f104a2 0xfec1a68c270c6a 0x10cc3af84f910b6) (w 0x132436883b5097a 0x1cd426286710996 0x2f1c13546cf8eae 0x4dc16c8270978f)) (q (w 0x11341e386ce9b17 0x1a40ea8d670866 0x198a0eac5071a8e 0x9b41aa8b9b04a2) (w 0x141e09f844d0de6 0xd5412883df1921 0x10cc226826d0a0e 0x75409f8cd3027e)))) (q (q (q (w 0x7560348d670866 0x1b5a056c0db0159 0x58c2f883e50a6a 0x2ecc36e8d87076a) (w 0x197c59386631a92 0xb1c08580ad000e 0x9ac2468bb70922 0x10cc22683c7049a)) (q (w 0x14d2003c851026e 0x12460b48c7b0c72 0xa2c0b486370b19 0x1c0344507851a) (w 0x1e0ea84e303aa 0x31b20eac1650a69 0x19322c6c5010b52 0x12dc00346cf8622))) (q (q (w 0x1b760b48534800f 0x11844c1839d1a75 0xe761ac86630152 0x37c2678d4508c1) (w 0x34e435586e10ce6 0x2e6e0cd86cd0d2a 0x26c2968c27044d 0x13ac04784610652)) (q (w 0xa845cd84a709d2 0x67c69c81af0362 0x5c12b8d350336 0xc00c834d002a) (w 0x1a5435486bb073a 0x1b3434f83b50d12 0x10cc22683c7091a 0x543498d38802f))))) (q (q (q (q (w 0x37c58286770032 0xf94230852f0152 0x11342f6801707be 0x1a2458c40178866) (w 0xf7c1ed8d7a811f 0x23c35f86cd06b2 0x5c002800119a6 0x10cc226848d078e)) (q (w 0x5e00380691ace 0x1eaa047c3c7180d 0x364c5fd8b0f1352 0x33c3b08b771b12) (w 0xf9423087530ece 0x12f404783df07b6 0x315c30988ce811f 0x20ac318862913ae))) (q (q (w 0x35a4497409b8f1e 0x2c3c4eb81351352 0x6c61a1857b17f6 0x26c3b087550eca) (w 0xcaa04dc31d0686 0x46469142279a42 0x26c46142578436 0x26e1e386cd0d2a)) (q (w 0x2b242968cfd1575 0x67c0cd84610426 0x6400a80df1a72 0x26a1cec6950006) (w 0x1aac339839d000e 0x1a426584330d9a 0x343a04dc3c71ace 0x67a253c6350b2a)))) (q (q (q (w 0x17341d08a0f0392 0x1b3410e84a716ee 0x13a404d876689d3 0x1aac339839d1186) (w 0x359c04784cb0d9a 0x1a42468017000e 0x23e219844d078e 0x303c1ac86bf0d11)) (q (w 0x11840188037074e 0x26e00083df07b6 0x15c607803708c1 0x1b34461868906ea) (w 0x1ee202bc0010136 0xd0204dc7b50362 0x34f4338833b167a 0x1e6204dc09b05d2))) (q (q (w 0x26c3d187a71af2 0x224087409b8ea6 0x18f418281af053e 0x49c0b280a70bca) (w 0x34ec60784610a5e 0x309c1d0839b081a 0x230c052809b094e 0x1a54344844b0cc6)) (q (w 0x19b434086cd0d6a 0x1aac37084cf0d3e 0x12341e38057076a 0x21ea04dc433089a) (w 0x36143a985f10c02 0x5406f84611652 0x26c0018019069a 0xf1c02b86ab0ce6)))))) (q (q (q (q (q (w 0x1d9c219844d091a 0x12341e38057011e 0x1a40038017089a 0x1d9a00bc4331ace) (w 0x23c00b875319a2 0x113424683c700ae 0x12ac00380690866 0x242444f89b4802f)) (q (w 0x1ea440282591342 0x23e3ca874d0fee 0x1e5c3c186f90f09 0x2962f9851c8137) (w 0x2dac093c10d0655 0x22fc2db88b48363 0x1d8458787fb073b 0x14721d0c60f0c5a))) (q (q (w 0x14042bd84e98a8e 0xe843fc87ff1006 0xe8410e8d1c8743 0x12f41ef83e50dba) (w 0x36c50943a1980e 0x8743108ac88c6b 0x6400a819f0426 0x1b341da87070cc6)) (q (w 0x327431a84cb00ae 0xe861a183a105fa 0x20ec418839d0f6d 0xf7c1f286dd0ed2) (w 0x18d21cec4bd180e 0x1ee2310c255191a 0x21ec31487b50af6 0xdfc14284608cdb)))) (q (q (q (w 0x641a680150336 0x1b5c31085f10cc6 0x66a142c4cb0866 0x302c3318019002a) (w 0x67c10a866c8d03 0x198c6168019002a 0xa1431086010c16 0x1a040b181690dae)) (q (w 0x1b3435583b50d8a 0xe74265843300ae 0xf1c24687530742 0x15e3b38433089a) (w 0x1742142c58902b5 0x15c00b439d843a 0x301a00bc069000e 0x352a02bc48d096a))) (q (q (w 0xe8617e8635145a 0x1d4a274c50109d1 0x187400b46219076 0x1cd200bc4ab0322) (w 0x25c40c6466d8ce2 0x3502340c2590622 0xbec3504017802e 0x7ac0f3885c8d53)) (q (w 0x187e30f8a168dbb 0x301a415c9a318c5 0x17a431248c3973a 0x1d4c1538766919f) (w 0x14140c880070eae 0x1cd2497c4b7002e 0x2b4a07ac19101ea 0x35da509c60f107e))))) (q (q (q (q (w 0xf7c23080cf1aea 0x1d5402b85050322 0x12ac00b84331a82 0x1c3a9819100d2) (w 0x49c19340578322 0x1a410e8d25024f 0x1c9250bc191002e 0xd2c3b28b4508fe)) (q (w 0x95c0958a17089a 0x3d43af84b50d9a 0x12ac00b84bd0866 0x64403484cb091a) (w 0x1d7a02bc92f00ae 0xb9418c40f58956 0x35043b482579062 0x24bc18e80570502))) (q (q (w 0x1d4c0c88069097a 0xe82003c191000e 0x5c1aa835118fa 0x18d403484cb0992) (w 0x644497800705fa 0x1e219844d00ae 0x9345db40178ea2 0x8cc4838b1e80af)) (q (w 0xc32034c4ff0452 0xd4619d83410466 0x15540a7857f0a3d 0x53c2bf85248743) (w 0x219c19f44ff8aaa 0xd4417582e3061a 0x34b4114888286a3 0xc2c433492f85d2)))) (q (q (q (w 0x278a50bc3410676 0x285c17189c910ce 0x28b64df8a5e93c7 0x97c15e8bc10529) (w 0x1d5258cc8d30376 0x29bc5d04b1f94be 0x2cf628581469653 0x1cd25cdc5e904d1)) (q (w 0x2ece21983df167e 0x5d25b4c54b16d1 0xb343504bc18a56 0x15ec2924c0f8582) (w 0x161c1de4c6d8aaa 0x20ae307882a98f7 0x2f4a63ec5930c9d 0x315c1fd8563175a))) (q (q (w 0x183c41884f90c52 0x323641d875698af 0x1d5425a8bb3180d 0x1d9a5d9c4ab091a) (w 0x3246096825784ae 0x1eea59ccb390edd 0x1c59c8c8d00d2 0x2ce418e82569673)) (q (w 0x12f425b875f1922 0x6a212bcbb30956 0x2da259cc2430ab2 0xc5457f4bb382a6) (w 0x12dc509876695ff 0x1ff212bc257097a 0x284e0b0818112ee 0x21f212bc2570ea5)))))))) (q (q (q (q (q (q (q (w 0x8dc0dd487d81d2 0x1be43ab4c8d8456 0x33463aa87671923 0x224669c20d0e15) (w 0x40408781c70dfe 0x6432c866f0cfa 0xb3c08a8c2f04e2 0x118406b80d319a2)) (q (w 0x1cd42268c0707be 0x139c24684bd0866 0x12d425b825701ea 0x19be5d187b68113) (w 0xcfc179823311c1 0xbce1888a170d9e 0x183c32683171759 0x12f43dd8799062f))) (q (q (w 0x22407a812d096e 0xbd44e58a608cfb 0xf7c1f289f70a5e 0x12f43b38c070256) (w 0x209c2f6811109ce 0x22407a848d0cfa 0x4ae25a84b704ae 0x19f63cc83510f51)) (q (w 0x1dfc3b686f90edd 0xc5c17987ba9397 0x12f400389cb0cfa 0x4ac25b825704ce) (w 0x11fc62b8d1a85e7 0x1d8a18bc31d0f52 0x118429780cf170a 0xc5c60383df07ca)))) (q (q (q (w 0x209c12585ed002e 0x12d409582f3089a 0x12f42198089096e 0x139c12b8267091a) (w 0x2f042f8408981ea 0x17c428481468257 0x198c32986eb0d06 0xb1c08582d9015a)) (q (w 0x2144135844d0032 0x22402b824d096e 0x1234003843304ae 0x2b60a988fa8113) (w 0x1d5a044c0890ed1 0x8cc58c410b937a 0x95e18883390452 0x15441aa8c050f6d))) (q (q (w 0xbce3d684331092 0x138218bcce30e69 0x1bae4fb891507ea 0x17c2424c31511a5) (w 0x255433185090546 0xa8e226826d04d6 0xc52469c1d30c61 0x33c08549cb91ba)) (q (w 0x20fc3b3410b8ea6 0x33c25b87551092 0x1d4c0448d71101e 0x202a530c089062e) (w 0x183c06789a7175a 0x1c3b6877f101e 0x10942ac85e09633 0x2ae450987ca9783))))) (q (q (q (q (w 0x23e07987a9011e 0x11fc0478a2d0ea9 0x1d7c40780cf1632 0x298404484ab096e) (w 0x1ea44ef8ab8811f 0x6840fb89aa9427 0x22fc007807302f6 0x304509883104ea)) (q (w 0x203c067808f017a 0x298425b84331632 0x128c571408f8112 0x6820fbc47f0eb2) (w 0x11324d5c5d1040e 0x203c06d845d03ee 0x2984219875f011e 0x1132047c0890956))) (q (q (w 0x7de251843315c6 0x2c9a047c08f0ea5 0x113413682a30032 0x1d5c50e82969427) (w 0x92c5094a61819e 0xe40698a6103ee 0xbac12b4a138866 0x284c39e874d0c1e)) (q (w 0x33c22a87551092 0x35c4044880f096e 0x224219845d011e 0x1aa509c089062e) (w 0x346433486a119a6 0x646a686570cbe 0x454127827101fe 0x2ae641382cf03ee)))) (q (q (q (w 0x2c664ec8ba30ff9 0xf1c39a80d31571 0x117401c8007089a 0x23c509880f0866) (w 0x8cc19f4a138112 0x4b41974ab98622 0xcbe3b7876d0efe 0x11fc602cc3112ad)) (q (w 0x1eec3078b251092 0xcbc219812d0f32 0xe646024b25800e 0x2ae43dd88590c1e) (w 0x19f440780cf1092 0x1c219832f164a 0x7141518a44865f 0x2144135844d0032))) (q (q (w 0x93402b880f01b6 0x1c21984b7065e 0x3d404784ab0112 0x8dc2ed42a39426) (w 0x2eba197c54f0b52 0xe4079867d859e 0x2c96219844d1573 0x1ea2602c47f0f95)) (q (w 0x2c9422e4b199632 0x10cc5098089101e 0x2263b4808f0546 0x23e50b89b31391) (w 0xcaa151c2591709 0x5d2509c2fb041e 0x158c2874a1783ce 0x30c640d8754964b)))))) (q (q (q (q (q (w 0x444336876714ee 0x1e8453b87ee98af 0x315c4c3876699a3 0x34f40578ab098af) (w 0x30c4225825909ca 0x334e088866d0ece 0x334c671c92f0ecd 0x5c25584b718ae)) (q (w 0x4aa62bc7530eae 0xa2c14686370606 0x17c429486d68257 0x24c430382a50c3e) (w 0x1b1a152c6030c76 0x14a657185f10a52 0x10cc22e8d6b0c75 0x36c14185288c3f))) (q (q (w 0xf8436682a50c3e 0x113422e863b0072 0x203440784b30942 0xa0e04484330c06) (w 0x17c2294c0510341 0x12dc67145778aee 0x131462b80170ce2 0x187e3a987570112)) (q (w 0x1b5e62b84ab0ce1 0x2b8c1b980db1631 0xdb4251847f0f96 0x10cc407844d08ba) (w 0x1b5c14180f5125e 0x1d5c30f8c57002e 0x15540af42838ea6 0x198a30fc1a10352)))) (q (q (q (w 0x22fc47d46d78022 0x1b240fb837e98af 0x7ac01d81750d2a 0x1184048828f0a5a) (w 0xd3422641f78866 0x31961a68c6499a7 0x1aac32b83530899 0x14b40f581750d1e)) (q (w 0x190464a860907c2 0x1c17e886301b6 0x203c219845d0072 0xd5469943538112) (w 0xd566a780070866 0xed2671c34b1aa5 0x132422683c706aa 0xd5621980890996))) (q (q (w 0xd52687c1bf0659 0x10cc39a844d19c6 0x4546a843558506 0x31941e383b51a66) (w 0x2e343b04ce3889a 0x34c06b8ce29a37 0x1c21983550e6a 0x22426584c90506)) (q (w 0x132c00381f686ab 0x7de04482fd0c6a 0x1d52671c59d0c79 0x216c68dc34b1a36) (w 0x2242628433089a 0x682690c01706aa 0x21f40bf88bf03ea 0x3c0a980ad00e6))))) (q (q (q (q (w 0x30405e87670ec2 0x60c2a581a690fb 0x207417f81729a47 0x2e842ca85e50a6a) (w 0x1e9c69187a506e6 0x54c017807318da 0x21f447b87a9001e 0x2f400383990696)) (q (w 0x10cc22683430182 0x1a5425b885b10fb 0x348422683c70d9a 0x132426282830866) (w 0xd5400b80890996 0x10cc632844c9743 0xa0c04482fd0c6a 0x2e840fb885b01ba))) (q (q (w 0x131426484cb06aa 0x15da0fbc0890506 0xd5621986030942 0x5c2198d1b0899) (w 0x21f468b868e8aef 0x11341e38c55096e 0xa0c2bb80890866 0x12ac42d4577802e)) (q (w 0xa8c3a445778aee 0x1b4c5ed487d8e76 0xd2c5718b310aba 0x21f443f80d3069a) (w 0x33c548801706e6 0x203c219845d0072 0x15dc044828303ee 0xbd444488be802f)))) (q (q (q (w 0x5469b87348abb 0xb4c67c8d3690fb 0x195c1848b050cd2 0xc26219845d0072) (w 0xf1c184857710f9 0xa0c0fb880f002e 0x5e43f80070112 0x203c00b80d30e69)) (q (w 0x7dc1a981f70aee 0xc9a00bc7530506 0x24b467e863d0b8a 0x7de30182d10c4a) (w 0xa0e31e8c5f064d 0x1052184c41909f1 0x46431c83a70b9a 0x118408783270062))) (q (q (w 0x4040e481bf038e 0x93c0a38c6515c6 0xb3c413827104a2 0x131400b80070866) (w 0x1ab433f86ab0db6 0x13241e383b50d16 0xd2c1a680890996 0x43e5d187628203)) (q (w 0x33c230898306da 0x1d843ab8671011e 0x1314219834b0202 0x40604484b70ece) (w 0x216a0e3ca47064d 0x21fc04484c50202 0x2b8c12883548203 0x4043aa43538696))))))) (q (q (q (q (q (q (w 0x72400c8b3c8203 0xd56168862504e2 0x3fa20ac59d0b99 0x2cc400a80191ac6) (w 0x5c0038a931aa6 0x132c26483c7076a 0x15de43f87350112 0x40600387510202)) (q (w 0x1ac415283550609 0x223435586cd0d0e 0x7bc30184b30942 0x117442783e1089a) (w 0x224003880d0866 0x23a152c101002e 0x23c42c4355825a 0x1172334c4e7180a))) (q (q (w 0x1d5a338c4331572 0xe641b98b1906aa 0x21621aac36d019e 0x19c41aa8669025a) (w 0x10cc40780cf08ba 0x21fc1528101002e 0x15ec052435589ce 0x19f2052cb0f0aaa)) (q (w 0xe41e384a31a22 0x10cc22e834b069a 0x19a600b8101101e 0x3fc00c832104e1) (w 0x35840698d4d164e 0x243c01c83c70866 0x19a401c88270cfa 0x10cc22e80170112)))) (q (q (q (w 0x255a338c101101e 0x2ccc336466f8cde 0x2c6433784a3011e 0xe641a68c5506e6) (w 0xdb406784e7078e 0x1c8a337c43308ba 0x14403f80ff0226 0x1ee43d682f30906)) (q (w 0xd0c22a844b0e7a 0xbce219845d06da 0x156407f80510905 0x23c3ac87650222) (w 0x112c17987350ece 0xdb4067834308aa 0x23e219845d0072 0xc12179c1e71469))) (q (q (w 0x182c241c6990d62 0x18ec3208a490386 0xf641f08c3f0b9e 0x128c04786d90d8e) (w 0x117401c86710cde 0x1c219880f019e 0xf1c15281010112 0x68a047c35510fe)) (q (w 0x6ea152cc4b02be 0x23c07a435583ae 0x19a4226408f8eaa 0x12841a946698866) (w 0xd4e21984b3089a 0x26cc337c9c91621 0xd4c3bf89e51626 0x224334876f025a))))) (q (q (q (q (w 0x33c3b68d71002e 0x23c407843308ba 0x1dc2080c101000e 0x23c6b8810108fe) (w 0x7140a34101800e 0x404255877686a7 0x1b4a047c007011e 0x1a5c31b85f118a6)) (q (w 0x116c1b9812b0516 0xe8a080c24d0866 0x31941da847f8786 0x118466980db0cc6) (w 0x10cc02b80070202 0x132c2648017011e 0x14ac1bf41018112 0x1a5431b86c90be2))) (q (q (w 0x116c095828d0516 0x6445c412b8996 0x36c226826d078e 0x132c080812b08c2) (w 0x15c12680070992 0x23c00b80890866 0x1a741818d00800f 0x640e286630cb2)) (q (w 0xf1c5d7826d1262 0x235440780db089a 0x15c12680f3000e 0x23c00b80890866) (w 0x1c2bb8316800f 0x257c29f4007811e 0x15e06b865e802f 0x9644848ab11359)))) (q (q (q (w 0x23e0a7890c8113 0x14fa080c07f1671 0x16cc2ef412b8b5a 0x262c48681ba862f) (w 0x6ac0f988bf172e 0x1e45f84433834e 0x14845e5851e8aef 0xb9417483188c6f)) (q (w 0x54c219431984fe 0x19a652384148867 0x148428f80291795 0x19f60ef81ba8ce3) (w 0x9e413f825b10c9 0x203e2b58c7e8cff 0x30d2413c5931465 0xf742e64859984a))) (q (q (w 0x15dc219485b8ba2 0x22d22bbc42d0aaa 0xbfc0e348658b6a 0x21f61078414838f) (w 0x35c43fc05501f5 0x23562c98542911b 0xe424abc3731131 0x257400749b38b6a)) (q (w 0x2a4e0f9818e946b 0x2ae625984a110e5 0x1aca284c5090899 0xeb2571c28d03ce) (w 0xa62588c05106da 0x1a4462e4b1981ca 0x286617a8a18964f 0x22ea59cc37b1805)))))) (q (q (q (q (q (w 0xdb446a4b3d82e2 0x2e5e2f2863e91ab 0x33f25d0cca7028d 0xfec1d14baf8cbe) (w 0x1aa617b86a89797 0x9c25edc4210779 0x252c19c4c038026 0x95a602c2410b06)) (q (w 0x2da43a342578c1e 0xdec49f4b698696 0x86461e4c3f81ae 0x317e309886698a7) (w 0x1172636c13d1a91 0x7d444144918922 0x117c06786d898ff 0x2d4e5a9830c8db3))) (q (q (w 0xfd44fb4ca78c9a 0x293a669c60f0c96 0xafc1384cf98242 0x34466c587049a03) (w 0x2f5e1388bd70de5 0x178268bc1d302b5 0xa142904d1b8b56 0x29342ed42858a3a)) (q (w 0x34864e085a9178a 0xd861b081590a41 0x14fa691c5b71229 0x184c4894d258b6e) (w 0x5e00b85409227 0x1394696c94b0529 0x348a699c2590302 0x34d64e482eb061a)))) (q (q (q (w 0x252a69bc06117a1 0x17944a44d3b89ca 0x351e2128d809a8b 0x20a6a4c0d71a21) (w 0x3643aa4083807e 0x353608880f89a97 0x204a4fec11113f9 0xa921a9c85106a6)) (q (w 0x77c68842a582f2 0x354656a823a9a9f 0x3492197c583065d 0x346a692c1bb11fe) (w 0x160c0dd4d1b882e 0x184c56686311aa7 0xe0a6b0c62d0be6 0x7cc2ed43838b56))) (q (q (w 0x359e2c083bc9ac7 0x358a6b4c5b11751 0x58446a4d6383fa 0x184c56681ba91ab) (w 0x151c5964d6b8be6 0x35c62db8ba8965b 0x3fa2dec5bd1229 0x303a6bac061023e)) (q (w 0x17cc5cf4d778cbe 0x10045074d798c52 0x360663682689af7 0x3f26c2c3c5141d) (w 0x34c32f4d8780a6 0x36461e787149b1b 0xbba2deccd30b79 0x36443144d93855a))))) (q (q (q (q (w 0x1624469890c9b23 0x24360e9852291a7 0x303a6cac4050745 0x16dc4b24d97841e) (w 0x276e12c89da9b33 0xe0a630c25918c1 0x70c52c43838a9a 0x20ae0da882a94b3)) (q (w 0x26ba481c16f1205 0xa0453049af8bee 0xfac29e4a618c66 0x36166c285ce9b37) (w 0x18b431886131aa5 0x367617e8c669aa7 0x47c6cfc06301fd 0x368e2fb829c9b43))) (q (q (w 0x21226d2c5f30c5d 0x16546154da78096 0x72c2e64da98b36 0x2f0e5e185a29b57) (w 0x22fa6d6c1670d8d 0x35c6418883f1ae2 0x9dc42f895b06a9 0x23ea1aac9a5137e)) (q (w 0x169a4d2c8bf0296 0x4f413648f391e6 0xd5612c83549b5f 0x36c607e80510759) (w 0x27ba6d9c2e512b5 0x5e40d449ef825a 0x297c17288bf191a 0x19fe45f867e9b6b)))) (q (q (q (w 0x2f126dbc0cf0545 0x24026dccabf062a 0x23543204dbb8642 0x36f626288c7192a) (w 0xeae1d583cd06d1 0x2e7a6dfc5fb052d 0x74e2808b2d03a6 0xcbe5e2832f0629)) (q (w 0x164c14e82f50c81 0x33c2a085430bf6 0x1314463845f06da 0xa045dd88a29b83) (w 0x22fc51081ba9147 0x2eee08a881a9443 0x16b45cc8c6b189d 0x17cc3164b998372))) (q (q (w 0x370e160826a989f 0x9b25ebc13f17ad 0x34c07c4dc584a2 0x372606b80f89b8f) (w 0x346413881450dfd 0x373601981769b97 0x373e0cf86990d1e 0x151c2bd81d310dd)) (q (w 0x34d669a88309ba3 0x27246e9c5ad0bc1 0xcf411688829bab 0x3766003875a9baf) (w 0x65e196819704e1 0x26ba6edc54d1ac1 0x376c40149af898a 0x18b430789af0f9a)))))))))) (q (q (q (q (w 0x19c0678197057e 0x376e3a980ff01f2 0xbd40678a87052d 0xcb415f8ca501f2) (w 0x65a6edcddb043a 0x376c3c180ff059e 0x183c38988249bb7 0x376e6ed87508e27)) (q (w 0x211e293861d108d 0x15341228dd51ac1 0xfec3ac87650e36 0x33e442384c509e2) (w 0x10e450148479476 0x13c42008c2b118e 0x34d43b44a03898a 0x3e402d80d31406))) (q (q (w 0x149c4238d1301fe 0x1d446ed87571476 0xafc6a789c8908f 0x45c42387549407) (w 0x1e4c37987f4908f 0x37565ee84f09a9f 0x30aa6edc24b0539 0x1c4c18a4ddd87c2)) (q (w 0x376a6f0cbc51bbf 0x2724135894b030a 0x6ea6edc2bf05d6 0x211c39a4de3830a) (w 0x2b2e1048aca908f 0x160c2c4821d1a9d 0xa6417a88fd0656 0x17d42fb8563052e)))) (q (q (q (w 0xafc627862d0c62 0x3fc0678757032e 0x365c19541978ea2 0x1d4a47eccfd0652) (w 0x350c07c8755032e 0x11841ef8c2a832f 0x30ae2f782511042 0x350e28085491155)) (q (w 0x18b444181851b45 0x211c3af4883867a 0x220e6ed8882908f 0x158c2c486f30ec1) (w 0xc2c4e481bb0c62 0x220e0678883061e 0x252a6a7c479116d 0x11e46eb87c50b12))) (w 0x4fc15f86311a9e 0x16c615826d04d6 0x149c44180fb00ce 0x441c7531a26))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,712789),(11,76775645027646455489609894),(13,792726454290980997),(18,98967322140813),(21,954875284611965093),(43,14942254526617757040644),(52,1148524019999645856),(65,7379382259649973657732),(66,900812294652559497),(67,1080987069898621072),(68,1144014922813980820),(70,539804728798110070748749037703),(71,9335097462319832473769),(72,572017629976780822),(77,76472749255711228795732020),(82,1139543212245418153),(86,1031427681043259561),(101,116560313385109),(102,139653010940118),(115,968373436022988947),(122,1835093),(128,1085478022457639057),(133,1148518514588811287),(135,1031433178601300070),(147,4362584112),(149,8892375605650314879142),(157,454899299512557576),(198,8486358058452854882472),(203,76473081351177444889378841),(216,571992890965155888),(217,4648867771589467684908),(227,572024227247915055),(233,596758434119240263244606505128),(234,495452588557590569),(244,30239925592079),(246,1085473625686220960),(251,14905541237437054328885),(267,18611017558423014092934938014148599854),(272,9335178463332792803345),(275,14905541204448215695392),(284,106115355779217),(285,132504104681649),(299,631425892489710327135999434904),(305,1139534964633067667),(321,7423676388582859890083266424193084),(322,626467786025566774630070681732),(337,1040432131384615062),(338,574473093752453557095543177385),(339,1139536063003795624),(348,100067639189659),(349,124258908332187),(376,1148555906575147156),(377,123617351082568498106777639),(388,1085491220154278048),(390,140200686117036),(394,140200551833772),(395,8892393607403165581487),(396,77078356052833091903062164),(397,1144019871287713966),(402,508942494772543496),(407,9408979020804250853545),(424,1148557006153785504),(425,10773348929249242054660),(426,9408979013654204031144),(432,8560320698774204096645),(446,12027664488512367419431),(449,1085494518957596873),(462,508966136890007593),(464,1085493419445690537),(469,954878033323925636),(474,224306412503116),(489,1080994217999040653),(497,38387453479846891496267846),(499,1085473625820594345),(500,572019280922140745),(521,33853243727977340482420752),(522,572019282331172911),(531,22541666271239),(534,1031423831812808851),(535,1148544911525994671),(537,9335097462316812542088),(543,14757823148216879308818),(575,42336097189956),(577,2361467000100808409132),(584,314467903028444469007130992681),(588,1148541614736162970),(595,1000293939306824141793743487026),(616,4649007398023202455628),(625,55529028624425),(626,9334921796642577686697),(628,1085497268072390852),(639,1085493417432424617),(643,8275537585286510760625446454632470),(644,454917993894920229),(652,1049447026616762533),(660,792726454291169289),(686,76471531784143406464417855),(699,9335137994713458876569),(710,1148550411634647206),(712,76171219038349435975631020),(734,9408979020254427988142),(746,1148557009375207614),(764,124808865546388),(771,68726724984891),(774,1783487578738401321),(780,1017933926738911410),(783,596741507091464576815783280772),(784,140204712665140),(794,47832917008403),(795,70126147164364328548991108),(804,1148555360108077278),(809,213856219611140),(810,60151070112832410555760727),(811,216055242866692),(812,218254266122244),(813,106115489980583),(814,213858904293420),(815,222652312633348),(816,3318039),(817,224851335888900),(818,959366236768223379),(819,21762140573662811898560516),(820,572024230469533743),(821,3350793),(822,106113677393944),(823,76473413397071072754663568),(824,70126147164364328548991125),(826,3252503),(828,9371635122109512581172),(829,3350807),(830,12483657775),(831,1139510223205376148),(832,77077507372001861825790112),(834,3219749),(835,3252517),(837,3350821),(838,3186983),(840,3252519),(841,3285287),(843,3350823),(844,216057927548972),(845,14646976032994075500562),(846,217707194990636),(847,213861052039244),(848,222105241501740),(849,224854020571180),(852,1819489987813892140),(853,216060075294796),(854,220458121805900),(855,33551455035462749084246022),(857,4648867771589669011500),(859,3350847),(860,1040435979809554582),(862,3252549),(863,3318085),(865,3187015),(867,30830929165428868883472390),(868,3318087),(870,222657145061452),(871,1148555358832697527),(872,217709342736460),(873,224307217989731),(874,216060880781411),(875,224859053506566),(876,55313042229327396019560530),(878,69827377356839),(882,3318111),(883,6644211748),(885,9408979011457529856190),(886,1639378441399468076),(887,3187055),(888,8560329705973257527431),(889,59380406329385),(891,140202833862860),(892,1148557008100139191),(895,2213848004917117108228),(898,2213848004917117394950),(901,35737685065760),(902,4706091024657542299553403883536518),(903,76473450452707500067553449),(904,8892402627798036652237),(905,17114833069),(906,1139548160786202828),(907,1148518522240204950),(910,756683907134595081),(1027,463922444504809545),(1028,463924093772251215),(1029,104465887043734),(1030,69827377741886),(1031,37783101318059662709833774),(1032,69825297276990),(1033,4026982453),(1034,463922444504735766),(1035,21103522817663573781386730943262277636),(1036,1071984270166614182),(1037,47832447057945),(1038,572024230469492798),(1039,594282855571058041966338416809),(1040,51682885394454),(1041,34088551882774),(1042,17114833132),(1043,131407545245776),(1044,5570568245),(1045,9408979010355669123247),(1046,60480052568134),(1047,810732051203948596),(1048,17114833084),(1049,140204713058533),(1050,7084117246034754437184),(1051,6198673530496695959592),(1052,192970331111500),(1053,140204712665269),(1054,6678405971103772573720),(1055,140204712566957),(1056,123705326469192),(1057,84119082680392),(1058,1148555360108077246),(1059,626467483609437249257779945526),(1060,1148518521837527190),(1061,864775246732394560),(1062,8560329705974398525606),(1063,69827377872990),(1064,3691421732),(1065,572017632124526614),(1066,572017632124526662),(1067,572010484829126688),(1068,279805279438555332391464910852),(1069,62129655373872),(1070,69827377872958),(1071,140204713017532),(1072,819739250458689590),(1073,572024229194113079),(1074,1148557008704356559),(1075,106115355779241),(1076,30240126607365),(1077,9335178504565552709680),(1078,96113661366432238636785710),(1079,139104396026044),(1080,9334921799389947093086),(1081,3320765255823988736044),(1082,968374537145360519),(1083,117110606307475),(1084,100617260548159),(1085,139104999710901),(1086,572019282331312175),(1087,40133852315655),(1088,55529901023268),(1089,2821358725910016787141015412799840459587657753),(1090,105015844151461),(1091,571992890495336480),(1092,855784546259771542),(1093,16980082797),(1094,47833654960135),(1095,9335137999664684245200),(1096,116010759012502),(1097,1139534415481462938),(1098,46733808074805),(1099,572019281996005438),(1100,572019281996062790),(1101,9335137996364538290345),(1102,4685909891719199383574),(1103,100615582834820),(1104,8892235973167320187016),(1105,76773541869104381845233790),(1106,55529364168745),(1107,97317584117820),(1108,571992890495352870),(1109,8560320698775009566884),(1110,201766424133708),(1111,33854018585810625662386222),(1112,572008834085085206),(1113,572008834085085222),(1114,140204713033950),(1115,900803498021822473),(1116,3320765255821304053764),(1117,2140029502323630850052),(1118,76171182117838041390874820),(1119,139100905971886),(1120,32989040255012),(1121,237713202851774116047855476780),(1122,68726255132717),(1123,572010484829143110),(1124,34088551882790),(1125,454910296507981865),(1126,59380406575172),(1127,68726724984883),(1128,1126024165750956215),(1129,1139538264443338925),(1130,1044962114592628775),(1131,571992890495377446),(1132,1139534965237235890),(1133,8412616123095850721344),(1134,1085498367650955437),(1135,77078319244940828349309135),(1136,140204578291884),(1137,4685909891719534927897),(1138,563017031214399533),(1139,97311141625888),(1140,38388007008284184792236081),(1141,508960090515308561),(1142,626455997559808350313472327830),(1143,1085495065357181009),(1144,328801260268757017),(1145,38085258954455229361668140),(1146,10133700633),(1147,8412616117598292582454),(1148,250093509938992619872183500836),(1149,103366375415972),(1150,122106193763014764449333280),(1151,1040433780048076967),(1152,8254881845),(1153,56628540219439),(1154,563009333827764284),(1155,106115557138606),(1156,99517749108884),(1157,139100369068205),(1158,8707894651363545030829),(1159,69825297104947),(1160,247715573369208839),(1161,9334908288592877379738),(1162,140204713033918),(1163,40134322102277),(1164,30240126844950),(1165,391851654179504150),(1166,8560320698775009263749),(1167,47833453846550),(1168,3726571094801937383449),(1169,109953914503193),(1170,9371909852130196578344),(1171,1126024165952250003),(1172,8523260544995784310824),(1173,8389042226),(1174,563017031214342189),(1175,1139516820744904864),(1176,69825297096763),(1177,130299712094256),(1178,68723839205401),(1179,59380406312996),(1180,8486403092793753395252),(1181,1085498367650930864),(1182,328789163828887577),(1183,495452589698629654),(1184,869299193835159697),(1185,1148524020469334161),(1186,14647138180724011745284),(1187,508946894765105169),(1188,572024230469492830),(1189,106115691372716),(1190,117657945956485),(1191,77077544414117043620905126),(1192,572019281995890736),(1193,9408979012007084171447),(1194,55528894382085),(1195,4685981958111746515017),(1196,60480052568102),(1197,1026924081684324520),(1198,109413689344135),(1199,1144046262788087982),(1200,38387490413869084560539692),(1201,56630419439654),(1202,8781695141208258961583),(1203,1148550409084117152),(1204,67627347927110),(1205,563017031214735420),(1206,1040455769877504071),(1207,508946894630821896),(1208,869295345343258784),(1209,76773910655343426886090804),(1210,1044962122310148135),(1211,463926292795432998),(1212,56630687752199),(1213,869298094457749649),(1214,1148524020133937318),(1215,463922444504735782),(1216,1139548160853319868),(1217,463918595878494230),(1218,1044962122310688903),(1219,1139516820744831124),(1220,572025879736934494),(1221,124807187701924),(1222,8892402626148500578480),(1223,1085494519158849702),(1224,8449626707038779580580),(1225,360328106927792145),(1226,1085473625350774944),(1227,508966136420106257),(1228,1040432131183132807),(1229,869299744128032949),(1230,38085295888482371839295534),(1231,1135012671898640556),(1232,1031423832416747653),(1233,131403921899695),(1234,9334876759546322591913),(1235,100617462079638),(1236,9335183005420965167254),(1237,51083240936415667466109008),(1238,9371810781190369230996),(1239,9261089766205899415639),(1240,572019282331623472),(1241,77077839584549018143350918),(1242,1148518522441531542),(1243,56631627399206),(1244,139104060145787),(1245,8855121781692070961176),(1246,1148524020133961878),(1247,1148557005885464757),(1248,1148550411634352305),(1249,8855337954475728314409),(1250,855784546460950663),(1251,8855337958878606925848),(1252,139101174472878),(1253,77077913403060406514606263),(1254,463926291520200745),(1255,1071984270167023814),(1256,1135007166018068534),(1257,1148550411030372524),(1258,1135033556780195901),(1259,1139540463466348708),(1260,9298185943824139460677),(1261,959367338091946117),(1262,824258248953725061),(1263,824251651749724292),(1264,454896551270432809),(1265,1139516820879122592),(1266,1139534413736370321),(1267,117112082432069),(1268,553998283530739753),(1269,4612194980714644938793),(1270,103366241173637),(1271,76472970819338938034225305),(1272,3136320334185749331972),(1273,508960089106317320),(1274,31131979875570177766735876),(1275,140204712902846),(1276,1139536062668251304),(1277,1787959290313760772),(1278,869298093987192865),(1279,69825498669118),(1280,1837530776884428881),(1281,9334921799932521553926),(1282,508967237811044429),(1283,495452590638030889),(1284,3173083187703512612868),(1285,4648863265240792809516),(1286,508942496047636512),(1287,37480722248671019093557292),(1288,30238717452307),(1289,508942495712141344),(1290,34088551653395),(1291,10847144917140509089798),(1292,106115489062945),(1293,68726725025851),(1294,106115690905654),(1295,45633893752854),(1296,139100369043628),(1297,35737148137504),(1298,1067478469435760805),(1299,117110136283270),(1300,463924642386993193),(1301,69822679752751),(1302,1148557005482795156),(1303,3726625152843020312601),(1304,247725470047715335),(1305,130299712094288),(1306,896316943107244164),(1307,16980082814),(1308,1736801),(1309,40134926139417),(1310,1144032517147312200),(1311,14430150728),(1312,53332085645337),(1313,563012082607079492),(1314,30224768984008543076139012),(1315,69827176046639),(1316,69825296998447),(1317,33853465129440271045066768),(1318,9408979020804653588671),(1319,22542136057873),(1320,131945757810729),(1321,37480832969667857997201452),(1322,167679415926828),(1323,33852284393686771224117264),(1324,37480832969660160073408558),(1325,178671847522308),(1326,25390246441303524050518020),(1327,103366375415956),(1328,1148518522239320087),(1329,22542136057861),(1330,7379562373944026071057),(1331,4685936903971114770473),(1332,118209782145156),(1333,30239858483222),(1334,247725470584791078),(1335,56631425687559),(1336,56631627227183),(1337,59380540940324),(1338,563017030409134125),(1339,1139516820879220884),(1340,9408924972660920287408),(1341,59380540940356),(1342,14610258205025279508553),(1343,1139516820879220900),(1344,1148524020469522608),(1345,6778626084),(1346,787368252881775604444546121774),(1347,16980082867),(1348,1139514071965794452),(1349,1139516820744863892),(1350,3579073717150962532396),(1351,69825297104955),(1352,69825297129531),(1353,1035927981732978822),(1354,1148550411634589886),(1355,1071983720276877513),(1356,56631627014151),(1357,118211795779732),(1358,72846340826363998915141768),(1359,35738289135648),(1360,360328107062009881),(1361,572024229395554336),(1362,8523251546600273993878),(1363,572025876515348512),(1364,108312969494662),(1365,14942047364883322912774),(1366,454889953395154949),(1367,2029367050631890780169),(1368,869295345343234198),(1369,436900845800595473),(1370,9334899277542714024004),(1371,8191322758106854899847),(1372,4612068867280560570412),(1373,69826370846779),(1374,1148557009375469775),(1375,1148557009375109293),(1376,1085469776657350801),(1377,855784546460033047),(1378,33853944789827131569438764),(1379,15053047628335000698926),(1380,1819489987478298665),(1381,571992889958408224),(1382,8892375605650314944687),(1383,869298094457880751),(1384,1148548762098712766),(1385,1148555358832615596),(1386,1139543212245352635),(1387,454903699236519941),(1388,34088820334614),(1389,463926292258414633),(1390,108306794856456),(1391,1824027674583752780),(1392,1783495277937418316),(1393,311980235037594166445973274646),(1394,999917328869679127),(1395,70126220933327874010955926),(1396,486444291670548557),(1397,562985690770808864),(1398,140204713058509),(1399,563005485335814217),(1400,1067478469435760772),(1401,8560081976655523119113),(1402,463906499438460975),(1403,2089231806845254059076751080964100),(1404,56631426162767),(1405,14462814868921438027822),(1406,292766964148019217),(1407,9408663734191960457385),(1408,563017030878896181),(1409,33853944789819433645621292),(1410,1992356458997280194564),(1411,727939573918184966781059522583),(1412,571992890830938144),(1413,100616454529047),(1414,1035950524204638342),(1415,139105000104165),(1416,8560226109437797523465),(1417,1139543209829392544),(1418,486444290798067748),(1419,454910296508121096),(1420,824256599484997779),(1421,508960090515644448),(1422,508963389319012425),(1423,103366240927798),(1424,104466155495590),(1425,495452590638030895),(1426,130298906689572),(1427,1328615222764298316),(1428,88859848212345678522023959),(1429,8892375604550803300525),(1430,1085497268072390820),(1431,572019281391935567),(1432,1842020078028251140),(1433,232759931426677612220204130308),(1434,9408978994413220364461),(1435,1148539963052540076),(1436,31133160660864922755940356),(1437,508946894630887441),(1438,255033179546521786635035754500),(1439,391858252256043033),(1440,6509764630),(1441,53330676228118),(1442,1085491220153893009),(1443,1085491219885859020),(1444,1148548761964372158),(1445,1148550411231813822),(1446,4362526773),(1447,70126147096801536703266948),(1448,9335083942722307268756),(1449,1148557008569901247),(1450,572025878461554743),(1451,9335137996365948010660),(1452,328780366661992465),(1453,508960090515251217),(1454,91813382119446),(1455,16980271292),(1456,35738289143833),(1457,68723839320089),(1458,572025879736934462),(1459,8892393620597372362921),(1460,4685721942022102832367712372039704),(1461,571992890830938160),(1462,1148541614736187546),(1463,563017031214440493),(1464,571992890495352854),(1465,571992890495377430),(1466,1135039063399170237),(1467,508967236401635369),(1468,562985691106394148),(1469,8892393620597305114799),(1470,53330676531260),(1471,35738289086496),(1472,13503584177088541343783),(1473,1148524020133838998),(1474,1040432131183288470),(1475,97311141642300),(1476,100617461989524),(1477,463893304023654407),(1478,1031424932129874068),(1479,4612122903329531928601),(1480,423386197419933718),(1481,99516071190662),(1482,1144046262788145329),(1483,69825632911422),(1484,4888635188481643205678709427503273),(1485,67623992074276),(1486,38386715538020300621275180),(1487,71335183677961894102401192),(1488,30225285519868054475153412),(1489,1040457421293019305),(1490,83569393803297),(1491,901253294632539205489865859109),(1492,1148557009173799084),(1493,423386197889835033),(1494,139104999694510),(1495,38385793133245025526792196),(1496,8449626711987856973988),(1497,1040457421158785193),(1498,131957436235919),(1499,391858251249369095),(1500,118478493701241618152095750),(1501,47833118335001),(1502,4362280982),(1503,1044931881915940873),(1504,8892402623947866505385),(1505,12064675088394053337134),(1506,1148557009375518910),(1507,1139548160516333618),(1508,140200484135007),(1509,114903864623172),(1510,1148524020670898357),(1511,999917328870719511),(1512,1677860872),(1513,9408839381170336399440),(1514,1031441426750709908),(1515,139094999343145),(1516,9408979020801700774077),(1517,1085491219885859022),(1518,4685909891720273322016),(1519,114905475432480),(1520,122609573044256),(1521,436884902009765913),(1522,9335137996365679403184),(1523,463901001544704022),(1524,139101979844796),(1525,47833453633555),(1526,463918595274121235),(1527,33539064520742),(1528,761192459464155268),(1529,495452590436966473),(1530,495452590638293065),(1531,47832447000584),(1532,1148557008368713906),(1533,139104395632813),(1534,10846928735012546469897),(1535,423386199231766547),(1536,8560113501852780404871),(1537,32988905676805),(1538,76473450488728050480898217),(1539,4649011904371877331020),(1540,508962288800735305),(1541,47832447107091),(1542,13503584176538181550119),(1543,1819489987679658030),(1544,423386197419933721),(1545,68916630976877348584063108),(1546,8265100717857529208985),(1547,139644487065687),(1548,139652338819167),(1549,2064481),(1550,9664471073),(1551,1080917243191697440),(1552,1080973868241920017),(1553,9408852905719624155286),(1554,62127776063527),(1555,307043285955912527111399260236),(1556,69826371084375),(1558,38386900045993434027507756),(1559,4027015221),(1560,100061396860953),(1561,53332622811168),(1562,30829305680793252013326340),(1563,16322195845417701916852228),(1564,1071983720276615337),(1565,8412679160296561352741),(1566,17531416839961858464342022),(1567,495452589698260999),(1568,508967237542551600),(1569,14905261978522136944672),(1570,495452587550883862),(1571,495452587550908438),(1572,55528894382121),(1573,1044931881915957381),(1574,16980476083),(1575,16980402364),(1576,572024230469533775),(1577,2292073234949162710815533139550214),(1578,572004986935435337),(1579,1139511323186806948),(1580,454899300049502253),(1581,8560329705974398238855),(1582,1783478785128718412),(1583,1139548707387482281),(1584,1031424932129742981),(1585,9408965508355497320620),(1586,27203967239142594794635270),(1587,391847256133115929),(1588,572025878663061566),(1589,963883583378350217),(1590,314454301432251563378183651334),(1591,454892702644117512),(1592,1071984270166999175),(1593,391853303446970393),(1594,71939609680746622754275463),(1595,3800484190580187258921),(1596,968374537145335961),(1597,1139541013222342862),(1598,140202632265839),(1599,139101040246961),(1600,4685972946511357853718),(1601,68723436609589),(1602,1071984270166507591),(1603,4827785482278566801817606686490711),(1604,3210048751038498021398),(1605,391851654179504153),(1606,132503634845865),(1607,423386199232012307),(1608,1148557008100057152),(1609,140204511707199),(1610,572008833883758630),(1611,391851654649405465),(1612,16782821947026167265237107175562993670),(1613,104465887043750),(1614,4685936913316963606569),(1615,55531914371117),(1616,31131795439656287464644612),(1617,824256599484260375),(1618,436884902143983641),(1619,9408979025751919280321),(1620,68723839320112),(1621,463904850170945558),(1622,328789163828871193),(1623,486445391383273513),(1624,69827377856572),(1625,4685981954812271992864),(1626,4686036006804967137335),(1627,162179173105668),(1628,255045269358156281734655688708),(1629,314474553005990655442641436716),(1630,1139543212245418037),(1631,34156176249234388490338350),(1632,17531453733450004876681220),(1633,810742502202318997),(1634,172880058922299996417120099891054009958404),(1635,32989308690468),(1636,572024229798355023),(1637,454910296508039221),(1638,314465485176787228646323568644),(1639,25993897608793307228454916),(1640,67706967156864590407270454),(1641,140204712779966),(1642,463926292795170823),(1643,55531914502217),(1644,69826370871355),(1645,40134926082070),(1646,360328106927792153),(1647,283753167957860360),(1648,143617668984422448746939432964),(1649,572024230469156911),(1650,15053106176229332729888),(1651,68726724976693),(1652,14610393325660497461292),(1653,16980475965),(1654,27203708975711765798461486),(1655,508942496182009901),(1656,62129789599789),(1657,14905478154053231190060),(1658,391843405828792327),(1659,30829748429675369062522886),(1660,53329065615377),(1661,68727060938829),(1662,1819524072808636460),(1663,572019281995808830),(1664,12684009508),(1665,8892402629996791070865),(1666,67627347927078),(1667,572019281996005414),(1668,56631426015279),(1669,2398355985748178935849),(1670,508950742452011053),(1671,292766964148117536),(1672,270245117787709446),(1673,47831507476487),(1674,123616465476733266517180420),(1675,851279296895164548),(1676,55529699713069),(1677,8892375605649040023728),(1678,62128782958640),(1679,508942496181723153),(1680,9408979020804318355649),(1681,1148557008704094383),(1682,77077581330138582339649705),(1683,567506335982796876),(1684,123315119465542951681663035),(1685,53882177339442),(1686,869295345343234214),(1687,572025878461669447),(1688,572025877991931983),(1689,9335092938926110187689),(1690,140204712976577),(1691,2751668241),(1692,88859811120683203371794438),(1693,9334921801040758481065),(1694,76472380379407893694447762),(1695,10883822211064196644870),(1696,2064469),(1697,1040457422299799716),(1698,572019281996046430),(1699,9335137994716411928752),(1700,26296350424623101465796631),(1701,100061396803607),(1702,10804731926),(1704,9335137994714264338609),(1705,139104395690158),(1706,4095641094161963606038),(1707,4685936904520669257750),(1708,9335137994714801275044),(1709,14905541204448014311456),(1710,490917101146767368),(1711,55529699713065),(1712,9335137996366081917111),(1713,1085497268139057319),(1714,1148550411634647238),(1715,1139543212782469326),(1716,9408979020801029562540),(1717,76473819441645366543835308),(1718,1139520669505011784),(1719,1148555359906357420),(1720,1148557008704037045),(1721,4058747622506346389541),(1722,35736879570961),(1723,19647295310230786880356356),(1724,76473265998789105920868520),(1725,2515298598248603998723620597235756),(1726,69825297080375),(1727,68723436593188),(1728,2576014589999930154452790685089798),(1729,100617462005910),(1730,2515298598551167508531403343396908),(1731,184665178586136583),(1732,9408979014206576525366),(1733,3557138473),(1734,14942254526617756942340),(1735,139105066926284),(1736,1139548160786202833),(1737,864796144500637868),(1738,508949093990056004),(1740,9408884439714383716527),(1741,8781695141208057848015),(1742,4685864843627626668057),(1743,40134322102289),(1744,40136536694801),(1745,1130507972356915350),(1746,139104060465340),(1747,9408735794534576103559),(1748,314470926228392185669124931588),(1749,508967235126427693),(1750,2069028632356399463574783756935207),(1751,29140413915141),(1752,574467049787519346382024679446),(1753,1139536062601142440),(1754,626470506219147708956918579336),(1755,1040432131384614935),(1756,9408979020804250853557),(1757,553978492522766369),(1758,574473998380409084108373213239),(1759,124807321936022),(1760,574474000446755190729370951762),(1761,35738087759922),(1762,3557064723),(1763,47830903496723),(1764,47830903496711),(1765,3726535069854014488582),(1766,10847144912193109417993),(1767,2068949396939297146772852771708964),(1768,9335137995816191819944),(1769,8892375605649106927791),(1770,4685909895568966672416),(1771,9334921800491338039441),(1772,1736791),(1773,76473081355685993326493749),(1774,33551454954395203388096516),(1775,140204712648887),(1776,1148557009375518903),(1777,1040433780786299047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30ae0e481bf0ba1 0x1c6a441c8830ea1 0x18607f875100c2 0x211c4418111025e) (w 0xd02423c1971bb2 0x30c2441c33b18fe 0x280c4418c7f8222 0x211c3b687831a26)) (q (w 0x57a0cbc735032e 0x211e0d18c4b03ae 0x1c32501c1f50375 0x10142e5470d8302) (w 0x18ac0eb81a29a9f 0xa6c2fb83331296 0x365e4f18181170a 0x4545de8ca30651))) (q (q (w 0xb3c135824b1947 0x3fc1038af29bcb 0x86467e4af3865a 0x37a60c08de49bcf) (w 0x37ae28081551239 0x19526f4cde90ea5 0xbd42c985431032 0x37042f388110c76)) (q (w 0x37a43ab4655898a 0x48c6594dc1832e 0x37a61c683bc9967 0x372a6f6cc0f1b95) (w 0x37be17f8dcb8642 0xc8407c80d300ad 0xcaa02bc26b12aa 0xbd416182d319e6)))) (q (q (q (w 0x33c08a829d1946 0xb4c3504cf3977a 0x379c1964df18586 0x159c6a74de78652) (w 0x1a826a7cc29076a 0x1bfa6f9c2c705b2 0x37cc6fac2710286 0x2cc432f8d4f0b3a)) (q (w 0x22026a7c0d701a6 0x22060a28955069e 0x3fc3ac80630e35 0x27944f181111bef) (w 0x3e408889e29bf3 0x22041f48d4e9bf7 0x1d943ac8761143a 0x6046fd80cf0536))) (q (q (w 0x152c2a8854f0ea6 0x33c6ed8d969a9f 0x1d4c4f1811101f2 0x65e0cb8dc11a9e) (w 0x303a6a7c0150a21 0x23f647e8de7035a 0x1d52106c20d1949 0x46438c4197832e)) (q (w 0x65c39a4b45968a 0x15142fd8294832f 0x20441b6859305ea 0x303e22f846310a6) (w 0x2442c98c85192d 0x2d7606c8b5d01b2 0x33d40e2829f19ed 0xa345fb881303ce))))) (q (q (q (q (w 0x364126885118ce 0x235646a8852990b 0x321267ac8e31722 0x3641268851155e) (w 0x65c2938bf70ea6 0xb346878270832f 0x131406c8cf4955f 0x65e0cb873499eb)) (q (w 0x343e26288111b79 0xef2469c8d31af1 0xd8c2a0853f07e6 0x184c308845311fe) (w 0x365e2a585010bea 0x30e41b6859310a9 0xd8c1de48559746 0x19560c086549873))) (q (q (w 0x19526dec1230651 0x195c5dc4dc18a9e 0x376e08880fc9773 0x214c03380531bb9) (w 0x361a6eec0fd08c6 0x154432a4d8781ae 0x379c10e82268cab 0x30241b786d0844f)) (q (w 0x117c23189450872 0x24ce0f789329813 0x13861db83b909c1 0x13246fdc43908bd) (w 0x2d160888b449bfb 0x17442e7856f19d1 0x1836368860d080a 0x29f2647c43b191d)))) (q (q (q (w 0x29f661984f1093e 0x2322674c5ef04d1 0x2a326ffc30302c6 0x130c25f81e305ee) (w 0x2c6c1968329037e 0x934167811d04d2 0x25b64b6845c951b 0x65c700c47b0ebd)) (q (w 0x15141fb804e9c07 0x25b43204e05871a 0x18045e3496d9022 0x1a8a5e3c63f121e) (w 0x18d4647850703ce 0x31b421d80db1816 0x204c0e2824d09c6 0x37451840db90a2))) (q (q (w 0x36e12680db0a0f 0x59c22b865f094d 0x2aec498828b0c6a 0x4f406d830117de) (w 0x36e126885109c6 0x278222bc12d1625 0x1a8c56344a7926e 0x1be427087148c6b)) (q (w 0x31f449f49378c1e 0xa046a58b409463 0x2f9a703c735158f 0x293419c4be7849a) (w 0xafc4094a4d90be 0x29361208a4d1c13 0xafc4c084e30ec1 0x183c52687511026)))))) (q (q (q (q (q (w 0xafc13549818eae 0x18cc50e85d4949b 0x22822eac7571302 0x151c0e948a18102) (w 0x17f414a41d38af6 0x1ccc20e85de8bfb 0x382e6a480f89303 0x383638d840b0eb1)) (q (w 0x382a707c0d917cd 0xafc4e481df022e 0x384e17487529c23 0x2f66175830d17b1) (w 0x10c0464e159062 0x23606189868087 0x17fa70bc4430bfd 0x1c4c28182ef055e))) (q (q (w 0x2f1437584431066 0x73c2ef42af8c1e 0xb3c3cc4e198b06 0x183c157862c9c37) (w 0xfb61f68e18855f 0x17fc22980b104c9 0x9962f788c68163 0x30e270ec0630e41)) (q (w 0x29658780a50c22 0x344270fc1171475 0x223437f4e219a26 0x38860ef8e20911b) (w 0x24e45fa88ef1541 0x1e3c3b5855f0f22 0x2f5c3b048ef8f0e 0x177a712c7511c47)))) (q (q (q (w 0x389e20c830907ea 0x330e2918cc308a5 0x10642ef85b31391 0xc5a714c2e30476) (w 0xc5e17189c90476 0x38a66618e291871 0x22d2715c315055d 0xfb62d78ba907da)) (q (w 0x1d3a716c4d50c91 0xd0c1d2806708f6 0x1ffc3e68373197a 0x374441987970f02) (w 0x27b40ae4e2f88f2 0x576174825914fe 0x1cd2718c0c304f1 0x146422949ef93de))) (q (q (w 0x146643d85f51516 0x2ad2545cc730eb1 0x21ec2fa82e913ce 0x2a2e23c8a8a93cf) (w 0x5743a889ef0eaa 0x35a451049ef97f6 0x11ec3a7873b156b 0x289418c4d6997f6)) (q (w 0xef422184d508a6 0x20945768abd08f2 0x4145b683bc8633 0xc6405f8aed157a) (w 0x2ef43de4a259b66 0x2af614080d9144a 0x1da45128bfb1569 0x64e0c988f8944b))))) (q (q (q (q (w 0x14460a0834f0a21 0x1f3455ac1151475 0x187441a88370e9e 0xba441985050b82) (w 0x2db623c847b10de 0x3e26a9c9c91aa5 0x27f606c8c6713fa 0x23c6468b7b0375)) (q (w 0x15542bd85f30c26 0x3236526862c96f7 0x3232189c3131691 0x10842ef4db38c22) (w 0x9046d983bd0b02 0x18a42e988469b67 0x2fd439f45d38c22 0x293431848478e92))) (q (q (w 0x7f42e983bd0b02 0x354c120824d1b66 0x2d660898b588ba7 0x22322e9c5d30ea5) (w 0x223613881431102 0x15644a680830c3d 0x252c15281791112 0x20e0da824113ca)) (q (w 0x354c04185d30ea9 0x1cd22e9c45508f6 0xac424c461f88f6 0x1c4c1de82ef0886) (w 0x1ffa6d9caed1062 0x177c2a7859317ea 0x36cc3b44e3397ca 0x2c05f8c129b67)))) (q (q (q (w 0xef42218499020a 0x2fec51081b915da 0x304e61a828c8933 0x114c13a852901fd) (w 0x1eac4ed817906d6 0x1844221862d1036 0x38ca1b5c22b0772 0xdac1de85810842)) (q (w 0x1f3423d874f022a 0x8ac24c87f90f7a 0x1da21b5cbfb1442 0x8ac1b58bc10b62) (w 0x1c0a1b5cbfb1442 0x364c32744998d22 0x20c42d7871309b6 0x10c1ca45298ed2))) (q (q (w 0x4c40ff804387f2 0xedc26d864f0612 0x28842d984190776 0x124c4a2413197f6) (w 0x1c0c3558b311a2a 0xd1c2d287010e12 0x14345f6882d069e 0x1d3c3ff84fd06e6)) (q (w 0x153c09887f90f9a 0x16cc2ef85e10ac6 0x115451081df0456 0x2fec20c83d70b82) (w 0x4c623c852908f6 0xeec1db80930085 0x7fe5bd80a48087 0x9c43a8813f0ec1))))))) (q (q (q (q (q (q (w 0x20ec3a98831057e 0xafc4098754872b 0x14a637c88310927 0x1e4449c81691915) (w 0x1cd43b5809b1a6a 0x135418e86330a52 0x209423d8c7b08f2 0xdcc64545299076)) (q (w 0x2f5c3fa470382d2 0x2724710879696f7 0x2f06316887b057e 0x20c44e485bb0625) (w 0x44406788ec8627 0x15122ddc0ff01f6 0x61e2dc8187071a 0x1e5c0ef8d4901f5))) (q (q (w 0xe3615f82e91392 0x3646338a1901f9 0x1eac4a585ba91db 0x16242fb879711da) (w 0x1f34033838d0c62 0x1e043a78bc108f2 0x16ee4098792871b 0x2fb458e84391171)) (q (w 0x11e43c348ed9306 0x25e4286801911da 0x34d43c884fd14e6 0x3642dd88130f1e) (w 0x20ec41882bf0ac6 0x20943078715077e 0x1b0444683568b77 0x9440a2850d1a2a)))) (q (q (q (w 0x9c43b085ed0bde 0x1be2446c00704d6 0x1e92476c9e309ea 0x27240ef88ed111a) (w 0xafc41285631a6a 0x183c38a83bf1062 0x23b43c187350b76 0x16ee39a883b0b76)) (q (w 0xc343c889391461 0x1c4c06c88131a6a 0x17b45f9488d9076 0x1e94327826b0b26) (w 0x26c3cd8d35061a 0x1c4c319831d111a 0x11e439a86f91076 0x11ec2dd8c7b09aa))) (q (q (w 0x26e4128831057e 0x1e5c26acd4d125d 0x2fc4e2800e911b 0x34ec27289db1352) (w 0x25cc476c87b04b2 0x25ce30e87970f56 0x21ec0a985f704ed 0xbd463e4a1985d2)) (q (w 0x28c606c8c97127e 0x1d225e0c0af018d 0x327c5294c7b88f6 0x27344f08a73068e) (w 0x2192529c4fd027e 0x2f64540486589b6 0x2fec5104a818482 0xdcc4b1849097b3))))) (q (q (q (q (w 0x12f4231449182d2 0x217a4b1c0d91462 0x4fc28785631a02 0x38543ab4a3189fa) (w 0x2f2617a8bc898fb 0x28c63b08a310ea1 0x1dec6a4c2cf13c1 0x364e6a487509a9b)) (q (w 0x217a710c24d0ec2 0x110c2b183bd07da 0x92c2f68bf90a1e 0x1dec6a687a5027e) (w 0x386a1f6caed0a06 0xafc42f85831752 0x217c452875090bf 0x388470a83ed0b52))) (q (q (w 0x1e8a1f6cc7d1462 0x38841f687f31bc2 0x1d621f6cc7d1462 0x20c242fc75118ee) (w 0xbd408e8329057e 0x217c518c763178a 0x164c5d4485f8ec2 0x1d4c3ac8abf17ea)) (q (w 0xfb43af885f0eaa 0x31f43af8a3118fa 0x1e8c1aa878e957f 0x1d7c63e885f157e) (w 0xa1c408435587da 0xfb64bf8815100e 0x2c4a42fc4e30ea1 0x4a43994abf8252)))) (q (q (q (w 0x10e42cf8a5297f3 0x1d644038bf50bde 0x30643a887690c3a 0x13c2529c5c108aa) (w 0x2c4c55f81111c1a 0x30643b181970eaa 0x294c3ab826708aa 0x294c5eb877694a7)) (q (w 0x217e3b0835510be 0x294e1268d490f01 0x1d4255fc5ef1931 0x1d8442f8d499abe) (w 0x353606189e690bf 0x1d5a6afc1170e91 0x387c39a4d4d9a9a 0x217c3a887531a9a))) (q (q (w 0x310a6a6c75f0eb2 0x8241954c439be2 0x356a104cc4305f6 0x231a621c49f0d9a) (w 0x144c287839b0bd6 0x37c41968a59037e 0x2fec51081df10e6 0x12bc27883fd0d9a)) (q (w 0x2494548811d093e 0x170422a861d0f02 0x13c41fe8c428737 0x2a4408e84c51866) (w 0x1d4c1cd8769098a 0xe6e1aa885f1a9a 0x30cc2788bdd1885 0x1314548811d0a1f)))))) (q (q (q (q (q (w 0xd541cd87710f9a 0x17c09d43559a9a 0x168c38086570d32 0x190464a8c5503d6) (w 0xbf464780dd1022 0x17e5488c771162 0x1d7a1cdc2f9153d 0x37c4196435586aa)) (q (w 0xd561aa876090bf 0xed420980590cc5 0x127c07f8dc71b92 0x288626284f11866) (w 0x209415f8563094d 0x129e307813f0c5a 0x1cd252ccc7d0ed1 0xa9c3a94a9f822e))) (q (q (w 0x1d5c3a88c4397ae 0x35366a48c7d8ec2 0x1c045038adb0b49 0x84c5e286990ec6) (w 0xca419682f505ee 0x20c45ec82bf03be 0x1d4c08e87690b82 0x385c3754a078ea2)) (q (w 0x356e715878295b7 0x140c307825915b5 0x356c3aa8db9062a 0x1da418e84550e26) (w 0x281e63e8d4d140e 0x7ac1f08bc306fd 0x243c14488c70a5a 0xbf406e88110c82)))) (q (q (q (w 0x2bf244ec4c5113a 0x2f74209887305a6 0x11f40ef873715b7 0x127c2788c3317b2) (w 0xe642e0876b023a 0x143a5e1c4c51522 0x35245e184c51522 0x31f41aa8a07023a)) (q (w 0x127c56d43558ec2 0x131454884f11866 0xd561aa875e8a1f 0x217a503cdc71555) (w 0x35c6ee4aab9592 0x281c002800119aa 0x23e2002ca911556 0xca417c86391ae6))) (q (q (w 0x26da503c4fd065a 0x3fc539845b032a 0xafc318856301f2 0x1426484cb140e) (w 0x2b262a68d1a9557 0x1dc418b83731795 0x1dec1a1835f1872 0xbac17481d31986)) (q (w 0x21bc2f985f50c22 0x360256dc57b161e 0x9342838c8f0602 0x107460e84f09787) (w 0x205263ec31707f6 0x1edc3d6897f1586 0x30e45e18c7d0f32 0x99c65e81d306be))))) (q (q (q (q (w 0xafc308857b189a 0x180431f82f510de 0x2b0e52c84c5161e 0x177c3c389391795) (w 0x330c11d85530686 0xba417581d31af2 0x17d42f9886f0af6 0x30e249ccb0f0c26)) (q (w 0x8c422985df083a 0x46c39e87230186 0x29943914bcb822e 0x177c2ec82310aa6) (w 0x2f645e584f107f6 0x164c56189390f0a 0x17d430086110c76 0x2964262857b161e))) (q (q (w 0x141c5478c6c8463 0x9346478bc304d2 0xd5411887508a0f 0x33c0b08da28463) (w 0x20544bf82f50eda 0x1dec3b8863f10c6 0x180422a8837124a 0x201c0ca8ce88bb3)) (q (w 0xdcc1d28c1912fe 0x249622a87ff0f9a 0xcb41fd82070bbd 0x107438d493989e2) (w 0x107470c82ee883b 0x18ec2c98939024a 0x30e42ec8925098a 0x74c65e834306be)))) (q (q (q (w 0x14142e0861d04ce 0x18042bd8833063a 0xafc58786110c26 0x9d4229412590de) (w 0x86c4c042ef93ae 0x30e42d9832d040e 0x1e5c5ec811d05de 0x14142e0861d106e)) (q (w 0x18442fa88330af6 0x107643782bf161e 0x18ec2c9811d1271 0xafc092841d098a) (w 0x15ec587886f0c02 0x4963af83550462 0x8c60cf8dcd0331 0x375a1aac2e90ead))) (q (q (w 0x45c3a5441d8252 0x17660cb8d5f0b2a 0x200a41bc11b0e31 0x24963fa8793094e) (w 0x379c2e38c290d99 0x127c3664939865a 0x1d92113cc33044e 0xc3448a4981824a)) (q (w 0x164c5d488130f32 0x158c38982bf0b9a 0x30bc4394a59904a 0x29641058215057e) (w 0x127c27884011866 0x26fc3cc4a598ea6 0x1eb423e883d1036 0x2c6c30e8a5905d2)))))))) (q (q (q (q (q (q (q (w 0x384423e874e94b3 0x1ef43e682e90f2e 0x124a52ccb1b14b2 0x1d4c25e860f15a6) (w 0x115460c871306aa 0x124e3a8898114b2 0x2084382803908b9 0x9ac6c581e50bde)) (q (w 0x158c27785cb0ba2 0x2f4a277c2bf104a 0x13bc25e84ed143a 0x38243ab88250ac6) (w 0x13bc709875689df 0x1d444c084930ed2 0x1cd2249c7691062 0xc12277c75908fa))) (q (q (w 0xaa644b89490552 0x131458d8e0b09dd 0x2522277c2bf03be 0xbce44b8d0705e6) (w 0x13be3b284ef1391 0x1d4a52cc129067d 0x13be174875109de 0x1d544a5822d14b1)) (q (w 0x8b64e482eb183a 0x8b42ec89010c75 0x141c17482bf098a 0x1d443a982bf098a) (w 0x49424984ef05d2 0x25242f386d8845b 0x8b6116875689df 0x17664a485e7100d)))) (q (q (q (w 0x1074397847d1841 0x18b4300863f05ea 0x28ec3e44a5989e2 0xe645104a658e96) (w 0x13142788bdd14ca 0x1d442628a590e96 0x29660928493045a 0x36e26280db0a0d)) (q (w 0x107623e841d0e49 0x21c419c82390265 0x184c31f82f5083a 0x2c6c475862d0c02) (w 0x8b424984c514b2 0x10760c482948473 0x1d54088897b1839 0x1d4a06dc75101b6))) (q (q (w 0x23606d8111011a 0x36e00781870779 0x2a7a0c3c1691a0d 0x124c0928765011a) (w 0x2363ab8239045a 0xafc0468a0d0ea1 0x28dc046811d1302 0x13c42008226845b)) (q (w 0x8b43a8811d098a 0x2363af808d1302 0x214a113cc811821 0x165444c86d908b2) (w 0xca410c86a8845b 0x29246524239865a 0x18ba22cc50f05fe 0x329415f8df11266))))) (q (q (q (q (w 0x21aa249c11d065a 0x124c15f86cd080e 0x1d4a249c11d065a 0x2cc407c45078186) (w 0xde4416450f94c6 0x139c04646d98b2e 0x21c62628dd490d7 0x341c44b81e70551)) (q (w 0x18ec0f785a28553 0x117c01c86c691d7 0x14042b0493388ba 0x158c09a85230a4a) (w 0x264c2e8819f0686 0x1961cc821f00ca 0x118a10fc1970ec5 0x201c1b985eb1652))) (q (q (w 0x264e58d87589303 0x29661b6845b1b61 0xef2532c811100d 0x27144d44a8f8886) (w 0x26745f949c584b2 0x201c0b785eb0872 0x17543ff4a9f92fe 0x16b46a94ac3863a)) (q (w 0x9042a78ad38bc2 0x2f0c56187909787 0x30cc1fd83fd153e 0x2b0e2e0886b09e2) (w 0x9040888e090681 0x3054561875310d6 0x2b4a561c86b09ce 0xcfa569c4f107f6)))) (q (q (q (w 0x343c17a8ad30222 0x2b0c1f687630a9e 0x17521f6c86b0482 0x1782561c769063a) (w 0x1d642ac88a103fa 0x2142569c2411aa6 0x15640d58bc3826a 0xfb43a987590102)) (q (w 0x21ac2738c150482 0x4441a8876887db 0x2f4e70488309797 0x2c6c5eec10d1025) (w 0x13c424f8a009843 0x320623e875898fb 0x1d4c1f687651842 0x33a643584e7182a))) (q (q (w 0x343e3aa8dc10ec5 0x64453e86911302 0x2b4e27883fb15a6 0xafc17a890f04d5) (w 0x2b4c0888341067e 0x21ac1208ce91586 0x21ac2738c150ea6 0x1e9c49b88029587)) (q (w 0x1c84094835095a7 0x24dc5fc41298f56 0x2b4c207812913c6 0x21ac22a84f109ce) (w 0x1d52094c86b1796 0x1f12569c11113c6 0x170c2864bcb88fa 0x17ac4aa863b06ae)))))) (q (q (q (q (q (w 0x1aec49985ef0bce 0x30cc278849f0d3e 0x1d944308bcb045a 0x37a1abcdd5183e) (w 0x208433b845d0072 0x9ac35685ef04a2 0x37e257810d093e 0x1d8a33bc0f307d2)) (q (w 0x1d643b08655045a 0xd5c3b286770eaa 0x2b0c094886b000e 0x139c60a875319d2) (w 0x28c43b4412990d6 0x4a41fe8a9f0eae 0x32042788c330b82 0xd5e08e8756845b))) (q (q (w 0xd5a116c129045a 0x12642d146558252 0x7ac4038c5502ea 0x3254320881101ba) (w 0x6443ab82fd1162 0x8b42e0812910d6 0x126444e87568933 0x8b62e08129045a)) (q (w 0x205401b843b1a7d 0x12664bf88071302 0x1ef43cc832f0f6e 0x4a4079886b0322) (w 0xabc3b4432f845a 0x19de4c087fe855f 0xb3c19482f5055d 0x99c157c4e708aa)))) (q (q (q (w 0xcbc08e832f0252 0x1a444c087a48d5b 0xca417a86d1178a 0x18b46ad82bf137e) (w 0x204622a860f0e26 0x228c34882a30ced 0x20443d587970da2 0xff4273849f0322)) (q (w 0x1ab41ab84f11866 0x8b4094886b065e 0x1a4466486d0865f 0x201c4c085e70872) (w 0xcbc24c8d0e86af 0x8b4079886b0322 0x1266003884a865f 0x99c094832f055e))) (q (q (w 0x4a41978499023a 0x1e5c3898d5a855f 0x17842ac879a8cef 0x1ab611585b1145a) (w 0x19fc356847d0f99 0x13c41fd86770186 0xabc08e84e708aa 0x8b4094886b0932)) (q (w 0x78c10b42af865e 0x127c167870b0652 0x37542e087571522 0x36d224ccc3309e2) (w 0x1e1404085590186 0x217a040c7ad0f32 0x30c33f81df042e 0x170424f86cd105e))))) (q (q (q (q (w 0x2a442788c331baa 0xcbc00384990102 0xabc4358129045a 0x20408e884a8103) (w 0x307c0948007065e 0x8e45098df08103 0x20464041298d9a 0xc0c6f940818caa)) (q (w 0x20d43c28813178e 0x15ec2bb86cd16ce 0x30cc282861d0aaa 0x13c41fe83fb1636) (w 0x21ac58d8765093e 0x2d343a942178102 0x2c6c10b87650aee 0x1e1210bc08110d6))) (q (q (w 0x21ac2bb83ed17ba 0x8b610b811d0102 0x30543a98c210ec9 0x1d5c116886b09ce) (w 0x1c3a10bc217023a 0x155427883fb16ce 0x1d5a116c5770af6 0x21ac116811d15a6)) (q (w 0x200a116c2170102 0x2e8c386808f1b4e 0x1fec280854b10aa 0x1e9c1da86971302) (w 0x30cc58d83fd093e 0xe640c8845509e2 0x11741b780de855f 0x37e086826b0bde)))) (q (q (q (w 0x139c197cc150ea5 0x30c5c643ed90d6 0x37c1f687990f0a 0x21ac11682af023a) (w 0x1d6410b808101e6 0xfbc052408188fa 0x15541208b670bb6 0x335c4ce40a58af6)) (q (w 0x25dc5fa84fd02de 0x11545e98c1881bf 0xcbc3ab42178102 0x85e43584e7042e) (w 0x183c32480df0ec5 0x12f422a8c190ec2 0x170425f84c3098a 0x2a343b240df8102))) (q (q (w 0x19fa116c0df042e 0x2bea061c7530186 0x2fd44bb86ab03d6 0xfb66f88238855f) (w 0x30c0ef84af0d9a 0x12bc15744998eca 0x8b406f84988cab 0x20426184bf042e)) (q (w 0x20cc60c40df90d6 0x85e06f808108aa 0xe9c1d1801506b5 0xdcc606828c845b) (w 0x1c04613822d08b6 0x131462e86ab0d7a 0x19de20484bf0986 0x584280854b0a81))))))) (q (q (q (q (q (q (w 0x116c1b9828d0ec6 0x10241e383a306da 0x187428287650cee 0x37c1268217000e) (w 0x1e5a10bc86b0102 0x1d5a2bbc5771066 0x85c19785770932 0x131443584e701be)) (q (w 0x37e04084bf0986 0x115460c8c910ea9 0x1d8a10bc081097a 0x19242e087610caa) (w 0x2c9c5fe432f8c1e 0x13f42cc83a719ae 0x10241b98bf512ee 0x21cc09a8cc68933))) (q (q (w 0x81c10782190342 0x26aa2bbc70b059e 0x15dc5418567026a 0x1f424c87630302) (w 0x1d9420482210e36 0x130c0c887550ec2 0x12f4435832f097e 0x20425f84c3098a)) (q (w 0x1f630780df042e 0x1d4c06182591055 0x12f406f807d0eaa 0x115460c886b0102) (w 0x1af462e407d8102 0x30e1d183c7045a 0x30c1b68373021d 0x1d5441987650812)))) (q (q (q (w 0x37c040886b000e 0x20460b807d0a0a 0x4741a8875680fb 0x305c03e811110d6) (w 0x4a203ecc810102 0xdcc4b14081895e 0x37e03e8e068187 0x2f52087c07d0e69)) (q (w 0x226c1524129818e 0x29412085591aa6 0x155c1af83ac814b 0xbb457f88be842f) (w 0xc5414a422184b2 0xcbe2ea8764854b 0x1d5c50e88890b79 0x30c407c8633019e))) (q (q (w 0x37c435832f0b82 0xcbe03e8197021e 0x253413081290f0d 0x22244d184431636) (w 0x16f43758793126e 0x1e141888a81122a 0x139c22a832f0f06 0x1f40cb80df10d6)) (q (w 0x37541ab8a208253 0xcbe61981910f56 0x21ac0c883570ed1 0x2943ac435181be) (w 0x30cc1fd83510eae 0x43c094832f09e2 0x2963b2886b01be 0x16543588c290d55))))) (q (q (q (q (w 0x29420087690552 0x4a406f84f11866 0x29403e821e814b 0x4a606f8754814b) (w 0x2ce210fc829100d 0x127c07f841300b2 0x5146a742a986f2 0x34c154414581fe)) (q (w 0x13c4619821f01f2 0x1adc436421f821e 0x171c1078dbd04d6 0x13c438582cf18fa) (w 0x43c414845d043e 0x65c3b180a50ea6 0x1b9c59440a580fa 0x3fc22d8b310026))) (q (q (w 0x31741da869101f2 0x64425784bf0986 0x43c05280df10d6 0x1f40cb87630ea6) (w 0x87e618810e814b 0x87c4d389a51369 0x21ac05280f9019e 0x404021421f821e)) (q (w 0x196c1008581077a 0x354c5fd86310c22 0xba41f3824110f6 0x334099885707f6) (w 0x1e643d382e903da 0x21ac27384550f56 0x10e05280df00fa 0x7b61748d3b07cd)))) (q (q (q (w 0xaa643580a50eae 0x13f44e28b250c5d 0x2fc09a87f5001e 0x139469d8a7f015a) (w 0xaa43dc82e914ee 0x149c021886b13b6 0xbcc63e4043814a 0x87c02180df0f56)) (q (w 0xd46a786668553 0x13bc07b84630ff2 0x102422f85eb0876 0x277c14d42f3881e) (w 0x2fc09a82f3019e 0x29dc69d8a7f015a 0x87c087819105d2 0x13c443580a513b6))) (q (q (w 0xbcc27787bc85e7 0x10e154821f0086 0x37c3d5835708b1 0x64410f80431866) (w 0x36f2154c10f10d6 0x18b2179c2bf0aba 0xbcc47d814b1352 0xc7c3008492865f)) (q (w 0x24e44a488971852 0x1eac15488710b2a 0x30cc07c80cf065e 0x21ac10f804309e2) (w 0x10e052810f01be 0x23ec0a588f50e2d 0x3062154c2590442 0x10e22a8043043e)))))) (q (q (q (q (q (w 0xa9210fcc0f0f79 0x23ec3db89290296 0x9640c8822104ae 0xcbe021876284af) (w 0x60469980cf043d 0x115412b832f0546 0x21ac02180df00fa 0x26bc316407d814a)) (q (w 0x33c15182f30ffe 0x43c03e82a901f2 0x21ac05281290086 0x10c1548c188087) (w 0x43c43584550252 0x10e0878117014a 0x1f61e783cd0a39 0x1d2c2168bf10865))) (q (q (w 0x96c40f85fe814b 0x37e3078d2505ca 0x43e5ec822b1ba5 0x4a62f98d010c5d) (w 0x9c412880d71489 0xb3c13580f9155e 0x95e60180fe843f 0x4a210fc2cf043e)) (q (w 0x54c0cb42a9826a 0x1ce2179cd4308fa 0x11ec39b874717ae 0xd464f7873c865f) (w 0xd5e092832f08f6 0x354c1178e2511dd 0x2f5c3c243cd86ae 0xf361e6876f0f6a)))) (q (q (q (w 0x13dc2f085b31b1d 0x17821e7c22f17ca 0xf3c19e8201168e 0x21ec117861117ca) (w 0x1c0c3d643e785d2 0xf9c3b787990f6e 0x4941ab83cd17b2 0x1fa4271878c86af)) (q (w 0x1fe21f3c7770f42 0x31dc3c3441394a6 0x1dac3c187910f1e 0x1cdc5eb8746885b) (w 0x11665eb87c48867 0x2dcc20944938ee2 0x1db41b980d912c6 0x383c3d144138ef6))) (q (q (w 0x10cc2098bd70fe6 0xf9c216849308f6 0x31dc3a343e78086 0x1cfc39b873b0e92) (w 0xdcc17e8c968827 0x10b63bd876d0ee2 0x1e8a219c2fd16c1 0x10cc3d281151556)) (q (w 0x104c15f8a25085a 0xf9c046847b13f2 0xd5c1f38bd903be 0x49623c812486af) (w 0x388c3a9435786ae 0x11e404643e78ea2 0x10ce23d808c885b 0x157a249c9ef0f31))))) (q (q (q (q (w 0x1cda092c357024a 0x1ce439f8c7b0922 0x49423c84331c5e 0x2b6c3b74357811a) (w 0x124638187628867 0x11e41ab84330eb2 0x38a21abc08d024a 0x18c41ab879905d6)) (q (w 0x18a42fa86110be6 0xd5e04681250af6 0x1edc3d687030e79 0xba423d876f0f32) (w 0x15ec23c863106ae 0x13e21abc08d024a 0x81c25e8e2717b6 0xca40888b6b10c6))) (q (q (w 0x180431882bf05fa 0x12662bd86290c22 0x1d52277c34311e1 0x2340928e2f0932) (w 0x444713449986ae 0xbf45b58329040e 0x15de1b988f08abf 0x1db43d2879b0e76)) (q (w 0xbbc1a18c390abe 0xd5c24c8b6d08f6 0xafc2fa861108f2 0x15ec04686310c52) (w 0x10ec582408d824a 0x1d7a092c807102a 0x184471443578086 0x2c3c17585f30bea)))) (q (q (q (w 0x1cf424cc57b10de 0x2b7465e432f865e 0x1eb43c2837300ce 0xcbc3a883cd0932) (w 0x1d5a197c35708f6 0xcbc5fd815d82ba 0xdcc277455f811a 0x17d43d6873d05de)) (q (w 0x21bc587843305d2 0xcbc23d855f0af6 0x12641e6432f86ae 0xf361ab832f0f6e) (w 0x8bc1e682e9159d 0x23419787b71aa6 0xd0c2bb8758865f 0x10ce4868cc2879b))) (q (q (w 0x1cd421983cd0ec5 0x2c3c2f985f50ea2 0x11ec1f3857b10de 0x2d1450343e786ae) (w 0x64a219c4bd0992 0x10cc5a2832b0586 0x49425e84c90c72 0x25dc0ef859f0a22)) (q (w 0x2f6427e8cd5108e 0x1cfc3a487471ad2 0xf9c23d832f0502 0x2363a88357011a) (w 0x2be44fa86631a51 0x33544bb813b069e 0x296a092c3c109fa 0x298c07e835b01ae))))))))) (q (q (q (q (q (q (q (q (w 0x2a841e08125022a 0xdcc0338bed0aee 0x4540ef8aaa8327 0x1c0c987c517b2) (w 0x126655a87c68867 0x1d440468a250866 0x2361ab83e7065e 0x1d4439a83cd0931)) (q (w 0x21bc58785f505de 0xf9c23d808d0af6 0xd5c23c8357065e 0xfec51988d2811b) (w 0x1ef2177c4f909f6 0x1ed43c28957094e 0x2dec3c9432f8f72 0x1e5c5eb87f8879b))) (q (q (w 0xf9c4ab876087cf 0xcbe1978395079a 0xcbc1cac4590f0d 0x1e445eb87f2865f) (w 0xcbe3a8808d065e 0xbba1e6c3130a51 0x165425e8bf30cda 0x11ec3a5838d0bb2)) (q (w 0x1cfa177c3cd0086 0xa12177c2ef08f6 0x13ec0b583b50dae 0xf041f48bf30a6a) (w 0x15dc5f68aa10686 0x1d642ca8c2906e6 0xbbc079838d0eca 0xcbc3b18757079a)))) (q (q (q (w 0x1d441ab808d0ac2 0xbd4097833c850b 0x26c431e82071376 0x220a177c83d0b2a) (w 0xcbe1748a3b0222 0x270c17a812f1bad 0x1f342ca89b10c7a 0x1d943a882ef065e)) (q (w 0x158c300883b0c3a 0x21ec23d82e90c62 0xbbe0468357050a 0x1e94067894b1015) (w 0xa9c2c48c7301f6 0x1dec3e3874900ce 0xba4318847b05de 0x2ea2142c28506ae))) (q (q (w 0xa143ab42ef907e 0x1db41268d92850b 0x1e042c987131752 0x1df43bc895717ea) (w 0x23414287710ed6 0x255c253874e865f 0x11ec3a3874b0e72 0x494492438d872a)) (q (w 0x4fc3a941258fea 0x6433186c106b6 0x8740ce819f02d6 0x15dc55083c1024a) (w 0x1c1b9806717da 0x234197838d072a 0x1db2092c28506ae 0x11ec5d4873712c6))))) (q (q (q (q (w 0x2fd43c08593107e 0x1df43bc837312ae 0xbbc3a7432f8ee2 0x104c42389570b26) (w 0xbbe3a3874b0e7e 0x1c1c196821d0b49 0x5944fa865f0586 0x25dc09d834f15f2)) (q (w 0x45427e8cd517ea 0x2fb42bb8aa10ec2 0x1c1b9819300ce 0xafc5558d6c8277) (w 0x454195832d1a12 0x1f243e2821d09fa 0xcbc23d82ef0276 0xa141ab808d024a))) (q (q (w 0xd6c59886c0811b 0xf0408a8a6301fa 0x1d4403385771542 0x141400383730c3e) (w 0xa141ab808d0eb2 0xd0c4eb408d8ec6 0x1b6c68f8410824b 0x159c36686ab19fa)) (q (w 0x4ee2e685cf0ad2 0x2320c9c61f06ad 0x12046c35708f2 0x19e43a74005822a) (w 0xbbe23d8356850b 0xcbe1268a4d13f9 0x24c3ac8b590e35 0x174c0b085b3040a)))) (q (q (q (w 0x319c14682f51aa6 0x99c120824d01b2 0x354c04187548127 0x24c13380f308aa) (w 0x24bc088881a8127 0xe3604680930ea6 0x1d52041c0830f05 0x11541c6808303da)) (q (w 0x64c0498d5301e6 0xd5c23c8357011a 0x317c64640838eae 0x2052049c24d065e) (w 0x1e9a197cbf50c72 0x37e41c6c79b12ae 0x1e4a049c0930ed2 0x13541cac78712ae))) (q (q (w 0x3cc2dd80d9111a 0xe544768a76879b 0x24c1e68973071a 0x1d8407983570b76) (w 0x64c046835708f2 0x260a041c7570106 0x4c41b54093943e 0xdcc594832e86d7)) (q (w 0x8644d8438d89fa 0x30a41bd8c3d197e 0x165444c86d912b2 0x325a1cac2ff05f2) (w 0xf3606c82fd1aae 0x18ec1bd85e91931 0xbfc17c8959105a 0x117454c8abe87cf)))))) (q (q (q (q (q (w 0x30f2208c52d08c6 0x2564416837b1a32 0x104e17f82f90c72 0x107e20b841f0779) (w 0x36ca219c11516fd 0xd5c18e813106d6 0x2eba098c08d0106 0x117c410843b18b2)) (q (w 0x34c32f8dec86d7 0x1044299837b06d6 0xbe427e83cd07ce 0x37bc0a2436b85fe) (w 0xf34209836b0002 0x32da1b5c43309fa 0x2fb4197838d1532 0xe3602e8ad6865f))) (q (q (w 0x1d62197c373065e 0x64419783e788f2 0x23ec09a88f8865f 0xcac19482bf0586) (w 0x167c2648755022a 0x1d645fa8a650b42 0xdac19784fd0ea6 0xd5c09883cd0322)) (q (w 0x11e404681930106 0x30da098c76106ae 0xcbe4ac882d06f6 0x5121b5c43b17fd) (w 0x94402b44119b96 0x15c208832e80af 0x20b41bd81730d2a 0x15e27e8d0912b2)))) (q (q (q (w 0xcbe1b98bed1971 0x20c208cbbb0325 0x164c5d487548827 0x2340c8871300ae) (w 0x104c3b480830326 0x1d4c110875480af 0x104c02b87691062 0x2ed40504057811a)) (q (w 0x47c3aa871b1752 0xc9c19482070222 0x1c4c6c882bf07a6 0x1da430788251062) (w 0x20c0c980571776 0x1d9202bc7610262 0x8861e68191072a 0xdec09d8a7118a5))) (q (q (w 0x255c61489591576 0x1d942ca86d91132 0xf340c880430442 0x87e08a821e8277) (w 0x4c402b813b0ec1 0x15e04680830326 0x26a041c1ff161d 0xa1c29a409b8626)) (q (w 0x15bc4d84131927e 0x30f434782190d56 0x26c3ab413b82e6 0x26e1ab87690106) (w 0x319c40a8639127d 0xe9a0ffc37301b2 0x1aac32b840500ba 0x18f40f381730d1e))))) (q (q (q (q (w 0x30a45f985350bca 0x1d942ca83e9187e 0xdcc5f6809b03fe 0xd5c1f380830322) (w 0x24fc31c84628137 0x1d4a0b9c0d9192e 0x26c3ab81ff9432 0x88623c87ac8137)) (q (w 0x23402b809b0325 0x36242c386f68137 0x370a143c803104a 0x1a4c5fe4313849e) (w 0x133c20286e3074e 0x17ac21c8533180e 0xe561b988151306 0xd241e9c05d0749))) (q (q (w 0x83c6c2887c8693 0x141410f4413835a 0xbfc09d421f8322 0x23410f80568867) (w 0x195a10fc1930136 0x133c60386e10692 0x24fc231843907ca 0xdcc06c8979167e)) (q (w 0x165c1ca434997da 0xe561b9893f0b32 0x2b415f855d0651 0xe5406781151a96) (w 0x10c1a482870ea6 0xa1e1ab80830322 0xf9a1cac1530ea5 0x4ea143c357050e)))) (q (q (q (w 0x116c2098d071522 0x4ee2ca8c2906f2 0x207426582f90865 0x14d429785e51a8a) (w 0x30fc6148bbd0276 0xa1c1e687650b2a 0x14140c8861d043e 0x26c04680570106)) (q (w 0xa2a02bc7630326 0x2d72046c8a9160e 0x10c701409b85fa 0x279c3fc413b80ae) (w 0x4ec02b8abd1a42 0xf3c19e421f86ae 0xa1e174887b045e 0xcf63b78c730f59))) (q (q (w 0x87c5ae82f5050e 0xbbc1a88bd900ae 0xcf210fc13b06ae 0xd445fd821f0a32) (w 0x87e09d835705de 0x87c0aec15d0925 0x87e09d835717f6 0xa1e1ab8abd0e9d)) (q (w 0x1cfc02f84bd1689 0x4542e087370e8e 0xa1c02fc2fd0652 0xa0418c89f9057e) (w 0xc7409d835705de 0x28941ab4287843e 0x1db455a879a8633 0x229c27c43cd8e76))))))) (q (q (q (q (q (q (w 0xe4420c83f10bc2 0x17e415f8af10012 0x2b346b085430c52 0x6142d684551ad6) (w 0x77c25e8004879f 0xfc60338758800b 0xbd414e80cf01fa 0x1f12219c1110652)) (q (w 0x10cc27c8005156a 0x18b42eb82bf0ea2 0x1d62002c1850c52 0xdb41a1875111e2) (w 0x17cc2fa854508a6 0x6140c983cf000a 0x15c5fd8bd90b5a 0xa1c18c83cd04b2))) (q (q (w 0x4ec1ab82ef043e 0xcf44f78356800b 0x2fec177835102ba 0xc620aec3570276) (w 0xbbc4fc82bf00be 0x17e0ae813b06ae 0x61412c82bf1945 0x15146f4800e843f)) (q (w 0x18c462786110b02 0x16b40c2821f0c5a 0x17c1e6873517b2 0x1405f80c502ba) (w 0x16177813b00ae 0x17e09d82a70ead 0x57609a821d1959 0x1e0210fc41100bd)))) (q (q (q (w 0xcb2143c76d1ae2 0xc6615f811514a2 0x2a24401815d0f99 0x17c00283191062) (w 0x4ec10f82870326 0x245c32f415d80ae 0xcf608a8a0c850f 0xafc55a83518f92)) (q (w 0x2b2c6e78198879b 0x45410e82d30586 0x4d455a87c906a2 0x5743a883cd04fe) (w 0x15c293821f0326 0x57602f80050276 0xa1c12c818919e5 0x2ef440d80d30eda))) (q (q (w 0x1dc43be802f022a 0x298c6c6421f944e 0x62408a8bbd19e6 0x1e6c3e4800f04b2) (w 0x87c6898bbb156a 0x57405f80c50e6a 0x4ec02b800500be 0x161ab847905de)) (q (w 0xbbc39e866d125d 0x10e002813b0086 0x1d5c6998c7f125d 0x10c002813b00ae) (w 0x43c20c8b988087 0x11545fd854f17b2 0x1409d835700ae 0x23617e808c80bf))))) (q (q (q (q (w 0x4542db8c930651 0xafc3b4860f117e 0x10c09d8057146e 0x8642d1410f8326) (w 0x1a5c5b586990e12 0x9e40ba82bf0d1e 0xec125825303d6 0xa3c14580910996)) (q (w 0x43c17e88b1192e 0x4ec02b852701b2 0x64c02180050322 0x326c69187aa821f) (w 0xbb417288ff117e 0xbbe17a8b6082bb 0x1eaa0aec2bf02ba 0xd460ae883114be))) (q (q (w 0x35c1e6c0d3050d 0x1e9c08a8bbd1bce 0xbbc64d43cf8f36 0xbb417288ff079e) (w 0x43c1a88b1f057e 0x17c002813b00ae 0x1eaa087c1930086 0x5744188bbd1b6e)) (q (w 0xd460c08c9a82bb 0xf365de83cd1be1 0x3c1e7802f022a 0xbd417f83510f36) (w 0x1e6c14386a086a3 0x34c169820f0546 0xca419580cf01ae 0xe6e08a8bbd0736)))) (q (q (q (w 0x2eec0ae83510eca 0x64c08780bf018a 0x1409d805700be 0x161ab84790086) (w 0x10e317851b04f9 0x1409d835516a1 0x162406d81ba80bf 0x18c430986110b0e)) (q (w 0x1d5c28082e910f6 0x4ec02f80bf018a 0x4aa02fc057000a 0x14042a3857b1ac6) (w 0x43e5dd873481b7 0x5761ab805f08f6 0x1db412c81851945 0xc640c943518e6e))) (q (q (w 0x1423d80db06a2 0x22fc15f815d00ae 0x36e1ab805f0276 0x1cd40338a51033d) (w 0x21bc13f81350ea2 0x17c09d847b01b6 0x31d206dc00506ae 0x1cec00781851346)) (q (w 0x9cc45f8751156a 0x2fc02b80050a02 0x87a139c13b018a 0x9cc4378193156a) (w 0x4ec23d80db02ba 0x15c002835700be 0x7e40d2405f8eb2 0x23fc0dd89851032)))))) (q (q (q (q (q (w 0x36e12e825b001e 0x17c09d8a190ead 0x454579415d800a 0xb9447f810f0e76) (w 0x14042a5808f057e 0x2e346cb804302a6 0x36c1ab815d08f6 0x23c09d81531766)) (q (w 0x140402f854b1bd6 0x17fa021c057000a 0x54c06d851f0c4e 0x36e280854b011e) (w 0x81c38c806f0349 0x43e19483270232 0xa3c22d8d951859 0x1a3c0468175121e))) (q (q (w 0x43c16982c30d32 0x29414282fd10fa 0x54c1338191000e 0x152c2938bbb005e) (w 0x2360c18bb30686 0xe6c17f83cd15e5 0x1cec3d387ab022a 0x60c06d80ad011a)) (q (w 0x2fc228800f005e 0x37ac04180df0086 0x147c2b18bb3011e 0x11ec2a5850102a6) (w 0x141ab805f0276 0x68a046c15d00ae 0x29608a82bf11ce 0x294056809b0f35)))) (q (q (q (w 0x10c05f800f0306 0x1cfc11080df0f9a 0x286428f847b011a 0x23c09d81531766) (w 0x17c2a580831bd6 0x15c002850106ae 0x15c179842c8087 0x892002c043000a)) (q (w 0x3144d0404394aa 0x17e06780fa80af 0x662041c5ab139d 0x58c670408d8026) (w 0xf6c2f5845c811f 0x1340c540a595f2 0x1d7206dc53f0a7a 0x143d840df800e))) (q (q (w 0x2b941d3410f8f5e 0x11b43ae411981fa 0x333a0aec0050277 0x9ac018805d049a) (w 0x1d6a0c9c0f901fe 0xc407f421f800a 0x1d2c2ca85ca8443 0x1c6a139c74f0e92)) (q (w 0xa72142c757023e 0xac431642f3809a 0x6ea082c611020a 0x3fa158c94b154a) (w 0x293c3b843198e3a 0x18b218cc3190e4a 0x11ac1c982b105d6 0x3405a81030172))))) (q (q (q (q (w 0x184444983bb020a 0x2d62698473088e 0x2e63c480070f15 0x1d72081c007043d) (w 0xce205ac103016a 0x196c14a410590ce 0x252c19c8d510492 0x29fc12c82e902ae)) (q (w 0x135c184424993ca 0x40c09d875a8563 0x34f40768ab086a3 0x4221aac25909ca) (w 0x3b414b80bb0616 0x2efa1abc2610892 0x30142ad80ff03ae 0x44423986310b12))) (q (q (w 0x2ac4198833313c6 0xe4e4f18b85052e 0x18b419888891391 0x278c1c9839b8bee) (w 0x97c14881048727 0xce415e8866820b 0x68402880f68523 0xccc14981d783ae)) (q (w 0x44431582911296 0x33c05a810713c6 0xd2c4b74105820a 0xa4c0eb86308523) (w 0x184c43383391296 0x33c4f18111020a 0x4161c980b506ae 0x1e1a0ebc26b0e3d)))) (q (q (q (w 0x3dc0eb806304d6 0x75e1a58a7a81ef 0xa54125847301ed 0xafc19889c902f2) (w 0x32c1c980cf020a 0x278c4f2811106aa 0x244a07bc3510896 0x4161998867066a)) (q (w 0x162439f82910e8d 0x6840ee805100f6 0x18f200dc14d0036 0x1d240eec5951a0a) (w 0x252c00d81610302 0x6e3a5833905ea 0x278c077839b10e9 0x6e00d874e8523))) (q (q (w 0x254c00d8c050c61 0x41c08289e50e32 0xd5c148800f13c6 0xd4422583550196) (w 0x9ca00dc0b501ee 0x1cfc4e3896f16d2 0x684028807b0042 0x1c643a5826f026a)) (q (w 0x1d1c0eb87488043 0x15642aa854f0e7e 0x313412585630042 0x27240bc82951896) (w 0x254c00d82bf0662 0x41c082873913ca 0xd5c148800f13c6 0xd4422583550196)))))))) (q (q (q (q (q (q (w 0xd4200dc0b501ee 0x6e00d802181be 0x233207bc7611886 0xafc318844d0ac6) (w 0x1de4082c34b112a 0xd4407b876b0ee2 0x1c6a07bc01b054e 0x41e13980f90226)) (q (w 0x75e2808de30a89 0x2d3c23580cf020d 0x9c41a18135005a 0x15846bc8563112a) (w 0xb8c175808b03ae 0xfac0428883057e 0x13e41fd841b07de 0x112c06589530562))) (q (q (w 0xd4400d80f70492 0xb601084d7076e 0x1d2c4dd89c712a1 0xc5c437408b8e9e) (w 0x1cdc3a4808b0af6 0x1c7445b87708117 0x22c083c0ff0197 0x22e097811109ee)) (q (w 0x1c643a589c700c9 0x41c137c7370e7e 0x444097808b1ba2 0x9240108953005a) (w 0x492016c01b01ee 0xafc1388895026a 0xb41de85870c62 0x1d4c1a880f7016a)))) (q (q (q (w 0x6e00d80f70492 0xb606783f101f5 0x6e01084730035 0x1f8c39389971085) (w 0x31344b84021800e 0x81c3ad80210ac6 0x11d4337830f067e 0x139c22b89e313ca)) (q (w 0x6c23d801b025a 0x8616388168037 0x22e16b82df0d65 0x2d6263859b0c81) (w 0x322a07bc2dd1025 0x1e52092c17106f6 0x13644fb4249859e 0x3594026858c84e7))) (q (q (w 0xcc01a8532809b 0x2ea148ca9901fa 0x2ee224826101da 0xa9e3cf80070f39) (w 0x43c158c0070f61 0x1962068064821f 0xaf635186fd0af1 0x3c218bc4071409)) (q (w 0x13244034331815e 0x143e843338872 0xb441934335800e 0xd5e2bd8b2c86ab) (w 0x13321bdc3c708fd 0xbf404843939072 0xeee08e8b088737 0xe4a1e6c5870a45))))) (q (q (q (q (w 0xddc29a43cf8b3e 0x2c2c49f417182e2 0x27aa1f8c59516ca 0x2954111441185ba) (w 0x10ce1808aba885b 0xdf6298837d0a5d 0x180c17e88e916d5 0x116601980fa88af)) (q (w 0xd0223fc88b0a19 0x2e6a19dc33b110a 0x50e49682db0286 0x21ca249c1cd1321) (w 0x129416582df0cd2 0x123422e44998972 0x9644d0445d8872 0x199422282ba894f))) (q (q (w 0x135630a8e1689a7 0x139668e859b109d 0x1a8c40782df0c49 0x26f4024897c89df) (w 0x12644b5404984b2 0x12662b2860318a2 0xb7c25284b910e5 0x15419742df8596)) (q (w 0xe2c041432f80ba 0x13de10e8c408107 0xd52288c57d0a39 0x9345bc4355843a) (w 0x15401b80fc8a33 0x12f403381188a37 0x72c0e1832c8a53 0x157602a89108ab7)))) (q (q (q (w 0x9c22afc5010a81 0xf7c363456185ba 0x15be571828a8ad3 0x2dd22bcc3c106b5) (w 0x6fc138458185d2 0x25d423145a38382 0x2622d2c0d91822 0x30d45f740998406)) (q (w 0x31e00480c68407 0xfc629a816107e1 0x35422d9c253011d 0x2622ddc22f1392) (w 0x15432c409987ee 0x11ec05c45bd80ba 0x1341c840b988ea 0xbf431e45c79aca))) (q (q (w 0x17565a98cd28ba7 0x20a155c2530555 0x23ac31f40838a8e 0x18ec1f083a28baf) (w 0xe021f0c4c707fa 0x17661d183a9006a 0xa62314c1231611 0x85a130c26101da)) (q (w 0x340a32ac075070a 0x7142894245848a 0x31e00680c68a27 0x29f232dc1c10655) (w 0xd9c54d466395c2 0x2eb410088b486cf 0x16fa336c60f0c9a 0x55c5c4466f8402)))))) (q (q (q (q (q (w 0x3a33bc9b5017a 0x19e6057801d007e 0x280a052c3d90149 0x6840e7c2ad039e) (w 0x1a5e43480fe8cff 0x1bc2065c0cb01f5 0x76c47d46ad8712 0x152428081570a3e)) (q (w 0x18de28081570c6e 0x259435bc2010539 0xab452f46c7830a 0xab405b880a855b) (w 0x2bc40540b38166 0x17fc15982b714be 0x2ce12c85010166 0x18da05bc2d70f5d))) (q (q (w 0x147c0ed827d017e 0x14040c281bb02ae 0x2e059800b04b2 0x2c12c80af0531) (w 0x147c0ed827c855b 0x268c0dd463782ae 0x14fc15686370daf 0x96428080b30016)) (q (w 0x2ce6ec875c8017 0xa433886ad001d 0x14040ab86370a42 0xef2156c00b04b2) (w 0x17fc2218c390a22 0xe44025829d056e 0x2cac0dd82590a76 0x16ac0598501159a)))) (q (q (q (w 0x14ee0ac800e8a23 0x247400746db8312 0x1b6e0c486db0dc7 0x140400585110a82) (w 0x56437145118166 0x1b6c29f46e3801e 0x1b6e059800b0a02 0x55c31b84510a41)) (q (w 0x257c32283150bfe 0x150402586c7053a 0x96428086e30312 0x114636d80b30016) (w 0x14443568361001d 0x2c28086db08a2 0x140400586e288a3 0x1ab61c786f08a23))) (q (q (w 0xef417285ab0b1d 0x2aa41b2827d0a3e 0x16ae280800f0052 0x18642d5853b0a41) (w 0x14f40c282ad0376 0x144400582590a82 0x14ee28084510d5a 0x61409586270b1d)) (q (w 0x186422381bb0bfe 0x19c41b2827d077a 0x3c0ac85210a3e 0x14440058259055a) (w 0xe2c1c385010d5a 0x186a005c4510a76 0xadc2c58587062a 0x151c3b242ad8772))))) (q (q (q (w 0x111c46c42b78016 0xef41b283cc8773 0x98400743cd82b2 0x14041dc83cd088f) (w 0xe3c005853904b2 0x14e464d44518716 0xa1408345118016 0x11942ff410784de)) (q (w 0x144412c8501055a 0x5641b2852284df 0x14e4280826f088e 0x148a137c38f0016) (w 0x26844f6802916ea 0x14041308a3502b2 0x2c29c854704b2 0xa62014c45104de))) (q (w 0x3c612c895d01e2 0x1a7c598843908c1 0x10141ff86bb0d82 0x32b455080190af2) (w 0x2422137c21d11e2 0xa5414c894b015e 0x1d0413787af01e2 0xab63e7836d04b2)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,16980287575),(3,712789),(5,1044962122512392373),(11,76775645027646455489609894),(13,139103321989303),(16,172880058983147226134990868334546285281284),(18,98967322140813),(20,8523427204579336839349),(21,954875284611965093),(22,109961296551961),(33,33852062992223840661471248),(36,1148524020133961863),(38,1148550411634647175),(43,1031441424804364421),(47,10133643272),(48,92368640671769),(50,72543998542330374161506321),(52,1148524019999645856),(62,1044961022799651021),(64,34155733477830425617817632),(65,1085494519158989007),(66,900812294652559497),(67,1080987069898621072),(68,1144014922813980820),(69,567522276753776686),(70,216195324652363781),(71,17531453724441157293981700),(72,572017629976780822),(73,3800421132488084480022),(76,16040190086),(77,70126220505415531740192793),(82,56630687965263),(86,1031427681043259561),(88,619038331810757203084573065396),(89,1753300),(90,572019281593229374),(91,954868682508107837),(92,123707138973748),(93,968374535534575763),(97,9408303396187145691161),(99,98966248267911),(101,7379454317793766481942),(102,139653010940118),(109,71939646596776408078729384),(111,1753173),(115,968373436022988947),(120,64684873977782246000754834),(122,1835093),(123,8389058613),(128,1085478022457639057),(129,2072663),(130,1139466236766789685),(131,72543998686488999322910864),(133,1148518514588811287),(135,139102583783488),(140,549710364953505967435875033096),(146,463918594066161671),(147,4362584112),(148,1139540463330959396),(149,8892375605650314879142),(152,4058747614811174461495),(157,15101239382),(161,563012082606710829),(162,3726683684792017559557),(174,16980386005),(184,495452588758982663),(185,4685936913317299150873),(195,4685981958111276490793),(198,8486358058452854882472),(201,3173168776439746789401),(203,1139537711398584407),(216,571992890965155888),(217,4648867771589467684908),(227,572024227247915055),(231,12819341489),(233,76473450461726243993059496),(234,495452588557590569),(235,71939609694265668510605484),(238,572019281995743270),(244,30239925592079),(246,9335137974922383892649),(251,14905541237437054328885),(255,1139536612759511092),(257,2068956826090948387987620001529860),(260,1819489987276906528),(262,3578961118363446878225),(267,69218862422772157221511304),(271,16979255380),(272,17593863954439),(275,38387490341792246518718486),(278,97926681115946059326627910),(280,88859811120687052333850660),(284,14905478154053365456928),(285,132504104681649),(290,8892402629996791210129),(292,1135006070465896509),(299,270245116848054277),(304,118209782268051),(305,1139534964633067667),(306,572010484829044787),(311,2292159899517731792384847042125849),(313,1148557008301646014),(321,7423676388582859890083266424193084),(322,105562780213273),(323,14942191480071398768646),(328,3800484196624749502471),(337,1040432131384615062),(338,1148518522240204966),(339,117661972742198),(340,1139540463331876917),(341,4501284810151336271898),(342,2386468328758184156253059642151086563091095593),(343,2555860939762476901350322098241609),(344,117660629770304),(347,1040457420286369904),(348,100067639189659),(349,124258908332187),(350,37480722248663321169739820),(367,68724711727150),(375,105007723020313),(376,1148555906575147156),(377,7342659925882862485639),(388,1085491220154278048),(390,140200686117036),(393,4362559541),(394,140200551833772),(395,508967237811183693),(396,900812294114770969),(397,1144019871287713966),(402,508942494772543496),(407,255045269985431156331758428169),(408,963853893275656326),(409,572013783632502857),(410,139103254085719),(413,869298094659117216),(414,508942496047636505),(420,38084963779533401053650969),(424,16980385876),(425,10773348929249242054660),(426,4612194960923569856553),(427,1139543212379906212),(432,8560320698774204096645),(435,1031442526463230085),(437,51682885181459),(445,5167980614),(446,98531513046213137300832328),(449,1085494518957596873),(454,454903699236659205),(457,3542202753600629358668),(458,125905424130100),(461,572017630178107414),(462,508966136890007593),(464,1085493419445690537),(469,954878033323925636),(474,224306412503116),(476,1139534965237276850),(477,572010483352567863),(486,76473007717344430653874309),(487,314470321470442572765213671500),(489,328801260268625925),(496,4686022487208381456452),(497,38387453479846891496267846),(499,15101239368),(500,572019280922140745),(502,14905478154053029838880),(504,453124442385416930754709610566),(520,563012082606710825),(521,2576173062949718056368412178260015),(522,572019282331172911),(526,1040435979809603719),(527,132505782591689),(531,22541666271239),(534,19344953156848290564997136),(535,1148544911525994671),(537,69826370822199),(543,14757823148216879308818),(547,968374536339767428),(555,4686036006802416959543),(556,21442154643463),(558,6107619398),(575,1139514066596544580),(577,2361467000100808409132),(584,8485894127209840713753),(585,1031448572636569773),(588,69827377897573),(595,1031424932129702021),(616,4649007398023202455628),(617,8338887690853832376467),(618,1148542164492001458),(624,123160269340877),(625,55529028624425),(626,572025879736737840),(628,1085497268072390852),(631,1012672735568818532255474860078),(635,4169459609948582846505),(639,1085493417432424617),(643,117108257234996),(644,454917993894920229),(647,1842020079102066713),(649,486444289657118765),(652,562985691240636452),(653,328784215422476295),(660,532377689003484988348226076697),(685,59927746158624),(686,328793011515498503),(687,1044962122512515238),(688,8389042212),(692,30831113686912801507434502),(695,38083524775852071021019158),(699,3800421132488487018521),(700,11953940565911451246596),(704,8855504620655411175605),(710,1148550411634647206),(712,76171219038349435975631020),(721,3557171245),(722,70126220951275744616964121),(729,16624611785777595736539140),(733,1139543212245393585),(734,1787969185918369801),(739,77077913371533560258347208),(745,572024230267854903),(746,1148557008570015937),(747,110621398517234025747955790),(748,98531217821736868141146180),(764,124808865546388),(766,116011228913830),(771,68726724984891),(774,980486898678163469707078221865),(780,1017933926738911410),(783,15101239320),(784,140204712665140),(788,4685909879624235933721),(794,33854018585804027250196524),(795,70126147164347284642439316),(804,1148555360108077278),(809,213856219611140),(810,69218862422775455957721223),(811,216055242866692),(812,218254266122244),(813,292768064733552672),(814,213858904293420),(815,222652312633348),(816,3318039),(817,14610393316862055751712),(818,959366236768223379),(819,21762140573662811898560516),(820,572024230469533743),(821,3350793),(822,17114833118),(823,1144046262788145343),(824,70126147164364328548991125),(826,3252503),(827,77077470433476616742158483),(828,10134659209),(829,3350807),(830,12483657775),(831,7047507509406495703176),(832,77077507372001861825790112),(834,3219749),(835,3252517),(837,3350821),(838,3186983),(840,3252519),(841,3285287),(843,247727118711201797),(844,216057927548972),(845,14646976032994075500562),(846,217707194990636),(847,213861052039244),(848,222105241501740),(849,224854020571180),(852,1819489987813892140),(853,216060075294796),(854,8560329705974398378119),(855,33551455035462749084246022),(857,4648867771589669011500),(859,8818367923833254756502),(860,1040435979809554582),(862,3252549),(863,3318085),(865,3187015),(868,3318087),(870,222657145061452),(871,1148555358832697527),(872,217709342736460),(873,224307217989731),(874,216060880781411),(875,1076462577805312172),(876,508963389520404559),(878,69827377356839),(881,70126147164364877029589126),(882,3318111),(886,1639378441399468076),(887,3187055),(889,59380406329385),(892,1148557008100139191),(895,2213848004917117108228),(897,3800421132487614603289),(898,2213848004917117394950),(904,8892402627798036652237),(905,17114833069),(906,1139548160786202828),(907,1148518522240204950),(1027,463922444504809545),(1028,463924093772251215),(1029,104465887043734),(1030,69827377741886),(1031,37783101318059662709833774),(1033,4026982453),(1034,463922444504735766),(1035,21103522817663573781386730943262277636),(1037,47832447057945),(1038,572024230469492798),(1040,51682885394454),(1041,34088551882774),(1042,17114833132),(1043,131407545245776),(1046,60480052568134),(1048,17114833084),(1051,684626314707345432),(1056,123705326469192),(1057,84119082680392),(1058,1148555360108077246),(1060,1148518521837527190),(1062,8560329705974398525606),(1063,69827377872990),(1064,3691421732),(1065,572017632124526614),(1068,279805279438555332391464910852),(1069,62129655373872),(1070,69827377872958),(1074,1148557008704381135),(1076,30240126607365),(1079,139104396026044),(1081,3320765255823988736044),(1082,968374537145360519),(1083,117110606307475),(1084,100617260548159),(1085,139104999710901),(1086,572019282331312175),(1087,40133852315655),(1088,55530236583941),(1091,571992890495336480),(1092,855784546259771542),(1095,9335137999664684245200),(1096,116010759012502),(1097,1139534415481462938),(1098,46733808074805),(1099,572019281996005438),(1103,100615582834820),(1104,8892235973167320187033),(1106,55529364168745),(1108,571992890495352870),(1109,8560320698775009566884),(1110,201766424133708),(1111,33854018585810625662386222),(1113,572008834085085222),(1115,900803498021822473),(1116,3320765255821304053764),(1117,2140029502323630850052),(1118,76171182117838041390874820),(1119,139100905971886),(1120,32989040255012),(1121,237713202851774116047855476780),(1122,68726255132717),(1123,572010484829143110),(1124,34088551882790),(1125,454910296507981865),(1126,59380406575172),(1127,68726724984883),(1128,1126024165750956215),(1130,574473998380395573308752715798),(1131,571992890495377446),(1133,8412616123095850721344),(1134,1085498367650955437),(1135,77078319244940828349309135),(1136,140204578291884),(1137,4685909891719534927897),(1138,563017031214399533),(1144,328801260268757017),(1145,38085258954455229361668140),(1146,10133700633),(1147,8412616117598292582454),(1148,250093509938992619872183500836),(1149,103366375415972),(1150,14905541230836763238432),(1152,8254881845),(1153,56628540219439),(1154,563009333827764284),(1155,106115557138606),(1156,99517749108884),(1157,139100369068205),(1159,69825297104947),(1164,30240126844950),(1165,391851654179504150),(1166,8560320698775009263749),(1167,47833453846550),(1168,3726571094801937383449),(1169,109953914503193),(1171,1126024165952250003),(1173,8389042226),(1174,563017031214342189),(1175,1139516820744904864),(1176,69825297096763),(1178,68723839205401),(1181,1085498367650930864),(1182,328789163828887577),(1184,869299193835159697),(1185,1148524020469334161),(1186,14647138180724011745284),(1187,508946894765105169),(1189,106115691372716),(1191,77077544414117043620905126),(1194,55528894382085),(1197,1026924081684324520),(1199,1144046262788087982),(1200,38387490413869084560539692),(1203,1148550409084117152),(1204,67627347927110),(1206,69823804758733514997424190),(1213,869298094457749649),(1214,1148524020133937318),(1217,463918595878494230),(1219,1139516820744831124),(1220,572025879736934494),(1221,124807187701924),(1222,8892402626148500578480),(1223,1085494519158849702),(1225,900782054391398432),(1226,1085473625350774944),(1227,508966136420106257),(1228,1040432131183132807),(1229,869299744128032949),(1231,1135012671898640556),(1232,1031423832416747653),(1233,131403921899695),(1235,100617462079638),(1238,9371810781190369230996),(1240,572019282331623472),(1241,77077839584549018143350918),(1243,56631627399206),(1244,139104060145787),(1248,1148550411634352305),(1251,8855337958878606925848),(1252,139101174472878),(1253,77077913403060406514606263),(1254,463926291520200745),(1256,1135007166018068534),(1257,1148550411030372524),(1258,1135033556780195901),(1260,9298185943824139460677),(1262,824258248953725061),(1264,454896551270432809),(1265,1139516820879122592),(1268,553998283530739753),(1270,103366241173637),(1272,3136320334185749331972),(1273,508960089106317320),(1276,1139536062668251304),(1277,1787959290313760772),(1279,69825498669118),(1280,1837530776884428881),(1284,3173083187703512612868),(1285,4648863265240792809516),(1286,508942496047636512),(1287,37480722248671019093557292),(1288,30238717452307),(1289,508942495712141344),(1290,34088551653395),(1291,10847144917140509089798),(1293,68726725025851),(1294,106115690905654),(1297,35737148137504),(1299,117110136283270),(1300,463924642386993193),(1301,69822679752751),(1303,3726625152843020312601),(1306,896316943107244164),(1308,1736801),(1309,40134926139417),(1310,1144032517147312200),(1311,14430150728),(1312,53332085645337),(1313,563012082607079492),(1315,69827176046639),(1316,69825296998447),(1317,33853465129440271045066768),(1323,33852284393686771224117264),(1324,4706034071859284243751928628248601),(1326,25390246441303524050518020),(1327,103366375415956),(1328,1148518522239320087),(1329,22542136057861),(1331,4685936903971114770473),(1332,118209782145156),(1333,30239858483222),(1334,247725470584791078),(1335,56631425687559),(1337,59380540940324),(1338,563017030409134125),(1340,9408924972660920287408),(1341,59380540940356),(1343,1139516820879220900),(1346,787368252881775604444546121774),(1347,16980082867),(1349,8301994147722375274521),(1351,117112150016204),(1352,69825297129531),(1353,1035927981732978822),(1354,1148550411634589886),(1355,1071983720276877513),(1358,72846340826363998915141768),(1360,360328107062009881),(1361,572024229395554336),(1363,572025876515348512),(1366,454889953395154949),(1367,35737685041184),(1369,436900845800595473),(1370,40136536825881),(1371,8191322758106854899847),(1372,4612068867280560570412),(1373,69826370846779),(1376,1085469776657350801),(1378,33853944789827131569438764),(1379,53332152868889),(1380,1085494517682479280),(1381,571992889958408224),(1382,8892375605650314944687),(1384,1148548762098712766),(1386,1139543212245352635),(1388,34088820334614),(1391,1824027674583752780),(1392,1783495277937418316),(1395,70126220933327874010955926),(1396,486444291670548557),(1397,562985690770808864),(1398,140204713058509),(1399,563005485335814217),(1402,463906499438460975),(1403,2089231806845254059076751080964100),(1406,292766964148019217),(1408,563017030878896181),(1409,33853944789819433645621292),(1413,100616454529047),(1414,1035950524204638342),(1415,139105000104165),(1416,8560226109437797523465),(1417,1139543209829392544),(1418,486444290798067748),(1419,454910296508121096),(1420,824256599484997779),(1421,508960090515644448),(1422,508963389319012425),(1424,104466155495590),(1425,495452590638030895),(1429,8892375604550803300525),(1430,1085497268072390820),(1431,572019281391935567),(1432,1842020078028251140),(1433,232759931426677612220204130308),(1434,9408978994413220364461),(1435,1148539963052540076),(1437,508946894630887441),(1438,255033179546521786635035754500),(1439,391858252256043033),(1440,6509764630),(1441,53330676228118),(1443,1085491219885859020),(1444,1148548761964372158),(1445,1148550411231813822),(1446,4362526773),(1447,70126147096801536703266948),(1450,572025878461554743),(1451,9335137996365948010660),(1452,40133852315665),(1453,508960090515251217),(1454,70126220505415531538866201),(1455,16980271292),(1456,35738289143833),(1457,68723839320089),(1458,572025879736934462),(1461,571992890830938160),(1463,563017031214440493),(1464,571992890495352854),(1465,571992890495377430),(1466,1135039063399170237),(1467,508967236401635369),(1470,53330676531260),(1472,13503584177088541343783),(1473,1148524020133838998),(1475,97311141642300),(1476,100617461989524),(1477,463893304023654407),(1478,1031424932129874068),(1479,4612122903329531928601),(1480,423386197419933718),(1481,99516071190662),(1482,1144046262788145329),(1483,69825632911422),(1485,67623992074276),(1486,38386715538020300621275180),(1487,71335183677961894102401192),(1488,30225285519868054475153412),(1489,1040457421293019305),(1490,83569393803297),(1491,901253294632539205489865859109),(1493,423386197889835033),(1496,8449626711987856973988),(1499,391858251249369095),(1500,252556090025577527100190015492),(1501,47833118335001),(1504,810731505945059460),(1505,11073413173),(1508,140195182403647),(1510,1148524020670898357),(1511,999917328870719511),(1512,1677860872),(1514,1031441426750709908),(1518,3691421729),(1519,114905475432480),(1520,122609573044256),(1521,436884902009765913),(1522,9335137996365679403184),(1523,463901001746030614),(1524,139101979844796),(1525,47833453633555),(1526,463918595274121235),(1527,33539064520742),(1529,495452590436966473),(1531,47832447000584),(1536,8560113501852780404871),(1539,4649011904371877331020),(1540,34155881069802362142638084),(1541,47832447107091),(1543,69822218338743175975985174),(1544,423386197419933721),(1545,2068941968090061800866585428148228),(1548,139652338819167),(1549,2064481),(1550,9664471073),(1551,1080917243191697440),(1553,9408852905719624155286),(1554,62127776063527),(1556,69826371084375),(1557,62127776047141),(1558,38386900045993434027507756),(1559,4027015221),(1564,1031444175731146949),(1565,8412679160296561352741),(1566,17531416839961858464342022),(1568,508967237542551600),(1570,495452587550883862),(1571,495452587550908438),(1572,55528894382121),(1576,572024230469533775),(1579,1139511323186806948),(1581,8560329705974398238855),(1582,1783478785128718412),(1584,1031424932129742981),(1585,9408965508355497320620),(1586,27203967239142594794635270),(1587,391847256133115929),(1588,572025878663061566),(1589,963883583378350217),(1590,314454301432251563378183651334),(1591,454892702644117512),(1592,1071984270166999175),(1593,391853303446970393),(1596,968374537145335961),(1598,1837530776884461600),(1601,68723436609589),(1602,3763527634444456624153),(1603,4827785482278566801817606686490711),(1604,3210048751038498021398),(1607,51682885427219),(1610,572008833883758630),(1611,391851654649405465),(1614,4685936913316963606569),(1615,55531914371117),(1616,31131795439656287464644612),(1618,436884902143983641),(1619,9408979025751919280321),(1620,68723839320112),(1621,463904850170945558),(1622,328789163828871193),(1623,486445391383273513),(1624,69827377856572),(1625,38387564173822132165812249),(1626,4686036006804967137335),(1627,162179173105668),(1629,314474553005990655442641436716),(1630,1139543212245418037),(1631,34156176249234388490338350),(1632,17531453733450004876681220),(1634,172880058922299996417120099891054009958404),(1636,572024229798355023),(1637,454910296508039221),(1638,314465485176787228646323568644),(1640,67706967156864590407270454),(1644,69826370871355),(1645,40134926082070),(1646,360328106927792153),(1647,283753167957860360),(1649,572024230469156911),(1650,15053106176229332729888),(1651,68726724976693),(1653,16980475965),(1654,27203708975711765798461486),(1655,508942496182009901),(1656,62129789599789),(1658,70126220505421030774726681),(1659,30829748429675369062522886),(1660,53329065615377),(1661,68727060938829),(1662,1819524072808636460),(1663,572019281995808830),(1666,67627347927078),(1668,56631426015279),(1669,2398355985748178935849),(1670,508950742452011053),(1672,270245117787709446),(1673,47831507476487),(1674,123616465476733266517180420),(1675,851279296895164548),(1678,62128782958640),(1683,567506335982796876),(1685,53882177339442),(1686,869295345343234214),(1687,572025878461669447),(1688,572025877991931983),(1690,140204712976577),(1691,2751668241),(1692,88859811120683203371794438),(1696,2064469),(1699,9335137994716411928752),(1701,100061396803607),(1705,139104395731118),(1706,4095641094161963606038),(1708,9335137994714801275044),(1710,490917101146767368),(1714,1148550411634647238),(1715,1139543212782469326),(1719,1148555359906357420),(1722,35736879570961),(1723,19647295310230786880356356),(1725,2515298598248603998723620597235756),(1726,69825297080375),(1727,68723436593188),(1729,100617462005910),(1731,391835709717291015),(1733,3557138473),(1740,9408884439714383716527),(1741,8781695141208057848015),(1742,4685864843627626668057),(1743,40134322102289),(1744,40136536694801),(1745,1130507972356915350),(1746,139104060465340),(1748,314470926228392185669124931588),(1749,508967235126427693),(1750,2069028632356399463574783756935207),(1751,29140413915141),(1757,553978492522766369),(1758,436884902144081945),(1759,124807321936022),(1762,3557064723),(1772,1736791),(1773,88512363937800),(1775,140204712648887),(1778,824249995636416537),(1779,14905541230836763295776),(1784,222105711386670),(1785,222105442885678),(1786,3726512548007116849156),(1787,109960826716185),(1789,51683154124822),(1790,69825095983126),(1791,571987392802971689),(1792,14295441504),(1794,69823804943402543954854023),(1801,139101174472756),(1803,1126024166355148978),(1806,6715263401312416636937),(1807,53331213230105),(1814,9408965510005369086171),(1816,959370086871089305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab4630889f0531 0x96428287730f7e 0x2c29c854b0a92 0x2c6451a42ad8052) (w 0x1f021b2c25918c2 0x1c3ba8743195a 0xa406f82ac88a3 0x1d0c47887c0855b)) (q (w 0x1c3f144658eea 0x151c01482ad0fae 0x266c14a40298016 0x3c612c80f110ee) (w 0x1cd43a8826f0eb1 0xdb42a585490a0a 0xadc1b280290896 0x379a137c00b0a72))) (q (q (w 0x7ac2d381c5022a 0x1bbc34585cd0292 0x1aec36086bf0ac6 0x641ff85790a46) (w 0x24f46568aa1026a 0x1f04232821d0686 0x141413787750e86 0x152413385010a4e)) (q (w 0xa4225836d0a96 0xadc005853906ca 0x14e41b280f10eae 0x422078c0290016) (w 0x3b433284d3092e 0x17fc1b3800f0213 0x3c41c78441144e 0xa612c85010052)))) (q (q (q (w 0x96422081090bfd 0x190c33740f18a02 0x11ac2a2829d07ea 0xd9a084c0ef0312) (w 0x3c4007426f818a 0x11042ff810904de 0x2c2a382590a02 0xbb413e40f18052)) (q (w 0x61435b410982ae 0xa412c81bb03ae 0x75e4d181d684df 0x297c48482e1120e) (w 0x6ea156c02904b2 0x2424159836583ae 0x2fc014825910ee 0xd921b3c501124e))) (q (q (w 0x1d9a1b2c02904b2 0x1cd4002821d126a 0x1d743a887570eca 0x3c4005854b0a8e) (w 0x1dfc55a87ca87eb 0x1dd419287e288cb 0x134e0ab8bb0864b 0xc5414e80e907e9)) (q (w 0x9640c485450b7e 0xedc014800b0a8e 0xd8c26983650372 0xfd21b2c2ad0a02) (w 0xab41b2800f18c2 0xa942df436586ce 0x6e60c482590372 0x1b5a142c28501f1))))) (q (q (q (q (w 0x3c0c485450372 0x151c12c8365018a 0xedc1b380290016 0x6e6280836309a6) (w 0x23ea152c3150cdd 0xd8e4a5890702ae 0x16d43228e170779 0x43c3dd885d0f7a)) (q (w 0x19ba087c2f50b26 0x20121b2c3bd09aa 0x200c002821d126a 0x11921dbc7e70f02) (w 0xc921fac3b710ba 0x19c209869102ee 0x1dd43e087e30c1a 0x18f430483f5000a))) (q (q (w 0x16d41db885d19b2 0xd8c087836507ae 0x141414082f50402 0x151c2a582590a4e) (w 0x15142c9802f0372 0x3c401485010312 0x62414a800b0a92 0x2662017c73504b2)) (q (w 0x96401780f181d2 0x3c06284a6805f 0xd8a017c367005e 0x151412c841d1346) (w 0x43e01485010312 0x6e640589a706c5 0xb8448382e703ad 0x6e4057800f13da)))) (q (q (q (w 0xa412c82ad021e 0x43e0778998815f 0xaec24b8c230c35 0x112405d85ff0912) (w 0x1f9449a87428177 0x87400382590176 0x2ec076875c8177 0x19dc4d640bb800e)) (q (w 0x152428080bb01ca 0x2bc01780290016 0x3c400740bb856e 0x1142078c25918c2) (w 0x268409a800f01de 0x8742a4825904f6 0x3c4005854b056e 0x12dc3a641b98176))) (q (q (w 0xa740b0893d03af 0x9f415f832705ea 0xa72100c21d04b2 0x5847028545054a) (w 0x67c0cc800f00a2 0x140409a815902ae 0xa4005854704b2 0x2ec07881b90402)) (q (w 0x1d6205dc2b7043a 0x2ee05d800b0a92 0x96448487171359 0x152c05d87508373) (w 0xbc3ad40bb8016 0x188c3b340bb8176 0x164c17a85cd064e 0x24f40b08545053a)))))) (q (q (q (q (q (w 0x1d640eb821d04b2 0x2f407842018eb6 0x1dcc25b877e854b 0xa42a485010402) (w 0x2c2a582b7005e 0x75a100c0bb054a 0x336c3a041d7805a 0x33c3a881d70f7e)) (q (w 0x152405d82a50402 0x2ee017800b0a96 0x2ee05d80af0ead 0x3c433b82a51359) (w 0x8060c28c5683af 0x15142dc88bf04ed 0x3c0ac83cd0402 0x96428083b901de))) (q (q (w 0x1d0a100c0bb0052 0xb4152c741000e 0x1dcc0038774805b 0x804016c02d055b) (w 0x2c2a5854901e2 0x39401640f1805e 0x152c2a480f101da 0x75a016c02f0016)) (q (w 0x134a072c02d015e 0x9bc1de82ed17d2 0x11ac244861309ae 0x2cc1dc84490bfe) (w 0xa4017802d01ca 0x96405d800b0a92 0x19bc14e40f18a02 0xf3400781890a8a)))) (q (q (q (w 0xbc01680b30772 0x2ec00585470052 0x75e078850104b2 0x740838023013d) (w 0x162413e82470192 0xfbc45f862b0a2e 0x3c412c85b907ee 0x75c26b846b0bea)) (q (w 0x2ec01680e50166 0x15242a3802f015e 0x8e005854b0052 0x62445f89ed001d) (w 0xa40118545030a 0x3c428082590176 0x152401780e50912 0x32408440238016))) (q (q (w 0x9cc4328315079a 0xee407880230912 0xbc05d80e50166 0x140412c800b0a92) (w 0xef42c388248017 0x17d436782848047 0x13cc30f8bc108a6 0x148c01283d50846)) (q (w 0x3bc24284871872 0xef400580cf01d2 0x14042a085491746 0x25c02740298312) (w 0xb61ea8423010a 0x17fc125826d0ea5 0x121c220846b0c86 0x16dc2a08549005a))))) (q (q (q (q (w 0x9409a81890a8a 0x2e8c00585010a46 0xb3c16e87ba805b 0xb5c506402f84d2) (w 0x1e143c9876b010b 0x92c188802f0f2a 0x62408889990536 0x27e1888336812f)) (q (w 0xbc3c98b770ed5 0x922017c24b0eae 0x1fb2057cb7d0962 0x1d5c057877716ee) (w 0x27c017829d05ea 0x21c036804f013a 0xb423d83d507f6 0x345c012815b0926))) (q (q (w 0x2c61c8523026a 0x15042a48ba3077a 0x62428085450b26 0x9600780230052) (w 0x121424488911845 0x1f941aa87b0805b 0x1f92017c7e30eea 0x13e0038475096e)) (q (w 0x1dfc3e584f70fdd 0x1eea036c4b71002 0x13c0368087896e 0x2e0c01685450b26) (w 0x2e8c28085410a92 0x943ad800f0312 0x9600780230052 0x162c0dd83151641)))) (q (q (q (w 0x14042a285b7004a 0x9600783bd0312 0x30e444880c708a5 0xe24025800b090a) (w 0x3c0128189071e 0xb608e875e8053 0x13e1678b7d0ebd 0x13c3ca84b10f19)) (q (w 0x138432782f50eae 0x14dc23d8097013e 0x56c0e6858b0a3a 0x2c28081351a2e) (w 0x12c1c78023077a 0xa461c800f004a 0x162c18a86b8809f 0x140461c804f0a46))) (q (q (w 0x3c012804b077a 0x4d404b84f8809f 0x162c28e851f0756 0x2c14d83150c8e) (w 0xe3c1c484810096 0x1b628081890a7e 0xbe05c8dd9005d 0x13c011806d0779)) (q (w 0x192a036c00f004a 0xbc24040979b46 0x25c17a83110016 0x624027806d0a6e) (w 0x12c1c4838f0046 0xbe00780250052 0x152c424814f1801 0x940258029005e))))))) (q (q (q (q (q (q (w 0x12344574025801e 0x18f40f285c507ca 0x2c041e583270c7e 0x246a014c2d10c06) (w 0x1962017c0350066 0x22a2027ca631b0e 0xf2c456406d8bd2 0x123430186250506)) (q (w 0x25e42e880d07ca 0x2764db8b811059 0x27e1458a170519 0x1b1435584350899) (w 0x34742028392815f 0xc9c0e186248173 0x7bc42740bb85aa 0xbf465440c7901a))) (q (q (w 0x39618783628193 0x32a074c01b0ecd 0x19c19740cb81e6 0x41e08e808081e3) (w 0x36a032c19100c9 0x4262ee853f03e6 0x2bf20c4c6151c59 0x7cc29f41d785aa)) (q (w 0x13ba100c5f311c2 0x267a123c3b50c06 0x1c3e94249836a 0x9be15887ae84d3) (w 0xa2a141ca6d0331 0x2132142c2a1053e 0x422150c5010a92 0x14f40ac81530756)))) (q (q (q (w 0x151c2748b2d0a02 0x2cfc2b4845e8213 0x143ea415381b2 0x12341c942b1800e) (w 0xac615887e0856f 0x213a15dc3df1a5d 0x6ea170c3dd07b6 0x97c6df88890742)) (q (w 0x7bc29a4297852e 0x15e41d2432583ce 0x2bc1c0432f874e 0xbe018802e815f) (w 0x197a19bcc5d18f9 0x45453182091422 0x89405a81068413 0x197c35280ff00b2))) (q (q (w 0x27fc5158df10cba 0xb4c06a80d1110e 0x48c3148b430586 0x2d0c06a820905fa) (w 0x8261758b34820f 0xed2169c21315d5 0x339426184bf095a 0x15cc64f8cb086ab)) (q (w 0xd9622e88b886c7 0x6321b3c91f0515 0x8f4560418d9346 0xe061fe84f0847b) (w 0x16a40c487110779 0x6ec47088d08713 0xe861ed8c06871f 0x85e214807f042d))))) (q (q (q (q (w 0xaae30583010555 0x21fa0c7c041031d 0x17460943ab81aa 0xe9c53585ef005e) (w 0x34742308beb1542 0x27a1dbc0d906de 0x70c21643cd84aa 0x89a1eac5cb0b9e)) (q (w 0x256c11d422781b2 0xf7612082e90b76 0x20321fac86f13f1 0x58c14143f79832) (w 0xa0e4b3875282c7 0x16a4280854701b5 0xfee483875281b7 0x18f21fec3df0a5d))) (q (q (w 0x1b617e816900da 0x2bda209c0050ecd 0x1964306441d81a2 0x14042a38b2a8847) (w 0x9a60028268885b 0xf944398ce31589 0x1d4a228c80d0c7a 0x9542d942f185e2)) (q (w 0xba41ee834088a7 0x35463688508683 0x23245f3830101a2 0x240c0f843dd82d2) (w 0xc0c0f485a102de 0x120634b89fa88cb 0xc1a0f8ca2b03e1 0x12b436686b51906)))) (q (q (q (w 0x117c231843906f2 0x364146816f18ce 0x79c59e4307849a 0x12161268823051a) (w 0x1d02243c2dd1961 0x4d42b04489896e 0x1f9c00387da8927 0x11cc23c80b2892f)) (q (w 0x130e4ca8752894f 0x134e020803f0535 0xfd2253c4a70eb1 0x9c20f6c1ed05d2) (w 0xb6c65882e98392 0x135660d875e87eb 0x1d943a981ed094e 0x164c31e8a1c83db))) (q (q (w 0x1804308841f0bbe 0x8ec17a82810c56 0x1d644a585830616 0x8ee18789c90eca) (w 0x1f72185c0050eb9 0x10a4099430f866a 0x107e6a98764866b 0xa7402284290129)) (q (w 0x2b242fd82050bc2 0x153456685ad030a 0x1dd437987de808b 0x1d1c6578748812b) (w 0x8bc19c44e18e6e 0x107e11d8765083e 0x3e407f80311a21 0x13be3f48779022e)))))) (q (q (q (q (q (w 0x45c14881451be9 0x516452877b09fa 0x13bc0a288a50eed 0x5164e481df057e) (w 0x150c2b183870129 0x16b40c281970bb6 0x99c07981450a9a 0x11204ac9c9045e)) (q (w 0x30ec5394045845e 0x4fc15641458fbe 0x514002826914e6 0x11427084770562) (w 0x22943a340459392 0x2f7c2ef41458e6e 0x9a43ef4291861e 0x1dd44f4863a84d3))) (q (q (w 0x214c3ed42ad8fce 0x33c1568005000e 0x164c0fe829b04d2 0x4441878c190522) (w 0x158c0a28b1308ee 0x1d642538095008a 0x272411782bf0476 0x1160f68765083e)) (q (w 0x2e7c2ed85fb0319 0x1142a9857b03a6 0x8ec0f682670eb2 0x107c4e4822f05d6) (w 0x40409940458eca 0x1144f181791142 0x1d64253841f1392 0x12b465d40458eca)))) (q (q (q (w 0x4066cc838e812b 0x23f2099c5e91601 0x23dc226414595be 0x6363d188f7119a) (w 0x9aa0e9c2d50d45 0x143c1aa41338266 0x826188820883fb 0x8be2d485f30c95)) (q (w 0x21ca11dc51b1771 0x2fc13e42698966 0x12fc6fd429184ba 0x3741ba8462855b) (w 0xbae0b08ae681bb 0xd561458453051d 0x250220fc5b51691 0x1d72229c943179a))) (q (q (w 0x18241c944bf81b2 0x13be50a865889c3 0x1962278c59b101d 0x1d4a21ec5f1087a) (w 0x17407d44f393da 0x132c181824689ef 0x213c42e843319f6 0x1424136450f9852)) (q (w 0x173a284c5ed0bd6 0x133a288c59d1492 0x9743a944cf891a 0x118c5f58ccc84bb) (w 0x291c2e7451786f6 0xb24617451b8b3a 0x1964128892a8a47 0xe7c28d85230d3a))))) (q (q (q (q (w 0x154301892d0a2e 0xdcc0b9451787d2 0x7260e489b082e7 0x2e6a29bc115155d) (w 0x156c1968b01037e 0x10141d44539859a 0x52c3a9453b878e 0x9de13b87528297)) (q (w 0x1d4a13dc27b0ea5 0x9e43a945439016 0xb9e173875284f3 0x1d4a13ec27d0ea5) (w 0x2f43a9427f84fe 0x2fe05f8752817b 0x1d4a060c0c10ea5 0x5443a940c5818a))) (q (q (w 0x96612c875282a3 0x1d4a12dc25b0ea5 0x55c3a942e585ca 0x5660ac875282af) (w 0x57a0adc26702b5 0x9d43a9415f84ce 0xbb6176875284eb 0xae22a2c8fb0ea5)) (q (w 0x242c3a942b984ce 0x156e48487528a9b 0x1d4a2b4c8bf0ea5 0x262c3a94573934e) (w 0x16264ee87528af3 0x1d4a2c5ca7f0ea5 0x21ec3a945a7944e 0x39e07387528b57)))) (q (q (q (w 0x2d3a2d9cb930ea5 0x2e343a945b784ce 0x17165c487528b77 0x1d4a2edcc610ea5) (w 0x2243a945dd9b06 0x17fe66887528113 0x1d4a306c6810ea5 0x2b43a942a38546)) (q (w 0x1a60348752815b 0x1d4a309c92f0ea5 0xd843a94615930e 0x186e718875286c3) (w 0x65a058c2670161 0x16043a9419784ce 0x160643b875284cf 0x1d4a024c0490ea5))) (q (q (w 0x6e43a940e581ca 0x188e37187528373 0x1d4a313c6370ea5 0x2c3a9405780ae) (w 0x42608487528017 0x1d4a1a0c3410ea5 0x10b43a942918522 0x114e2298752885b)) (q (w 0x221c5158df116c1 0x9b2314c11505fa 0x4c315c44d0bde 0x3542134015802a) (w 0x20341f28392884f 0xe9a31bc6030c7a 0x3ea321c2e10576 0x18c5e8464593f6)))))))) (q (q (q (q (q (q (q (w 0xa346ff8cc08c8f 0x4dc4648301049a 0x291c676464b827a 0x31442e6848d053e) (w 0x33ec427885d1962 0x24ec1de46658c06 0x74e16281d28cdf 0x1b345be8a2319f9)) (q (w 0x86c4434677823a 0x203425283ce8437 0x118a1e7c4b910ba 0x3112340cb9111aa) (w 0x1a02345c169044e 0x18e606c8b5d0c72 0x1a0614485ed1451 0x1ad63aa801b0ead))) (q (q (w 0x1d5235bc7670ebe 0xc0c35b46c18036 0x31941e946b785fe 0x10dc1ff840513e2) (w 0x5a434043d3886a 0x1b1e09b8d5c8d03 0xd742be85530a39 0x15d61e5857486bb)) (q (w 0x67a367caa310e5 0xe54292405380a6 0x7bc46445578aae 0x95407041ef83d6) (w 0x1a04454828f0072 0x1a7431a867502d2 0x4fc2ba425585fa 0x15d60d78d7f19ce)))) (q (q (q (w 0x1a0616382d91981 0x195236bc4b10fc9 0xef42db800f082e 0x105e2a9835f088a) (w 0x16de6a584bf0f3d 0x10a408b847d106d 0x195403087348cab 0x1472030c47d0852)) (q (w 0x15ec6ac85570552 0x1843b3855306be 0x18623c875f0962 0x274a154c4790ebd) (w 0xfc14e4429897a 0xbca32ac3ad0082 0x55c29242f38096 0x14b445741578afe))) (q (q (w 0x304447188530576 0x31a418184ad093a 0x1b5a36dc0d9098a 0x1b8e2bd82a908de) (w 0x170423e86db0e69 0x1ff236dc2a90dc6 0x304447188530a5a 0x1b6c3a680d919ea)) (q (w 0x11f42bd86e3098a 0x155a36dc2a90aa6 0x1b6c292813510a2 0x1d322abc55306be) (w 0x2c4429946e38962 0x1f84373c1690336 0x36434546eb8eea 0x214c0b386ae8d17))))) (q (q (q (q (w 0x2e4425688e3055a 0x364262868b0ffa 0x1b8c00283990ea2 0x4d42ab86eb000a) (w 0x1474274852509f6 0x154c23e835f0db6 0x59e154806108de 0x154c1af86e70ec5)) (q (w 0x1ff22abc75100c2 0xab42958153095a 0x17b406c8b3f051a 0x2fbc67641538bd6) (w 0x18940cc84ad093a 0x1d340b4880902c6 0x158c0a987370e92 0x17ac27d8bb70a3a))) (q (q (w 0xe642ab85ed0bca 0x11f4154855306be 0x81c2f04153800a 0x164c1d68051033a) (w 0x5a4514853106da 0x29620b1c7370e92 0xa342f78b3f09d6 0x1d8a0ccc0d91822)) (q (w 0x58c0cc875102d2 0x54c09a88ab09f6 0x1842a9847d06be 0x7cc53c41538552) (w 0x54c3b480db0b1a 0xa040b380610aa6 0xe5206dc46f0eba 0x1d720a9c1350a32)))) (q (q (q (w 0x12fc39a416388de 0x14412081a483e7 0x58407d8b430eae 0x154c0f987350332) (w 0xaa406d816300c2 0x6661af847d08de 0x54c3ab8429060d 0xe5428087670ec6)) (q (w 0xaa423e81990e6a 0x36c1af84ff02ce 0x1da20a9c163000a 0x105a0a9c15302ce) (w 0x2f0c1ca41638886 0x54c06d85531156 0x54e0e685e281b7 0x2b4206dc0db0ea9))) (q (q (w 0x14920b3cb0d0b5e 0x154c1af857f02a6 0xbcc32a415380c2 0x81402383ac8333) (w 0x16c4115817900ea 0x97c45581bb02b6 0x154c1af81990bf6 0x36c0a9831500c2)) (q (w 0xc5414b815a808f 0x11c19880db02a6 0xe5a0e6c47d08de 0x36fc455416782ce) (w 0x11f40238331039a 0x54c18a846f0aa6 0x59c1d6404781b6 0x24013801d1156)))))) (q (q (q (q (q (w 0x11bc2a9835f008e 0x36c0a9831500c2 0x11c2808100808f 0x113c06d855302a6) (w 0xdb4132826c808f 0x3fc37141018dae 0xeb410b8051183a 0x11bc030847d0202)) (q (w 0x11c3b4857b026a 0x14742bf815b0552 0x154c455802706be 0xaa409486d6804f) (w 0x9c28a813508de 0xbd40678dbe8203 0x404262863f1042 0x9c06d826d0bd2))) (q (q (w 0xaa40238769026a 0x9c6ac8c1a804f 0x1a8a013c2a906be 0xb6c1da809503aa) (w 0x339c658849d095a 0x231c3f287e10eea 0x2c341f98c630ed2 0x2400f83ad06da)) (q (w 0x15ec2bf83d70706 0x2a3c0b181550ac6 0x14741ae85f50862 0x9c2fc8bd51156) (w 0x184237855306be 0x1cc2004c0db0552 0x1d343bf87bb1aea 0xf41fc859310ba)))) (q (q (q (w 0xeb43b480cd00e2 0x6641c282f5062a 0x1114547857b001e 0x16ec28e835d06c2) (w 0x11e423e85f917aa 0xd7c2a9815700c2 0x9641cc85c103da 0x9e23780db0012)) (q (w 0x356428e82751b49 0x242a9835f0af6 0xfdc3b44047804e 0x169a038c2f5062a) (w 0x55c03080710332 0x11bc12c835f0aa6 0x36c00482a9004e 0xa6a004c0470ece))) (q (q (w 0x29a42a1402781ca 0x1862628852808f 0x12740e18aa70d9d 0x48c0e3832d095a) (w 0x1c630182d11602 0x30f204ac1ef0c79 0x72c19340cd8076 0xe2206dc2190b9a)) (q (w 0x10242e541018a8e 0x54e1ff85ca8253 0x147c1a181350c55 0xa1c31441578a3a) (w 0x1b142ec415b822a 0x146c6128d0482c7 0x196c19441678b2a 0x1794362837c8333))))) (q (q (q (q (w 0x70e55d863d0d32 0x73652381e11a09 0x23220eac5a110b9 0x208a0b6c30302da) (w 0x58a0f0c8c9006e 0x72c28941638d56 0xea41ec8b1683e7 0x85e081875c840b)) (q (w 0xc2a10cc4730165 0x2ca10cc21908e6 0x1cd4132c15d08ea 0x3ec2fa8bce84eb) (w 0x1c6c15f80630c5a 0x13e420d83eb04d6 0x37c13a824d09ae 0x367c38d429786a2))) (q (q (w 0x9d414b8111025e 0xee213ac2190eb2 0x143214bc8930572 0x1d643b0834b0a12) (w 0x18c443785630553 0x1d6c40982bf0432 0x184431642ad82ba 0x204c15f82b9877a)) (q (w 0xc1e2c3876085e7 0x158c286827505e6 0x17ac40982bf0c62 0x9d415c42f3889a) (w 0x18c213ac813057e 0x204c15f8275060e 0xaa628282a884eb 0x9d4154850b05e5)))) (q (q (q (w 0x5743ad821910a2 0x9d6283875a82bb 0x11d409680df0c2a 0xfbc6cd42a982ba) (w 0x1941a587468573 0x1d2c38c89c70752 0x3fc032c8b70e7e 0x2c543a342f3916e)) (q (w 0x9dc09a8df70e7e 0x18c40ff85f70ac6 0x184c088812f0b56 0xaa41a8815d1c26) (w 0x18446b341ff8432 0xc1e70986310b56 0xf4c05782b7030d 0x1fd42138cdd07fe))) (q (q (w 0x17ac28687470ff2 0xd2c3b040af889a 0x188400384e7015e 0xef42c383bf0ac6) (w 0x16ac30882a9060e 0x1d440ae8e130c62 0xbca057c35103fe 0xaa410c8111025e)) (q (w 0x61e0ff875106a2 0xfac0328bcf0195 0xaa40c384f90836 0x5742d585f50432) (w 0x135c0ff875106a2 0xc6439a4065815e 0x1941848111025e 0x86415480af09ae))))))) (q (q (q (q (q (q (w 0x37c10c875903fe 0x28540ad406586a2 0xc0c04a40af8aba 0x32e33f8294812b) (w 0x33ec66c82ff1859 0x2dbc2ca8b651312 0x132c1f1415b8c06 0x1d420aec2e10b3e)) (q (w 0xbf40144187815a 0x174c2f3844c83ff 0x34406a86528433 0x3ec019809e8553) (w 0x1a0c34682a91232 0x26cc2a0403386a6 0x934019409f8a7e 0x1744fd86628067))) (q (q (w 0xaa607f80f9095e 0xbce032801b0f3d 0xc1e071800300d5 0x1d7a0d5c1ab0ea1) (w 0x11a184c75d08ea 0xe543a8404781ca 0x2f412e827a81cb 0xc9e238875a8633)) (q (w 0x1d72184c4ab0611 0x15ca184c309064e 0x17dc13c432781d6 0xcc66ec830884f3) (w 0x11ec19843518c36 0xd4e258875e8663 0x9e41a9862d0ecd 0xcec12d835084f3)))) (q (q (q (w 0x4b613f8279025a 0xc2213cc47b1bb1 0x384c26a4309800e 0x1832096c331025a) (w 0xdcc1f8406980d2 0x1cc3a8433b8b2a 0x4b4184827480e7 0x69e0d38750825b)) (q (w 0x171c4e083eb0bc1 0x9d62a38d650b52 0x14fc1b681611911 0x2aea184c0d90a7a) (w 0xf9431a429f853e 0x17a448785d306a3 0xd8635b8ce286bb 0xca429b81e30dfd))) (q (q (w 0x3fc07c832d0062 0x5e40654031859e 0x1624279801d0ad2 0x18da065c15104b2) (w 0x1cd21bec4a10966 0x2e943af4383822a 0xe0c198802c870b 0x15c41e38a7a805b)) (q (w 0x28ec23987588663 0x1d44081875d005a 0x29043a843898ece 0x1d9c1c4875f0206) (w 0xe5600487588713 0x52c28182630375 0xa8c2b48545015a 0x3c07684490ae6))))) (q (q (q (q (w 0x1d741c488750196 0x2b612c87670206 0x32e2128553111d 0x98e3cf8005054d) (w 0x1d42151c05d0a2d 0x4b439a42a78ab2 0xe5e3078ca68713 0x2c8a1dcc2591a59)) (q (w 0x7940e643d38b42 0x7962ce84f0839b 0x71a099c2d10265 0xde40ae41c78c06) (w 0x8ce119875082bb 0x1d4211ac2350ea1 0x5343a84237846e 0x52e0a58750829b))) (q (q (w 0x1d42114c2290ea1 0x9043a8423f847e 0xde62aa87508483 0x1d421ecc54b0ea1) (w 0x15443a843e38a9e 0x90e121875087d7 0x1d42115c22b0ea1 0x1e43a8407f80fe)) (q (w 0x1de03b875080f3 0x1d42037c06f0ea1 0x5443a8407580ea 0x5e60bc875082a3) (w 0x1d420bdc17b0ea1 0x60c3a8417d82fa 0x6060c087508307 0x1d420a7c14f0ea1)))) (q (q (q (w 0x1ec3a8415582aa 0x5fe0bf875080f7 0x1d420d1c1a30ea1 0x6a43a841a18342) (w 0x6960d287508353 0x32c20c5c1910315 0x14820c8c2db0d8e 0x9040d443ef81ca)) (q (w 0xfce0c0854087e3 0x1fe153807f1539 0xfba0fdc1fb0315 0x291c02143f786f2) (w 0x94c0f5835c8087 0x1c22145c28b051e 0xabc04e84391a2a 0xa2a04ecbed06e6))) (q (q (w 0x180c17e85d314ea 0x32b410a85d68517 0xdcc5ce8a170272 0x118c5d589450bce) (w 0x1a4422f80dd1722 0x37f435587010da2 0x40c3b340dd81b2 0x3ec009826c8273)) (q (w 0x6041f181a48027 0x53c0d242438486 0x7e00f8446829f 0x69c14a814d1295) (w 0xb3c12b8030829b 0x6ea0d2c1150063 0xa6a12bc2370456 0x25f20fac17903ea)))))) (q (q (q (q (q (w 0x12c35c42af8302 0xb3e1f9894b0722 0x2820a9c59702a5 0x120a01ec0a3007a) (w 0x24b4063880d0a46 0x116c15140a38c06 0x30b2151c37b0a76 0xa8c301892d0a46)) (q (w 0x1d6439a81030ece 0x4bc11f833e86bb 0x79c206893d0e36 0x291c671851b05ea) (w 0x1b340fb875706ba 0x132460c82a30ebe 0x180c39a863308aa 0x1d641f481030ece))) (q (q (w 0x24b4291887283cf 0x15ac24341f78c06 0x7de06383e903ee 0x9c42e180190751) (w 0x16f432c82d11602 0xa8e496869d0906 0x35c1518a910145 0x7dc1d88dfd01ba)) (q (w 0x213c063880d06d6 0x1d6430183e903ce 0x28e08187350ece 0x31e22a81970561) (w 0xa6417a85fb12d9 0x60460780cf0536 0x1d9c23d835281bb 0x1c05181030eb6)))) (q (q (q (w 0x79e0aa81a28147 0x1cea0fbc2cd19dd 0xdc5dc42a38036 0x220407d82511942) (w 0x2484033813f1892 0x32b45568a5c86bb 0xd401c80fa8723 0xe6188833e806b)) (q (w 0xf6428081551239 0xea616b833c82ab 0x57c0dd825f0299 0x6a40d382330452) (w 0x33da0a6c3eb0302 0x54413f415f83d6 0x2a4c0d340c18182 0x5e40dd43e98356))) (q (q (w 0x1c5c18a825f0536 0x105e11b81aa87f3 0x171220dc3c3180d 0xf8c0d4442581ca) (w 0x6442844298302 0x11841ef845e8863 0x6041ec855e888b 0xa540e781a2888f)) (q (w 0x75617f81d48893 0xb9c1fd81790771 0x6ec0a581aa8773 0x9da020c17b0082) (w 0x4aa227ce13150e 0x8a095c3e302fa 0x8e2ea839709ba 0x1be4104846907f1))))) (q (q (q (q (w 0xf4417180b0872f 0x188438a88250c5a 0x2f9401540b18c1e 0x17cc12b851d16ae) (w 0x15ec4378b0f0566 0x6c3d2402b86f2 0x19400d879a84af 0x19400d879c8567)) (q (w 0xd0c44a42e38f5e 0x116e4378cbd057e 0x1e8c2b18ceb1995 0x6363cd845b031a) (w 0x116e2bd800b0211 0xe341d380a50139 0x13f41b980f115de 0x29e446e8200813b))) (q (q (w 0x4bc22940f18b52 0x8cc27a833e8403 0x17dc12f81bb0c9a 0x8ce18882af085e) (w 0x2d1a020c0410345 0xf8c1208a791276 0x177a1c6c5a90312 0x2cca210c4210b0a)) (q (w 0x201c2f784391b5e 0x15140a5894a88a7 0x118612083b90672 0xca2231c14b0a89) (w 0x48c018447d90f2 0x5fc07785dc897f 0xbb6176846281df 0x20b2231c1c11a19)))) (q (q (q (w 0xf2c15e887307be 0x19442c985cb19e2 0x12f417a82f705f6 0x2abc20e44c9891a) (w 0x123e2478d2a883b 0x1d9a26aca390ebd 0x19b43a64217842e 0xbbc13944eb89b2)) (q (w 0x1d9a177c4eb0ece 0x11d417782bf1062 0x1d5c25b84d5042e 0x7ac61e42178eb6) (w 0xa8e151874c83d7 0x18cc50e82730ecd 0x1943b34273896e 0x85c07a8273096e))) (q (q (w 0x21a44f942178eb6 0x85c06f42738862 0x120407c42178eb6 0xfe644f83f885df) (w 0xa5427981790ad1 0xbb438b831514d2 0x52c20b42ed84b2 0x120623b8734882f)) (q (w 0x9a6250885b04d1 0x68226ac22b0355 0x61a149c293039e 0x263419a44eb8772) (w 0xfec2d885910bc2 0xb9c709812d0506 0xb9e0c08de48507 0x216219ac2ef0d39))))))))) (q (q (q (q (q (q (q (q (w 0xfca278c2730812 0xe3a27ac2af0bf6 0x10bc2fe85fb0412 0x8261888181055e) (w 0xa6c27a804b013d 0xabc2fd81810622 0x6ec12d827a8097 0x10b4072812b0ce2)) (q (w 0x2d8a157c3e30a02 0x96c13b431185ea 0x3a217c5690376 0x6a203dc07500f6) (w 0x6a61f1822b02fa 0x140400583090f41 0xf44133827e8457 0x39428f85210ce2))) (q (q (w 0x2dd2133c50107b2 0x118c35944f587a2 0x13fe096875689f7 0x1862289c5790ce1) (w 0x94c0d9425b84b6 0x117a0d9c28f051a 0x18141ce885b0836 0x8745b7856d0bce)) (q (w 0x236046819c873b 0x2fda20dcd1d099d 0x106c647445f80b6 0x1b9417b821d011e) (w 0x23e06c839d0d52 0x302c0ce802f0cbd 0x3641ce86a9011e 0x117c1aa821d08be)))) (q (q (q (w 0x1132017c0d9073a 0x3ac2a1408f86b2 0x18942598b0286ab 0x163402681fa86b3) (w 0x1ed40968746809b 0xe76322869c83f7 0x2d0a20dc471042d 0x48c1268af5083a)) (q (w 0x204c09182c10d2e 0x158c0a98080883b 0x132419482bf0c62 0x183c30e8b1b091a) (w 0x27ec1e641538812 0x1aa434e865f0d22 0xbec328859319e2 0x1a821e6c2f505ee))) (q (q (w 0x66432f820f0406 0xf3450a8dbd194a 0x54c08c805500ba 0x183c10b84410812) (w 0x1dc00741538246 0x106c39a406f80de 0xdc427e822c80ef 0x1aa426886bf163a)) (q (w 0x164c2e58cf10796 0x123431982f50c9e 0x83c1f64199897a 0x48c50a8ca50cbe) (w 0x8b2101c05d00aa 0x1aa42b283df0d7e 0x12b45b785cb09a2 0x193c3fe86010b26))))) (q (q (q (q (w 0x80c17a81990c9a 0x12f408c875502a6 0x18cc2048b1b091a 0x85c22084550896) (w 0x37c20a9c0770246 0x54c3b241999206 0x11bc3ab875f0eb2 0x11c439a4153842e)) (q (w 0x54c25f82ec8407 0xb440c9420f80ee 0x1d6409184550ece 0x2cdc2d3855a845b) (w 0x85c116825901de 0x54e03b8153041e 0x1d9409184bd1325 0x1d5c3af807702a6))) (q (q (w 0x1d9a0a9c21708de 0x83e3af84b10cda 0x13c2116c1211b3d 0xbb650a88c903c2) (w 0x6821e6c5bd0749 0x106e10383ed80a2 0x24620c1c18318b5 0x284414344bf93f6)) (q (w 0x83a264c55d050f 0x307a107c21708da 0x1d5c079875f070a 0x133e10784d9097a) (w 0xef42678aed0ecd 0x83c03b84df09ba 0x8c28180b0899f 0x1d9c2208aed1a6a)))) (q (q (q (w 0x13741de8217099e 0x253a011c20f09be 0xa742fd825f0e26 0x6046ef846708d2) (w 0x1364576839702a6 0x83c26f84dd077a 0xd4a011c0230ece 0x8e011820f09b2)) (q (w 0x1d7c0118e1f00ed 0x11bc3ac820f09b2 0x2b7c58d4023842e 0x2c6011876880ef) (w 0x14320a9c4ab0fb5 0x7bc320420f972e 0x24c4617425f8606 0xe5e0fb8cf686a7))) (q (q (w 0xaac40e80a709e1 0xdc17e860b0582 0x29e1268b7111ae 0x10cc180859505d9) (w 0x119e0bc89c88557 0x11a631d8dbb0c81 0x33242cf837112d1 0x342c0f08d76899f)) (q (w 0xf82268cdff05fa 0x4f456286bf06b6 0x15d46bf89e10df6 0x6bc1278ce70592) (w 0x6be24e84ad0c06 0x147a1f0c0eb0e69 0x15ec0ab449d87b2 0x173a26cc5010a8e)))))) (q (q (q (q (q (w 0x641ad44dd8422 0x3c5ca81e686b7 0x1ab4130853f0716 0xf64280818107e6) (w 0x137e1b884cc83cf 0xc0c0f48c2503e1 0xa6c233833883d3 0xb2416d869c83e3)) (q (w 0x28404c82448537 0x252c0ec81db007a 0x10ac097897b067e 0x5940e6819c807b) (w 0x68c0c781aa8133 0x1e7446587a28143 0x9441ad83cc82cb 0x1b4435e892b0ac2))) (q (q (w 0x16e4167418f8972 0x60400b853f036a 0x15820ecc50107b2 0xed466d8b31027a) (w 0x5320edc4a50972 0x140424e407b80f6 0x6041ec853e829b 0x82c20a42458a02)) (q (w 0x196419b42cf941e 0x12bc06b80d31662 0x2c3c2f98b5681af 0x1f3400487f8866f) (w 0x2d2c2d789ca867f 0xaac1818ba0879b 0x9ce3b282ed04e6 0x9ca154c1170551)))) (q (q (q (w 0x1da4126826d038a 0x33dc25f42738ebe 0xb2404a829b0857 0x78c620429b8c06) (w 0x102417684fb03de 0x1a72164c2a91006 0x159c1c942ed8856 0x28ac24a8d1d082a)) (q (w 0xb1c176836104be 0x71414d842b838a 0x32141d5826d12aa 0x1fb43f8829b849a) (w 0x1da139c2730592 0xb260868077895e 0x7a612681ef03d1 0x1cd2164c2c91be5))) (q (q (w 0xbb2139c81304e6 0x78c17b83ab8aba 0xcb44608329037e 0x78467b432d8d2e) (w 0x235c4438a2b08cf 0xbb224ec12305fa 0x1274401855d1426 0x1a5c19682cd0582)) (q (w 0x125405c42cd8246 0xd84515825f184a 0x7dc13582c119ee 0x367446b81ff03c2) (w 0xb343f687f105fa 0x7841cb40b9849a 0xbf405388d703d2 0x1d2c3a2874f0812))))) (q (q (q (q (w 0xf52053c2730172 0x102415585950c8e 0x2e63b2824d08ca 0x7de0f789031881) (w 0x2e620e80b90ed1 0x255427e86090879 0x10142e682bd10e6 0x191c1ea822307fe)) (q (w 0x1974352869d02e2 0x1654219824d08ca 0x7046d541ff81ee 0x9cc5a681fe84e7) (w 0x1fb43f885951026 0x204a05cc0a70172 0x1d143a781f70592 0x29e05380b90e96))) (q (q (w 0x3ec1d3803501c5 0x94448785bd098a 0x120c33a840904d6 0x3743fe40b98d3a) (w 0x7de06384c50f52 0x146a05ccc2f0171 0xaae20480b91202 0x10241558c2b04e1)) (q (w 0x1a8408b80768557 0x17400c89f280ef 0x15401a83a68583 0x118c1638076806b) (w 0xb262ce84090556 0xf2434186c30bb1 0x58a166ca0f028e 0xb0416683170a16)))) (q (q (q (w 0x130426385e904da 0x7dc03b85110a36 0xa7c094840908c6 0x217428d848282c7) (w 0xb2414f81630c06 0x58e20482ab08c6 0x9b409a83ed01fd 0x29c0b1876483ef)) (q (w 0x7660f381d882c7 0x131c36483c70bb1 0x32cc58d88fd028a 0x4620f3c1230812) (w 0x1d9208ccab3097a 0x58e3b4816303ce 0x165467881670171 0xa7c03b40b98812))) (q (q (w 0x16540b38cf10172 0x51203bc7650812 0x165458d81290796 0x1da403b87650246) (w 0x1cd43af80a702c6 0x10242948b1a80ef 0x1de70f8076814f 0x34406a8daf0041)) (q (w 0x934271881310a2 0x43438240219b16 0xd66c580350a22 0x1d7a05cc10d1129) (w 0x82c66f407780ee 0xcf425284510906 0xb7407b84870a46 0x180c29d892d0822))))))) (q (q (q (q (q (q (w 0x337c671412980ce 0x1dc39a41458416 0x58e011830a80ef 0x1de03b8767042e) (w 0x1da0f3c0230eb9 0xac43fe40778962 0x1de03b875e8557 0xac61b783ff1541)) (q (w 0x1da0c7c4a5031d 0xa6c40942c188da 0x1943de80338066 0xcc402429b89ce) (w 0xce27386970536 0x7da164c6c100ed 0x113439885ef047e 0x6040ec89d91b3e))) (q (q (w 0xb243fe87a90fb2 0x1dc1cc80330eae 0x2e2019c0310582 0x1d9c171829b0862) (w 0xae41de41d980ee 0x14041ec829700fa 0x6c47b80b880fb 0xef426b84f883ef)) (q (w 0x1f40ab82970b0e 0x1e940fb850107b2 0x4441cc82e30036 0x1dc0ec87570ece) (w 0xce1608033022a 0xf6412288270a39 0xcc3ae407d8a02 0x19401087bc8067)))) (q (q (q (w 0x8603b86b519b6 0xca0abc2f30f61 0x34426840218042 0x2ad401041d996e6) (w 0xf7c15b40218066 0x2e41a28aa1006a 0xb3c43940339476 0xffc15b83530946)) (q (w 0x362c05c83450066 0x843b340339476 0xd616e81928043 0x213c5238d1d0725) (w 0x129431b81e50906 0x180c24385230ad6 0x3dc301892d03cb 0xd408a876909ce))) (q (q (w 0xe72010c02100ee 0xd61268daf0a46 0xffc20284e1112d 0x7de0b386b706c2) (w 0xf5461e839f0a69 0xb1c6f98031050e 0x1540c98d9f0b2a 0x7dc0c9827301fe)) (q (w 0x9c2018c59509ce 0x165413985a30392 0x8401880768393 0x9ce17187d88063) (w 0x4346178ba104e1 0x9cc05c834d0696 0x139c0fb811508da 0x33fc30484de852f))))) (q (q (q (q (w 0xa6e2ca82fd0ba6 0x33629780cd0a61 0x179413583211039 0x33614d80cd0bda) (w 0x11a214bc1c9052d 0x336435086e5019a 0xa5c3ae40cd8b2a 0xc6018802100ee)) (q (w 0x1eaa0abc1570fc9 0x1da214bc0650036 0xe7c19240318062 0xb440ff848302ce) (w 0x2d9429180ff0326 0x79214dc603125a 0x796301892d03fe 0x180c49681d50199))) (q (q (w 0x139c3b481e50536 0xc601080770062 0x3361bb816b0a69 0x11b41ae803304e5) (w 0xf740ab84e71b16 0x26c42028ba68067 0x3714019821d16ee 0x1a8c33086fd01c6)) (q (w 0x724382829f0d42 0x3341ee806701f6 0x1da427381f70b2a 0x86018802100ee) (w 0xc401081290ed1 0x31c3b3402183ce 0xe6405187688063 0x28e15881da8067)))) (q (q (q (w 0x85a019c0330041 0x31e01080330826 0x1cb2066c6470e41 0x33411981298c8e) (w 0x8fc01c8754819b 0x8464280cd025e 0x1e8a01cc0770066 0x1eda03bc7a5029a)) (q (w 0x1c82066c72d1b42 0x1f20b5c7991b42 0x1ed42068b3b0686 0x4d40a6407d8e46) (w 0x368413885630e56 0x1f603e82d10266 0x172c1b7821111e5 0x1c8c2068947132e))) (q (q (w 0x1f42b281430266 0x321429180cd02d6 0x159409a807680fb 0xb4409982710ac6) (w 0x8d40a740778f32 0x340128443071e 0x27c6cc85b518d6 0x5541ec8245088e)) (q (w 0x9aa006c1810a02 0x4cc3ab4025919e 0x1dc00687610aca 0x321401c807d0ec6) (w 0x18cc01084550732 0x28c0638033042e 0x63a006c021018e 0x942f68565163a)))))) (q (q (q (q (q (w 0xb741b980071256 0x1d9400680c70042 0x866ff8034801b 0x120c406835110b9) (w 0x21cc192885c8067 0xccc1bd83f512c2 0xd6291837302ba 0xe615180650e99)) (q (w 0x1d7a006c00d0e69 0x102c08c40778552 0x1dc3aa407d8242 0x28e1568766813f) (w 0x236c3da850908fd 0x28c00640c784e6 0x6343ce40cd813e 0x3343cf87a908da))) (q (q (w 0x3360068399013e 0x1eaa08cc0b10eb9 0x462090c79f0046 0x17ec08740cd819a) (w 0xfc40d1801f0d5a 0x7e0c083e30482 0x90c38d410f8eae 0x1745048dc5026a)) (q (w 0x3fc07c805100aa 0x1d7c0918281045a 0x3340068763021e 0xafc06340cd8eba) (w 0x31e13988db112a 0xac3ad81050ec1 0x11b43b3800d0732 0x1f82015c75d019a)))) (q (q (q (w 0x1f92066c7ff0046 0x1cc2082c8050046 0x904099c03d0c8e 0xae018802a8287) (w 0x23c40b0836d131d 0x13a409a83430336 0x4d6033857b06ae 0x387c3f484e30f41)) (q (w 0x298c11d414f8056 0x4fc6e2892100ce 0x1fa46c5835c82ab 0x4d40a782811c3e) (w 0x53e3b1802b001a 0x59400d81a5018d 0xe642368135055a 0x343b1814f0eba))) (q (q (w 0xae01887670056 0x17dc4908161190d 0xeaa063c4bd0be6 0x43c3ae41358d2e) (w 0x27c3af80710ec6 0x8204fc02b001a 0xac3aa80670322 0x1b740ce4021813e)) (q (w 0x6ba087c603148e 0x64403880330952 0xa043af8067021e 0x8400685c10056) (w 0x3dc0154021813e 0xf409440718eaa 0x1d743ab8241003e 0x860388021001a))))) (q (q (q (q (w 0x94414e85bd00bd 0xfd4135869d0496 0x60401482f505f2 0x8416881c70ec6) (w 0xca010c02b00e2 0x19c08781910a46 0xac00685c10067 0x17e03882810042)) (q (w 0x2c0c637832302a9 0x2c0401483cb05f2 0x43c038828100be 0x170401080670322) (w 0x860158603001a 0x1d7c3b184c501b9 0x68a014c0710042 0x4a41f181810926))) (q (q (w 0xa43ab8241007a 0xa6006802b00e2 0xac0148c730065 0x69400685c10042) (w 0x1ef401187b08043 0xce031807c8053 0x4d201ec0210231 0x6fc5c782f705f6)) (q (w 0x48c168851917c6 0x1f7401187f080bf 0x12c642875480e3 0x1d8c3ab876907c6) (w 0x1154010800d0732 0x148c505404b807a 0x2e3c5f1853903c6 0x1d7c168812300be)))) (q (q (q (w 0x12e02580210056 0x8ba02fc0210ed1 0x16a4633830905ea 0x19bc11b8d6e80fb) (w 0x91429f88df0be6 0x62403e87550302 0x1d8c1f1805f0b52 0xf430e800d0096)) (q (w 0x31c422402b8056 0x9d450e8a950ec2 0x1da42d487550eae 0x341cc8c730ec6) (w 0xf401584550042 0x160c4dc4021834a 0x258417a894b0c7a 0xafc16c82c703e2))) (q (q (w 0x12bc24f8193019e 0x1d9c3aa81171682 0x1d5c010800d0482 0x9ca015c75f00ee) (w 0xe6400d846d031a 0x50c3d4403d801a 0x1d7400680a3007a 0xae08c87570056)) (q (w 0x133201ec75f0962 0x1b942cf804b891a 0x120c350885d101a 0x17b4495405f89ce) (w 0x17c2d0885d1a12 0xf407b83f50a46 0x69408c802b0042 0xf613187a88057)))))))) (q (q (q (q (q (q (q (w 0xd402fc21f0ecd 0x1541974035800e 0x1a0c34486530d7e 0x260c01b81ea80ab) (w 0x17b42f78bf30a66 0xde1b9814704da 0x204c27b81c50909 0x148c5f680d910a2)) (q (w 0x2fcc0f5853280ef 0x9c413682db0bda 0x402e83a50032 0x9200cc52306e6) (w 0x15401b82db05d2 0x148c03b809d0032 0x17c5f6800706e6 0xac01a80070b82))) (q (q (w 0x32b200cc021001a 0x29ba012c1370b46 0xae382826b0bda 0x94015810d1475) (w 0x19c04c806701f6 0x9600c80210232 0xccc2628bd11495 0xf0422980670b82)) (q (w 0xdcc55080a50aee 0x13b422e8c068057 0x15dc1e084531476 0xac1b98aa1014a) (w 0x340108019004a 0x2b7c1c086cc801b 0x1cd200cc4af093e 0x714428400d801a)))) (q (q (q (w 0x47400c40219026 0xaec17083a2804b 0x107c1e6804c8057 0xd62e385470832) (w 0x1e943cf8a970f45 0x93424740378f36 0x174450089ff0906 0xaf456f8b5b0446)) (q (w 0x1a9c35186d30d42 0x9143b0404d8d32 0x12bc0264055806e 0x1761638c2e809b) (w 0x2f74177404d809a 0x6c3fb405f8d3a 0x182454240778fd2 0x1734111840310e6))) (q (q (w 0x1ac435382bd0b96 0x1334320407d8d32 0x6c3f54099860a 0xdc03b82450ffa) (w 0xebc1d88098806f 0x17c01b859300fa 0x1a8c34c86e90d62 0x10d421f405f809a)) (q (w 0x1b5437285f1099a 0x5d434786950d26 0xf9450a88c903c2 0x93c6be83010866) (w 0xa7c13540778c16 0x93c03b80370b26 0x283a026c04d00be 0x182426385cd080e))))) (q (q (q (q (w 0x25412f8a2b03d2 0x111c3b0405f8b3a 0x1d8c02a895f0eaa 0x77c31985c100be) (w 0xf141c94055809a 0x28ac0f485cd1a3a 0x38c009405f8b3a 0x19ec0a380030002)) (q (w 0x133437086e90d0a 0xdc2df83d704da 0x17a4304864100be 0x167402a83610d6e) (w 0x18cc2e0804d03be 0x255434088128003 0x31f2001c24d1682 0x17435186a115be))) (q (q (w 0x2462009c117095e 0x204c21580d508b2 0xde126895510a2 0x32fc26683c7041d) (w 0x17435186e910e6 0x15611080f8809b 0x17e304848d0c7d 0x13602e8483009a)) (q (w 0x13203bc01b0ebd 0x55c3ee407d8b36 0x401b807c812b 0x12ea03ec013001a) (w 0x9b42e5850b089a 0x19042f485e707b6 0x120c1d983af0c7a 0x13402e86a30dbe)))) (q (q (q (w 0x26613987d0809b 0x4c01b807d0099 0x2b8201bc00d0002 0xc0c0b6895509de) (w 0x1372026c24d04be 0x2554035407d881e 0x338c1da85e90cd6 0x19ec183406b816a)) (q (w 0x78c2e78a010cd6 0x127c07f805500d6 0x13403e81171682 0x262026c59d062e) (w 0x172c285844d147e 0x172a035c09507b6 0xe4a04fc56715d2 0x27c000826d00d6))) (q (q (w 0x17942f386090c82 0x1341b086b70bd2 0x3400080370b3a 0x23cc1f28c7c8003) (w 0xde08b805d0d46 0x1734353840f0445 0x17415e86990b96 0xa843fc406b895e)) (q (w 0x8240c087e70f9a 0xde01b806a813f 0x1f9c3e6826100f5 0x482035c2090302) (w 0xdc282806b0006 0x1fc201bc105019a 0x41404a8023052e 0x3fc34b866680f7)))))) (q (q (q (q (q (w 0x15bc06a80d1022e 0x9340f7881300fa 0x33404f807d8242 0x27e03d8037020a) (w 0x27c282806b00f9 0x1ec01b8105019a 0x63ab800d0002 0x232201bc3130669)) (q (w 0x204c01b832108ce 0x69400040378626 0x1a5c50888168003 0x45c001805d00aa) (w 0x2b82001c851049a 0x97c08b82ef095e 0x7c3cd40038006 0x1f6237806b8f5a))) (q (q (w 0x1f43d880450f3d 0x18cc00687650006 0x1d9c3ad80010ec6 0x12f417588c88007) (w 0x1d54022875680fb 0xe2558002813f 0x1f0a051c46d0ebd 0x1fc39440a5855a)) (q (w 0x44c05c834308e6 0x1f412f407f870e 0x3e434e80cf0d6e 0x28c04c807f05de) (w 0x2941c383e300ba 0x1e9203ec7670ec6 0x1fe3fe87b7008a 0x11cc3d9801f0f41)))) (q (q (q (w 0x25403e807f00d6 0x343b286330006 0x11aa001c1190002 0xd0c5af83ad17c2) (w 0x2ac135844d057e 0x540678a0904a2 0x3fc07c805500a2 0xe1c1f1846f0eb6)) (q (w 0x1d8c3ae87590ece 0x5609181070eca 0x1d6400fc4730ebd 0x3400a875d00d7) (w 0x200a000c0030002 0x199a00ac7e30046 0x15450882fb041a 0x48c34b80ff006e))) (q (q (w 0xdc1738120806f 0x11cc3e64037819a 0x85a03ec75f0046 0x1f43e087e708f2) (w 0xc00080370ebe 0x19412b4001801a 0x1ebc022879c8007 0x60188000806f)) (q (w 0x2018c00d0eb1 0x34b43ab407d8042 0x1d540c083f30bf6 0x1d8c1c383eb037a) (w 0x1f40008031034a 0xaac0cb875c8003 0x63b3800100fb 0xc07f81170fd5))))) (q (q (q (q (w 0x76432587b7032a 0x11540668851027a 0x9346d781d88007 0x1746628b4080ff) (w 0x109c271824d1b5e 0x584325409990a2 0x1943f440a58542 0x214427180a50f6a)) (q (w 0xc400080030132 0x115408c800100fe 0x312450740038042 0x173c504840104a2) (w 0x298c105859d082a 0x4c2578055093e 0xdc02acb41022e 0x3401184550956))) (q (q (w 0x26623987a080ff 0x1fc04c80770ead 0xc400081a508de 0x32da03bc0b10006) (w 0x67c118805300b6 0x16e09b81ad042a 0x1fe3d180450f69 0x136413881cb0de6)) (q (w 0x11bc02d8765006e 0x69409b8dc50046 0x400687630062 0x1f43b380770006) (w 0x298c06b40018ece 0x22ea001cb41022e 0x8406a80d10d2e 0x11945a0811700ba)))) (q (q (q (w 0x1052010c119049a 0x59c0e6804d1af6 0x12bc24f81c90026 0x8c04f800d0002) (w 0x46400680010042 0x462009c1030eba 0x152010c00507ba 0x4c01080319b16)) (q (w 0x1e6a026c0050002 0x295a02ac7ad008a 0x33e462481cd049e 0xf244528391193e) (w 0x13f45c58dc514e6 0x2403f813f139a 0x112c026876500aa 0x400981630042))) (q (q (w 0x340b18a3d001a 0x54a010c0050eba 0xc2026c21707ba 0x4c010804d08aa) (w 0x12ac01b40558002 0x84026821700aa 0xde00680010026 0xe001804d0061)) (q (w 0xc622a80370231 0xf424b80030089 0x85c026803104de 0x400680130042) (w 0xacc3e14001834a 0x9ca001c01f0f5a 0xc3c04a8007000a 0xa2001c0030027))))))) (q (q (q (q (w 0x17941fe401f80f6 0xbf42e981c30c82 0x40d280028043 0x1c08c4001801a) (w 0x600087668007 0xc63e080230f99 0x1f6a000c4b10001 0x2ae43ad4037842e)) (q (w 0x34253875e808b 0x85c3b440018002 0x132c5978d30801b 0x60008734809b) (w 0x106426d80f10c91 0x46c00c40558202 0x42388a388033 0x16e00084750ebe))) (q (q (w 0x16c02ec4130eb9 0x16e02d875c80ef 0x11ec3af84b100ed 0x16c003875b0002) (w 0x16e6f886768003 0x195a03bc0eb0111 0x9543398213011a 0xddc12980a901c2)) (q (w 0x299c2d088a9051e 0xbf4036859f02d2 0x1f6238805c80f7 0x6ec03fc00104b5) (w 0x20c09583f71872 0x2260008501085a 0x23617e8115015d 0xa1401d84231b51)))) (q (q (q (w 0x325c50a828f0b36 0xbf41cd8b6b1bfa 0xee10e845f01b2 0x941dd81990655) (w 0x1cf204ac2fd070a 0x1d143a48095089e 0x1d3c072846d0112 0x1d0c237873f0046)) (q (w 0x202044c001000a 0x1d1405a89ff070a 0x1d3c39e82fd0e96 0x11b400287430046) (w 0xf52040c0050e86 0x10cc67886a10032 0x66204859502ce 0x643a483d90305))) (q (w 0x1d1413f85790b4e 0x20418e80391c26 0x1d3c07280890e96 0x1d0c237873f0046) (w 0x403e8767000a 0x33 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53),(1,1032277),(2,16980287575),(3,712789),(4,132506520821961),(5,127008962437172),(6,1736830),(9,1139528361791193152),(10,131949851967574),(11,76775645027646455489609894),(12,8449568120653016793112),(13,139103321989303),(15,567521729212760128),(16,2576138397605417946854069002158124),(17,2089175),(18,1824027674583572545),(19,8449478081103512387636),(20,105561572687936),(21,572025877454987332),(22,532513),(23,2555893129225628389310410262913049),(24,109959619199048),(25,7933045760948068098065),(26,631422266339602931684231151657),(27,14228111444),(28,1013416029232005144),(29,38387564128774040056045593),(30,117659959001142),(32,70124560519167615516966952),(33,314473646348316744244521140240),(34,7821982480091117371436),(35,8449577165794013380660),(36,1148524020133584948),(37,1576312652513853518),(38,572025879736803407),(39,14647106630235101274130),(41,216195324518277127),(42,9408924972660920459489),(43,1031441424602669108),(45,8194407945965025228775095842226217),(46,14363041916),(47,8523571262),(48,572017632325853206),(50,139103321989175),(52,9408875411621320851508),(53,14429192264),(54,4685968447310448222249),(55,80274080735272),(56,123153758814294),(57,84121834545192),(58,110510113611816),(59,9371914363979919687732),(60,84121834528808),(61,2576143349365575092878768225984536),(62,14295441532),(63,124259512541371),(65,1085494519158989007),(66,563012080190693408),(67,138551350698048),(69,567522276753776686),(70,571997289212993561),(71,97926681120450758465617924),(72,572017629976780822),(73,3800421132488084480022),(75,38388006963242141405921340),(77,70126220505415531740192793),(78,2555893128923655251886275522117657),(80,70126183859674299409661992),(81,14430150752),(83,532377689667644336195435233305),(86,824226905892225049),(88,1761406),(89,1753300),(91,954868682508107837),(93,563017027993190445),(94,84122639949876),(95,117107988783156),(96,846760851511083048),(97,9408303396187145691161),(98,117107988668468),(100,572025876515315760),(101,9335137999664482885833),(109,508967235394977837),(111,1753173),(114,125905154768936),(115,968358592548855860),(116,123708011634812),(119,968374534258720808),(122,1835093),(130,138546921832534),(131,572010483352526873),(132,596759038729724023150413791284),(133,1148518514588811287),(140,1032278),(146,463918594066161671),(147,4362584112),(150,12953264180),(152,4058747614811174461495),(153,5111763975228355120918048820240409),(156,1015895),(157,15101239382),(162,4686022496002326732808),(165,95118829191208),(166,1062976521021718568),(168,90718635196456),(172,125905155432500),(173,4686036006804967317569),(174,572025879065714767),(175,33551454891329966674599942),(184,495452588758982663),(185,4685936913317500477465),(188,100617059360808),(189,96218475716648),(190,127005338427432),(191,100616522227752),(192,127005875298344),(195,1031427681042202664),(196,1148550411634614491),(197,819750800901324841),(208,792724804889280552),(209,1044931881714614312),(211,1044926384022028328),(212,1085494515534463016),(213,1044931881580167208),(216,571992890965155888),(217,38083524748825525051768854),(220,864791743836618804),(227,572025876515356719),(231,12819341489),(233,1842040971433844782),(234,572025879065534511),(235,562985690569318417),(238,572019281995743270),(243,2089046),(246,869295340913229876),(249,55529901105197),(250,824256050333138984),(253,1026875694917255192),(254,37783101264014815430705177),(256,1148541612990799924),(257,14430150680),(258,3726625152293264719880),(267,2089172),(268,4685968437415044980791),(269,4685765758937326682129),(275,4685972942113311342617),(276,106114751782952),(277,4827787959671241677736691741655065),(284,14905478154053365456928),(286,132503634845841),(287,106114751537192),(288,132504104607784),(291,314474553079719074496963362862),(292,138551351550127),(300,12282388532),(302,12013690932),(306,16980385945),(307,594281042772628935630511308840),(308,309519165960628739777614954540),(314,77077913371533560258298049),(315,103366039732276),(316,15100747863),(317,97867541938228),(318,846774597487591476),(319,103365100077108),(321,631422266376370301448219918388),(323,14942191492716252307462),(325,314474553042879642188718202902),(328,959370085729984564),(329,57733181580107307199561768),(338,117661972496408),(339,132506789158952),(340,572010483889397785),(341,126458199507046),(343,72846304058984337911480360),(344,4169356017261548478489),(347,432397796801888332),(349,69827377619015),(361,562985690569449504),(367,68724711727150),(370,139100906020916),(376,1148555906574876724),(388,71939646596776401702412313),(389,16980295893),(390,140200686117036),(392,105011749593113),(394,140200551833772),(396,90170222338100),(397,1144019871287713966),(403,968374536943902772),(408,68726389776461),(411,1139543212447015076),(413,55313042283376089710125129),(415,9372031474061093404744),(416,1139543209829204020),(420,38084963779533401053650969),(424,33854018585813373099032620),(426,968378385771470900),(427,1139543212379906212),(428,2535603291679657116643798167175212),(429,11953940565911115702309),(433,572025878931587117),(434,26297014611005739035049988),(435,391851654649405462),(437,51682885181459),(444,132506789388328),(445,5167980614),(446,4686035997457977614398),(449,10201079841),(450,123155503390753),(452,12952436760),(454,9408924972110761697320),(457,3542202753600629358668),(458,132506520821832),(461,572017630178107414),(464,4649011904371877355596),(468,563012080190693401),(475,2292164853695851285129792976248857),(476,869298644212678696),(487,4686036001306939408446),(489,572013784303329327),(492,128108608659496),(496,118209782145048),(497,132506789404712),(499,15101239368),(500,70126183859667699789512744),(503,8560320698773867495464),(508,9408663730891948851240),(509,106115557081140),(521,14295203927),(523,8892375573758436868136),(525,747687701385641993),(528,8892402623948134940845),(530,1031424929914322984),(532,8892371075659052679208),(534,1085494519158644788),(535,1139506374780420148),(537,69826370822199),(546,47834259382294),(548,70124671231164953828556840),(555,4686036006802416959543),(557,76473450493252543580897332),(560,1085473625349718056),(574,6752310054179102490656),(576,14430052376),(580,116558434115608),(584,8485894127209840713753),(588,69827377897573),(595,1843272),(609,1085473625350602804),(612,1823997984950714393),(615,572013784035090505),(617,104465886683271),(618,8892375574859828232232),(626,572025879736737840),(629,1031430429821272104),(633,103366039478324),(634,1135039063399112893),(639,10268180532),(643,117108257234996),(647,4686036006805437079607),(649,574473397053909695616869638196),(669,62127574949896),(674,103366375276596),(678,139100100599860),(685,97868145918004),(692,139100905914420),(695,38083524775852071021019158),(697,100617059221556),(700,124807187562548),(704,117110606028852),(709,1139516820879081524),(722,70126220951275744616964121),(723,117107988676660),(729,84122639843380),(731,117659958190103),(745,572024230267854903),(749,1031424930250530868),(767,67706967008232606685118516),(771,68726724984891),(783,15101239320),(785,70126147164364874680680500),(787,70126147164345635039248436),(795,38388006891177951707627582),(796,70126220505428727356121113),(801,572025877454987272),(814,213858904293420),(815,222652312633348),(818,572025879736991852),(820,572024230469533743),(824,70126147164364328548991125),(828,10134659209),(830,12483657775),(835,3252517),(837,4685936913316292403225),(844,216057927548972),(845,14646976032994075500562),(846,217707194990636),(847,213861052039244),(848,222105241501740),(849,224854020571180),(862,3252549),(870,222657145061452),(876,508963389520404559),(886,1639378441399468076),(897,3800421132487614603289),(1030,69827377741886),(1031,37783101318059662709833774),(1034,463922444504735766),(1037,47832447057945),(1038,572024230469492798),(1056,123705326469192),(1057,84119082680392),(1058,1148555360108077246),(1063,69827377872990),(1070,69827377872958),(1081,3320765255823988736044),(1086,572019282331312175),(1091,571992890495336480),(1103,100615582834820),(1108,571992890495352870),(1113,572008834085085222),(1115,900803498021822473),(1118,76171182117838041390874820),(1121,237713202851774116047855476780),(1122,68726255132717),(1137,4685909891719534927897),(1138,563017031214399533),(1145,38085258954455229361668140),(1146,10133700633),(1148,250093509938992619872183500836),(1154,563009333827764284),(1169,109953914503193),(1171,1126024165952250003),(1178,68723839205401),(1182,328789163828887577),(1187,508946894765105169),(1217,463918595878494230),(1220,572025879736934494),(1227,508966136420106257),(1244,139104060145787),(1256,1135007166018068534),(1258,1135033556780195901),(1277,1787959290313760772),(1293,68726725025851),(1301,69822679752751),(1303,3726625152843020312601),(1309,40134926139417),(1311,14430150728),(1312,53332085645337),(1313,563012082607079492),(1317,33853465129440271045066768),(1328,1148518522239320087),(1329,22542136057861),(1331,4685936903971114770473),(1332,118209782145156),(1338,563017030409134125),(1341,59380540940356),(1349,8301994147722375274521),(1363,572025876515348512),(1366,454889953395154949),(1370,40136536825881),(1371,8191322758106854899847),(1372,4612068867280560570412),(1379,53332152868889),(1381,571992889958408224),(1386,1139543212245352635),(1388,34088820334614),(1399,563005485335814217),(1413,100616454529047),(1421,508960090515644448),(1445,1148550411231813822),(1450,572025878461554743),(1451,9335137996365948010660),(1452,40133852315665),(1454,70126220505415531538866201),(1456,35738289143833),(1458,572025879736934462),(1463,563017031214440493),(1464,571992890495352854),(1475,97311141642300),(1477,463893304023654407),(1486,38386715538020300621275180),(1501,47833118335001),(1508,140195182403647),(1525,47833453633555),(1526,463918595274121235),(1531,47832447000584),(1539,4649011904371877331020),(1540,34155881069802362142638084),(1544,423386197419933721),(1549,2064481),(1558,38386900045993434027507756),(1571,495452587550908438),(1576,572024230469533775),(1592,1071984270166999175),(1593,391853303446970393),(1596,968374537145335961),(1603,4827785482278566801817606686490711),(1610,572008833883758630),(1611,391851654649405465),(1614,4685936913316963606569),(1621,463904850170945558),(1624,69827377856572),(1626,4686036006804967137335),(1632,17531453733450004876681220),(1646,360328106927792153),(1649,572024230469156911),(1661,68727060938829),(1663,572019281995808830),(1673,47831507476487),(1683,567506335982796876),(1691,2751668241),(1692,88859811120683203371794438),(1696,2064469),(1699,9335137994716411928752),(1701,100061396803607),(1706,4095641094161963606038),(1731,391835709717291015),(1750,2069028632356399463574783756935207),(1773,88512363937800),(1790,69825095983126),(1792,14295441504),(1801,139101174472756),(1806,6715263401312416636937),(1807,53331213230105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x20607785a70849 0x1f43a180190e76 0x660008767000a 0x1d5c17e83850651) (w 0x18bc70982bf08da 0x15ec1bc8b570be6 0x1408c800101ca 0x1404681188113)) (q (w 0x25600c8a3f0ece 0x1d7c04cc0650ead 0x28fc3b382a9013f 0x682052c0950032) (w 0x1bc25e80cf156e 0x3c58d80f9047e 0xcc06281170e66 0x7c709829104fe))) (q (q (w 0x2540528029002a 0x1403e8a3f0112 0x110400c80e50ece 0x20200ac0010046) (w 0x122c1c940198002 0x643aa401f880a 0x563b3830b002a 0x661948b0b01f1)) (q (w 0x11a014c07d0e69 0x387c0144033818a 0x29a037ca3f002a 0x23404f407d822e) (w 0x1bc51f80290ece 0x2ad423687b28103 0x1e8401985fe8113 0x204044846d0002)))) (q (q (q (w 0x5451f802900de 0x542368070802b 0x1743b3800500de 0x162c0ac8046802b) (w 0xde419b40298002 0x2b52019c00101ca 0x1d72023c00105ca 0x187c3af405d8406)) (q (w 0x1c6000838880df 0x3804040c4b10029 0x13d429040898e6a 0x5430e83d9029a) (w 0x13fa04ac00101ca 0x2fc13d409f8002 0x2043af40a584ba 0x2a61ca8764814f))) (q (q (w 0x9040d5805117ed 0x2ae00080e506f2 0xb5c5b082fd0231 0x4ec05340af802a) (w 0xe5423c87c8816b 0x94c1ba815e8173 0x2dc41b380bb051e 0x180c0b982fd0ba6)) (q (w 0x1543b140c781b2 0xd241bc80cd8ed2 0x139c00a80b9018e 0x32c4086881a818f) (w 0x5cc3db814d0ac6 0x34600080e5002a 0x1ef402a80c30f6d 0xde405580c701a2))))) (q (q (q (q (w 0x22405a87650172 0x1ba40254055814e 0x174c67181d30b36 0x180c17e845716aa) (w 0x132411c404b802a 0x139c02581188157 0x139424688c28097 0xa1c35381130446)) (q (w 0x19942b686a10d32 0x5c467d83030602 0x2d942ca89890173 0x12c1f384e7002a) (w 0x19a462882de8097 0x1d8c0a685631962 0x39400a86030096 0x2aa025c1190002))) (q (q (w 0x11e43ac82d7022a 0x18e428740ab802a 0x5cc3b183d9018f 0x34600a804b07ce) (w 0x80439281131035 0x35600087cd0f5a 0x188c0db81d10081 0xfbc1e882910b1e)) (q (w 0x14041ec814d012a 0x170407280150c3a 0x165c60340418002 0x260c098837b0872) (w 0x3641b988150126 0x1edc100872c8127 0x1045ac80930ffe 0x36405580d101aa)))) (q (q (q (w 0x139c02a84790096 0x1060008089014e 0x222025c0010149 0xec0174055815e) (w 0x541ca8765005f 0x8aa01dc81b0246 0x42a387f10b52 0x151c04d80cd0127)) (q (w 0x1c0c40d81230922 0x48c01787650076 0x22400a80551036 0x28ec054402f8082) (w 0x45c051875c8077 0x204035403b8076 0x1f405140558eba 0x1543ae803b0882))) (q (q (w 0x2a201dc0890082 0x12b46d6405598e6 0x36403088e3044e 0x1f0c2a480c680c3) (w 0x134030876307ce 0x1a2c06c8dfd00aa 0xec0208c73002a 0x2f24608404d8112)) (q (w 0x1f1c0b48cab188e 0x2419f87ad04ea 0x36422a85050eca 0x224563803a80ab) (w 0x24c01a876880c3 0x1d8c1cc876508aa 0x10403080550e06 0x134044803b005e)))))) (q (q (q (q (q (w 0x22c47281b2806b 0xa3c14685990bd2 0x15606c8169188e 0x164c24683a10b95) (w 0x147418483bf0ac6 0xd7c2a485a5117a 0x170400a861d0f86 0x1543b183e70a02)) (q (w 0x22401d802f00c2 0x10401a804d002a 0x104044803b18e6 0xd62e48cdc805f) (w 0x1da01dc0010401 0x10639a80010a0e 0x7f2026c02f0ea9 0xd6c01a4055822e))) (q (q (w 0x344c0bb8d39127a 0x1a5435d82cb0c0e 0xac4366869f048e 0x19c30181450972) (w 0x69c0e784d2806b 0x3fa030c17f0346 0x1ae01689350836 0x5fc03584eb0ead)) (q (w 0x15c025800f002a 0x15e00080e504b2 0x5402b83a90151 0x240f687ac80d7) (w 0x15a004c0010b82 0x243b2801500aa 0x13405a875f00d6 0x263ac84790112)))) (q (q (q (w 0x130c02ac1111475 0x1ae3b287570002 0x1ac19d84a50069 0x24282844b156a) (w 0x1340178057016a 0x1da200ac0150112 0x2c51d811100d2 0x2ad400a87570002)) (q (w 0x22402680570012 0x3c03c83e88013 0x15340bd842e802b 0x403981ab034e) (w 0x69c0be8568805f 0x3c00a80790182 0xbe0008319005e 0x12bc24f8acb00b5))) (q (q (w 0x96267811d004a 0x12ac01ac0090eb5 0x1cc26a8568809b 0xd5c5ab80150af2) (w 0x4072831906f2 0x16e004800c80af 0x4004851304fd 0x2dc5c381aa80d3)) (q (w 0xc6400a876700e6 0x149c072837900ae 0x4b43d7803705fa 0x5600080090e82) (w 0x15e17e8c9d079d 0x5402b82650ecd 0x1ebc02687d1006e 0x40048741025a))))) (q (q (q (q (w 0x6ec2d6845a802b 0x10b40048767008e 0x2dc04b40578002 0x5417e87d500ae) (w 0x1f5c09687af006e 0x5600080090e82 0x9ea035c00104ed 0x413e40778002)) (q (w 0x1f6000827e80f3 0x2fa040c0010179 0x406240898002 0x24e00082588117) (w 0x151204ac0010291 0x41fd40a38002 0x29e00084c2814b 0x156a054c0010a99))) (q (q (w 0x42b440ab8002 0x2d60008572815f 0x1a6a05bc00105e1 0x427940bd8002) (w 0x31600080e6817f 0x42a063c0010bb5 0x42c040cd8002 0x126000804881a3)) (q (w 0x189a06bc0010371 0x42d340dd8002 0x2e000800a81c3 0xd02071c0010211) (w 0x42d940e78002 0x3c6000842c81d7 0x9a07bc0010a0d 0x41f740278002)))) (q (q (q (w 0x39600080e48203 0x2b2081c0010259 0x40a840ad8002 0x42e000814a8213) (w 0xc62086c001064d 0x422d410f8002 0x45e00081868227 0x30208dc0010849)) (q (w 0x414140c18002 0x4860008416823b 0x3ba091c00108c1 0x41dc40ef8002) (w 0x4ae00082668253 0xaba096c00103f5 0x41aa41318002 0x4d617e81b08003))) (q (q (w 0xcc3f684750e95 0x1c3b3804d0eba 0x1ec3e14137802a 0x1c3ae847708ea) (w 0x1d5c09b804d002a 0x1ec39f413b8206 0xa9401c873d08e6 0x134004813b0e8a)) (q (w 0xe609b8015000e 0x12dc01c80030029 0x242444003802a 0x1ee026875e8073) (w 0xaec05d82531571 0x299c17e88a903aa 0x26e209bc60302d2 0x164c2d6863d015e))))))) (q (q (q (q (q (q (w 0x44e004857b0226 0x1d8a03fc07f0cf9 0x81c064405780ae 0x4c412487ff0142) (w 0x3941bc847700d2 0x1a6081861d0012 0x217416282d506a1 0x25a050c097101a)) (q (w 0x25e17e861d13aa 0x31c405081df0315 0x151c42e85930a7e 0x1a417e80970a02) (w 0xc02b8009042e 0x1d5c00a80070232 0x54003875d0206 0x12cc03f8872802b))) (q (q (w 0xf942508a1b077a 0x2ec5aa85630afa 0xbf442e859301c6 0x180c07885010012) (w 0x5424440698106 0xe001800900ae 0x5607283d9005d 0xada001c0030ec9)) (q (w 0xcc3b3402f896a 0x241be875a8067 0x115402bc2fd009a 0x1d6a019c0b10066) (w 0x1b42cf8c95005e 0xbf422a804d0012 0x7e40dd402f82d2 0x11c0658d470152)))) (q (q (q (w 0x44c04687ca808f 0xbc23982fd0ec6 0x11c55a8030805f 0xbe22a802f020a) (w 0x1d6c03481370ec5 0x1ec019802f0012 0x2ca001c0b10006 0xe001802f8012)) (q (w 0x1ea018c0990ecd 0xc403d403388e6 0x1d62001c003008f 0x12dc01a40698066) (w 0xe3aa87650006 0x18c0eb864310e5 0x1b623a807a80c7 0x1cfa03fc0090e82))) (q (q (w 0x172a041c4551086 0x197420286f50dda 0x18241b8816f10e6 0x36c40e8cff03ba) (w 0x25e2ca843305fa 0x1ec28280830062 0x1d8c02680030066 0x2bc12580788107)) (q (w 0x14fc0b0817d1152 0xd0c39e82190b26 0xf640808671002a 0x24041850108e6) (w 0x1ec3b3806501ca 0x1b4244401580fe 0x8200ac0150012 0x77406d816f012e))))) (q (q (q (q (w 0x165428282fd196a 0x115402380218006 0x13405c87be80cb 0x245b28595109e) (w 0x8403284b70006 0x1d8c00a803308aa 0xef400f88b28043 0xdb41c581610746)) (q (w 0x164c2cd853d0a7e 0x10cc660401f88aa 0x21f400f80db0736 0x1343ac803105fa) (w 0x441a18563002a 0x39428f83d106d2 0xc03d84730012 0x8428083d90202))) (q (q (w 0x31445ce82888023 0x15c3d784b30942 0x58400186030012 0x6f406e80170496) (w 0x4430e858f036a 0x147c080856307a2 0x11cc1ec86710256 0x2407280210a02)) (q (w 0x1ec31980030b82 0x87409a401188aa 0x11c00ac0110006 0x20342468636802f) (w 0x1294123401f8a76 0x14ec321801f0602 0x40c3a08067028a 0x115402680090f5e)))) (q (q (q (w 0x4400b80150c06 0x1cd2001c0690006 0x12dc0014011813e 0xe02d802f002e) (w 0x1d5200ac2170fcd 0xde403040038006 0x243eb874101d6 0xc08d811701ca)) (q (w 0x11241bc874a802f 0x5c003875d18f2 0x24c3b380af02f2 0x7e001811701ca) (w 0xde405781790891 0x3e4067847c8043 0xb408b82bf0126 0x7e00f802f8006))) (q (q (w 0x394063810f001d 0x12dc00b40338006 0x68a00bc02f003e 0xde412080a502f2) (w 0x39400487d70f5e 0x7e00b8003022e 0x4a43dc80210f75 0xc08b80e50126)) (q (w 0x12dc00f4017802e 0x2d40574017802e 0x45c017876707c2 0x74149401f8006) (w 0x3bc0198038803b 0x7e00f802f0006 0x227c03981f50341 0x5e407280c70066)))))) (q (q (q (q (q (w 0x643a040218006 0xafc05781790042 0x24001802d022e 0x1f3c0ad80368033) (w 0xc00587d5003e 0x2400b80190fb2 0x5c00f80de802f 0xa5400e8a68802f)) (q (w 0x660498179016a 0x1ebc00c80af010d 0x46c07280090252 0x6600b8003022e) (w 0x5e40d08679004d 0x243d780a50452 0xc08d811701ca 0x6406f4009802e))) (q (q (w 0x943ac40098012 0x1d8c24080090ebe 0xc05680030016 0x11d439a401780b6) (w 0x5c00180ad0033 0x141416b8358802f 0x2b2c55382d30c06 0x76004802d006a)) (q (w 0x203c000849b0e89 0x49c272826905ea 0x2a9c169801d043a 0xc01680351596) (w 0x12cc047401d8012 0x7e32f8a3b086e 0x2c28287eb1716 0x25425480090006)))) (q (q (q (w 0x1a1c35e801d14c6 0x2a9c565869d0d42 0xd4016850505a6 0x7a005c0190012) (w 0x28200cc0090a0a 0x645c58053063e 0x1a1c04a86bd0d42 0x14141ac8a630d3a)) (q (w 0x2b2c55382d30c06 0x2401680350016 0x8740298018803b 0x1a1c35e8095003a) (w 0x2b2c531869d0d42 0x141400582d3154e 0x16c0048035005a 0x1c01b4009802e))) (q (q (w 0x26004875c8017 0x2400bc0070069 0xa46a040098eae 0xd4001875d0012) (w 0x1743ad4003802e 0x1d5c08387548013 0x3fa004c75f0012 0x27ec352822500b2)) (q (w 0xb0c07c869d0cba 0x221c1948a2b0382 0x18cc020401785fa 0x34405f800e8033) (w 0x22c0848076803b 0x22407680d6803f 0x24c077801f001e 0x8452080188043))))) (q (q (q (q (w 0x1d743ad80090ebe 0x42c0dd400981ea 0x204062807d056a 0x1d8200cc0c1001e) (w 0x42403e40258006 0x9e06880e1001e 0x24c07781290039 0x1d541548758803b)) (q (w 0x24038801d08de 0x1c200ec75f0eb6 0x1d7c00e80091482 0x263ae875f0956) (w 0x143dd401d8826 0x1c00e875a8053 0xa2a004c4b10012 0xbf41cd83671aaa))) (q (q (w 0x243af401d81b2 0x17c421c88f88013 0x197c05e8141155a 0x1114033837e805f) (w 0x34c21d8beb01fa 0x11d400440339b0e 0x5e08a8016806b 0xd63ae80350e69)) (q (w 0x11cc0044017802e 0x10623680088073 0x292a023c11f0435 0xd2c10283c300be) (w 0x11c3ac8067145e 0x5c01c80410eb6 0x9401a800909ce 0x2b43aa401785fa)))) (q (q (q (w 0x18a020c035002e 0x2a9c02184b9094a 0x274408a8935038e 0x180c53a861d0f36) (w 0x843ad4043804a 0x21ca021c31d0086 0xd2c25082ff0056 0x24273875906fa)) (q (w 0x2a9c259860314ea 0x9401c8043005a 0x5e01a80170082 0xe401a802d1245) (w 0x240188017802e 0x24236875a8057 0xae01584b70083 0x4440978e1d01fd))) (q (q (w 0x4ca021c7a901ce 0x1d5c12080430036 0x128c525401b894e 0x28bc10283c31a6e) (w 0x6c253834b00ce 0xac00b800909ce 0x12dc01a8041004a 0x10a200bc75d0082)) (q (w 0x3f41958051040e 0xbd414c80cf005a 0x6e0498181052a 0x6200bc0170ec9) (w 0x3bc000810d0636 0x9e400440018206 0x325a00cc735002e 0xbf4113828b0a5a)))))))) (q (q (q (q (q (q (w 0x352c01287550736 0x5c3ab8139002e 0xaac1f1809a8057 0x2441478c970a5a) (w 0x115401e80d905fa 0x9400e8016807b 0x5c056803c803b 0xdac05e85f0807b)) (q (w 0x21cc616869d0872 0x13f419881d502ba 0xb400d8aa70ec6 0x29d400e831d0056) (w 0xf401280170c06 0x4e00987668037 0x2b6201ec45509ce 0x941e98873173a))) (q (q (w 0xcc40ae83630eaa 0x5c0128dfd09fa 0x6a405283388083 0xf8c5ae805105ea) (w 0x1d54120876317ee 0xac00b8d4b0082 0xac09187568057 0x2400d803d0036)) (q (w 0x5a00dc019002e 0xdac017402b8272 0x13f4198815d185a 0x1a7400b8603004a) (w 0xcc027402f8d42 0x1a8c34e86cb005e 0x2b2c55380171b0e 0x943018a75005a)))) (q (q (q (w 0x6c0158019003a 0x2200ec0110033 0xae00b87551516 0x1d5c0538055094d) (w 0x743ad802b0012 0x6c00b80070032 0x2343ac40178eca 0x663aa80350072)) (q (w 0x6e00c80ad0069 0x1594628887d0089 0x845538b6f004a 0x640168017063a) (w 0x5c042801b0c06 0x663ae801b005a 0x6e3aa80090062 0x2400d80e90ead))) (q (q (w 0x126400b40098032 0x4e40048017804a 0x4a40134009802e 0x1d0c011874e802f) (w 0x6e00481188033 0x6200ec767000a 0x7400640198012 0x243b4401d8012)) (q (w 0x74258806e804b 0x2400d8007006e 0x1c5dd8754800f 0xfe43f340078036) (w 0x8407b801f0156 0x52010c0090126 0x6401082170002 0x249a000c009063a))))) (q (q (q (q (w 0x56070800f016e 0x1cd407b889f01ad 0x40058093003e 0x60048007063a) (w 0x540bf88f50531 0x140c18e801f004a 0x1c01680930a4e 0x2400680030002)) (q (w 0x42c14980a28003 0xa6414a803f062a 0x24c00f801502fe 0x140c3ff82170017) (w 0x382006c0030012 0x1ac03b8293007e 0x9410b83150216 0x340c08299052a))) (q (q (w 0x1c0498001063a 0x3c01f82928003 0x1e049804b00d6 0xc32006c0010ead) (w 0x9c19c80750242 0x1d6412082a7023a 0x1d9401b8025001a 0x1460d400f8012)) (q (w 0x2401b801b002b 0x8600080108033 0x1fca013c0c30ec5 0xae00187a30186) (w 0xac013809d0f49 0x1d743af838d0022 0x2401280010046 0xec5ac872e8023)))) (q (q (q (w 0x1e9c3f6874b01b2 0x3408187670022 0x8c3ae8005001e 0x2400c8037004a) (w 0x3e00c875e800b 0x4601184790f81 0x9e08184790e7d 0x44013847901a9)) (q (w 0x3c3aa80090002 0x240128037001a 0x2bbc1a78364801b 0x2fb453d812506e6) (w 0x462b284fd0db2 0x290c0f985ed0add 0x9e0048565120a 0x349a015c3ff076d))) (q (q (w 0xd3c604802b068e 0x1cf406c8011004e 0x1e643da802908f6 0xdc00087b30f62) (w 0x3401280230032 0x460018009000a 0x36401d8b590e55 0xc09687a30fd2)) (q (w 0xa61658606804f 0x2d643af803b0e35 0xdbc479402b81b2 0x172c462821106e6) (w 0x1c842068997128e 0xac3d080290076 0x79c01385650042 0x8c00680110026)))))) (q (q (q (q (w 0x1400c80250002 0x42c00340018012 0x60414a8299062a 0x5a002c093003e) (w 0x14281800b0092 0xc01280370002 0x112c10b40018012 0xda000c0250002)) (q (w 0x210400740058012 0x5452040078e6a 0x11e43af8001000e 0x1e00480370eb2) (w 0x16007861f0009 0x81c11e88b70339 0x5840c281bb0842 0x17cc30b84bd190e))) (q (q (w 0x624422864f077a 0x45a580930b52 0x3f407983828017 0x1d54000806701b2) (w 0x3600280070036 0x2b43b1809d0ec1 0xe00180090502 0xc00583110159)) (q (w 0x1407983990036 0x3c0068025000e 0x19c2db80fa8007 0x1c01b800108da) (w 0x260048005001e 0x1d5c05380cd1bb5 0x24012800100ce 0x1d9400380050006)))) (q (w 0x7404280008007 0x3ea001c02d0006 0x1c033802514c2 0x1400180090126) (w 0x92000c44b0002 0x1042e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h15 h28 h44 h46 h52 h58 h59 h60 h64 h79 h92 h108 h122 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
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
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4163,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1170 85),Z2019,Z3105⟩,⟨Z187,Z1341,(R (R u108 Z2270 108) u124 124),Z3470⟩,⟨(R (R Z644 u5 5) u15 15),Z1566,(R u121 Z2516 121),Z3820⟩,⟨Z971,(R Z1791 u33 33),Z2793,Z4033⟩⟩,⟨⟨(R u65 Z65 65),Z1202,Z2051,(R u46 Z3168 46)⟩,⟨Z403,(R u21 Z1452 21),(R u46 Z2335 46),Z3524⟩,⟨Z795,Z1609,(R Z2591 u122 122),Z3902⟩,⟨(R Z1036 u92 92),Z1831,Z2824,Z4056⟩⟩,⟨⟨(R u65 Z117 65),Z1226,(R u121 Z2093 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z499,Z1501,Z2385,Z3641⟩,⟨Z899,(R (R Z1658 u92 92) u128 128),(R Z2644 u123 123),Z3929⟩,⟨(R u21 Z1078 21),(R u37 Z1906 37),Z2859,Z4104⟩⟩,⟨⟨Z158,(R u121 Z1277 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3326⟩,⟨(R Z534 u15 15),Z1527,(R Z2430 u79 79),Z3752⟩,⟨Z936,Z1754,(R Z2698 u124 124),(R (R Z3973 u15 15) u79 79)⟩,⟨(R u21 Z1130 21),(R u37 Z1970 37),(R Z2910 u128 128),Z4126⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1187,Z2028,(R u57 Z3117 57)⟩,⟨(R Z270 u5 5),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R u108 Z2275 108) u124 124),Z3495⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R Z1579 u15 15),Z2551,Z3825⟩,⟨Z982,Z1801,Z2797,Z4039⟩⟩,⟨⟨(R u65 Z70 65),Z1213,Z2056,(R (R (R Z3205 u110 110) u122 122) u128 128)⟩,⟨(R u1 Z420 1),(R u21 Z1462 21),(R u46 Z2341 46),Z3550⟩,⟨Z820,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2606,Z3909⟩,⟨(R Z1040 u92 92),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2837,Z4063⟩⟩,⟨⟨(R u65 Z128 65),Z1231,(R u121 Z2106 121),(R (R Z3258 u123 123) u128 128)⟩,⟨(R Z507 u78 78),Z1507,Z2394,Z3649⟩,⟨(R Z908 u17 17),Z1725,Z2676,Z3933⟩,⟨(R u21 Z1083 21),(R u37 Z1911 37),Z2875,Z4110⟩⟩,⟨⟨Z163,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u108 Z2203 108),Z3352⟩,⟨Z546,Z1539,(R u46 Z2437 46),Z3757⟩,⟨Z945,(R Z1760 u97 97),Z2766,(R (R Z3980 u15 15) u79 79)⟩,⟨(R u21 Z1141 21),(R Z1983 u167 167),(R u57 Z2925 57),Z4133⟩⟩⟩,⟨⟨⟨Z35,Z1192,Z2033,(R u121 Z3137 121)⟩,⟨Z333,Z1379,(R u46 (R u37 Z2284 37) 46),Z3501⟩,⟨Z777,Z1586,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3868⟩,⟨Z989,(R Z1813 u97 97),(R Z2804 u117 117),Z4043⟩⟩,⟨⟨(R u1 Z90 1),Z1218,Z2064,(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨(R u65 Z440 65),(R u85 Z1481 85),(R u46 (R u14 Z2345 14) 46),Z3608⟩,⟨(R (R Z824 u78 78) u79 79),Z1635,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3916⟩,⟨(R u21 Z1050 21),(R u37 Z1875 37),Z2841,Z4069⟩⟩,⟨⟨Z141,(R u57 Z1245 57),Z2152,(R Z3263 u123 123)⟩,⟨Z515,Z1513,(R Z2408 u15 15),Z3665⟩,⟨Z923,Z1729,Z2683,(R (R Z3963 u15 15) u79 79)⟩,⟨(R u85 Z1106 85),(R u101 Z1937 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4115⟩⟩,⟨⟨Z174,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u108 Z2253 108),Z3384⟩,⟨(R Z560 u79 79),(R Z1550 u78 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3773⟩,⟨Z956,Z1771,Z2770,Z4022⟩,⟨(R Z1154 u151 151),(R u101 Z1995 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4140⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1197,Z2045,(R u121 Z3150 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1391 u92 92) u123 123),(R Z2325 u110 110),Z3517⟩,⟨(R u14 Z791 14),(R Z1600 u79 79),Z2583,Z3895⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1818,Z2813,Z4050⟩⟩,⟨⟨(R u1 Z103 1),Z1222,(R u57 Z2076 57),Z3231⟩,⟨(R u65 Z449 65),(R u85 Z1490 85),(R u46 (R u14 Z2349 14) 46),Z3613⟩,⟨Z895,(R (R Z1654 u92 92) u128 128),Z2630,Z3923⟩,⟨(R u85 Z1066 85),(R u101 Z1891 101),Z2851,Z4075⟩⟩,⟨⟨Z152,(R u121 Z1265 121),Z2185,Z3321⟩,⟨Z522,(R u14 Z1517 14),Z2414,Z3689⟩,⟨Z929,(R Z1735 u33 33),Z2692,(R (R Z3969 u15 15) u79 79)⟩,⟨(R u85 Z1110 85),(R u37 Z1959 37),(R Z2906 u128 128),Z4122⟩⟩,⟨⟨Z181,(R (R Z1337 u92 92) u122 122),(R u108 Z2260 108),Z3428⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1557,(R (R Z2485 u110 110) u128 128),Z3813⟩,⟨Z967,Z1782,(R Z2778 u53 53),Z4026⟩,⟨(R u85 Z1159 85),Z2009,(R u121 Z2942 121),Z4147⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4164,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1171 85),Z2021,(R u57 Z3106 57)⟩,⟨Z189,Z1353,(R (R u108 Z2272 108) u124 124),Z3488⟩,⟨Z663,Z1571,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3821⟩,⟨Z972,Z1797,Z2794,Z4034⟩⟩,⟨⟨(R u65 Z66 65),Z1203,Z2052,(R u46 Z3178 46)⟩,⟨Z405,(R u21 Z1456 21),(R u46 (R u14 Z2336 14) 46),Z3525⟩,⟨Z796,Z1614,(R Z2592 u122 122),Z3903⟩,⟨(R Z1037 u92 92),(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2829 u53 53),Z4057⟩⟩,⟨⟨(R u65 Z118 65),Z1227,(R u121 Z2096 121),Z3251⟩,⟨Z501,(R u14 Z1503 14),Z2387,Z3642⟩,⟨Z901,Z1712,(R Z2645 u123 123),Z3930⟩,⟨(R u21 Z1080 21),(R u46 (R u37 Z1907 37) 46),Z2862,Z4105⟩⟩,⟨⟨Z159,(R u121 Z1280 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3327⟩,⟨(R Z538 u15 15),Z1530,(R Z2431 u79 79),Z3754⟩,⟨Z941,Z1755,Z2753,(R (R Z3974 u15 15) u79 79)⟩,⟨(R u21 Z1131 21),(R u37 Z1971 37),(R Z2911 u128 128),Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1189,Z2029,(R u57 Z3118 57)⟩,⟨(R (R Z297 u69 69) u78 78),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2276,Z3496⟩,⟨(R u46 (R u14 Z681 14) 46),Z1580,Z2560,Z3854⟩,⟨(R Z983 u81 81),Z1808,Z2798,Z4040⟩⟩,⟨⟨(R u65 Z71 65),Z1215,Z2057,(R (R Z3206 u122 122) u128 128)⟩,⟨(R u1 Z421 1),(R Z1470 u157 157),(R u46 (R u14 Z2342 14) 46),Z3557⟩,⟨Z821,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2610,Z3910⟩,⟨(R Z1041 u92 92),Z1845,Z2838,Z4064⟩⟩,⟨⟨(R u65 Z129 65),Z1235,Z2117,(R (R Z3259 u123 123) u128 128)⟩,⟨(R Z508 u78 78),(R u14 Z1510 14),Z2399,Z3651⟩,⟨Z920,Z1726,Z2677,Z3936⟩,⟨(R u21 Z1085 21),(R u46 (R u37 Z1913 37) 46),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4112⟩⟩,⟨⟨Z164,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R Z2222 u123 123),Z3359⟩,⟨Z548,Z1541,(R u46 Z2439 46),Z3765⟩,⟨Z946,(R Z1761 u97 97),Z2767,Z4017⟩,⟨(R u21 Z1142 21),(R u101 Z1985 101),(R u57 Z2926 57),Z4134⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1193,Z2034,(R u121 Z3138 121)⟩,⟨Z336,Z1384,(R u37 Z2287 37),Z3503⟩,⟨(R u14 Z788 14),Z1588,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3870⟩,⟨Z990,(R Z1814 u97 97),Z2806,Z4046⟩⟩,⟨⟨(R u1 Z91 1),Z1219,(R u57 Z2067 57),Z3211⟩,⟨(R u65 Z441 65),(R u85 Z1482 85),(R u46 Z2346 46),Z3610⟩,⟨(R (R Z825 u78 78) u79 79),Z1640,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3917⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1879 37),Z2842,Z4070⟩⟩,⟨⟨Z149,(R u57 Z1248 57),(R (R Z2168 u110 110) u122 122),Z3317⟩,⟨Z516,(R u14 Z1514 14),Z2409,Z3666⟩,⟨Z924,Z1730,Z2685,(R (R Z3964 u15 15) u79 79)⟩,⟨(R u85 Z1107 85),(R u101 Z1941 101),Z2886,Z4116⟩⟩,⟨⟨Z175,Z1320,(R u108 Z2254 108),Z3424⟩,⟨Z565,(R Z1551 u78 78),(R u108 Z2466 108),Z3774⟩,⟨(R Z957 u17 17),Z1773,Z2771,Z4023⟩,⟨(R u85 Z1156 85),(R u101 Z1996 101),(R u121 Z2939 121),Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1199,Z2046,(R Z3155 u117 117)⟩,⟨(R Z375 u136 136),(R (R Z1392 u92 92) u123 123),(R u46 Z2330 46),Z3519⟩,⟨(R u14 Z792 14),(R Z1603 u79 79),Z2586,(R (R Z3897 u15 15) u79 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1819,Z2814,Z4053⟩⟩,⟨⟨(R u1 Z104 1),Z1223,(R u57 Z2080 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z455,(R u85 Z1493 85),(R u46 Z2350 46),Z3632⟩,⟨Z896,(R (R Z1655 u92 92) u128 128),Z2639,Z3924⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1895 101),Z2852,Z4077⟩⟩,⟨⟨Z155,(R u121 Z1268 121),Z2188,Z3322⟩,⟨Z528,Z1518,Z2416,Z3690⟩,⟨(R Z930 u81 81),(R Z1737 u33 33),(R Z2694 u124 124),(R (R Z3970 u15 15) u79 79)⟩,⟨(R u85 Z1111 85),(R u37 Z1960 37),(R Z2907 u128 128),Z4123⟩⟩,⟨⟨Z183,(R (R Z1338 u92 92) u122 122),(R u108 Z2262 108),Z3430⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1558,Z2488,Z3816⟩,⟨Z968,Z1785,Z2790,Z4027⟩,⟨(R u85 Z1166 85),Z2011,(R u121 Z2943 121),Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4167,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1180,Z2023,(R u57 Z3111 57)⟩,⟨Z192,Z1355,(R (R u108 Z2273 108) u124 124),Z3489⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R Z1574 u15 15),Z2541,Z3823⟩,⟨Z980,Z1798,Z2795,Z4035⟩⟩,⟨⟨(R u65 Z67 65),Z1205,Z2054,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z406,(R u21 Z1458 21),(R u46 (R u14 Z2339 14) 46),Z3545⟩,⟨Z797,(R (R Z1627 u28 28) u160 160),(R Z2593 u122 122),Z3906⟩,⟨Z1038,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2830 u53 53),Z4058⟩⟩,⟨⟨(R u65 Z125 65),Z1228,(R u121 Z2100 121),Z3252⟩,⟨Z505,Z1504,Z2388,Z3644⟩,⟨Z903,Z1723,(R Z2646 u123 123),Z3931⟩,⟨(R u21 Z1081 21),(R u37 Z1908 37),Z2863,Z4106⟩⟩,⟨⟨Z160,(R Z1282 u81 81),(R u108 Z2198 108),Z3328⟩,⟨Z541,Z1533,(R Z2433 u79 79),Z3755⟩,⟨Z943,Z1757,Z2764,(R (R Z3977 u15 15) u79 79)⟩,⟨(R u21 Z1133 21),(R u37 Z1972 37),(R u57 Z2923 57),Z4131⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1190,Z2030,(R Z3129 u53 53)⟩,⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u46 (R u37 Z2278 37) 46),Z3498⟩,⟨(R u46 (R u14 Z687 14) 46),Z1583,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3865⟩,⟨(R Z985 u81 81),Z1810,(R Z2802 u117 117),Z4041⟩⟩,⟨⟨Z87,Z1216,Z2062,(R (R (R Z3207 u110 110) u122 122) u128 128)⟩,⟨(R (R Z429 u10 10) u137 137),(R u85 Z1475 85),(R u46 Z2343 46),Z3560⟩,⟨Z822,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2613,Z3911⟩,⟨(R u21 Z1044 21),Z1867,Z2839,Z4067⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1239 57),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R Z3260 u123 123) u128 128)⟩,⟨(R Z511 u78 78),Z1511,(R Z2404 u15 15),Z3661⟩,⟨Z921,Z1727,Z2679,Z3938⟩,⟨(R u85 Z1103 85),(R u101 Z1932 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4113⟩⟩,⟨⟨Z172,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u108 Z2250 108),Z3372⟩,⟨Z554,Z1544,Z2444,Z3767⟩,⟨Z953,Z1765,Z2768,Z4018⟩,⟨(R u21 Z1143 21),(R u101 Z1986 101),(R u57 Z2927 57),Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1195,Z2035,(R u121 Z3143 121)⟩,⟨(R (R Z348 u69 69) u79 79),(R (R Z1389 u92 92) u123 123),(R u37 Z2290 37),Z3505⟩,⟨(R u14 Z789 14),Z1592,Z2574,Z3871⟩,⟨Z992,(R Z1815 u97 97),Z2811,Z4048⟩⟩,⟨⟨(R u1 Z92 1),Z1220,(R u57 Z2070 57),Z3225⟩,⟨(R u65 Z443 65),(R u85 Z1487 85),(R u46 (R u14 Z2347 14) 46),Z3611⟩,⟨Z883,Z1646,(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z3919 u15 15) u79 79)⟩,⟨(R u85 Z1060 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2849,Z4071⟩⟩,⟨⟨Z150,(R u57 Z1251 57),Z2170,Z3318⟩,⟨Z520,Z1515,Z2411,Z3668⟩,⟨Z925,Z1732,Z2686,(R (R Z3965 u15 15) u79 79)⟩,⟨(R u85 Z1108 85),(R Z1957 u110 110),Z2889,Z4117⟩⟩,⟨⟨Z177,Z1331,(R u108 Z2256 108),Z3425⟩,⟨Z570,Z1553,(R u108 Z2468 108),Z3810⟩,⟨(R Z959 u17 17),Z1774,(R Z2776 u53 53),Z4024⟩,⟨(R u85 Z1157 85),(R u101 Z1998 101),(R u121 Z2940 121),Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1200,Z2047,Z3158⟩,⟨Z388,(R Z1393 u123 123),(R u46 Z2332 46),Z3521⟩,⟨(R u14 Z793 14),Z1606,(R Z2588 u122 122),Z3900⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1822,Z2815,Z4054⟩⟩,⟨⟨(R u65 Z115 65),Z1224,(R u57 Z2083 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z488,Z1496,Z2382,Z3635⟩,⟨Z897,(R Z1656 u128 128),(R Z2641 u123 123),Z3925⟩,⟨Z1076,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2855 u117 117),Z4078⟩⟩,⟨⟨Z156,(R u121 Z1271 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3323⟩,⟨Z532,(R u14 Z1519 14),Z2420,Z3703⟩,⟨(R Z932 u81 81),Z1750,(R Z2695 u124 124),(R (R Z3971 u15 15) u79 79)⟩,⟨Z1128,(R u37 Z1961 37),Z2908,Z4124⟩⟩,⟨⟨Z184,(R Z1339 u122 122),(R u108 Z2264 108),Z3445⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1560,(R u57 Z2490 57),Z3817⟩,⟨Z969,(R Z1787 u33 33),Z2791,Z4030⟩,⟨(R u85 Z1168 85),Z2016,(R u121 Z2944 121),Z4152⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1182,Z2025,(R u57 Z3112 57)⟩,⟨Z193,Z1358,(R (R u108 Z2274 108) u124 124),Z3491⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R Z1577 u15 15),Z2547,Z3824⟩,⟨Z981,Z1799,Z2796,Z4038⟩⟩,⟨⟨(R u65 Z69 65),Z1206,Z2055,Z3193⟩,⟨(R u1 Z417 1),(R u21 Z1461 21),(R u46 Z2340 46),Z3546⟩,⟨(R Z802 u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2594,Z3908⟩,⟨(R Z1039 u92 92),(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2832 u53 53),Z4061⟩⟩,⟨⟨(R u65 Z127 65),Z1230,(R u121 Z2102 121),Z3257⟩,⟨(R Z506 u78 78),(R u14 Z1506 14),Z2390,Z3645⟩,⟨(R Z906 u17 17),Z1724,Z2674,Z3932⟩,⟨(R u21 Z1082 21),(R u46 (R u37 Z1910 37) 46),Z2869,Z4107⟩⟩,⟨⟨Z161,Z1288,(R u108 Z2201 108),Z3351⟩,⟨Z542,Z1537,Z2435,Z3756⟩,⟨Z944,Z1758,Z2765,(R (R Z3979 u15 15) u79 79)⟩,⟨(R u21 Z1140 21),(R u37 Z1974 37),(R u57 Z2924 57),Z4132⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1191,Z2031,(R u121 Z3132 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u46 (R u37 Z2281 37) 46),Z3500⟩,⟨(R (R u14 (R Z692 u10 10) 14) u142 142),Z1584,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3866⟩,⟨(R Z988 u81 81),Z1811,(R Z2803 u117 117),Z4042⟩⟩,⟨⟨Z88,Z1217,Z2063,(R (R Z3209 u110 110) u122 122)⟩,⟨(R u65 Z434 65),(R u85 Z1478 85),(R u46 (R u14 Z2344 14) 46),Z3606⟩,⟨Z823,Z1634,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3914⟩,⟨(R u21 Z1046 21),(R u37 Z1873 37),Z2840,Z4068⟩⟩,⟨⟨Z139,(R u57 Z1242 57),(R u108 Z2147 108),(R (R Z3262 u123 123) u128 128)⟩,⟨Z512,(R u14 Z1512 14),(R Z2406 u15 15),Z3663⟩,⟨Z922,Z1728,Z2680,Z3939⟩,⟨(R u85 Z1104 85),(R u101 Z1934 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4114⟩⟩,⟨⟨Z173,(R (R (R Z1313 u10 10) u58 58) u154 154),(R u108 Z2251 108),Z3375⟩,⟨Z558,(R Z1547 u78 78),(R u46 Z2450 46),Z3769⟩,⟨Z954,Z1770,Z2769,Z4019⟩,⟨(R u21 Z1144 21),(R u101 Z1987 101),(R u57 Z2928 57),Z4139⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1196,Z2043,(R u121 Z3144 121)⟩,⟨(R (R Z350 u69 69) u79 79),(R (R Z1390 u92 92) u123 123),(R u101 Z2322 101),Z3506⟩,⟨(R u14 Z790 14),Z1597,Z2580,Z3872⟩,⟨Z1001,(R Z1817 u97 97),Z2812,Z4049⟩⟩,⟨⟨(R u1 Z102 1),Z1221,(R u57 Z2074 57),Z3227⟩,⟨(R u65 Z447 65),(R u85 Z1488 85),(R u46 (R u14 Z2348 14) 46),Z3612⟩,⟨Z894,(R Z1653 u92 92),Z2626,Z3922⟩,⟨(R u85 Z1062 85),(R u101 Z1889 101),Z2850,Z4072⟩⟩,⟨⟨Z151,(R Z1256 u17 17),Z2183,Z3319⟩,⟨Z521,(R u14 Z1516 14),Z2413,Z3670⟩,⟨Z927,(R Z1734 u33 33),Z2689,(R (R Z3966 u15 15) u79 79)⟩,⟨(R u85 Z1109 85),Z1958,Z2897,Z4120⟩⟩,⟨⟨Z179,(R (R Z1336 u92 92) u122 122),(R u108 Z2258 108),Z3427⟩,⟨(R (R (R Z587 u10 10) u44 44) u140 140),Z1554,(R u108 Z2479 108),Z3811⟩,⟨(R Z962 u17 17),Z1775,(R Z2777 u53 53),Z4025⟩,⟨(R u85 Z1158 85),(R u101 Z2000 101),(R u121 Z2941 121),Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1201,Z2049,(R u46 Z3166 46)⟩,⟨Z402,(R u21 Z1449 21),(R u46 (R u14 Z2333 14) 46),Z3522⟩,⟨Z794,Z1608,(R Z2589 u122 122),Z3901⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1825,Z2823,Z4055⟩⟩,⟨⟨(R u65 Z116 65),Z1225,(R Z2086 u33 33),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z495,Z1500,Z2383,Z3639⟩,⟨Z898,(R (R Z1657 u92 92) u128 128),(R Z2642 u123 123),Z3928⟩,⟨(R u21 Z1077 21),Z1905,(R Z2856 u117 117),Z4103⟩⟩,⟨⟨Z157,(R u121 Z1274 121),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3325⟩,⟨(R Z533 u15 15),(R u14 Z1520 14),Z2425,Z3749⟩,⟨(R Z934 u81 81),Z1752,(R Z2697 u124 124),(R (R Z3972 u15 15) u79 79)⟩,⟨Z1129,(R u37 Z1969 37),(R Z2909 u128 128),Z4125⟩⟩,⟨⟨Z186,(R (R Z1340 u92 92) u122 122),(R u108 Z2267 108),Z3446⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1562,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3818⟩,⟨Z970,(R Z1788 u33 33),Z2792,Z4032⟩,⟨(R u85 Z1169 85),Z2017,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4153⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
