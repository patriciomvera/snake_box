import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s2753174 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136351522422836) (lf 57349) (lf 57349)) (lf 8560118005452542083208) (lf 1794255) (lf 2023635)) (node (node (lf 112711552868493) (lf 138555109113976) (lf 112711552868493) (lf 112711552868493)) (lf 401449) (lf 414377900465750036) (lf 69827176415294)) (node (lf 118209782145171) (lf 136351858458792) (lf 17181688016) (lf 3195205)) (node (lf 88255274414894044026257412) (lf 1614019) (lf 16712016103) (lf 1277987))) (node (node (node (lf 2483101701) (lf 14362001475) (lf 2483101701) (lf 2483101701)) (lf 1925295) (lf 15906480269) (lf 16577781975)) (node (lf 936828446616682632) (lf 12550856883) (lf 122609976631495) (lf 141304291885304)) (node (lf 14698127515) (lf 16845856923) (lf 486444291670442020) (lf 3211601)) (node (lf 30239724216359) (lf 125908377247941) (lf 2056427) (lf 11274616867))) (node (node (node (lf 1543577607) (lf 117661971955796) (lf 1543577607) (lf 1543577607)) (lf 11611185293) (lf 13893165199) (lf 8523833435)) (node (lf 14161207443) (lf 846777897163571348) (lf 16846151899) (lf 3293461)) (node (lf 10403111055) (lf 139100905971869) (lf 495453140528414758) (lf 3342687)) (node (lf 127004935774343) (lf 15503777927) (lf 1135037413930401964) (lf 15436374118))) (node (node (node (lf 7305658333200028598407) (lf 15301697636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819243183) (lf 5704933395) (lf 68726725247036)) (node (lf 117108525670533) (lf 105015642742935) (lf 17114587351) (lf 3309863)) (node (lf 1351843) (lf 17114325179) (lf 9076870068535266164902) (lf 1179683)) (node (lf 101716168335525) (lf 127557309087880) (lf 1144045712696787118) (lf 125355600674856)))) (node (node (node (node (lf 1106053) (lf 13087719478) (lf 1106053) (lf 1106053)) (lf 483373) (lf 1679437) (lf 2056371)) (node (lf 918828891648401540) (lf 97318457409680) (lf 14295908500) (lf 140204578824383)) (node (lf 118209782145159) (lf 4094124059) (lf 6913040483) (lf 3162439)) (node (lf 99517145063557) (lf 1613893) (lf 136904835899561) (lf 12215091254))) (node (node (node (lf 4630814725) (lf 15435874371) (lf 4630814725) (lf 4630814725)) (lf 1417261) (lf 6376005711) (lf 2039929)) (node (lf 936845489248239752) (lf 33538661834789) (lf 999917328870719638) (lf 3227907)) (node (lf 14698373275) (lf 8389107771) (lf 130307497435301) (lf 3277139)) (node (lf 56627600613383) (lf 8412670172895966150788) (lf 7315693613) (lf 12214255651))) (node (node (node (lf 4764917767) (lf 15772319828) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 1712209) (lf 16980599003)) (node (lf 3556941843) (lf 1499191) (lf 68725718556749) (lf 3244315)) (node (lf 14966841487) (lf 1135011022429847708) (lf 135805726957799) (lf 3178861)) (node (lf 127005875298439) (lf 127008023044231) (lf 7449927727) (lf 16643981347))) (node (node (node (lf 1188972292462395396) (lf 139653278580836) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 11745419407) (lf 14430150867) (lf 140754468946156)) (node (lf 954862087049461892) (lf 9076653869361651925158) (lf 2089183) (lf 3244331)) (node (lf 1351717) (lf 17114325167) (lf 66527500755045) (lf 12214992950)) (node (lf 101716168335497) (lf 745549) (lf 60480388137008) (lf 136350717116456)))) (node (node (node (node (lf 1204359) (lf 126456051843126) (lf 1204359) (lf 1204359)) (lf 876603) (lf 6241755205) (lf 1126035161941164210)) (node (lf 113809185431687) (lf 3557187603) (lf 1761367) (lf 9445881521099733975230)) (node (lf 188425) (lf 8254906427) (lf 59930162520133) (lf 3342663)) (node (lf 125906229502117) (lf 11953868503918561476612) (lf 1925227) (lf 14362574934))) (node (node (node (lf 13221568645) (lf 1597547) (lf 13221568645) (lf 13221568645)) (lf 4094009381) (lf 7449862223) (lf 1153058410315186360)) (node (lf 3422740499) (lf 29140413874196) (lf 9076798001593970114710) (lf 3318163)) (node (lf 103914386186381) (lf 8389107757) (lf 1062975421309026468) (lf 3293533)) (node (lf 88859811084653856798556166) (lf 56630687883271) (lf 68726792429645) (lf 1597603))) (node (node (node (lf 11208302727) (lf 125358687682646) (lf 11208302727) (lf 11208302727)) (lf 7449485359) (lf 14027448465) (lf 16846119099)) (node (lf 5704425477) (lf 34088551858198) (lf 69825364451415) (lf 3227941)) (node (lf 122058542629006) (lf 4228309039) (lf 127008828350631) (lf 3260783)) (node (lf 1384489) (lf 15638077639) (lf 69826438291503) (lf 17046683683))) (node (node (node (lf 92918464454789) (lf 138553901154406) (lf 92918464454789) (lf 92918464454789)) (lf 8781505959783715618958) (lf 14430134419) (lf 140754468831420)) (node (lf 3691175943) (lf 9076653868811560468630) (lf 140202699579599) (lf 3227955)) (node (lf 55528894308389) (lf 516145) (lf 66527500754985) (lf 14362476630)) (node (lf 128104984289445) (lf 876623) (lf 1007699) (lf 12080144436)))) (node (node (node (node (lf 1597587) (lf 138550679928886) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 15906513101) (lf 16712130743)) (node (lf 13892706439) (lf 92484965266054652776169490) (lf 51682885648406) (lf 141304359002361)) (node (lf 155037179535378) (lf 16845873339) (lf 59930162274341) (lf 3260747)) (node (lf 8412490009117514285188) (lf 13758931077) (lf 1007723) (lf 1925276))) (node (node (node (lf 13221666949) (lf 16912449603) (lf 13221666949) (lf 13221666949)) (lf 12685025453) (lf 16040730831) (lf 2056315)) (node (lf 12013707411) (lf 103916265447573) (lf 8255152219) (lf 3227913)) (node (lf 103364630364308) (lf 139100906021045) (lf 61029808365639) (lf 3244383)) (node (lf 96218610196615) (lf 15503843527) (lf 139104127590573) (lf 14362632278))) (node (node (node (lf 13355835527) (lf 136353804124246) (lf 13355835527) (lf 13355835527)) (lf 4228243471) (lf 1712273) (lf 68726792364093)) (node (lf 99516339626131) (lf 105015777091751) (lf 14967070935) (lf 3162407)) (node (lf 303139) (lf 69823216672815) (lf 9076870068535266394310) (lf 3187075)) (node (lf 468396903785332744) (lf 127557309087940) (lf 131407143362735) (lf 11274838056))) (node (node (node (lf 756683911430455428) (lf 16912449643) (lf 756683911430455428) (lf 756683911430455428)) (lf 401455) (lf 51132995510293) (lf 69827243532351)) (node (lf 47832446984199) (lf 136901614280873) (lf 17248805073) (lf 3277117)) (node (lf 55528357404677) (lf 565315) (lf 8121032745) (lf 1925264)) (node (lf 128105521160329) (lf 1695949) (lf 679987) (lf 125356405981236))))) (node (node (node (node (node (lf 155653) (lf 138550545711156) (lf 155653) (lf 155653)) (lf 8560118009301034123400) (lf 1794243) (lf 2023603)) (node (node (lf 95118293049477) (lf 139654620758136) (lf 95118293049477) (lf 95118293049477)) (lf 97318524493969) (lf 50583239688212) (lf 69826371108926)) (node (lf 12282159239) (lf 1531963) (lf 17181688016) (lf 3227973)) (node (lf 99517413531813) (lf 1630403) (lf 136904835915945) (lf 1335452))) (node (node (node (lf 4630585349) (lf 14362894422) (lf 4630585349) (lf 4630585349)) (lf 1532067) (lf 1062963875027648652) (lf 16577781943)) (node (lf 7674638247921714299016) (lf 12282388627) (lf 135804653068487) (lf 3162371)) (node (lf 120407060603027) (lf 9224227824150620029082) (lf 486445941139210276) (lf 3244369)) (node (lf 56628003282983) (lf 117111747289221) (lf 1941613) (lf 11275624488))) (node (node (node (lf 2617319431) (lf 125358553464916) (lf 2617319431) (lf 2617319431)) (lf 15906218149) (lf 16040845519) (lf 8523833403)) (node (lf 14161240211) (lf 828761849185206420) (lf 14698569883) (lf 3277079)) (node (lf 14966546583) (lf 139100905906333) (lf 468430992672604198) (lf 3162467)) (node (lf 100617059360903) (lf 127008023109831) (lf 1957999) (lf 1925155))) (node (node (node (lf 1122313) (lf 15772450916) (lf 1122313) (lf 1122313)) (lf 11879702671) (lf 6107619411) (lf 141304224768237)) (node (lf 117110136348821) (lf 135802505322663) (lf 1827031) (lf 3326247)) (node (lf 1368227) (lf 12819292335) (lf 9076870067985174806694) (lf 1335440)) (node (lf 101716705222823) (lf 127557309071496) (lf 7449976881) (lf 126455112319016)))) (node (node (node (node (lf 1204357) (lf 116560447045686) (lf 1204357) (lf 1204357)) (lf 876589) (lf 5436448837) (lf 1859795)) (node (lf 918828892453707908) (lf 1466419) (lf 117112082825364) (lf 140203773386943)) (node (lf 963870385950048390) (lf 8254890043) (lf 106993846205060452603936802) (lf 3211591)) (node (lf 125906229469349) (lf 55531042086981) (lf 15638241449) (lf 1278019))) (node (node (node (lf 9463472261) (lf 15436636262) (lf 9463472261) (lf 9463472261)) (lf 3288703013) (lf 7449747535) (lf 141303956299961)) (node (lf 1204243) (lf 33538661720085) (lf 1108007568553951382) (lf 3252619)) (node (lf 981886983818403986) (lf 68723570860085) (lf 1062977070778040516) (lf 3178845)) (node (lf 56628540203047) (lf 1630279) (lf 8389501005) (lf 12215148598))) (node (node (node (lf 4765048839) (lf 136353669906516) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 184723389923404) (lf 16980598971)) (node (lf 5704425491) (lf 34638307680295) (lf 1567303803656110156) (lf 3326235)) (node (lf 104463940632718) (lf 1564735) (lf 131407277777095) (lf 3309933)) (node (lf 6715398561535624495238) (lf 8486466157489704943750) (lf 8523735119) (lf 16644333688))) (node (node (node (lf 92918464454791) (lf 15435915366) (lf 92918464454791) (lf 92918464454791)) (lf 16040452263) (lf 14698586323) (lf 1153060609606910140)) (node (lf 1237015) (lf 9076653869361651925142) (lf 140202699612375) (lf 3260715)) (node (lf 29140078370853) (lf 1144019321196298414) (lf 57731273498665) (lf 1179715)) (node (lf 128105521160359) (lf 876621) (lf 60480119504944) (lf 138549740404776)))) (node (node (node (node (lf 1335431) (lf 12214689846) (lf 1335431) (lf 1335431)) (lf 10994736881380318609442) (lf 7315497029) (lf 17114800375)) (node (lf 11745239183) (lf 3959873587) (lf 52232641470535) (lf 9445881521099197104318)) (node (lf 172041) (lf 4501284810151336230938) (lf 59930162520101) (lf 3162443)) (node (lf 125905692565637) (lf 11953940561512599404548) (lf 893035) (lf 15302099044))) (node (node (node (lf 11074117765) (lf 1925315) (lf 11074117765) (lf 11074117765)) (lf 7315234853) (lf 6375989263) (lf 140754200477880)) (node (lf 3025491222364862709779) (lf 32988905898004) (lf 1794139) (lf 3326211)) (node (lf 103914386137229) (lf 68723570810925) (lf 1062977070777794724) (lf 3342685)) (node (lf 88859811120682653817520134) (lf 12027664488512300269574) (lf 68726792429613) (lf 14227767331))) (node (node (node (lf 13355786375) (lf 126458199326806) (lf 13355786375) (lf 13355786375)) (lf 4228243495) (lf 1712333) (lf 9372081034554964132026)) (node (lf 5704687637) (lf 30239925518358) (lf 69825364418639) (lf 3260709)) (node (lf 122058542596238) (lf 8523341879) (lf 135805726941383) (lf 3285391)) (node (lf 26940786663461) (lf 15637995657) (lf 110621361574202983892762670) (lf 17046986878))) (node (node (node (lf 9731907717) (lf 139653412798566) (lf 9731907717) (lf 9731907717)) (lf 1450033) (lf 14698569875) (lf 2089087)) (node (lf 5838659591) (lf 101717107974313) (lf 14967038159) (lf 3277107)) (node (lf 55528088969221) (lf 499761) (lf 8121032805) (lf 15302000740)) (node (lf 101716168319113) (lf 745539) (lf 1007667) (lf 13087703092)))) (node (node (node (node (lf 873787397950718084) (lf 139650191573046) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925293) (lf 14027432077) (lf 17114783975)) (node (lf 13892968591) (lf 12282405043) (lf 47834259308566) (lf 17249067261)) (node (lf 155037179789339) (lf 12819325083) (lf 486445941139456068) (lf 3293515)) (node (lf 8412526037914533249156) (lf 15369674949) (lf 1941739) (lf 16644276344))) (node (node (node (lf 13221798021) (lf 16913031292) (lf 13221798021) (lf 13221798021)) (lf 11879686285) (lf 14027448463) (lf 8523849851)) (node (lf 14161191059) (lf 101716973625493) (lf 6376087635) (lf 3293449)) (node (lf 103364630364300) (lf 139100906021021) (lf 56631493189671) (lf 3277151)) (node (lf 127005338443943) (lf 13893165191) (lf 130307497500845) (lf 15301640227))) (node (node (node (lf 11208417415) (lf 138552827412566) (lf 11208417415) (lf 11208417415)) (lf 7449600047) (lf 1728595) (lf 68727664902236)) (node (lf 117108525670547) (lf 105015777091735) (lf 17114587355) (lf 3211559)) (node (lf 319523) (lf 11732696719070832541742) (lf 9076870068535266394278) (lf 3219847)) (node (lf 468400752277372936) (lf 114362498449544) (lf 140203773255855) (lf 13087604776))) (node (node (node (lf 86321394720901) (lf 16913358972) (lf 86321394720901) (lf 86321394720901)) (lf 3288703017) (lf 50583239802948) (lf 69826438225983)) (node (lf 10256777044238822162438) (lf 101717040857256) (lf 17181688016) (lf 3277119)) (node (lf 55528894275589) (lf 581699) (lf 136904835916005) (lf 16644178040)) (node (lf 6789194545579406164104) (lf 1679555) (lf 67076786634802) (lf 126455917625396))))) (node (node (node (node (node (lf 155655) (lf 139650057355316) (lf 155655) (lf 155655)) (lf 8560118009301034107016) (lf 1925339) (lf 2056419)) (node (node (lf 112710479093893) (lf 139654889193596) (lf 112710479093893) (lf 112710479093893)) (lf 97318390276241) (lf 117112149942421) (lf 141304358985967)) (node (lf 14429642887) (lf 4228358203) (lf 2097360) (lf 3293509)) (node (lf 95119098552453) (lf 1728707) (lf 15638257833) (lf 11275567144))) (node (node (node (lf 2483200005) (lf 15301640259) (lf 2483200005) (lf 2483200005)) (lf 1925307) (lf 1695823) (lf 16577650871)) (node (lf 936845489248256140) (lf 12550824083) (lf 122609976533143) (lf 3187075)) (node (lf 12550627475) (lf 1548349) (lf 130307766132933) (lf 3293521)) (node (lf 30239321546759) (lf 125907840311429) (lf 8389501029) (lf 12080021539))) (node (node (node (lf 4764803079) (lf 126458065109076) (lf 4764803079) (lf 4764803079)) (lf 12684992653) (lf 16040714383) (lf 114248139091603012690067514)) (node (lf 7748434236364146507923) (lf 846776247694688404) (lf 1126021967331868826) (lf 3293463)) (node (lf 14966546575) (lf 851282596235411612) (lf 495453140528185382) (lf 3309923)) (node (lf 127005875364007) (lf 118211393151111) (lf 8523735143) (lf 1335403))) (node (node (node (lf 2751537159) (lf 136354743648356) (lf 2751537159) (lf 2751537159)) (lf 16040468655) (lf 5839151123) (lf 139105067180221)) (node (lf 117110136283269) (lf 135801968320663) (lf 17114587343) (lf 3162411)) (node (lf 1466531) (lf 140200551833775) (lf 1908841) (lf 11275468840)) (node (lf 97318121824393) (lf 647245) (lf 7449944113) (lf 11275165736)))) (node (node (node (node (lf 1335429) (lf 117659958689846) (lf 1335429) (lf 1335429)) (lf 483375) (lf 6241787981) (lf 1859763)) (node (lf 9731956871) (lf 3691421747) (lf 117112082825364) (lf 9445881521099734106334)) (node (lf 188437) (lf 4228341811) (lf 15504023779) (lf 3227975)) (node (lf 125905424130181) (lf 46734412128261) (lf 16712016041) (lf 1597596))) (node (node (node (lf 10000343173) (lf 876611) (lf 10000343173) (lf 10000343173)) (lf 4094042157) (lf 6375989319) (lf 141303956185273)) (node (lf 1543675923) (lf 32988906012708) (lf 1108003719927611542) (lf 3260675)) (node (lf 86322065875085) (lf 4094074925) (lf 1062977070778040484) (lf 3244381)) (node (lf 56628540137479) (lf 56630687948871) (lf 8389500973) (lf 1597475))) (node (node (node (lf 9597689991) (lf 138552693194836) (lf 9597689991) (lf 9597689991)) (lf 3288719399) (lf 1712335) (lf 17114816731)) (node (lf 46732801122323) (lf 34638307581975) (lf 1567320846287716428) (lf 3178789)) (node (lf 122056126677134) (lf 4228341815) (lf 131407277777063) (lf 3342701)) (node (lf 8486285992611741450374) (lf 14027382981) (lf 8523735087) (lf 16912449571))) (node (node (node (lf 9731907719) (lf 15772467302) (lf 9731907719) (lf 9731907719)) (lf 16040583343) (lf 14295916691) (lf 140754468946108)) (node (lf 3691175955) (lf 9076626847213796245654) (lf 14967070935) (lf 3309867)) (node (lf 55528357437477) (lf 4228358193) (lf 8121032807) (lf 1597584)) (node (lf 101716705222821) (lf 647235) (lf 59380607877168) (lf 139649252048936)))) (node (node (node (node (lf 1597575) (lf 15772074038) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 7315628109) (lf 16712130791)) (node (lf 13892722831) (lf 3691405331) (lf 52232641372183) (lf 9445881518900173848766)) (node (lf 1476558856) (lf 12819341499) (lf 55531981545509) (lf 3195211)) (node (lf 125906229436549) (lf 14295867589) (lf 909419) (lf 15436316774))) (node (node (node (lf 13221601413) (lf 16643981379) (lf 13221601413) (lf 13221601413)) (lf 7315365933) (lf 14027448519) (lf 136905708339384)) (node (lf 10134659219) (lf 101716973740197) (lf 6376104027) (lf 3350935)) (node (lf 846763051944411276) (lf 11658900734477227950124) (lf 1892455) (lf 3162463)) (node (lf 88859811120685952352403462) (lf 12027736546106338197510) (lf 110016824868412175078228012) (lf 14228414548))) (node (node (node (lf 10134610055) (lf 14362173526) (lf 10134610055) (lf 10134610055)) (lf 3154436111) (lf 14027432081) (lf 2072701)) (node (lf 46732801122309) (lf 34088551759894) (lf 1576312102422495310) (lf 3309861)) (node (lf 999903581216882830) (lf 8523341871) (lf 131407143297191) (lf 3342703)) (node (lf 22542605918217) (lf 15638077637) (lf 140203773452495) (lf 98967321215016))) (node (node (node (lf 11342520453) (lf 16643981419) (lf 11342520453) (lf 11342520453)) (lf 3288719401) (lf 8043744303020015894674) (lf 69827243663455)) (node (lf 5838921751) (lf 136901614297269) (lf 17114587351) (lf 3309875)) (node (lf 29140078338053) (lf 4161241136) (lf 7047258153) (lf 15436218470)) (node (lf 101716705222793) (lf 876635) (lf 811091) (lf 116560312827956)))) (node (node (node (node (lf 1089541) (lf 14227767363) (lf 1089541) (lf 1089541)) (lf 1433763) (lf 15906480325) (lf 17114783959)) (node (lf 927837190414786694) (lf 12550840499) (lf 51682885550102) (lf 17249067257)) (node (lf 10537361555) (lf 16845889723) (lf 486445941139456036) (lf 3342667)) (node (lf 8412526040113556504708) (lf 14295801989) (lf 1958123) (lf 16912711804))) (node (node (node (lf 7231862348606289805445) (lf 17046683715) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15906250925) (lf 14966972615) (lf 8389615707)) (node (lf 10403111059) (lf 103915996881045) (lf 8255168603) (lf 3326217)) (node (lf 846763051944411276) (lf 103915996946589) (lf 61029808136231) (lf 3293535)) (node (lf 100616656707719) (lf 15503909063) (lf 139104127393965) (lf 15302156388))) (node (node (node (lf 13355901063) (lf 139652339056726) (lf 13355901063) (lf 13355901063)) (lf 4058562945784431820814) (lf 5839167571) (lf 68727664902204)) (node (lf 117110136283283) (lf 101717107859607) (lf 1827035) (lf 3227943)) (node (lf 417827) (lf 12819325111) (lf 8781695141208057757862) (lf 3342715)) (node (lf 468400752277356552) (lf 1044949476048404616) (lf 1144045712696983758) (lf 116559507521576))) (node (node (node (lf 95118293082253) (lf 17046683755) (lf 95118293082253) (lf 95118293082253)) (lf 3288703017) (lf 50583239802900) (lf 69827176546398)) (node (lf 12282159251) (lf 136351858475188) (lf 1818832) (lf 3350935)) (node (lf 88253503491431971867082756) (lf 680003) (lf 15638257893) (lf 16912613500)) (node (lf 8560118009301034123428) (lf 1794253) (lf 2056439) (lf 12080472116))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12214362166) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 385069) (lf 1053962173398220994) (lf 2056403)) (node (lf 112711552966797) (lf 97318457409704) (lf 14295908548) (lf 141304358887615)) (node (lf 14429905047) (lf 4094124083) (lf 1859683) (lf 3342661)) (node (lf 125905692598437) (lf 1859779) (lf 16712016101) (lf 12080873524))) (node (node (node (lf 4630683653) (lf 15302418532) (lf 4630683653) (lf 4630683653)) (lf 1053944579064430754) (lf 5436465223) (lf 9372063017957162926262)) (node (lf 936845489248256136) (lf 1482805) (lf 1108007568553951430) (lf 3195139)) (node (lf 14698111123) (lf 4094124085) (lf 128108474179749) (lf 3342673)) (node (lf 56628540153895) (lf 125908377182341) (lf 7315693645) (lf 12080930868))) (node (node (node (lf 2617434119) (lf 14227955796) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 8781650092566125265038) (lf 17114833147)) (node (lf 1220629) (lf 846777897163456660) (lf 68725718605909) (lf 3162395)) (node (lf 14966841499) (lf 1135011022429913260) (lf 495452590436827174) (lf 3342691)) (node (lf 127005338427527) (lf 127007486173319) (lf 7449927759) (lf 1925283))) (node (node (node (lf 2751537157) (lf 138553766936676) (lf 2751537157) (lf 2751537157)) (lf 12819226791) (lf 102157552558725185994768402) (lf 141304224653501)) (node (lf 810733704834072708) (lf 7010591510958326464662) (lf 1827023) (lf 3195179)) (node (lf 1859747) (lf 17114325175) (lf 7047274597) (lf 12080775220)) (node (lf 128104984289447) (lf 630851) (lf 60480388137040) (lf 15771959336)))) (node (node (node (node (lf 1597573) (lf 125356540198966) (lf 1597573) (lf 1597573)) (lf 876591) (lf 7315529805) (lf 1728691)) (node (lf 96216999387271) (lf 3959857203) (lf 14295793812) (lf 9445881521099734106302)) (node (lf 1543675913) (lf 4228341787) (lf 1876069) (lf 3293511)) (node (lf 99517413499013) (lf 55531042021381) (lf 1117020816129425576) (lf 14228357204))) (node (node (node (lf 11074084997) (lf 1925187) (lf 11074084997) (lf 11074084997)) (lf 7315267629) (lf 7449731143) (lf 140754200477928)) (node (lf 3422724115) (lf 32988906012692) (lf 1108007568553853078) (lf 3293443)) (node (lf 103914386186389) (lf 8389107765) (lf 1044961022799544484) (lf 3277149)) (node (lf 88858040197222780681601030) (lf 56630151012359) (lf 7315497005) (lf 1335363))) (node (node (node (lf 10134560903) (lf 139652204838996) (lf 10134560903) (lf 10134560903)) (lf 4228259887) (lf 14027448465) (lf 17114816699)) (node (lf 3556941829) (lf 34088551858214) (lf 1826911) (lf 3195173)) (node (lf 122058542629014) (lf 8523341883) (lf 128108608413863) (lf 3211631)) (node (lf 8486322024707295297670) (lf 13356277897) (lf 69826438291535) (lf 16912769148))) (node (node (node (lf 11342520455) (lf 136354877866086) (lf 11342520455) (lf 11342520455)) (lf 16040452239) (lf 14698602707) (lf 139105000063164)) (node (lf 5838659603) (lf 9076653869361651826838) (lf 17114587355) (lf 3326251)) (node (lf 29139809902597) (lf 516157) (lf 7047274537) (lf 14228258900)) (node (lf 97318121808009) (lf 745551) (lf 1007715) (lf 100067638165556)))) (node (node (node (node (lf 1335443) (lf 136351656640566) (lf 1335443) (lf 1335443)) (lf 1417379) (lf 14027432133) (lf 16712130775)) (node (lf 11745222791) (lf 3959840787) (lf 51682885648454) (lf 9408965512754617893054)) (node (lf 155035032051730) (lf 12685107355) (lf 57731139018789) (lf 3244363)) (node (lf 6641602578041397330052) (lf 15369609413) (lf 876643) (lf 1278059))) (node (node (node (lf 11074183301) (lf 16644595832) (lf 11074183301) (lf 11074183301)) (lf 11879686309) (lf 14966989007) (lf 140754200363192)) (node (lf 10403094675) (lf 103916265447589) (lf 6241869907) (lf 3178761)) (node (lf 86321998758028) (lf 103916399665309) (lf 57731273252903) (lf 3211615)) (node (lf 100617059377319) (lf 14430101703) (lf 139104127590605) (lf 14362001443))) (node (node (node (lf 11208351879) (lf 15772336214) (lf 11208351879) (lf 11208351879)) (lf 7449468967) (lf 14027432081) (lf 68727732019261)) (node (lf 10182981059645083369476) (lf 101717107957927) (lf 1576329145188302926) (lf 3326245)) (node (lf 1335331) (lf 69823216705591) (lf 135805189808295) (lf 3252619)) (node (lf 468400752277372964) (lf 14027366537) (lf 140203773452463) (lf 100066832859176))) (node (node (node (lf 11342585993) (lf 16644923512) (lf 11342585993) (lf 11342585993)) (lf 3288719401) (lf 1744981) (lf 69827243663423)) (node (lf 47832446984211) (lf 136901614297257) (lf 17114587343) (lf 3326259)) (node (lf 55528894341157) (lf 1597507) (lf 66527500738601) (lf 1179755)) (node (lf 128105521225897) (lf 12175328519692063703106) (lf 811059) (lf 117659824472116)))) (node (node (node (node (lf 1409359877) (lf 14228676692) (lf 1409359877) (lf 1409359877)) (lf 1532079) (lf 13758931085) (lf 17114783927)) (node (lf 792713258540826760) (lf 12148170899) (lf 423386199232135190) (lf 17249050873)) (node (lf 12550643867) (lf 12550824091) (lf 468429893160960036) (lf 3178833)) (node (lf 1368103) (lf 15369543813) (lf 1925347) (lf 17046929534))) (node (node (node (lf 1105927) (lf 17047249022) (lf 1105927) (lf 1105927)) (lf 12684992677) (lf 16040714439) (lf 8389615675)) (node (lf 12013723795) (lf 846777897163571364) (lf 4501428942933745877018) (lf 3277077)) (node (lf 103364630315148) (lf 139100905971885) (lf 495453140528414790) (lf 3318163)) (node (lf 127005875314855) (lf 14430036103) (lf 1067481769849749676) (lf 15435874339))) (node (node (node (lf 13356032135) (lf 126459138850916) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 6107603027) (lf 68727664771132)) (node (lf 99516339626117) (lf 100617327796375) (lf 14967038159) (lf 3260711)) (node (lf 811043) (lf 140200551866551) (lf 9076843046387410583718) (lf 1278096)) (node (lf 97318121824421) (lf 127556637982856) (lf 1076488969238724782) (lf 117659019165736))) (node (node (node (lf 112710479126669) (lf 17047576702) (lf 112710479126669) (lf 112710479126669)) (lf 401453) (lf 46734747664404) (lf 69827176546366)) (node (lf 14429642899) (lf 136351858475176) (lf 2097374) (lf 3178821)) (node (lf 88255274378863047984037892) (lf 811075) (lf 128108608659625) (lf 17046831230)) (node (lf 8560081976655523119240) (lf 1695939) (lf 2023651) (lf 15772057652))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2042322c5990c89 0x180c17748878ada 0xcf416342e785ce 0xbaa177c0df031e) (w 0x62416348898536 0x18ec340488b81be 0x223e22e8498911b 0x224611f82410269)) (q (w 0x224e32d85f108f5 0x111a44ac5f10d01 0x994273815300ba 0x16141ee489784c2) (w 0x226e20f80889133 0xa3444ec0d3055d 0x187427884a6913f 0x150c2fb82d29143))) (q (q (w 0xd640d082ce9147 0x1b34374817f0426 0x1a8c35486a50d56 0x9bc04e48a5800e) (w 0x180c306855a914f 0x22ae2e2867e9153 0x22b630086070d19 0x1a04457c5f305a1)) (q (w 0x139c26e84069163 0x22d62fc84989167 0x19a445bc6070911 0x22ee14682d09173) (w 0x12aa45ec6470cd1 0x36409a48bf8c3a 0x180425748c1823a 0x137c1db84a98952)))) (q (q (q (w 0x23161ce848a9187 0x1d4c36f48c781ca 0x232617c86348dbf 0x18da465c5090a7d) (w 0x1d6c38a48cd8b1a 0x2346323866c919f 0x18ba469c69d0c6d 0x15b42f548d58d32)) (q (w 0x23661b382e691af 0x236e30f836705d5 0xef431081bf0abd 0x237e1de855e91bb) (w 0x12aa470c3bd0959 0x17c433e48e389c6 0x239e1ca848691cb 0x236a474c6470cd5))) (q (q (w 0xefc25748eb8536 0x89a257c61d09ea 0x5840c1818b10c6 0x23be1df84a891db) (w 0x2332478c3530d01 0x1a6c46848f385f2 0x23de30182c091eb 0x95612c8255059d)) (q (w 0x19ba12cc395091d 0xa3415848f98842 0x23f62d1866e91f7 0x163447fc6190c69) (w 0x1ac635886c49203 0x1c6a362c243044d 0x84c1fb86ed0e7e 0x24160de82ec9207))))) (q (q (q (q (w 0x6a483c29f0581 0x163431a490981ba 0x84c35a86ee9217 0x243623484888ddf) (w 0x802487c61f05d5 0x225424b491180be 0x24562fb851e9227 0xf8248bc3410cd9)) (q (w 0x89a48cc3df082e 0x20dc00d491b846e 0x188c2b048378f96 0xd04160491d837e) (w 0x24860db82e6923f 0x12321afc35f044d 0x12b2491c2c50c1e 0x168c33849258c1e))) (q (q (w 0x24a622e847e924f 0xbb2495c4e30951 0x1312496c6010c1e 0xa2c176492f8c92) (w 0x24ce2fc847e9263 0x18ca376c6ed0425 0x13a428149358c26 0x16140e08202926f)) (q (w 0x11cc09184c49273 0x24f644a84989277 0x247a49fc62505d9 0x394484491f8536) (w 0x11ac12c84069213 0xb3a484c9090912 0x5c4156494186a6 0x25161cd852e9287)))) (q (q (q (w 0x24224a3c6510c21 0x17e4157490982c6 0xfdc467874e9293 0x252e323868c8e9f) (w 0x1ba44a6c7570d51 0x90c2e0494f800e 0x8124a8c52b0a5e 0x254e2e0823d0486)) (q (w 0x255619c833f044d 0xfdc003894d0e2d 0x255e14682ac929b 0x14724acc7570e2d) (w 0xa6c161495b8bde 0x257e09084c492bb 0x18424b0c5b70a55 0xb02152c2a50c96))) (q (q (w 0x17dc1674963864a 0x259e14682ce92cb 0x89a4b4c07f0141 0x108a19dc33b0686) (w 0x5c428f496b8072 0x53418d836a92db 0x1ad4359496f82a6 0x1ad614f80c48d67)) (q (w 0x25c623d85f50a35 0xb041ae823f044d 0x25ce14d88890586 0x241a4bac2a10c21) (w 0x36448f490781b2 0x25e60b881d692ef 0xa84113497b8aea 0x25fe06f891e92fb)))))) (q (q (q (q (q (w 0x259a4c0c63b0cb5 0x1924308498386a6 0x261e197889e930b 0x203a4c4c32f055d) (w 0x78c0e5498b8b4a 0x193c113498d84be 0x26462d6865c931f 0x178c32e4993865e)) (q (w 0x265e27684aa932b 0x196a4ccc5a50cb5 0x1a4cdc52d0b46 0x197a354c6ab0d52) (w 0x47c0a746ab865e 0x267e209865a933b 0x58c0e2897d05d5 0x268e06384829343))) (q (q (w 0x18424d2c29b057d 0x89c4d082a1063a 0x89a4d3c1c502c6 0x34c47d49a98376) (w 0x253e4a782129357 0x25724d6c1911349 0x17cc15749af85ea 0xcbc4d9c0d31363)) (q (w 0x1ba410946ab8d56 0x26d62f9865a8dd3 0xfda4dbc5ef0a35 0xcdc11347178e2e) (w 0x18241624337867a 0x1934277895e9373 0xa9623882a49377 0xb024bdc28112f5)))) (q (q (q (w 0x8fc16049bd806e 0x270606982b0937f 0xb124e1c0d30f0d 0xbd44d249c58516) (w 0x272608f8322938f 0x14b24e5c2f51111 0x17cc34049cd8b72 0x1a4e8c941139f)) (q (w 0x1a5a351c6a50d46 0x16844c746a586ce 0x5640ae89c0931f 0x2756239861093a7) (w 0x101a4ebc38908f5 0x191c34749d98242 0x26360b1898c93b7 0xb4a4eec34b05a9))) (q (q (w 0xee448449df851a 0xb4a484c05f0706 0x278e24d89e18bf2 0x19724f2c3a70a5d) (w 0x47409c49e7865e 0x27ae03e80a493d3 0x123a363c7590d8d 0xa8c30849ed874e)) (q (w 0x47406249ef88da 0xa8c4f9c0db13e3 0xd8434b49f588da 0x27e6090813893ef) (w 0x18424fdc4690955 0x1cda18fc321063e 0xd1a190c3f7119e 0x193c4fb4317862e))))) (q (q (q (q (w 0x276134809c919f 0xd224fbc0eb0935 0x30423a49fd847e 0x28062e6867c93ff) (w 0x1a32501c63b11e1 0x153c3174a0589d2 0x18543174a078c2a 0x53c22089d89413)) (q (w 0x27661c188b302a6 0x65a505c4e309f9 0x14ac297802f0b76 0x2836229839707c6) (w 0x1844507c4c109f9 0xf341cf801b08e6 0xb5c5068951080e 0x21a41dc863505f6))) (q (q (w 0x58c0cf87ed12f6 0x153c02f83830c2a 0x1a7c153887f0aa2 0x3d41694551940e) (w 0x67c1de885d141b 0x15440df881b051a 0x14bc20e852c8aa3 0x284e07a849a9423)) (q (w 0xef442e8a1588ba 0xe242474a178756 0x201443f89089433 0x285c42749098aa2) (w 0x18d417a881b1212 0x1544402854f0c2a 0x154622e849a8a9f 0x153a484c02f07c5)))) (q (q (q (w 0x5522a7ca070d3a 0x281e1ae80fd024a 0xac450bc5f70a39 0x20cc4ff86109437) (w 0x10162d084050b3e 0x27fe24d85f50a7d 0x29a50ec60d0a61 0x171433e4a1f8126)) (q (w 0x15ec286855e9443 0x1f409f4a238c2a 0x289e2eb8226944b 0x271a514c4df094d) (w 0x129a4dec29b137a 0x12b2515c46f09b2 0x18940808a2d88e2 0x28c62748690945f))) (q (q (w 0x1c02519c5090a81 0x161c31a47018eb6 0xa740cc82be946b 0x17c1764a378432) (w 0x5a41634a3980ba 0x28f621f85e09477 0x28fe2e785d11205 0x156a520c5f50a85)) (q (w 0x160431a4a438a1a 0xbac13381cc948b 0x28ca523c60f125a 0x17142a04a498b8a) (w 0x29362f7853e9497 0x1202527c4530a09 0x18ec33e44818716 0x1fcc3ff88b294a3))))))) (q (q (q (q (q (q (w 0x294e15e85309167 0x13fa52ac4e30a05 0x169432e4a5789b2 0x18542bd863494b3) (w 0xb0418a89fc94b7 0x24c13849fd8586 0x297e0e282e894bb 0x126a530c63b0cbd)) (q (w 0xe241ed4a419482 0x29961c4851e94c7 0x299e016802f058d 0x72a534c11f0271) (w 0x29ae13382e100b6 0x246a536c5c51089 0x14c2af491b84c2 0x29c630682be94df))) (q (q (w 0xb0a539c61b0abd 0x10642824a758c1a 0x1ace359800694ef 0xbb253cc4e10951) (w 0x11640534a7b80a2 0x29fe049815294fb 0xd7a540c08d014d 0x87c1a4435f86ca)) (q (w 0x2a160ca82c29507 0x1a3c543c26b05d1 0x2a2630f864706ca 0xa6c444826705d9) (w 0x2a2e311888884cf 0xb0a546c3c107c1 0x138445f49bf937e 0x67c1a582e6917f)))) (q (q (q (w 0x2a462e285e8951f 0x1a5a51dc3251475 0x9a40a94a938b86 0x4fa54ac36305ce) (w 0x14242a14a978066 0x2a6e11b82869533 0x111a4b9c26712e5 0x2a244aa4a9d812a)) (q (w 0x15c04f4a898536 0x16c1744a9f80a2 0x2a8e29286689543 0x1c0a552c63b0cfd) (w 0x25661c983f712b2 0x1a42553c6050a61 0x2aa64c7822706c2 0x1a4e34985fd0d29))) (q (q (w 0x1a5601982410331 0x226a453c445114d 0x15c04e489b806a 0x29ae0b18a6a813b) (w 0x194a34ac1610d29 0x16742ee46538b42 0xf2e1c183ca8bbb 0x11d22efc59d0bbd)) (q (w 0xe041d44475870a 0x72e0b181ca8753 0x7320e7c163039d 0x16742f041cd82c6) (w 0x16fe2cd85be8bc3 0x6622e0c59b0b81 0x5840cb419982c2 0x66e0b0819a832f))))) (q (q (q (q (w 0x272a0cec1610339 0x185c31749cb8c32 0x246e0b0891a9557 0x16d251ec59d1479) (w 0x56c0d945b58b26 0x6be0ad81ae8367 0x6c20dac15b0369 0x57414c41b182b6)) (q (w 0x119e1be84668533 0xeca1c9c3790725 0xdec1da43b386f6 0x5f60ac817c876b) (w 0x174a1c8c3790721 0x165c28545d38b2a 0x5fe0ac817e8a17 0x12ba0c0c1590301))) (q (q (w 0x1bc49c44af820a 0x26f617a89bc9273 0x2402556c6151489 0x188c4d04aaf85ee) (w 0x254e2cd89529343 0x292251bc223146d 0x18045234a498ace 0x12062648480948f)) (q (w 0x225a51fc595147d 0x188c4d3489784c6 0x22960ac88a4934f 0x1a357c6af000d) (w 0x1ab400346a78d4e 0x1ab63728212800f 0x84a372c6e70425 0x1bc414c42138dd6)))) (q (q (q (w 0x1bae37982988dcf 0xa62378c6f50531 0x1c4c1fb42998dee 0x1bd638a83f68de7) (w 0xfda37bc71907ed 0x1c741fb47138e36 0x119e394846687ef 0x142a38ac7470a15)) (q (w 0x1d0c28547198e8a 0x19163ae86448a17 0x1c2236cc7590db1 0x1d6439a47098eb2) (w 0x1ab63ac86ac8e37 0x142a379c7590de5 0x1d6c367450b8eb2 0x1a9e3ad86a68d9f))) (q (q (w 0x1bd2372c75b0dc9 0x1d5c35c46f58eb6 0x1b463ab86d08d73 0x1c0a36ec7570db9) (w 0x1d5c38647038eae 0x1b9e3ab86e68e1b 0x1d42369c7530da5 0x1d4c003471d8ea6)) (q (w 0x84e3a98212800f 0x1aea37bc7530ded 0x1cfc36046bb8e7e 0x1c1639f87048d83) (w 0x1c92387c73f0e1d 0x1cfc39847258e7e 0x1cc639f873c8e53 0x1c4a357c73f0d5d)))))) (q (q (q (q (q (w 0x1bf436b47138e7e 0x1b2e37e86ca8daf 0x1af2371c6fd0dc5 0x1bf414c46bd8dfa) (w 0x1bf6419801a8533 0x6a1ffc3ff0035 0xe0400d4385870a 0x1cd63d6801a8703)) (q (w 0x6a39ec8310035 0xe0c00d437786ee 0xe1e1c3801a8707 0x6a1fdc3fb0035) (w 0x1f6c00d44038806 0x1d0e413801a8e7f 0x6a3a2c81f0035 0x20fc00d47479076))) (q (q (w 0x1d4e411801a8ea3 0x6a3abc8090035 0x1fcc00d47599056 0x1d763b6801a8eb7) (w 0x101a00dc78d0035 0x1ec420340198032 0x3e00784068edb 0x1db200ac015080d)) (q (w 0x1f1c37e44078f8e 0x1cd60ab87348dfb 0xdda39ec7c50e79 0x59c1c343778f5e) (w 0x1c560af8714870f 0x142a38cc15f0e31 0x1e8c39f450b82be 0x1d0e3de87428e7f)))) (q (q (q (w 0x1d1a3a2c7b50e89 0x1f4c3a847478f9e 0x1d4e3dc87528ea3 0x1d623abc7ab0ead) (w 0x1e9c3ad47598f82 0x1d763b1875c8eb7 0xb9a00dc7830035 0x17dc15847639342)) (q (w 0x1e360b88a1a8edb 0x19843d6c5a30a61 0x1f6e0b885228f63 0x1fce0b889150559) (w 0x123c236839d0709 0xa3c4a748098912 0xabc0b7881f8522 0xbc0cc48238566))) (q (q (w 0x20da413c2c3137e 0x21dc00780150032 0x20c6311855e9057 0x91c3364833837e) (w 0x181c41fc5bf1077 0x22e4244848f083a 0x80411b819c922b 0x24e60e085851272)) (q (w 0xb0a4d0c28d055d 0x1fea50dc18b053e 0x6241614ab18b8a 0x1fe255ac29b1567) (w 0x15cc4344ab78ae6 0x2aee2b9880e9573 0x210a55ec57310cd 0xcbc3c34abf8ae6))))) (q (q (q (q (w 0x20fe41f86689583 0x22f43238487083a 0x2b160df855a9587 0x2b1e52c85f31285) (w 0x18e42b185c30cfd 0xa2c1684ac98c0a 0x2b3601b82be9597 0xe4251bca37053a)) (q (w 0x1a5409f4acf8dfe 0x196a569c2c715a3 0x253256ac51d0bde 0x16fa56bc46108be) (w 0x24cc1574ad98486 0x68c0d4894e9267 0x2b76323869095b7 0x168c56fc5c30bd1))) (q (q (w 0x5a40cf81d695c3 0xa7451b82c095c7 0x2b9607686a8946f 0x14242e281a70a81) (w 0x2ba62d383f695cf 0x19ba575c0d90e89 0x181c2564aed8c12 0x2bc60d38a3295df)) (q (w 0x1b0e00386c301f5 0x253a579c29d1391 0x16542f44af58526 0x5640eb4af78b26) (w 0x11bc4af4af982b6 0x2bf63248afb89da 0x2bfe23880ff0189 0x36408e8b01853e)))) (q (q (q (w 0x2b2e56582c49607 0x1d2e389874b0b69 0x3b4582c29505a1 0x2c26063847e960f) (w 0x2c2e2bc857510c9 0xb42586c61d15b9 0x14442fd4b0f8bf2 0x2c4e27a86969623)) (q (w 0x1be258ac64b0cd9 0xf7219ac3350426 0x1c35f46f98a9a 0x2c5e11b81988d7f) (w 0x150a58cc4cf0d01 0x38c2444b1b834e 0x2c7e1db88a0963b 0x1424590c5c50a7d))) (q (q (w 0x2c9628c85ec9647 0xb4a593c07b0151 0x543a84b29834a 0x2a2595c87f001e) (w 0x2a02596c07b00e6 0x113c0544a8180da 0x2cbe03d8073001e 0x2cc6046807d013d)) (q (w 0x179a599c51d10d1 0x1eea59ac5930b2a 0x2cde0ac815f0a3a 0x2b9259cc4310bcd) (w 0x17142f34ae581e2 0x23be08288ee9677 0x20e459ec5a50a35 0x2cfe1bc837f104a)))))))) (q (q (q (q (q (q (q (w 0x164c2cc865d10f1 0x2d0e31d8a589683 0x1a5a5a2c63f0cbd 0x2a0441b4b478c3a) (w 0x6840ed4a81965a 0x93c128867e9693 0xdf41bc847a9697 0xb1414d82fe969b)) (q (w 0x1bcc38f4b4f858e 0x18841de84a696a3 0x2d5658e879e96a7 0x2b7252ec36314b9) (w 0x165c28e4b5786ce 0x2d6e2fb854296b3 0x2d762d8838b12e1 0x196a5a2c3291689))) (q (q (w 0x2d7e2d8840b136e 0x150a35fc6bf01ad 0x9345194b618092 0x142428e4b6384a2) (w 0x120c1c58ad696cb 0x14fa5b3cb4d08fa 0x1c1c1c84b698862 0x2d860238b6096d7)) (q (w 0xb3a5b6c40b0721 0x142428d4b6f8696 0x104420a852296e3 0xb14304866c96e7) (w 0x16642ca867c96eb 0xd3c321868096ef 0x2dee20a851a96f3 0x2d825bec3bd0ab1)))) (q (q (q (w 0x168c3344b7f8a12 0x2d662c98b589703 0xe024dbc9b70cb9 0x7141784b838076) (w 0x6400a8742970b 0x19c0ee4b87801e 0x11a44704b8982e6 0x2e360ea82d29717)) (q (w 0x1a025c7cad1169d 0x5845c14b918696 0x2e4e08382f09707 0x12aa5cac4cf0951) (w 0x103c4b84b978c1e 0xeac5ca49718816 0x164c2cb851a972b 0x2e6e321867e9733))) (q (q (w 0x224a5cec0190705 0x253a5cfc40b081e 0x9ec3764ba18662 0xd045a74ba384ea) (w 0x1d4a5d3c0e3174b 0x215c00c800f002a 0x2eae37d835a9753 0x19ba5d6c45f08f5)) (q (w 0x11a45a94baf8c96 0x2ec638883b296a7 0x28da5d9c3bd07c1 0x26f40cc4a378632) (w 0x156a5dac2f5134a 0x645954bb78c0a 0x170c3414b2b90fe 0x2eee08388da9773))))) (q (q (q (q (w 0xafa5dec5a90bcd 0xb0a5dfc16502c2 0x182c2af4bc18c12 0x39400d4bc38962) (w 0xefc5ce4bc581c6 0x1a5409a4b9d876e 0x3741c14bc7858a 0x11541cc83e29793)) (q (w 0x2f361db8a289797 0xf7a5e7c06d07c1 0x2f125e8c9190752 0x26142034bc581ba) (w 0x26161c3838302ca 0x72a5e9c3531161 0x2f562af855904d6 0xf625e5c0731795))) (q (q (w 0xf625ebc3e10062 0x3742454bd98752 0x2f76192866097b7 0x75a566cacd0581) (w 0x177a5efc169034e 0x2c344a58be184da 0xe6422a83da97c7 0x4242544be580e6)) (q (w 0x11c41c24be7877e 0xbd45448bb497d3 0x297e1b18a5e97d7 0x2fb607183370581) (w 0x271a5f7c08d013d 0x2a245f5866b0486 0x2fae17a86990c8e 0x38c5f8c6010911)))) (q (q (q (w 0x10e42f04bf38c6a 0x2fde5a6881c97eb 0x224a5fcc04b0765 0xb3a2d8c5b10716) (w 0xb4a449c3510356 0x1abc5728bfb835a 0x14fa5fec6ed0dd2 0x2925ffc42b084e)) (q (w 0xba2015c0a70056 0x6b42a14c01836e 0x13ac25343af875e 0xe3c06884829807) (w 0x153e2a7855a980b 0x184c3398c078ab2 0x302e1cd81989813 0x140a606c0eb05cd))) (q (q (w 0x30462738c0f889a 0x18ca609c5c514a1 0x1a7449a4c158d3e 0x10f621e83ca926b) (w 0x11f260bc5a50bd1 0x187c4ed4c1988ba 0x3076292883e9837 0x1f82537c05114dd)) (q (w 0x70c1734c1f8ae6 0x9ac2aa81cc9843 0x17143414c2380be 0xec2938198984b) (w 0x302e1ce8c0a8a4f 0xf72613ca750a5d 0x1bfc1c94c298892 0x16e43374c2b8d46)))))) (q (q (q (q (q (w 0x15ec286852a985b 0x2a1e1368a86985f 0x30c607e81030e7d 0x123a619c0d90e7d) (w 0x7245114c0b9816 0x186455089ca986b 0x16c0e64aa18536 0x30e62e5867c986f)) (q (w 0x121a61dc3bd07b1 0x2a1c4c74c3d88d2 0x2a1e1af86930d22 0x121a61fc033013d) (w 0x302c1614c418736 0x311612f81cc9887 0x24aa4d6c33d1359 0x186414d8a390212))) (q (q (w 0x14242b3851c988f 0x30ce06f8c329893 0xb4458381ab15e9 0x12ec23e4af585aa) (w 0x57416744bb896a 0xdec5094c4b82b6 0x43c24d4c4d86fa 0xde41be837b1252)) (q (w 0x3146069847e989f 0x1842629c37906fa 0xd4c41e4c558a1a 0x3166090878a98af) (w 0x1222563c32f158d 0x2e0a62dc4870072 0x123416382c1053e 0x13fc34e8c5698bb)))) (q (q (q (w 0x317e2c3883e98af 0x17ea4cac9950cfd 0xdfc1be8c61851a 0x9bc0a94c638c76) (w 0x287650e82c498cb 0x123a633cc4d1041 0x146a634c0e1073a 0x31ae1bf83790ae6)) (q (w 0x31aa636c45909f9 0x6541624c6b8b4a 0x17541dc855898df 0x26c0a94c718c36) (w 0x13f4229800e98e7 0x137c22684fc98eb 0x31e63108b7c98ef 0x31ee00c800f06ed))) (q (q (w 0x12b263ec39b0915 0x90c0cb4c7f8c42 0x238631088e09903 0x320e1bf837b1635) (w 0x31ca642c5290919 0x15f45ea4c7389ce 0x32262748692990f 0x2f62645c3bd07bd)) (q (w 0x31dc63a4bd997ae 0x20bc08e837709c6 0x31643c58c4d1042 0x191c48b4c59900e) (w 0x20a42b68b2098eb 0x14344a24c778c42 0x323e1cd8532991b 0x245a633c46918cd))))) (q (q (q (q (w 0x185c2554c918d3e 0x32562c08a089927 0x67c0b4827303fd 0x326634e862e992f) (w 0x280c41e4c9b8c26 0x18ba64ec4cf09d2 0xd4c33f4c9f8b0e 0x328e2bd8a089943)) (q (w 0xdf41bd80f5093d 0x32962718820893f 0x329e253805d0955 0x32a62c38565167d) (w 0x329a655c41d0b7d 0x23ba656c61708d2 0x195c28d4caf89c6 0x10dc23780148caf))) (q (q (w 0xf8448c84ad0952 0x157c028805b0c2e 0x20942ba8b3e9963 0x32d65fa83e09967) (w 0x288c5378559038e 0xbe43ec8cb30a1a 0x18542c083c1155a 0x32e626784fe996f)) (q (w 0xa3465dc35305a1 0x112426784fa997b 0x1804292862e997f 0x1a4245cc8b9091e) (w 0x184c660c68d17c2 0x33161a988aa9987 0x17142a34cc78c76 0x33260d3837f06f6)))) (q (q (q (w 0xd4c665c0f505a1 0xe6c2954ccd851a 0x334623488e6999f 0xf0428681c114e5) (w 0x43426a88b094e7 0x11fc266872b0e36 0xdf41f6847717ee 0xd4c1f983e706f2)) (q (w 0x11a463b8ca687cf 0x1a6c41e83e7103a 0x208432a837f06f6 0x22c653b867087cf) (w 0x31646268caf1041 0x114c27e4a77900e 0x3166063892897ef 0x1f6263bc39b091d))) (q (q (w 0x1222641c8291906 0x5463d4ca788da 0x162c6414c7b905e 0x1702641c5650afa) (w 0x320c2994cd38492 0x31344034c8399a6 0x208453b8b0099ab 0x14342974b0199aa)) (q (w 0x6541cf8c8299af 0x32bc27e83770836 0x4e41a0813709c6 0x33544108b010f16) (w 0xdf4584880714ee 0x38c3c5441b86f2 0x20741cd848f1603 0x139c27e441b8836))))))) (q (q (q (q (q (q (w 0x2c0463384889907 0xdf423f4b01900e 0x31c580881d06f2 0x319e1a081389603) (w 0x2c0463588390f16 0x106e53b841b104a 0x1fc2580c35306e9 0x31ae20d881d18a6)) (q (w 0x13fc1f380db06ed 0x11a4271848918b6 0xdf41bd8a131042 0x226a1f3c80718d6) (w 0x123c09c8137048a 0xabc27e80c708b2 0xf9c41c832f193a 0x1fc4403828d14ee))) (q (q (w 0x31ea1f3cc6b0836 0xf9c3c5441b89ba 0x121c303866887cf 0x327620b841918d7) (w 0x1a7c41e8c631071 0x127c6524cd58d3a 0x1fc09d449f899e 0x26461988990994b)) (q (w 0x13f266cc18103b9 0x170224fc807093e 0x18ec4554cdb848e 0x2f5266fc83919bb) (w 0x20a44a88cb7079a 0x20f417d8cc91966 0x32a431786350d3a 0xf9c41a8807105e)))) (q (q (q (w 0x32a632a81d1093e 0x1312659c44d18f5 0x29dc65486050c16 0x20a2654c49f1966) (w 0x184c30a883d1992 0x32a41f38835100e 0x32cc3248c5e9953 0x20e434f849f0c5e)) (q (w 0x317e1f388351952 0x29de53b84c51965 0x127c62f85fd0c02 0x106e21b841a98bf) (w 0x20e262fc49f18be 0x330c41e8c63107e 0x192459f4c638802 0x15942c1858918c6))) (q (q (w 0x137417c87f10c5e 0x1f6440383e7106a 0xf9c41a863318be 0x318e2c18634967f) (w 0x1fc466f82f91052 0x1a7c66a883d18ae 0x201c26e8b3f0d3a 0x317c3ec83e7106a)) (q (w 0x127a1f3c49f1966 0xf9c30085fd14ee 0x127c229849f0836 0x106e14085ea87cf) (w 0xab224fc32f0cc1 0xa9c17d4807865e 0x185c6588bd494ef 0xf7a59fc581077a))))) (q (q (q (q (w 0x143459f4c5783e6 0x32a61dc83e098bf 0x146a658c3c10ab1 0x32ce1bf83790ad2) (w 0x265a65bc39b1879 0x11bc255499788de 0x14bc640852a9993 0x80266ac60b1903)) (q (w 0xa041ba4cdf837e 0x17b2671c34b19c3 0xbc2672c66f0b46 0xd2c1ba4ce786ce) (w 0xdf41bd849a99d3 0x33b6224850099d7 0x1a92677c62505e1 0xd9c17446a58c3e))) (q (q (w 0x33ce34d88bc99e3 0xdd267ac1bf05d9 0x13f267bc34b04e6 0x13843464cf9899e) (w 0xdfc1bd8b2099f7 0x33f636e81b49643 0x339a67fc241032d 0xbcc1604ce78c3e)) (q (w 0xbcc0c5895c9a03 0x340e1a082c492bb 0x1d12682c8b505a5 0x212400a800f0032) (w 0x2bce1b08af29a0f 0x12a425583c917d1 0x1fc09b4be98c42 0xd34056894e9a13)))) (q (q (q (w 0x253e167889305a6 0xba2685c2650bc1 0x186c2ac4d0d8c46 0x105425a83f69a1f) (w 0x2e2e3108b8a9a23 0x240a4bac62312e9 0x65a1abc35706b2 0x95c0d74d138076)) (q (w 0x233268ac53f0a86 0x14344194d1785ee 0x2a762278a9c9a33 0x2ebe113833b175d) (w 0x346e06680d50d65 0x34760b8832f0b69 0xd744aa8c2d044d 0xc6c0954c2d86c6))) (q (q (w 0x180434d8a308257 0x114c00a431b8c0e 0x294c3374d1f889a 0x306a529c60b0c0e) (w 0x22d41684c1b86be 0xc541134d2181ea 0x348e3368669048e 0x197401286b31a21)) (q (w 0x3496156865f055e 0x300a40fc81f055d 0x197a601c61d08de 0xa140ff4d278666) (w 0x3462694c071030a 0x2ca40bf4d198afe 0x1ba435786d101f2 0x8cc3304b298dda)))))) (q (q (q (q (q (w 0x9bc22285de9a57 0xccc69582ac9a5b 0xb4c025849a9a57 0x109c1da4d2f81f2) (w 0x34ce4a087d09a63 0x1ea40ae815b0d3a 0xa0457c4d3585ea 0x201a69bc56515f3)) (q (w 0x1f4269cc15902ba 0x40c39a4d3b9492 0xbd430c8c149a7b 0x56c34e8d3a9a7f) (w 0x34ec51a87ba9a77 0x1efa69dc2f50c32 0x18cc17a8d3b155a 0x1e0269dc2f50c32))) (q (q (w 0x2be43d04d41866e 0x2cda6a1c5650b06 0x1efa59bc7bb0b4a 0x57c0ad857d1496) (w 0x3945594d458aca 0x241608489049567 0x34dc3d0858b166d 0x41c1764b378aca)) (q (w 0x1f4434d8a889a8f 0x55c0c58d45057e 0x2cdc3e6829b0f86 0x2a244744d4585e6) (w 0x1f343e181570d36 0x17143e84b37966e 0x16143df8b370a82 0x35143dd851d0b46)))) (q (q (q (w 0x15940af815902b6 0x2cde69b87a105e6 0x1e0252fc62314bd 0x8e45664d3781b2) (w 0xb4102835d044e 0x6f469b87350312 0x55c17682671112 0xbcc59b829b0f86)) (q (w 0x62401682009a6f 0x2cdc1708d459a7a 0x1e02170c0b505e6 0xba402d873501be) (w 0xa6c69b80b505c2 0xb946a242e185e6 0xb841798b37016a 0x1f0c0ab8d4085cb))) (q (q (w 0xbcc14d82bf1a6f 0x351613081fc9a83 0x2cdc6a081b705ce 0xb9a59bc2e505e6) (w 0x1cd26a0c1b706c6 0xb9c19181bd016e 0x60c6a0822706ba 0xb9459b8037057a)) (q (w 0x1f0c0ab82e10bfa 0x34f2170c2f30536 0x6dc1b182e701fa 0xb0416181891a6e) (w 0xb8617082f30536 0x290a172c4cf0931 0x15e457c4a43838a 0x1e8469d87c915f3))))) (q (q (q (q (w 0x239424c42e185c2 0x18742708adc91cb 0x250462587d10696 0x292a59bc15d02b6) (w 0xb0a525c15f02b6 0x1a6c6994d378c1e 0xb843d4815d02b6 0xb4c07a87b69a67)) (q (w 0x34cc0ae815b166e 0x273259bc2e10f52 0x74417f4d338322 0x5740ad89409a77) (w 0x2df62868b7c9a7b 0x185c6a18d350c5d 0x1a7466387d09a6b 0x2cdc3e682e10f52))) (q (q (w 0x1f441d58a78966f 0xb4c4a0854301d6 0x15940af815d02b6 0x34d43df8b370c5e) (w 0x2cde30b82e10f52 0x34d61708d3d0f51 0x350e34b86070961 0x2cdc49a4d498756)) (q (w 0x2cdc69a87d0966f 0x5740ad8a0c966f 0x34d617087a9141b 0x352259bcb370f6e) (w 0x15b42a085430b86 0x2cdc3e4815f02b6 0x12a259bc4f50c3a 0x1efc27a8d49877a)))) (q (q (q (w 0xd2c69a87b7166e 0x56c16980eb1896 0x1ea469e87d102ba 0x34e43d242e185c2) (w 0xf042af4b3785c2 0xf8a69ac1c11897 0x10642954d398832 0x186417b86349a7b)) (q (w 0x32662c38c989a97 0x274e17089d30f49 0x16fa6a6c325124d 0xac26a7c4210492) (w 0xb843d2815902ba 0x354e30c862e9aa3 0xc946aac0c70565 0x17f4300866d0912))) (q (q (w 0x1e940ac869f0c5e 0x1f344e987b305c2 0x181c2464d57966e 0x356e0638a189ab3) (w 0x25ea6aec5871aad 0xb843d287bb02b6 0x16346ab415b9aba 0x1eec0ad87a08f77)) (q (w 0x1eee27484fe82b7 0x287a092c1250189 0x116c2444a1f8506 0x292a6abc9d30f66) (w 0x1e8468c87bf0ada 0x108412485bf15f2 0x125c31c83ab0cde 0x1ea40af8d570bf6))))))))) (q (q (q (q (q (q (q (q (w 0x2cdc3e6813f141a 0x5641568325018e 0x1e946a8878102ba 0x56e0ad87c905c2) (w 0x23c0afc36302a5 0x1f439a82270206 0x56c267876100f6 0x4fc09c811d023e)) (q (w 0x283415687a9064a 0x5746a880c70f02 0x1e940ac87c302ae 0x188c521408f85c2) (w 0x23d419282ac82af 0x2cdc3e6815902ba 0x23c3e882e10f4a 0x56615089c8811f))) (q (q (w 0x23720adc9d30f65 0x11a40ad415d8a1a 0x1222047c08f0f6e 0x1ecc0478d51018e) (w 0x1164596408f93a6 0xb861bf871882b7 0x142a38ac37f0e29 0x1084669437f86fe)) (q (w 0x1c6617a8aa08a17 0x2ad239ac4691925 0x15a454c476185e6 0x1e862b48a328f03) (w 0x238a3d2c56916fd 0x185462a47a98c2e 0x1ede31289048f67 0x5723dfc5931a21)))) (q (q (q (w 0x15bc573415d8afe 0x1f262b38b228f87 0x16c23e6c56916c9 0x2449c45b18992) (w 0x237634d8ac28fa3 0x2f8a3a5c5930e95 0x15cc59e48e38c3a 0x24e61188d1c920b)) (q (w 0x2bc24e4c5fd1591 0x187c54349d38ad6 0x290e4df8c42941b 0x15762ae85ff0ac1) (w 0x2d722b0c06f0fa1 0x10344b847d18992 0x292e2068b5e92e3 0x311a543c4c9173d))) (q (q (w 0x1dc3bd4a9985ea 0x1b43b24aa18fd2 0x1bc41b4ac39866 0x2d45164ac98fd2) (w 0x2b9e0b888fa945b 0x32124b6c50912d9 0x19b43388b750c0e 0x1232578c0e30682)) (q (w 0x19c430382431956 0x38c1a0891716ea 0x2c8e21085be95f3 0x1ba259bcd4f027d) (w 0x2d7e04785950b52 0x7625cfc17b0561 0x30aa5f1c1a900ca 0x1a6c4a54c2b811e))))) (q (q (q (q (w 0x186417b86309887 0x32163248916988f 0x126a649c4590a09 0x2d5a669c46501de) (w 0x25942a04b578c3e 0x93e128824f12cb 0x2fd2688c0f50229 0x218c5c34d1d84ca)) (q (w 0x191c30f8610970f 0x3bc1d6894c9aa3 0x2536047888f092e 0x355e37a873709ad) (w 0x146a6aec83d10fa 0x3945e44d5f8b4e 0x187423784b09793 0xfdc263847a9ac3))) (q (q (w 0x23c3598c2b1ac7 0x3dc14a82d29acb 0x13244cf847a9acf 0x197c0138ba0933f) (w 0x2e86047847d08f6 0x34126b4c22b0301 0x175c34b4d6b81ea 0x16944ad8a589adb)) (q (w 0x158c2ce8a2692b7 0x1a644a54a278c36 0x93412b85ea9adf 0x30e62f88c389ae3) (w 0x35ce22684e50a01 0x34026bac0d30f19 0xcc432f4d018536 0x16c02f84a89aef)))) (q (q (q (w 0x138c07f8be89af3 0x240a005c0170016 0x147c28e84130b52 0xef45154d7b811e) (w 0x134433e4d7d8c42 0x22bc33f4d7f8c82 0x360e38883b49b03 0x240a1c6c38d08fd)) (q (w 0x361604784d109a6 0x3a44ec28f1139 0x2d5a6c3c45708a2 0x23c51f4b578d36) (w 0x208e0478822947f 0x1a8a56dc08f15b5 0x23c00346a3811e 0x1a9e04786a6800f))) (q (q (w 0x1aca56bc08f15ad 0x23c35446b3811e 0x1abe04786ae8d53 0x1bba376c08f0dd9) (w 0x23c37446ef811e 0x1ab604786ac8dd3 0x84a372c08f0dc9 0x23c5b34213811e)) (q (w 0x1b0e04786c296cf 0x2e8a481c08f1205 0x23c19a4ba3811e 0x1afe04786be866b) (w 0x2ff2572c08f15c9 0x23c57a4bfd811e 0x253e047894e95eb 0x207a1abc08f06ad)))))) (q (q (q (q (q (w 0x23c692481f811e 0x346e0478d1a9a4b 0x1cfa047c08f1651 0x16246a54b29802a) (w 0x362e30a88109b13 0x6c26c6cd4b0c6a 0x214a6c7c6af0dc2 0x2df2646c851191a)) (q (w 0x1abc3764b7d8afa 0x1abc37081ae9b23 0x6fc2bf855a9b27 0x5c44074d958a1a) (w 0x18240db82ec9b2f 0x36663378baf0bfa 0x1ade03486a30d6d 0x5fc6cdc6af0da9))) (q (q (w 0x18c4309881a9b3b 0x1b740d74631988e 0x184c6b74d9f8dd2 0x368626986829adf) (w 0x368e309861510e5 0x15026d2c6b307ed 0x36a61698da78bee 0x11c431281010955)) (q (w 0x36b630486689b57 0x4fa6d7c0d30f1d 0x26a26d8c249048e 0x1cac26549a982c6) (w 0x946ce4db38de6 0x179a6dac2ad055e 0x36de2e5867d0852 0xd126dcc2ab0a45)))) (q (q (q (w 0x2eaa6ddc215043e 0xbcc4d242138426 0x7041e4855e9757 0x6dc4be4dbd8c42) (w 0xbdc30c82e705d6 0x36fe1af869692fb 0xf6a67ac62319e9 0x37061ce848f005a)) (q (w 0x332a6e1c2f31565 0x6fc2b14dc5851a 0x166c2d0866a9b8f 0x372e3118d949b93) (w 0x166c667c57d199d 0x188c5624dcd8b3e 0xa2c6658814958b 0x32c2665c2bf134a))) (q (q (w 0x1bf2658c59f0b3a 0x2b3416086110176 0xed26e7c59f0b42 0x2e1a6e8c7170e1a) (w 0x69c4b34dd382e2 0x375e14d86109bab 0x4526ecc5c5182d 0xba440a4ddb81a6)) (q (w 0x1acc2e38bb09bbb 0x17d423085410a86 0x20bc494806508fe 0xb1c3ff44618ade) (w 0x212423080c701a6 0x14c41c487e70736 0x75c0ed81690042 0x1f9c2b7859f0b36))))) (q (q (q (q (w 0x2d465a8844a88c3 0x17ac6bf84d3081e 0x16442e28a9111ca 0x185c51a4bb1905e) (w 0x37862ce8c889bbf 0x18ec2f58cbf0cf9 0x15bc6f0887f0b8a 0xe6c2984de38fce)) (q (w 0x240a6f2c59f0b36 0x161c31b4de78b5a 0x21fc309868e9bd3 0x37ae0d38d6a8d1f) (w 0xbaa6f6c1a703b5 0xb5261bc2e9186e 0x34c4944def8cf6 0x1c5c02586a89be3))) (q (q (w 0x37d61d5855c9be7 0x21ea6c1c6b31b05 0x305c43d4df78cde 0x205407a89e29bf3) (w 0x15640cf81bf0756 0x167c63c88570ab6 0x37344244dfb8b3a 0x166c2d086689bfb)) (q (w 0x14b4689852a9bff 0x167c2cd821b1c03 0x381607b84989c07 0xa1a703c05b0395) (w 0x3826110821b0b0a 0xa22705c3250589 0xe0a706c3e108b2 0x384601c8e0f816e)))) (q (q (q (w 0x884709c21b050d 0x218c476852c9c2b 0x167c2cd82250442 0x167c2ce8ac49c2f) (w 0x37c06c86fc958b 0xdd419282c70f32 0x168430d86970696 0x78c0e082730b3a)) (q (w 0xafa70cce1503be 0x2c044a083250516 0x78c0ef8e1910fe 0x386670a8273033e) (w 0x3d4587cb0f1425 0x21fc42b83531c37 0x157430d86210756 0x167c2ce8e190ab6))) (q (q (w 0x38761978df69c33 0x16841ba8e1f864a 0x1a5a710c2730b36 0xd2c1a9887f0c36) (w 0x1ffa711c59d0b42 0x38247118e191c42 0x388670e87fe9c33 0x12aa712c46918b5)) (q (w 0x38245624e27925a 0x386670a8e19102a 0x186c43f83531225 0x1b6c11886e49227) (w 0x17bc32081b11af6 0x23c402385cb0b9a 0x2f4c5808b790d06 0x20bc2c8835313a2))))))) (q (q (q (q (q (q (w 0x133c0e8853504e6 0x15fc43185651c32 0xd4c4e84e299c2a 0x16743118dc69c57) (w 0x38a443f4dc78b3e 0x167410d855d144e 0x20542cf82250f8e 0x21fa513ce151b8e)) (q (w 0x67c0f38d0f1c56 0x16746e38815144e 0x38642678e150b3e 0x38242ab8dfa944f) (w 0x156a2abce15144e 0x215c40a85571226 0xeac70483bd158a 0x385470c84cf144e))) (q (q (w 0x28822abc59f0b3a 0x155c43684970be2 0x133c1d584a310ae 0x22341928df68947) (w 0x9cc2cd85a106ea 0x86c7064913899e 0x3f41734a278442 0x1bc03a81f50dfa)) (q (w 0x189c489834b144e 0x128c33985570c52 0x20541a98c248947 0x21b426784a30c4a) (w 0x224c48144a38aae 0x1904207823517fe 0x17ac5cd85f30bde 0x15b42e288ab1522)))) (q (q (q (w 0x21b4139882f0b22 0x2c04313c3530aae 0x12545d8491384e6 0x22ac34185ef0a7e) (w 0x21b4139856d0b8a 0x189442b8a278aae 0x2ec26fbc913102a 0x155c436856d04e6)) (q (w 0x74119881e9763 0x4743ff86fd0566 0x54c0a782f3011a 0x3ac079810d05ce) (w 0x1e642b68a911762 0x9cc41785910ef2 0xd2c1aa855710da 0x166c2d08e1c9c13))) (q (q (w 0xdbc7044e19864a 0x205431288571bee 0x284a251c4a31226 0x17cc2f882d30a7a) (w 0x21ec2d28a590bd2 0x3d427486930d36 0x155c43682730b3a 0x2996532848c9bef)) (q (w 0x215c1a5836f1bed 0x21fc30f88150c3a 0x21b470b85690946 0x19bc6fc4df78aae) (w 0x386c07a82d50a7a 0x15a46fb8375064a 0x9cc2cd85a11c2e 0x187442b855710da))))) (q (q (q (q (w 0x128c43f861f102a 0xeb425e84d69bef 0x119424d84990bf6 0x20bc16981ad0d52) (w 0x1b9439b86e90a12 0xb344a74df98b22 0x5dc0bd8df901f2 0xdd415682af069a)) (q (w 0x224c139882f0b22 0x387c2ab886d051a 0xab2166c59b0b42 0x218c29681691c3e) (w 0x37dc3ff828d059a 0x187430f8857102a 0x166c2d084a310fe 0xa346ee42cd8b3e))) (q (q (w 0x5a40f682ad0516 0x166c1ba834b0a5a 0x168470f82730b3e 0x21fa0f6c2cd0b36) (w 0x2c4a251c3531626 0xbc2589c59d0b42 0x41c2718ddd972e 0x2c4c43f8b01102a)) (q (w 0x9cc70c83750696 0x16a46cf4df7859a 0x171454880f31466 0xd3c1a983551762) (w 0x15a40e882730b22 0x1a5a6fcc55710da 0x37e443f8e0989d2 0x37e62ce85a10696)))) (q (q (q (w 0x19c434d8a2710fd 0xdd4192832f10f6 0x215c139859b1bf2 0xb340f688631bee) (w 0x37de0c486fc83db 0x37e62ce85a11c11 0x33a61398ce9059a 0xbcc70ec29b05d1)) (q (w 0x21fc67b8b01102a 0x1ffc166827319d2 0x125416a4ce983da 0xf7a70fc78119ef) (w 0x7bc2028a39090a 0x26941768dcf0c22 0x1684179829b1a02 0xe2448244058b3e))) (q (q (w 0x310c1ee887b1b9f 0x289c03b845910fe 0x34841d584cf0ef2 0x14242ce836f1c36) (w 0x20542ab886d1c2e 0x215c6748325080a 0x101616681ed0ffe 0x128a674c06f0df9)) (q (w 0x128e2ce85a10696 0x8d611882350a39 0x1c8419a8a4b0895 0x171c11a85910dca) (w 0x16942f485ed0b92 0x13d4621887b0652 0x15a428482730b3a 0x189c43f855710da)))))) (q (q (q (q (q (w 0x1edc6fb8200846b 0xdd219ac2f30536 0x8d613984a3046a 0xa6c17681010669) (w 0xb3411a881505e6 0x10140f687ff1c2e 0xcd614d8d46846b 0xb1c3cc80d919d1)) (q (w 0x128c1ba832514ce 0x7d40f78335102a 0x7b43ff8405046a 0x21fa0f6c273059a) (w 0x7be25183530c3a 0x16742d0861d19f5 0x8d60a3813883eb 0x16742d0869d1409))) (q (q (w 0x7b443b82cd8c26 0x101608382e6866b 0x3762251cdff10f5 0x1a7c43d86278ace) (w 0x1ffc70c8b008f6f 0x18da674c81504e6 0x33a417c8e170f6e 0x155c43682731a96)) (q (w 0x7b443b833510fe 0xcd608384a883db 0x1ede0d38b5b1281 0x1ffa5adc6b30e21) (w 0x3e45204ce98682 0x7b41434a418762 0xa1a0f6c2210436 0x88410d8cfb83a2)))) (q (q (q (w 0x37de36886e89bb3 0x38a631e84c70cb5 0x1c0437a8b6d96da 0x102c5ff844b0e42) (w 0x147428d85ed0052 0x1424139882f0b22 0x218c2d2855710da 0xa1c43d85650b16)) (q (w 0x7b4110821b0d36 0x2ffe1b38a308e03 0x32262ce834b1911 0x387e0d38e1f1bd5) (w 0xc941978ccb0ffd 0x7c4644827306ea 0x215c0f68e1503ee 0x19aa0f8c70103ea))) (q (q (w 0x166c2d08375064a 0x21ec3808c8904e6 0x184c50241f183e2 0x7b42c68e148cd7) (w 0xd4c20288148e03 0x244c43b44058696 0x7c443f89138e02 0x332e30182be940b)) (q (w 0x166c2d0829b1c41 0x10141ba8d47064a 0x7b41398e1503ee 0x205431281f110fe) (w 0xd2c6064a05940a 0xa1c0fb8a271762 0x21dc0f682210436 0x215c0f8887f0e02))))) (q (q (q (q (w 0x244c40a41ed940a 0x7b60f8887f03da 0xd4c3db8cf713a1 0x7940e641f1834e) (w 0x77c29641e580a2 0x7b42cf859b03ce 0x1a3630f868c83bf 0x1d52380c4e3094d)) (q (w 0x37c442b47558dde 0x37640ef87e68f6f 0x79c1f0491390c6 0x86c144828708b2) (w 0x1e041d5822103ca 0x7b40cf855710da 0x172448141e59226 0x234c524887e8513))) (q (q (w 0x155c43681df10c6 0x79c0f28877033e 0x88470981ed03c6 0x167c2cd852c83bf) (w 0x156c65881ca83c7 0x167c110859d0c2a 0xd2c1a9868e83cb 0x18ba0f3c59d0b42)) (q (w 0xabc42480c717e2 0xcbc40a828d113e 0x354c25182f90ffe 0x16742d0866a83db) (w 0x155c66e887e8aaf 0x79c0f681e510da 0x79e6a988150946 0x18da0f6c63b0cb9)))) (q (q (q (w 0x128e34f81e783ce 0x20522abc69d03cd 0x185430c886d198a 0x155c43f863b0c6a) (w 0x189a335c4a310f6 0x7943f3886d0502 0x128c43d82f505f2 0x1a3e2ab887f0cd6)) (q (w 0x2962489ccc710d9 0x1a3c3ff8a05865e 0x21ec2ab887f0c76 0x794489468f8946) (w 0x21ec17a82f9102a 0x155c43f866b0946 0x20542ad891283cb 0x79470182f703c2))) (q (q (w 0x21fc347886303c6 0x21ec335862b0aae 0x167c2ce81e70946 0x7960b482b283c7) (w 0x79e0f1858d0fcd 0x128e2d485a71205 0x78c609858110d9 0xb3443f8c1510f6)) (q (w 0x18ae2678c6c8aaf 0x20522abc7790aae 0x185430c886d0f86 0xb3443f81e70aae) (w 0x79e0f1858710c6 0x20522abc58103c5 0xb3443f466b85ea 0x79c3168dfe859b)))))))) (q (q (q (q (q (q (q (w 0x161c431468f83c6 0x21b466388149227 0x79c0f1858305ee 0x289e347887b059a) (w 0x1ffa5d8cb890d51 0x79c56387c30cd6 0x1f9c347887b059a 0x244c2ab886d144e)) (q (w 0x3245fe41e383c6 0x23437e41e7819e 0xa3c15642cd8156 0x5b413d81dc8aaf) (w 0x125407a8d1484f7 0x1aca335c5090f4a 0x19c03280a7059a 0xb360ef882f00c6))) (q (q (w 0x11b415180fd13e5 0x3bc06581148d1f 0x5cc1c7851e9227 0x6a41d8878093e7) (w 0x303626983f6944f 0x2124658c0d31265 0x65c2988de50712 0x19bc19283410ffe)) (q (w 0x167c2cd85a10436 0x351e1a78b9a99ef 0x68c22587210dca 0x1f243d085a9084e) (w 0x235c2078cf710c6 0x15e42c885c51522 0x1f9c14081e310ee 0x11643cc81df165a)))) (q (q (q (w 0x25c42f64cf78ef2 0x1b9c2fd49718b4e 0x6d40b88513000a 0x1b9e36e81db03ba) (w 0x6d423f851903ad 0x117c37380650226 0x1fcc67446e78dba 0xdbc37383910cde)) (q (w 0x1c1c320868111e2 0x172c37786e91206 0x17ac2d485a70b9a 0x166c2c885a10bda) (w 0xa045c48799105e 0x78c43b857916f2 0x19f412b86ee8dcf 0xb34320827b03b6))) (q (q (w 0x112c39087270dea 0x77c596882f0b22 0x2de43bc84590f32 0x109c61c8496859b) (w 0x1f6c674866e8e43 0x1c8416685a70816 0x218c31582cd8dce 0x15e42cd85a10afa)) (q (w 0x21b414081e310ee 0x1de422c8a0b10ae 0x168416646e78f32 0x78c43b85790b36) (w 0x116450588570502 0x19ba166c7990ef2 0x168470187db8682 0x33e41664c398b36))))) (q (q (q (q (w 0x33dc3738c3910c6 0x1e643bc87e708b2 0x166c2d087da859b 0x240c25a888c8dcf) (w 0xca41b785cd1496 0x17a42f68db70cb6 0x20bc2c885a514b2 0x37f23edc63b1322)) (q (w 0x197420a83f7098e 0xdbc2e586ef0cbe 0x2de4446867d06aa 0x18ec4c8882f0b22) (w 0x15e414087db10c6 0x2df261cc1e310ee 0x361442b8ce98c42 0x173433d83750652))) (q (q (w 0x16742f685eb0b56 0x2644140882f0b22 0x78c43b85790c76 0x218c61c84cf19da) (w 0x21dc2bc82810fb6 0xd2c6f147db83c6 0xa043ed886d19ba 0xb3443d86a10fce)) (q (w 0x772166c1e30ce6 0xe240b489290226 0x31e4295852d10ae 0x167c2cd859d0afa) (w 0x44c0698cd88fb7 0x2eb425d86cd004e 0x20bc2c889030d5a 0x10a42e585ea9873)))) (q (q (q (w 0x1e6437387fe99b3 0x1ba40d286a899ef 0x376614085ec9aa7 0x37241928ce31bc1) (w 0xb3443f87e70d36 0x372607a888e99c7 0x187430f8857102a 0x378e1b38e089bc3)) (q (w 0x168444780f5102a 0x11826fecde10b3a 0x21b2230c7e7034e 0x205417f84610fb6) (w 0xd2c1ba832506ce 0x37846fe88571626 0x1f9c2bc82cd10fe 0x1f9c14081e310ee))) (q (q (w 0x19c6b38d648fb7 0x284c6f681a70762 0x187c30d881510da 0x378622e882f0b22) (w 0x3d461c8d7105a9 0xb3443f8367102a 0x10c42d585ad0b4a 0xdd419486590bd6)) (q (w 0x21dc3f385790696 0x10c46f0869703c6 0x21fc2ce85a10bd6 0x15e42d585a5059a) (w 0x133c0f188770fce 0x44c5a488149c07 0xca460c8c3906ce 0x1a5c1a583750cb2)))))) (q (q (q (q (q (w 0x168470184291bc2 0x1694166887f0b3a 0x1f9c2bc85ab0b5a 0x1f6c26781e310ee) (w 0x338c43d85a510c6 0x11845be886c8fb7 0xc941b3881505fe 0x1874589834b06ea)) (q (w 0x21fc2ce87db10ae 0x169443181e3059a 0x1f9c1408ce310f6 0x1f6e1a58df888c3) (w 0x186c40a8deb10d9 0x2c4a3edc7db0c3e 0x1f6c42b8b498c3a 0x302c5a747db8696))) (q (q (w 0x1e643ff8b7d81c6 0x30e61ba83251c32 0x21fc3f3821b0fb6 0x118442481e3059a) (w 0x21b45ef8de49bc3 0x1f9c30f861b102a 0x1a5c1a58c3897bf 0x86c6f084cf17be)) (q (w 0x1184424859d0b42 0xb3443f85a510c6 0x338c43d87e70af2 0x1f9c14081e310ee) (w 0xb343ed887e88c3 0x282c42b47db8fce 0x11842f684491bfa 0x1f9c0f188770af2)))) (q (q (q (w 0x2df25efc2cd10fe 0x212210dc1e30436 0x1e643ff821b17be 0x1f6c1ba8325065e) (w 0x1f9c1408ce310f6 0x17cc4c886e88fb7 0x1946b382d30d52 0x37b407a81a700ce)) (q (w 0x215c40a886d069a 0x1a5c30e861f0c36 0x16742d0834b04b6 0xb3443f882f0b22) (w 0x15e42f487db099e 0x338c43d84610fce 0x196a5bec1e310ee 0x21225efc63d096a))) (q (q (w 0x1cdc10d86f5150e 0xcbc3cc84d70ffe 0x20bc2c88375064a 0x10c42f68bdf059a) (w 0x11843f385790bd2 0x78c43b8ce310f6 0x1f9c1408b7d0fb6 0x223c0868c188437)) (q (w 0x3bc07986b2859b 0x18fc195865c88c3 0x21b42c28ac48fb7 0x17ac5bec5c50fcf) (w 0xeac6e34c398436 0x2884671c49710da 0x371e10d864108c6 0x3786417859116a1))))) (q (q (q (q (w 0x37842078a910fcd 0x371c10d8c390e42 0x33da6e3c353102a 0x2b144364de1865a) (w 0x371c562c5650ada 0x78c43b8353102a 0x1a6c6444dc78436 0x371e6e3887f1913)) (q (w 0x225440a85c519c5 0x379610d8d210d06 0x371c6f28cf310fd 0x2a26e3c87b0b36) (w 0x1c403d8de588b2 0x1de408e808d0dfa 0x77c0a781530f32 0x37ae27181070436))) (q (q (w 0x20526fcc40f0b69 0x37ae1a581ef1bd6 0x86c0f18ac510ed 0xdd4192866e958b) (w 0x215c6f5859b0b42 0x15026e3c87b1b8e 0x23942f780f31b3e 0x1f9c6fec5c51442)) (q (w 0x86c0e88591069e 0x2054701cac50592 0x3226644887f06a6 0x2de444a8dfd19c5) (w 0x205456281d10b22 0x37fa562c21b1a42 0x3224562887f0d36 0x2b1643d827f04f2)))) (q (q (q (w 0x1a0a644c2f31111 0x7d25bec21b16fa 0x11c0d841f58d36 0x2df440a89d1115e) (w 0x2de42e286e50db6 0x7442c886810d06 0xdc413c827f0436 0x240a5bec1f510fe)) (q (w 0x2df442b422d845a 0x2b1643d8dc7158a 0xd5440a89911c05 0x38225beca030c76) (w 0xd2c2ce85a10c3e 0x338e5628b7d10fe 0xeb42f485ab1205 0x2644436856d0a7a))) (q (q (w 0x13a42f884631c46 0x34141a8849d0932 0x338c40a80f5069a 0x78c43b882f0b22) (w 0xdc45628b7d10fe 0x16742d08de296fb 0x21fc40a8ce38c3e 0x2b145be888d1a42)) (q (w 0xcbc17987fe96fb 0x36544318a59080a 0x1674510886d037e 0x2c4c43f863b0436) (w 0x2df442b86250696 0x338c43f4405958a 0x10162028ac5111a 0x20545be81ef10ad))))))) (q (q (q (q (q (q (w 0x16146fd4b13880a 0xa2c3084d058436 0x11a44fd80eb05a2 0x385a6e3c59f0b42) (w 0x29643ff88630b16 0x378e424821b113e 0x1b3437983af0d45 0x142432d817d098e)) (q (w 0x218c2d287d10f9a 0x1d40c481ff0b16 0x12bc0e786fd003a 0x7440ef882f0b22) (w 0x264443682210436 0x1ffc0f18877102a 0x218c4768530875f 0x1e6458183ae895f))) (q (q (w 0x2c1c6f1832f0ffe 0x13846e388491a0a 0xdd21d7c8150c3a 0x14c26f1c33104fe) (w 0x26ac43187ff0316 0x11fc1c48029071e 0x18fc4498bfd01a2 0x166c2c885f30be2)) (q (w 0x37ee10d882f0b3e 0x378c6fd856d075d 0x371c4248d0510da 0x223443f84e10c3a) (w 0x2df442b8ac5160e 0x78c43b8405102a 0x31e443644059626 0x167c2ce85650ada)))) (q (q (q (w 0x24a2562c1e310ee 0x34c67b4b138712 0x1bdc39784cc96fb 0x20bc2c884d30e5f) (w 0x1a6c3464dfd880a 0x37f22cec59d0b42 0x2df44948c190822 0x21ec2ce887f09a2)) (q (w 0x13f2346c405099e 0xdc42f58dfd8892 0x2022701c405099e 0x19ec7014e09807e) (w 0x1014267859d10fe 0x1f1e3e38e089c07 0x464321828f0625 0x1f1c35486c90dd2))) (q (q (w 0x164406380cf0192 0xc9420284d1105e 0x1ffc2d0859b0cde 0x1f9a08cc7990dce) (w 0x46415785f31156 0x9e43cc86e70ffe 0xc94701837504fe 0x21fc34688490cde)) (q (w 0x86c2cd85a10b3a 0x46643d8405099e 0xc4e38b86b900d1 0x21fc1a98dc519ed) (w 0x46440a8dff0d36 0xdcc658411990f6 0x103420a84110bda 0x9fc13c86ec8b3b))))) (q (q (q (q (w 0x1bcc2e58cd91736 0x1674266872b0e52 0x101425d882f0b22 0x1e6437387ff16fa) (w 0x102c481459d90f6 0xc9c2e685cb1872 0xabc33f8de106e6 0x11f424185f90be2)) (q (w 0x1e6437387ff0b3a 0x101425d882f0b22 0x7d443f8deb16fa 0x1a3608c885710f6) (w 0xc9c2e58b671149 0x19fc02380291bc2 0xb3c16889c1055e 0x1b9c2fc85f10ffe))) (q (q (w 0x16743cc847d0906 0x20bc2c88353160e 0x215c0fa887f16fa 0x1a3440a887b0232) (w 0x1bf40358bee83eb 0x1e643bc813301b6 0x3894244821b03be 0x7d442484690cde)) (q (w 0x166c2d0811910ae 0x10c4f1411990f6 0x1eda0efc0f5008a 0x1ffc56288490712) (w 0x218c70b8dcd0a56 0x15942b6857310da 0x167c2cd811903eb 0x46610d81e310ee)))) (q (q (q (w 0x1a842cec4590a01 0x133c3bc8ce30b43 0x78c08c8655080a 0x267c6f982d48d1b) (w 0x164431d835309a2 0x3d422e8119105e 0x3440658405085a 0x20bc2c88d568d73)) (q (w 0x16941c484ae8dcf 0x88425a8bdf175a 0x86c2cf859b044a 0x34ba257c119080a) (w 0x1cdc4cf86a70be6 0x20bc35c84d70dce 0x1174509842d0232 0x12bc06880cb080a))) (q (q (w 0xc3e187811a8d73 0x1acc58382950166 0x77c01183f70d96 0x24a460c8d110992) (w 0x3d4509842d0d72 0x20bc2c8868d102a 0x464257845d080a 0x256a257c7ff10ae)) (q (w 0xb0c192886302d2 0xbcc14d8d0112ba 0x1b6a35cc1190436 0x6c414986fd8dca) (w 0xb5416885cd0096 0x264470d8cdd154a 0x7442c8863b06a6 0x17aa3bcc1190436)))))) (q (q (q (q (q (w 0x10b42188e1b06e2 0x10342f647b78852 0xdbc1b886610f8f 0x38c3cc47e78b56) (w 0x23b456546b98d72 0x197c2d2832506de 0x88431e84b517be 0x464202821b044a)) (q (w 0x196c1b987c68443 0x16ac3f388af0cba 0x1e6407182210dce 0x3d420287790f6e) (w 0x88608c86b9102a 0x21b4216843113fd 0x8962678e230dce 0x12bc3ff82211091))) (q (q (w 0x18f4692422190ae 0x3244368225035a 0x26841698e230fce 0x3d46e287790f6e) (w 0xcbc3468815051a 0x1014267882f0b22 0x886110811910ae 0x16ac32d840d0bcd)) (q (w 0x12be1a58cdc844b 0x33d4644887f10da 0xa6c312810719c6 0x164608c821b05e6) (w 0xeba346c6211a09 0x18746e388491bf6 0x1a344368cdd10fe 0x20540f78de3160e)))) (q (q (q (w 0x46420284cf0b22 0x16942f341ef8442 0x1a3635084fe8b23 0x19cc32a8405099e) (w 0x6c2202c1e30232 0x41c4fd46b98dfa 0x22bc1d746e78c4a 0x338c40a89a1021a)) (q (w 0x21fc5a4834b065e 0x8840f787ff080a 0xd3c37641198232 0x7d408c41ef86aa) (w 0x21dc10d859f0b36 0x2934455411983c6 0x7d63d2855083c7 0xfda10dc45d133d))) (q (q (w 0x3844f64221885e 0xf4c1e78532875f 0x10160cf82d487a7 0x166e374863f14b1) (w 0x28842cfc5ef0a81 0x3e435446fd8b8a 0xdd40e989668ef3 0x6b60d68a4083a7)) (q (w 0x1e66129825b0a81 0x27c23dbc1a50d5d 0x6740ff47e78546 0xed421785ea8fff) (w 0x3cc353870b1a62 0x1174447849701de 0x1a8467685ec902b 0x1cac26686550b4a))))) (q (q (q (q (w 0x133c25d84d30de6 0x1cf43a88281102a 0xde406f80d91866 0x11fc1c7847d0822) (w 0x1bb2417c45d018e 0x2052424c71302da 0x11fc1c783790a6a 0x45242bc28108ba)) (q (w 0x1acc431c06501e6 0x11402581da90db 0x154243dc3b510ef 0xfdc385887b08c2) (w 0x10441bc84d30dea 0x2bdc22e847d08fe 0xa0442b879f0976 0x31c23f838f0a6a))) (q (q (w 0x14d4417878508ba 0x21ec24d482f8c52 0x1bd41fb870b08c2 0x16942f4843110af) (w 0x23d440a87470976 0x364619873d0502 0x11f4208837901be 0x1174063847f071e)) (q (w 0x10c421485ea90ff 0x205425d8857114b 0xde41408af7133f 0x117423e847f0822) (w 0x20bc43f878513c7 0x11fc15c8535071e 0x1d0a417c45d018e 0x20bc3c980df01b2)))) (q (q (q (w 0x10441bc899e905f 0x2bdc22e847d08fe 0x11fc1c789e290ff 0x2343b2499f88ba) (w 0x267c046877293c7 0xf040e4806113c6 0x18a417f8535105e 0xdec40a482f818e)) (q (w 0x21ea4f1c45d092e 0x43c359849b0e22 0x382c1ba49ed80ca 0x67c0b482f10696) (w 0xa6c31181db03ba 0x27c462789ec93e3 0x2e2406589e3114a 0x2906140853508ba))) (q (q (w 0x474328835d0645 0x1cfc19b82270032 0xa6c0468093012a 0x1fc328c1190f46) (w 0x2a459680a700fa 0x2904526c76508b2 0x278c45289ec958b 0xa0406880cb13e2)) (q (w 0x117456288250fc2 0x13a45ab49f18a6a 0x2b2e4cf8a4c958b 0x21fc033802903b9) (w 0x11fc56587e10502 0x27c629a845d13e2 0x1e4c29a8a41133d 0x126a4f8c9f10f0a)))))))))) (q (q (q (q (w 0x2b2e4478a41885a 0x18a417f882f13e1 0x2d26011887e905f 0x117423f828103b6) (w 0x2d9c619878496cf 0xa6c176819f0392 0x2d9e06385350c46 0x2d9c3eb899f101d)) (q (w 0x20625b3c535018e 0x206c5ef861b1886 0x134425a8bad0a32 0x32c4f6885703ba) (w 0x25c443f84cf114a 0x203c1408b8913c6 0x27c41f388130fae 0x20bc29a845d16ce))) (q (q (w 0x23d44e48868905f 0x19644cf88670cde 0xa041ba85e90b46 0x215e22e847d0a6a) (w 0x126c0258b5b1a61 0x32c08681db19d6 0x25c622e811301a2 0x17ac19288570502)) (q (w 0x215e29a828106ea 0xd2c42b8a4d0f09 0x215e2e1829b05e2 0x17ac5c4897110fd) (w 0x215c3eb880f0502 0x15242a585c30a6a 0x15262be882f0a9a 0x1c2c0ed81a50d4d)))) (q (q (q (w 0x223c216887b13da 0x3d450980d10196 0x14d41408c4d08ba 0x24c19b82c68a97) (w 0x116405480a70d2a 0x152c3d187850eca 0x18a416482ff018e 0x2d24688454b8232)) (q (w 0x215e140845d08fe 0x1a425d86bd07ed 0xe3c447842d03be 0x1f8407a8a131a22) (w 0x11fc20888570fca 0x215e626845d08fa 0x215a4b8c69b15b9 0x15242be85350a96))) (w 0x152e08981da8a93 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(5,15503909011),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,85771705958532),(21,936845489248256133),(71,1182075622925584638699248678375628351238979588),(78,113260906021007),(140,235),(146,7748474781954932375699),(149,981889732597473426),(171,8781695141208258961583),(172,9224227824150620070045),(173,96767560523909),(174,1040457422433869993),(175,999899734335471758),(190,10773132750418941878276),(191,10773348923201055662084),(192,10773348927599370608644),(203,810742502202318980),(204,1026915284316102788),(205,1026919682362613892),(206,1026919682631049348),(214,468430991934283783),(215,10846928735012546469894),(216,10847144907794660253702),(217,10847144912192706764806),(218,10847144912193109417990),(229,819750800968704134),(230,1035923583082487942),(231,1035927981531652230),(233,2287666511357753499685),(239,47832446869511),(241,4685968447862754295870),(242,90713736257556),(243,17614360195764928077464284904494039061),(246,69827377856572),(247,1819524075560099884),(248,4685941425714160394281),(250,36573806527533113527549959),(265,38085074311363111413989420),(269,563017029469773901),(272,123314529255307582965866562),(274,563017031013433421),(278,2150158270771006118243477641109550),(282,1004407732881825940),(295,3837386668333064380454),(298,30239925592079),(300,14295867540),(307,9076626847213997645974),(317,468429889603969032),(324,2251609940426824538008949281472556),(332,15089697890763104739346),(338,9335160511064610136211),(358,51683221233749),(368,222108194734179),(370,122601385639958),(371,855785096552431766),(375,828761848849604741),(391,155037179830299),(393,2150158270771006118231929480331268),(395,1135011022027194523),(397,140204712812734),(399,1108009767241474203),(400,12950091770787864870978),(410,122060220711095),(411,8633927506343123763357),(413,9335106447525364908189),(427,2576128490155799620174094440783916),(431,9408893424920318804130),(443,80273342496835),(447,213861857525859),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(454,382851053470777349),(456,1459212463857246212),(457,1459221259950268420),(468,1026937276964839556),(471,125908376854661),(473,1468220762757849094),(474,1468229558850871302),(485,1035945575865442438),(489,1062975419496824969),(499,1491011),(507,15053020595190753755202),(509,923326993851793540),(511,932334193106534532),(513,986377388634980484),(514,91813382119446),(515,119860593524899),(525,60480119504937),(542,1035950524204638342),(560,1842020080779714564),(563,14757800630218742456338),(570,981902380739747986),(576,4612140928724500062228),(591,68726725247029),(593,269902968825080357342314709038),(596,122060220711062),(599,105011884302439),(605,52232909922324),(645,16913375373),(659,1049447026616762533),(676,317181551100244881328895091739105501569109),(677,468400752277372949),(679,616568497283720817802066059390),(680,47834460635158),(683,32989308690468),(686,1071984270166769830),(688,8523422683936004055175),(712,563010433540989008),(717,119688268305303805549199404),(718,17181687953),(719,554003234286264358),(720,1144052860462022801),(728,68726255427661),(730,13429788191944442740780),(735,130307430383788),(736,138554371571884),(745,13503584176538181550126),(750,139654017630414),(751,131407076245678),(752,139654017433774),(787,572025879065829424),(789,1187935),(792,77380439978821254500040758),(802,15053110685878018850874),(808,33899026021659107245098904584226635816),(809,1144052860663316666),(811,37783470230429187420225597),(821,5963328036398969960842355181682711),(838,139654890193118),(839,117110270566547),(841,1153061708313116862),(842,125355601207437),(849,1751936540138848260),(850,1148555359906676919),(851,1769950938648330244),(852,1787965337157812228),(853,68725651447861),(854,1751958533056086060),(855,1823994134176776196),(856,3318039),(857,1842008532686258180),(858,7748447747163028619411),(859,2435150371610964312068),(860,262474118076930293647676858374),(861,3318025),(862,3350793),(863,25389877416323669033009156),(864,3318037),(865,25994340335139282386731012),(866,8744810635517391839394),(867,3186971),(869,3350811),(871,3219749),(872,3252517),(873,3285285),(875,3350821),(876,3186983),(878,3252519),(879,3285287),(881,3350823),(882,1769972931565568044),(883,122060220833975),(884,1783483730447679532),(885,14757656497436332810258),(886,1819512527466643500),(887,1842030525603495980),(888,14905230450026009223186),(889,14352044320389790793794),(890,14499618272979467206722),(891,14794766178158820032578),(892,72241841054593734300459144),(894,572014334193680422),(896,135254360342726),(897,3252549),(898,3318085),(900,3187015),(902,3252551),(903,3318087),(905,14942340130748496445506),(906,224307217989731),(907,14610298737421724516418),(908,1121500773102297223),(909,3187039),(910,3285359),(912,572008835561693263),(914,3318097),(916,3318109),(919,37480611536681379444654146),(920,3318111),(922,1121518367436087446),(926,80273342496875),(927,756685010740740136),(929,1026900988382969956),(930,954843394345042004),(931,1134987379439861884),(933,307042076661112988414421516332),(935,13540387581146570522690),(936,1143994578694602878),(937,963850593599782998),(938,1652879341253935148),(939,819735405523927094),(940,1035908187637710950),(941,810728206269186100),(942,80274013601924),(944,824258248953725061),(945,70730683699002957085638806),(950,54429382639636),(956,119989097627488584571437060),(960,544992186539229222),(966,3984965149811403989012),(972,468430992672546863),(976,544996034964398118),(978,544992186538844167),(980,136903627784342),(982,1031448572636463213),(984,69219341984054532276715580),(985,9224493560170953719986),(987,122406174453919455710953476),(989,2097407),(991,15053034108739421585474),(993,572013784303329321),(995,486445940602413104),(996,69825901404230),(998,544994935452770340),(1000,563007134804648013),(1005,68726724976693),(1011,7748456756011550802067),(1017,3837377668281373466665),(1023,4706083583113257583045430704406660),(1027,68723033915428),(1028,117108861206662),(1034,257522359248139015981623541764),(1039,2150098844208105591415719610859524),(1041,2150098844208105591415721020260358),(1043,68915560935102388437680265),(1045,1117012568181407864),(1047,21742412901735207180673255097967468732108126199862),(1048,8560329705973257527462),(1049,8560329705973257527465),(1051,1116972980930379896),(1053,1153060609606918317),(1055,1153060609606844620),(1060,17614319690372888063741565640026431525),(1073,47831507435527),(1078,123615875086324775312834564),(1083,468413397130878983),(1085,98531291680769657035685929),(1087,257522358989875571407792013316),(1091,1035927977974374454),(1092,9076653869361651949718),(1093,6936804533563372576901),(1094,69827377741886),(1095,51682885672982),(1096,779213455781740692),(1097,56628540227631),(1098,69825297276990),(1099,936862533826240647),(1100,8523332619641111781512),(1101,108313439240333),(1102,46733271195701),(1103,46733271162933),(1104,1148536116574019782),(1105,3837386676579804168214),(1106,57180980633648),(1107,131401304367238),(1108,1071984270166614182),(1109,69827176489022),(1110,1153061708313116883),(1111,67624126308374),(1112,140754468577468),(1113,122609238179892),(1114,51682885394454),(1115,16846069908),(1116,77380587629359779806863508),(1117,34088551882774),(1118,140754603188460),(1119,140202162667670),(1120,846776246285262988),(1121,14430101654),(1122,117112082432133),(1123,117112082702469),(1124,1121531562716209321),(1125,495453140528439366),(1126,140754199969961),(1127,1148553160883421371),(1128,140754603188412),(1129,140204444549304),(1130,1148557009912512744),(1131,544996034964226096),(1132,1148519072331514006),(1133,1148519072331612310),(1134,1148557008502956242),(1135,9076843046387410722982),(1136,127008023134358),(1137,77380661434351023514378446),(1138,572017632124526614),(1139,14295908557),(1140,1153061709319864508),(1141,1148519072331636886),(1142,6863004042621361627236),(1143,14899929223),(1144,69827176415287),(1145,140754199945385),(1146,17114833084),(1147,1112492474403037332),(1148,1139548158437064845),(1149,30240126828564),(1150,139104999669869),(1151,136904768422071),(1152,136901547188393),(1153,262470492037476332793191841836),(1154,563016480653590596),(1155,846777897163399315),(1156,1044949475913932933),(1157,136905707946153),(1158,14430150804),(1159,9408695262688423854230),(1160,70125040170545079710187655),(1161,47834460217352),(1162,1153060608130326676),(1163,1153060609606459549),(1164,127557107761288),(1165,1053947328648847525),(1166,8781695141206178586793),(1167,9334881264245931221140),(1168,7010591510958125162646),(1169,7859195784293474664596),(1170,1108003719122149526),(1171,140754468438125),(1172,47834460618772),(1173,14430027926),(1174,950360688727212182),(1175,1139532766213980314),(1176,9076626847212990808115),(1177,382843355748802580),(1178,17114800312),(1179,17181958352),(1180,110016271317446433922424869),(1181,1126021967331434643),(1182,572008835561537558),(1183,7932928714643804045462),(1184,69822679760934),(1185,454896551270432809),(1186,1044961022799683748),(1187,9076816018191502762162),(1188,45633759518740),(1189,9445881522749001547998),(1190,144296839291692997547935750815164783443972),(1191,17614360195764021198591594200123359236),(1192,76170960756909156876255428),(1193,76171071437359852419358856),(1194,9335106447525834768546),(1195,32989040255012),(1196,262473514794756239832709087236),(1197,563007134804443172),(1198,1031424932129874068),(1199,1126021967331868829),(1200,9335097462319832735940),(1201,828761849185075261),(1202,4058752127206357917734),(1203,34088551882790),(1204,7674768858908179153032),(1205,8707800064223343640709),(1206,3837386693623106936873),(1207,9371945888628964769934),(1208,1148557009710989502),(1209,609137228278080628430688403604),(1210,9224412492627606724791),(1211,9334881264245931221139),(1212,3837377660034230853670),(1213,55528894308390),(1214,616564868735153834017265303702),(1215,9334881264245931221125),(1216,69827377856604),(1217,69822679785510),(1218,5132058759699407531524040141357188),(1219,68725181440053),(1220,68723033915412),(1221,1026920778988101686),(1222,833265998501306502),(1223,1148555905367113890),(1224,8389607469),(1225,68727664451629),(1226,4686036011750017957937),(1227,135254628819094),(1228,68727664844892),(1229,70126147164337935236415580),(1230,999903583431532694),(1231,31435834900682792115707924),(1232,32989040254996),(1233,81919790981188),(1234,846777897297813668),(1235,4746655843864697994391114873102486),(1236,8634116660276118233255),(1237,46732935602212),(1238,8449437548707872874653),(1239,1121496924677243028),(1240,67623992074260),(1241,67625669853237),(1242,68726725247027),(1243,4612172464368527114300),(1244,1130506872711053460),(1245,140202431103133),(1246,1121499673590669445),(1247,828761849185280148),(1248,46732801359908),(1249,98966516178965),(1250,846776246755033139),(1251,1121499673590669476),(1252,9261305965378909757502),(1253,1121500773102297238),(1254,9335097462319832473764),(1255,69825297104947),(1256,572008833883758630),(1257,495452590638030889),(1258,9224480046622621188243),(1259,108308070047826),(1260,8633995070234212671638),(1261,9445881522749001547966),(1262,105007051751446),(1263,30240126844950),(1264,45633423851542),(1266,8560320698775009263749),(1267,68727664902197),(1268,103364630315155),(1269,7674638263315883761806),(1271,9224480046622218576019),(1273,3837377684775725506565),(1274,959367336481177747),(1275,83018967040070),(1276,120409140994196),(1277,1108007568553975958),(1278,76169374120719644240347284),(1279,4058752127208035762198),(1280,69827176415279),(1281,69827377741879),(1282,68727664844853),(1283,999901933895573646),(1284,140754200363239),(1285,1761488),(1286,5192928278685214803058177340702882),(1287,16846119120),(1288,1044961022799618212),(1289,47834259308599),(1290,47834460635191),(1291,486445941139071012),(1292,14295400517),(1293,8449437547607555735699),(1294,71335072848857773487980692),(1295,936844941103079560),(1296,69827176489054),(1297,1121523316177813670),(1298,846771848238760081),(1299,4464575992130506661895),(1300,1108003719927685318),(1301,135254628819142),(1302,1108003719121903763),(1303,118210789040275),(1304,1153061709118619838),(1305,495453140528439334),(1306,136905708314808),(1307,9261292448533922095272),(1308,9076694401758298259591),(1309,828761847171096613),(1310,139654017376430),(1311,314470321470415540720478142508),(1312,427889798859579414),(1313,7859141737249454227604),(1314,136905708331192),(1315,569516195697485668369336287366),(1316,69825901404198),(1317,563007134804615245),(1319,2097357),(1320,69827377872990),(1321,76473265985268412507922581),(1322,17181630672),(1323,17181663447),(1324,68727664844860),(1325,136904701681848),(1326,8781474434586324025489),(1327,1040432681274720431),(1328,69827377725500),(1329,114362497957957),(1330,64383048193579887799058468),(1331,846777897163235461),(1332,103366643654804),(1333,105014636109975),(1334,1035944471051493460),(1335,9076843046387410083975),(1336,1022420481855627428),(1337,9408884439714383601799),(1338,1022418282630906004),(1339,101717040758837),(1340,140202162569366),(1341,74355727132375417770549383),(1342,96766755192968),(1343,999903582626168977),(1344,74961075454361527884324984),(1345,1135011021691650204),(1346,8449437547608159715461),(1347,68725181653069),(1348,5192928284428055190603983178080418),(1349,8523251547150365401238),(1350,1044962121102721159),(1351,828762946816958503),(1352,572016533284118576),(1353,9408965512753543889007),(1354,999900284628361366),(1355,846767450192248965),(1356,1121514516997644423),(1357,97318457376933),(1358,1071978770998018193),(1359,792725353370058887),(1360,136348636741672),(1361,9445872513899606876357),(1362,69827377872958),(1363,1130533264211607716),(1364,633902378211967181993612247202),(1365,140754200363223),(1366,16711999672),(1367,16711606441),(1368,1035926878865449012),(1369,7859141737249454235781),(1370,6789226077374068719749),(1371,1026919679208005684),(1372,1144039658134380649),(1373,1026920778719633462),(1374,1135032458745421929),(1375,1026937271394050132),(1376,98966516506685),(1377,6678478045741919051816),(1378,17114833079),(1379,68726255165481),(1380,9150242661430939549736),(1381,391859902328987670),(1382,846777897163571333),(1383,1747442840008957956),(1384,8412562066711552172180),(1385,68915708522567426263720084),(1386,4612172464368527310884),(1387,262468981064678267941168398340),(1388,130307430383781),(1389,2150190453584585897409895756611588),(1390,9445881522749001416894),(1391,131398888128560),(1392,131407545172016),(1393,752191854459879465),(1394,1787965339640979460),(1395,454893802491289620),(1396,123314455468337336381194306),(1397,64079746868077093224218708),(1398,139104060145843),(1399,1130538760830238870),(1400,9445872502353392214173),(1401,9408965480865357799581),(1402,2150190453584733520903729460592644),(1403,7181500464),(1404,9445872501803636400285),(1405,137453652074653),(1406,139102919516317),(1407,968371786755506323),(1408,69823015346224),(1409,118209647976595),(1410,34088551628819),(1411,4161200147),(1412,81919321194564),(1413,136354743525417),(1414,9445881522747390746814),(1415,391851654649405462),(1416,4501496501875354673202),(1417,108307734503444),(1418,140754468438203),(1419,1026918033095172228),(1420,122604070322238),(1421,3837386691973973729321),(1422,117112082702493),(1423,140202162667727),(1424,69825968529475),(1425,130307430121613),(1426,3837377674879047172133),(1427,7674638254518985359493),(1428,579421832443704351003906179112),(1429,1144034165945630846),(1430,936845490053587077),(1431,70730204146703035628920965),(1432,6494033123002691944583),(1433,76775201828339497806086180),(1434,7181500496),(1435,1067478468630126740),(1436,486445940736655439),(1437,572016533284118608),(1438,563007134804754500),(1439,75264266387692935362035880),(1440,16912310332),(1441,69827377799228),(1442,8389361723),(1443,9408965508355497582782),(1445,69827176046639),(1446,6174711875),(1447,9150431836806961201300),(1448,3911115112128344326210),(1449,127008492937429),(1450,1144031417434808446),(1451,140204712902839),(1452,58830852235300),(1454,4612154448320146350157),(1455,14610321265866765189166),(1456,468430992672219143),(1457,468430992873758767),(1458,486445941273698340),(1460,3837386691975651647558),(1461,1837514832556367876),(1462,97927603561242183510564868),(1463,105007051849766),(1464,486445941273698372),(1465,468429892825489444),(1466,9445872479811256221844),(1467,8523702366),(1468,8523595835),(1469,3837377684776262672452),(1471,468430992873545735),(1472,140754468946029),(1473,108312969494662),(1474,74357461157846294518423702),(1475,1026940575633997924),(1476,468429889805295621),(1477,127008023158934),(1478,2029367050631890780169),(1479,74961813378180867410862228),(1480,105011884277854),(1481,9076766462650871070886),(1482,118207567093831),(1483,1108007568553697430),(1484,58830852235332),(1485,69826370846779),(1486,70730204196258027511496836),(1487,454892702778163205),(1488,170161456337568176345753891790966115942406),(1489,1819512527466668073),(1490,76473708490929757775700116),(1491,76473708635052092945629341),(1492,981902380337037398),(1493,846777347407683748),(1494,50583642480708),(1495,76473266007766068068892829),(1496,982955826990441485484213551110),(1497,1044962121573073032),(1498,75264044833085625088704680),(1499,9261373541367982907558),(1500,131400163115070),(1501,1148536114828992690),(1502,495453140394049581),(1503,103366442524835),(1504,1130504673687797908),(1505,609136625549340423124380074134),(1506,117110136283270),(1507,564557484106178380711255556244),(1508,7859209291242790887558),(1509,127557107327109),(1510,135254360342735),(1511,1044949476047986823),(1512,8560316187477793636484),(1513,69825297047574),(1514,609136625549358428175966994566),(1515,127557309087877),(1516,8560316187478465282246),(1517,959382182505652371),(1518,103912238317660),(1519,68726725271643),(1520,131407076245695),(1521,468430988847120391),(1522,112713230590085),(1523,122060220588167),(1524,8523395679379461947524),(1525,5172640921855320734684142732902562),(1526,579420320474669516182225436829),(1527,792713258406576263),(1528,16577634452),(1529,9187523500931244531869),(1530,139654017458350),(1531,1818829),(1532,1468220762757849127),(1533,463901001544548359),(1534,17614360195764928077450771906454241284),(1535,1153061709118619831),(1536,74355948497810652570968233),(1537,140202431144134),(1538,55531511914501),(1539,75264709141079201391853694),(1540,9408961004756541432034),(1541,959361289905545364),(1542,1010197459362780703868869771330),(1543,17181688015),(1544,2097359),(1545,69827377815646),(1546,139104933036216),(1547,563010433540988976),(1548,50583374045204),(1549,633902378470239620021729198242),(1550,77380587633867778822865093),(1551,1026913082138239016),(1552,7010591510958125006983),(1553,131404995559591),(1554,69825901346878),(1555,70126147029240945290018964),(1556,1044943978355556433),(1557,30225949706249592599789572),(1558,626473226376235989248756850850),(1559,1121526065091354820),(1560,824251100920053800),(1561,6678478045741919027240),(1562,9187519006128649724039),(1563,609136019573626447386241253544),(1565,1044962121573073092),(1566,14430150852),(1567,6493997087608401887365),(1568,15369674962),(1569,1148557009711120606),(1570,1035925232349929606),(1571,1153058409375260841),(1572,59380540940324),(1573,9076843046387410321543),(1574,5839020087),(1576,46734747664437),(1577,5704802357),(1578,9224480049372071608498),(1579,8560181070692007354533),(1580,81919455436868),(1581,14295908485),(1582,64383048373767858728108166),(1583,75264266387694584629477544),(1584,549493036112338997),(1585,1121531562649125033),(1586,1076482369484349590),(1587,1139510222064402580),(1588,14295474309),(1589,1153060608667197636),(1590,1818769),(1591,8449455562006669197445),(1592,1148545463832297679),(1593,113812205592726),(1594,1153061709319413917),(1595,15369674900),(1596,1071984270166999255),(1597,119860593524803),(1598,125908377288852),(1599,1040449725517054102),(1600,70126147164355531113824388),(1601,1704143),(1602,1153060607526084765),(1603,609136323244116548223835111558),(1605,1044962121572974728),(1606,70125593703468927250366550),(1607,1062977070777933988),(1608,1139548161389797533),(1609,2097297),(1610,17181909223),(1611,8560050433308336906277),(1612,140204444664037),(1613,17114800360),(1614,1153060607123661005),(1615,140754200477925),(1616,69827176546359),(1617,140754200355045),(1618,923341288241315985),(1619,14295400595),(1620,1044962121103302792),(1621,130307430326444),(1622,1121518367436087431),(1623,1761415),(1624,46733808074805),(1625,544994935452770371),(1626,9372022477312031572104),(1627,15369691349),(1628,2097247),(1629,69822679760918),(1630,69822679785494),(1631,17180647505),(1632,77380661420849021262217422),(1633,77380661420850670529659086),(1634,69827176489015),(1635,69827377815607),(1636,1108007568822427798),(1637,1112492474403037348),(1638,69824827285557),(1639,1062976521022226645),(1640,14430150861),(1641,5839044627),(1642,70126147096801536703266948),(1643,1044962122512498852),(1645,138554371571901),(1646,69827377815614),(1647,70126220762173494038659208),(1648,4161241129),(1650,9335178504564948729904),(1651,1148518522240155798),(1652,130857387729111),(1653,5839020054),(1654,17181687889),(1655,7932955736241568268438),(1656,9408947464267556602022),(1657,17114833132),(1658,8523224525002509721750),(1660,1704031),(1661,97318457409577),(1662,14647174191377277050886),(1663,810740302977540228),(1664,846777347407683732),(1665,9334867750697129189524),(1667,981901280825409620),(1668,923324245609709713),(1669,139654017433777),(1670,8523251547150365376678),(1671,9408911461862038323398),(1672,47832446959624),(1673,887308094182588581),(1674,727940178971584252433408524294),(1675,140754199961769),(1676,1040457421293019305),(1677,15089819494550180372486),(1678,139654017458353),(1679,128657491894407),(1680,51682885484599),(1681,77380587633866126736605346),(1683,563017029805056045),(1684,8560068465856640852101),(1685,563000534513369133),(1686,16040902799),(1687,391858251249369095),(1688,1468229559052197894),(1689,9335097462319832539309),(1690,9076843046387410346119),(1691,950360688592978068),(1692,1067480668794552456),(1693,136351858475049),(1694,8560320698774741164228),(1695,139104932520117),(1696,828762948495548566),(1697,631423777755100336306609701014),(1698,70124745022643199228035236),(1699,8523726907),(1700,127008492937366),(1701,136904768413865),(1702,140754467790909),(1703,15906668685),(1704,9408979012556504359090),(1705,17613609726801645310645872814238875652),(1706,81917643235364),(1707,38085074455495893286748226),(1708,138003005079700),(1709,14294753301),(1710,9371513495230343659596),(1711,468429893161033796),(1712,9408839397120100843670),(1713,8275532635339373413657462557933634),(1714,170158797759864816824706172686144343425028),(1715,47832447107091),(1716,10773348927599706152964),(1717,51682885427238),(1718,77078245480481981489201327),(1719,1148557009912447198),(1720,57179973738535),(1721,17181958351),(1722,3984965149813551570985),(1723,68727664771117),(1724,122060220457095),(1725,17614380564842425028692158333682303012),(1726,15503941847),(1727,69826371084375),(1728,572017629976780822),(1729,30830486412040401280090116),(1730,2576128491667288936085707345477676),(1731,1053962173599064197),(1732,136904567087273),(1733,1121532109115932726),(1734,9187523484987318648886),(1735,252559716987521837668862312452),(1736,262463237744553761983627837444),(1737,163424407381515613988601249796),(1738,9076870067985376010409),(1739,8412534982434108022821),(1740,344404972296414748369787932532221817364630),(1741,1319590975911280644),(1742,247607956756593339174915981316),(1743,262460819745340580137078677510),(1744,572017631654699070),(1745,136905774579814),(1746,262470492037476332790507159556),(1747,495453140528029734),(1748,4058752127205888016406),(1749,122060220588179),(1750,140754468831411),(1751,116558701961237),(1752,130303739011220),(1753,32039965719555534293139522),(1754,2028404386586195586886435954900998),(1755,572024230133956687),(1756,32644834507263269157642261),(1757,103915929854108),(1758,8560329705974398263431),(1759,5172633493308538258687149508755618),(1760,117111948624005),(1761,7859137233649826865285),(1762,47832917008437),(1764,51682885673015),(1765,1071983720276615337),(1767,887277854189723746),(1768,262474119257666047147430658054),(1769,68916815426303677304217637),(1770,463904850171043881),(1771,9224480046622017249461),(1772,59380607877161),(1773,46732801130504),(1774,74357129229046807056924822),(1775,136904567349432),(1777,8389115949),(1778,96766755176584),(1779,2535571103424878000936832075251758),(1780,140754200338616),(1782,3837386668332997222408),(1783,4685972946511357853718),(1784,47834460618805),(1786,1071984270166507591),(1787,1319612968828518444),(1788,13429788191944442781740),(1790,1818705),(1792,71335183677961894102401192),(1794,423386199232012307),(1795,819750800968704151),(1797,815249400095998013),(1798,8560181060245908717704),(1799,7342533809698187034756),(1800,7342691439533838475398),(1805,47833453936695),(1806,9076653869361651949734),(1807,36573806527533111983923241),(1811,74357129229043508522041494),(1812,68726725238869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753174,get4 s2753174 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753174 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efc42bcc2b08f5 0x14f446b85e9081e 0x22941d886b30a96 0x1174086888f0936) (w 0x152e14080cb01a2 0x118435983b10935 0xe4c25a8bac93c7 0x15424f6c70707ee)) (q (w 0x6a41d881db0082 0x15c13481cc8353 0x27c6673836702a6 0xdd2526c1ef1b41) (w 0xc1e378830d060e 0xe2c23d87bf0a35 0x126c21684bd0e2e 0x166422e810d111e))) (q (q (w 0x1abc35483070bf6 0x32c068845d13c6 0x33aa0d4c5090352 0x6a60d48b49821a) (w 0x1e544388c7510e5 0xe2c5bd847a96b7 0x84437585fa96cf 0x43456546eb8b32)) (q (w 0x1bb45a284c70e2e 0x34422e86af0d52 0xe4c6b14acb8196 0x12e42fd4b7b8e0e) (w 0x1ccc18384cd16fb 0x28ca5d6c9e30d5e 0x30e62ca8b5903aa 0x10b4266872b0de6)))) (q (q (q (w 0x244c447849b0976 0xde41538bad01de 0x11fc1c7847d0822 0x2eb6513850908ba) (w 0x2da64a683ad16d1 0xc1c2fd859907ee 0x313e22e89e30d5e 0x75448185b30f99)) (q (w 0x5b451f45b38346 0x16ca51fca3303ae 0xa5c51f81d516b2 0xa5e284863b0bf6) (w 0x135c39b8c390de9 0x223c24d842d052e 0x131c62780ef1226 0xa5e513850908ba))) (q (q (w 0x10441bc82a7175a 0x117423f838f08fa 0x2eb627489f08b67 0x125c61cc42f14a1) (w 0xec40fa4c4f89a6 0x1bac5b4871683eb 0x2da622e80070d52 0x11fc1c785b310fd)) (q (w 0x2341e545b388ba 0x31d61ee80a70882 0x13322d9c2810b65 0x118425d8c898e66) (w 0x10441bc849b092e 0x336622e847d08fe 0x75a671c3ef0999 0xfbc1da4cf784a6))))) (q (q (q (q (w 0x1c443998cd9099a 0xde408a80f308c2 0x117423e847f0822 0x15546738a3c9a0b) (w 0x20bc1ee80a704de 0x28fa2a4c29b0a92 0x135c1088b5903aa 0x1c2438d86f3076a)) (q (w 0xa5c43f4709885a 0xde4384872b099a 0x11fc1c7847d0822 0xa0403284bb08ba) (w 0x35fc2d2872e852f 0x1f242e28a91075a 0x18c61485ec8e13 0x126c08a85a50756))) (q (q (w 0x27c45ab80eb0fd6 0x163c38487ed09d2 0xe2428786290a6a 0x1f9423e841106f2) (w 0x1f5c14d845d08fe 0x1141da47098b66 0x1184386849b022a 0x12ec45283f70e2e)) (q (w 0x10441bc8709102a 0x117423f838f08fa 0x1fb2384c5b30fca 0xdc425a8bad184a) (w 0x244c08a8b6901d6 0x7d42c78c7500c6 0x124431485350a12 0x10441bc83890a1e)))) (q (q (q (w 0x9cc3eb838f08fa 0x1d9422e847f08b2 0xdcc354859a902b 0x244c08a8d0501e6) (w 0x2cb4618854900c6 0x116440a87e30f0a 0x9cc13f82790eca 0xe2428782a70e12)) (q (w 0x11fc3f2838f06f2 0x16cc3eb829b08ba 0xa9c14081a88a93 0x21dc24d41a98a92) (w 0x21ea2cdc4610d66 0x1174447849b085a 0x11742cd8711021a 0x1baa2d9c0cb01a2))) (q (q (w 0x131c5a246eb8b2e 0x197a384c7170dd2 0x16ca40ac4c70c7a 0x15240d485b38502) (w 0x17ea0d4c5491692 0x1fb45bc86410de2 0x2da436d8bad0cd6 0x3ac07986a70d5e)) (q (w 0x2d9c29a87d70fb2 0x1faa335c45d0a12 0x2d5c104820d0e12 0x13442fd87ed0de2) (w 0xfdc35486af097a 0x126c26783ad0762 0x278c5b3866b111e 0x1f943ec845d0a12)))))) (q (q (q (q (q (w 0xd045c7466b8fae 0x20be08685488e13 0x2d4243bc6290e11 0x21fe2d285ed17be) (w 0x62489c7e50fb2 0x534062809508e6 0x30c439f811d1a12 0x11644898273165a)) (q (w 0x1f446c1803f0eca 0x133c21688770fd6 0x19ac417888f0936 0x31c28782a708ba) (w 0x1e143ec80cb01a2 0x6a43eb829b0a92 0x16546d240c58232 0x6a60d389d31ace))) (q (q (w 0x1c2c0ea8b590de9 0x6a46c183b51ace 0x12ec208838f03be 0x313423e847f1a22) (w 0x223c22e8a13085a 0x5b43e641a981ea 0xd442ca8b5f0dd2 0x387c4e986a9069a)) (q (w 0x10b46c14549944e 0x76a335c0cb01a2 0x69403282d506e2 0x34406585490cd6) (w 0x11745098c4d0352 0xc4a2a4c0f5111e 0x12ec208838f03be 0xc4e23e847f1a22)))) (q (q (q (w 0x1174509842d189a 0x2bd2335c0f5111e 0x2e846bb882f86a2 0x17ec43b82930fd6) (w 0x2d9c1fb84b5097a 0x143c28483b113c6 0x1174509842d189a 0x34406380f5111e)) (q (w 0x1f9433587850196 0x360a489c0c50a92 0x1174509842d189a 0x32c06880f5111e) (w 0x3142a487e50cd6 0x21fc3f549139226 0xb545b3837110ee 0x244c697804b0bee))) (q (q (w 0x1f9433580c70f0a 0x284c447842d0a92 0x11740628c4d01ea 0xc3437840c58a1e) (w 0x77412681b48cd7 0x10b4379487783b2 0x12ec2668cd90e56 0x117423e847f0822)) (q (w 0x126c02581d890ff 0xc4a489c0f300ca 0x223c22e8a13085a 0x3bc615431381ea) (w 0x289e1bd80f313e3 0x19f251fc411092e 0x7725a4c66f0c72 0x8c5afc0290502))))) (q (q (q (q (w 0x2e3e31f865c96d3 0x11f423f8b69147d 0x6d2614c88f08ba 0x35a40c081db040e) (w 0x1b542a58c7590ee 0x336635386af0db6 0xa9c61480d1021e 0x3cc07780f5018a)) (q (w 0x117424b837b111e 0x34161bc8c2a9853 0x10445b48d0981de 0x11f4062847f10c6) (w 0x112c2f34d2588ba 0x164c2ca87030e46 0x10b403389590726 0x1044692849b022a))) (q (q (w 0x11f423f84bb06f2 0x349661480c508ba 0x3cc06880cb19b1 0x349408782a701ea) (w 0x4846334cd9818a 0x114c2268c7b0d42 0x18a433984ff09fa 0x1b3c36f8c7498cf)) (q (w 0x2eb439b873b0a6a 0xa9c633883d09ae 0xa6c1f983ed099e 0x43c66c878b07ce) (w 0x31407580f501e6 0x349406880c71852 0x1acc6b48912821f 0x244a1f6c6d70b36)))) (q (q (q (w 0x1bac36980070302 0x14f433f43f38416 0x2e8c1b881d90c86 0xdd2367c6d51ad2) (w 0x6042fd82310cf2 0x76c0ee83070a76 0x1abc6c186d50d9e 0xa0443d4307885a)) (q (w 0x126c21683070762 0xc1e1f983ed0e22 0x6946c146cf8226 0x1b5e1a981f105aa) (w 0x135c43dc3e913d9 0x32c67586ce98eb 0xfcc63a845d01a2 0xfb43a0849b085a))) (q (q (w 0x117406880cb19d6 0x10b467586d687e7 0x21ea367c45d0936 0xfcc36784d707ea) (w 0x1d04614849b085a 0x32c0878ceb07da 0xa9c0628d2501a2 0x1044615410f88ba)) (q (w 0x1b5e07980ef0d9f 0x2b0c04689690029 0x21ee08c87651866 0x4fc08e807f1651) (w 0x1374273887b0272 0x21ee08c876508b2 0x2340a6812d0141 0x2b0e3b28c331586))))))) (q (q (q (q (q (q (w 0x1fc113865102bd 0x4e409f8191023e 0x21ec561815f858a 0x1b5c00e876508b2) (w 0x1e8c3ec87eb0682 0x1f5c14d80eb0fc2 0x1b5e08c878501ea 0x96c43dc9911205)) (q (w 0x131c528888d085e 0x3145bc86d70c76 0x11fc20887e50fb2 0x223c22e849708fa) (w 0x31bc39f46d7821e 0x71408e8c33066e 0x13a45d6814f0392 0x1b5c3f6836719ce))) (q (q (w 0x3143f087a30f0a 0x3d43eb829b01d6 0x1b5e08c810f111e 0x30aa594c0231855) (w 0x11fc20887d9018a 0x3cc077845d08fa 0x1e8c0af4bad821e 0x29fa0afc1190536)) (q (w 0x2b0c0af833706c6 0x2eb400e876508b2 0x1e8c07580f50fae 0x1b5c26780c50fc2) (w 0x2562561c119021e 0x126c08a842d0046 0x2eb45618784975b 0x1f6406286d70976)))) (q (q (q (w 0x11f423f84110fca 0x2eb236bc10f08ba 0x11fc208888f0976 0x222561c45d08fa) (w 0x4fc0ca819102be 0x26043f58341058a 0xfa4204841309ae 0x57e267829b07ca)) (q (w 0x1b12614c10d0dad 0x14ac2978303038a 0x14342be82990abe 0xdfc3f185fb0c46) (w 0x256437f83b1097a 0x11741c98c2b13da 0x1f843d187e50fb2 0x1f5c1c4842d0756))) (q (q (w 0x186c64343038232 0x13443f187ed0a1a 0x30ac4ac803f0762 0xeac3f087e50fb2) (w 0xa9c18182c9085a 0x6545d287ea8607 0x57c26b8c311302 0x57e20983e90c52)) (q (w 0x89c3288a070e7d 0x1d940e28243032a 0x15f42af852b0a5e 0xfc3f186230a1a) (w 0x1cdc3a086a713c6 0x133c3d187d902be 0xe2424d842d0756 0xb520afc1190812))))) (q (q (q (q (w 0xd4c1bfcd810a7a 0x1a9c6c1873709ae 0x186c3f64651885a 0x14342be8bd506a6) (w 0xec402587e305aa 0x57c3eb8651007e 0x1f843ec830307d2 0x117424d83ab111e)) (q (w 0x34406380c508f2 0x30a436b87850196 0x16843b2415f821e 0x133432a84d70ce6) (w 0x1bcc37b872b0e76 0x133c3f287d90c52 0xc0e25a849b085a 0x25c00a8451088d))) (q (q (w 0x179c39f82270b86 0x48408e811f0112 0x6540c88139027e 0x10543f58341169e) (w 0xc0c20484c9081a 0x1e8c314815f08f6 0x1e1406380c50fc2 0xeac44784cf0dae)) (q (w 0x43c22e8c290936 0x14f44bc40c58232 0x2de45d186f11afe 0x236c402410f87ea) (w 0xcb456d897a82bf 0xc0e0b882b3051e 0x43c181815f0fdd 0x360c28485fb0516)))) (q (q (q (w 0x13341f783f50972 0xaca087c37b0d5e 0xc0e6ba81710cb2 0xc0c3fe894d133d) (w 0x3d4075810f098e 0x11f423f841101e6 0x125c1bd886d0e66 0x43e44780ef08ba)) (q (w 0xbb4311861f10e5 0x164c2cc89e68cb3 0x223c0878a3e8d8b 0x43e22e847d08fe) (w 0x1fbc4018ac51009 0x11fc5b4810e8daf 0x223c180810d08ba 0x1332087c629018a))) (q (q (w 0x1ff443f486d87ea 0x267e22e847f06f2 0xde46ba859310fd 0x267e4cf845d08fe) (w 0x218c3fe8d091759 0x218c4f84a0786f2 0x11f423f841106f2 0xa442fd49f188ba)) (q (w 0x2b0c59485990b2e 0x27c650389f1022a 0xde425d8863133e 0x117423e847f0822) (w 0x116403986f8933f 0x274611875b039a 0x1a5c0a9826b00ae 0xd9c46c86090546)))))) (q (q (q (q (q (w 0x134c402815f0c3e 0x3ac23083f7084a 0x45237cc7fd099e 0x1fbc37c849b052e) (w 0xe2425d83030352 0x11f423f841106f2 0x43c180899f08ba 0x27c20d4c629018a)) (q (w 0x10441bc84bb10c6 0xa5e22e847d08fe 0x1ff42308c0d0dad 0x3140d482968607) (w 0x134436b41a9821e 0xfdc140859a852f 0xa5c3fe87f10b37 0x2d9c28485b2852f))) (q (q (w 0x43424d842d052e 0x34c3f880cb08ba 0x1abc37842978a92 0x14642fd89130b67) (w 0x2f7c23d8b450a22 0x166c22e84b5097a 0x1f44086849b085a 0x32c22e8549052e)) (q (w 0xa5e06987fd0fe2 0xc1c032854b0769 0xa5c1f687110dae 0x43424d842d0fe2) (w 0xc1e22e80d30196 0x7c416a81a50769 0x10b407a871106a6 0x31d20f8c45d1426)))) (q (q (q (w 0x7c43a087fd0fe2 0xfb41838a13085a 0x32c06987f1052e 0x86c1fb41f188ba) (w 0xc1e26884d30c76 0xa5c069810d07e5 0xfce0d480c5021e 0xfcc509842d18e9)) (q (w 0x1d043fe81f1060e 0x1fc4087829707da 0x6a406580c501a6 0x2d7c23f410f88ba) (w 0x43c033845d01a2 0xcb40bb82b2821f 0x1a0c25c82208353 0x26220f8c1ef0d02))) (q (q (w 0x2b1446d87eb0516 0x7c635781f08443 0x34c1c781a908c2 0xa5e07980ef0822) (w 0x273a1f6c411144d 0xa44e082b306de 0x8843f6829707da 0x11fc3f287d90602)) (q (w 0x125c3ea80d308fa 0x3d43eb80eb08ba 0x43c31480c5111e 0x454022806887db) (w 0xfce35e84610936 0x126c3f680eb0441 0xfcc1fb842d09a6 0x1f641c783130fae))))) (q (q (q (q (w 0x11f423f84110fca 0xc041f684bb08ba 0x3143ea80d30c52 0xcbc2664549821e) (w 0x118439580290566 0x1fb426983f70de6 0x3ac07a87d70442 0x1f6418085491586)) (q (w 0x11f423f84110fca 0x34c1f684bb08ba 0x18a4062810f0faa 0x175c1b489da818b) (w 0x10bc2c842218c36 0x54c696869687db 0xed429c85fa8a93 0x152e1f784b91afe))) (q (q (w 0x2e3a2cdcbb90ab9 0xa0457b46bd8652 0x7c635981f08de3 0x1be61d681a31205) (w 0x3092489ccfd0dd1 0x157a4c4c6fd151e 0x2e44175499f8392 0x7724edc5fd0c72)) (q (w 0x245a00fc01f004a 0x27c632387890d36 0x281e2cc85970bf5 0x289e0b5832d0565) (w 0x1a04217864107ed 0x10bc3974a3f8d06 0x2a3e34086830c82 0x18256dc5cd0d05)))) (q (q (q (w 0x10bc3894b5f811a 0x17cc4e7867d0cd6 0xc143404b6996ee 0x2b1443446438c86) (w 0xb842fd4b91901e 0x21b61f5886c85c3 0x1ba25d1c61f05e1 0x1c5a13ec27d04ee)) (q (w 0x155a5d2c4c9098e 0xf9467145578656 0x11f4367847e9773 0xf945dc88568d9f) (w 0x12e4185864490af 0x1acc39988568617 0x215e19281e48973 0x1f1a606c6491655))) (q (q (w 0x33fa3e3c72f082a 0x30a62988c238066 0x1f1e45284b50f8d 0x30ce0b2816305d1) (w 0x2ca637c5b915d9 0x12d42664c7581ee 0x69c2a24c7b96e6 0x19d42e282e0990f)) (q (w 0xe4c38286d485c3 0x186c2eb8c428ceb 0x2c1607b8b048dab 0x89a66cc5b9032d) (w 0x4643b142278232 0x269e08c89a68ec7 0xcea4b9c11912e5 0x46419b433b8232)))))))) (q (q (q (q (q (q (q (w 0x254608c8950866f 0x246a4ecc11913b1 0x4641af491b8232 0x255608c895486bf) (w 0x2a22554c1191551 0x4640074a898232 0x5608c8014801f 0x2cba00cc1190031)) (q (w 0x4645f64b2f8232 0x2fae08c8bea97db 0x28325cec1191739 0x4646164a0d8232) (w 0x338e08c8d22985b 0x306a59fc119167d 0x46462f4c1b8232 0x33ae08c8d1e98bf))) (q (q (w 0x361a5d7c119175d 0x4644be4cfd8232 0x33fe08c8d9892fb 0x26a2684c1191b7d) (w 0xb2c2fd41198232 0x26a611981808597 0xb9a68fc00f0eb5 0x10b46ab4d238206)) (q (w 0x358e1a886ec9a4b 0x1982087c1d1021d 0x2c4251dcad51476 0x76a14cc9810532) (w 0x10c42c84b118082 0xd5c6ab45918852 0x35a66d885be86af 0x35d600780190ead)))) (q (q (q (w 0x3c6c3c0190e8d 0x3666229844d19d6 0x3696229844d1655 0x3c00c80150eb1) (w 0xe2c4f183f69b7f 0x11f423d8b4d0196 0xf626e3c45d180a 0x10c44654dcd8b0a)) (q (w 0x2d341c58d57085a 0x6ba6f0c45d08f6 0x1abc2d986e1041a 0x142446585410762) (w 0x11f26f5c5090bf6 0x37ee4028df381a6 0x34ba51dc5a51475 0x10a459c4d2f851a))) (q (q (w 0x2ce62d28bdf1aae 0x347a6ffcd2f1a35 0xb0a68fc019002a 0x1ec2701c16502c2) (w 0x1ec61638a75064a 0x18342d18bdd0589 0x1ec253ac52f0a66 0xfa426b47b18316)) (q (w 0x6439f4bdd87ca 0xda41134e09801e 0x385620c86689c27 0x1fea70bc0d30fdd) (w 0x32c4f14dc79b8e 0x37fa70cc45d0ff6 0x1ec01e4dff88ba 0x388628c817e9c3f))))) (q (q (q (q (w 0x388e3f7849f1031 0x86c330836f115d 0x20643d8880e915f 0x11ec20988ae8f63) (w 0x162c61348af88ba 0x17cc1564c278316 0x38ae17980c49c4b 0x1ec2716c3e71aad)) (q (w 0x2bd46c147b19476 0x28ee1b782d50096 0x17b2417c82f0dd1 0xa4c417827f0b52) (w 0x1c9c2fd86a90896 0x7d64f1850903ea 0x366403b889910e2 0x284c1d580f50712))) (q (q (w 0x306401380cb0efa 0x1c52417c45d08f6 0xd44288853b0dde 0x2bc5828d670bf6) (w 0x144607a88ae815f 0x12f440a8d771475 0x2ce41c947159aae 0x126c2308707115f)) (q (w 0x9c1f38e2d085a 0x2bd660c845d08f6 0x1694407818b1439 0x2f7c40a85a3064a) (w 0xe2460c80c715ea 0x2876062845d08f6 0x3e435186ff115d 0x9c216849b015a)))) (q (q (q (w 0x22be60c845d08f6 0x3d424d80af1475 0x12f45ef88151aee 0xf9c50e88af1aae) (w 0x306422e847b004e 0x183429740af968a 0x162c1928a1d858a 0x203c33087d70316)) (q (w 0x2bc1c584130a22 0xe2460c80c7021e 0xf72057c45d08f6 0x162c6cc8a3b80ee) (w 0x35de2bf8cd695eb 0x20bc4338af50ef9 0xf9c71684b3097a 0x10b41d5847b0712))) (q (q (w 0x206408787eb1426 0x1942417c45d015e 0x14bc28688710762 0xe2c433818b0b16) (w 0x284c07a882f07d2 0x2bc3f588190196 0x306423d8389004e 0x2be1f3810f08ba)) (q (w 0x20be00780151b0d 0x14cc29f857f1021 0x355c407842d0862 0x17bc15681690a32) (w 0x168c32f88150be6 0x1f5c3f78e23065e 0x11ec1c483e7021e 0x1c5257ac45d015e)))))) (q (q (q (q (q (w 0x22bc0658a1301ea 0x117423e847b004e 0x388a38ac3e715ea 0x11ec38a84130a22) (w 0xdd2288c45d015e 0x1c561568db50456 0x22be193832d0dd9 0x144457ac0d31005)) (q (w 0x2be22e80af08fa 0xe4c6f088db10e5 0x3ac2308cf50e0e 0x2d346ab842d0936) (w 0x306422e847b004e 0x14460578e2b0536 0x60c68485c30bcd 0x18e430f8325058e))) (q (q (w 0x86c70188690cc2 0x14441c5840b0826 0x31c26780c512ba 0x38ac22e847b1832) (w 0x258c32f4511815e 0xa6c60c80c71c56 0x14460578511097a 0x2d341c585911aad)) (q (w 0x30aa2c8c45d08f6 0x355c216849b01e6 0x11ec0138b4d0196 0x258e2c88c1908ba) (w 0x3864615c74117b9 0x30aa6c3c3ab1a32 0x1fe46c3849b08c2 0x16444b18413093e)))) (q (q (q (w 0x11ec0138b4d015e 0x3142888c1908ba 0xfa45a68b388b23 0x38645bd49638b22) (w 0x1fe422e83ab1a32 0x126c2308b7a9857 0xfa406989631856 0x2bc062859107de)) (q (w 0x117423d8027169a 0x197a288c5111832 0x19d40bf45919c4a 0x1d1c19b888a8ceb) (w 0xba408180fd036e 0x187c1b388db1866 0x2d363ce89638536 0x1444442810f0fd6))) (q (q (w 0x200a057c0af1c56 0x117428880af1be6 0x3d422e81f4815f 0x14464ee8a3083eb) (w 0x1e546c1861b0096 0x1a6c48b81f51463 0x3d42168d57097a 0x2bc32389f11426)) (q (w 0x11f40658c0507ce 0x2dee22e847b0716 0xfc44c80750ea1 0x4740fa8d8310e6) (w 0x12cc25e8da50272 0xd041d5842d1aae 0x2dec40d879f1426 0x30141f380c5015e))))) (q (q (q (q (w 0xe2423e80cb018e 0x7d622e847b0716 0xd0450ec58b1439 0x17fc6214b7b8316) (w 0x62c2f3852f0b86 0x1a6c48b87930b16 0x133c6ab840b0826 0x191c22e847b0712)) (q (w 0x278c5184c05815e 0x117450989ed1857 0xfa434d891701ea 0x2bc4f88c050c8e) (w 0x11f4065802707ce 0x1e7a4f6c45d08f6 0x284a5bdc86916f6 0x27c44f68c05885a))) (q (q (w 0x11ec063838916f6 0x2bc22e81f508fa 0x1a6c50641f5818a 0xb0c4df879f02c2) (w 0x38ac23e80c7123e 0x133c22e81f50536 0x6e410041f5815e 0x283606987f893db)) (q (w 0x133c5bdc69b09fd 0x2bc22e81f51bf6 0x7d603f85be815f 0x361e09f866f00fa) (w 0x35b630d83691ad9 0x378600b800d0ead 0x47411380830ead 0x378409f8139023e)))) (q (q (q (w 0x1a4e2e186929bc3 0x37ee2f382790ba5 0xba2468c33b11a1 0x16fc1af83fb037a) (w 0x19bc5df81830316 0xd044bb897f1756 0x25de323861f0536 0x355c216810d0aa1)) (q (w 0x2bc26484b507ce 0x1d5c0428d749c47 0x38be2c585329c5b 0x179c40785a30316) (w 0x10c421483e71672 0x388c23f83891426 0x12d422e8d57085a 0x2bc26480c507ce))) (q (q (w 0x278c6fd87c69673 0x135c39d87410e3a 0x12d4397840d082a 0x104423f80d10196) (w 0x206450a842d0e5e 0x2bc25a845d1672 0x37ee4f88b3987ce 0x34406589e30ba5)) (q (w 0x1f1c23f871d04a2 0x104439d87410bce 0x10b439784d7081a 0xd043378a150b46) (w 0x195405784b508ba 0x32c61542518c8e 0x10443a0847f01a2 0x1a6c216872f09ae))))))) (q (q (q (q (q (q (w 0x12d422e8a1501ea 0x9443238655015e 0x94659c83e71bf6 0x35da291c5a50a45) (w 0x10b42a8471d8316 0xcdc44583771aae 0xba407580fd036e 0xd9c46d81031866)) (q (w 0x314264861f096a 0x2ce614d8e2b015e 0x10b4615c0eb0aa1 0x2ce43c58d5711b6) (w 0x1324715829b096a 0x258a59cc251015e 0x2a2447a496392ee 0x258c3ce87830d36))) (q (q (w 0x94459c80c51c56 0x12d42648d5684a3 0x258e50a842d015e 0x14044bbc4590ecd) (w 0x133c4b188030d36 0x27a544c2510fe2 0x4fc0a0833b0506 0x27a59cc07b026e)) (q (w 0x1a6c4684dfb8126 0x2bc25a8d5691a3 0x1c467e8b269c47 0x474090808d0eb6) (w 0xd9c3b3814f02a6 0x229424d827301d6 0x133c22e8e23085a 0x1fbc08787d50fe2)))) (q (q (q (w 0x2bc3c384c91512 0x94454486d704a2 0x2c141878c7484a3 0xac423f80290d52) (w 0x1174697828d1bfe 0x3d4561430f8d96 0xdcc3e343138626 0x1b2e43f80290566)) (q (w 0x2a263d5833b1bc1 0x4e403e811f044d 0x11fa593c33b027e 0x135c20887411a36) (w 0x1cb263ac4b51aae 0x31d45dc8733061e 0xc3e22e8d2f096a 0x8cc63ac6cd02fd))) (q (q (w 0xa432e86a30a32 0x32c415782b30be6 0x43c06980f301de 0x10b419785511a37) (w 0x132412884b51aae 0x37861288c53015e 0x1b6435681b304b9 0x14fc1b9836f065a)) (q (w 0x10cc218872b051e 0xac43b682b3085a 0xa4000872f099a 0x314c23f887f0822) (w 0x43c22e8de101a6 0x6ce12880af096a 0x10ce3f58ac50fad 0xf9c0578de1061d))))) (q (q (q (q (w 0x6ce12881b30592 0x89a128c18b1755 0x26b4187c36306ba 0x232c0cf886905ce) (w 0x3ac67a88730a8a 0x1f4c21684310936 0x142468a46d98536 0x38ac36c8d5c8e57)) (q (w 0x1fb425a845d100a 0x2bc3cf84c9021e 0x29023b6c1b31036 0x20f422e8e231a36) (w 0x6cc19780af0992 0x6cc41e89630eda 0x1cbc208847e8edb 0x247c36c80c710ff))) (q (q (w 0x1fb405784b508ba 0x1db4442883d021e 0x206c3cf8e2b0366 0x1db436546d98366) (w 0x11fc0d980af107a 0x1b64402845d01a6 0x62c6c346cb8366 0xd0416082c70c12)) (q (w 0x1d4401f86a68db3 0x20f426b811d0e6e 0x1dfc09f813900f6 0x34c3cf88050682) (w 0xc4c06380d10196 0x12d40878a15085a 0x1db4442883d015e 0x2062057c6cb0366)))) (q (q (q (w 0xc2c2fd41b3969a 0xabc5cf86b30a2a 0x2eaa185c47f0562 0x25c03046cb8306) (w 0x2343b3476d8372 0x6400a801a92c7 0x8fc3384a15801e 0x6cc56289f09483)) (q (w 0x19543d841b3818a 0x306406380c511d6 0x3ac22e847b0712 0x6ce0d980af111e) (w 0x17ac2d682791595 0xfdc213842f0bce 0x1241bd80d108c2 0x109e447845d092e))) (q (q (w 0x1c441fb8d3107d9 0x1241c78461129a 0x117424b837b111e 0xfb4613880e87db) (w 0x314213847f0712 0x223c07588eb08ba 0x254c20c83dc8f63 0x62c2c5806f0a66)) (q (w 0x36406f880f0eae 0xeac062878907da 0x11fc1c48655092e 0x1ec4475845d018e) (w 0x1324263888f01d6 0x254e4f888188f63 0x223c07587b111d6 0x86a0d9c0af0366)))))) (q (q (q (q (q (w 0x1e842a08d650bde 0x1fec2e1801d075a 0x6f40df86970eb6 0x13a446c8367033e) (w 0x57c24b86090546 0x3ac07980ef0dae 0x1fc43f7861f111e 0x314057845d0366)) (q (w 0x6ce22c8a3a82bf 0xfb4407858b0ed2 0x131c213847f0712 0xeac06282cd0992) (w 0x38ac4a9845d092e 0x744b1875a8f63 0x109c23f83ed0d9e 0x1e1c0a9814f023a))) (q (q (w 0xd9c16684c9098e 0xbf407786d709d2 0x125c1bd80490f62 0x11740af888f01d6) (w 0x2bc6e480af0c52 0xb36151875a82bf 0x1b3a1f6c32f1a35 0xac418584278052)) (q (w 0xab2185c47f08fa 0x7ea3d8c32d02ee 0x314c1f648eb809e 0x258e069815e92a7) (w 0x1a6c28084590ed1 0x223c4a9881909d2 0x7ac0f483dc93e3 0xa2c6cc88db19ce)))) (q (q (q (w 0x11fc1c48c530616 0x13a41b3814f0242 0x2b1422e83ab0f3a 0x254c02480eb018a) (w 0x223c077845d092e 0x2bc0af896313e2 0x38220afc0af1b92 0x546ba48db802a)) (q (w 0xa41968d9c92a7 0x27c604980a092c7 0x4cc19b845900ee 0x2574128877f0267) (w 0x131c4a6838f10d2 0x43423f847d0822 0x21cc07987d30f3e 0x2014715829b19ea))) (q (q (w 0x206c08787ed01d6 0x20f4447845d1b92 0x33fa565c15f015e 0x5a40c187cd0b46) (w 0xd0412882bf10d2 0xa6c67a88730fa6 0x38ac56588850f3e 0x206c08787ed100a)) (q (w 0x223c075815f1b92 0x17242f54acb815e 0x6a43768b630896 0x118436786af0e4e) (w 0xa3c6f9847f0822 0x3bc1f680d30616 0x2b2c41e888f01e6 0x11740af8497075a))))) (q (q (q (q (w 0x28ec3bf4b4d815e 0xe241c788690b16 0x1cbc2598da5169a 0x1fb423f84110756) (w 0x125c1d680d3021e 0x11746f9883d07da 0x2bc0af888f1596 0x360c21285e09477)) (q (w 0x21a42ae8363071e 0x34640df858505e2 0xa2c51d88730c46 0x34c1f6847f0616) (w 0x3bc24b83ab1596 0x206c44780eb01e6 0x1fb4057845d1b92 0x2be0af883d021e))) (q (q (w 0x89a0afc29b19e9 0x20ca185c33b14d2 0x161467a83ed8c1a 0x29a612981b09477) (w 0x23e2565cd67160a 0x1b640c180890c12 0x222c163813f0582 0x1b662c288328113)) (q (w 0x118418348f98eb2 0x309e02a814e969b 0x43c1894cff82a2 0x348e0de8d229a37) (w 0x24826bac323044d 0x1c3c1da4d87861e 0x1b860d886e11b3b 0xb5429e82570096)))) (q (q (q (w 0x134c22e849b1b02 0x378608780af06a6 0x10bc29e82570dc1 0x43c1a9868313a2) (w 0x223c22e84970092 0xe3c1f946e1815e 0x37fe087845d08f2 0x382606580d10d65)) (q (w 0x30645d6cdff1759 0x126c1bd830709a2 0x2bc31d821b08ba 0x25645a282989c47) (w 0x388c06580d108f2 0xdec18384d309a2 0x18ec10d845d0936 0xa0c53e4299815e))) (q (q (w 0x1da419b80770126 0xfc08580bd0272 0x124414c847f1c12 0x126c1bd8307018a) (w 0x2bc3c487ab08ba 0x23e61c388f8968b 0x23e236cc6d90f29 0x32c06889e3156a)) (q (w 0x38c61d5837b08ba 0x38c414cc29908fd 0x126c1bd8307018a 0x40c07e80af08ba) (w 0x2d165a28e2b168a 0x18a4719c5a10ed1 0x2bc32a84cf0ce6 0x4e454a83369c6b))))))))) (q (q (q (q (q (q (q (q (w 0x38c43ca87c1023a 0x133c704803f0762 0x57c057837b060e 0x126c14c80c51c56) (w 0xa6671a8b4508ba 0x26c22685d9088d 0xfc4088a891c5a 0xdec22e8e0913c6)) (q (w 0x2d1606880cb0756 0xe2c407818b1439 0x2cec1da4a1d8712 0x9b40a94e31807e) (w 0x42c04d844d088e 0x10347188a891c5a 0xfdc50e847b0f7e 0x48408e8b450e22))) (q (q (w 0x1e241a08139027e 0x1344267845d0922 0x2bc1d5837b09a6 0x10446ff83f69513) (w 0x2a2460c847f1586 0x126c1bd84d309a2 0x2a2640c845d015e 0x57c438891f0f29)) (q (w 0x278c01f88f901fa 0x2ad4065845d1c12 0x219c48f8792968b 0x21c407e8a3a9c5b) (w 0xed448f803f0e8e 0x2d9c28385090db2 0x3445a2871107ee 0x134422e8ab51c5a)))) (q (q (q (w 0xeac1bd80af09a6 0xfda36cc95d1c56 0x11fc60c8411175a 0x126c1bd84d309a2) (w 0x31251dc45d015e 0xa645448a3b0db2 0xa66062845d0936 0x141c2868d151021)) (q (w 0x203c0c5858b0a5e 0x382423f8389071e 0x11741838b4d0dc6 0xf9c24a80af021e) (w 0x8ac3e346d981e6 0x1b8e1f38c7b02fa 0xb142f3828b05c1 0x1034371880f0316))) (q (q (w 0x1b3450e847b082a 0x1a8c357873307ee 0x1e240688e090682 0x1cba170c81907ce) (w 0x21fc60c46e38822 0x3bc07986d905c2 0x314087845d07ce 0xa6405784d309a2)) (q (w 0x2d34633878a85c3 0xa6405784cf01a2 0xb1c08f88ec90ff 0x1e4c54a83370272) (w 0x2d341c7895d1c06 0x117443f847f06f2 0xa6407580af099e 0xb8606282e11c56))))) (q (q (q (q (w 0x306423f83790dc5 0x117414c82e1021a 0xa6605784d309a2 0xa64170c0f51bc1) (w 0x1174711847e8533 0xe3c2d0877290ff 0x19742d18e2e91db 0x23b40c58251064a)) (q (w 0x18ec43f86d908c2 0x133c33986290caa 0x306420883f70712 0x11fc1bc84d309a2) (w 0x1cbc057845d018e 0x134c2688c190822 0x1174063847f06f2 0x11fc1bc8d1b015e))) (q (q (w 0x31422e8299018e 0x1b662e6867e8533 0x1f04438895504a1 0x6bc519487f90be) (w 0x118233bc3550cee 0x86c26383f701a2 0x11ec24b837b0c76 0x2bc447845d08fe)) (q (w 0x117424b8a51085e 0x103459d48ed815e 0x13346c18a1d882a 0x1c44399854b1772) (w 0x11740688e090b66 0x125c0248b7906f6 0x117423f80ad08f6 0xa6447680af111e)))) (q (q (q (w 0x2b423c8ba09477 0x17ec0588b689513 0x30642638dd10a72 0x86c1aa842f1512) (w 0x2de431d888d14a2 0x117424b804906f6 0x222058c0af111e 0x19dc25f45398682)) (q (w 0xa64086888e897f 0x2a260c58cd68cef 0x360c698842f1779 0x37fc1c7871103e2) (w 0x20442c28a89101e 0x117424b804906f6 0x30642088389111e 0x30b449041f1815e))) (q (q (w 0x217c43887c110fe 0x1904510487f82be 0x21fc544c3ad0e5e 0x276c208837b071e) (w 0x152c266487f8536 0x1acc2d987110e66 0x125c024837b16f2 0xd043c44b4588ba)) (q (w 0x62c2c5852f14e2 0x31443f880f1032 0xe24075845d092e 0x30642088b45071e) (w 0xa6444780b10cee 0x7c243fca3b015e 0x31443f8e2b1512 0x2c422e849706f6)))))) (q (q (q (q (q (w 0x19dc60c84110532 0x223c0778a3b015e 0x31614c86e10532 0x170c2fd866b1549) (w 0xeac419855d0a0e 0x386424d81bf0b0a 0x86c1838b4d0e26 0x1fbc3f8845d0c76)) (q (w 0x34406584d309a2 0x2a4120819c83e3 0x11646ca81ff165a 0x188c0df858500ee) (w 0x9cc2e18ab10ece 0x105420687c70bce 0x11ec4e181f10e5e 0x1f543f8845d08fe))) (q (q (w 0x134c26887ef021e 0x36520f8c0c5015e 0xa663118d19147a 0x18a432a85a10ecd) (w 0x31405784cf0ce6 0x6ce0d98766860f 0xeac1c48dc70b0a 0x104c55885e68b43)) (q (w 0x1fe44ac8d190816 0x134c3f883ab0b42 0x31408787d509a2 0x372c55845a1815e) (w 0x104c3fc85e70b86 0x126c181838b0816 0x117401384790b42 0x1fbc08787d50fe2)))) (q (q (q (w 0xc1c0f880af09a2 0x1b8c60c4303818a 0x134c0f883070606 0x3143f880af09a2) (w 0x152c50e894c83e3 0x1c443998bb91b06 0x2b40688e090b66 0x1fc423f847b11da)) (q (w 0x125c0248b79018a 0x2bc0f8888f08ba 0x1fe42c581b2815b 0xe241d58b45071e) (w 0x3bc3ea845d092e 0x12fc1fb41b38822 0xc0e35386db1b06 0x6fc2c283ed05e1))) (q (q (w 0xc0c1d687fb0c46 0x3ac1c58a3f0696 0x1b2408b8e090756 0x11f402480270d52) (w 0x125c05887f10366 0x43c05687d50fde 0x223c06280ef08ba 0x45e05781f116f2)) (q (w 0x360c20584131675 0x1c1c08b84b90726 0x6cc23e80271c12 0x12405680b101de) (w 0x11740f8888f092e 0x43c06287f1015e 0x9c17086e0804f 0x2b611982ac804f))))) (q (q (q (q (w 0x7bc33f85e306e9 0x18ec197865d1326 0x3166f880268163 0x45e187899d044d) (w 0x9a0d9cb4b06e9 0x18ec10d87130162 0xde405784d109a6 0xa471041f1818a)) (q (w 0xcbc32e82b30466 0xb862e685e88437 0x2bc26984d10dc5 0x7c60f880c506f2) (w 0x156c51e836318c9 0x7c46f943039066 0x2e920f8c02708ba 0x11ec06680d50d52))) (q (q (w 0x1b4410d430788fe 0xc1c31d8479174a 0x125c0248a51085e 0x364210dc45d18a6) (w 0x349c32180cd01aa 0x96c10d8a6108fa 0x223c24b8a510092 0x117431d888d18a6)) (q (w 0x7c401380af021e 0xa41b782b28437 0x117414b80ef0d9e 0x2a3c024847906f2) (w 0x117424b841106f2 0x314013821b111e 0x37ca057c0af03e2 0x9e01380af08ba)))) (q (q (q (w 0xac4157823102fd 0x16542cc8ca0815f 0x57c43540c5804e 0x6bc39e854101fa) (w 0x1bac2d986df003a 0x165c2ca820f0422 0x204c3fe87e5105a 0x1e5c06f8ab483e3)) (q (w 0x21aa107c0ab0e7a 0xeac1d888611a32 0x3cc0be849b16b2 0x1bac0f886d30002) (w 0x83c40987e50416 0x17ec33f834b1a46 0x165c2ca859908ba 0x204c715810f0fca))) (q (q (w 0x31601387fd018a 0x67c0df854110d5 0x33c40f8c5970b2a 0x21f430f810f0fca) (w 0x204c715829b018a 0x1c7a105c0270ffa 0x179c22584d70e36 0xfd41f583f10b26)) (q (w 0x372401380c50b2a 0x1ccc43640c58416 0x20b408a802307e6 0x14fc311886a8047) (w 0x8c075849505e2 0x2b1443e867f0696 0x37cc0f8828b0b2a 0x279c43c80d308fe))))))) (q (q (q (q (q (q (w 0x11742fd828d1026 0x31408787e50b2e 0x8e01385930b32 0x19f40758ce710f9) (w 0x204c0f88023111e 0x11742fd828b051a 0x1f942cb85950b32 0x8e062810f004e)) (q (w 0x5843d389af0f95 0xcdc1878c00804f 0xa6c30c82c1137e 0x40c07e8836818b) (w 0x23dc1878888821f 0x2a5419b82c70306 0x31655a80c5021e 0x2332105ca3d0ab5))) (q (q (w 0x142c01e420f8d3a 0xcdc11a403d8a66 0xcda108c2671112 0x84447b89bf1b0e) (w 0x9c55a80c5021e 0x3f400d40278536 0x9e0118026818b 0xd8c18783370d95)) (q (w 0x20dc0de810f05ce 0x1f2c01380d901be 0x8c3cd40278046 0x1e4a013c901004e) (w 0x16340fe42119492 0x8c48588008437 0x8c01388010c32 0x8d66968150804f)))) (q (q (q (w 0x200214bc1871399 0x8c01382f705e6 0xc1e027810a804f 0x8c2c28cdd10dd) (w 0x2a8410143eb86a6 0x196a101c1d104e6 0xcc42e68d850992 0x80c52c8c170652)) (q (w 0x280c31d83e70b4a 0x2962101c023102e 0x101410143ed864a 0x205c1a980f507d6) (w 0x20aa101c0270046 0x355a1f5c45108ae 0x1174509842d0fa2 0x29641f8c63d111e))) (q (q (w 0x263c57943f3864a 0xa143bd43f5844e 0x42c564805b03f6 0x7440c182c7016a) (w 0x2eda217c4910046 0x186c2c28d6d0bae 0xa40be44b98376 0x21bc2848c490a36)) (q (w 0xcc435686cd0972 0xfd41258a590652 0xfcc44581d1085e 0x16941f3881701d6) (w 0x220c01387cb09d2 0x3ac1f880230406 0x80c013881707ce 0x30146ab43f18046))))) (q (q (q (q (w 0x11641428a80885f 0xb1c06c877b097f 0x20da2a5c0230306 0x53c0a9811d012e) (w 0x222c2a583f506d2 0x220c3e584e907e6 0xf9c1f8802301ea 0x8c1018027102e)) (q (w 0x2eba101c0230f36 0x23414180a103ea 0x36441b84bf1502 0x1dec55084590112) (w 0x1f2c0e883411116 0x22601188810a1e 0x1cba0fac4e71055 0x106428043f18716))) (q (q (w 0x1a6c274883f0cd2 0x2243cd43f38c8e 0x280a044c2030046 0x220c101c6a11972) (w 0xc1c0fd454b8caa 0x34b4135826502a6 0x180c3048d6d0d2e 0xda40c58a1b0586)) (q (w 0x4bc67f883683f7 0x13a40fd80d901be 0x7ee3e5833706d2 0xc1e40b84910a96) (w 0x1b742ef85350361 0x8a448186e9084a 0x23ac0a945a187ea 0x1a5c2d0809704ca)))) (q (q (q (w 0xd440cf888309d2 0xb4c1a58353069a 0x182441b803f05a2 0xafc44580d90516) (w 0x1e6c18382c71996 0xf9c0e884c9098e 0x21940c587cb102e 0x298444140978046)) (q (w 0x1e6c24881fb064a 0xb1c063847c83f7 0x62c22e809703f6 0x205c07a802310ca) (w 0x25e04480270046 0x220a0fdc06b1661 0xafc47a828b1976 0xd4c26b43078682))) (q (q (w 0x205c183879a8b43 0x8c44088650316 0x16ce2dc8226860f 0x22404b80f5060d) (w 0x2260138023102e 0xfd204bc3410f35 0x10742e04307866e 0xf8a2efc52f0a5a)) (q (w 0x2f441fc84350752 0x19ae3e488108c87 0x360a33bc2650ab9 0x185463146c98096) (w 0x13f422c87748d97 0x21cc369ca03099e 0x37aa36fc81110e2 0x1b8622e80cb01a2)))))) (q (q (q (q (q (w 0x1bc03a80ab0ead 0xe241c783df0d52 0x1b8432d847f174a 0x17141d583b1075a) (w 0x206c4c5866b0c76 0xf9c0e88819101e 0x1a7c22e858d0dbe 0x2241078aad119a)) (q (w 0x169462440ab804e 0x134c2688d7a8cd7 0x3d41a98b9b111e 0x1e7419b824b0dc3) (w 0xb040b485c50cd6 0x14240638e030586 0x6ac13f8d848dd7 0x117452486270902))) (q (q (w 0x1e74099877c8903 0x332c16184810f9e 0x2e6c07a888f0c06 0xb52099c5c506a6) (w 0x4cc0b486e10356 0x171428480f506a6 0x1a7c48586030dd6 0x5a46244133919a)) (q (w 0x1b8603789ec8903 0xcdc06c80df0ea2 0x1f4c3018ccb0586 0x22142d2879f0902) (w 0x242c107858d0266 0x219a099c8cd0d3e 0x2ac0998869198e 0x2ab4466869f0dbe)))) (q (q (q (w 0x22401383e7041e 0xa740c182268157 0x223a099c2c1058e 0x117426484c7085e) (w 0xa140fd448181ea 0x4c6098815083f7 0x336a36fc11d02a1 0x14bc375c52d072e)) (q (w 0x163448585ff1996 0x6ac2a047078316 0x16ac6f3471b8b92 0x2ac38380888e3f) (w 0x1f4634f88cc8157 0x1d9a044c0890156 0x25dc27e40ab80ee 0x280c436c4cf105b))) (q (q (w 0x8c400820f100a 0x9c04487ef1006 0x8c04488010fa2 0x140422c877a8113) (w 0x8c32a86a110ff 0x18246b4866e9117 0x5a45b948eb858a 0x11fc20480c711d6)) (q (w 0x219422e879b0e5e 0x25c1f880231102 0x19cc1f3888b1102 0x223c26884d3099e) (w 0x2194013881701ea 0x222e04482f90046 0x23aa476c63b1331 0x47441b8189010a))))) (q (q (q (q (w 0x382409f8139007e 0xfdc23e894d818e 0x11ec432845d0716 0x1e6c4768881012e) (w 0x223c26984d11116 0x205c07a83e708ba 0x22417c8865004e 0x48441540978046)) (q (w 0x16945ef842e9117 0x120422e847b0716 0xbe4013881707ce 0x17a2240c0230112) (w 0x223a4cec5ed0856 0xbe440b80f50902 0x120601380230112 0x191c34d89170f35))) (q (q (w 0x220c24088811387 0xbe40118865012e 0x19cc2a540978112 0xf9c22e842f102e) (w 0x132401182f9102e 0x2a840ff442f898e 0x12060e8837504e6 0x205c07a842f111d)) (q (w 0x1202217c02305f2 0xb440cf828b1c16 0xe2453a448185aa 0x62c24049ed88f6) (w 0xfd42a544818b16 0x1dec0ff84bf0506 0x37c56482d5033e 0x74424082b901b2)))) (q (q (q (w 0x1e6c0c580f50f96 0x12fa240c58b05f2 0xcdc1fa82c5053e 0x1dec5508459143e) (w 0x220c06387cb03a2 0xd4c011845d08fa 0x1e6c0c5842f0902 0xfd601182f9102e)) (q (w 0x7fc09f82831135 0xe7c41b8ac90372 0xa7c4e6852f044e 0xd04162860d053a) (w 0x1f2c0e880c70f36 0x24a2217c58b0316 0x220c269872f0822 0x8c440834111ea))) (q (q (w 0x2204217879b096a 0x10bc6e48c190046 0x1a5a240c0231102 0xfd424044bf8bb6) (w 0xf9c17c8817012e 0x2260118089004e 0x9c3f78dc910da 0x114c41f40278112)) (q (w 0x25e2c6862e8113 0xcea1fac6130d3a 0xec42a2448184da 0x175430d8c428a97) (w 0x136c272882a8bb7 0x6ce1aa81b28e5f 0xcbc4d98a05004d 0x17bc59e486d804e)))))))) (q (q (q (q (q (w 0xaba44dc32f14b2 0x127e44d849f08f2 0xcbc44dc9b113cd 0x281601380d31367) (w 0x8c440886d10c9 0xb8613c82e09437 0x2d0a50ec0d3004d 0x297c1054a3b865e)) (q (w 0xf2a51fc1bf1066 0x29d61ef83e3086a 0x1572544c9011435 0xeb424e4a8f8b86) (w 0x333440c4ab589a6 0x22140138a8915e7 0x2a2650d869d10da 0x221454482f715e5))) (q (q (w 0x286c34e802710da 0xa3450682ae9513 0xcbc1538901101e 0x33344074a0d804e) (w 0x219c4348a0d05ee 0x286c34e80271512 0x286e33986a0941b 0x162c0c6839f0a65)) (q (w 0x168c598c10f1513 0xf72502c023140a 0x16404c8015072e 0x45a02cc8371592) (w 0x11042dd83cb0972 0xe7c54483dd13b2 0x74402c800900ea 0x4840a9858b0f96)))) (q (q (q (w 0x13a41b3814f023a 0x12e6229882a80b3 0x53c0908059089a 0x1a84502836709d2) (w 0x220450684910f36 0x261c40b40598046 0x9c011888100b2 0x28161c4847e80b3)) (q (w 0xa44994b3b8a5e 0x2ad41fb89e3167b 0x5a459d850d1022 0x131c15782b30522) (w 0x32f470b86ab0992 0x206a5a2c2a708ba 0xcbc5a24b4d913e 0x3e438a4b4587ce))) (q (q (w 0x33470b828d06a6 0x2d9e1f3832f054e 0x2cea5b4c32f1341 0x162422e850d03ca) (w 0x125429f41e5865e 0x171415785f71442 0x2da40f288111743 0x74431d8b4516ce)) (q (w 0x9c19785890a1e 0xcbc5578b4d03cb 0x16434e8a0d004e 0x22145578af2941b) (w 0x9c02c869d141a 0x28362ff852e80b3 0x223c169842d0d91 0x22a2364c45d0936))))) (q (q (q (q (w 0x6fc67a82e70d0e 0x28e651c83828d0f 0x73a343c5830d0d 0x67c16941cf84be) (w 0x3f4081874695e7 0x2d362bf8cde968b 0x2d9e26484c71205 0x11fa5d6c5890c69)) (q (w 0x168c4f345158a2a 0x28ec4328a89176f 0x3ac65e8817021e 0x2a2601180270c76) (w 0xbc25dcc5ff1675 0x6fc14c8bbd86c6 0x67c2a586a89803 0x12bc55a82f1174a))) (q (q (w 0x2ee4600886f0b8a 0x5a459e828b0522 0xcbc41a82b3055e 0x220c01386ab01a6) (w 0x152e011886508ba 0xa8c59d818d106d 0x34642868c010782 0x21ba55ac58b0c46)) (q (w 0xcbc2a58ab51742 0x220c22e863b01a6 0x8c432858b004e 0x152c44f88168a97) (w 0x8c4418a891476 0x21fa2a5c027065e 0x220402c854b09d2 0x16468b454b8046)))) (q (q (q (w 0x79440d4a898a96 0x227c40785891936 0x9c197854b10da 0x16743be41e59512) (w 0x206407a888f099e 0x152c02c81e51a2e 0x79651e883280b3 0x11fa2a5c3ab151d)) (q (w 0x1b3e15886cf0052 0x1b32436c58b14e5 0x21ba08dc11b0d8e 0xfc423e46c7951e) (w 0xa0c11343f188fe 0x5fe6fb817e94e7 0x2a2623f86e308f9 0x34c41a865508ba))) (w 0x220c26884d3004e 0x2a3e01180590d36 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1805979735667294212),(5,15503909011),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,85771705958532),(15,468400752277233669),(17,66527433515093),(19,6235476935654773530676),(21,936845489248256133),(30,623991905946860888497117528197),(44,9297920179767735935061),(68,1153060609606844625),(71,1182075622925584638699248678375628351238979588),(75,140754200477865),(78,113260906021007),(85,98967389020212),(86,490925348289396781),(87,88255274419400942389723140),(88,1819524076835520565),(98,824244503850303620),(135,1116993323036344440),(139,67102135280663800927461526),(140,1040433780048076967),(141,161084493742107),(146,7748474781954932375699),(149,981889732597473426),(152,8191210156570627391629),(153,56826302738953897734586516),(171,8781695141208258961583),(172,9224227824150620070045),(173,96767560523909),(174,1040457422433869993),(175,8523224525002711048342),(190,10773132750418941878276),(191,262473513614020486333089488900),(192,10773348927599370608644),(203,810742502202318980),(204,1026915284316102788),(205,1026919682362613892),(206,1026919682631049348),(212,55528894341140),(214,468430991934283783),(215,10846928735012546469894),(216,10847144907794660253702),(217,69827176136751),(218,10847144912193109417990),(229,819750800968704134),(230,1035923583082487942),(231,1035927981732978822),(233,2287666511357753499685),(239,47832446869511),(241,4685968447862754295870),(242,628945781835024859714194620585),(243,17614360195764928077464284904494039061),(246,69827377856572),(247,1819524075560099884),(248,824251651749404776),(250,1117015317765783672),(253,779215654804922503),(257,9372081032898515279927),(261,628947897455209185316324098214),(263,140204444156073),(264,1026906485471109158),(265,38085074311363111413989420),(269,9187307307807158878372),(272,1153061709319823535),(274,563017031013433421),(275,102266259734690),(278,2150158270771006118243477641109550),(282,1076486769678467226),(295,3837386668333064380454),(296,1031427681043259561),(298,30239925592079),(300,14295867540),(307,9076626847213997645974),(317,468429889603969032),(318,1783483730447704105),(324,2251609940426824538008949281472556),(331,9335097462319832473769),(332,9371986446864738533545),(338,9335160511064610136211),(357,4501446951832817950759),(358,6752319077325906935860),(368,69826236973103),(370,122601385639958),(371,855785096552431766),(375,828761848849604741),(385,42207978913407579309047578626400501910),(387,9408654724793481052317),(389,9334836222201068494996),(391,105015642783906),(393,32039744336098754493218836),(395,1135011022027194523),(397,140204712812734),(399,1108009767241474203),(400,12950091770787864870978),(410,122060220711095),(411,851279847053607069),(413,1139514621251829917),(427,2150170653798250262905154383044652),(431,1148522920622260386),(443,80273342496835),(447,4685936904520669257750),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(454,382851053470777349),(456,1459212463857246212),(457,1459221259950268420),(468,1026937276964839556),(471,125908376854661),(473,1468220762757849094),(474,1468229558850871302),(485,1035945575865442438),(489,1062975419496824969),(499,1491011),(501,1117012568382251128),(502,103912238432357),(504,2515281264669833375241445692686356),(505,17114833124),(506,17114800297),(507,15053020595190753755202),(509,923326993851793540),(511,932334193106534532),(513,986377388634980484),(514,91813382119446),(515,119860593524899),(525,60480119504937),(531,2028451434957370807081445693210630),(535,76473708707109687050305557),(537,1148510272278151208),(542,1035950524204638342),(560,1842020080779714564),(563,14757800630218742456338),(570,981902380739747986),(576,9335128966624020021405),(591,309517654655852341339720425522),(593,269902968825080357342314709038),(596,122060220711062),(599,105011884302439),(604,1117012568382750840),(605,52232909922324),(607,77078245480477032680243375),(645,16913375373),(648,77380661420849009516658710),(650,3726688205987186515988),(657,563007134804508708),(659,1049447026616762533),(668,9334881263145614286996),(676,77078245480481431733387414),(677,1044962118283944007),(679,616568497283720817802066059390),(680,47834460635158),(683,68723436593188),(686,1071984270166769830),(688,8523422683936004055175),(712,563000534983155748),(717,70126220825214540153864254),(718,17181687953),(719,554003234286264358),(720,12913148743044544585783),(728,68726255427661),(729,9335119980315284979874),(730,13429788191944442740780),(735,130307430383788),(736,138554371571884),(745,13503584176538181550126),(749,1148557008704356559),(750,139654017630414),(751,9298203974172413362340),(752,139654017433774),(787,572025879065829424),(789,1187935),(792,77380439978821254500040758),(801,8560316187478397616260),(802,15053110685878018850874),(808,1927051763014848574811943567671300),(809,1144052860663316666),(811,37783470230429187420225597),(812,55617340012335922936791142),(821,68726389776420),(826,30225949706237499448532996),(827,8560329690578685386918),(835,636378258401204875296668721302),(838,139654890193118),(839,117110270566547),(841,1153061707239112815),(842,125355601207437),(849,1751936540138848260),(850,1148555359906676919),(851,1769950938648330244),(852,1787965337157812228),(853,68725651447861),(854,1751958533056086060),(855,1823994134176776196),(856,3318039),(857,1842008532686258180),(858,7748447747163028619411),(859,2435150371610964312068),(860,262474118076930293647676858374),(861,3318025),(862,8389492795),(863,25389877416323669033009156),(864,3318037),(865,25994340335139282386731012),(866,8389484597),(867,74961960997161203802169446),(868,2069021206831414924164520474722308),(869,136904701313193),(871,2028451434957260068077355105665030),(872,3252517),(873,1035897741673021495),(874,1148557008704356527),(875,810717210481180724),(876,69827176153135),(878,3252519),(879,999903581418184846),(880,8560118008751278293127),(881,37480611536681379444596802),(882,1769972931565568044),(883,122060220833975),(884,1783483730447679532),(885,76170886956420411942215844),(886,1819512527466643500),(887,1842030525603495980),(888,7181500457),(889,14352044320389790793794),(890,14499618272979467206722),(891,14794766178158820032578),(892,144296839210555928168030771995941166981159),(894,572014334193680422),(896,135254360342726),(897,3252549),(898,3318085),(899,9298280535363260162217),(900,76473708702606087356129428),(902,3252551),(903,3318087),(905,14942340130748496445506),(906,2028404387190916764624879892971526),(907,14610298737421724516418),(908,1121500773102297223),(909,468430992672481327),(910,1040457421158785193),(911,309517956961044677848063229998),(912,572008835561693263),(914,3318097),(916,3318109),(917,727940178971597763232290635782),(919,1148554259388268664),(920,3318111),(922,1121518367436087446),(926,80273342496875),(927,756685010740740136),(929,1026900988382969956),(930,954843394345042004),(931,1134987379439861884),(933,307042076661112988414421516332),(935,13540387581146570522690),(936,1143994578694602878),(937,963850593599782998),(938,1652879341253935148),(939,819735405523927094),(940,1035908187637710950),(941,810728206269186100),(942,80274013601924),(944,824258248953725061),(945,8523251547150365327510),(950,7305698876042572267655),(956,119989097627488584571437060),(960,544992186539229222),(966,3984965149811403989012),(972,468430992672546863),(976,544996034964398118),(978,544992186538844167),(980,136903627784342),(982,1031448572636463213),(984,55528894382125),(985,9224493560170953719986),(987,122406174453919455710953476),(989,2097407),(991,15053034108739421585474),(993,572013784303329321),(995,37480611586223725131350064),(996,69825901404230),(998,544994935452770340),(1000,139104932528297),(1005,68726724976693),(1011,7748456756011550802067),(1017,3837377668281373466665),(1023,4706083583113257583045430704406660),(1027,68723033915428),(1028,117108861206662),(1034,68725584339004),(1039,2150098844208105591415719610859524),(1041,2150098844208105591415721020260358),(1043,68915560935102388437680265),(1045,1117012568181407864),(1046,14899642420),(1047,1135026966690889852),(1048,8560329705973257527462),(1049,8560329705973257527465),(1051,1116972980930379896),(1053,1153060609606918317),(1055,1153060609606844620),(1060,17614319690372888063741565640026431525),(1067,103914922221588),(1073,47831507435527),(1078,1148544913941799047),(1083,727940178934492589958258294790),(1085,2535603289865899420823979452481582),(1087,140754133172344),(1091,1035927977974374454),(1092,9076653869361651949718),(1093,9150512914243899318392),(1094,69827377741886),(1095,51682885672982),(1096,779213455781740692),(1097,56628540227631),(1098,69825297276990),(1099,936862533826240647),(1100,8523332619641111781512),(1101,563009331076177940),(1102,46733271195701),(1103,46733271162933),(1104,1148536116574019782),(1105,3837386676579804168214),(1106,57180980633648),(1107,131401304367238),(1108,1071984270166614182),(1109,69827176489022),(1110,1153061708313116883),(1111,1819512527668027438),(1112,140754468577468),(1113,122609238179892),(1114,51682885394454),(1115,16846069908),(1116,77380587629359779806863508),(1117,34088551882774),(1118,140754603188460),(1119,140202162667670),(1120,846776246285262988),(1121,14430101654),(1122,117112082432133),(1123,117112082702469),(1124,1121531562716209321),(1125,495453140528439366),(1126,140754199969961),(1127,1148553160883421371),(1128,1148557004878659741),(1129,140204444549304),(1130,1148557009912512744),(1131,544996034964226096),(1132,1148519072331514006),(1133,981897982156013608),(1134,1148557008502956242),(1135,9076843046387410722982),(1136,127008023134358),(1137,77380661434351023514378446),(1138,572017632124526614),(1139,14295908557),(1140,1153061709319864508),(1141,626466576177238811282167275668),(1142,69827377799260),(1143,14899929223),(1144,69827176415287),(1145,140754199945385),(1146,17114833084),(1147,1112492474403037332),(1148,59848580340443732211957862),(1149,30240126828564),(1150,139104999669869),(1151,136904768422071),(1152,136901547188393),(1153,262470492037476332793191841836),(1154,563016480653590596),(1155,846777897163399315),(1156,1044949475913932933),(1157,136905707946153),(1158,14430150804),(1159,9408695262688423854230),(1160,70125040170545079710187655),(1161,262474118076966323544475885574),(1162,1153060608130326676),(1163,1153060609606459549),(1164,127557107761288),(1165,105015844151461),(1166,8781695141206178586793),(1167,9334881264245931221140),(1168,7010591510958125162646),(1169,7859195784293474664596),(1170,1108003719122149526),(1171,140754468438125),(1172,47834460618772),(1173,14430027926),(1174,950360688727212182),(1175,1139532766213980314),(1176,9076626847212990808115),(1177,382843355748802580),(1178,17114800312),(1179,17181958352),(1180,110016271317446433922424869),(1181,1126021967331434643),(1182,572008835561537558),(1183,7932928714643804045462),(1184,69822679760934),(1185,454896551270432809),(1186,1044961022799683748),(1187,9076816018191502762162),(1188,45633759518740),(1189,9445881522749001547998),(1190,4560846800065529146411268863081163083341119509),(1191,17614360195764021198591594200123359236),(1192,9298203974172413624516),(1193,981897982156128310),(1194,1139514621721690274),(1195,32989040255012),(1196,262473514794756239832709087236),(1197,563007134804443172),(1198,1031424932129874068),(1199,1126021967331868829),(1200,9335097462319832735940),(1201,2028411816040115190003808122060806),(1202,4058752127206357917734),(1203,34088551882790),(1204,7674768858908179153032),(1205,8707800064223343640709),(1206,3837386693623106936873),(1207,9371945888628964769934),(1208,1148557009710989502),(1209,74355727132377067843403924),(1210,9224412492627606724791),(1211,14027227188),(1212,3837377660034230853670),(1213,55528894308390),(1214,75262642858011976906588310),(1215,9334881264245931221125),(1216,69827377856604),(1217,69822679785510),(1218,5132058759699407531524040141357188),(1219,68725181440053),(1220,55617339886213689806479454),(1221,1026920778988101686),(1222,833265998501306502),(1223,1148555905367113890),(1224,8389607469),(1225,68727664451629),(1226,4686036011750017957937),(1227,135254628819094),(1228,68727664844892),(1229,70126147164337935236415580),(1230,59380607868976),(1231,74357498236005667501957255),(1232,32989040254996),(1233,81919790981188),(1234,846777897297813668),(1235,571996610207115187458072174742),(1236,10773389486384832880644),(1237,46732935602212),(1238,8449437548707872874653),(1239,1121496924677243028),(1240,67623992074260),(1241,68726724927508),(1242,68726725247027),(1243,4612172464368527114300),(1244,1130506872711053460),(1245,140202431103133),(1246,1121499673590669445),(1247,828761849185280148),(1248,46732801359908),(1249,1148557009844871288),(1250,846776246755033139),(1251,1121499673590669476),(1252,9261305965378909757502),(1253,1121500773102297238),(1254,9335097462319832473764),(1255,69825297104947),(1256,572008833883758630),(1257,495452590638030889),(1258,9224480046622621188243),(1259,108308070047826),(1260,918843738142515350),(1261,75866884406893704238850142),(1262,105007051751446),(1263,30240126844950),(1264,45633423851542),(1265,123616465476733269268643844),(1266,8560320698775009263749),(1267,68727664902197),(1268,103364630315155),(1269,7674638263315883761806),(1270,4706086059295124778741283487916114),(1271,9224480046622218576019),(1272,936844939492425864),(1273,3837377684775725506565),(1274,959367336481177747),(1275,83018967040070),(1276,120409140994196),(1277,1108007568553975958),(1278,76169374120719644240347284),(1279,4058752127208035762198),(1280,69827176415279),(1281,69827377741879),(1282,108307600261140),(1283,7181320242),(1284,140754200363239),(1285,1761488),(1286,1112516666678870180),(1287,16846119120),(1288,1044961022799618212),(1289,47834259308599),(1290,119860593524892),(1291,486445941139071012),(1292,14295400517),(1293,141304157634687),(1294,6235476935654773530645),(1295,936844941103079560),(1296,69827176489054),(1297,1121523316177813670),(1298,846771848238760081),(1299,29140078370836),(1300,1108003719927685318),(1301,135254628819142),(1302,1108003719121903763),(1303,118210789040275),(1304,2854842514967718296089439957263664709839765508),(1305,495453140528439334),(1306,136905708314808),(1307,9261292448533922095272),(1308,609126650177158998776142250116),(1309,69827377799221),(1310,139654017376430),(1311,5152341175953073646103081279439017),(1312,1153060608666869925),(1313,7859141737249454227604),(1314,136905708331192),(1315,569516195697485668369336287366),(1316,69825901404198),(1317,563007134804615245),(1318,122106193749526507837579308),(1319,2097357),(1320,69827377872990),(1321,76473265985268412507922581),(1322,17181630672),(1323,17181663447),(1324,68727664844860),(1325,136904701681848),(1326,8781474434586324025489),(1327,1040432681274720431),(1328,69827377725500),(1329,114362497957957),(1330,64383048193579887799058468),(1331,846777897163235461),(1332,10847144917140509089798),(1333,105014636109975),(1334,1035944471051493460),(1335,9076843046387410083975),(1336,1022420481855627428),(1337,6862986027123340492945),(1338,8560325195776425787526),(1339,101717040758837),(1340,140202162569366),(1341,74355727132375417770549383),(1342,96766755192968),(1343,999903582626168977),(1344,74961075454361527884324984),(1345,1135011021691650204),(1346,8449437547608159715461),(1347,68725181653069),(1348,307041169597790880169370075156),(1349,8523251547150365401238),(1350,1044962121102721159),(1351,636376139828978503962292052053),(1352,572016533284118576),(1353,9408965512753543889007),(1354,999900284628361366),(1355,846767450192248965),(1356,1121514516997644423),(1357,97318457376933),(1358,1071978770998018193),(1359,792725353370058887),(1360,136348636741672),(1361,9445872513899606876357),(1362,69827377872958),(1363,1130533264211607716),(1364,77380661402821424854696098),(1365,140754200363223),(1366,16711999672),(1367,16711606441),(1368,1035926878865449012),(1369,7859141737249454235781),(1371,1026919679208005684),(1372,1144039658134380649),(1373,1026920778719633462),(1374,1135032458745421929),(1375,1026937271394050132),(1376,98966516506685),(1377,32040223960462316294815764),(1378,17114833079),(1379,68726255165481),(1380,9150242661430939549736),(1381,88859811269309687924940806),(1382,846777897163571333),(1383,1747442840008957956),(1384,8412562066711552172180),(1385,68915708522567426263720084),(1386,4612172464368527310884),(1387,262468981064678267941168398340),(1388,130307430383781),(1389,69825297104943),(1390,9445881522749001416894),(1391,131398888128560),(1392,131407545172016),(1393,752191854459879465),(1394,1787965339640979460),(1395,454893802491289620),(1396,123314455468337336381194306),(1397,64079746868077093224218708),(1398,139104060145843),(1399,1130538760830238870),(1400,9445872502353392214173),(1401,91812912316438),(1402,1135006070466060309),(1403,7181500464),(1404,9445872501803636400285),(1405,137453652074653),(1406,139102919516317),(1407,968371786755506323),(1408,69823015346224),(1409,118209647976595),(1410,47832917008403),(1411,4161200147),(1412,81919321194564),(1413,136354743525417),(1414,9445881522747390746814),(1415,391851654649405462),(1416,3837138962656239214599),(1417,108307734503444),(1418,140754468438203),(1419,1026918033095172228),(1420,122604070322238),(1421,3837386691973973729321),(1422,117112082702493),(1423,140202162667727),(1424,69825968529475),(1425,130307430121613),(1426,3837377674879047172133),(1427,9334836216703174738065),(1428,30225949706249592599814150),(1429,1144034165945630846),(1430,936845490053587077),(1431,8043699247228908609669),(1432,74962108710734731064565880),(1433,76775201828339497806086180),(1434,7181500496),(1435,1067478468630126740),(1436,5131868102424439727948114179457157),(1438,3136216737647807332357),(1439,9187519004480523124904),(1440,16912310332),(1441,69827377799228),(1442,1135007721545826428),(1443,9408965508355497582782),(1444,9335115454171709292638),(1445,69827176046639),(1446,69823915520293541906776200),(1447,9150431836806961201300),(1448,3911115112128344326210),(1449,127008492937429),(1450,1144031417434808446),(1451,140204712902839),(1452,58830852235300),(1453,9445768893167844687974),(1454,4612154448320146350157),(1455,7305658333200229924999),(1456,468430992672219143),(1457,468430992873758767),(1458,486445941273698340),(1459,2535563671855448907461402672087084),(1460,68723168157716),(1461,1837514832556367876),(1462,97927603561242183510564868),(1463,105007051849766),(1464,486445941273698372),(1465,468429892825489444),(1466,9445872479811256221844),(1467,8523702366),(1468,8523595835),(1469,17114833118),(1470,441403896880578610),(1471,468430992873545735),(1472,140754468946029),(1473,108312969494662),(1474,74357461157846294518423702),(1475,1026940575633997924),(1476,468429889805295621),(1477,127008023158934),(1478,2029367050631890780169),(1479,68726724984891),(1480,1139536058506838070),(1481,9076766462650871070886),(1482,118207567093831),(1483,1108007568553697430),(1484,58830852235332),(1485,69826370846779),(1486,8043748802220791185540),(1487,454892702778163205),(1489,9408695262138332397718),(1490,119688268305299409180672066),(1491,76473708635052092945629341),(1492,981902380337037398),(1493,846777347407683748),(1494,1121531562514907305),(1495,9335115446478148223133),(1496,982955826990441485484213551110),(1497,1044962121573073032),(1498,75264044833085625088704680),(1499,130300517498933),(1501,1148536114828992690),(1502,9076622340865188479126),(1503,103366442524835),(1504,1130504673687797908),(1505,609136625549340423124380074134),(1506,117110136283270),(1507,564557484106178380711255556244),(1508,7859209291242790887558),(1509,127557107327109),(1510,135254360342735),(1511,1044949476047986823),(1512,8560316187477793636484),(1513,69825297047574),(1514,609136625549358428175966994566),(1515,127557309087877),(1516,8560316187478465282246),(1517,959382182505652371),(1518,192422991355981),(1519,68726725271643),(1520,131407076245695),(1521,468430988847120391),(1522,112713230590085),(1523,122060220588167),(1524,8523395679379461947524),(1525,631425893781140035533712720034),(1526,64382089111547529435299997),(1527,792713258406576263),(1528,16577634452),(1529,9187523500931244531869),(1530,139654017458350),(1531,1818829),(1532,1468220762757849127),(1533,463901001544548359),(1534,17614360195764928077450771906454241284),(1535,1153061709118619831),(1536,628947897418306666328740929686),(1537,140202431144134),(1539,75264709141079201391853694),(1540,9408961004756541432034),(1541,959361289905545364),(1542,9372085538152712339582),(1543,17181688015),(1544,2097359),(1545,69827377815646),(1546,139104933036216),(1547,563010433540988976),(1548,50583374045204),(1549,77380661434355418943291554),(1550,77380587633867778822865093),(1551,1026913082138239016),(1552,7010591510958125006983),(1553,98967322140813),(1554,69825901346878),(1555,999903581216825479),(1556,71335072983970160288530573),(1557,83018967064646),(1559,1121526065091354820),(1560,824251100920053800),(1561,1107989974287311011),(1562,9187519006128649724039),(1563,609136019573626447386241253544),(1564,572025878461669447),(1565,1044962121573073092),(1566,14430150852),(1567,6493997087608401887365),(1568,15369674962),(1569,1148557009711120606),(1570,1035925232349929606),(1571,1153058409375260841),(1572,59380540940324),(1573,9076843046387410321543),(1574,5839020087),(1575,572025877991931983),(1576,46734747664437),(1577,5704802357),(1578,9224480049372071608498),(1579,8560181070692007354533),(1580,81919455436868),(1581,14295908485),(1582,64383048373767858728108166),(1583,9187519006129790566568),(1584,549493036112338997),(1588,14295474309),(1589,1153060608667197636),(1590,1818769),(1591,1139536612424048813),(1592,1148545463832297679),(1593,113812205592726),(1594,14315123785353289572356),(1595,15369674900),(1596,1071984270166999255),(1598,125908377288852),(1599,1040449725517054102),(1600,70126147164355531113824388),(1601,1704143),(1602,1153060607526084765),(1603,4058752127206894788649),(1604,1837536823929946188),(1605,1044962121572974728),(1606,70125593703468927250366550),(1607,1062977070777933988),(1608,1139548161389797533),(1609,2097297),(1610,17181909223),(1611,8560050433308336906277),(1612,140204444664037),(1613,17114800360),(1614,1153060607123661005),(1615,140754200477925),(1616,69827176546359),(1617,140754200355045),(1618,923341288241315985),(1619,14295400595),(1620,1044962121103302792),(1621,130307430326444),(1622,1121518367436087431),(1623,1761415),(1624,46733808074805),(1625,544994935452770371),(1626,9372022477312031572104),(1627,15369691349),(1628,2097247),(1629,69822679760918),(1630,69822679785494),(1631,17180647505),(1632,77380661420849021262217422),(1633,77380661420850670529659086),(1634,69827176489015),(1635,69827377815607),(1636,1108007568822427798),(1637,1112492474403037348),(1638,69824827285557),(1639,1062976521022226645),(1640,14430150861),(1641,5839044627),(1642,70126147096801536703266948),(1644,76473302878739515617616004),(1645,138554371571901),(1646,69827377815614),(1647,70126220762173494038659208),(1648,4161241129),(1649,9445872513896787853474),(1650,9335178504564948729904),(1651,1148518522240155798),(1652,130857387729111),(1653,14631444615),(1654,17181687889),(1655,7932955736241568268438),(1657,17114833132),(1659,3837206520499544596516),(1660,1704031),(1661,97318457409577),(1662,119860794368133),(1664,846777347407683732),(1665,9334867750697129189524),(1666,3689691126247949647876),(1667,981901280825409620),(1668,631424986976139917556459077794),(1669,139654017433777),(1670,8523251547150365376678),(1671,9408911461862038323398),(1672,47832446959624),(1673,887308094182588581),(1674,727940178971584252433408524294),(1675,140754199961769),(1676,1040457421293019305),(1678,139654017458353),(1679,981897982156111924),(1680,51682885484599),(1681,855785096552456327),(1682,38085074455495893152489538),(1684,8560068465856640852101),(1685,563000534513369133),(1686,16040902799),(1687,391858251249393671),(1688,1468229559052197894),(1689,9335097462319832539309),(1690,9076843046387410346119),(1691,950360688592978068),(1692,1067480668794552456),(1693,136351858475049),(1694,8560320698774741164228),(1695,139104932520117),(1696,828762948495548566),(1697,631423777755100336306609701014),(1698,70124745022643199228035236),(1699,8523726907),(1700,127008492937366),(1701,136904768413865),(1702,140754467790909),(1703,15906668685),(1704,9408979012556504359090),(1705,17613609726801645310645872814238875652),(1706,81917643235364),(1707,38085074455495893286748226),(1708,138003005079700),(1709,14294753301),(1710,9371513495230343659596),(1711,468429893161033796),(1712,9408839397120100843670),(1713,14905446627756328017964),(1714,170158797759864816824706172686144343425028),(1715,47832447107091),(1717,51682885427238),(1718,1148555359436914863),(1719,1148557009912447198),(1720,57179973738535),(1721,17181958351),(1722,619027450555899340452879679642),(1723,1040457421158686884),(1724,122060220457095),(1725,17614380564842425028692158333682303012),(1726,15503941847),(1727,69826371084375),(1728,572017629976780822),(1729,30830486412040401280090116),(1730,2576128491667288936085707345477676),(1732,136904567087273),(1733,1121532109115932726),(1734,9187523484987318648886),(1735,252559716987521837668862312452),(1736,262463237744553761983627837444),(1737,163424407381515613988601249796),(1739,8412534982434108022821),(1740,138553096544380),(1741,1319590975911280644),(1742,1824013929413140486),(1743,262460819745340580137078677510),(1744,572017631654699070),(1745,136905774579814),(1746,139652608172158),(1747,495453140528029734),(1748,4058752127205888016406),(1749,122060220588179),(1750,140754468831411),(1751,116558701961237),(1752,130303739011220),(1753,32039965719555534293139522),(1754,2028404386586195586886435954900998),(1755,572024230133956687),(1756,32644834507263269157642261),(1757,103915929854108),(1758,8560329705974398263431),(1759,1035947774888738918),(1760,117111948624005),(1761,7859137233649826865285),(1762,47832917008437),(1764,51682885673015),(1765,1071983720276615337),(1766,1040445876421034153),(1767,887277854189723746),(1768,262474119257666047147430658054),(1769,68916815426303677304217637),(1770,463904850171043881),(1771,9224480046622017249461),(1772,59380607877161),(1773,46732801130504),(1774,74357129229046807056924822),(1775,136904567349432),(1777,8389115949),(1778,96766755176584),(1780,140754200338616),(1782,3837386668332997222408),(1783,4685972946511357853718),(1786,1071984270166507591),(1787,1319612968828518444),(1788,13429788191944442781740),(1789,792729751416569992),(1790,1818705),(1792,71335183677961894102401192),(1793,101167217795220),(1794,423386199232012307),(1795,819750800968704151),(1796,1842018981268070406),(1798,8560181060245908717704),(1799,7342533809698187034756),(1800,7342691439533838475398),(1801,1148522920823586978),(1802,1153060609606688973),(1803,819754093932625941),(1805,47833453936695),(1806,9076653869361651949734),(1807,59243416400319521383055493),(1810,67623992074276),(1811,74357129229043508522041494),(1812,68726725238869),(1814,68915560944111235617488996),(1817,9372081032904891088950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753174 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34c15789631381 0x258e0e8845d18a2 0x293255ac6231801 0x1b8c26685cb0e52) (w 0xe3c2308c888dc7 0x34c22e847f08fa 0x34c44783f107ca 0x117401380590caa)) (q (w 0x6a40f7868087e3 0x117423f838f0d5e 0x190407980ef01a6 0xfc6013888f07e2) (w 0x220c1f88963004d 0x20d454780590d36 0x258e01180f301de 0x17cc55a8a2110dd))) (q (q (w 0x3d440b89630516 0xfc4432888f01d6 0x2a3c02c869b1106 0xf624b1c023106a) (w 0xd346b14a4d8b16 0x23a62dc88e8951f 0x258c59dc4cf10fd 0x2b1444183f10046)) (q (w 0x205c011883500b2 0x2cc41784ba18046 0xcec2fe830f036e 0x19c46d686690686) (w 0x139c26e882b0b6e 0x205c4b187cb10fe 0x8c02c8ba110ca 0x24cc21382b290ff)))) (q (q (q (w 0x8c43f879a884f 0x2cc659d8dc890ff 0x21fe4b1802310fe 0x35da02cc0590d3e) (w 0x20424b1c1690712 0x28262c68c471412 0x2cee02c8d1710fd 0x32e25d0c27f1b3d)) (q (w 0x315c5064bb980b2 0x30041d584969803 0x203c317847f0712 0xf9c46683f10b1a) (w 0x21fc22e8bb91676 0x9a1f8ca1d00b2 0x25a1f8c3f1199a 0x25e68b881b0c26))) (q (q (w 0xfc61f8805910fe 0xfc450eccb91b91 0xee42af43f180b2 0x15641d5849a9677) (w 0x30061a98dd49773 0x1764221844512dd 0x1264075898892df 0x30162c3880e9313)) (q (w 0x9f2616c1710a39 0x9f643b81dd0dba 0xb4c4d581d50229 0x75606980f5051a) (w 0x224243bc4dd12a5 0x23a45544891823a 0x23a656e836912aa 0x2924dcc6951371))))) (q (q (q (q (w 0x33642974c518482 0x6542974c578a56 0x16c2af4c63873e 0x307e2bc8c1e98cb) (w 0x1fb2633c5790f09 0x15e43d14c7b8af2 0x32e62eb855a9913 0x1f8a66bc5790fa9)) (q (w 0x6346bb4cd98af2 0x249c3c64cf1873e 0x33d61328156924f 0x157267fc20b0abd) (w 0x2540504d1b8772 0x20ac2278a809a4f 0x4fc090811d00fe 0x17bc5104d638272))) (q (q (w 0x165c63087fc9ad3 0x117462683130b32 0x361e2b6885e98c3 0x258e494896311f5) (w 0x186c11381191971 0x25861cb89609973 0x4fc09080871055 0x56411340878272)) (q (w 0x2d962b58b6482b3 0x384a2a5c19f0a95 0x1f4187436186c2 0x306e2eb8c1a9b2b) (w 0x249a6e3c3250565 0x249e0b88dc70aea 0x304452784dd170d 0x249e069892709fe)))) (q (q (q (w 0x30446e3c4dd11b5 0x249e49384ff149e 0x37560508263050d 0x89c2f0807d1a4d) (w 0xc3c3b14d2797ea 0x48459780e89bc3 0x8f4124813b016e 0x18244ed42498b7a)) (q (w 0x19543e38c1893b7 0x306635788ae965f 0x249a6f3c1a112f5 0x16dc33449278d3e) (w 0x16ce32585b29bd7 0x19bc2dc830f02b1 0x37c6077888e82b3 0x327c6f4861905f5))) (q (q (w 0x103c3a54927924e 0x249e34f89268e97 0x37a627f8a4f1165 0x19c2493c69f124e) (w 0x16ce19d866d0b66 0x27325dec1c51779 0x2a22520c5b91482 0x55a6f9c4d309a2)) (q (w 0x171c1444dff8bae 0x382e03f84228513 0x384e2db839708aa 0x1a6c5628b31102d) (w 0x386649388831663 0x19ba710c16b0559 0xd0c03e813f0492 0x223c0758de113b6)))))) (q (q (q (q (q (w 0x15d41408477165e 0x1f2c180877b0f36 0x21d441a8ae7102e 0x249c4008e190fd2) (w 0xc3c5c28bae965f 0x4740744b858c46 0x64c120813f0276 0xa1a0c9c343139a)) (q (w 0x37840878b2d19ea 0x1e6c3bd84590326 0x11dc18081d5102e 0x143440087e90f96) (w 0x249c59788650afa 0x195422e8df2965f 0xc040ea88171312 0x200441a887508ba))) (q (q (w 0x2cbc43787e90ade 0x20040698e19124e 0x188c5de41d5924e 0x30c2618474965f) (w 0xa844ba83230187 0x13ae2758d608987 0x30525dec29b1b85 0xbcc0af4c158c2e)) (q (w 0x25b62b5896c82bf 0x2b5a67ac5790de1 0x15b4548437d86fa 0x35862b88dec95af) (w 0x2f0a684c61f1a11 0x18947134bc38c42 0x360e1bd8d829b87 0x1a1a594c37b1651)))) (q (q (q (w 0x1f44383468785ee 0x4ce5df81328e0f 0x25624b9ce0312e5 0xdec6e8495986f2) (w 0x25be2ea896e9ba3 0x128a38fc5930e3d 0x165414444a38b26 0x93e0d5824e8513)) (q (w 0x2b2a6f6c56b12f1 0xdec37c4005800a 0x1c8621487208df3 0x2ce23e3caf70f8d) (w 0x188c51f4acb801a 0x2bde5ac8d7a947f 0x1b221bec37d1ac9 0xdec51846c9989a))) (q (q (w 0x19461bd86509463 0x32aa59cc341120d 0x183c24685290486 0xb1c16086090cde) (w 0x18da294c34101c6 0x1804243841d183a 0x1a7c31985fd0cd2 0x2bc65788af88c67)) (q (w 0x1c1a57cc0451651 0xcec0ac470785f2 0x28fe2c28a3e82b3 0x338a594c69f1929) (w 0x249a36acadd0daa 0x13a44744c1d9a7e 0x3044458895291d3 0x1a7c3c48341190a))))) (q (q (q (q (w 0x32160d382d49163 0x1a7c50e4cab8f2a 0x249c60e88b1143b 0x359634f84fe9163) (w 0x5f23a5c74b0bd5 0x159c1f84d7b9b36 0x22c434f80969b37 0x304443b4097943a)) (q (w 0x159c4078deb09fe 0x1a7c3178a090bfa 0x163417b881307e2 0x192c14b822687e3) (w 0x1f4243bc1590c0a 0x37a21f8c8b107e2 0xfc46668a098d3e 0xbe43e84097812e))) (q (q (w 0x25e458809707e3 0xc0a458c58710d1 0x1a0a181c1bf0c46 0x18342e182f10696) (w 0x3ac1d588330aba 0x188c22e888f092e 0x20d422e8df3037e 0x75443a887f0aca)) (q (w 0x220c32a8ccd102e 0x25c59880971002 0x17f430482f0943b 0x7d626e81f49c33) (w 0x54c0a7809b1115 0x386433785b703ea 0x1e6c43b81b706c6 0x3cc21387cb064a)))) (q (q (q (w 0x11744478df101d6 0x159c4328565106a 0x333440b887510fe 0x19544418df3012e) (w 0x25c43a883508ba 0x75450e886f1662 0x178204dc0971002 0x1db41f0855d0876)) (q (w 0x10ee1e081c100c2 0x1db62e585c51b05 0xc3c0fa810f02a9 0x28403e807f025a) (w 0x37c41b806d011a 0x1dec38480d908b2 0x205c04d87cb0f36 0x29c243bc0970a1e))) (q (q (w 0x28fc08789550312 0x159c437815f14be 0x21d443b887f05e6 0x26c40b829b0f96) (w 0x192c2614877812e 0x222e4aa830f044e 0xa6c2868b2f1a66 0x29fc08b4a1d8afa)) (q (w 0x7d427e4a3f861e 0x1dec22c8e1314e3 0x25c43b88650f36 0x71c33b48779b92) (w 0x29fe636877a8cef 0x21de04b8877099e 0x2cc6229844d001d 0x37c627b85d51539))))))) (q (q (q (q (q (q (w 0x21da6f9c56f03ad 0x25e04b809b1386 0x53a04dc7550ba5 0x5bc15847558242) (w 0x25ec3db88ae90ef 0xda425f47b79bce 0x175460444bf89ee 0x2dd24e1c50d0af6)) (q (w 0x2b4634f834115a2 0x249c5688c1d0f11 0x32aa5bac097018e 0xd4c3c28b2901ea) (w 0x2b445ba8c098f3e 0x2b464938097018e 0x1a7c64885fd193d 0x2dd469f878896eb))) (q (q (w 0x2cac2ec8c06983b 0x32ae2288500980f 0x249c60e8b751811 0x69c2884ad195a2) (w 0x191c34f80f50f2a 0x191c6488b290c26 0x1e0c3c28beb0f12 0x23a2288c6471922)) (q (w 0x14443238c910f06 0x249c56886130d3e 0x4fc4dc866e8a23 0x31c493c341166e) (w 0x14443cd81d5012e 0x358c44b882a9373 0x89c675877b1c26 0x48408e811f106e)))) (q (q (q (w 0x6541a087cb0272 0x1e6c1a08b4f0322 0x14444dc8097018e 0x167c45541d583aa) (w 0x167e1dc8df08a23 0x284c16a804b1b05 0x2c1422e80d101ea 0x235630988d4912f)) (q (w 0x1a7c04b80d31bd1 0x20021f8c1d507e2 0x26e61f8809701a6 0x157a099c9550265) (w 0x20ac47583b903c2 0x21bc20485fd0c0a 0x2cdc2b383f70cde 0x20d42178865129a))) (q (q (w 0x1344269887f0aca 0x4e409080f5111e 0xbcc40b8875018e 0x1e6c1a088f51106) (w 0xfc404b81d51372 0x25c063853887ef 0x1e6c1fb89b903aa 0xe0c2af409787e2)) (q (w 0x287416e80fd0206 0x33642868c630c46 0xc0417f8c1f0ada 0x159431484770922) (w 0x75604b80231912 0x1f921f8c36f1361 0x15e43eb43f78af2 0x14e634d88e8885f))))) (q (q (q (q (w 0x320a43fc4dd09fd 0x88446848e9889a 0x15b466c8c8918ce 0x23ae34d80970046) (w 0x9b41d58c2b0ec5 0x188c0e281570abe 0x1d8e28680230aca 0x1d8c4a6cccd085d)) (q (w 0x32242b285b31482 0x23ac6338c7b03aa 0x335c2b68cd90a1a 0x26c604b8023183e) (w 0x16e4331876302b1 0x26c463381d51912 0x8c2b68cd9183e 0x64c70049b1812e))) (q (q (w 0x319c2b284771362 0x307c2b68cd90a1a 0x31ec4a680970046 0x25c0118cd711d6) (w 0x23ae1e083828327 0x322463d861b0a71 0x8c60f856d19b2 0x222a29cc193012e)) (q (w 0x322423b84910ec6 0x14340c98d3303aa 0x159460f856d19b2 0x225a0c9c0970046) (w 0x3d4561876389a6 0xf9c21783531b92 0xfdc28785390326 0x25c0118c1f0ada)))) (q (q (q (w 0x21a42b488728327 0x222e08187508a73 0x89a3b1c7631b91 0x36024a6c955162a) (w 0x26c61a983130b2a 0x26e617985731c59 0x2ae250ec5731b0d 0x290604b8023158a)) (q (w 0x273a568c6050cd9 0xdbc3718b1589a2 0x109c3678b75865a 0x218456180f301de) (w 0x11fc23e841106f2 0x2c542664beb88ba 0x118417887330696 0x360a58ac28b01d6))) (q (q (w 0x12642a8804509a6 0x27041488b15022a 0x29045f58517071e 0x6fc31185350caa) (w 0x10441bc8193143a 0x1174011847f08fa 0x18c44c4379812e 0x157408a826d17ea)) (q (w 0x3ac56285510756 0xbcc14d815f1a1a 0x11fc1c48379156e 0x64c2b2845d037e) (w 0xde604b8023143a 0x1a6c48b87970625 0xe3e0c981d10c8e 0x31841c789b11571)))))) (q (q (q (q (q (w 0xde41f38abb01ea 0x25c011819303a2 0x31c32a89b886f3 0x25c21c7c0d3156e) (w 0xd2c1a98ab90c36 0x284c267842d112e 0xde41c78abb1b92 0x287429a819308ba)) (q (w 0xf8a1bcc0970046 0xa8465c438f8112 0xd7c68689b18c1a 0x15cc3de49b9837e) (w 0x2c562b980229483 0x1fea14cc26d0531 0xc9c6da4beb8ada 0xa6417842098412))) (q (q (w 0xac4192828b11ea 0xe246bb81690566 0x6fc3118dcb1252 0x34641d5855101d6) (w 0x302606983790326 0xf0433982cd1569 0x3ac60486d719e2 0x195468c83ab0aa2)) (q (w 0xb3616483790326 0x1b3c2138b7510e5 0x2b0c07980ef158a 0x314c1bc850f0caa) (w 0x24a422e847d0822 0x25c011856d10d6 0x25c01182cd17d6 0x8c1668beb01a6)))) (q (q (q (w 0x36740f742cd812e 0x223c24b89cf0092 0x206c37183ef09a2 0xac4192832d11ea) (w 0x10446bb81690566 0x258c23e83891026 0x64c22e86551252 0xde4166853507ce)) (q (w 0x74418946e381a6 0xd4c3b149638ffa 0x87c2748aa88ec7 0x201434d861b1972) (w 0x1e9c3f789630ec6 0x14d428682970dc6 0xde40c980230aca 0x1b8e04b82cd07ce))) (q (q (w 0x2c141c98705151d 0x1b3c014832d0822 0x24a447d89a108fa 0x11741468a071a5e) (w 0x1b8c5f5888701a6 0xf9c1bc850f0046 0x1c72166c097059a 0x64c1bc82cd1626)) (q (w 0x6dc6a282e88dc7 0x28340b38667129a 0xa6c0c5852f0a66 0x2814128833f05e6) (w 0xde40c9856508ba 0x1d8e04b8023059a 0xa7c1c081191895 0xb146788603053a))))) (q (q (q (q (w 0x62c3d587890682 0x159428682970e3a 0x1e7a4a6c0c712ba 0xd0433386651462) (w 0xa2c44b82c506a6 0x34450986c9085a 0x11746e480cb01ea 0x1594286852d0a6a)) (q (w 0xb34063894d0316 0x8c371819306f2 0x21ac1894665812e 0x1d8c1f388870ada) (w 0x8c332819303a2 0x271436446e3812e 0x32c07a80d10682 0x221c0c5856d0f2a))) (q (q (w 0xb3437180c712ba 0x1994011819306f2 0x5ec40f4097812e 0x21920c9c1a90566) (w 0x173448942cd9652 0xcb41b7897b0d06 0x5c403282b3064e 0x15d40b8828103ba)) (q (w 0x1dec22c84fd099e 0x14d459488751106 0x1996594884a86f3 0xb361668ac506f1) (w 0x1fa41bcc69f0c5d 0xb341bc88008dc7 0xa1a166c6230dc6 0x108c52f8a810b7a)))) (q (q (q (w 0x239c03f860f08da 0x13f43cd81f5072a 0xc04425877b08b2 0x22ca0fac0970b02) (w 0x1b8e28284ff193a 0x6d20fac1f50599 0x192441f42cd8086 0x202c17d86328ec7)) (q (w 0x7d604b81f5102e 0x315c12180371815 0x225e1cd89450a56 0x25c2bd850d0cca) (w 0xdc247466583ea 0x14342be88969227 0x253622884fc912f 0x199404b88971095))) (q (q (w 0x36c65341f583ea 0x258e0368b5e8ccb 0x27160e483c10206 0x28161d3891313c9) (w 0x20ee323883b1179 0x28c60b2816305d9 0x9f613e828f0561 0x258e0e483c112c5)) (q (w 0x1dfa52fc28b05e1 0x1e7a561c8f51926 0x2e440e28ac50b66 0xacc14581710cb2) (w 0x14d45618325055e 0x37622d9c6231462 0x14042dc8449183e 0x276c17684cf134e)))))))) (q (q (q (q (q (q (q (w 0x19b42d186070c12 0x1966311867115a2 0x165413a878b103d 0x71433f83750676) (w 0x5bc17582ed0696 0xabc159828b0be6 0x289c2d98659064a 0x18a418086231462)) (q (w 0xbb4304815884eb 0x76c0b8819f1722 0x3784140821503ba 0x188c518879f18f6) (w 0x20941708c188b67 0xdd433781590b46 0xb9c176834b0c12 0x76c0b78171033e))) (q (q (w 0x15e41408cf503ba 0x188c5188de1042a 0x1e4c63782ec8cb3 0x7740ed8171033e) (w 0x378432c8c670502 0x1b6232cc6231462 0x17cc0b7881f06aa 0xabc15987970f16)) (q (w 0x378432c83250686 0x28c4513869b0b66 0x9d431186290602 0x3ac08880ef10c6) (w 0x258c3ad427583ea 0xd0c03e813f01c2 0x37843b3878713ea 0x3ac51882750fea)))) (q (q (q (w 0x7d43148301012e 0x25ac68342758c46 0x474124809501d2 0x4ec09f80a10242) (w 0x3782074c34300fa 0x2cb2124c6231462 0x3f43a2807b1baa 0x1e3c07482490206)) (q (w 0x16ce04b876f08b2 0x28409d814509f9 0x24c232cc07d08b2 0x5c44bd82b1033e) (w 0x225c32c87729263 0x92431180631262 0x225c49887928cb3 0xd0c32c49318c46))) (q (q (w 0x18a418089310492 0xac403f8dd28493 0x13740a188b50276 0x23a422c84fd099e) (w 0x3407088088cb3 0x196644b86590eba 0x22d424d842d1b05 0x1e4a498c5f90522)) (q (w 0x3f432c496b912e 0x5c4192896b0206 0x92449882b1055e 0x18c43183010b66) (w 0x14d413a811500ce 0x239a124c1f50c52 0x133c459849908b6 0x1fd43b3845909fa))))) (q (q (q (q (w 0x92604b82750492 0x4fc07089630e7d 0x37844fa834300fa 0x33f405042758f46) (w 0x4dc2d9c1210282 0x1ec07080630cb3 0x9d40758c31022a 0x9243ee87650f0a)) (q (w 0x7d43148301012e 0x225c6cb82b08493 0x14d408880671262 0x25c40587ef0fae) (w 0x35c4207893884eb 0x7bc0da837505c2 0x1a9c357874d0db6 0x206c0ed816f08c2))) (q (q (w 0x1a6c2bc828104fa 0x9d408a80ef1926 0x204c4318a270ed2 0x9241f387d70fde) (w 0x54a0dac53503ea 0x25120fac4e7012a 0x17b2124c50d0afa 0x311a13ac2330456)) (q (w 0x342c0ff427d8b06 0x98613082269263 0x9f249cc2790325 0x239c415427d8d3e) (w 0xd124b1c6070c92 0xa8441988e713b2 0xc3c178860d0c1e 0x258c3368669048e)))) (q (q (q (w 0x1f2c0df86231822 0x2cbc51e42a184fa 0x2b44304855b1066 0xd160df86230cda) (w 0xe746788075071d 0xa84608810f12c6 0x25c13e884b04fa 0x2b2421d42a18b0a)) (q (w 0x19bc59b80e1106e 0x7444fa88e912c6 0x316c475438f84fa 0x183430782a31066) (w 0x2ad41c7879a91d7 0xe3e13e87cb11d6 0xf8c23583b90971 0xe7403a8c5b07be))) (q (q (w 0x9f4425838f021e 0x8543ff438f812e 0x1a6c1c747ff9a16 0x2cbc19d879a871f) (w 0x2fd42ad49638f96 0xf8c3058dbb12d7 0xe7403a8c5b01c2 0x258c081810f1012)) (q (w 0x1f2c0df862311d6 0x1a6c425838f04fa 0x386213ec09704fa 0x4fc3378083061e) (w 0x3562041c0e1166e 0x2cdc09f866f006a 0x384565438f81c2 0xa842c2827c91d7)))))) (q (q (q (q (q (w 0x18542c1837884fb 0x9f60da827d102e 0xa86286818d13c9 0x19bc0a386050605) (w 0x10fc49841478276 0x22a4158883302d2 0x24c60df828b0c1a 0x15720f2c1e50ab5)) (q (w 0x104c6c249639a3a 0x273c36c851f0a3a 0xaa62f985f70552 0xb846d08d7f15d1) (w 0x118435486e90b9a 0x6a419382a9173e 0xdd2154c0f301de 0xaa607982a91272))) (q (q (w 0x157409f8e0f0275 0x349c03e8d2903f6 0xaa408a8063061e 0xd2c1ae8843157e) (w 0x20741788b2f156a 0x188c0df878f108e 0xe0a49cc7b5109e 0x24c44198a6f00e2)) (q (w 0x1ed449c860d0546 0x1d4249cc6230ede 0x20c18789f503f6 0x20e3e9879f0efe) (w 0xc0c2ae83c1070d 0x273c33f84cf0b86 0xaa24bdc1bf0be6 0x1ddc3b589a78ae6)))) (q (q (q (w 0x18144b549db8ee6 0x90c120866f0152 0xa140df862303fe 0x1ef255fc07712d7) (w 0x1f145208ac38552 0x276c55f830f0f5e 0x2ad4041834b165e 0x188c04b893905e2)) (q (w 0x8ec0a349db837e 0x25ec1584147847a 0xe3c0a381ff02d2 0xd2c4b5875f13ea) (w 0x7920a3c1bf0106 0x18c0a3830f02ce 0x2cbc55a89db022a 0x188c0df893905e2))) (q (q (w 0x1d41c14147812e 0xa8c498883314de 0x24c631181650c1a 0x1e4c33f85e50551) (w 0x17963cb878b0f3e 0x1f145208ac30fa5 0x4542f2833b0f5e 0x5a413981ff00c6)) (q (w 0xabc15983750be6 0x2ad40a3834b064a 0x188c0df82f1165e 0x47c53941479262) (w 0x1ec01b813b03fe 0x1ed43a28d291596 0x20ca2f2c78f0ede 0x28249cc3870706))))) (q (q (q (q (w 0x5042df8cfd0842 0x192c191866f0252 0x24c61f81fe8253 0x34a409482270506) (w 0x24e4150838f0ebe 0x4a607e8103037e 0x188c0b3821d03c9 0x61466f4141837e)) (q (w 0x3f449c82db061e 0x4a42f241858206 0x61407e8103037e 0x10b40228d828253) (w 0x17e414888b50936 0x740948325055e 0x3f408a80631272 0x25c0a380eb0206))) (q (q (w 0x4a60a089310a6a 0x4a20a3c2991b95 0x4bc2464129958a 0x9bc4ec814b083a) (w 0x183c4548dad1066 0xcec1878b2f0c1a 0xd143c381bf0686 0x1d9a0c2cac50f4e)) (q (w 0x1d6c031878711d6 0x3ac08180fd022a 0x1d6c0fd876683cb 0xbc455a830f071e) (w 0x2b143d381bf0c46 0x1074243429993ea 0x183c33783031166 0x2b1414c86090c1a)))) (q (q (q (w 0x52c09784888533 0x2e1430788a904de 0x199c1a1833b061e 0x1e1c3d381bf0532) (w 0x4a43fa81e5030a 0x82c4e44129812e 0x20ec60d412f8c0a 0x9f20c2c69b11a2)) (q (w 0x16ca094c1b50252 0x22bc0c941e580f6 0xc0e1b781928533 0xdbc157432386aa) (w 0x4a42c281b48687 0x13741ca89528253 0x116427e88e907c6 0xa4436c8c18868b))) (q (q (w 0xacc158836f0be6 0x18c1a287688b67 0x25c4058585022a 0xf9c19189a6868b) (w 0x179640780f31026 0x186c34d84e90da9 0x29bc21d46678c8e 0x3104300846d0eae)) (q (w 0x1794150850d01d6 0xd143d586671036 0x1fbc2c280971016 0x4a60da827d0252) (w 0x1614081806f0875 0xc941b98ce4836b 0xd1614782ae84fb 0xd2c2b1860d1a19))))))) (q (q (q (q (q (q (w 0x239444a83ab0b86 0x10ee3118499093a 0x36042e18df51c35 0x179607a840501ea) (w 0x201436ac7a70ccd 0x22a622c83e29077 0x281c37248af8736 0x6c46c786db08ca)) (q (w 0x840ef8231060a 0xb4c68889a104a6 0xf9c14688fb1b8a 0x1d6a468c0f50592) (w 0x2e3446848eb81b6 0x24c607a828d11f6 0x25ae22c8cf917a5 0x1d9c07a86d5100a))) (q (q (w 0x4a429a8d111262 0x47c65285be8253 0xa141418227175e 0x24c606d89e88dab) (w 0x32524bdc4511a0d 0x31dc48a49a78d32 0x5400c83809393 0xe9e1d383a1080e)) (q (w 0x16140a081b51011 0x20ca4edc673018e 0x202424483c10c16 0x158440448338b0a) (w 0x1eac17e856198ee 0x276e09480c713b6 0xd2c0ee82ab06e9 0x1e8c61982810226)))) (q (q (q (w 0x360c4fb892c94e7 0x116c29a803f0392 0x31c539880893ef 0x5421289f694e7) (w 0x307c1ca846b14e6 0x188c44b848f0912 0x4a406480cf018e 0x225c40749f78602)) (q (w 0xa0408981dd02e2 0x4a44fb87d7085e 0x724081892c93ef 0x1f2c539c8090912) (w 0x276c18089f7102e 0xc2a4edc129018e 0x1dc22c80e9143e 0x1e3c3da80c70ede))) (q (q (w 0x17a2074c129012e 0x19ec6c2841b081e 0xdd421d8355069e 0x76c155816b033e) (w 0xa042bc811303ba 0x43407483010fba 0x202c40e88471096 0x3a6094809713b6)) (q (w 0x20ca155c8971229 0x25c3fa87a7018e 0x10ec1808a728877 0x25c3fa8129018e) (w 0x3a607487ef0f4e 0x25c3fa80c70ac1 0x69435f443b8f4e 0xa0416a8b05003e))))) (q (q (q (q (w 0x25c21d87d519ae 0xd4c16483e701ea 0x4a417e8ccd1002 0x23a074c0e90592) (w 0xe0a047c17102d6 0xe54236846b080e 0x12241dc83c1073a 0x10ee2c083e107c6)) (q (w 0x157c53781630709 0xc41e7860b08da 0x160421d8489091e 0xbec522443b8c2a) (w 0x3a659480e88d7f 0x11b41e6899f0709 0x122421d839d0c16 0x225e2c08615091e))) (q (q (w 0x1f4a4edcac50f3d 0x1f4c53949f7958a 0x276c3c44a1f8d36 0xf9c146808e93b7) (w 0x1a6c4e4408f8592 0xc0450f82aa948b 0x31c40d87d31066 0x31c52280e90252)) (q (w 0x24ec00c42ab8252 0xe243db87f29067 0x123c55c88690fda 0x1f4c43e8c770ac2) (w 0x291416483e71106 0x33c15582c905fa 0x4a406380e90192 0x1ed4333884e8557)))) (q (q (q (w 0xaae07480970556 0x31c15587d3112d 0x2fd22b0c0e90252 0x11ac1ca8bb9180e) (w 0x1224247845b0c16 0x3d430a85830876 0x31c15586150d7e 0x3a42b0881b0252)) (q (w 0x19b2094c2ab134e 0x191c3da82210676 0x4a4427878f0d32 0x4a615580e9012e) (w 0x3a609480e91075 0xd601a80310141 0xaae26884630931 0x259a2b0c4651c09))) (q (q (w 0x376235fc3590342 0x19a428285a30892 0x1ede14087648cd3 0x5241dc08d0141) (w 0x250a20bc4170872 0x356c1594897942e 0x11ac24347f38fe6 0xa340d382d29277)) (q (w 0x180430782e89287 0x287e07a8942934f 0x1842051c0630145 0x5940b3840708d6) (w 0xe14073848c948b 0x101c00c800f002a 0x338a539c5b7074e 0x362a55fc64706d2)))))) (q (q (q (q (q (w 0x2bcc2af4ac38c32 0x20fc20e848e9593 0x121a565c647117a 0xf1c2b14ad18c0e) (w 0x2b720e3c5d9038e 0x1234300845b05ca 0x37144d0834b018e 0xd2c34942e581ea)) (q (w 0xf1e07a8e1b13fe 0x13ea2ecc0b501cd 0x17f41bc469388a6 0x22e645c848895d3) (w 0x19263248aa31275 0x19c4336852515a1 0xe9c5398c6a8a4b 0x2bce20383849547))) (q (q (w 0xebc3038deb002a 0xe9c55184870cca 0x19b42928ae89547 0x1804473883e8a4b) (w 0xf545684ae98bfa 0x2cde5278505107e 0x12722edc4e50bb5 0xf1e07a83c7099e)) (q (w 0x225a5bac099088d 0x19b445e83250b46 0xa1a44bc64702e2 0x18e45c042878472) (w 0x28842f88988917b 0x19b6568866c9313 0x1e9a0e3c1c70029 0x69c6d44ad1977e)))) (q (q (q (w 0x2b5c6fc85ea9703 0x96c1094b858b8a 0x288445e8ad6971b 0x6060108180917b) (w 0x2ebe2e383ad1195 0x17a25dccb7710f9 0x1246e84a939526 0x2caa5dfc4970932)) (q (w 0x2772603c455089e 0x17146bf4c09833e 0x3de07b87789837 0x1de61d584951591) (w 0xf72564c44f1951 0x14fa60ec58b0736 0x14a2615c5f50926 0xe244914c3185e6))) (q (q (w 0x168c3e6851b02d2 0x2512491c5090cde 0x3f44454c3f8b16 0x311e1878d229117) (w 0xe12625c56d0f29 0x62c0744c61801e 0x181c5324c6b8492 0x18a45a7892302d2)) (q (w 0x191c3344a658a12 0x19a464e8c0c98df 0x10ca606cc110a0a 0x1fb21e3c655078e) (w 0x1be2219c7e10f92 0x1c845a846f99a8e 0x2b5c20d8721881e 0x32262e282811afe))))) (q (q (q (q (w 0x1a6c44b8b5b0ff5 0x24da44bc65510e6 0x1a6c2d18dd90892 0x12141ec4b5b99e6) (w 0x237456580890756 0x226323869b078e 0x17a42f585a716a1 0x23a41ca8dc6878f)) (q (w 0x1edc22c83d909fa 0x17141d58d7f078e 0x2ebc04487ed0866 0x1f64314858f0fc2) (w 0xc6a044c56d0fca 0x1f5218dc69b157e 0x294c298866f10ae 0x10ce063860b0c0e))) (q (q (w 0x10cc2db88e911b5 0xe6c6208c771276 0x1e62044c0890867 0x1c842f545318bee) (w 0x1c862e28d7f15ae 0xf2a3dbc46b1375 0xf8c1ef844d19d6 0x7741c480631276)) (q (w 0x1be23ecc17112da 0x28cc6bf85a90b4e 0x20145588ad70f92 0x17aa37cccf50502) (w 0x30342e288bd197e 0x1e7a42bc28118de 0x38c3cf48bd8682 0x22f645e8a6511b7)))) (q (q (q (w 0x2c842e28d7f078d 0x2ebc3ec86f9117a 0x215c34d8cf50922 0xa042b686290b1e) (w 0x3224434458f8112 0x215c34d858f104a 0x163e044856d19ea 0x3104303856d0cd1)) (q (w 0xbc2334c0890b1e 0x70c49646f98206 0xebc0ac888b0ea2 0x181c3e989db1036) (w 0x2c8439047d988da 0x287c18087d88e43 0x2dd242bc629054e 0x22f62e183bb09ce))) (q (q (w 0x16dc3a885e9002a 0x201452980e50b46 0xa043908da510ae 0x11b4334869b19ea) (w 0xe6c6208c771276 0x2262b680890b1e 0x77403281130b65 0x163e1408b8902e2)) (q (w 0x1e522d9c7090f29 0x163c3fd85b301c6 0x3364314885f112e 0x22443588290fc6) (w 0xd8c08182ea8b1f 0x1e541d78159070a 0xa9c66683011022 0x181c30087c10c52))))))))) (q (q (q (q (q (q (q (q (w 0x21cc620846d0c1e 0x33643f1858f16b6 0x33ac45e45b38112 0x16dc1c285e91b7e) (w 0x1fec52980e50b46 0x24ec23682810b66 0x163c1cd8c4118ee 0x22466c87e30f82)) (q (w 0x360433c82ca8113 0x1b6c14886a68597 0x1e6433c81af0bf6 0x1abc07b8bfa8b1f) (w 0x3de1a68a8f0dd2 0xdd411580291af5 0x168c1928c4916e2 0x2b5a2d9ccf311ea))) (q (q (w 0x128c57b8d9f0456 0x2ebc5198d7f0762 0x142440985c50f92 0x19e613f8ad68cd3) (w 0x35fc1d88d9f0946 0x17143e48baf1466 0x386a384c355069e 0xdfe07a835306fe)) (q (w 0x4ce49080dd0265 0x1ec43d280ef1b21 0x2de44e7893d0ba2 0x33c5cf47218d06) (w 0x1eaa390c9cf0e42 0x2ddc39047ab93ee 0x32406786ae8e43 0x1ec41578a8f10af)))) (q (q (q (w 0x225e0d6828d06de 0x28cc46583b11b25 0xc4418685fa917b 0x1bec38b835b08c6) (w 0x1272188c0070d52 0xc0a1adc0f30762 0x3241a14303819e 0x38c49146fb8522)) (q (w 0xfcc43e48dd8682 0x225e6268a1d112e 0x281c6ab84bd0bf5 0x1a8c2328561052a) (w 0x102401483910dfe 0x168c41f8c4916e2 0x142404b8cf30d36 0xe465d781ad189a))) (q (q (w 0xe4440288dd0f3d 0x191c5aa88048723 0x287444b83910c0e 0xa646ad8b708723) (w 0x142418886af0b4e 0x2ebc28487990df6 0x31c404429990fa 0xec43c08043022a)) (q (w 0xa62188c03f01e6 0xfcc43e83110606 0xe443d585090f32 0x168c6794299943a) (w 0x276a181c83d1966 0x191c32a86d711ba 0x222c099875088cb 0x20141798bbd1a46))))) (q (q (q (q (w 0x1eac14c84651036 0x224181834b0722 0x170c45e4133943a 0xa0c06480cf14ba) (w 0xc9419d8193036e 0x2c8c04f429983a2 0x1d44035808d03f6 0xe3c498866f0daa)) (q (w 0x92c14c43918fa6 0xc441c882998676 0x206c3e9887d0606 0xe463cf877f1b8a) (w 0x1d440de80831c31 0x1e7c1c789311116 0x1dfc1c883110532 0x21f43e9881b0f3e))) (q (q (w 0x2241818dc507e6 0x16ca041c133143a 0xa6658381ad0606 0xa64181cc6d0efd) (w 0x1d4214ccd21099e 0x30c43cf4311988e 0xa641f9881b100a 0x2240e881330106)) (q (w 0xb945c84083943a 0x21a447a83250d36 0x1fe457887928267 0x91c2df841d0266) (w 0x21a4679869b11ea 0x124c2c740838106 0x2d645bb83b102f6 0x171438487c91466)))) (q (q (q (w 0x367a099c50906fe 0x16643d883c716c6 0x28cc5cd83b10be6 0x13442e287c91156) (w 0x744099872109a6 0x1cf2099cb2106fe 0x2ef41738d2301fa 0x1c243fe81f105e6)) (q (w 0xd2c1a783550cd2 0xa66590837f03a2 0x16641e38b631741 0x35fc5198b9b0762) (w 0x17145d787c91156 0xdfc0e881330532 0x110c09841339642 0x24c22485dd014a))) (q (q (w 0x1dcc2f5828314ba 0x19cc19d81b706e2 0x28741bf880f0f7a 0x2b5a098c34b0b8a) (w 0x386433785a306e2 0x24c43a181bd0206 0xdfc4078131071e 0x287404181330f26)) (q (w 0x27fa098c34b0112 0x1dca14cc0f30762 0x3094172c4cf18da 0x20c04481330262) (w 0x31c63b4083943a 0x1bd42d78ad68263 0x6bc6cf86db04fe 0x31043058c3e8267)))))) (q (q (q (q (q (w 0x26821c8c18b071f 0x12721e3cdc506de 0x3d470d89ff0cf6 0x826147820888cb) (w 0x2a8a098c131078d 0x1a6c1cd893b1ae6 0xf8a147c083054e 0x24ec3ec8da503e6)) (q (w 0xe6c2c58c41071e 0x2240418131051e 0x1d241b68b848263 0xa3e10486ad1b6a) (w 0x9fc19680ad15ad 0x17dc2f788ab051e 0x171410481330a82 0x2bc184811a851f))) (q (q (w 0xa4406480b3055e 0x1d2c17040b38006 0x293208dc20704f2 0xa3c59a84490736) (w 0xeb424980b30236 0x143c4ff88e50756 0x35fc14c8ccd03a2 0x2ddc14740b38b8a)) (q (w 0x35fc1d684950236 0xd5409942078b8a 0x35a445584d3051f 0x151429f85ef0b2e) (w 0x2cc0778209040e 0x2c842e282991afe 0x74432a8131199a 0x2ce04480830a1e)))) (q (q (q (w 0x62c402869b0dc5 0x116460e4131871e 0xeac03183910ece 0x18e06389ff022a) (w 0x1bf45bb8b790265 0x35fc1d684950236 0xd3c147411b8b8a 0x165c6b488ab09a6)) (q (w 0x46c2a2853f0bde 0xa646bf8c7700c6 0x4c41bf8b210b8a 0x143c0e886550166) (w 0xf8a031c0890106 0x15b4031408399d6 0x18c1f9887280c7 0x11ac1ca80148167))) (q (q (w 0x46e4048489091e 0x28fc19184cf1279 0x21ac414877503f6 0x4c6081803f0f82) (w 0xfc09883230551 0x46c06380e10eb2 0x20443ca88e90cca 0x21ac4148089199a)) (q (w 0x18c059885f0f82 0x38c474811a8167 0x1f0405987fb0f2a 0x258400a40b380c6) (w 0x199449d860b070a 0x162c62088e9075e 0x1f0404487950736 0x36fa059c0630166))))) (q (q (q (q (w 0x2874059411b89ba 0x1d6403780828263 0xe3c49d846d031a 0x1594098839b1882) (w 0x18e04480630166 0x20e301860d17a9 0x1792044c0e900c5 0x161469a40b386a6)) (q (w 0xb12098c60b0c02 0x2552099c66f15b2 0x1e7a0e3c809038e 0x71c09942078cce) (w 0x183c305846b072a 0x122424786010c0e 0x8260e486f8838f 0x71c0b08ba70f05))) (q (q (w 0x1d7c4b58206838f 0x1d7a103c0f50f06 0x81c5e28789138a 0x18c31481c701c6) (w 0x188c70e41c78112 0x2912147c1bf05e6 0xe5440481631676 0x1804303860b0262)) (q (w 0x4c62c28489091e 0x1e240a081b51271 0x38c10389db0ce6 0x161409880dd01ca) (w 0x4c60318089038e 0xf620a0c05b0215 0x3741c28ceb0782 0x6546058c411276)))) (q (q (q (w 0x14ac63585b90112 0x9241cd857d02c2 0x18e03181310a1a 0x183c337841d0265) (w 0x22658e848f0c0e 0x5ec37283270559 0x1ec40d88d8f0db6 0x259c58282d101f2)) (q (w 0x13842534131851a 0x15cc0ae88608267 0x30b4430417b87ee 0xef42c2855e8363) (w 0xbdc3438630838f 0xbd449a42078b06 0x34c48688468553 0x215415487fd018e))) (q (q (w 0x1e32184c87d1026 0x326a191c5930aea 0xc8c430837f8af6 0x21f440982070fca) (w 0x2ab2103c813020e 0x81c3fe832385ea 0x81e42a88130612 0x5ec378815d0fc9)) (q (w 0x21ac103887510c2 0x37320bdc81310aa 0x21ac59a8449077a 0x1bc43f28b990712) (w 0x21d2184c17b10aa 0x5ec43582070ae6 0x41c45f417b8612 0x81c3078bba840f))))))) (q (q (q (q (q (q (w 0x41c40943099026 0x2154184887c8723 0x3c00c873c8613 0x279c3fe43af802a) (w 0xfde23385fa878f 0x2c3432387c519c5 0x1a6c586836509c2 0x15c429f436589c2)) (q (w 0xbd417988750fca 0x21e41e385970b2a 0x164c53c83ab06ca 0x129a1b2c8130b32) (w 0xe441b243c788d2 0x5ec43e88550612 0x215408388c282f7 0xef443543099026))) (q (q (w 0x183c178819f0a8e 0x41c25484ab0756 0x165c2ca8aa50696 0x21540bd88790c4a) (w 0x41c5cb43659026 0xe4640988550c4a 0x6fc0f8856d10d5 0x33d43f2839105e2)) (q (w 0x1664083867f0696 0x21540bd86250b2a 0x38541d7417b9026 0x129a0f8c60708de) (w 0x13ec31781f107a2 0xd940bd88750d3e 0x215440986250612 0x11f20bdc85509c6)))) (q (q (q (w 0x15bc2f441f19292 0x16042ac43098502 0x12a41de87fa86cb 0xebe0d08d528723) (w 0x25321e8c4dd09f9 0x15d42f4446789ce 0x2b9416944938b4a 0xa3406480cf075e)) (q (w 0x156402f81ca8a8f 0x1a6c47141cb8ab6 0x17e414884268b1f 0xdae136836a884f) (w 0x169e0b281670c21 0x16ce3fa80970fed 0x16fe03180970e89 0xe122fdc4df181d))) (q (q (w 0x2f345f38dab17ae 0x137c312844d076e 0x2ea404b8d068c63 0x129c30585628cd3) (w 0x1874621467b8c42 0x101c1c08c3c8d0f 0x33f468380150032 0x187409946a388ae)) (q (w 0x1b562fe8aee8267 0x1b5e08481010701 0x36120bcc1790a39 0x1782371c3310652) (w 0x13844b8468b8d16 0x15ec2ac46f18c3a 0x388237ac6150a1a 0x2c6425546f98666))))) (q (q (q (q (w 0x1bee2fe86070c72 0x129a37fc0e31219 0x129a384c6030c1e 0x1d42390c383070a) (w 0x1d261a583530de2 0x1d2e40680971015 0x16d6377874d0b69 0xdd23a6c57b0a5d)) (q (w 0x18645ff4799865e 0x2edc29947ab8d3a 0xacc15781690be6 0x59c2af47d9865e) (w 0x18c2d947e582c6 0xc8426a45b38fee 0x1a1e27086868643 0x8a44bc3531b01))) (q (q (w 0x11bc20348bd8ada 0x11042228d42917f 0x2b4246ec1530c3a 0x2842471c325065e) (w 0x14b42e0816702c2 0xf0c45f898491cb 0x4c00680170ac6 0xb0a45fc16702c6)) (q (w 0x5840098165178a 0xd4c5c987569247 0x4c0068165002e 0x2392498c34b02c6) (w 0x23960b38161042e 0x34c3c18d030f4d 0x24e60b08165018e 0x24f62a08bf90a7d)))) (q (q (q (w 0x1d4a4a4c58711c9 0x25143da80971556 0x584009800d002e 0x1d724a2c58702ce) (w 0x181c522496b80ee 0x156c64d8a3c92e3 0x261630a857b1446 0x1f9431688e314b1)) (q (w 0x1f4c51e87cf0c76 0x185410e869d0d3e 0x8744c28743192a 0x3400b816302ce) (w 0x16042ad48e38026 0x59c0b1861511c6 0x136c3268cc291c7 0x24dc229844d080e))) (q (q (w 0x69c52487d30d3a 0xbe417a873f0eae 0x3400b88e30eb2 0x159c54849cf8026) (w 0xa0410d87a293b7 0x24d43e9862704e6 0x1d640b18161139e 0x4c006801711c6)) (q (w 0xfd43e9421b8f9e 0x1d6c56387a31476 0x3400b87cf0436 0x25243de421b8026) (w 0x2cdc1bc421b8436 0x86c34f894515d2 0x251627184fe91c7 0x238c3da80970ea6)))))) (q (q (q (q (q (w 0x34009821b0d3e 0x2394520421b802e 0x3400d48e38aca 0x2512472c013002e) (w 0x273e32a89498d42 0x273c2708c6d0eb9 0x4c00b800d0436 0x1fc22b80a8939f)) (q (w 0x4bc45f81f903ee 0x22ac33f87c10b86 0x1f4c10e81630c72 0x13f42508a62825f) (w 0x116c22c807708fe 0x23d43da812f0b4e 0x10a4544412f8f9e 0x30942f385f1097a))) (q (q (w 0x1d642d185c51156 0x4bc2fe86210cde 0x1d5c17f87490eba 0x1f4c49c87c50f5e) (w 0x86c3da87cf11ea 0x4be009800d002e 0x41c37d8dfd04f9 0x24c4140837509c6)) (q (w 0x4bc5d586250e7e 0xd0456888f50fa6 0xa9c0b089cf0f9e 0x4c00b800d11ca) (w 0x58631081c6825f 0x15b42bc87c10f46 0x86c41b816702c6 0x59e0098017001a)))) (q (q (q (w 0x23940b386ff025d 0x23a41ca8970825f 0x1d14071848f0912 0x1ee42df88e30046) (w 0x5c10d8837025e 0x59e4728013001a 0x18ec1a989951601 0x38c5f8816683ef)) (q (w 0x16fc47180230e8a 0x20dc472812f0f72 0x4c00b800d0436 0x4fc03f8406825f) (w 0x1d143c187b703ea 0x227c3e9834b018e 0x42c6668dc51342 0x1f3c19784910eae))) (q (q (w 0x3400b80130b7e 0x1edc4a6840682cf 0x4e40b282f10286 0x187c3c1813f00fe) (w 0xd1c3ae816702c6 0x4bc3ad8223042e 0x3410d88370b7e 0x34920a1c013002e)) (q (w 0x197424d84b50b56 0x17cc2fc88b50cbe 0x3ac33987c50f5e 0x187c0b2836705e2) (w 0xd1c197875d02ce 0x16fc3e78223042e 0x86c41b812f0eb6 0x4c00b8163001a))))) (q (q (q (q (w 0x34c0a1874482cb 0xd9c0b282af018e 0xd1c197875d02ce 0x16fc3e78223042e) (w 0x86c41b812f0eb6 0x4be0098017001a 0x4bc3ae86a11925 0x3410d88370b7e)) (q (w 0x2342097c013002e 0x10c08a414381a6 0x59e22c8a0a82cb 0x4bc3a981f98eba) (w 0x4be00b800d0026 0x196a10bc617094d 0xa6c6a8421b8b56 0x88e38f865a843b))) (q (q (w 0x157c2ac826b0bc1 0x15cc4a88b8684fb 0x16045ea43478aca 0x116e03e8134880f) (w 0x1d12250c58712a1 0x20dc2bc80231882 0xe141c083870942 0xfec1ff81f91752)) (q (w 0x1d0a25ec12f0806 0x12f632a84bd158e 0x12f43a384870cd1 0xffc0fc83850702) (w 0x12f6097840307f6 0x169e2bc85a50f19 0x264c19981771c49 0xe141c084868e93)))) (q (q (q (w 0x50c3ab47a3825e 0xe0c011856d11f2 0xffc20181f91752 0x12f439f812f07f6) (w 0xf7a0a1c7a30e8a 0x50c415858d12d6 0xe0c1c084bd0e7e 0x4bc1fd83ff0806)) (q (w 0x1d0c6cd87448287 0x1b2c3ac8707090e 0x2ea41c283810e7a 0xffc20182f903f2) (w 0x50c3ad812f07f6 0x1e8e5e2848a897b 0x16fc1a380270e8a 0x1cf41c384bd106e))) (q (q (w 0x7e45d483850702 0x4bc1fd83ff0806 0x157a1a3c1430eb6 0x67c0d387590b02) (w 0x5cc07b44bd870e 0xb3c1a8851d02da 0x2ea41bb873d1ace 0x1d6439f84bd03f2)) (q (w 0xd1c1648613080e 0xe0c1fd83ff0806 0x101a07bc387025e 0x24d432942cf8c2a) (w 0x1a743dd4377946e 0x1d6452487510b7f 0xbd43ab8407097a 0x1d6c1c185fd06ee)))))))) (q (q (q (q (q (q (w 0x195425087430286 0xd1c39f8381070e 0xdde09783fb0806 0x169452480f70ea1) (w 0x195425087430a12 0xe1c097838107f6 0x101c25e828b0eb2 0x1cfc1c183870c22)) (q (w 0x4bc1c28377068e 0x1f0c3a840f78eae 0x3dc30a86130eb2 0x1d0c1a3873f0eae) (w 0xfec1c386550942 0x375a07bc12f0702 0xe1c1bb80f70c32 0x50c3ad812f070a))) (q (q (w 0x8c243874481ef 0xe141c080f7106e 0xffc20181f91752 0x19a207bc12f07f6) (w 0xe0407b87470f46 0xffc20181f9070a 0x50c3ad812f07f6 0x2f5410e827c81ef)) (q (w 0x2e1c3ac84a10c2a 0x15e42ba856f1056 0xd1c39f80f70aca 0x100c1c381430eb6) (w 0xfec1ff83830702 0x125a07bc12f070a 0x25420a1c46317be 0xd1e1ec821d9a7a)))) (q (q (q (w 0xdde45285cb14a1 0x3da201c0c90d4d 0x33ac00c8407801e 0x20ea334c453097b) (w 0xee45ec473d80da 0x22e448a473f8b02 0x147e284851e8eaf 0x180424583890ace)) (q (w 0x1b2c439858d0c6a 0x5a446d886905f2 0x220c402884f0316 0x18d4293848e8917) (w 0xaf415b823f17e2 0x301c64142bd9106 0x4e434a8121074e 0x1dfc071848f027e))) (q (q (w 0x122c15e85278f3e 0x66a15ec84f100a 0x122e2478c770076 0x1a561cd8cd51881) (w 0x122c01b819b0b0e 0x244a01bc883054e 0xa046f9419b8076 0x1d6614087988917)) (q (w 0x7ec3a880db1121 0x18d43008c408f47 0x162445747af8b12 0x1e8c0ce87af03e6) (w 0xa9c3cf877f0336 0x1ebe2f98a588f47 0x1f0607f81050ea1 0x220a3e2c9f50ea1))))) (q (q (q (q (w 0x213c15e80370f46 0xaf665b884e806f 0x1e8e21f84430951 0x28a2415cc6517a9) (w 0x147a448c6210786 0x5a447088730a72 0x1f041c4886908d2 0x9bc2f0451f8076)) (q (w 0x213c15e851e8a73 0xaf64278c3d006e 0x197228fc50d1061 0x278c21685910f7e) (w 0xa4445a80cf0936 0xab415985f30bf2 0x22fe2368bda8f7f 0x324067832b075d))) (q (q (w 0xb4c47d89570df2 0x20f443e8805051a 0x3d4031888502d2 0x1b41ee48db8fda) (w 0x8fc29343dd8782 0x1e7c071823f9816 0xaf442e81d111b6 0x2cca46dc84f006e)) (q (w 0x197440285ef0316 0x201a471c16912ae 0x1406b48e5851a 0x29a400081df1a22) (w 0x2a3c37286c10db6 0xb441a8834d05a6 0x10446d9400581ea 0x21f44da852117be)))) (q (q (q (w 0x20140c58869107a 0x236c3f6816911ca 0x17e424d842d0bee 0x18c44280f5116a) (w 0xdc15e885d109e 0x20140c58ab881af 0x213c031888511ca 0x5a401b82bd10ba)) (q (w 0x21a2290c8db0fda 0x2394402818b0b4a 0xaf442e8063110a 0x236c3f68169006e) (w 0xcc400246c1909e 0x21f436088e30f9a 0x2394402818b10d2 0x21744278063110a))) (q (q (w 0x1fb40b48037057a 0x35a002c52111b6 0x62c43480050b4a 0x236c3f688e5100a) (w 0x213c031888502d2 0x1601b82bd10ba 0xbcc3e980dd0621 0x10b425a8d5c81af)) (q (w 0xc4608688b50936 0x213c03185a51109 0x148601b82bd10ba 0xc9419785271009) (w 0x94c109452786ea 0x21f40eb8527061a 0xa04186c1d102d2 0xaf442e8063110a)))))) (q (q (q (q (q (w 0x213c01b8579000a 0x213c03188851322 0x17cc01b82bd10ba 0x10542fc83108a4f) (w 0x201419782b30b22 0x21a429387ed0316 0x18c44281690a42 0xdc15e885d109e)) (q (w 0xdcc63d830c8623 0x1e7c0718d010fda 0x279c1928331100a 0x22142f983110cba) (w 0xaf442e884f00c6 0xc36002881b006e 0x6245f6888b1a81 0x222c3e2431185e6))) (q (q (w 0xdd41a5879f1a46 0x62406b8d01064a 0x206c11f82f30306 0x2014002879f01c6) (w 0x22140b4830d100e 0xaf442e884f00c6 0x1f4c18840d7806e 0xa043f641838536)) (q (w 0x201c402818301ae 0x18c4428169061a 0xdc15e885d109e 0x163cf80051036) (w 0x4fa01bc11d026d 0x1d3206bc137062e 0x17bc32b41838a1a 0x11b406e8488847f)))) (q (q (q (w 0x368c2a786f4857b 0xedc007430d8a1a 0xa9408c4311973a 0x188414b81c70eb6) (w 0x2fac2868cf11b7a 0x4662b28ab719ae 0x9f41fc84390e7d 0xe6c25041c786ca)) (q (w 0xa9630085ff11ce 0x172c194833116cd 0x15d41408c171686 0xd962e58b66862f) (w 0x67c1d5892505e1 0x200a20ac5410a7e 0x310441f45219412 0x3fc390452791ce))) (q (q (w 0x39a2a7cbe9020a 0x41c3f745918012 0x1b061a987ee8caf 0x1d3608481010eb5) (w 0x11a44738bcd1a3d 0x182c38047c58c2e 0x160430b850f038e 0x1c066be87c5077a)) (q (w 0x33a40dd81e91969 0x1c043fc8ddf1446 0x9f2380c3bd0b02 0x185c62f850d0c62) (w 0x1d6a41ec3bd0b02 0x40427c883f97ae 0x238425382fb0212 0x71c305862f155a))))) (q (q (w 0xef43e28701107a 0x185c3d385811afa 0x12a45fb89d88e03 0xd2c1a987ef020e) (w 0x1e1c3fd852119ba 0x2b5c1158c488f8b 0x159c5b8483d8b52 0x1f243fd488b8b4a)) (w 0x1fe245ac3ab077a 0xa4c1d748db993e 0x11c7 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,139649050722388),(3,1805979735667294212),(5,15503909011),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,85771705958532),(15,468400752277233669),(17,66527433515093),(19,6235476935654773530676),(21,936845489248256133),(26,936857034120347781),(27,86321596096652),(30,623991905946860888497117528197),(44,9482387620504831451221),(49,139102516093015),(65,70126220825223339737153670),(67,74961001721437225405808760),(68,76472970765292993726619796),(71,17614035657403322253988199937570127876),(75,16979255381),(77,311994441502579288907440308268),(78,113260906021007),(81,7674638247921714298889),(85,98967389020212),(86,490925348289396781),(87,88255274419400942389723140),(88,1819524076835520565),(89,1044962115666501687),(97,117661972979867),(98,824244503850303620),(107,9297969755651077996684),(116,139103724535895),(123,9798992004),(135,1116993323036344440),(139,67102135280663800927461526),(140,9335020874181085306932),(141,1035950523667808358),(146,7748474781954932375699),(148,1139537711398051893),(149,981889732597473426),(151,163),(152,17614340000019892293831591029203386408),(153,140202162667718),(160,963870387023831186),(161,563009333156831302),(163,9371986446865275478185),(171,8781695141208258961583),(172,76473782494087081736028317),(173,96767560523909),(174,1040457422433869993),(175,1040432131384615062),(176,1040455773166313638),(178,21441953300487),(179,1761425),(188,3984965149814423920645),(189,7181353014),(190,10773132750418941878276),(191,262473513614020486333089488900),(192,10773348927599370608649),(193,1121523316177797284),(194,9408979015303471317149),(201,262473816140686350512724017158),(203,810742502202318980),(204,1026915284316102788),(205,14295539845),(206,1026919682631049348),(212,55528894341140),(214,468430991934283783),(215,10846928735012546469894),(216,68912756696696125531791401),(217,69827176136751),(218,1144041311227420807),(227,5152348607824586643066270483382470),(229,609138438975003871658447847592),(230,1035923583082487942),(231,1035927981732978822),(233,2287666511357753499685),(234,1139512421825306709),(239,47832446869511),(241,4685968447862754295870),(242,5792975780109901430917),(243,17614360195764928077464284904494039061),(246,69827377856572),(247,1819524075560099884),(248,414377898989232148),(250,113812205387921),(251,69827377463351),(252,118207298977924),(253,779215654804922503),(257,9372081032898515279927),(259,140202162667703),(260,9076838520244908998791),(261,628947897455209185316324098214),(263,140204444156073),(264,1026906485471109158),(265,38085074311363111413989420),(267,1121518367436062918),(269,68727664771149),(270,9298203974172413665476),(272,1153061709319823535),(273,309521885453449591329013579822),(274,563017031013433421),(275,102266259734690),(278,2150158270771006118243477641109550),(282,1076486769678467226),(287,4612240018362937671741),(292,127008962683044),(295,468430989786751023),(296,1031427681043259561),(298,30239925592079),(300,14295867540),(304,860289795288826018),(307,9076626847213997645974),(314,57179973722149),(317,468429889603969032),(318,76775866388575340004491462),(323,103915728519336),(324,33551491928950896100589612),(327,1040435979809628329),(331,9335097462319832473769),(332,495453140528324615),(336,8560329707623531487365),(338,1135044011872788693),(340,140204444147893),(341,69825095983126),(350,14295670931),(357,314470019054515717622022332438),(358,10847144912193109417993),(359,75264155684695099590377606),(368,69826236973103),(370,15301640287),(371,855785096552431766),(375,828761848849604741),(385,17047470206),(387,9408654724793481052317),(388,60480388128809),(389,9334836222201068494996),(390,75264413966151874383954022),(391,105015642783906),(392,981902929958592674),(393,32039744336098754493218836),(395,2576175536713844369882087172718633),(397,140204712812706),(399,1108009767241474203),(400,32040039506532928642973762),(401,136904701305013),(410,122060220711095),(411,851279847053607069),(413,1139514621251829917),(417,34638173454356),(418,32989308690452),(419,9298203974172413575364),(427,2150170653798250262905154383044652),(429,56631157776391),(431,1148522920622260386),(432,140200551743650),(434,21104030009140724628202379155176013868),(437,1144045709810942134),(443,572025879132758064),(444,139104933036264),(446,20771337617170997999964174930765987844),(447,140204444541157),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(454,382851053470777349),(455,125908376952996),(456,8191322741613039239220),(457,1459221259950268420),(467,1031444175731146949),(468,1026937276964839556),(471,2150098843603716459575852614696964),(473,1468220762757849094),(474,1468229558850871302),(483,1108007568553976006),(485,1035945575865442438),(488,1794256),(489,1062975419496824969),(494,8560329696077518348423),(499,1491011),(501,1117012568382251128),(502,103912238432357),(504,67624193400852),(505,17114833124),(506,17114800297),(507,990388907281769675807300927506),(509,923326993851793540),(511,932334193106534532),(513,14499438108649581494276),(514,91813382119446),(515,981897982155833478),(522,4990005134145932253435518159478882),(523,1076480171736342663),(525,60480119504937),(531,247613699965983328697571246086),(535,819747499279196214),(537,1139536614101680168),(541,1121523315104153748),(542,1035950524204638342),(557,6936754980772325261457),(560,1842020080779714564),(562,4685941425714160517175),(563,1695889),(570,981902380739747986),(576,9335128966624020021405),(581,56627600605220),(585,563010433339228201),(591,309517654655852341339720425522),(592,9298280535366078922948),(593,32946955232168386186657838),(596,122060220711062),(599,105011884302439),(604,1117012568382750840),(605,52232909922324),(606,119860794867916),(607,1148555360443424943),(609,5071174397523272421231499501068471),(629,1148538315932745878),(645,16913375373),(648,4685968447862754230310),(650,3726688205987186515988),(655,8560329707622524969126),(656,136901278269492),(657,563007134804508708),(658,9445872513349582495932),(659,1153060609606721746),(660,1139527816062607517),(664,468430990323638319),(668,139654017433743),(675,8052379075887457752606388582162453),(676,77078245480481431733387414),(677,1044962114592628775),(679,9076838537839242395780),(680,47834460635158),(683,68723436593188),(686,1071984270166769830),(688,51682885427219),(711,9408979014756333183182),(712,810733704834072711),(717,70126220825214540153864254),(718,17181687953),(719,140203236384913),(720,12913148743044544585783),(723,4612231009511194042388),(728,68726255427661),(729,1139528365549494324),(730,307042076882518952194490089516),(735,2089209),(736,138554371571884),(745,13503584176538181550126),(748,810733704968315012),(749,140204712976591),(750,139654017630414),(751,9298203974172413362340),(752,139654017433774),(754,8560329651539981877303),(765,17181630671),(787,572025879065829424),(789,1187935),(792,1044953324942975138),(793,139104932765880),(801,8560316187478397616260),(802,15053110685878018850874),(804,9445872504553489522901),(808,235235810914848949929362112516),(809,1144052860663316666),(811,968372886065037364),(812,47455910003196924232007813),(818,14295474323),(819,140204712976546),(820,14631444686),(821,68726389776420),(822,1153060607123554492),(826,30225949706237499448532996),(827,8560329690578685386887),(828,572023680378134573),(829,8781690632659889864870),(835,140204713033943),(837,1076482920314036398),(838,139654890193118),(839,117110270566547),(841,17181688013),(842,8560320691625969123460),(849,8043748804970039877716),(850,1148555359906676919),(851,1769950938648330244),(852,1787965337157812228),(853,68725651447861),(854,1751958533056086060),(855,1823994134176776196),(856,3318039),(857,1842008532686258180),(858,7748447747163028619411),(859,2435150371610964312068),(860,262474118076930293647676858374),(861,3318025),(862,8389492795),(863,571987392802971689),(864,819754096751271988),(865,25994340335139282386731012),(866,8389484597),(867,74961960997161203802169446),(868,252566065286988412263367589892),(869,136904701313193),(871,2028451434957260068077355105665030),(872,3252517),(873,1035897741673021495),(874,138003139313814),(875,7932987261437885997188),(876,69827176153135),(878,3252519),(879,999903581418184846),(880,8560118008751278293127),(881,2576175536713622981926657091674158),(882,1769972931565568044),(883,122060220833975),(884,1783483730447679532),(885,76170886956420411942215844),(886,1819512527466643500),(887,1842030525603495980),(888,140204712845502),(889,14352044320389790793794),(890,1121527164602982598),(891,14794766178158820032578),(892,562979093835259945),(893,1130521714037350462),(894,572014334193680422),(895,118211795656861),(896,9372067512759690362932),(897,3252549),(898,3318085),(899,136904567070889),(900,122060220711091),(902,3252551),(903,3318087),(905,14942340130748496445506),(906,2028404387190916764624879892971526),(907,14610298737421724516418),(908,1121500773102297223),(909,468430992672481327),(910,1040457421158785193),(911,37782953658532082238308398),(912,74357129229031411410845828),(914,3318097),(916,3318109),(917,727940178971597763232290635782),(919,1148554259388268664),(920,3318111),(922,1121518367436087446),(926,114358941220999),(927,75264155693709997171663052),(929,1026900988382969956),(930,954843394345042004),(931,1134987379439861884),(932,68726255165485),(933,1139528367697477686),(934,7932924209393097015348),(935,13540387581146570522690),(936,1143994578694602878),(937,963850593599782998),(938,999919526551462038),(939,1153060609539612820),(940,68723637919785),(941,810728206269186100),(942,80274013601924),(944,824258248953725061),(945,1153060608130375884),(950,4685972933314735030276),(956,4990047236500343779694526687797298),(960,544992186539229222),(966,3984965149811403989012),(972,68723637919792),(976,544996034964398118),(977,131406069620886),(978,544992186538844167),(980,136903627784342),(981,140204511797431),(982,1031448572636463213),(983,68726255222835),(984,55528894382125),(985,9224493560170953719986),(987,140202431127709),(989,2097407),(991,309516142871230884815804071958),(992,1144032512986611838),(993,572013784303329321),(994,75264118773201899376074804),(995,4575260956874259316784),(996,69825901404230),(998,544994935452770340),(1000,139104932528297),(1004,8560320682276428357652),(1005,68726724976693),(1010,1108013067185733795),(1011,7748456756011550802067),(1017,64379137272142886410199076),(1023,345766600184131144211914600390511276654724),(1027,68723033915428),(1028,117108861206662),(1034,68725584339004),(1039,2150098844208105591415719610859524),(1041,2150098844208105591415721020260358),(1043,68915560935102388437680265),(1045,609136625549358428175966994583),(1046,14899642420),(1047,1135026966690889852),(1048,8560329705973257527462),(1049,9224371949235441213587),(1051,1116972980930379896),(1053,936828446482432135),(1054,572023680042573869),(1055,70125372274994847371280436),(1060,17614319690372888063741565640026431525),(1067,1823994136525709318),(1073,47831507435527),(1078,1148544913941799047),(1083,238718270792957957),(1085,2535603289865899420823979452481582),(1087,2097371),(1091,1035927977974374454),(1092,9076653869361651949718),(1093,68726389776452),(1094,69827377741886),(1095,51682885672982),(1096,127008023134415),(1097,56628540227631),(1098,69825297276990),(1099,69826370789398),(1100,8523332619641111781512),(1101,563009331076177940),(1102,46733271195701),(1103,46733271162933),(1104,1148536116574019782),(1105,3837386676579804168214),(1106,57180980633648),(1107,131401304367238),(1108,127556503347336),(1109,69827176489022),(1110,1153061708313116883),(1111,1044961021926711432),(1112,1144051210187161700),(1113,122609238179892),(1114,7932996266985524076596),(1115,16846069908),(1116,9445872513349582495892),(1117,34088551882774),(1118,66527366406229),(1119,117111143178387),(1120,846776246285262988),(1121,14430101654),(1122,117112082432133),(1123,117112082702469),(1124,1121531562716209321),(1125,495453140528439366),(1126,140754199969961),(1127,1148553160883421371),(1128,3763527634444456624148),(1129,140204444549304),(1130,140204713124072),(1131,544996034964226096),(1132,1148519072331514006),(1133,9445854497298516312116),(1134,9408839394920540651670),(1135,9076843046387410722982),(1136,127008023134358),(1137,2150098842696874520912291057254404),(1138,68723168157732),(1139,14295908557),(1140,207),(1141,64381941429492603098791988),(1142,69827377799260),(1143,14899929223),(1144,69827176415287),(1145,140754199945385),(1146,17114833084),(1147,1112492474403037332),(1149,30240126828564),(1150,139104999669869),(1151,136904768422071),(1152,136901547188393),(1153,262470492037476332793191841836),(1154,563016480653590596),(1155,846777897163399315),(1156,1044949475913932933),(1157,136905707946153),(1158,14430150804),(1159,9408695262688423854230),(1160,70125040170545079710187655),(1163,1153060609606459549),(1164,127557107761288),(1165,105015844151461),(1166,8781695141206178586793),(1167,9334881264245931221140),(1168,7010591510958125162646),(1169,117110337872035),(1171,9335079421529151479956),(1172,47834460618772),(1173,14430027926),(1174,950360688727212182),(1175,1139532766213980314),(1177,382843355748802580),(1178,17114800312),(1179,17181958352),(1181,14698586308),(1182,98531513050719486512644174),(1183,7932928714643804045462),(1184,69822679760934),(1185,463901001746030614),(1186,2097367),(1187,9076816018191502762162),(1188,139654890193111),(1189,9445881522749001547998),(1191,17614360195764021198591594200123359236),(1192,9298203974172413624516),(1193,981897982156128310),(1194,1139514621721690274),(1195,32989040255012),(1196,32040223973969267557703684),(1197,563007134804443172),(1198,1031424932129874068),(1199,1126021967331868829),(1200,1139538264443338957),(1201,76775349875225580002484390),(1202,4058752127206357917734),(1203,34088551882790),(1204,7674768858908179153032),(1206,463926291520200745),(1207,1076487318427582614),(1209,9076626847213997441172),(1210,9224412492627606724791),(1211,14027227188),(1212,3837377660034230853670),(1213,8043735294171023548500),(1214,75262642858011976906588310),(1215,9334881264245931221125),(1216,69827377856604),(1217,69822679785510),(1218,9187519006130528698534),(1219,68725181440053),(1220,55617339782618253926056023),(1221,1026920778988101686),(1222,833265998501306502),(1223,1148555905367113890),(1224,8389607469),(1225,68727664451629),(1227,135254628819094),(1228,68727664844892),(1229,70126147164337935236415580),(1230,59380607868976),(1231,74357498236005667501957255),(1232,32989040254996),(1233,81919790981188),(1234,846777897297813668),(1235,950363987329343654),(1236,10773389486384832880644),(1237,46732935602212),(1238,8449437548707872874653),(1239,1121496924677243028),(1240,631419546256301607894142754978),(1241,68726724927508),(1243,4612172464368527114300),(1244,631419546256306113692793381026),(1245,140202431103133),(1246,1121499673590669445),(1247,828761849185280148),(1248,46732801359908),(1249,1148554809681158351),(1250,127005875118215),(1251,1121499673590669476),(1252,140754468642964),(1253,1121500773102297238),(1254,9335097462319832473764),(1256,572008833883758630),(1257,495452590638030889),(1258,9224480046622621188243),(1259,108308070047826),(1260,918843738142515350),(1261,572016533216993328),(1262,105007051751446),(1263,30240126844950),(1264,45633423851542),(1266,8560320698775009263749),(1267,68727664902197),(1268,103364630315155),(1269,7674638263315883761806),(1270,4706086059295124778741283487916114),(1271,9224480046622218576019),(1272,936844939492425864),(1273,3837377684775725506565),(1276,120409140994196),(1277,1108007568553975958),(1278,76169374120719644240347284),(1280,69827176415279),(1281,69827377741879),(1282,1044961022799683717),(1283,7181320242),(1285,1761488),(1286,1112516666678870180),(1287,16846119120),(1289,47834259308599),(1290,119860593524892),(1291,486445941139071012),(1292,14295400517),(1293,141304157634687),(1294,126459139006569),(1295,463918594066391081),(1296,69827176489054),(1297,1121523316177813670),(1298,846771848238760081),(1299,29140078370836),(1301,135254628819142),(1302,1108003719121903763),(1303,118210789040275),(1304,1107986675685154966),(1305,495453140528439334),(1306,136905708314808),(1308,609126650177158998776142250116),(1310,139654017376430),(1311,67102135271651103778979985),(1313,7859141737249454227604),(1315,569516195697485668369336287366),(1316,69825901404198),(1317,563007134804615245),(1319,2097357),(1320,69827377872990),(1322,17181630672),(1323,17181663447),(1324,68727664844860),(1325,136904701681848),(1327,9076653868810755031091),(1328,69827377725500),(1331,846777897163235461),(1333,105014636109975),(1334,1035944471051493460),(1335,9076843046387410083975),(1336,136353402159224),(1337,626469297182805273467113865372),(1338,8560325195776425787526),(1339,101717040758837),(1340,140202162569366),(1341,74355727132375417770549383),(1342,96766755192968),(1343,16644817016),(1344,74961075454361527884324984),(1345,1135011021691650204),(1346,8449437547608159715461),(1347,68725181653069),(1348,307041169597790880169370075156),(1349,8523251547150365401238),(1350,1044962121102721159),(1351,1819512527802261548),(1352,572016533284118576),(1353,631424986976067842365201383472),(1354,999900284628361366),(1355,846767450192248965),(1356,1121514516997644423),(1357,97318457376933),(1358,1071978770998018193),(1359,792725353370058887),(1360,136348636741672),(1361,77380587539281739945459892),(1362,69827377872958),(1363,1130533264211607716),(1364,77380661402821424854696098),(1366,16711999672),(1367,16711606441),(1368,1035926878865449012),(1369,7859141737249454235781),(1370,76775312972715938335236246),(1371,1026919679208005684),(1373,1026920778719633462),(1374,1135032458745421929),(1376,98966516506685),(1377,136905774383158),(1378,17114833079),(1379,68726255165481),(1380,1044962121035686024),(1382,846777897163571333),(1383,1747442840008957956),(1385,68915708522567426263720084),(1386,4612172464368527310884),(1387,572023680378134576),(1389,69825297104943),(1390,9445881522749001416894),(1391,131398888128560),(1392,131407545172016),(1393,752191854459879465),(1394,1787965339640979460),(1395,454893802491289620),(1397,64079746868077093224218708),(1398,139104060145843),(1401,65894242622850078675615876),(1402,1135006070466060309),(1403,2109620692289712716714784967737380),(1404,3689691127350883926025),(1405,137453652074653),(1406,139102919516317),(1407,968371786755506323),(1408,69823015346224),(1409,118209647976595),(1410,47832917008403),(1411,4161200147),(1412,81919321194564),(1413,136354743525417),(1415,391851654649405462),(1416,3837138962656239214599),(1417,108307734503444),(1418,66527232188501),(1419,1026918033095172228),(1421,3837386691973973729321),(1422,117112082702493),(1423,140202162667727),(1424,69825968529475),(1426,3837377674879047172133),(1427,9334836216703174738065),(1428,16980582631),(1429,1144034165945630846),(1430,936845490053587077),(1431,1040432131183337622),(1432,14631444613),(1436,1139511872942481555),(1438,3136216737647807332357),(1439,9187519004480523124904),(1440,16912310332),(1441,69827377799228),(1442,1135007721545826428),(1443,9408965508355497582782),(1444,9335115454171709292638),(1445,69827176046639),(1446,69823915520293541906776200),(1447,9150431836806961201300),(1449,127008492937429),(1451,140204712902839),(1454,4612154448320146350157),(1455,7305658333200229924999),(1456,468430992672219143),(1458,486445391383175204),(1459,2535563671855448907461402672087084),(1460,68723168157716),(1461,1837514832556367876),(1462,97927603561242183510564868),(1463,105007051849766),(1464,486445941273698372),(1465,468429892825489444),(1468,8523595835),(1469,17114833118),(1470,441403896880578610),(1471,468430992873545735),(1472,4058752127205888040982),(1473,108312969494662),(1475,1026940575633997924),(1476,468429889805295621),(1477,127008023158934),(1478,38085258972461381534007340),(1479,68726724984891),(1481,9076766462650871070886),(1482,118207567093831),(1483,1108007568553697430),(1485,69826370846779),(1487,454892702778163205),(1489,9408695262138332397718),(1490,119688268305299409180672066),(1492,981902380337037398),(1494,1121531562514907305),(1495,468430992874070095),(1496,982955826990441485484213551110),(1497,1044962121573073032),(1498,75264044833085625088704680),(1499,130300517498933),(1500,17046528094),(1501,1148536114828992690),(1502,959367338091946117),(1503,262474119405294048980687765580),(1504,1130504673687797908),(1505,70126220933327874010955926),(1506,117110136283270),(1507,564557484106178380711255556244),(1508,7859209291242790887558),(1509,127557107327109),(1511,1044949476047986823),(1512,8560316187477793636484),(1513,69825297047574),(1515,127557309087877),(1516,8560316187478465282246),(1518,192422991355981),(1519,68726725271643),(1520,131407076245695),(1521,468430988847120391),(1522,112713230590085),(1524,8523395679379461947524),(1525,1035926878462746676),(1526,64382089111547529435299997),(1527,792713258406576263),(1529,9187523500931244531869),(1530,139654017458350),(1531,1818829),(1534,17614360195764928077450771906454241284),(1536,572013781216305193),(1537,140202431144134),(1538,1121524412534521910),(1539,1144034166146474110),(1540,105014568083478),(1543,17181688015),(1544,2097359),(1545,69827377815646),(1546,139104932782264),(1547,563010433540988976),(1548,262463237855265752722788368388),(1549,69825901322327),(1551,125355600846953),(1552,7010591510958125006983),(1553,98967322140813),(1554,69825901346878),(1555,999903581216825479),(1556,71335072983970160288530573),(1557,4058752127208572772435),(1559,1121526065091354820),(1561,1107989974287311011),(1562,9187519006128649724039),(1563,609136019573626447386241253544),(1564,572025878461669447),(1565,1044962121573073092),(1568,15369674962),(1569,1148557009711120606),(1570,1035925232349929606),(1572,59380540940324),(1573,126454307168361),(1574,5839020087),(1575,572025877991931983),(1576,7674638263316420632718),(1577,5704802357),(1578,9224480049372071608498),(1579,626467786025566774630070681732),(1580,81919455436868),(1581,14295908485),(1582,64383048373767858728108166),(1583,9187519006129790566568),(1584,65894242622850079749456006),(1585,1044961022799421573),(1587,92369446707305),(1588,14295474309),(1590,1818769),(1592,1148545463832297679),(1593,113812205592726),(1594,14315123785353289572356),(1595,15369674900),(1596,1071984270166999255),(1597,1144006672785547369),(1598,125908377288852),(1599,1040449725517054102),(1600,70126147164355531113824388),(1602,463904850170945558),(1603,4058752127206894788649),(1605,1044962121572974728),(1606,70125593703468927250366550),(1607,1062977070777933988),(1609,2097297),(1610,17181909223),(1611,8560050433308336906277),(1612,140204444664037),(1613,17114800360),(1614,1153060607123661005),(1615,140754200477925),(1616,69827176546359),(1617,140754200355045),(1621,140752388219025),(1622,1121518367436087431),(1623,1761415),(1624,46733808074805),(1626,9372022477312031572104),(1627,15369691349),(1628,631419546256495266526410383522),(1629,69822679760918),(1630,69822679785494),(1632,77380661420849021262217422),(1634,69827176489015),(1635,69827377815607),(1636,1108007568822427798),(1637,1112492474403037348),(1638,69824827285557),(1639,1062976521022226645),(1640,14430150861),(1641,5839044627),(1642,70126147096801536703266948),(1643,810740300024455220),(1644,1035920281392980070),(1645,138554371571901),(1646,69827377815614),(1648,4161241129),(1649,9445872513896787853474),(1651,1148518522240155798),(1652,130857387729111),(1653,14631444615),(1654,17181687889),(1655,7932955736241568268438),(1656,127008962322565),(1658,8121049129),(1659,3837206520499544596516),(1661,97318457409577),(1662,119860794368133),(1663,76775866388575340004229286),(1666,3689691126247949647876),(1667,981901280825409620),(1668,77078245444448234050519202),(1669,139654017433777),(1670,8523251547150365376678),(1671,9408911461862038323398),(1672,47832446959624),(1673,887308094182588581),(1674,727940178971584252433408524294),(1675,140754199961769),(1676,1040457421293019305),(1677,1071984270166843558),(1679,981897982156111924),(1681,855785096552456327),(1684,8560068465856640852101),(1685,563000534513369133),(1686,16040902799),(1687,391858251249393671),(1688,1468229559052197894),(1689,9335097462319832539309),(1691,950360688592978068),(1692,1067480668794552456),(1693,136351858475049),(1696,828762948495548566),(1699,8523726907),(1700,127008492937366),(1701,136904768413865),(1702,140754467790909),(1703,15906668685),(1704,9408979012556504359090),(1706,81917643235364),(1707,38085074455495893286748226),(1708,138003005079700),(1710,9371513495230343659596),(1711,468429893161033796),(1712,4464575966839121977352),(1714,16980582622),(1715,47832447107091),(1717,51682885427238),(1718,1148555359436914863),(1719,1148557009912447198),(1721,17181958351),(1722,619027450555899340452879679642),(1723,1040457421158686884),(1724,122060220457095),(1726,15503941847),(1727,69826371084375),(1728,572017629976780822),(1729,3763487110841554223108),(1730,2576128491667288936085707345477676),(1732,136904567087273),(1734,9187523484987318648886),(1735,252559716987521837668862312452),(1738,7047480483959836647565),(1740,138553096544380),(1743,262460819745340580137078677510),(1744,572017631654699070),(1746,139652608172158),(1747,495453140528029734),(1748,4058752127205888016406),(1749,122060220588179),(1751,116558701961237),(1752,130303739011220),(1753,32039965719555534293139522),(1754,2028404386586195586886435954900998),(1755,572024230133956687),(1756,32644834507263269157642261),(1758,8560329705974398263431),(1759,1035947774888738918),(1760,117111948624005),(1761,8191322743814277611670),(1762,47832917008437),(1764,51682885673015),(1767,887277854189723746),(1772,59380607877161),(1773,46732801130504),(1774,74357129229046807056924822),(1777,8389115949),(1778,96766755176584),(1782,3800484171886811750438),(1783,4685972946511357853718),(1787,1319612968828518444),(1789,792729751416569992),(1791,9408884439714383716527),(1792,71335183677961894102401192),(1793,101167217795220),(1795,819750800968704151),(1796,1842018981268070406),(1797,8707800064226497896593),(1798,8560181060245908717704),(1800,7342691439533838475398),(1801,1139536613564719249),(1803,819754093932625941),(1804,1130507972356915350),(1805,47833453936695),(1807,59243416400319521383055493),(1812,68726725238869),(1817,9372081032904891088950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753174 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x347a47cc12102a1 0x47c09a49138242 0x12ac2608610922b 0x11a424480b50172) (w 0x12c2492c50d0c42 0x123a498c1070c4a 0x4642d943d787ae 0x11346be8d1e8233)) (q (w 0x8d611a86969273 0x10e421a88ad1141 0xf1e30b83c6886b 0x78a450c5a51bb1) (w 0x13cc68f41e38b8a 0x46440048ad89da 0x14b208cc6550a42 0x33a4558494d95c6))) (q (q (w 0x33c407b496b8b86 0x2fc16f808312e3 0x11bc275861100b6 0x157c2ea89611a3e) (w 0xef4674850d0afa 0x148440085b30c3a 0x2012041c6470caa 0x16cc2e1896b0d0e)) (q (w 0x2fe32a85211002 0x1bc434d85fb17c1 0x20c2d982df8d0e 0x20e32a85211002) (w 0x14342be826b0abd 0x17742f08621077a 0x41c20a839089d7 0x17bc3f784e30c4a)))) (q (q (q (w 0x1a0c33e834b06a6 0x18940838ddc8723 0xd2c1a9819f0fde 0xef43fd81e30a8a) (w 0x225c32b44158756 0x133c20a84a901d6 0x2fc04188050722 0x195429088010b66)) (q (w 0xcd42d940838232 0x2fe32a85211002 0x3ac05f88970fdd 0x148440085b30952) (w 0x22d426780bf8caa 0x200404187f90b66 0x16ca19ac6550a42 0x200404187f9116a))) (q (q (w 0xc021c8c6550a42 0xbac5c9827d03d6 0x12b4279860f0c16 0x41c1a58625017e) (w 0xcd433983910d06 0x195429088010b66 0x367c0e88300817f 0x20f40cf804b05ce)) (q (w 0x2fc3fd87a10a7e 0xd2c1aa85ef020e 0xb24341867d16f2 0x1fe408c85b30ffa) (w 0x195429088010106 0xd4c34140bf866a 0x2fe19a80bf0fde 0x146c3ea838b1091))))) (q (q (q (q (w 0x2bdc25185850fea 0x17bc320855d1716 0x2de4478819f01d6 0x1ff43f889d117a6) (w 0x172c2e685c30ff2 0x16cc05f8ab1077a 0x20c08c87ef06a6 0x20e32a85211002)) (q (w 0x16cc05f8d491561 0x133c32a85211002 0x67c33d41198106 0x133c08c80eb05aa) (w 0x170c3f783530106 0x16cc05f8ab1077a 0x20e32a85211002 0x2fc55883bd1255))) (q (q (w 0x195429088010b66 0x20042d98083020e 0x24da041c6550a42 0x1d9c34d80bf88b2) (w 0xcd6270858e8233 0x20e04181191009 0x2161cc80850845 0x123208cc3c918fd)) (q (w 0xe461cd846d01b6 0xefc25488e71159 0x200a1ccc10508d2 0x38447544158106) (w 0x1cd405a83828b1f 0x163a1e3c3c7195a 0x20ea1ccc7870732 0x442c845dd80a6)))) (q (q (q (w 0x121c70884c48b23 0xe661cc890c898b 0x54c0a780951225 0x19ee04680a48caf) (w 0x252a39ac64d1981 0x191c3488ce304da 0x316c1e3890c8d23 0x9b42f043c788d2)) (q (w 0xe7436b8b8a907b 0x12b405e8136915b 0x60a05ec471145a 0x7a40f9855f079e) (w 0xf3e30a850d0b0e 0x982201c0cf0805 0x1be2130c3150472 0x1cf245ac9910be6))) (q (q (w 0x30a4211445588aa 0x23a426e882e8847 0x11f42088d0491d7 0x18c40e48f188fe) (w 0xf044cf49139072 0x11cc4a3492b8c46 0xd7c41e855a926f 0x188c26182c105b2)) (q (w 0xb7435a49478536 0xbc235ac29b0582 0x188c0e2815704da 0x10fc18a894682af) (w 0x1434311883105e2 0x181c10c80170536 0x30405d847108da 0xc5416c82c0928f)))))) (q (q (q (q (q (w 0xadc2ef43158536 0x14342618a8b0672 0x11c423686070432 0x251c2ad44c38182) (w 0x188c05d84c3062a 0x82c41843158a1a 0xa6c18a8611131e 0x87c00b86230a1a)) (q (w 0xaec2ef420b8432 0x82c35a80b51516 0xc7c3258319063a 0x188c10c83150c22) (w 0x194a105c29b0a1a 0x13ea18ac40118e2 0x1934350827d079a 0x184418a80190982))) (q (q (w 0x91c16289c70176 0x34cc297852d083a 0x188c0e282270322 0x82c00b829b0a1a) (w 0x1844344883c862b 0xa6c05a80bb05e2 0xc542ad8831087e 0xb1218ac6230a1a)) (q (w 0x91e0c8852d048e 0x91c11380fd02ad 0x143400b820b062a 0x7241ff420b8536) (w 0x318c51c855f04fa 0x82c14d850d0c46 0xc66286892a862b 0xc643a281d50ea5)))) (q (q (q (w 0xc5463182f30416 0x318c1c141d58a1a 0x15640b181c9062b 0x82c28686230ab6) (w 0x30c4aa8d74863f 0x354432385d706be 0xa6c2868d3303aa 0x24ac5c141d5863e)) (q (w 0xff42e089510a5a 0x188c4c7861108ea 0x754105829b0a1a 0xe4495838083ab) (w 0x14340c882470a5e 0x9f218fc20b0536 0x188c18c838307fe 0xc7c0ea820b0a1a))) (q (q (w 0xc520eac50d18c6 0x7140ab883100ba 0x82c14d850d03aa 0x27941c041d5825e) (w 0xe0c0ca83158a5e 0x14342ad85590392 0x188c0ea812f0416 0xc540ca80f68633)) (q (w 0x91c242852e862b 0x1a241af86110322 0x1740ab82f1147a 0x143418a81c91062) (w 0x754097820b0536 0x267a0abc3190c46 0x17020eac6230792 0xe94162852d0672))))) (q (q (q (q (w 0x14341c080391706 0x14bc0ca81f88633 0x71418f82270632 0xa6c311855f0fca) (w 0x14340ab81d50416 0x55e2be8157077a 0x82e09084dd0299 0xc660c8833f0589)) (q (w 0xc7e32984010bc1 0x3da104c6230411 0x1f7a19cc0d901be 0x14aa19fc7dd012e) (w 0x8c3fb4381874e 0x21621d2c7f51002 0x30ba1d3c84b012e 0x194a1e4c421083e))) (q (q (w 0x1b8a10fca3d043e 0x228452c85cd1496 0x193c65c43ff8c76 0x15ec18644218c0a) (w 0xb0414f80f6861b 0x1a42163c2c7032a 0x8bc32e44758d36 0xb52117c33106ea)) (q (w 0x47c0a8448581ea 0x130e2b68cd8823f 0x1a2a150c57f0541 0x14d418645df84da) (w 0x193e27186e6861b 0x163a329c4db16f5 0xa9c013458f81c6 0x1a2e34f88b88d13)))) (q (q (q (w 0x1d5a292c69f0a49 0x13c421a46b58d3e 0x13c63128b92886b 0x1a8a27bc4f711b9) (w 0x164c2da46a388a2 0x153e310854e8b6b 0x2612373c4531271 0xfe439f47578a1a)) (q (w 0x71e30a81c68e7f 0x21c23f2c5790fd5 0x2be42a848318ada 0x117423e8411022a) (w 0xc4c40c48a19252 0x256245cc3e7012e 0x22844478003085a 0x2c4c3ec48dd8aa2))) (q (q (w 0x24e6011856501a6 0xa5416080c71141 0x175c3bc83370516 0xeac63d8d0f0c36) (w 0x3d46e48a130166 0x335c0ab82ff085e 0x159422e8c671272 0x25c3f28629025e)) (q (w 0x307c261850d0a1e 0xa2c364442f8046 0x31c06880cb048e 0x206445c85c101ea) (w 0x1c740ab852d072e 0x21e40e885650316 0x2af4418850d0ada 0x2ad2261c023012e))))))) (q (q (q (q (q (q (w 0x1b3c145877999ce 0x126c07580f301de 0x22e468c81bf0756 0x143c261880315ea) (w 0x21e441c8abd1062 0x74404b845d0046 0x109c07988dc81df 0xabc49484110a2e)) (q (w 0x1aac40a8b410566 0x8c629832f01a6 0x109e21780ef012e 0x3ac07a815f1575) (w 0x15cc43044c3943a 0x167450d8d568a2f 0xe2423d84c9098e 0x1dcc03b84591132))) (q (q (w 0x10b41bd85170ae6 0x154444783ab099e 0x8c50e8ab70986 0x3bc314809708ba) (w 0x38ca261c427085e 0x1cec26b86730166 0x11ec26484c70dee 0xdec011856508ba)) (q (w 0x1544447842d099e 0x197a23dc0970c52 0x12c2f982d506de 0x32c23c8d830d92) (w 0x1c743f7831301a2 0xdec0e8847b0712 0x346429a888f085a 0x10bc07785510756)))) (q (q (q (w 0xb52189c4c3084e 0x1bdc025873b0b42 0xdec26484c706fa 0x257444389ed085a) (w 0x117406380d10196 0x154428780230aca 0x2372065c18b111e 0x24a423e84bb0822)) (q (w 0x223c1898beb0196 0x10bc077845d0046 0x32e261850f084e 0x257419b86e10671) (w 0x221c0c5825105e6 0x4bc2b28c4b17d6 0x17040638db081a3 0xe241cb87891252))) (q (q (w 0x62c38e81570a5a 0x3d4068850d0aca 0x8c2178427012e 0x6fc3bc40ef8986) (w 0xc4e151897084a3 0x3bc3f7892b04a2 0x3ac07a80d10a1a 0x10bc01185650196)) (q (w 0x3162065c4c3084e 0x21ac6bb82c50712 0x15b40c583250516 0x32c3fe8b41140e) (w 0x8c21784270986 0x13f2065c45d012e 0x154c4ea40d191d6 0x2efa077c3c10706))))) (q (q (q (q (w 0x137428042519772 0x48408e840686f7 0x109e10a8a8286fb 0x114c5e5862d14a9) (w 0x185c17c890a885f 0x18f425a865e88f3 0x11f6270847488f7 0x2144261c0971085)) (q (w 0x154e1a0813e8a2f 0x16862be839f0a5d 0x1884286857d11bd 0x115603f84548c5b) (w 0x12f627e8bf70979 0x1b2647487b709d2 0x284a365c2f90d95 0x1f2440745378a6e))) (q (q (w 0xc5c47646cf9036 0x25c0318844862f 0x141452b86a28dc3 0x1bde31288108d47) (w 0xc8238ec5b50bcd 0x1ec2a9473b8976 0x1de658180f70672 0x1a7c608811b09fd)) (q (w 0x46e42986e110de 0x46a3f2c44d1b7d 0x1b84437869f193a 0x14144298097108a) (w 0x214c370886f0d3e 0x20e634f89448237 0x13f244cc4e30235 0x1f9608d8afd0fca)))) (q (q (q (w 0x1f9426f84d91b7d 0x22645fb411b8236 0x10b461c411b8236 0x2266208821a8fcb) (w 0x22863f580630fb9 0x18c3a58ac5109d 0x59c3be48b98922 0x10d621a850291bb)) (q (w 0x237e270869d09fd 0x1fac07a89011031 0x32f440148eb90b6 0x20642b388670e0e) (w 0x352c438888500b2 0x1634556820f119a 0x216c42687eb10f2 0x9cc0fe405991d6))) (q (q (w 0x1e7458e8520841f 0x352c3008819199a 0x24d4442858d1216 0x16642d87eb00b2) (w 0x206236bc6d70959 0x185c48548cd8c9e 0x200a02cc7eb00b2 0x237442d82f9199a)) (q (w 0x1fac02c82f71032 0x1641fa888480b3 0x11ac6cc40598fd6 0xeba46ec43b0912) (w 0xa042ba8b8904f6 0x2374071879c84f7 0x1640e882c905f6 0x23ac642887091d7)))))) (q (q (q (q (q (w 0x23ae1a9805901ea 0x23ac42d86ff0f39 0x1640e882c905f6 0x23ae2df88848dff) (w 0xa9451a46ff8dfe 0x21c42e289d310ce 0x24d44428059155a 0x138c10b42a58dfe)) (q (w 0x74459f83bd0c16 0x250210bc2c900b2 0x171433f86ff8be6 0x1df2480c353034e) (w 0x3d444789398c56 0x2404438821710b6 0x23ac02c82a5109a 0xa9617a8972842f))) (q (q (w 0x1e342d18e0b01a1 0x1642ba847f0712 0x1df422e879d08b2 0x2fe34e80be8f1b) (w 0x1d1a3c6c78d10b5 0x1a3c63480d108aa 0x116410b88190f3a 0x1e363c6884d0efa)) (q (w 0xf2a475c56f1521 0xf8c1ec802f0306 0x242c383f908a6 0x29d4039877c928f) (w 0x244a384a10a1a 0x12863c688670b0e 0xf2a4a3c5c50611 0xf8c1ec844100da)))) (q (q (q (w 0x8dc3be8459014a 0x168c2998c23032e 0x7442868871128e 0x326c44282a700b2) (w 0x12843c688670b0e 0x1640e884a11902 0x1e344338587054e 0x1df422c80d08883)) (q (w 0x1e344338441072e 0x1df4622815a81a3 0x99c38c82e9168a 0x1f3c19e8337061e) (w 0xbd4556829b03a2 0x16410b88190c32 0x110606885210f3a 0x8dc1768a9f0ef9))) (q (q (w 0x241c5a287470482 0x11044de89a5176a 0xbd414d8a350f3a 0x1640e880d10a42) (w 0x34610b88190c32 0x2a640838a470f51 0x7443e782f5155a 0x110610b881900b2)) (q (w 0xe5c29985a30611 0xc262c38059105e 0xc243a383971211 0x265c6d58d99105e) (w 0x18641df810709c6 0x18c446f88850b8a 0x85c40c87cf0b0e 0x20bc1cb83d88613))))) (q (q (q (q (w 0x18c41848a2b1b32 0x206430c87cf0b0e 0x10bc3be4309842e 0x36ac6e1882f0e8e) (w 0x41c27189971186 0x219c6f6819f195e 0x85c40c86190612 0x16414084411006)) (q (w 0x1b5c1ec430981a2 0x9f46cc860b17ae 0x16041de8d7d0c62 0x85c40c86190f9e) (w 0xc2443843bf91be 0xf6a068c0d1077e 0xa6c4d788270076 0xee5eb858705ea))) (q (q (w 0x34457a8dc11099 0x206402c81d10076 0xee06880c7042e 0x2d1401d84590ef9) (w 0x25b201dc2171032 0x31dc24788670712 0x31c4018af5109a 0xa94184c05901a2)) (q (w 0x85c40c86190076 0x213201dc0d1018e 0x20641918af511ba 0x34606880c7042e) (w 0xa96068830910e1 0x28d42e288cb10cd 0xa9415482f5110a 0x21c42b7803b0756)))) (q (q (q (w 0x85c40c861901a2 0x69c451403b80b2 0x2fdc18840598ae2 0x85e2358c4081a3) (w 0xa9601d80cb1101 0x8d632681210469 0xaa6559860f118d 0x222184c29b127d)) (q (w 0xf82044c0e30682 0x15a45b843118776 0x924571855a877f 0x1a52217c57d0a1a) (w 0x27143b3444198d2 0x20c40186270ff6 0x31a43ad84410ff2 0x1f5414087870d1e))) (q (q (w 0x200464d8805155e 0x128631d89908883 0x2b3a318c4f516a5 0x5cc31e823f0de6) (w 0x15d456a89990cc2 0x118438841738b4a 0xfc1da84991712 0x163c25b814317be)) (q (w 0x1fc43fe8ac11b66 0xa0420a85a50aea 0x212428e41438fea 0xdd42f7863d04b6) (w 0x124c2158b8f14b2 0x16946ec8a4b0502 0x139427e423f8aea 0x11240a182591a3e)))))))) (q (q (q (q (q (q (q (w 0x5cc11f8db30966 0x292c14084930856 0x1fd431887f71bb2 0x15d420a85a50ff6) (w 0x13f20a1c7f10ffa 0x11dc1d284e10dce 0x1fec0a185750c52 0x376422485048287)) (q (w 0x15d431481430d42 0x50e20a85a50caa 0x2ab42c0844105f5 0x20043fa87fb03a2) (w 0xf045e741738286 0x28041b284928857 0x16fc27e8805099e 0xa0420a87f10ffa))) (q (q (w 0x14762c08c3a88c3 0x1a7431b87ab05f5 0x260432d88050c72 0x18c620a85a503a2) (w 0x18ec25086bd08c1 0x16fc3b3880508b2 0x20040b985810c62 0x1fec20a85a50286)) (q (w 0x240c3828b6c8287 0x20120b9c40b0dda 0x189c0a1440b8f76 0x102c230c281082a) (w 0xc0423088050d3a 0x5cc6ec440b83a2 0xefc11f83290662 0x17242e385a50aea)))) (q (q (q (w 0x5cc49a880082e7 0x2e2420587f10ffa 0x20142ba81430502 0x1054249841508c2) (w 0x2ac433f41738502 0xd4c0b987f914b6 0x74417d87ef0c76 0x5cc3fc423f8a42)) (q (w 0x8fc4028613146a 0x280a11fc1d105f6 0x1d9c29087ef0c56 0xefc05f8804877f) (w 0x133c50140bf8ece 0x1d6c1d1848e877f 0x199445984550b1e 0xe8e3c3882d0ece))) (q (q (w 0x345c3ea817311b5 0x102e05f86190d3a 0x1b8c2e58b670435 0x1b6433f888d0652) (w 0x86e31d8de306ea 0x195c4ec88a70de9 0x2012230cbf702a6 0x1ff4140840b0436)) (q (w 0xe8c3fa85210fe2 0xe8c55787d48747 0x1b0440240bf817e 0x102e64d8d4b0747) (w 0x102a1d1cc9b0745 0xe8a205c0bf0b1a 0x17a21d1c6290882 0x304c26984d10e3e))))) (q (q (q (q (w 0x1fc41aa834f1562 0x15bc14080bf0a42 0x110620587d50ff6 0x18642208c991009) (w 0x1f540b987f9047e 0xe5c21144418816 0x11844ec85a309f2 0x156c5b382dd0cb6)) (q (w 0x1ff42e185cb0dea 0x143449586190fe2 0x1f540b987f90af6 0x108e290863b1322) (w 0x29442698b670445 0x1ff44c884231afe 0xd5431d8ca30fe2 0xe8c3fa8787069e))) (q (q (w 0x8fc52d8c9b100a 0x11042bd834b0a42 0x102c3ea81730ff2 0x14dc16a40bf817e) (w 0x88e1a980f508ba 0x8fe05f89450fed 0x2fc3fb84e30f89 0x1c0411f869d100a)) (q (w 0x8fc34e80bf0fee 0xe7c03a83e2817f 0x7cc20c8532847f 0x7ce1cb891907b2) (w 0xe8e2f785071335 0x2544473819b19a9 0x1434124839b0afa 0x14d43ea81430ff2)))) (q (q (q (w 0x3a406587f5036a 0x1d6a0a1c0bf1002 0x1e1c63481430d1e 0x2fc40080cb0fea) (w 0x38a41908a508287 0x170c2d282251b6e 0x24743fc8ab70c76 0xef40ae85851006)) (q (w 0x1fd43f887fd0106 0x2fc40087f70732 0x1d9a0cdc8050286 0x344c0ec82370146) (w 0x28e3ea81691846 0x8a4182827716cd 0x17040f6865b0bd2 0x195421283f90b46))) (q (q (w 0x28c29641b58c76 0x2fc4008cd712a2 0x1ff432a8aa5036a 0x1fd466b87d50fe2) (w 0xfe405f88010732 0x17845fa8445082a 0x14340cf81c50a9a 0x50c3fb819b0b86)) (q (w 0x50c3fb862d100a 0x1fdc3fc8ce90ff2 0x28bc41f40a38286 0x5cc05141438dce) (w 0xf4a051c19b0faa 0x61c0fe8b4d047a 0x6fc68c857f1372 0xa8c07e8ce68337)))))) (q (q (q (q (q (w 0x339a0dac1bf0146 0x6fc2c2892b0c1a 0x1d9a0e2c1030146 0x6d40e2875b1a52) (w 0x1fda0dac585037e 0x133c25283ab093a 0x3ac2108d09123a 0x6fc2c289b11746)) (q (w 0x28c3d381b506be 0x1d9c01980a8838b 0x179c139844903fe 0xa843fc85a50bd2) (w 0x50a0ecc0bf074a 0x7142e181d9077a 0x6fc2c280831006 0x1fd20ecc0750012))) (q (q (w 0xa841d587f70aa2 0x2e8c0758d1902ba 0xd7c0df85851362 0x57605187a7036a) (w 0x5743ad80c118a9 0x2e8c210862310da 0xd7c0df85851362 0x57605187a7036a)) (q (w 0x67413980ab03fd 0x2adc2d281d90bd2 0x7142e1815d0ff2 0x20c4018585037e) (w 0x20e0da80bf1002 0x2ae04181730fa9 0x576113898f12e9 0x20c05f8cd71001)))) (q (q (q (w 0x10bc570852a833b 0xe94140857d0736 0x20c3ea8623033a 0x2ac3fc850d017e) (w 0x1fe42be81428157 0x20c3ea83bd02e6 0x155434b40838012 0x20c05541438962)) (q (w 0x1d343d38be88107 0x28c27a80ab0106 0x2d9c1d140838156 0x1e842a087e50ff2) (w 0xc040f581e10a8a 0xd5467782eb033e 0x33746a389910696 0x1fc43fe8ab10c76))) (q (q (w 0xe9408386250ff6 0x11dc400808317d6 0x28e3078415017e 0x2ae1b384f50a91) (w 0x189430380a3100a 0x2fac23b83a5020e 0x28e05f88010106 0x201460984cf0955)) (q (w 0x41c20a80a3040e 0x11dc5f583a50c4a 0x2fc40080830ff6 0x13fc2678a208147) (w 0x1a84401863b0ff6 0x20043fa83990b66 0x28c0418673017e 0x201436487868107))))) (q (q (q (q (w 0x20e05187f50106 0x13f2051c3510d59 0x20144bb817389d2 0x6d62008734833b) (w 0x71607a8def1ad5 0x1fbc20a86550405 0x2fc0ce86730106 0x293c43f8ba88107)) (q (w 0x676216853e817f 0x2ea20ecc57310a1 0x130a0f5c4db09ca 0x139c5c341fd80c6) (w 0x1fc636820389ba 0x89c18e895e840f 0x9de0a480930f7a 0x19fc21886d91205))) (q (q (w 0x2094430889d111a 0x18e419286ab0992 0x20cc09d886910ce 0x9dc11489bb125e) (w 0x4741038b870966 0x2ec0a480950696 0x36404180db1086 0x2ec22b84fc8177)) (q (w 0x74c4ab40bb8292 0x81c05d81368293 0x115c10140bb823a 0x53409d8261014a) (w 0x47410387bd0176 0x74e05a81368177 0x2ee08e82070176 0x74e08e820703a5)))) (q (q (q (w 0x14d422e8c4f04a1 0xbc417582f7039a 0x2194263880f0c32 0x102406586ab1406) (w 0x13a4101885110d2 0x36c05c884309c6 0xcec0418867026e 0x52c2678093066e)) (q (w 0x81c3de81d3029e 0x4ec05d811d0022 0x1d0a05dc207023a 0x4ee10180bb08aa) (w 0x6fc686819b028d 0x66e45683de828f 0x238a08cc11901ed 0xa9442641d3852a))) (q (q (w 0x36c07b425190b6 0x384462426181c2 0xbae65780f684ef 0x2bfa18ec4dd12bd) (w 0x36c08e89fb0c06 0x9dc07b439981fe 0xe6623488ef0732 0x17440d5824f04b9)) (q (w 0xf6a0d5c35904aa 0x3da127cb83005e 0x2132080c1090202 0x32c42742559bb6) (w 0x32c3dc425d90ba 0x32c3c743598f6a 0x32c68343a38f22 0x13c17343a59752))))))) (q (q (q (q (q (q (w 0x32c42243d380a2 0x8cc15943db90a6 0x102e069884487f3 0x214220ac6e110a5) (w 0x37943b441fd83fa 0x142c10a875703d2 0xa5c0c3852d047a 0x8f652d857b0a1a)) (q (w 0x60c29683a10b81 0x122214bc57b0a1a 0xcbc0b4846b1aaa 0x206452d82f90106) (w 0xe845db83808743 0xbe404188190c76 0x288c21f837f1036 0x15ec52d81e10ab6))) (q (q (w 0xe021bfc50d0c2a 0x3dc492866514e6 0xdfc074880d1b7a 0x784511855b087e) (w 0xbe42bd850d0c2a 0x18421bfc2a114b6 0x11a448680f70172 0x198c074880d1b7a)) (q (w 0xa841bf852d052e 0x328c2bd850d0c2a 0x2e611e8a5b05f2 0x14b420e869f0b81) (w 0x328c2bd850d0306 0x5843a5423d847a 0x296c11e81e10172 0xcbc15941618a1a)))) (q (q (q (w 0x8f40b481611032 0x20c05c880b1c2e 0x296a05cca5b05f2 0x4fa0b0c0b905f6) (w 0x10740c182bb056e 0x254a0f0c50b0b82 0x4e41e4812111d2 0x14b415d82b7027e)) (q (w 0x8f652d857b0a1a 0x1d5c2f08e0712dd 0x8f40f082150396 0x2e42bd850d0c2a) (w 0x1e24651869d14b6 0x2e6651869f02c2 0x620b0c3271139 0x143450241cb926e))) (q (q (w 0x3246da41e18af6 0x78407b423d855e 0x786286861513de 0xa5e32684730f65) (w 0x5740cb80c112f9 0x30bc0c185bb06be 0x37fc14b8019072e 0x55c2bd850d1386)) (q (w 0x170470040c18546 0x5766ff815c852f 0x2e0c15184710f65 0x7562bd850d03aa) (w 0x295a150c4ef0ea9 0xbc645435f8d3e 0x30bc0c18243032e 0xa5a1bfc57b02ae))))) (q (q (q (q (w 0x143463c4381842a 0x1a1451e43a18af6 0x38040ea82150daa 0x55c2bd850d0a5a) (w 0x85451e41d59946 0x1a7c64d829704fa 0x328c3d181d5083a 0x18541bf81070742)) (q (w 0x2e40ab857b0a1a 0x1844061815483ab 0xb64221844503c2 0x178418f8c3505ae) (w 0x85410c8a3d0eae 0x185434f829702ab 0x55c2bd8a5b0a1a 0x38020f0c41d1946))) (q (q (w 0x185434f81e102aa 0x15ec52d8ca30a1a 0x17cc4f3415582ae 0x328c34e815483c3) (w 0x28f434f838082ab 0xe5c1cf83830182 0x55416e8a2300ba 0x15ec09781570a1a)) (q (w 0x254202eca5b1946 0xbc2bd850d1a72 0x55c6178243032e 0x283c3d940c18306) (w 0xf341c1801908e6 0x4bc1cb839f0772 0x156c2ac81c905ae 0x296c34f80c100ba)))) (q (q (q (w 0x15ec28686151946 0xc4a02ec0b903aa 0xbdc09781471256 0x14342bd80b900ba) (w 0x2e62c18d4a80bb 0xcbc02e8b43101d 0x2ca440c82f90106 0x326c40d40c18172)) (q (w 0x363405c85830182 0x3da05cc5830a6a 0x33aa060cc690cca 0x304244843b08d6) (w 0x2e417d878901c6 0x55622b8504828f 0x2244254860b1055 0x1e220eac3c309be))) (q (q (w 0x13c20f81f9017a 0x254c1f0851d17ae 0x16046be81d509f2 0x18541de84ad094e) (w 0x203459f8c950c16 0x173443d41f98172 0x18ec24986bd0b96 0x131c26485a50502)) (q (w 0x206a10cc097054a 0x16942c08c9b1302 0x25c152805d101e 0x206c34e8c94852f) (w 0x202c0fc82970432 0x203c40983e7028e 0x2ab405c87d700ba 0x7e619886ee828f)))))) (q (q (q (q (q (w 0x2d0c31c87ab0fd9 0x2b1c19785a513ce 0xa5e22c842a8433 0x13f409d8bcb0405) (w 0x8643b9858108b2 0x4ee0a380b900ba 0x51c09d83230105 0x51e19181468277)) (q (w 0x20c101cac70f25 0x4ec05c805d0f0a 0x25c3c8405d828e 0x2ca401d40b98f1e) (w 0x5c43f9405d80ba 0x46608081188277 0x24b20a3c68f01ed 0x46608c80f70392))) (q (q (w 0x23820e4cac710b5 0x37c57542198c16 0x261c15242d78f1e 0x20c02e82d9812e) (w 0x18542c188c910ba 0x4f406187b285bb 0x142c1fe879f043e 0xadc15d8951068e)) (q (w 0x11dc6178183056a 0x2ab42c0885d012e 0x32d2061c30d0a1a 0x288c167826b00a2) (w 0x4f6286805d0592 0x89c260826f02a1 0x48c12380ef06d6 0x3dc595829f0396)))) (q (q (q (w 0x31c09e83c10772 0xe241cb879f1252 0x14341868c630186 0xb743e982c90c2a) (w 0x30e2c0805d10ba 0x3572077c2810925 0x3d424c85b11c52 0x25c15285a508ba)) (q (w 0x117407a8499085a 0x30c434805d10ba 0x117402e80f50936 0x2a1c48140c390ba) (w 0x20c16c885c8247 0x1d42061c05d0186 0x2f5c1f0806f0016 0xef42c08d7d1b4a))) (q (q (w 0x2f43cf41838186 0xf8420f804f0ea2 0x13e4595851d17ae 0x32542c08d7d03aa) (w 0x2cfc30584a711c2 0x185402e82c90306 0x1dfa05ec0c3077a 0x36941f140c380ee)) (q (w 0xf0407b839d1276 0x30c05e884f0b02 0x7044b181fe8307 0xf841ef839d01ee) (w 0x213c2c080050306 0x1e7a0c1c0c3017a 0x2f442781830cca 0xb2415e82fa8307))))) (q (q (q (q (w 0x18542c086350306 0x60e02e80bd109e 0x72e039806d0ea1 0x22a2123c581052d) (w 0x160412380f7073a 0x1dfc0c180bd109e 0x2f40e5877e817b 0x105c1f040bd8306)) (q (w 0x7040c1c3df0aba 0x72e06083c100de 0x1aba098c24d0261 0x1ec454780f9004a) (w 0xb4c6b382ad055e 0xa3416483e712ce 0x129c2678682804b 0xef42ae85c306a6))) (q (q (w 0x2f0a07cc05d0c2a 0x32f44c180eb033e 0x3e630580f8848f 0xf9c60b85cd062d) (w 0x9362ba82810592 0xf9c16881d305a9 0xc945a141d38592 0xa5e235848884d7)) (q (w 0xad62d28a19136d 0x2cfa15bca6f1519 0x86602e82c90432 0x54215dc6990d21) (w 0x116a167c09306d2 0x4741678307066e 0x1f418342dd81b2 0x101a186c2cf026a)))) (q (q (q (w 0x4f437a4313802a 0x934428413d8b02 0x1f7c4208855027a 0x93218bc05d017a) (w 0xc944f4424d90aa 0x318c1c1835319c2 0xce412688510a1a 0x2f43c883170782)) (q (w 0x1ee442087df1936 0x9442c086cb00ba 0x2141fd424d9652 0x142c1be811d08a6) (w 0x3384192813f0272 0x4bc1dc83c10672 0x2cc45eb408586a6 0x2f641df8bf6862f))) (q (q (w 0x48418b80f719d6 0xc7e08e805d0b02 0x1cfc0a5883d0ab9 0x33ac027804d00a2) (w 0x1362c0831717a2 0x1e45e3826b0175 0x2f440268339070e 0x182c18f831d062e)) (q (w 0x4f40e386050c1a 0x944365805d010a 0x20c5948581017a 0x1e3c3cb821a809b) (w 0xa041a982c907ce 0x934594825100ba 0x13602680bd0106 0x13f4042c4590ec9))))))))) (q (q (q (q (q (q (q (q (w 0x223c18fc4cf0437 0x3d4365804d0fba 0x13602e8083049a 0x4f62c0813d17b1) (w 0x13664a869d0099 0x342c2f0826f0149 0x263413480a4849b 0x1e4126855d1c0e)) (q (w 0xf8409e841f009e 0x75427c83170a3a 0x182c2538c9b1afa 0x13459f83bd0432) (w 0x3254365805d0592 0x20c30a85810c6a 0x3dc1e88014809b 0x231c47384f9057a))) (q (q (w 0x13f422c875e80f3 0x1e424480e3027b 0x1e60418c95009a 0x32820eac2bd01ed) (w 0x1442ae85c30c76 0x11341dc83e103aa 0x2ca401d88c700f2 0x1742c08c9b017a)) (q (w 0xe1203cc083009a 0x185415b843b01ca 0x396236860b0b02 0x114c2268ceb18c1) (w 0x11ac23680e503ab 0x134041812f00f2 0x3e0078af2809b 0x13e027805b0305)))) (q (q (q (w 0x29c050823b0115 0x1e62d48a1680b7 0xc82045c0190625 0x10c419040e58c82) (w 0x86626489988307 0x1c7a007c015001d 0x1ae44a0423b8b96 0x2fd4601808a849b)) (q (w 0xf3c0dd83e10872 0x317c674862d03e6 0x160402e82c9077a 0x7a417d41f394b6) (w 0x110c21b855d07c2 0x17402682a70592 0xef425385810c6a 0x326c05e426f8c2a))) (q (q (w 0x1746e2805d06a6 0x2102189c04d0b02 0x1341978313113e 0xc4e594803b00ba) (w 0x85c2ae87ff0bc1 0xf040e0806f0802 0x72e63480c10396 0xa9c0e58ccd0f21)) (q (w 0x1342c08c9b017a 0xc4c55682fb00ba 0x134153805d0592 0x11a4137808a8397) (w 0x3e2137cd7d19a2 0xbec0e380bd03d2 0xb2430a86351936 0x2f4402682a700ba))))) (q (q (q (q (w 0x35f418b81f304de 0x1362c081cb077a 0x17619980ad0cb9 0x1be44d085470dd1) (w 0x2b614682c907ce 0x2f627084350669 0x1e7a07cc2f90105 0xfd402687951826)) (q (w 0x1e520e3c03b099e 0x24441f041cb998e 0xaa415e80f700de 0x2174344884f000a) (w 0xbe4479847909f2 0x36320f4c87d0b1a 0x163401d84cf1826 0x7cc47f881a83e7))) (q (q (w 0x206a0f9c58d07ea 0x7cc17b88111826 0xec1fa84cf009a 0x9be501886883e7) (w 0x133c2b38c1303d1 0x7a4501887283d3 0x134041870704de 0x127a0f4c4cf07ea)) (q (w 0x21cc2b385a5051a 0x29f2137c32f009a 0x9cc0ff877f00ae 0x103414442a980de) (w 0x18f415485e90bda 0x3044f386610d7a 0x5a40bb826f109e 0x280c43985670cd6)))) (q (q (q (w 0xb241f3804d0b4a 0x2172144c32f0b1a 0xaa61fa82d909c6 0xaa44278005071d) (w 0x7cc0f4828910d2 0x71c1fa84cf0076 0x34c63b88448553 0x331c4d0885f018e)) (q (w 0x7a419782890552 0xec26783f5009a 0x2fa0e3c1f3038e 0x333442740bf89ce) (w 0x2fc04b85271016 0x20c2fe86010c2e 0x163455788f30c5e 0x2fe1fa81c70d3e))) (q (q (w 0x10b449e870d1749 0x7a62168320838f 0x9c383856710d1 0x13443982d90106) (w 0x1dfa0f9c3f510fa 0x16341f1828988b2 0xf3451542a987ea 0x8fc3e042fb9b4a)) (q (w 0x265c01d826f10d2 0x20c30b858d06be 0x9bc01d423f88f2 0xe5c43484fb0d3e) (w 0x11e4041823f1656 0xf841db861705f6 0x213c2c6861705f6 0x8fc0f9885c847f)))))) (q (q (q (q (q (w 0xaa41fa80bf109e 0xec34f84fa83e7 0xa2402688731116 0xe240f9839b10d2) (w 0x30c1fa80bf0552 0x1ebc24f40c387ea 0x352c40d41f38b4a 0x30e2c683f50186)) (q (w 0x2924313819f041d 0x217c663880e841f 0x11c407f84aa847f 0x9be636876881ff) (w 0x26844084289998e 0xcbc069804d0512 0xec55780c3017e 0x1a22154c0bf1aca))) (q (q (w 0xbee2b38cc71026 0x21844078223004d 0x36fa013c08305f6 0x1e5418e8bf711d2) (w 0x159c0e34027804e 0x142447685c50f92 0x214442a88531826 0xec2fe8601004e)) (q (w 0x2abc3e8890b07ce 0x20c17c870708f2 0x30c05f804d0552 0x202c663803a804f) (w 0x211417c8aaf0fa2 0x5a410741c7809a 0x16343e8803b0cd6 0x88e666880a841f)))) (q (q (q (w 0x134422820f05ee 0x88a154c1c70106 0x20c15488431b12 0x83c42141c7838e) (w 0x331c40582f71b12 0x210430b83790076 0x1340138845038e 0xf1a013c0c30b1a)) (q (w 0x11b40ea41c7825e 0x85c62083e3041f 0xbe45f942a98736 0x333442942f98b1a) (w 0x325c33542fb998e 0xbec4088a490c4e 0xaa417c8083047e 0x31a433280f700de))) (q (q (w 0x30c026812f027a 0x163401381c7155e 0x303c0454027817e 0x359401d40c38d26) (w 0xc42013c0bf004e 0x312205fc08b19d6 0x122a0e3c5a902ee 0xd34051423f834e)) (q (w 0x24c143813e8147 0xe401880350152 0xff43b1403180f6 0x184c26d81b4806b) (w 0x3ac45d41b5809a 0xbe65668082850f 0x85c620820f09f9 0x36a429d82ca841f))))) (q (q (q (q (w 0x171451084651856 0x110c2ef42cb81ea 0x17d428a89c085f7 0x333a189c0d30bee) (w 0x168c2d287e10a1a 0xcd621283b28647 0xcbc071c0e30105 0x272c04143478f0a)) (q (w 0x2c7c30384be86bf 0xa7e14f808286d7 0xdfe43c8063108d 0x119444b853d0389) (w 0x15b404b884501ea 0x9ea0e2c097108a 0x194442187dd00ce 0x161426882930096))) (q (q (w 0xb4416a8b050afa 0xd4c0598bd3161e 0x2ce07a8847103a 0xaba0e2c097038a) (w 0x20c19686db0806 0xd541798d9f035e 0x1bf461289890be6 0x7441ad856d1442)) (q (w 0x5c46cf41af96f2 0x15a451987cd0532 0x367c6d3823c84f7 0x8f442b8822847b) (w 0xdb456b423d8532 0x7bc40e856d047a 0x33341aa834f04f6 0xdb446b427b908e)))) (q (q (q (w 0x3614251840f047a 0x15b40f78d7f09a6 0x8f66668355069e 0x8f44c481af0601) (w 0xa9c314827b0ada 0x33344058847103a 0x35fc2d78716835f 0x10b41d888b90d52)) (q (w 0x126424d87bf04aa 0xa44067810d0226 0xab44ab82b30bf2 0xcb4423881d0466) (w 0x3a44228a6d0cf2 0x4360b38841054e 0x309211ec45712f5 0x3a44228a6d035e))) (q (q (w 0x154a074c10d054e 0x1cf407480830672 0x119c045807f099e 0x13a442784e31082) (w 0x8f4282869f1096 0x20a074cc6d09ba 0x63c041410d867a 0x6be15f8082831f)) (q (w 0x20a12ac2c30105 0x2224041427b85de 0xafe16080828533 0x20a160c2f50105) (w 0x230404142c3858a 0x39e15380e6858b 0x20a06fc0df0105 0x37404140d981b2))))))) (q (q (q (q (q (q (w 0xae615c808281bb 0x20a0c4c1890105 0xa6c04142d185e6 0xa7614e80828537) (w 0x20a0c5c18b0105 0x65404141918322 0xbbe1538300832b 0x65a179c2a705f9)) (q (w 0xd040414197854e 0xbf648f808285eb 0x20a180c9a50105 0x25cc041433d938e) (w 0xd6e4bf80828683 0x20a19bc3370105 0x26fc041436d94ce 0xe1e4fe80828703))) (q (q (w 0x20a1c7c9550105 0x2a14041426784ce 0xe865818082873b 0x20a1d8c8270105) (w 0x2fb404143b7969e 0xf0e5e28082877f 0x20a1e4c9170105 0x2a6404143cd95a6)) (q (w 0xfd662e8082879f 0x20a200c9ad0105 0x2f2404144079486 0x10665de8082882f) (w 0x20a20ecccb0105 0x57c04144219516 0xc1e183808282bf 0x20a211c9070105)))) (q (q (q (w 0x380c041442591ee 0x10be29480828857 0x315a218c9270105 0x34cc0414435854e) (w 0x10ee59c8082886f 0x4a221fcc630105 0xa3c0414129854e 0x11061538aa2851f)) (q (w 0x1762222c9230105 0xaf40414453854e 0x35e15380d6857b 0x2bd222dc8bf0105) (w 0xc54041445d854e 0xc6618c8082862b 0x164219cc3390105 0xb1c04142a7854e))) (q (q (w 0x55e0ab8082858f 0x20a230c5530105 0x2f0404143098612 0x11ce69b808288cb) (w 0x20a23cc7610105 0x224041448b8ef2 0x124e46380828113 0x20a16bc2d70105)) (q (w 0xc3404142dd85ba 0x20e58e8082861b 0x127e425804d1089 0x10d4250c50d0b41) (w 0x10d66bb850d0afa 0x18ec33f81831119 0x35459e82b28307 0x12960b582b281ab))))) (q (q (q (q (w 0x12b608180fd0ea5 0x1c7a258c0cf10ed 0x2d2c11644c188f6 0x36dc2f48bdf060a) (w 0x8945288aa503da 0x2f43a5422d8c76 0x130e32387aa860b 0x136e24f809710a5)) (q (w 0x13a46b785c313a6 0x9c026833f0a2e 0xc1405e803b0d6a 0x327c01d86b50986) (w 0x2f6026869d0c26 0x4bc1d3861d08f9 0x2f4440869b1392 0x9643978a7e817b))) (q (q (w 0x6d46b9808a860b 0x6d612c83050d3a 0x240a182c44d0cd1 0x16947148b6716ba) (w 0xcdc5128306867f 0x205c1d68a12889b 0x994684833f10de 0x113410a824b1ada)) (q (w 0x18e42f8816710b2 0x21d44ad8a5902da 0xb7422c8a81106a 0x43c51f447d89d2) (w 0x113409f821500f6 0x11f419283cd05fe 0x2b1c585812f0d7a 0x21942d287e90f36)))) (q (q (q (w 0x13a40da884b017a 0x28205ec5bf0ef6 0xe8417541b580e6 0x97c13480a685ff) (w 0x12e42824269866e 0x31f21e6c5fb14ae 0x14c20b83150c16 0x14e22d83d907c6)) (q (w 0x2f5a0fcc32903f1 0x29ac39086970a9a 0x11c430384a91af2 0xc561de8621094e) (w 0xb3e18682cf066d 0x16942d68df71351 0x105e0bb866a861b 0xf64153802d0705))) (q (q (w 0xaa463b846d03aa 0xb610b8c410736 0x75663480db07f5 0x12a400b84c50031) (w 0x316c22980e71186 0x39e66884690bfa 0x3322153c5c5112d 0x230c00c84d901ce)) (q (w 0x334400882bd016a 0x11a462d80f6816b 0xbaa05ac0b5195e 0x122405a80db18d2) (w 0x23b442f40b588d2 0xb2a06dc87110e6 0x47407b40e78ada 0x39c0598844857b)))))) (q (q (q (q (q (w 0x1dba059c8410c76 0x216a073c0b302ce 0xa92165c84d119a 0x180c12a42a5812e) (w 0xe0e1d1879a85d7 0xc94197867110b5 0xbb44f3829a88b7 0x171431d8a33033e)) (q (w 0x28c63a447d8b4a 0x129e1c48e1e8147 0x95e12b825b12cd 0x198431f85a502fd) (w 0x3a25cc65f1a56 0x1a82007c46d08d6 0x119c0b9808b1c26 0x1dec10b83051926))) (q (q (w 0x1cc07b446b8f36 0xcdc0c783b68987 0x136615288a0898b 0x1d9226fc30509f9) (w 0x3c244446788ce 0x304c3f144e584b2 0x7b427d8323099e 0x18a40b987ed0d42)) (q (w 0x119c272834700c6 0x21405a87df09b2 0x5ce0c782c2810b 0xaea0c7c1910585) (w 0x18641bc42bb8c26 0xc1428243238b0e 0x119e34f8347806a 0x10ce21980850fd2)))) (q (q (q (w 0x1fb226cc4e90435 0x1343f184d91826 0x10cc3f5821b099e 0x17a2042c0850fd2) (w 0xcb413f82ad0466 0x10ce0258d9e855b 0x327a193c3270689 0x2a4a26cc6170d3e)) (q (w 0x16b413f83610c72 0x326213fc2291322 0x193457d44e58c26 0x13e61aa8ada89eb) (w 0x13ee03d80df027d 0xc52115c22b12ad 0xc566be84e1060a 0x1b942f7870b1279))) (q (q (w 0x22ea283cb9b0cfe 0xb0a023c967008e 0x138c10d450b9346 0x14561828a0a8437) (w 0x1af41708db7067d 0x145e2d2863b1322 0x1a1c37884810ce1 0x304c15244818d36)) (q (w 0x14742df87ec8a3b 0x1fa402687e3063e 0x1f7c04287dd0196 0x13845bd40858436) (w 0xc7e2738caa8437 0x363a28ec0470d71 0x1acc5b54521808e 0x108c17c88368a53))))) (q (q (q (q (w 0xa6c3e58d41066e 0x11e229bc2d11a46 0x11e629b810f01be 0x8946a383551b09) (w 0x26442e28cdd1826 0xd8c67742258c76 0x1442084c1090386 0xcbc0f945378b8a)) (q (w 0x213c04b885c83e7 0x202c065880c8a7b 0x151e1de81328a8b 0x25e3b780970ee1) (w 0x134429856f0a6d 0x554045454986a6 0x1dc418f8323006a 0x13a415d41558d3e))) (q (q (w 0x69c2a4885d0f72 0x2034042804d10a6 0x54a0aac02702aa 0x81404242bb80ae) (w 0x62e0c58084840b 0x212191c609057d 0x15e40114549975a 0x154e2d288428aa3)) (q (w 0x259a100c2010109 0x103c07241318262 0x25e416681dc81cb 0x6dc19b42cd82e2) (w 0xb4414d8c3305d2 0xb3c03981e4836f 0xbe42138c368ab3 0xce409f457b8536)))) (q (q (q (w 0x187c11a84de8b03 0x4f22c1c36709d2 0x124a09ec58309d2 0x3bc2e186a50c0e) (w 0x55c3c9879d0706 0x13a414d820901ee 0xa3c042804d158a 0x89a249c13d06ce)) (q (w 0x26c467824b098a 0x3bc35e899d0b86 0x21414086730b4a 0x210a04dc61f04fe) (w 0x32c67a809b18d2 0x13409781570a6a 0x13a419c828f010a 0x26e14d83670412))) (q (q (w 0x2f213fcd6d0899 0xce414781570136 0x26e14d83670412 0x33f40188d5904fd) (w 0x13a4128877d0f6e 0x2c2c04d4031825e 0xc40428157009a 0xa3c14d82090672)) (q (w 0x1dc2018cac506ce 0x124c19c80310ab2 0x41c07e812f01ee 0xa6c27483670412) (w 0x96400c4031827a 0x124c1c18127016e 0x4f4274804d029e 0xc41b3875f03ea)))))))) (q (q (q (q (q (q (w 0xa6c6738163062a 0x6609e803102be 0xce408e817301ed 0x58c0a78117066e) (w 0x8245978ce709d2 0x4f4018829b06ce 0x32c3b740198032 0xd02018c7710ef6)) (q (w 0x40c610409b8c32 0x123417583631706 0x38c22283bf0d1e 0x27c205bc6010536) (w 0x1dbc11e807b005e 0x3f408180cb0e8a 0xcc32c8030817b 0x3f405e8753005e))) (q (q (w 0x75a05ec6290206 0x67c2b8888d06e2 0x2a541738085099e 0x5a418780bd1242) (w 0xe042158251066e 0xa6c17e842505d6 0xf6c30085fd063a 0x6405b825d0c46)) (q (w 0x32c16b40bd8c4a 0x1d4a093c103095a 0x20ea09ec2d70196 0x52c00a812d08ae) (w 0xc74171805103ea 0x5604686010bfa 0x1f40a7c4590e79 0x54173830f02c7)))) (q (q (q (w 0x49c09e80130062 0x2dc05e80df01b2 0x20ea05bc6290c4a 0xb143a2810314f6) (w 0xa6c13d810d00fa 0xdb40f28134817b 0x4d61f6812780f6 0xb5c3a2839d1086)) (q (w 0xc3c14c810301fa 0x3a4128863b017a 0xa6205ec29b0f6a 0x944187863b026a) (w 0xe741ad827b10a2 0x4d63dc829b01be 0x108c3a980511075 0x99c187833700fa))) (q (q (w 0x4d4256829905da 0xa6c05e80cb0f72 0x18a412e803108b2 0x101a05ec019016e) (w 0xefc15f8363036e 0xa6c05e80e3088a 0x28e425440bd816e 0x28c414c830f04f6)) (q (w 0x2f408384e30742 0xaa05bc29b016e 0x3dc015c09308b2 0x2f607e810304be) (w 0xe7403d83b10141 0x43c1f5847901be 0x269c2fe8619063a 0xd8c04980bd05d2))))) (q (q (q (q (w 0x37c09340a18536 0x3f4081833701ee 0x28605b80a1025e 0xc3c174819f1491) (w 0x37c1ce827b0ee6 0x18643ae8775001a 0x1dfc08180fd009a 0x6414d80a10ef6)) (q (w 0x11f4152400d816e 0x2141e7856b0ee2 0x1dbc3ae8773037a 0x37c07180d90802) (w 0x1dd451882ed061e 0x13430c835f0136 0x6414d877b0efe 0x27a050c00d016e))) (q (q (w 0x15c0de8a9b1b2a 0x36406f80f700a2 0xbb41338337067a 0x18641af809b1462) (w 0x26e050800d0536 0xcdc13d8423106d 0x27e3e58363061e 0x31143f3802b106d)) (q (w 0xb9c23c8601039a 0xce404f82990842 0x5413484248057 0x5614c82e707a6) (w 0x7ec4f58b17035d 0xd8c18783370802 0x23410583eb002a 0x26c3e5802b0012)))) (q (q (q (w 0xa6c05b800d0142 0x29448d8300801b 0x5342738a150102 0xc3c08180110256) (w 0x46046835d0026 0xbb420e823718a1 0x441fe805b00a2 0xc3c08180090536)) (q (w 0x292004c08d0026 0x11640048239048a 0x4c187875f011a 0x239c50a4009801a) (w 0x54c27384dd0746 0x1804312879b00ae 0x2414c835f05ce 0xfd2004c00d0206))) (q (q (w 0x7341d184270786 0xa641738a470c4a 0xf0c20340118f06 0x74400881070746) (w 0x6a008c6550536 0x41c07e83a30832 0x6c09283488027 0xf0c20c8381084a)) (q (w 0xa6430086250746 0x212009c29b0026 0x4632a80130022 0x3f400d826b05f1) (w 0x440ab84210f26 0x343cf80090536 0x18c1d140118032 0x41c14c40138f22)))))) (q (q (q (q (q (w 0x443ce80130c4a 0x36ac00d4011801a 0x1e0c14d838f05f2 0x1e4c2bb8516802b) (w 0x1e2c04281cd02ae 0x33743ca401b8f2e 0x543ce801b02be 0x138c32783090f1e)) (q (w 0xe1a00ac3630696 0x6e1d180130786 0x4400d81070029 0x3400c829b0f3e) (w 0x12bc2bd40118012 0x99c0e640158f2a 0xea00dc29b05da 0x5630c804d002a))) (q (q (w 0x312015c6330171 0x1864026801b002a 0x84200ac02b004e 0xc2400d8d89033e) (w 0x1e7c3ca8015020e 0x443cd804d0c32 0x2600c800d0012 0x351c1aa836f0981)) (q (w 0x171466e8a2115ae 0x145c3c981570f2a 0x2142bc828106ee 0x18ec3cb878b05a2) (w 0x1e6c00c879f0f1e 0x3632780090582 0x3bc1ff836f1119 0x55c3c9857714b2)))) (q (q (q (w 0x1e2c16880850f2a 0x343c8863b0f2e 0xb043cd80190f3e 0x15c411240118012) (w 0x21400687910022 0x1e7c3cb878b05a2 0x24160879b0032 0x1e740b38012801b)) (q (w 0xb043cd875f001a 0xf14223400d8012 0xce422485c30132 0x36c46ec85e90116) (w 0x2bf414085a30b7a 0xb6c1a586fa8023 0x122c03e85dc802b 0x5457e877f180e))) (q (q (w 0x3427186071262 0x19ba00ac0090032 0x2142bc80150022 0x138c00482f505a2) (w 0xb042718a7f001a 0xc6404440118012 0x53c19c401581c6 0x440188b2700fa)) (q (w 0x5410a80090582 0x33ba008c29b001a 0x6e08184e30576 0xce400d81630061) (w 0x1cf2013c29b0862 0x6c1ea803100fa 0x2a9c3028339139a 0x5640c885b90632))))) (q (w 0x85400a8011004e 0x2416082d10536 0x16dc5a44011801a 0x133c26e80cb1752) (w 0x7d451f80e90b8a 0xc3c01883a70a7a 0x2b 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,139649050722388),(3,1805979735667294212),(4,12349530164),(5,15503909011),(6,12282200116),(7,117112150016204),(8,1139511322649837620),(9,139102583488633),(10,23204159874493859428221798544642241892207824126055),(12,17114259508),(15,468400752277233669),(17,66527433515093),(18,32040260853936719080628262),(21,1139547609285197980),(22,8560320691624761065525),(24,136353804877968),(26,140754468765915),(27,86321596096652),(29,16913473660),(30,623991905946860888497117528197),(35,34088551882759),(38,2040039),(39,8560329701575210754183),(41,70126147105815334101467188),(44,4464575975085928947734),(46,563017027187785773),(49,139102516093015),(60,468429890006655012),(65,117112082505780),(66,1376296),(67,74961001721437225405808760),(68,1139536064345776180),(69,14631420108),(71,17614035657403322253988199937570127876),(75,139102583947408),(78,113260906021007),(81,262473513798528459466831339524),(85,77078245480481431263568022),(86,309517048569435384261571362857),(87,88255274419400942389723140),(88,1819524076835520565),(89,64685353340895793970315319),(90,1761493),(92,139102583947420),(93,1026907036569444452),(95,1044954974008705159),(96,14295474310),(97,17181688026),(101,8120885333),(104,999918978473713826),(106,46733271146501),(107,9297933718607117778997),(108,86321663205428),(109,9372081023009688436828),(110,117107988783156),(111,86321663090740),(113,117108525670452),(114,2576170585860566069520446570217538),(115,7821991513133123534903),(116,1139527264494559316),(123,9798992004),(124,136901614182452),(127,135254830145683),(128,118209782145156),(132,968374537145409671),(134,103915459944500),(139,67102135280663800927461526),(140,69823399011459476764115076),(141,139103657238630),(143,999903583431532686),(145,20771337592412197324946041076980236332),(148,139103723774005),(151,163),(152,17614340000019892293831591029203410984),(153,140202162667718),(157,7858781405290879688745),(160,963870387023831186),(161,42374213577181429352227435052864430230),(163,959367336481046660),(164,279256165937225769),(167,9731932295),(170,139104932773974),(171,127008962437172),(173,96767560523909),(174,5172588922933320084013672874475682),(176,5704736821),(178,21441953300487),(179,1761425),(188,3984965149814423920645),(189,7181353014),(190,10773132750418941878276),(191,262473513614020486333089488900),(192,10773348927599370608649),(193,314474552821464661863076216894),(194,9408979015303471317149),(196,92919806599220),(197,125905154768936),(199,8449455560357066211380),(201,262473816140686350512724017158),(202,125905155432500),(203,774711505958502453),(204,1026915284316102788),(205,574474001627558519667703431304),(206,4058752127208774164559),(212,55528894341140),(213,4685941425712012869679),(214,468430991934283783),(215,846777896962129972),(216,68912756696696125531791401),(217,69827176136751),(218,936828446616682629),(226,9335007334245144911927),(227,56631627259949),(228,9298122839000980299817),(229,1035913684726030391),(230,1035923583082487942),(231,1035927981732978822),(233,32038821863774984626946052),(234,7859236302394859102342),(236,1026938370905677910),(239,47832446869511),(240,68726724927539),(241,572014334193483838),(243,17614360195764928077464284904494039061),(244,32040039506532928508715074),(245,1148540514888941654),(246,69827377856572),(247,1819524075560099884),(248,414377898989232148),(249,563007134804647989),(251,69827377463351),(252,1842040974185308206),(254,1139536064412590180),(256,8560118003803140194344),(257,1026906485336481833),(258,8560118009300698333224),(259,1026907036435193956),(260,1040435979809603719),(263,125908981293218),(265,38085074311363111413989420),(267,15369724117),(268,563017030409297997),(269,17114833111),(270,9298203974172413665476),(271,9372081034555299676359),(272,1153061709319823535),(273,7822239212209858838581),(274,38388006936221645703667778),(275,102266259734690),(277,270246217769164845),(278,38388006954238243437871170),(279,68727664525357),(282,77078097834466849771208861),(285,314474553006017673191443873838),(287,56628540153892),(291,574474001885821943895132921909),(292,127008962683044),(294,21103644621060826027381917074181128198),(295,7674737338108901113989),(296,138552828133500),(298,828760198978109492),(299,61026586763311),(300,14295867540),(302,1144031967324389497),(304,117108525670534),(311,14899658806),(314,57179973722149),(315,117112082505861),(317,828757449729155124),(318,76775866388575340004491462),(323,83017289097269),(324,999899181358227559),(331,14698586260),(333,12282388532),(334,12550823988),(335,12013690932),(336,1148538314254688406),(338,8322211925),(339,69825901027350),(340,1044961021926850696),(341,69825095983126),(342,495453137172578349),(346,7858979576871576707132),(347,9076843046387410665607),(348,103916265185332),(350,86322065752196),(352,136901614297140),(353,846774597487591476),(355,8449455563653923258420),(357,1134975281590337590),(358,5963285945833097349437124338106409),(359,631416521395984781813470076980),(360,101717107875892),(363,954845043612090420),(364,47834460512309),(366,77077212084470798091427892),(367,140204712968407),(368,69826236973103),(370,15301640287),(373,1112490274037334068),(375,136351858360373),(377,136351858475061),(378,139100905775156),(380,846777896961876020),(381,16040845503),(383,118208037158964),(385,17047470206),(386,1786065),(387,9408623198495906701364),(389,9334836222201068494996),(390,309517956960900548364993863684),(391,105015642783906),(392,1044949476651892871),(393,55531981676597),(395,127557980176517),(397,140204712812706),(398,137453652033693),(399,17181565073),(400,32040039506532928642973762),(401,1130506872912248884),(403,3959857172),(410,1468287283748200454),(411,851275997957562420),(412,86321663098932),(413,1139514621251829917),(415,20771337627079354275789099880530952236),(417,34638173454356),(418,32989308690452),(419,17181941988),(427,2150170653798250262905154383044652),(428,117661972586617),(432,140200551743650),(434,21104030009140724628202379155176013868),(437,1148553159339794607),(443,572025879132758064),(444,139104933036264),(445,17181663440),(446,927853683961716870),(447,558512881428783188),(449,136353804877980),(450,950348591616016516),(454,382851053470777349),(455,1139514621251829812),(456,125908376854675),(457,1459221259950268420),(460,122060220833949),(465,117661972529273),(466,8043744303019680432249),(467,1139547059529613432),(468,1026937276964839556),(471,2150098843603716459575852614696964),(473,1468220762757849094),(474,1468229558850871302),(475,9150431829659867054132),(481,117107988676660),(483,1121518367436087458),(484,1153060609606262836),(485,1035945575865442438),(486,140754133115000),(488,1794256),(491,117112015323273),(493,1035945576267456614),(494,8560329696077518348423),(499,1491011),(504,67624193400852),(505,17114833124),(507,990388907281769675807300927506),(508,490925348289355796),(509,923326993851793540),(513,1769950940997263366),(514,91813382119446),(517,1035944469373296661),(522,1139537163924217958),(523,563006585048571949),(525,60480119504937),(526,1112492474402897972),(531,138551150108828),(535,1139527816062410804),(536,9335079414381587628084),(537,262464748901864310168371920935),(538,9335092958718191763509),(539,9335097462319832473652),(541,1139511871331786804),(542,1035950524204638342),(543,1044961022799028276),(544,77380587539281739945459765),(553,702644564997996597),(554,112710479126663),(557,9445795932904865898549),(558,1134975281522974741),(560,1139497027320774708),(562,1130504672546816052),(563,16980582628),(565,136354811519096),(569,950360687451996212),(570,1148557009710989474),(573,68725852823612),(576,9408979018054397870237),(578,47832917008422),(591,116556286443604),(592,127008962281605),(593,32946955232168386186657838),(594,270245117720600596),(595,49571751548451409533902917),(596,122060220711062),(598,963870935705747542),(600,29140413915141),(604,20771337597356400662571190830609244164),(605,52232909922324),(606,14899953870),(607,1148555360443424943),(609,80274080735366),(620,139104932896983),(621,9335088446873300566118),(623,1818842),(626,17114800357),(629,1144045712361316558),(632,968378385771675814),(634,140202431144093),(635,1148536116372553878),(636,8523595823),(637,846763051340308532),(643,21103725760616665366321801553984733228),(645,56826081301418733940015156),(648,4685968447862754230310),(650,1786071),(654,17614339903451804111510816558892253223),(655,8560329707622524969126),(656,16948995738812707946740435164724346884),(657,563007134804508708),(658,1139547610292068540),(659,1153060609606721746),(660,25390246427791075900964868),(664,468430990323638319),(667,572014334193418278),(668,139654017433743),(670,1144053407936053374),(674,963886880704634934),(675,140203236450514),(676,1121531562514907176),(677,1044962114592628775),(679,1040453574143000708),(680,66526292647977),(681,1026937271662518356),(683,68723436593188),(686,1071984270166769830),(688,51682885427219),(704,846763051004772404),(717,70126220825214540153864254),(718,17181687953),(719,140203236384913),(723,4612231009511194042388),(730,37480722248663321169739820),(735,2089209),(745,13503584176538181550126),(749,140204712976591),(752,139654017433774),(754,8560329651539981877303),(765,17181630671),(787,572025879065829424),(789,1187935),(790,127008962699430),(793,139104932765880),(801,8560316187478397616260),(802,15053110685878018850874),(804,9445872504553489522901),(807,14430150839),(809,17114833115),(818,14295474323),(819,140204712976546),(822,1153060607123554492),(826,30225949706237499448532996),(827,8560329690578685386887),(829,936845489248239751),(835,140204713033943),(837,1139547610292068500),(838,139654890193118),(839,117110270566547),(849,140751917949012),(850,1148555359906676919),(851,1769950938648330244),(853,68725651447861),(854,1751958533056086060),(855,1823994134176776196),(856,3318039),(857,1842008532686258180),(858,139104932765844),(859,2435150371610964312068),(860,262474118076930293647676858374),(861,3318025),(862,8389492795),(863,571987392802971689),(865,25994340335139282386731012),(866,8389484597),(867,74961960997161203802169446),(868,17114505373),(871,9371972910221963608118),(872,3252517),(873,1035897741673021495),(876,69827176153135),(878,3252519),(879,999903581418184846),(881,2576175536713622981926657091674158),(882,1769972931565568044),(884,1783483730447679532),(885,76170886956420411942215844),(886,1819512527466643500),(887,1842030525603495980),(888,140204712845502),(891,1112515566226948150),(892,562979093835259945),(895,69827243204646),(897,3252549),(900,122060220711091),(902,3252551),(903,3318087),(905,14942340130748496445506),(906,2028404387190916764624879892971526),(907,14610298737421724516418),(909,468430992672481327),(910,2515291169097210935354792943665196),(911,37782953658532082238308398),(914,3318097),(916,3318109),(917,727940178971597763232290635782),(920,3318111),(925,262472003489939295253937274900),(926,114358941220999),(932,68726255165485),(933,1139528367697477686),(935,13540387581146570522690),(940,68723637919785),(950,4685972933314735030276),(960,544992186539229222),(972,68723637919792),(978,544992186538844167),(982,1031448572636463213),(984,55528894382125),(987,140202431127709),(989,2097407),(992,1144032512986611838),(993,572013784303329321),(995,4575260956874259316784),(996,69825901404230),(1004,8560320682276428357652),(1005,68726724976693),(1027,68723033915428),(1028,117108861206662),(1034,68725584339004),(1039,2150098844208105591415719610859524),(1048,1135033558257049705),(1052,16980582615),(1053,936828446482432135),(1073,47831507435527),(1087,2097371),(1091,1035927977974374454),(1093,68726389776452),(1094,69827377741886),(1097,56628540227631),(1098,69825297276990),(1099,69826370789398),(1100,68727664648261),(1101,563009331076177940),(1102,46733271195701),(1103,46733271162933),(1106,57180980633648),(1107,131401304367238),(1108,127556503347336),(1109,69827176489022),(1111,1044961021926711432),(1112,1144051210187161700),(1114,68723033874473),(1115,16846069908),(1117,34088551882774),(1118,66527366406229),(1121,14430101654),(1128,3763527634444456624148),(1129,140204444549304),(1130,140204713124072),(1131,544996034964226096),(1132,1148519072331514006),(1135,17114800343),(1138,68723168157732),(1140,207),(1141,572016533216559145),(1142,69827377799260),(1144,30226281806164425760096260),(1146,17114833084),(1148,999919526551462030),(1149,30240126828564),(1150,139104999669869),(1152,69825901027369),(1153,262470492037476332793191841836),(1154,563016480653590596),(1158,14430150804),(1159,9408695262688423854230),(1161,558512880086581315),(1162,846779544820154508),(1173,1044962122311065735),(1176,999917328870719671),(1177,382843355748802580),(1178,17114800312),(1180,16912449631),(1182,98531513050719486512644174),(1184,69822679760934),(1185,463901001746030614),(1188,139654890193111),(1190,584377824689863829335480598569),(1191,17614360195764021198591594200123359236),(1192,9298203974172413624516),(1195,32989040255012),(1196,32040223973969267557703684),(1200,1139538264443338957),(1202,4058752127206357917734),(1203,34088551882790),(1204,7674768858908179153032),(1206,463926291520200745),(1207,1076487318427582614),(1216,69827377856604),(1217,69822679785510),(1219,68725181440053),(1221,1026920778988101686),(1223,1148555905367113890),(1224,8389607469),(1225,68727664451629),(1227,135254628819094),(1230,59380607868976),(1232,32989040254996),(1237,46732935602212),(1241,68726724927508),(1250,127005875118215),(1259,108308070047826),(1261,572016533216993328),(1262,105007051751446),(1263,30240126844950),(1264,45633423851542),(1266,8560320698775009263749),(1271,9224480046622218576019),(1273,3837377684775725506565),(1276,120409140994196),(1281,69827377741879),(1285,1761488),(1286,1112516666678870180),(1289,47834259308599),(1294,126459139006569),(1295,463918594066391081),(1296,69827176489054),(1299,29140078370836),(1303,118210789040275),(1311,67102135271651103778979985),(1316,69825901404198),(1317,563007134804615245),(1319,2097357),(1320,69827377872990),(1322,17181630672),(1324,68727664844860),(1327,9076653868810755031091),(1328,69827377725500),(1334,1035944471051493460),(1336,136353402159224),(1339,101717040758837),(1340,140202162569366),(1343,16644817016),(1344,74961075454361527884324984),(1347,68725181653069),(1348,307041169597790880169370075156),(1351,1819512527802261548),(1355,846767450192248965),(1358,1071978770998018193),(1360,136348636741672),(1362,69827377872958),(1363,1130533264211607716),(1364,77380661402821424854696098),(1373,1026920778719633462),(1374,1135032458745421929),(1377,136905774383158),(1378,17114833079),(1379,68726255165481),(1380,1044962121035686024),(1387,572023680378134576),(1390,9445881522749001416894),(1391,131398888128560),(1394,1787965339640979460),(1395,454893802491289620),(1398,139104060145843),(1406,139102919516317),(1408,69823015346224),(1410,47832917008403),(1411,4161200147),(1412,81919321194564),(1413,136354743525417),(1415,391851654649405462),(1416,3837138962656239214599),(1418,66527232188501),(1421,3837386691973973729321),(1424,69825968529475),(1426,3837377674879047172133),(1427,9334836216703174738065),(1430,936845490053587077),(1441,69827377799228),(1442,1135007721545826428),(1443,9408965508355497582782),(1449,127008492937429),(1451,140204712902839),(1455,7305658333200229924999),(1456,468430992672219143),(1458,486445391383175204),(1459,2535563671855448907461402672087084),(1460,68723168157716),(1463,105007051849766),(1465,468429892825489444),(1470,441403896880578610),(1471,468430992873545735),(1472,4058752127205888040982),(1476,468429889805295621),(1477,127008023158934),(1478,38085258972461381534007340),(1482,118207567093831),(1483,1108007568553697430),(1487,454892702778163205),(1489,9408695262138332397718),(1495,468430992874070095),(1496,982955826990441485484213551110),(1497,1044962121573073032),(1501,1148536114828992690),(1505,70126220933327874010955926),(1515,127557309087877),(1516,8560316187478465282246),(1518,192422991355981),(1521,468430988847120391),(1522,112713230590085),(1527,792713258406576263),(1531,1818829),(1534,17614360195764928077450771906454241284),(1536,572013781216305193),(1538,1121524412534521910),(1540,105014568083478),(1544,2097359),(1545,69827377815646),(1546,139104932782264),(1547,563010433540988976),(1548,262463237855265752722788368388),(1549,69825901322327),(1554,69825901346878),(1555,999903581216825479),(1568,15369674962),(1569,1148557009711120606),(1572,59380540940324),(1573,126454307168361),(1574,5839020087),(1577,5704802357),(1588,14295474309),(1590,1818769),(1592,1148545463832297679),(1593,113812205592726),(1595,15369674900),(1603,4058752127206894788649),(1606,70125593703468927250366550),(1607,1062977070777933988),(1609,2097297),(1613,17114800360),(1615,140754200477925),(1616,69827176546359),(1623,1761415),(1624,46733808074805),(1627,15369691349),(1629,69822679760918),(1630,69822679785494),(1634,69827176489015),(1635,69827377815607),(1638,69824827285557),(1641,5839044627),(1645,138554371571901),(1646,69827377815614),(1648,4161241129),(1652,130857387729111),(1654,17181687889),(1658,8121049129),(1659,3837206520499544596516),(1661,97318457409577),(1663,76775866388575340004229286),(1670,8523251547150365376678),(1672,47832446959624),(1674,727940178971584252433408524294),(1677,1071984270166843558),(1686,16040902799),(1687,391858251249393671),(1688,1468229559052197894),(1693,136351858475049),(1699,8523726907),(1702,140754467790909),(1703,15906668685),(1707,38085074455495893286748226),(1711,468429893161033796),(1712,4464575966839121977352),(1714,16980582622),(1715,47832447107091),(1718,1148555359436914863),(1726,15503941847),(1728,572017629976780822),(1730,2576128491667288936085707345477676),(1735,252559716987521837668862312452),(1744,572017631654699070),(1751,116558701961237),(1753,32039965719555534293139522),(1755,572024230133956687),(1756,32644834507263269157642261),(1762,47832917008437),(1767,887277854189723746),(1772,59380607877161),(1773,46732801130504),(1777,8389115949),(1789,792729751416569992),(1796,1842018981268070406),(1798,8560181060245908717704),(1804,1130507972356915350),(1805,47833453936695),(1807,59243416400319521383055493),(1812,68726725238869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753174 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c70c85b70cdd 0x27e41858c730386 0x40c17a801501c6 0xa6c18782090236) (w 0x52c096814e802b 0x10c40448031011a 0x561878103002a 0xedc09c80330579)) (q (w 0x6e17a833908c2 0x542718109022d 0x4414d801b0206 0x2416082d10032) (w 0x4e2008c12f001a 0xfea00ac11d01b2 0x4dc08e8145036a 0x140403f84550672))) (q (q (w 0x11641bd831f0116 0xb04350812f001a 0x6e00c80110012 0xc404580e304b1) (w 0x9e27f84e309ba 0xce3ba81570ee5 0x4435080270019 0x24160801b0032)) (q (w 0x17142d28032801b 0x139c676841b1bb2 0x1dfc3be8579001a 0x44350801b0ef6) (w 0xb4404282c10032 0x18c3a540098012 0x10346d9400d901a 0x6615289128023)))) (q (q (q (w 0xb5a00dc2a506fd 0x13840f540278786 0x14608384ac8067 0x2eba02bc41509b5) (w 0x3054015405b8ace 0x20603181c48057 0xdaa04cc12f041d 0x4bc154409b8c3a)) (q (w 0x5e00b82dc813f 0xc32050c5cd0475 0x13bc11a40a58b26 0x2f630d8142816f) (w 0x6ca062c1010231 0x5bc04740ef8c76 0x4061428084811f 0x212084c5890109))) (q (q (w 0x15fc042410f8b1a 0x4662c58084822f 0x21208ec5850109 0xa0c042412585ee) (w 0x1de03b8084824f 0x212038c0710109 0x1bc042406b80d6 0x4ae0c4808480df)) (q (w 0x212096c1b90109 0x70404241358376 0x4e60df8084826f 0x21209ec1870109) (w 0x1d40424143831a 0x3e607c808480eb 0x732042c1ff0109 0x7440cc414583a2))))) (q (q (q (q (w 0x5360e881968297 0x29da0a7c1d105dd 0x62c297415783a2 0x14bc121814c82b3) (w 0x4e42af414d8a56 0x58e0f0880682bf 0x57a09dc32f0275 0x2ec3b9415f8c46)) (q (w 0x2cc42640bb8f26 0x45401082b082e7 0xf0428f4187819e 0x20c455e85790272) (w 0x11b40ae821e8313 0x254407b83fd13de 0x9241cd8143027a 0x1434316855b04a2))) (q (q (w 0x20c42bc86230a3e 0x376a09ecabd0f9e 0x4f20aec7a50086 0x2e5c5d1413d8312) (w 0x24c20c4c3670c46 0x1554254418d877a 0x188c0c686070d2e 0xc1a0c4c18906ce)) (q (w 0x9ec232818d897e 0x134435419181be 0x24c0a8419790ea 0x50c1cf803c82a3) (w 0x6662718840807b 0x277a0a2c08d0289 0x17d407a8a130a76 0x4a403180568367)))) (q (q (q (w 0x2f5c07b41b58922 0x14342758439056e 0xef43108ce90afa 0x15dc5c48528836f) (w 0x32414882b08373 0x11402481148377 0x5b42e3833e808b 0x14242d28b650a82)) (q (w 0xd341a8856f034e 0x17dc5b78b468093 0x69c6438b1b0b86 0xf0409b855c837b) (w 0x14340a189e4826f 0xef40cd4143822e 0x3e431a419b823a 0x2e540f141bf821e))) (q (q (w 0x43c31a41c1984a 0x5320e2c1250387 0x73c100414d8c16 0x10346ab41cd840a) (w 0x224c0988714839f 0x5240238375160a 0xd12098c351051a 0x10b424c41d18656)) (q (w 0x84c3cc41e18936 0x58c2d6855711ca 0x4e408b851e82c7 0x7ae0358bee83cb) (w 0x7720fac6190389 0x121a0eec06702de 0x5362c3839b029a 0x5120fdc1a712c9)))))) (q (q (q (q (q (w 0x139c04541458126 0x187c05541ff90fe 0x202c011880c8157 0x13dc150808a8417) (w 0x84625b8b7c841f 0x46e438811b0f29 0x29c03f80910115 0x2b1440540918cf6)) (q (w 0x87e2e18b46842b 0x83a11ac03d01ed 0x20641b3810717ee 0x146433a420f89c2) (w 0xacc49984c90466 0xcbc35589b301aa 0x83c3ce423381a6 0xa1a107c21b0466))) (q (q (w 0x13d40688a7906de 0x83c4c3889f0f3a 0x83e270812f0436 0x83c2708c6d0edd) (w 0x944562820a841f 0x94210dc233113e 0xc94197823791ea 0x83c1ed856d0436)) (q (w 0x8ee1cf8e1e8437 0x84a11ec69b0f75 0x90e0e882af0a62 0x29c03f80950749) (w 0x34b408f407f8152 0x49c4c782270d4a 0x1e3c05b807f0202 0x4bc3b7845900ee)))) (q (q (q (w 0x202c1b384e90c3e 0x12640f084d680ff 0x1cdc02e85f10c7a 0xd34064840317fa) (w 0x2da444981ad030e 0x1fc07a828d1b8a 0x211c339823d109a 0x86c4208845103a)) (q (w 0x46401e407f841e 0x21142b6807e812b 0x16f4045407f8436 0x6b61c58d5e823f) (w 0xbfc19c80750079 0x17b201ec119195e 0x48e714899d0246 0x14b41c4860d0a15))) (q (q (w 0x13d428a41e18a66 0x7862d181e0841f 0xb0a0b3c1670ebd 0x4ac384809b066e) (w 0xbfc19c80d10116 0x13845fb8caf09ea 0x59e03f8167025e 0x1a6c32383c90705)) (q (w 0x49c183421b8c52 0x1cf4046807d014e 0xce411a423d80ee 0x46403b8017047a) (w 0xd64314803108b2 0x3da122c3a309d2 0x5c11e83391c3e 0x5a4018845900ee))))) (q (q (q (q (w 0x16944458c490712 0xe8c274824510a2 0xd64314821b04a2 0x191c1e4421b8046) (w 0x59c10d8852848b 0x312a0b3c07f0046 0x59c03f8a1d007a 0x15b41ed403d85be)) (q (w 0x8d201ec167007a 0x8f42748027002e 0x1dbc22c807701d2 0x129a0b3c1190f6a) (w 0x9c07b89050256 0x3a411e8017109a 0x1dbc274845900ee 0x59c42185090f6a))) (q (q (w 0x1e3c01e884500fe 0x17c0e64027807a 0x221c105403d8402 0x1fe19281e080bf) (w 0xe120b3c1070311 0x29e418b8471009e 0x6266be83bd0a8e 0x13a418d831d0185)) (q (w 0x94434d86470746 0x9c08e81890466 0x4740c440c3825e 0x86e3a785d283c3) (w 0x1be037807501ed 0x2a603e81010151 0x8ce270861b08e9 0x78211acd6d060d)))) (q (q (q (w 0x97e01381e1825e 0x56a133cc710115 0x2a407b8307024e 0x5c22c8077047a) (w 0x30c097803109d2 0x56e12f86290746 0xe44d987d90aa5 0x3dc03d80d7018e)) (q (w 0x27140548a3f01fa 0x13a408e845900ee 0x9c097878f0ede 0xe60ad8ac5109a) (w 0x2bf4110811f1551 0x21043c781990902 0x4bc34d85db036a 0x56c013861b0a6a))) (q (q (w 0x17c469786b881fb 0x1d2452c80250fb6 0x201c051832f0b4a 0x34bc2f8805d051a) (w 0x277c12980259b1e 0x234407a80cf0192 0x213412f88411b8a 0xe4405828d01fa)) (q (w 0x207442380270a6a 0x49c138403982b6 0x175c09a83690126 0x1f40f5858080bb) (w 0x17418383370202 0x4bc314876f0706 0x56c12f8039004e 0x38640a2809c804f))))))) (q (q (q (q (q (q (w 0x41c05584f702a6 0x181c1d581bc8073 0x17630e84ab0952 0x2062051c3670071) (w 0x13845ab40ab85be 0x47e27080a281fb 0x2ae0558145804e 0x22d43ac80d30485)) (q (w 0x15c40558673065e 0x2ae065817b004e 0x2ac4a180eb00b9 0x2ae013857109c2) (w 0x21c43ac834b0071 0x2ac01384e101fa 0x20444c3811a8073 0x116a01cc0ab0072))) (q (q (w 0xd2c2f48ce10b46 0xa046218add0b86 0x90c3ac40ab8d36 0x289c5628251065e) (w 0x2154339805f01a6 0xe406583db0ae2 0xc9411b405f804e 0x5ac4a7881f16d2)) (q (w 0x358411f80410042 0xa340d389431126 0x208442a828100be 0x9c065803907b6) (w 0x236430780bc8073 0x17e2be81888083 0x35342f440bd901e 0x170c1a5828119c2)))) (q (q (q (w 0x15e434d86870de2 0x59c40c40fd804e 0x56e270803901fa 0x2eec08386090081) (w 0x1d641a580bd0083 0x4bc3148ac7029e 0xe40ad802709c2 0x2b9c02f8866817b)) (q (w 0xe409780fd08ba 0x277a02fc027017a 0x2a3c1d786af1622 0x33d406a80cd069a) (w 0xa041978b690eb2 0x17c37c82c907ce 0x9c2bc80bd051a 0x14342be896080bf))) (q (q (w 0x34342a686a4817b 0xa2c0b487d9154e 0x168c1a585450712 0x214449982af0566) (w 0xcbc4d9879916d2 0x13a405582510392 0x1544140814f01a6 0x186c01386290af2)) (q (w 0x87a01cc05f0072 0x69c16a8b810696 0x2ae4ce844a80bf 0x44c169829511e1) (w 0x358403380650222 0x2940914065834e 0x8fc6b085c90042 0x15e46f1828103f6))))) (q (q (q (q (w 0xb0a010cce10652 0x158a052c0df152e 0x181c30e8b471812 0x181c09940cd8c16) (w 0x138402c805f0756 0x166270805d01d6 0x4ca02ec10d031d 0x1384303864d01a2)) (q (w 0x22c13d818c80bf 0x3f669d84f505fe 0x2fdc02f80a30c3a 0x9c01c812f0c52) (w 0x5143c440a389c2 0x35f426f40a38146 0x28e27080a3021b 0x18a45fb805f01f9))) (q (q (w 0x138430e8039025e 0x17e01380a30592 0x28c02f80590f29 0xb1a02fc0270af2) (w 0x9ec11a40a38672 0x3f619c80f70646 0x17e270810d00bd 0x8ea086c69b0489)) (q (w 0x4ce0ca807380e6 0x3584032811113c1 0xa7c02e4065834e 0xf04183833901ee) (w 0x186c2ad855f0bae 0x176286857d087e 0x9c2a880091019 0x2532088c05f0072)))) (q (q (q (w 0x516286805d0afa 0x1b440ed818103ad 0x267409187170342 0xcc28141239c52) (w 0x1a6c3298a4f060a 0x94408680128067 0xa0402480648027 0x17a4543821a8093)) (q (w 0x1961408dd9133a 0x168c2d2814510a1 0x1244298065028b 0x19cc670881506a2) (w 0xe8c1408821025e 0xe408888550026 0x17c01385790aa2 0x1c5c5d881228093))) (q (q (w 0x38a46ec899d150e 0x3f401f81450502 0xca40108b0710a6 0x124192836f0662) (w 0x4c1d18031002e 0x4441648d3b09d2 0x154441088550502 0x9c09786290af2)) (q (w 0x47a009c05f0072 0x53c3ac834b0082 0x2b1442684e10c52 0x2400980271016) (w 0x2112010c0131016 0x8cc2e1834b03f6 0x4bc42686870de2 0x9c01080130af2)))))) (q (q (q (q (q (w 0x16941408ade8073 0x15f40758843019a 0xef40c4854714f2 0x15e40978059108a) (w 0x4c010803909c2 0x4841674021804e 0x287c10a403989de 0x9c0108841036a)) (q (w 0x4343c740418026 0x106009884d0082 0x2f7423d88a506ad 0x2a3c04787310ac2) (w 0x1d644728131069a 0xa3437c8579065e 0x1c2c698849a8093 0x243c353841b01d6))) (q (q (w 0xa2c2fc829104b6 0x218c12182af0426 0xcbc2bc867303a2 0xd2c314814f116a) (w 0x1cc07b40598eb2 0xba446c82a30206 0x31c08981db033e 0x15e40b4816f00b2)) (q (w 0xd2c314814f0c3e 0x33dc0b140598eb2 0x210c3c7876f00b2 0x211c3398ac70eb2) (w 0x21040208579103a 0x4c40580270042 0x207442386730092 0x4c01088410082)))) (q (q (q (w 0x1260138281004e 0x267433081cf0931 0x16b42f8863d1bb2 0x16614083311322) (w 0x12400980091015 0x19c00f8d108093 0x334c45283b4803f 0x69c0d283af0ac2)) (q (w 0x2a3c387834d0502 0x1aba02fc0f500b2 0x17c6b381db03be 0x7c07a8059151e) (w 0x7c0e985790502 0x3d42bc828100b2 0x211c339804900b3 0x844208041103a))) (q (q (w 0x2b2009c0270026 0x861a8834d065e 0x3da013c32f0291 0x4a020c06b00e2) (w 0x840134049816a 0xf5c0ea84528043 0xf7c1ec804f00ea 0x4bc1ca83bd1716)) (q (w 0x1654650817a804f 0xfc4341404f8b32 0x2e343ac405f8cfa 0x11c60c40658836) (w 0x19e35f83530292 0xacc0d4802912b1 0x45c296406b9266 0x1a7c351876e80e3))))) (q (q (q (q (w 0x138c1e34073816a 0x265c26f408f825e 0x202c0cc80ad820e 0x33630b8491198e) (w 0x127c06688df109d 0x1ce039803b011e 0x185c08389970609 0x22a047c4e309fa)) (q (w 0xa22066c45108ae 0x204207ec08f09c6 0x13404780fd130e 0x3f62718302811f) (w 0x20e401d808f0b7e 0x20e401d407380e6 0x138c57e84de811f 0x19cc35083cc8207))) (q (q (w 0x4460398103021b 0x1cc088820f1105 0x265c2fe831c8223 0x4443cd411388de) (w 0x49c6fd407380e6 0x47e19984a48223 0xd92091c10f0c6d 0x168c2f441318b9a)) (q (w 0xe7c1f1802f0a66 0xbc22485ea805f 0x44c28a402f8b0e 0x230c4cb808a8227) (w 0x1d603a8094828b 0xcea04ac12f044d 0x4bc19b4149825e 0x58e097838e82b7)))) (q (q (q (w 0xc3a0b3c12f1011 0x4bc183416b825e 0x62609786668303 0x2c9a0c2c12f0309) (w 0x4bc2a7418d825e 0x6660978360831f 0xb2068c12f01a1 0x4bc029402d825e)) (q (w 0x66e097819a80a7 0x1720c8c12f0321 0x4bc01c405d825e 0x4be18e808a8073) (w 0x29520d2c1030f35 0x245404a41bd8d42 0x2ff2088c1110292 0x5261468b0702c2))) (q (q (w 0x2da20e4c1250a91 0x22a20e7ccc70816 0xcbc53041d380ee 0x75608783790076) (w 0x1f220ebc4d31441 0x324c3bd41db875a 0x337403581ee83bf 0x1ae38980d3065e)) (q (w 0x77e32a86a103bd 0x7bc3bd862b1849 0x71c43a88350e26 0x220c1d3846b10ca) (w 0x11ac43281db00e6 0x1cc42c8883074e 0x1dec22c8a70838f 0x4a443781c70812)))))))) (q (q (q (q (q (q (q (w 0x306c440807310b2 0x220c440812910de 0x71e0ef807310b2 0x1e6a038c50d00e1) (w 0x45c2ad41db8d92 0x29fa08bc50d0272 0x51a0e3c1c709d2 0xf04453414798d2)) (q (w 0x31c404e855b0abe 0x27630d857d0a1a 0x149a0efc5d51a35 0x7ae31785fd0c02) (w 0xd1a0e4c6190391 0x186434f81ef993e 0x161c01641fb838e 0x1a7c08781ea805b))) (q (q (w 0x2e601d80b903d7 0xac05c81fb02ad 0xae0e380730076 0x326c3c48cc70f3d) (w 0x1343ca810f03ea 0x80a05cc02b038e 0x71c05c802b005a 0x218c08f881e805b)) (q (w 0x33741aa8daf03ba 0xb42c38c9b0f3e 0x2e410182810ade 0x1e2c3cb802b065e) (w 0x13403987910f2a 0x55442d402b838e 0x121c305821c805b 0x53205cc39b07c6)))) (q (q (q (w 0x250c02b411f98d2 0x15e03981c7009a 0x1a7c3248c110881 0x55c30c8379068e) (w 0xec0f586330d3e 0x1864111414d838e 0x43c46a862f0a7a 0xa940a6803b0d3e)) (q (w 0x55603981c7005a 0x7ba02bc0f500ad 0x55402b874b0c32 0x1a7c039802d029a) (w 0x2e202bc1c70076 0x2e6087839100de 0x1154045844f0621 0xac03b80c1029b))) (q (q (w 0x10ca0aac1c7021e 0x29240abc355069e 0x77620b87c919ba 0x7ae40d81c910d1) (w 0x7be42f8b4310e5 0x1dfc22c83d102a9 0xcbc02681ef198e 0x195405c810f1936)) (q (w 0x55602b81c70056 0x3374524841702ad 0x204c407881b0d9e 0x2e464d81551022) (w 0xac026810f03ea 0x2e60e380570caa 0x116403682071075 0x21a20aacac70ee6))))) (q (q (q (q (w 0x47c0aa41578b7e 0x71c06080570172 0xf4404540b98056 0x18ec0eb806a8183) (w 0x1ae35584c70992 0x217208fc56703e5 0x5560e380730b7e 0x131c3e481e91825)) (q (w 0x7240ea88510992 0x554663880d0c32 0x208442a88531082 0x2e40e3804d00e6) (w 0x774421415580ae 0x2114663880b0392 0x213a0e4c847009a 0x7260e481d58b7e))) (q (q (w 0x1344088ac30389 0xf9c409806a838b 0x1340e781c503ea 0x73e2df8872838b) (w 0x16fc40d41dd809a 0x47c0f541e9930e 0x7a409286370d3a 0x7240e281dd130e)) (q (w 0x2e40e38155021e 0x31b43b8411f80ae 0x5562678c12824b 0x15c0398853024a) (w 0xf62092c1c7009a 0x22c1cb8455087a 0x71622c8c6d09ba 0x217c2c388e90eea)))) (q (q (q (w 0x2b1c015804d00e6 0x72602b811f038e 0x1dbc0aac15518d9 0x7a60aa876a83bb) (w 0x7a403581550eed 0x2e409281c903ba 0x7143bf406b80ae 0x16fc47488691162)) (q (w 0x1cc03580b9809a 0x15c08f8ac70056 0x3044045402b838e 0x1ae311811680af) (w 0x1e42039c41510e1 0x1bda08fc79d00c6 0x3a43b741258c42 0x1f1c44a40e98f1e))) (q (q (w 0x11fc241836f06e6 0x19a0aac0d31962 0x1e22033ccbd01da 0x314c40e40ed8c9e) (w 0x71e1098758838b 0x5fe44e817f0565 0x72629f84330a81 0x90c3cc82790bc6)) (q (w 0x1c43c941dd8bee 0x296432e85a30f2a 0xabc15985f302d2 0x98406b41e9865e) (w 0x10406682090152 0xa2c3db8367040e 0x18c19782af0176 0x214a020c02b0026)))))) (q (q (q (q (q (w 0x206a05dc8730092 0x216a06bc80d0092 0x6c20f5c8850092 0x19a0d8c5930b2e) (w 0xa340f341ef8962 0x7ce07482ca83cf 0x21f2076c0ed1b5d 0x20620fac8550092)) (q (w 0xfe444d400d801a 0x8ac58041fb8666 0x33a44074203865a 0x1dca103c811101a) (w 0x8263b8877519d2 0x2ae2da80ab0bd9 0x259a107c0fb030d 0x243442742138a42))) (q (q (w 0x6343b4421590ba 0x4e409a88190f12 0xd4c28e8982831b 0x35f41828bb28437) (w 0x81c0358851023a 0x1ac03b820880d7 0x1e24130880a80d7 0x4dc2ae8139031a)) (q (w 0x51a103c11d077a 0x8263c88771138a 0x81c420821f901a 0xdc459282b2840f) (w 0x1cec320868106de 0xc4c0d687130896 0x172c035820702aa 0x21420aac11b0b86)))) (q (q (q (w 0x2660f98b530132 0x13541f284290e39 0x26626780990976 0x87e0f98b53043d) (w 0x1334452837303e1 0xc4c0d684bb0e26 0x17c2678099043e 0x1ccc3a0821b02aa)) (q (w 0xc9c37786ed0e4e 0xd4c10940998236 0x34c103811a82ab 0x26406780c902aa) (w 0xfc0b381f2835b 0x170c6a386ed0d5e 0x33c0648155035a 0x26604c80c701a6))) (q (q (w 0x26841b7851d12cd 0x62410a4155864e 0x5540b3c0c701a6 0x21420aac02b0176) (w 0x83a0d6c8690092 0x3dc057803f0006 0x386417889ef0516 0x6b4286814300a2)) (q (w 0xac06b86230272 0x2e7c0288a5e841f 0x386447e401d803a 0xc941b980eb0bd2) (w 0x1460348193022a 0xfc32781470f21 0xbec107801d00a2 0x81c10f81f30b86))))) (q (q (q (q (w 0x35c09c862303d6 0x40c3cf401d8056 0x11dc06180518a7a 0x1ac4368801d00d3) (w 0xc9c37686e90d76 0x2640f581550176 0xe4407b401d8056 0x6143c840c38286)) (q (w 0x31c06982150092 0x7ac0aa80d7003a 0x7601580990176 0x17ac45280e50db1) (w 0xb842e684f906aa 0x19141fb409984f2 0x1c391844b07de 0x2e7c2898ae50d66))) (q (q (w 0x1332003c40f051a 0x11fc241872d08be 0x2e7c28c800715ca 0x168c2078071035a) (w 0x23ec2f485eb02d2 0x95c45d8047160e 0x9e4106828d06a2 0x6242f040078056)) (q (w 0x1a4103821f0886 0xac00381eb0496 0x26405d81eb02ce 0x1ba003c02b003a) (w 0x35f41828bb30016 0x32840fa401d823a 0x1c2cc859502f6 0x66c40e40078056)))) (q (q (q (w 0xef45178c5300de 0x11e1f388291042 0x22a034c1e51015 0x2d4c27984ed004e) (w 0x1a60348842804f 0x91c0cf84cf0b35 0x2f0a038c3531306 0x133c1378139020e)) (q (w 0x34c03585c300be 0x1c42b980b500d2 0x46c2b2802b077a 0x1dfa072c047000e) (w 0x35f41828bb300ee 0xac02480e50176 0x39602380070aca 0x30e286892b0185))) (q (q (w 0x1994037809f03b1 0x1dc3b841438aca 0xbcc0cf81690402 0x18a416489831356) (w 0xdf40a841558056 0x9b402f8771099e 0x24ac67f83b90b86 0x143405e851f022e)) (q (w 0x188c09c80d30ce6 0x21040aa880d03b2 0x214c2b287910286 0x216c02380070056) (w 0x2f4133405f81ca 0x1edc2b981ad0a1a 0x217400985650f22 0x214c42d805f0056))))))) (q (q (q (q (q (q (w 0x1e023800701ca 0xf0409b853900c1 0x51c4748b4500de 0x47c09c8c690d1e) (w 0x9443398ccd001a 0xac2488073023a 0x12c49c849c808f 0x3244ef83511b1e)) (q (w 0x234407a8dc5019e 0x30a02fc02b0032 0x1b2408f4061823a 0x11c061c885017b) (w 0x1c24881b504a2 0x8c44d040078056 0x2434422404791f6 0x852067c0c701a6))) (q (q (w 0x11c06380d300e2 0x47401580490922 0x396003811b077a 0x13c2013c11d004d) (w 0x1c0c396411782d6 0x10441c984bb099a 0x7c449985c30cfa 0x1a403585f302ea)) (q (w 0x46c0d482af0566 0x45a035c32d0922 0x202c0c687b10516 0x1ac06380d300d2) (w 0x46c1de8229004e 0x45a013c0e5000e 0x35c09c815f0c1a 0x4741de80e5004e)))) (q (q (q (w 0x46c01584910452 0x5a46464027800e 0x210419687b112ae 0x474003804701a6) (w 0xa3401380730252 0x38408840478056 0x1a634780f700f6 0xe2442881690869)) (q (w 0x34c49981a90566 0x1dc4e280691082 0xcb411487910ee2 0x1c0238129101a) (w 0x11e015802700e6 0x1ec202fc05f10b5 0x184433817700f2 0x3409c813d0f3a))) (q (q (w 0x474023825100be 0xac003802700e6 0x23ec0b78066800f 0x124443580bb019e) (w 0x9e16483e70056 0xb241f3828d03dd 0x15942be81b0808f 0x9c1de8071008e)) (q (w 0x9dc3e0405f800e 0x25ba030c4691716 0x15f4250827d0f82 0x5a40d6850d19d2) (w 0x213c06989ab15ce 0xef402f879f00c2 0x124400380270c42 0x9e164802b0092))))) (q (q (q (q (w 0x51202fc49103e5 0x28bc0628be5020e 0x17e41a1889480c3 0xf941f484d51512) (w 0x1cc436e82cd0156 0x26437686e90e4a 0xc9c0bd85790502 0x124402f80678056)) (q (w 0x17a034c0b5038a 0x2d4034805f81a6 0x1dfa034c027000e 0x35c1de814f00c2) (w 0x1c31480690176 0x494248802b0092 0x2d402f4061804e 0x1840138007144e))) (q (q (w 0x34c5138066804f 0x2154023800680bf 0xac01380730252 0x82402f8840808f) (w 0x20840038047101a 0xac01380730252 0x4a40c4885c800f 0xac0138073000e)) (q (w 0x51c4e2877c800f 0x1cc666800d023e 0x9c003885b04a2 0x1c12880c30056) (w 0x5ea003c02b004e 0x6c42a40278036 0x17e009853c808f 0x34c022815d0f01)))) (q (q (q (w 0xd5428840618056 0x19e2b885d10346 0x141c34185ef0339 0x1a61a9804f1942) (w 0x80c0d5806b8b8a 0xeca038c491051a 0x1e60e48d150b9e 0x407d81870bee)) (q (w 0x1bb438786b10006 0x13c19386e50db6 0x2d840b285428007 0xa44357807b808a) (w 0x1b3400180af0bee 0xc9c02786ed0d5a 0x1b0c35b81148007 0x17dc148817500f6))) (q (q (w 0xc19682af0566 0x1bb438780788007 0xa03cc6e50db6 0x44a03dc49100e2) (w 0x202c3c78099820e 0x1c403d80c7121a 0x454021878080f7 0x6a403c8b7f008a)) (q (w 0xac248804f064e 0x26440540438a12 0x10c063890d01da 0x10e003807100f6) (w 0x24f426a870d0e71 0x17bc320853f085a 0x17441aa867f0d06 0x117c26a8894808b)))))) (q (q (q (q (q (w 0xa42e7873108fe 0x26ac0a480690dda 0x11402783530406 0x1e2034c16101a6) (w 0x142403080718352 0x34c0b080690006 0x124402780450086 0x80c0354043800e)) (q (w 0x46404f404f999a 0x1424193807080d7 0x3c19a872a80e3 0x122412c86db0e16) (w 0x214403880c70806 0x1bc07b803f00d6 0x21043c8866518d2 0xfe015804f008e))) (q (q (w 0xfc027c06301d1 0x13c022403f8056 0x1c201fc02b007e 0x1a4022800300c2) (w 0x11c01f80cb01a6 0x15b4003802b0086 0x2072001c0070056 0x646298821016a)) (q (w 0x40c3c7403f8056 0x103c0554043816a 0xa042e288eb11ae 0x1bb439280458ae2) (w 0x34c0b08a27008f 0x300403380270086 0x6ec357404f8056 0x5c428489f300c2)))) (q (q (q (w 0x289c376804f00c3 0xfc02180d302c2 0x15c4600802700ce 0xc9c02340438056) (w 0x30040338027144e 0x31dc07440478056 0x10c0fe8047018e 0xa040dc40438056)) (q (w 0x2f8c0dd8b650826 0xfc021817112da 0x112021c02b0ae2 0x289c376872500c2) (w 0x9c02180d302c2 0xc2b88c0100ce 0xe0158007007e 0x1e02480b5109d))) (q (q (w 0x17c031803310b9 0x142003c02b000e 0xc00384770026 0x293c0ff40038056) (w 0x1e31486a109fe 0x9e001802b0ce6 0x2cb407b806d0121 0x4c364879c8067)) (q (w 0xac0018027110a 0x1e7c02487908007 0xfe009884e804f 0xe62021c119191d) (w 0x214c422804589c6 0x2c0db40478f2a 0x22dc007812e8017 0x1e22007c25911d2))))) (q (q (q (q (w 0x36e2024c81b0d92 0x31c24782b50712 0x31c63b88690b4a 0x1461ca808a809f) (w 0xaac24b80f30769 0x1861f784d108c6 0x132c06980d502fd 0x16ac387872900c2)) (q (w 0x2d0c0f680b11326 0xcbc31d80ef14c2 0x116406040618d8a 0x1d7c08e813903be) (w 0x964007879f0f2a 0x1dcc020886880cf 0x16940b4804310be 0x26cc15981e90b46))) (q (q (w 0xcbc0248067018e 0x18401580cb007e 0x1b1459082248083 0x22ba021c02b0ada) (w 0x1d7c3c980770232 0x31c02782b50d92 0x7ec0ee82ae809f 0x1b1419789b3064e)) (q (w 0xfc027802b0ada 0x1042b688bd0086 0x92020c32f0056 0xd44626828d0d8a) (w 0x8442e38010804b 0x6cc0f382ad04ea 0x12e406480250ada 0xd341a889df030e)))) (q (q (q (w 0x371407a82d916d2 0x10414688e5189a 0xc01586c5065e 0x2d40078790804b) (w 0x18940564041818e 0x19cc32a80068087 0x2172003c0030056 0x35a027c0b50d92)) (q (w 0x213c42e889f0132 0x1c013804f0026 0xc015832f004a 0x34c020803e804b) (w 0x4a020c02b000e 0x282c05d885d0492 0x11242fb81690a82 0xacc0e3825b04a6))) (q (q (w 0x846708065055e 0x6b40fd81f5065e 0xac2bc81d10b4e 0x9400380030082) (w 0x10636487928043 0x5a43d6404f90d2 0x31c19782b31136 0xe6c6208c770c16)) (q (w 0x942bc813b009e 0x1c01080cb007e 0xca001c0030056 0x180418e4007819a) (w 0x309424a81e28043 0x13242638182804b 0xce12480728057 0xca027c0b510b5))))))))) (q (q (q (q (q (q (q (w 0x13c07a8491054e 0x2f2019c0030316 0xcc030c8850922 0x12c3b64033809e) (w 0x225c70d8b0705aa 0xa0400f80f506a6 0x874029401f8af2 0xc286839b0afa)) (q (w 0xcc00f806080cb 0x240064033809e 0xc02784910066 0x225c07581c08067) (w 0x31da027c5c506a6 0x1e44033c00301c6 0xce0198063196e 0x1a600180f90a91))) (q (q (w 0xec019c03308d5 0x18cc15c852480d7 0x1ac01980030d16 0x85c18280528067) (w 0xc1cd811900a7 0xa7c06e825480d7 0x38c00740718006 0x1e6001802700e7)) (q (w 0x1e431d8cc5008d 0x192023c03308ee 0x11e02380330caa 0x33d402cc01f00b1) (w 0x11c01982c907ce 0x1cc3ca403380d6 0xcc23540478006 0x19638f8dd88067)))) (q (q (q (w 0xce01980670f11 0xcc004c0030011 0x19e07f80f68067 0x14a035c0030105) (w 0xc019839b0b0e 0x298403f89808067 0x69c29b40538006 0xc099407386a6)) (q (w 0x1fe152802c80f7 0x602041c06d0985 0x1f41dd8a9d04ca 0x20c22a883b0116) (w 0x3da048c003002e 0x1c048833900f6 0x1e0668003002e 0xb0a03dc003035d))) (q (q (w 0xc07140998006 0x2ae00182b8813f 0xa72056c00302f9 0xc0ca40af8006) (w 0x2ee00182f48163 0x58a05ec00302b5 0xc17c40c18006 0x316001841c8187)) (q (w 0x10da063c0030301 0xc21d40c98006 0x34e001843e819f 0x22206ac00308e5) (w 0xc21740898006 0x36600180d881bb 0xce200bc003002d 0xc06f40e18006))))) (q (q (q (q (w 0x38e00184fa81bf 0xbaa072c00305fd 0xc0ac40e98006 0x3be00180f881db) (w 0x4aa079c0030315 0xc00a40f98006 0x3ee00181be802b 0x28a083c0030321)) (q (w 0xc05240a38006 0xe60018038814b 0x2832001c00300b9 0x1762ff80c50dd6) (w 0x14a088c1a70909 0x39c55285950056 0xae1a983e70066 0x14cc3068cdb0131))) (q (q (w 0x384058839f01a6 0x32bc029c0e517ee 0x185c03440d389c6 0x46c2b6804e8227) (w 0x3cc248802b009f 0x69444041158232 0x43632a810c822f 0x4560898115022e)) (q (w 0x1d043538e090719 0x10b419084d50e6e 0x17bc2f886410a7e 0x19fc5838c2501e2) (w 0x452078c5c51b02 0x21c208ac6730016 0x454480886f09b2 0xec4404125809e)))) (q (q (q (w 0x68437f86d88253 0x2c092412b86a6 0x17ec25e41258ce6 0x28425984cf0d42) (w 0x33841948ced1bb2 0x2a94350888d099e 0x19cc1f386290af2 0x49408a83530caa)) (q (w 0x1e542c380d28143 0x3314050865510de 0x19cc00581250c76 0x210404081728143) (w 0x3ac44b40d38066 0xf0409b8b5f0b86 0x3842d18ad710a6 0x192c04c83a30cde))) (q (q (w 0x40404a80c1015e 0x3cc0428273024e 0x32c04b80770232 0x2c2404c40858066) (w 0x4d407680c10712 0x17e445588530a1a 0x67c4a0828b0be6 0x4640158251010a)) (q (w 0xcc06980cb06a6 0x1baa015c0f30142 0x17fc50680c50d3e 0x46407780690c6e) (w 0x21607980331096 0x3cc077805d00d1 0x1fc1d3405d8232 0x3374363406984a2)))))) (q (q (q (q (q (w 0xeac31d83531942 0x3d408c8353161e 0x101442c803300d2 0x28442c80f506a6) (w 0x195402e802b010a 0xcc015808500d2 0x204128402b8142 0x2cc01980a11082)) (q (w 0x33ea040c0a10066 0x2341e080a70cee 0xe8c22c80a300da 0x9440648d3b012e) (w 0xd4c67083250c52 0x1cc429857d0a1a 0x32c019802b0af2 0x275a036c0a10102))) (q (q (w 0x168c38f852b08be 0x378c19481310cb6 0x1b431d8aa506ee 0x3384429850d0afa) (w 0xd4c14080730256 0x15e404080cb10aa 0x1b601580a107ce 0x2060198901093d)) (q (w 0x280c267859d0061 0x1a432a86730d42 0xac03680810066 0x13436940858142) (w 0x1a431d8cc5010a 0x1b4019802b0102 0xfc425402b8142 0x7ac0818026807f)))) (q (q (q (w 0x39406f807480db 0x1b432a80270103 0xb7c04040858056 0x1e6c015888303c2) (w 0x4c42e4081810a 0xcc040808590b2 0x98c47c40818056 0x1c54080c70332)) (q (w 0x116427480170152 0xe0c4418aa10062 0xcc015803f0196 0x172040c0810922) (w 0x3bc08988d30a7a 0xac01980810212 0x206009825c80bb 0x19543bf84590379))) (q (q (w 0xcc015801300da 0x41c25e408d8922 0x138407f80f709ea 0x1e6c04accaf0c3a) (w 0x3fc69d80f70162 0x220c30e84e1195e 0x236015805d011a 0x1c3268021016d)) (q (w 0x4441c1834b0062 0x21bc44184e910b2 0x17401580330102 0x1540854021811a) (w 0x1c00b88f90542 0x54c36f8140800f 0x27742748007013a 0x3d44418003033e))))) (q (q (q (q (w 0x84046808110b2 0x2043cd80330056 0xe0158033011a 0x3594657858700a5) (w 0xac3cf800309c6 0x1c2728002800f 0x143c05c879e800f 0x139400380030056)) (q (w 0x40c03a40038006 0x1e2465780e501c2 0x139440b40078006 0x1244001881b01ae) (w 0x19cc35085048043 0x40c3c4402b8c52 0x106c224802b00a7 0x19a015c5c50ade))) (q (q (w 0xac40b8617005e 0x15bc14084e3195e 0x2c40885c5000e 0x1e01080030ce6) (w 0x196c2d58d8514a1 0xd541a7899116ce 0x171431d81d719ba 0x143c6028c9b1036)) (q (w 0x2044034881307ce 0x205c405880d009a 0xc01980070a8a 0x17c03440038012) (w 0x185c07d400784a2 0x41407080988017 0x219a010c4a90e12 0xae001886503fa)))) (q (q (q (w 0x1ea007c09f001d 0x138c021402f8296 0xb542a58aa48067 0x9040a54043961e) (w 0x27c09f80a50132 0x217a02ac60f0006 0x176001880f00e6 0x13a02fc0730f29)) (q (w 0x14c40c404f803a 0x30a027c04f00a7 0xef4271818f0e12 0x1cc67083250236) (w 0x13c69d8b0b06a6 0x13e08b80530006 0xca45b3801d01b5 0x17342e5822f03ee))) (q (q (w 0x2d40738aa50b2a 0x18ec32a83e70ce6 0x13c0018cc706a6 0x11419f880a80a7) (w 0x1e242e683290662 0x262c11681ed1b6e 0xf9c0bd880f1576 0x1402033c0030c76)) (q (w 0x16942598773019a 0x33b43a08dd909aa 0x16542e68ce103f2 0x22345528377099e) (w 0xd4c0298b0b0502 0x13c32a86a100ce 0x13c08680030ce6 0x1cc24f404f8012))))))) (q (q (q (q (q (q (w 0x2c02740539016 0x203c662885e80cf 0xcfc53640758006 0xcc402285cd0b96) (w 0x2d0c02f8c17032e 0x169435e857500e6 0x189c40840458502 0x19c1408075008a)) (q (w 0x18ec314804d07ce 0x116004804f011e 0xf72027c00f023d 0x38c07b84550752) (w 0x4743c880bb002a 0x13c42080f110a6 0x21642b9877108b2 0x2144410802d10b6))) (q (q (w 0xc1a9804510aa 0x292c1b985ec802b 0x172c19483311206 0x26040f684b50b9a) (w 0x21642b9888d154a 0x16941a988551042 0xc0228851002a 0x13466e8852805b)) (q (w 0xd4c0228015005a 0x1f4576802e802b 0x38c07b883b1a9e 0xc06784590106) (w 0x12d419f8010805b 0x378c47683291bb2 0x216c2d2888d06ee 0x33841928791005a)))) (q (q (q (w 0x13469d87710256 0xa042ba87c310a6 0x20844068353002a 0xc022885510a2) (w 0x1b3405640118012 0xd4c01240158d5a 0x17142b98011112e 0x18a400884910056)) (q (w 0x36004800c804b 0x960088491004a 0xb600885cb1b41 0x1ae46c784a302f1) (w 0x12c2e685f70526 0xaac44b8cbb05aa 0x6c00c80f51c36 0x15cc0168b05004a))) (q (q (w 0x18a400884910056 0x34008801f06a6 0x932006c0110922 0x146c00a85f70002) (w 0x17346c2889916e6 0x223419483310b2a 0x15cc4c081ed154a 0x331c31d80110b4a)) (q (w 0x1792000c353001a 0x44000885f023a 0xc1a9800d198e 0xca467680648003) (w 0x173426784d119c2 0xa04552888d06ee 0x441a980010af2 0x18a400686550d42))))) (q (q (q (q (w 0x3c3c440018ce6 0xf9c0008abb0416 0x2400180110922 0x217c2b7805c8003) (w 0xc0008865009a 0x18040358792801b 0x219400680ef0386 0x1e6a00cc0030002)) (q (w 0xc00080ef0112 0x18cc06e879a8037 0x6e000801b003f 0x3bc012c00f0f35) (w 0x4012402b8002 0x5a42b28522805b 0x180406a83890c6a 0xbe04f806b091e))) (q (q (w 0x1e2400081cb0251 0xb4026802f008b 0x400d81290056 0xe5402b401b8032) (w 0x1a7c05580350cda 0x7c0018d3b0d6a 0x15200fc01b0002 0x17c5a1806b064a)) (q (w 0x13400081290aea 0xb64ed88108057 0x642d2804d0056 0xa04000801f0252) (w 0x6600080250036 0x331c437811d0085 0x205c094835301ea 0x40088491074e)))) (q (q (q (w 0x1a7c091401b8032 0x7e07780010252 0x9600182e51405 0xd4c31d86d90dc5) (w 0x280c0008cc7032e 0x211410c8b430022 0x18ec0268025198e 0x107c06c8036804b)) (q (w 0xf641f08bd900de 0x17f4300831d060a 0x1f241d5810f01f6 0xf9c012880f1022) (w 0x6400d801f009a 0x7c32a80450006 0xcfa00dc01b009a 0x7e19885cd0b96))) (q (q (w 0xf9c43a8b43182e 0xa942d282810d7a 0x400c857500a6 0x9600d800d0022) (w 0xa942d282810059 0x400c857500a6 0x13400d800d0022 0x65c00f4025804a)) (q (w 0x943e18b43182e 0x14c15285a50d7a 0x6c140800d0aea 0xf9c00080110032) (w 0x137461388f88003 0x24000400d8242 0x21a402080128003 0x46000800310ca)))))) (q (q (q (q (q (w 0x7ac05a83f310b9 0x18200cc0010006 0x6600c800100c6 0xfc152806d000d) (w 0x31a003c0010032 0x220a00dc0a9024e 0x1c00fc88107e6 0x222a003c0010006)) (q (w 0x9c04f848f0712 0x252404240258002 0x1c32a80250026 0x2a02012c0010022) (w 0x2f4010401b8036 0x34404580f90136 0x138427a80e517ee 0x401288591106))) (q (q (w 0x123a010c0250f36 0x292c6d940259b9e 0x264413a86610c7a 0x169435e80150662) (w 0x312402d871b0052 0x8c28485a5120a 0xf9c00787970ad2 0x142404f8024802b)) (q (w 0x8c01f80150f12 0x8400880070ad2 0x5c00d40078002 0x13a43bd8aa108b2) (w 0x463cd80011106 0x2172003c009000e 0x1c4398001003a 0x2c5443440158002)))) (q (q (q (w 0x1e7a00dc0030002 0xfc007c001001e 0x5600080150036 0x31a403780bf01ed) (w 0x27c332829704b2 0x7602380128037 0x2b240e983d100a1 0x6c3af807708b2)) (q (w 0x1c009801d023a 0x2f40434007802a 0x560008883018e 0x302003c0070021) (w 0x73410080c5025a 0x13408781c300de 0x1c44280ef00e2 0x109c70640118002))) (q (q (w 0xf4102809f0472 0x70c03780e9018a 0x3bc038804d021e 0x140088655000e) (w 0x3bc49a8001109e 0x3e43214005800e 0x5341f081cd0796 0x180403b8459063a)) (q (w 0x3ec3cf877f0bfa 0x2c0028477009a 0xc00380ef021e 0x3bc08788d30002) (w 0x217a002c009000e 0x2c2c2ba856f009a 0x7a003c003000a 0x2e00c80010006))))) (q (q (q (q (w 0xc00584670075 0x4600080788017 0x33d400880590091 0x46000800507ce) (w 0x2c00881db1105 0x16fc007400b8002 0xfa005c0090016 0x3e000800b03aa)) (q (w 0x21a42bb8023004d 0xc000800f000a 0x138c081868c8023 0x15dc01180850022) (w 0x3c000888310d2 0x460058003000a 0x39418280d1049d 0x13d465780ff012a))) (q (q (w 0x138430e8d3b0f36 0x2c00280110026 0x5b419f40198066 0x15042e485c716ca) (w 0x1c2d28509034e 0x169435e800f000a 0x24c4b4808a800f 0x2c00980150072)) (q (w 0x3403e8198802b 0x5407080911076 0x5c2cf80831502 0xe0c274803108b2) (w 0x21d440b800710de 0x4c0348865106a 0x24001800f0016 0x3f2005c0110032)))) (q (q (w 0x3600588df0002 0x400181570015 0x1c2ca85408007 0x15ac0d382c907ce) (w 0x2c006807f0a12 0x73c002800f0006 0xe000800b009a 0x400180091035)) (w 0xb0b7e 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h12 h16 h28 h32 h44 h56 h58 h59 h64 h79 h100 h108 h110 h112 h120 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u14 := (R u32 (R u16 (R u12 Z789 12) 16) 32)
  have u8 := (R u32 (R u16 (R u12 Z794 12) 16) 32)
  have u48 := (R u32 (R u16 (R u12 Z796 12) 16) 32)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753174 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4047,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1039,(R u101 Z1895 101),(R u121 Z2937 121)⟩,⟨⟨Z289,Z4165,Z289,Z289⟩,(R u56 (R u32 Z1200 32) 56),(R (R Z2142 u58 58) u170 170),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z554,(R (R Z1446 u76 76) u96 96),(R u112 (R (R Z2485 u80 80) u110 110) 112),Z3633⟩,⟨Z908,(R u101 (R u65 Z1692 65) 101),(R u100 Z2681 100),(R Z3941 u14 14)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4083,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1068 85),(R u101 Z1941 101),(R u121 Z3039 121)⟩,⟨(R Z401 u80 80),(R u121 Z1274 121),Z2207,(R (R Z3312 u96 96) u120 120)⟩,⟨(R u79 Z648 79),(R u85 Z1493 85),(R (R Z2566 u58 58) u178 178),Z3690⟩,⟨Z941,Z1755,(R u101 (R u85 Z2746 85) 101),Z3981⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4114,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1108 85),(R u101 Z1997 101),(R u57 Z3117 57)⟩,⟨(R u65 Z447 65),(R Z1337 u122 122),(R u101 Z2316 101),Z3418⟩,⟨(R u79 Z761 79),Z1545,(R (R Z2616 u59 59) u179 179),Z3757⟩,⟨Z972,(R u100 Z1801 100),(R Z2803 u120 120),Z4004⟩⟩,⟨⟨⟨Z139,Z4142,Z139,Z139⟩,(R u85 Z1157 85),(R u57 Z2074 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z503,Z1384,(R u112 Z2414 112),Z3505⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1595 79),Z2645,(R Z3898 u8 8)⟩,⟨Z1017,(R (R u100 Z1869 100) u108 108),(R Z2856 u120 120),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4052,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1046 21),Z1905,(R u121 Z2941 121)⟩,⟨(R Z296 u69 69),(R (R Z1232 u96 96) u120 120),(R (R (R Z2166 u108 108) u110 110) u122 122),Z3252⟩,⟨Z558,(R u21 Z1455 21),(R u57 Z2490 57),Z3642⟩,⟨Z923,Z1712,Z2688,(R Z3945 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4089,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1076,(R u37 Z1960 37),Z3052⟩,⟨(R Z405 u80 80),Z1293,(R Z2218 u108 108),Z3321⟩,⟨(R u79 Z660 79),(R u32 Z1504 32),Z2586,Z3703⟩,⟨Z946,Z1763,(R u56 Z2766 56),Z3985⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4119,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1112 85),Z2011,(R u121 Z3137 121)⟩,⟨(R u12 Z462 12),Z1341,Z2346,Z3445⟩,⟨(R u79 Z770 79),(R Z1550 u96 96),Z2625,Z3810⟩,⟨Z982,Z1811,(R u56 Z2813 56),Z4011⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z4147,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,(R u85 Z1167 85),(R u121 Z2093 121),(R (R Z3205 u110 110) u122 122)⟩,⟨(R Z509 u76 76),Z1389,(R u112 (R u79 Z2418 79) 112),Z3521⟩,⟨Z883,(R u79 Z1599 79),Z2649,(R Z3902 u8 8)⟩,⟨Z1023,(R u37 Z1875 37),(R (R (R u56 Z2881 56) u64 64) u184 184),Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4058,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1057 21),(R u37 Z1910 37),(R (R u121 Z2945 121) u122 122)⟩,⟨Z333,(R u57 Z1245 57),Z2170,Z3260⟩,⟨(R u16 (R u12 Z570 12) 16),(R u21 Z1462 21),Z2547,Z3651⟩,⟨Z927,(R Z1734 u36 36),Z2700,(R Z3951 u14 14)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4093,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1081 21),(R u37 Z1972 37),(R Z3100 u122 122)⟩,⟨(R u1 Z420 1),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2222,Z3326⟩,⟨Z705,(R u32 Z1515 32),(R Z2592 u122 122),Z3747⟩,⟨Z959,Z1785,Z2770,Z3992⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4125,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1133 21),(R u112 Z2046 112),(R u121 Z3150 121)⟩,⟨(R u12 Z474 12),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2394,Z3491⟩,⟨(R (R u79 Z774 79) u80 80),(R u32 Z1558 32),Z2636,Z3822⟩,⟨Z989,(R u100 Z1850 100),Z2824,Z4015⟩⟩,⟨⟨⟨Z179,Z4152,Z179,Z179⟩,Z1180,(R u121 Z2106 121),(R (R Z3210 u110 110) u122 122)⟩,⟨(R u12 Z520 12),Z1393,Z2425,Z3557⟩,⟨Z898,(R u32 (R u16 Z1614 16) 32),Z2656,(R Z3908 u8 8)⟩,⟨Z1028,(R u37 Z1880 37),(R u57 Z2924 57),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4063,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1062 85),(R u101 Z1934 101),(R u121 Z3029 121)⟩,⟨(R u79 Z344 79),Z1256,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3291⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u85 Z1482 85),Z2560,Z3666⟩,⟨Z932,(R u100 Z1751 100),(R u37 (R u21 Z2720 21) 37),(R Z3956 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4099,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1104 85),(R u101 Z1987 101),Z3105⟩,⟨(R u65 Z440 65),Z1326,(R u37 Z2284 37),Z3353⟩,⟨(R (R Z720 u80 80) u110 110),Z1533,Z2606,Z3753⟩,⟨Z968,(R u100 Z1797 100),Z2797,Z3998⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4130,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1143 21),(R u112 (R u100 Z2055 100) 112),Z3178⟩,⟨Z491,Z1372,(R u112 Z2409 112),Z3498⟩,⟨(R u21 (R u1 Z836 1) 21),Z1571,Z2641,Z3866⟩,⟨(R (R Z1013 u28 28) u148 148),(R (R u100 Z1865 100) u108 108),Z2851,Z4020⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4158,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u56 (R u32 Z1191 32) 56),Z2135,Z3227⟩,⟨Z532,Z1435,(R u112 Z2469 112),Z3602⟩,⟨Z902,(R u37 (R u1 Z1666 1) 37),(R u56 Z2665 56),(R Z3913 u8 8)⟩,⟨Z1035,(R u101 Z1889 101),(R u57 Z2928 57),Z4042⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4048,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1040,(R u101 Z1898 101),(R u121 Z2938 121)⟩,⟨⟨Z290,Z4166,Z290,Z290⟩,Z1214,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z555 79),Z1447,(R u112 (R (R Z2486 u80 80) u108 108) 112),Z3635⟩,⟨Z920,(R u101 (R u65 Z1698 65) 101),Z2682,(R Z3942 u14 14)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4084,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1069 85),(R Z1957 u110 110),(R u121 Z3040 121)⟩,⟨Z402,(R u121 Z1277 121),Z2213,Z3317⟩,⟨Z651,Z1496,(R (R Z2567 u58 58) u178 178),Z3691⟩,⟨Z943,Z1756,Z2753,Z3982⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4116,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1109 85),(R u101 Z1998 101),(R u57 Z3118 57)⟩,⟨(R u65 Z450 65),(R Z1338 u122 122),(R u101 Z2320 101),Z3427⟩,⟨(R u79 Z763 79),Z1546,(R (R Z2618 u59 59) u179 179),Z3765⟩,⟨Z979,Z1808,Z2806,Z4006⟩⟩,⟨⟨⟨Z141,Z4143,Z141,Z141⟩,(R u85 Z1158 85),(R u57 Z2076 57),Z3186⟩,⟨Z504,Z1385,(R u112 (R u79 Z2415 79) 112),Z3506⟩,⟨(R u85 (R u65 Z868 65) 85),(R u79 Z1596 79),Z2646,(R Z3899 u8 8)⟩,⟨Z1020,(R (R u100 Z1870 100) u108 108),(R u56 Z2863 56),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4054,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1048 21),(R u37 Z1906 37),(R u121 Z2942 121)⟩,⟨(R Z298 u69 69),Z1235,(R (R Z2167 u108 108) u122 122),Z3257⟩,⟨(R Z562 u76 76),(R u21 Z1456 21),Z2511,Z3644⟩,⟨Z924,Z1729,(R u100 Z2689 100),(R Z3947 u14 14)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4090,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1077 21),(R u37 Z1961 37),Z3085⟩,⟨Z406,Z1305,(R Z2219 u108 108),Z3322⟩,⟨(R Z669 u69 69),Z1507,(R Z2588 u122 122),Z3742⟩,⟨Z954,Z1765,(R u56 Z2767 56),Z3986⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4121,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,(R (R (R Z2033 u8 8) u36 36) u48 48),(R u121 Z3138 121)⟩,⟨(R u12 Z463 12),Z1352,(R (R Z2351 u14 14) u48 48),Z3449⟩,⟨(R (R u79 Z771 79) u80 80),Z1553,Z2626,Z3816⟩,⟨Z983,Z1817,(R u56 Z2814 56),Z4012⟩⟩,⟨⟨⟨Z173,Z4148,Z173,Z173⟩,(R u85 Z1168 85),(R u121 Z2096 121),(R Z3206 u122 122)⟩,⟨Z512,Z1390,Z2420,Z3522⟩,⟨Z894,(R Z1601 u96 96),Z2651,(R Z3904 u8 8)⟩,⟨Z1024,(R u37 Z1876 37),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4059,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1911 37),(R u121 Z3026 121)⟩,⟨(R u79 Z334 79),(R u57 Z1248 57),Z2181,Z3261⟩,⟨(R u16 (R u12 Z576 12) 16),(R Z1470 u157 157),Z2548,Z3661⟩,⟨Z928,(R Z1735 u36 36),(R u37 (R u21 Z2710 21) 37),(R Z3953 u14 14)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4094,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1083 21),(R u37 Z1973 37),(R (R Z3101 u108 108) u122 122)⟩,⟨(R Z429 u137 137),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2276,Z3327⟩,⟨Z714,Z1518,(R Z2593 u122 122),Z3749⟩,⟨Z960,(R Z1787 u36 36),Z2771,Z3995⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4126,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1140 21),(R u112 (R u100 Z2048 100) 112),Z3155⟩,⟨(R u12 Z475 12),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2399,Z3493⟩,⟨(R (R u79 Z775 79) u80 80),(R u32 Z1560 32),Z2637,Z3823⟩,⟨Z990,(R u100 Z1854 100),Z2832,Z4016⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4153,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1182,(R u121 Z2109 121),Z3211⟩,⟨(R u12 Z521 12),Z1422,(R u79 Z2426 79),Z3559⟩,⟨Z899,(R u32 (R u16 Z1620 16) 32),(R u56 Z2658 56),(R Z3910 u8 8)⟩,⟨Z1029,(R u37 Z1882 37),(R u57 Z2925 57),Z4037⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4064,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1064 85),(R u101 Z1935 101),(R u121 Z3036 121)⟩,⟨(R u79 Z346 79),(R u121 Z1265 121),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u112 Z3293 112)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u85 Z1487 85),(R (R Z2562 u58 58) u178 178),Z3668⟩,⟨Z933,(R u100 Z1752 100),(R u101 (R u85 Z2736 85) 101),(R Z3958 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4100,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1105 85),(R u101 Z1988 101),(R u57 Z3106 57)⟩,⟨(R u65 Z441 65),Z1328,(R u37 Z2287 37),Z3357⟩,⟨(R (R Z721 u80 80) u110 110),Z1536,Z2610,Z3754⟩,⟨Z969,(R u100 Z1798 100),Z2798,Z4001⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4131,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1144 21),Z2064,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z492,Z1373,(R u112 Z2411 112),Z3500⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1579 u15 15),Z2642,Z3868⟩,⟨(R (R Z1014 u28 28) u148 148),(R (R u100 Z1866 100) u108 108),Z2852,Z4021⟩⟩,⟨⟨⟨Z284,Z4159,Z284,Z284⟩,(R u32 Z1193 32),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3231⟩,⟨(R Z538 u15 15),(R (R Z1441 u76 76) u96 96),(R u112 (R (R Z2482 u108 108) u110 110) 112),Z3610⟩,⟨Z903,(R u37 (R u1 Z1672 1) 37),Z2675,(R Z3915 u8 8)⟩,⟨Z1036,(R u101 Z1890 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4043⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4049,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1041,(R u101 Z1901 101),(R u121 Z2939 121)⟩,⟨⟨Z291,Z4167,Z291,Z291⟩,Z1220,Z2152,Z3239⟩,⟨(R u79 Z556 79),(R u21 Z1449 21),(R u112 (R (R (R Z2487 u80 80) u108 108) u110 110) 112),Z3639⟩,⟨Z921,(R u101 (R u65 Z1703 65) 101),(R u100 Z2683 100),(R Z3943 u14 14)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4087,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1073 85),Z1958,(R u121 Z3041 121)⟩,⟨(R Z403 u80 80),(R u121 Z1280 121),Z2214,Z3318⟩,⟨(R u79 Z656 79),Z1500,Z2579,Z3694⟩,⟨Z944,Z1757,(R u56 Z2764 56),Z3983⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4117,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1110 85),(R u101 Z2000 101),Z3129⟩,⟨Z455,(R Z1339 u122 122),(R Z2325 u110 110),Z3428⟩,⟨(R u79 Z765 79),(R Z1547 u96 96),(R (R Z2619 u59 59) u179 179),Z3773⟩,⟨Z980,Z1809,(R u56 Z2811 56),Z4007⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4145,(R u12 Z149 12),(R u12 Z149 12)⟩,(R u85 Z1159 85),(R u57 Z2080 57),Z3193⟩,⟨Z505,Z1387,(R u112 Z2416 112),Z3517⟩,⟨(R u85 (R u65 Z873 65) 85),Z1597,Z2647,(R Z3900 u8 8)⟩,⟨Z1021,(R u37 Z1873 37),(R u56 Z2866 56),Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4055,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1050 21),(R u37 Z1907 37),(R u121 Z2943 121)⟩,⟨(R u79 Z331 79),(R u57 Z1239 57),(R (R Z2168 u110 110) u122 122),Z3258⟩,⟨(R u16 (R u12 Z566 12) 16),(R u21 Z1458 21),(R u121 Z2516 121),Z3645⟩,⟨Z925,Z1730,(R u100 Z2693 100),(R Z3948 u14 14)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4091,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1078 21),(R u37 Z1969 37),Z3096⟩,⟨(R u1 Z408 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2220 u108 108),Z3323⟩,⟨Z702,(R u32 Z1511 32),(R Z2589 u122 122),Z3745⟩,⟨Z956,Z1782,(R u56 Z2768 56),Z3990⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4122,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1130 21),(R u112 (R u100 Z2042 100) 112),(R u121 Z3143 121)⟩,⟨Z469,Z1358,(R (R Z2353 u14 14) u48 48),Z3488⟩,⟨(R (R u79 Z772 79) u80 80),(R u32 Z1554 32),Z2627,Z3817⟩,⟨Z985,(R u100 Z1845 100),(R u56 Z2815 56),Z4013⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4149,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1170 85),(R u121 Z2100 121),(R (R Z3207 u110 110) u122 122)⟩,⟨(R u12 Z515 12),Z1391,(R u79 Z2421 79),Z3524⟩,⟨Z896,(R u32 Z1608 32),(R u56 Z2652 56),(R Z3905 u8 8)⟩,⟨Z1026,(R u37 Z1878 37),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4060,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),(R u37 Z1913 37),(R u121 Z3027 121)⟩,⟨(R u79 Z335 79),(R u57 Z1251 57),Z2188,Z3262⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u85 Z1475 85),Z2551,Z3663⟩,⟨Z929,(R u100 Z1749 100),(R u37 (R u21 Z2716 21) 37),(R Z3954 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4097,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1085 21),(R u101 Z1985 101),(R (R Z3102 u108 108) u122 122)⟩,⟨(R u65 Z434 65),Z1316,(R u37 Z2278 37),Z3328⟩,⟨(R Z718 u80 80),(R Z1525 u14 14),Z2594,Z3750⟩,⟨Z962,(R Z1788 u36 36),Z2778,Z3996⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4127,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1141 21),(R u100 Z2050 100),Z3158⟩,⟨Z479,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2404 u15 15) u48 48),Z3495⟩,⟨(R u79 Z776 79),(R u32 Z1562 32),Z2639,Z3825⟩,⟨Z992,(R u100 Z1856 100),Z2849,Z4017⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4156,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u32 Z1187 32),Z2112,Z3225⟩,⟨(R u12 Z522 12),Z1424,(R u79 Z2427 79),Z3560⟩,⟨Z900,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u56 Z2660 56),(R Z3911 u8 8)⟩,⟨Z1032,(R u37 Z1885 37),(R u57 Z2926 57),Z4039⟩⟩⟩,⟨⟨⟨⟨Z35,Z4081,Z35,Z35⟩,(R u85 Z1065 85),(R u101 Z1937 101),(R u121 Z3037 121)⟩,⟨(R Z349 u69 69),(R u121 Z1268 121),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u112 Z3296 112)⟩,⟨(R u79 Z645 79),(R u85 Z1488 85),(R (R Z2563 u58 58) u178 178),Z3670⟩,⟨Z934,(R u100 Z1753 100),(R u101 (R u85 Z2742 85) 101),(R Z3959 u14 14)⟩⟩,⟨⟨⟨Z87,Z4101,Z87,Z87⟩,(R u85 Z1106 85),(R u101 Z1995 101),(R u57 Z3111 57)⟩,⟨(R u65 Z443 65),Z1331,(R u37 Z2290 37),Z3359⟩,⟨(R Z722 u110 110),Z1543,Z2613,Z3755⟩,⟨Z970,(R u100 Z1799 100),Z2799,Z4002⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4132,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1154 u151 151),(R u57 Z2067 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z495,Z1375,(R u112 (R u79 Z2412 79) 112),Z3501⟩,⟨(R u21 (R u1 Z847 1) 21),(R u79 Z1591 79),Z2643,Z3872⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z1867 100),(R Z2853 u120 120),Z4023⟩⟩,⟨⟨⟨Z287,Z4160,Z287,Z287⟩,(R u56 Z1195 56),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z550 79),(R (R Z1443 u76 76) u96 96),(R u112 (R (R (R Z2483 u80 80) u108 108) u110 110) 112),Z3613⟩,⟨Z904,(R u37 (R u1 Z1677 1) 37),(R u100 Z2676 100),(R Z3916 u8 8)⟩,⟨Z1037,(R u101 Z1891 101),(R u121 Z2935 121),Z4044⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4051,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1044 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121)⟩,⟨Z293,(R (R Z1230 u96 96) u120 120),(R (R (R Z2164 u108 108) u110 110) u122 122),Z3246⟩,⟨(R u79 Z557 79),(R u21 Z1452 21),Z2488,Z3641⟩,⟨Z922,(R u101 (R u65 Z1704 65) 101),(R u100 Z2687 100),(R Z3944 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4088,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1959 37),Z3050⟩,⟨(R Z404 u80 80),Z1288,(R Z2217 u108 108),Z3319⟩,⟨(R u79 Z657 79),(R u32 Z1501 32),Z2583,Z3696⟩,⟨Z945,Z1758,(R u56 Z2765 56),Z3984⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4118,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1111 85),Z2009,(R u121 Z3132 121)⟩,⟨Z459,(R Z1340 u122 122),Z2335,Z3441⟩,⟨(R u79 Z766 79),(R Z1548 u96 96),(R (R Z2620 u59 59) u179 179),Z3774⟩,⟨Z981,Z1810,(R u56 Z2812 56),Z4008⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4146,(R u12 Z155 12),(R u12 Z155 12)⟩,(R u85 Z1166 85),Z2086,Z3199⟩,⟨(R Z506 u76 76),Z1388,(R u112 (R u79 Z2417 79) 112),Z3519⟩,⟨(R u85 (R u65 Z875 65) 85),(R u79 Z1598 79),(R u56 Z2648 56),(R Z3901 u8 8)⟩,⟨Z1022,(R u37 Z1874 37),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4057,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1052 21),(R u37 Z1908 37),(R u121 Z2944 121)⟩,⟨Z332,(R u57 Z1242 57),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3259⟩,⟨(R u12 Z567 12),(R u21 Z1461 21),Z2541,Z3649⟩,⟨Z926,Z1732,(R Z2695 u120 120),(R Z3950 u14 14)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4092,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1080 21),(R u37 Z1970 37),(R (R Z3099 u108 108) u122 122)⟩,⟨(R u1 Z414 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2221 u108 108),Z3325⟩,⟨Z703,(R u32 Z1513 32),(R Z2591 u122 122),Z3746⟩,⟨Z957,Z1784,(R u56 Z2769 56),Z3991⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4123,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1131 21),(R u100 Z2044 100),(R u121 Z3144 121)⟩,⟨(R u12 Z473 12),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2382,Z3489⟩,⟨(R (R u79 Z773 79) u80 80),(R u32 Z1557 32),Z2630,Z3820⟩,⟨Z988,(R u100 Z1848 100),Z2823,Z4014⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4151,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1171 85),(R u121 Z2102 121),(R (R Z3209 u110 110) u122 122)⟩,⟨(R u12 Z516 12),Z1392,(R u79 Z2424 79),Z3525⟩,⟨Z897,(R u32 (R u16 Z1609 16) 32),(R u56 Z2654 56),(R Z3907 u8 8)⟩,⟨Z1027,(R u37 Z1879 37),(R u57 Z2923 57),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4062,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1061 85),(R u101 Z1932 101),(R u121 Z3028 121)⟩,⟨(R u79 Z343 79),(R u57 Z1254 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3263⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u85 Z1481 85),Z2557,Z3665⟩,⟨Z930,(R u100 Z1750 100),(R u37 (R u21 Z2719 21) 37),(R Z3955 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4098,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1103 85),(R u101 Z1986 101),(R (R Z3104 u108 108) u122 122)⟩,⟨(R u65 Z437 65),Z1325,(R u37 Z2281 37),Z3351⟩,⟨(R (R Z719 u80 80) u110 110),Z1532,Z2604,Z3752⟩,⟨Z967,(R u100 Z1796 100),Z2796,Z3997⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4128,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1142 21),(R u112 Z2052 112),Z3167⟩,⟨(R Z484 u14 14),Z1369,(R (R Z2406 u15 15) u48 48),Z3496⟩,⟨Z830,Z1566,Z2640,Z3854⟩,⟨(R (R Z1011 u28 28) u148 148),(R u100 Z1857 100),Z2850,Z4018⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4157,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u56 Z1189 56),Z2117,Z3226⟩,⟨Z528,Z1429,(R u79 Z2428 79),Z3561⟩,⟨Z901,Z1659,Z2662,(R Z3912 u8 8)⟩,⟨Z1033,(R u37 (R Z1888 u5 5) 37),(R u57 Z2927 57),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4082,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1066 85),(R u101 Z1938 101),(R u121 Z3038 121)⟩,⟨(R Z400 u80 80),(R u121 Z1271 121),(R (R Z2196 u59 59) u171 171),(R u112 Z3302 112)⟩,⟨(R u79 Z647 79),(R u85 Z1490 85),(R (R Z2565 u58 58) u178 178),Z3689⟩,⟨Z936,(R u100 Z1754 100),(R u101 (R u85 Z2745 85) 101),(R Z3960 u14 14)⟩⟩,⟨⟨⟨Z88,Z4102,Z88,Z88⟩,(R u85 Z1107 85),(R u101 Z1996 101),(R u57 Z3112 57)⟩,⟨(R u65 Z446 65),(R Z1336 u122 122),(R Z2299 u173 173),Z3417⟩,⟨(R (R Z723 u80 80) u110 110),Z1544,(R (R Z2615 u59 59) u179 179),Z3756⟩,⟨Z971,(R u100 Z1800 100),(R Z2802 u120 120),Z4003⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4141,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),(R u57 Z2070 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z502,Z1381,(R u112 Z2413 112),Z3503⟩,⟨(R u21 (R u1 Z849 1) 21),Z1592,Z2644,(R (R Z3896 u8 8) u14 14)⟩,⟨Z1016,(R (R u100 Z1868 100) u108 108),(R Z2855 u120 120),Z4024⟩⟩,⟨⟨⟨Z288,Z4161,Z288,Z288⟩,(R u56 (R u32 Z1197 32) 56),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z551 79),(R (R Z1445 u76 76) u96 96),(R u112 (R (R (R Z2484 u80 80) u108 108) u110 110) 112),Z3632⟩,⟨Z906,(R u37 (R u1 Z1678 1) 37),Z2677,(R Z3917 u8 8)⟩,⟨Z1038,(R u101 Z1894 101),(R u121 Z2936 121),Z4045⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
