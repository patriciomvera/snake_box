import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 1106053) (lf 101716973625493) (lf 7047258153) (lf 1106053)) (node (lf 12147957909) (lf 4161241120) (lf 8523849851) (lf 12147957909)) (node (lf 999903581619568790) (lf 15101206673) (lf 3318163) (lf 999903581619568790)) (node (lf 163831125229612) (lf 1826911) (lf 139653010145376) (lf 163831125229612))) (node (node (lf 13355901063) (lf 1107986675349635222) (lf 138554371571884) (lf 13355901063)) (node (lf 14429659287) (lf 15503909063) (lf 9445872513900345131228) (lf 14429659287)) (node (lf 15100813465) (lf 9003002018649834291348) (lf 125353990062096) (lf 15100813465)) (node (lf 15906218149) (lf 17114587351) (lf 15906218149) (lf 15906218149))) (node (node (lf 11342651529) (lf 9224227824150620029082) (lf 59380607877168) (lf 11342651529)) (node (lf 17593863929864) (lf 1044949476048404616) (lf 9445881521099197104318) (lf 17593863929864)) (node (lf 125906229502117) (lf 123709622509721) (lf 116559507521576) (lf 125906229502117)) (node (lf 16040583343) (lf 15436906723) (lf 16040583343) (lf 16040583343))) (node (node (lf 7674638256168252850312) (lf 16980091053) (lf 1859763) (lf 7674638256168252850312)) (node (lf 14832328845) (lf 14027448463) (lf 3195179) (lf 14832328845)) (node (lf 127005338427527) (lf 123709890978005) (lf 1867876) (lf 127005338427527)) (node (lf 1466419) (lf 60480119693350) (lf 1466419) (lf 1466419)))) (node (node (node (lf 13221568645) (lf 9002857885867424759956) (lf 128108608659625) (lf 13221568645)) (node (lf 117110136316053) (lf 15369609413) (lf 16980599003) (lf 117110136316053)) (node (lf 1318945) (lf 14698602707) (lf 3342703) (lf 1318945)) (node (lf 12483674284) (lf 140202833862875) (lf 139653412798566) (lf 12483674284))) (node (node (lf 22541666230281) (lf 12416622745) (lf 1648386740300070958) (lf 22541666230281)) (node (lf 14429642899) (lf 127007486173319) (lf 9335178535360133824700) (lf 14429642899)) (node (lf 55528357437477) (lf 712726) (lf 92369177608216) (lf 55528357437477)) (node (lf 3288719399) (lf 53332690051105) (lf 3288719399) (lf 3288719399))) (node (node (lf 11610988677) (lf 68723570860085) (lf 2056437) (lf 11610988677)) (node (lf 7969714099905612644488) (lf 14631420108) (lf 17249059068) (lf 7969714099905612644488)) (node (lf 1026919682631049348) (lf 14564368537) (lf 126455112319016) (lf 1026919682631049348)) (node (lf 3288719401) (lf 6980149284) (lf 3288719401) (lf 3288719401))) (node (node (lf 14161207443) (lf 8523341871) (lf 16980549845) (lf 14161207443)) (node (lf 990895282853200020) (lf 16040845519) (lf 3326251) (lf 990895282853200020)) (node (lf 26940786647049) (lf 14832853205) (lf 117661971955796) (lf 26940786647049)) (node (lf 12148170899) (lf 131407143297191) (lf 12148170899) (lf 12148170899)))) (node (node (node (lf 13221666949) (lf 12819308711) (lf 1941613) (lf 13221666949)) (node (lf 117110136283269) (lf 15369543813) (lf 2072701) (lf 117110136283269)) (node (lf 6509830161) (lf 753749) (lf 3277179) (lf 6509830161)) (node (lf 4094009381) (lf 15101321431) (lf 4094009381) (lf 4094009381))) (node (node (lf 10268778631) (lf 8254890043) (lf 140203773255855) (lf 10268778631)) (node (lf 1761431) (lf 15637995657) (lf 69827176546398) (lf 1761431)) (node (lf 1315106070263595045) (lf 9076798002144061571222) (lf 117657945423896) (lf 1315106070263595045)) (node (lf 7449468967) (lf 141302345474265) (lf 7449468967) (lf 7449468967))) (node (node (lf 11745239183) (lf 68723570810925) (lf 2056439) (lf 11745239183)) (node (lf 7969822190145161560200) (lf 14832738501) (lf 3227927) (lf 7969822190145161560200)) (node (lf 11745435815) (lf 14832853147) (lf 123157382692916) (lf 11745435815)) (node (lf 3288670225) (lf 9003074085041039229124) (lf 3288670225) (lf 3288670225))) (node (node (lf 46732801155093) (lf 17114325179) (lf 16443416757) (lf 46732801155093)) (node (lf 14966841505) (lf 6510223377) (lf 3350935) (lf 14966841505)) (node (lf 468400752277356552) (lf 15101305045) (lf 139652204838996) (lf 468400752277356552)) (node (lf 29140480991253) (lf 9076870068535266164902) (lf 29140480991253) (lf 29140480991253)))) (node (node (node (lf 11208302727) (lf 16577454247) (lf 139104127590605) (lf 11208302727)) (node (lf 10268893331) (lf 1026937276964839556) (lf 141304224653533) (lf 10268893331)) (node (lf 10805780625) (lf 8117540287063797563540) (lf 1179664) (lf 10805780625)) (node (lf 12685025453) (lf 14967070935) (lf 12685025453) (lf 12685025453))) (node (node (lf 10268778629) (lf 16845873339) (lf 7449976881) (lf 10268778629)) (node (lf 13745439023113) (lf 14564237449) (lf 140204578824383) (lf 13745439023113)) (node (lf 99517145063557) (lf 123709622509781) (lf 138548666662936) (lf 99517145063557)) (node (lf 16040468655) (lf 9445746397716005126304) (lf 16040468655) (lf 16040468655))) (node (node (lf 13892968591) (lf 16980091067) (lf 2056419) (lf 13892968591)) (node (lf 12550627475) (lf 8707854109071898083468) (lf 3211559) (lf 12550627475)) (node (lf 15503532199) (lf 1810525) (lf 139650057355316) (lf 15503532199)) (node (lf 97318524493969) (lf 9003074083391570215076) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 12147925139) (lf 17114325167) (lf 16577781975) (lf 12147925139)) (node (lf 14966546575) (lf 123709085573265) (lf 3293533) (lf 14966546575)) (node (lf 8560081976655523119240) (lf 139103053717709) (lf 139652339056726) (lf 8560081976655523119240)) (node (lf 29140413874196) (lf 7047274597) (lf 29140413874196) (lf 29140413874196))))) (node (node (node (node (lf 9798992004) (lf 103915996881045) (lf 7047258153) (lf 9798992004)) (node (lf 14295441557) (lf 4161142816) (lf 8389615675) (lf 14295441557)) (node (lf 999903581619568782) (lf 14430150867) (lf 3260781) (lf 999903581619568782)) (node (lf 1433773) (lf 69825498701911) (lf 126459138850916) (lf 1433773))) (node (node (lf 13356032135) (lf 1107989974287171734) (lf 1957999) (lf 13356032135)) (node (lf 118207768879239) (lf 14430036103) (lf 9445872513900345131196) (lf 118207768879239)) (node (lf 15100813457) (lf 1761367) (lf 126453501706256) (lf 15100813457)) (node (lf 15906349229) (lf 17114587343) (lf 15906349229) (lf 15906349229))) (node (node (lf 9731940485) (lf 1548349) (lf 1007667) (lf 9731940485)) (node (lf 101715094462601) (lf 1044953874094915720) (lf 9445881518900173848766) (lf 101715094462601)) (node (lf 125906229436549) (lf 14564384921) (lf 117659019165736) (lf 125906229436549)) (node (lf 16040452239) (lf 1876069) (lf 16040452239) (lf 16040452239))) (node (node (lf 7674638256168252833928) (lf 1135011022429913260) (lf 1728691) (lf 7674638256168252833928)) (node (lf 14832607387) (lf 14966972615) (lf 3244331) (lf 14832607387)) (node (lf 15503515783) (lf 139103322218715) (lf 1884262) (lf 15503515783)) (node (lf 3959857203) (lf 6980165670) (lf 3959857203) (lf 3959857203)))) (node (node (node (lf 11074117765) (lf 9002839869819446395028) (lf 15638257833) (lf 11074117765)) (node (lf 12147925125) (lf 13758931077) (lf 16980598971) (lf 12147925125)) (node (lf 2214797329) (lf 14430134419) (lf 3252619) (lf 2214797329)) (node (lf 1417261) (lf 15101321435) (lf 139654889193596) (lf 1417261))) (node (node (lf 84122371432583) (lf 12416524441) (lf 140203773452495) (lf 84122371432583)) (node (lf 14429642899) (lf 1035945575865442438) (lf 9445872510601273245884) (lf 14429642899)) (node (lf 55528894308389) (lf 122610110881943) (lf 98966247473176) (lf 55528894308389)) (node (lf 4228259887) (lf 53332622934048) (lf 4228259887) (lf 4228259887))) (node (node (lf 13758472325) (lf 4094074925) (lf 2007267) (lf 13758472325)) (node (lf 7969822190145161576596) (lf 14027432133) (lf 17249059040) (lf 7969822190145161576596)) (node (lf 1368103) (lf 15101272217) (lf 139649252048936) (lf 1368103)) (node (lf 401455) (lf 130307497681061) (lf 401455) (lf 401455))) (node (node (lf 14161240211) (lf 1432213954964701230) (lf 16980549813) (lf 14161240211)) (node (lf 990895282853200012) (lf 16040714383) (lf 3178813) (lf 990895282853200012)) (node (lf 468400752277372964) (lf 16980353243) (lf 123159530176596) (lf 468400752277372964)) (node (lf 1532083) (lf 9076870068535266394310) (lf 1532083) (lf 1532083)))) (node (node (node (lf 13221798021) (lf 12819308695) (lf 8389501029) (lf 13221798021)) (node (lf 7822230218758660702340) (lf 125908377247941) (lf 68727664902236) (lf 7822230218758660702340)) (node (lf 1319065) (lf 6174711828) (lf 83572547584016) (lf 1319065)) (node (lf 7315234853) (lf 15101321423) (lf 7315234853) (lf 7315234853))) (node (node (lf 11342520455) (lf 8254906427) (lf 131407076245678) (lf 11342520455)) (node (lf 14429642887) (lf 15638077637) (lf 69827176546366) (lf 14429642887)) (node (lf 99517413531813) (lf 9076770979996205891734) (lf 123155503644696) (lf 99517413531813)) (node (lf 7449600047) (lf 9445746397716005191888) (lf 7449600047) (lf 7449600047))) (node (node (lf 13892722831) (lf 11658900734477227950124) (lf 2023651) (lf 13892722831)) (node (lf 1269907) (lf 15906480325) (lf 3195173) (lf 1269907)) (node (lf 96218610196615) (lf 14967070875) (lf 125356405981236) (lf 96218610196615)) (node (lf 401449) (lf 9003074085041039229092) (lf 401449) (lf 401449))) (node (node (lf 10268876947) (lf 1564847) (lf 17114783975) (lf 10268876947)) (node (lf 10403111055) (lf 184724396580880) (lf 3293521) (lf 10403111055)) (node (lf 101716168335525) (lf 139103322218701) (lf 123159664394326) (lf 101716168335525)) (node (lf 33538661720085) (lf 9076870067985174806694) (lf 33538661720085) (lf 33538661720085)))) (node (node (node (lf 13355786375) (lf 855785096216887446) (lf 139104127590573) (lf 13355786375)) (node (lf 10268893331) (lf 14430101703) (lf 141304224653501) (lf 10268893331)) (node (lf 15100813465) (lf 9003002018649834406036) (lf 116557896908816) (lf 15100813465)) (node (lf 15906250925) (lf 17114587355) (lf 15906250925) (lf 15906250925))) (node (node (lf 11342520453) (lf 16845889723) (lf 60480388137040) (lf 11342520453)) (node (lf 18143619768329) (lf 15638077577) (lf 9445881521099734106334) (lf 18143619768329)) (node (lf 125906229469349) (lf 14564384981) (lf 139648178307096) (lf 125906229469349)) (node (lf 12819226791) (lf 9445746397715736690848) (lf 12819226791) (lf 12819226791))) (node (node (lf 927837190414786694) (lf 12685058221) (lf 2056403) (lf 927837190414786694)) (node (lf 10805797013) (lf 14027448519) (lf 3227943) (lf 10805797013)) (node (lf 127004935774343) (lf 68725987057749) (lf 1736788) (lf 127004935774343)) (node (lf 97318390276241) (lf 9003074085041038983332) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 14295408787) (lf 4228358177) (lf 2023655) (lf 14295408787)) (node (lf 14966841499) (lf 15101206733) (lf 3211615) (lf 14966841499)) (node (lf 8560118005452542083208) (lf 14832804045) (lf 125359358771296) (lf 8560118005452542083208)) (node (lf 32988905898004) (lf 860263) (lf 32988905898004) (lf 32988905898004))))) (node (node (node (node (lf 10000343173) (lf 6936804533563976614036) (lf 860201) (lf 10000343173)) (node (lf 99516071190661) (lf 4026925088) (lf 1702429936701104186) (lf 99516071190661)) (node (lf 999903581619536014) (lf 14698586323) (lf 3342701) (lf 999903581619536014)) (node (lf 1532077) (lf 192422991364191) (lf 139653278580836) (lf 1532077))) (node (node (lf 7305658333200028598407) (lf 1107989973884518550) (lf 8523735143) (lf 7305658333200028598407)) (node (lf 14429659287) (lf 15503777927) (lf 9445872513900345000124) (lf 14429659287)) (node (lf 1351717) (lf 770135) (lf 138548129792016) (lf 1351717)) (node (lf 15906218125) (lf 1843297) (lf 15906218125) (lf 15906218125))) (node (node (lf 11611021453) (lf 4094124085) (lf 999474) (lf 11611021453)) (node (lf 101715094446217) (lf 1044953874766020744) (lf 9408965512754617893054) (lf 101715094446217)) (node (lf 810742502202318980) (lf 15101272277) (lf 123156577386536) (lf 810742502202318980)) (node (lf 8781505959783715618958) (lf 7248609381) (lf 8781505959783715618958) (lf 8781505959783715618958))) (node (node (lf 10134659219) (lf 1564735) (lf 9224480056518695862450) (lf 10134659219)) (node (lf 846764701211852940) (lf 16040714439) (lf 3260715) (lf 846764701211852940)) (node (lf 1035923583082487942) (lf 15101305051) (lf 2064508) (lf 1035923583082487942)) (node (lf 1482931) (lf 7382818854) (lf 1482931) (lf 1482931)))) (node (node (node (lf 13221601413) (lf 9002857884217955877012) (lf 15638241449) (lf 13221601413)) (node (lf 14295408773) (lf 15369674949) (lf 17114816731) (lf 14295408773)) (node (lf 53328528744465) (lf 981902380739747986) (lf 3187075) (lf 53328528744465)) (node (lf 3288703013) (lf 123710025162959) (lf 3288703013) (lf 3288703013))) (node (node (lf 92918464454791) (lf 101716906541208) (lf 140203773452463) (lf 92918464454791)) (node (lf 1237127) (lf 14564253893) (lf 2089087) (lf 1237127)) (node (lf 55528894341157) (lf 9076798002144061571270) (lf 1245208) (lf 55528894341157)) (node (lf 7449485359) (lf 53332488618016) (lf 7449485359) (lf 7449485359))) (node (node (lf 918828891648401540) (lf 8389107765) (lf 2007251) (lf 918828891648401540)) (node (lf 7969822186296669536392) (lf 14832771277) (lf 17249042656) (lf 7969822186296669536392)) (node (lf 161631296618535) (lf 1008925627905638552) (lf 1474612) (lf 161631296618535)) (node (lf 3288703017) (lf 130307766132901) (lf 3288703017) (lf 3288703017))) (node (node (lf 7748434236364146507923) (lf 1564859) (lf 16443547861) (lf 7748434236364146507923)) (node (lf 990895282853150860) (lf 8781650092566125265038) (lf 3326269) (lf 990895282853150860)) (node (lf 468396903785332744) (lf 123709890928845) (lf 125358553464916) (lf 468396903785332744)) (node (lf 1466515) (lf 9076870068535266394278) (lf 1466515) (lf 1466515)))) (node (node (node (lf 7231862348606289805445) (lf 12416508055) (lf 8389500973) (lf 7231862348606289805445)) (node (lf 1237015) (lf 117111747289221) (lf 68727664902204) (lf 1237015)) (node (lf 1319057) (lf 696340) (lf 92368640737296) (lf 1319057)) (node (lf 7315365933) (lf 17114603743) (lf 7315365933) (lf 7315365933))) (node (node (lf 92918464454789) (lf 12819341499) (lf 139654017433774) (lf 92918464454789)) (node (lf 1253401) (lf 14027366537) (lf 69827176415294) (lf 1253401)) (node (lf 95119098552453) (lf 9076798002144061472918) (lf 125354526933016) (lf 95119098552453)) (node (lf 11879702695) (lf 8302034753247350751392) (lf 11879702695) (lf 11879702695))) (node (node (lf 11745222791) (lf 12685107381) (lf 2023635) (lf 11745222791)) (node (lf 1532059) (lf 13758931085) (lf 3227941) (lf 1532059)) (node (lf 127005338443943) (lf 14698569883) (lf 126455917625396) (lf 127005338443943)) (node (lf 3288670225) (lf 8707908163813707907236) (lf 3288670225) (lf 3288670225))) (node (node (lf 99516071190675) (lf 17114325167) (lf 17114783959) (lf 99516071190675)) (node (lf 12819062935) (lf 15101206735) (lf 3178845) (lf 12819062935)) (node (lf 6789194545579406164104) (lf 15101305037) (lf 125358687682646) (lf 6789194545579406164104)) (node (lf 32988906012708) (lf 1908841) (lf 32988906012708) (lf 32988906012708)))) (node (node (node (lf 11208351879) (lf 1107989974287270054) (lf 139104127393965) (lf 11208351879)) (node (lf 10268893319) (lf 15503843527) (lf 141304224522429) (lf 10268893319)) (node (lf 15100813457) (lf 9002984002601856041108) (lf 117657408552976) (lf 15100813457)) (node (lf 12684992677) (lf 140202699579599) (lf 12684992677) (lf 12684992677))) (node (node (lf 10268844169) (lf 12550824091) (lf 60480388137008) (lf 10268844169)) (node (lf 17593863946260) (lf 1044953874766020804) (lf 9445881521099734106302) (lf 17593863946260)) (node (lf 125905424130181) (lf 119311441764505) (lf 98967321215016) (lf 125905424130181)) (node (lf 11745419407) (lf 9445746396616225063072) (lf 11745419407) (lf 11745419407))) (node (node (lf 6493974569610265067656) (lf 139100905971885) (lf 2056371) (lf 6493974569610265067656)) (node (lf 10403094669) (lf 14966989007) (lf 3260711) (lf 10403094669)) (node (lf 11745419399) (lf 191321466445908) (lf 1753174) (lf 11745419399)) (node (lf 97318457376912) (lf 1892455) (lf 97318457376912) (lf 97318457376912))) (node (node (lf 117110136283283) (lf 4228259873) (lf 2023639) (lf 117110136283283)) (node (lf 855771900466610318) (lf 14027432081) (lf 3244383) (lf 855771900466610318)) (node (lf 8560118009301034123400) (lf 16980353237) (lf 126458870415456) (lf 8560118009301034123400)) (node (lf 99517816152213) (lf 7047274537) (lf 99517816152213) (lf 99517816152213))))) (node (node (node (node (lf 11074084997) (lf 9002857885867424759972) (lf 15638257893) (lf 11074084997)) (node (lf 117108257235077) (lf 14295867589) (lf 17114833147) (lf 117108257235077)) (node (lf 999903581216882830) (lf 14295916691) (lf 3285391) (lf 999903581216882830)) (node (lf 1532079) (lf 123710025195735) (lf 138553901154406) (lf 1532079))) (node (node (lf 1122313) (lf 12416622761) (lf 8523735087) (lf 1122313)) (node (lf 1237139) (lf 118211393151111) (lf 9445872513899808129212) (lf 1237139)) (node (lf 29140078370853) (lf 6308945942) (lf 139647641436176) (lf 29140078370853)) (node (lf 1433647) (lf 53332690051153) (lf 1433647) (lf 1433647))) (node (node (lf 13758505101) (lf 8389107771) (lf 2023669) (lf 13758505101)) (node (lf 6789122479188201341064) (lf 1044953874766004360) (lf 141304359002337) (lf 6789122479188201341064)) (node (lf 1026915284316102788) (lf 123709622493337) (lf 125355600674856) (lf 1026915284316102788)) (node (lf 1450033) (lf 59380608049188) (lf 1450033) (lf 1450033))) (node (node (lf 14161191059) (lf 8523341883) (lf 16980549861) (lf 14161191059)) (node (lf 990879889287708812) (lf 13893165199) (lf 3309867) (lf 990879889287708812)) (node (lf 1384489) (lf 139103053766869) (lf 2080894) (lf 1384489)) (node (lf 12550840499) (lf 128108608413863) (lf 12550840499) (lf 12550840499)))) (node (node (node (lf 11074183301) (lf 9002857885867424645268) (lf 128108541542568) (lf 11074183301)) (node (lf 14295670933) (lf 14295801989) (lf 17114816699) (lf 14295670933)) (node (lf 6509830169) (lf 1744981) (lf 3219847) (lf 6509830169)) (node (lf 7315267629) (lf 140202833862871) (lf 7315267629) (lf 7315267629))) (node (node (lf 9731907719) (lf 4228358203) (lf 131407143362735) (lf 9731907719)) (node (lf 14429642887) (lf 14564253833) (lf 69826438225983) (lf 14429642887)) (node (lf 1315106069726691365) (lf 8191327264458147414166) (lf 116558433779736) (lf 1315106069726691365)) (node (lf 4228243495) (lf 141302345490649) (lf 4228243495) (lf 4228243495))) (node (node (lf 9731956871) (lf 8389107757) (lf 2007219) (lf 9731956871)) (node (lf 7969822190145161576584) (lf 15906513101) (lf 3350935) (lf 7969822190145161576584)) (node (lf 161635054764071) (lf 14967087323) (lf 116560312827956) (lf 161635054764071)) (node (lf 401453) (lf 130307497435301) (lf 401453) (lf 401453))) (node (node (lf 1220629) (lf 17114325179) (lf 16443547829) (lf 1220629)) (node (lf 14966595735) (lf 1712209) (lf 3211583) (lf 14966595735)) (node (lf 468400752277372936) (lf 139103322218709) (lf 126458065109076) (lf 468400752277372936)) (node (lf 1482805) (lf 9076843046387410583718) (lf 1482805) (lf 1482805)))) (node (node (node (lf 10134560903) (lf 12819161239) (lf 1639378441399468076) (lf 10134560903)) (node (lf 18656460823) (lf 125908377182341) (lf 68727664771132) (lf 18656460823)) (node (lf 1843361) (lf 9003002018649834406084) (lf 98965710602256) (lf 1843361)) (node (lf 11879686309) (lf 140202699612375) (lf 11879686309) (lf 11879686309))) (node (node (lf 9731907717) (lf 12685107355) (lf 7449976913) (lf 9731907717)) (node (lf 18143619768341) (lf 15638143173) (lf 141304358985967) (lf 18143619768341)) (node (lf 125905692598437) (lf 9076798001593970114710) (lf 126454038577176) (lf 125905692598437)) (node (lf 12819243183) (lf 9445746397716005191840) (lf 12819243183) (lf 12819243183))) (node (node (lf 13892706439) (lf 139100906021045) (lf 2023603) (lf 13892706439)) (node (lf 1794203) (lf 15906480269) (lf 3162407) (lf 1794203)) (node (lf 11342766215) (lf 9224371956933029675162) (lf 138550545711156) (lf 11342766215)) (node (lf 401425) (lf 9003056068993060733092) (lf 401425) (lf 401425))) (node (node (lf 117108257235091) (lf 2089151) (lf 2089207) (lf 117108257235091)) (node (lf 14966546583) (lf 14027448465) (lf 3277149) (lf 14966546583)) (node (lf 8560118009301034123428) (lf 16980386013) (lf 126458199326806) (lf 8560118009301034123428)) (node (lf 32988906012692) (lf 7047274597) (lf 32988906012692) (lf 32988906012692)))) (node (node (node (lf 11208417415) (lf 1107989974287270038) (lf 130307430383788) (lf 11208417415)) (node (lf 1253527) (lf 13893165191) (lf 139104127525053) (lf 1253527)) (node (lf 10805780625) (lf 9003002017000365523092) (lf 123154966773776) (lf 10805780625)) (node (lf 11611185293) (lf 14967038159) (lf 11611185293) (lf 11611185293))) (node (node (lf 11342585993) (lf 16845856923) (lf 60480119504944) (lf 11342585993)) (node (lf 13745371906056) (lf 972891882010476680) (lf 9445881521099733975230) (lf 13745371906056)) (node (lf 99517413499013) (lf 15101272279) (lf 1376296) (lf 99517413499013)) (node (lf 16040452263) (lf 15504023779) (lf 16040452263) (lf 16040452263))) (node (node (lf 7674566190327676371080) (lf 16980091061) (lf 1859795) (lf 7674566190327676371080)) (node (lf 12684845205) (lf 16040730831) (lf 3162411) (lf 12684845205)) (node (lf 15503581351) (lf 191323345518685) (lf 1835104) (lf 15503581351)) (node (lf 97318323159184) (lf 7382827111) (lf 97318323159184) (lf 97318323159184))) (node (node (lf 10268876933) (lf 4161241136) (lf 2056315) (lf 10268876933)) (node (lf 999887088542466190) (lf 123709085556881) (lf 3277151) (lf 999887088542466190)) (node (lf 385069) (lf 16980353229) (lf 138553498501216) (lf 385069)) (node (lf 103916265447589) (lf 860261) (lf 103916265447589) (lf 103916265447589))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x86e10d84570445 0x816102844f041d 0x83e045813f04b6 0x812111c1e5043d) (w 0x12d22c6c08b0272 0xb54026458f8902 0x12ac22484a6809b 0x129e03881f685ab)) (q (w 0x9d425e81bf0449 0xb5412c82610312 0xf5422583da8957 0x115c23083ec87ab) (w 0xe4c1c582c887b7 0xc8422683188b23 0xc8622d831a8633 0x12822c9c4690942))) (q (q (w 0xcc22cac469090e 0x120424b459788ea 0x34c03c80e48b33 0x26404e80028b37) (w 0xcbc22a83348133 0xcd61c6829b065f 0x33a26ec50709b9 0x22418d459d8236)) (q (w 0x140e28385028b3f 0x3222d0c4870949 0xd242b545a38236 0xd0c2b945a58696) (w 0x9dc10d45a78696 0x11dc13b821e8b53 0x16b615083328b57 0xcc22d7c4810961)))) (q (q (q (w 0xa1c18b45b18722 0x16d624084b28b67 0x167a2dbc4870945 0xa8c197459f88e2) (w 0x168626385a08b73 0x31a2ddc4570411 0xa1c18c45bd8226 0x170613282828b7f)) (q (w 0x170e1ac84110951 0x17162ac80890ae1 0x13a22e3c265043d 0x87a267c181099e) (w 0x11ac25244e988ee 0x44c06445c984be 0x204041854e8b97 0xdf4234831a8b9b))) (q (q (w 0x134428584fc8b9f 0x13f6151833289a3 0x14ea2e8c3ff0a69 0x34c03645d3890e) (w 0x1ec2ebc1ed0bab 0x176e0f680028bb3 0x8221f8c47b07e1 0x54410d45dd84be)) (q (w 0x23c0f285dc8bbf 0x9bc0c445e188d2 0x178e20882d484df 0x8822f2c3870b71) (w 0x8822f3c45508c6 0x139c0c045e983c2 0x46c1ca83ba89cf 0xa942ed82208bd7))))) (q (q (q (q (w 0x12822f6c15908f6 0x12ae25585ef889e 0x4122f8c42507bd 0x11f411045f384ee) (w 0x79423585dc8beb 0x17de1bd85be8bbb 0xa122fcc03d0191 0x75c14245fb8212)) (q (w 0x17fe14683d68bfb 0x62225dc4870975 0x824300c25704ba 0x181622e84c48c07) (w 0xd5a303c3830649 0xf42304c0d706d6 0x9840c4460b8832 0x4ac1e4425984b2))) (q (q (w 0x183e0f4806c8c1b 0x824136819d0311 0x18460f282230416 0x5aa309c1eb08c9) (w 0x62230ac4010256 0x22c2ee461783d6 0x124e24084928c33 0x62230dc12503f1)) (q (w 0x105424a461d891e 0x188608a85188c3f 0x125a311c0d50201 0x25405e4625849a) (w 0x57c30b821e8c4f 0x18ae0f282068c53 0x18a40f5823b08c9 0x622316c15f0312)))) (q (q (q (w 0x3540c4415582aa 0x18c622181f68c5f 0x602312c625049a 0x9540c444e389c6) (w 0x35c1ab425584b6 0x18d6246839b0c67 0x82230ac1d30c29 0x106c1e94637833a)) (q (w 0x18ee1cd84c48c73 0x12f231ec0d70591 0x794301463f890e 0x190614b83d68c07) (w 0xc62321c2770989 0xe0c2a54297852e 0x7b423246458a86 0x1ec2ea4647860e))) (q (q (w 0x176618385d88c93 0xc6a325c2710989 0x35c074464d86fa 0x194618183308c9f) (w 0x8f611f823d08c9 0x8fe20a82510929 0x192a11bc23704c5 0x6f402d4263891e)) (q (w 0x123e02080d080b7 0xa12325c0950651 0xb9c31e465383a2 0x18f62c881050202) (w 0xed232ac3910769 0x1c163465785b6 0x196e02c81028cb3 0x12c2030c05100c1)))))) (q (q (q (q (q (w 0x114076465d884a 0xc241c3832c8cbf 0x2ac18583328cc3 0xe5425f40ab88fa) (w 0x8401182208cc7 0x199e17284348ccb 0xef2334c3bf07d9 0x80c1ec466b85f6)) (q (w 0x19b620984948407 0x872337c0510389 0xd642cc467182be 0x19d606a82408ce7) (w 0x81219cc3390ca1 0x3a2002c005000e 0x6c1f7465181aa 0x19e6044831c8cef))) (q (q (w 0xcba33dc47307dd 0x144082467d871e 0x9be13a826e8cff 0x1a0623781430415) (w 0x882341c1bf0439 0x6ee0f282230376 0x88a338c47b0ce1 0x18dc105468588f6)) (q (w 0x165e1c785968c6f 0x1312343c4250879 0x6f408246898846 0x88a345c2730436) (w 0x6ec308468d84de 0x1a3623b868c8c23 0xc6a347c05305d9 0x27c2d5469186de)))) (q (q (q (w 0x11641ec469383ca 0x130422884c28d2b 0x2c0cf81468983 0x136006804c8987) (w 0xcd202dc01d00b5 0x8a43494335867e 0x17fe23685fe8d27 0x190231cc4670c71)) (q (w 0x11c433c464188da 0x18a623d86288cf3 0x180a31ec1170c79 0x11ec316460388d6) (w 0x12ae24384aa8c5b 0x60226fc4df0301 0x13940c044e189c2 0x121628884848303))) (q (q (w 0x137a26bc50d09ad 0x143c26944df8a1a 0x138628784e089a7 0x136a26ac50b09a9) (w 0x141c0c044db8a16 0x139628084f28303 0x13b2279c50109f1 0x18a410d44ed89e2)) (q (w 0x12ae23b84aa89e3 0xa27cc12b078d 0xc641838501851e 0x141e234836f0636) (w 0x82c31b8007028d 0x143623d83ee8a17 0x68c252450f82b2 0x116c314c41f0a23))))) (q (q (q (q (w 0x11a418d831905a6 0x1a5e1b785938b26 0xa34cc26f09d1 0x1a7603b869b810e) (w 0x154a34fc1d70505 0xffc2b646a187fe 0x18a631484a08d47 0x7560ea802902e1)) (q (w 0x19b4221812b03e9 0x1a9e26180ec8d4b 0x125a354c1a1083d 0x121c25f44978c62) (w 0x137c27582528c63 0x1aae03c800289d7 0x83420f845d0951 0x3b42618045008e))) (q (q (w 0x170c22046ad88d6 0x13bc13545c3875a 0x79c33a46af89c2 0x1ac60e9828483cf) (w 0x12241cc83090c11 0xc2c054806c8c13 0x1ace03c80d303d2 0x178a35ac06f0629)) (q (w 0x1ade1d6844106b2 0x159c1e284110b6d 0x49410646b98ac2 0xc541e481e500de) (w 0x10142ad846b0ac2 0x1af624584a48d77 0xc7c35681a50099 0xdf404784a901da)))) (q (q (q (w 0x4240b3845d08d6 0x130c10646bf8606 0x11ac1be808f01da 0x1afe08481670d7e) (w 0x14741be808f0d59 0x42408686bf0d5b 0xcec18d410d82ce 0xc0c235837d011e)) (q (w 0xdf425446bf8d76 0x1f404880028d83 0x1ab408a851c8d87 0x132c35b86ad85e2) (w 0x43435f8167074a 0x170a35bc4050d76 0x1afc35b84870d5a 0x11ac2028167021a))) (q (q (w 0xde42d9410d8d76 0x43612f810c8b67 0x1ab6021803700c5 0x1ade027804500b9) (w 0xcc2086c1d30219 0x2c435dc3030676 0x16e605785b88d7f 0x1594362c4130789)) (q (w 0x120433646c78ac2 0x13f605784fc8d93 0x1b1a365c4750989 0x43608686cd880a) (w 0x1b3e0d581ad0965 0x19ba368c1e50419 0x9dc318466f84e6 0x6b40d483e08da7))))))) (q (q (q (q (q (q (w 0x11f40588224835b 0x1b5e12f86d08dab 0x11ac106845d0949 0x1b6e12f820c8db3) (w 0x129413282430501 0x1b7e20884a08dbb 0xa370c2670501 0x57c11246e38026)) (q (w 0x1b9e26684be8dcb 0x1ba6112814b02dd 0x12d2353c6a70da1 0x91c37046eb84ca) (w 0x1b5e04786d68dc3 0xb22376c2690505 0x116426246ef8746 0x1bce23e84fc8de3))) (q (q (w 0x16aa37ac48b0951 0x117410546f78162 0xa6e14d82c88df3 0x130e10684c301c9) (w 0x1bee17e828b058d 0x1bea37ec24f0509 0x2415e46fb806e 0xa6415e46ff858a)) (q (w 0xb3c16684a88533 0x1bde0f286f68e03 0x1c0e04782550411 0x151a382c2df0869) (w 0x6b41414707844e 0x1c26188855a835b 0xa385c02702f1 0x93424a40a98152)))) (q (q (q (w 0x51e14681468e1b 0xa387c0950435 0x21406847118062 0x11dc31f40d18072) (w 0x12d61c084b48e27 0xc6238ac3810649 0x2842d8471786de 0x6433b45b18682)) (q (w 0x151e1ff85468cef 0xcca38cc15d0435 0x51a38dc0a50bce 0x4241d54147851e) (w 0x1a1e1fd86868e3b 0x11c4104471f8822 0x1a0e0e086828e43 0x29c391c0ad0005))) (q (q (w 0x1c9e0a383188e4b 0x86a394c01f02c9 0xc0c18b472b8296 0xd1414683168e5b) (w 0x1c9e1a287268e5f 0xdbc16a47318416 0x1cd604586808e67 0x1aaa1e3c3f7078d)) (q (w 0x3dc07346ab8116 0x2e419440ef81de 0xffc36340f7862a 0x1c418a47378ac2) (w 0x1a9612686a48e73 0xc6a39dc4810889 0xc42008c3170022 0x70c082473d86b6))))) (q (q (q (q (w 0x167e1a3859e8e7f 0x1d06046828f0631 0x12123a1c28d0ac1 0xffc1e241818302) (w 0x32401e8518890b 0x10ac14e83ea8e8b 0x16408243eb88e6 0x1d2620183c88e8f)) (q (w 0x195a3a5c3430191 0x4ac3a44657871a 0x11b4146831c8e93 0x1d3e0d081448e9b) (w 0x25405083290ab9 0x16b623c85ac8143 0x1d1a1e7c3cf063d 0xf8c2b147478726))) (q (q (w 0x1d4e1ca84c08ea3 0x1b023aac3150ab5 0x1bfc14c46c188d2 0x1bfe1df85fe8533) (w 0x1a423abc28d07a9 0x1c04164475988d2 0x1c0616382c305b6 0x17e23adc10f0755)) (q (w 0xb4418e475d8232 0x71c0bc475f8636 0xb4c20f4761824a 0xbbc1c083b28ec7) (w 0x118c24e82088767 0xd2404486790632 0x172e04a85ca893b 0xcec2d9c4690b65)))) (q (q (q (w 0x20c32646798606 0x1936181833d08d2 0x3223b2c6b50191 0x1cf42b247678062) (w 0x1c761ac871c8ed3 0x11ac2ad87390a99 0x56c33d476b88d2 0x156a33dc2a5077e)) (q (w 0x1db603783150106 0xafa3b7c2fb0769 0x1c223b8c2fb0512 0x3023b9c35906e2) (w 0xa3418c47758052 0xb223bcc0890eef 0xc6a2f2c3350bca 0x1dc42f2477b860e))) (q (q (w 0x28e01880a30546 0x1d322f2c1a50841 0xefc1eb4771860e 0x1dfe1c983b48efb) (w 0x3223c0c25f01d1 0xe341644783804e 0xe442ae438d870e 0x13023c2c381064a)) (q (w 0x12823c3c2dd05be 0xb2c167831708b6 0x93c30f478988d2 0x187e0e9843e849f) (w 0x1de23c5c0410a15 0xfe41e247798692 0x1cb6146872c8f1b 0xa6c05587110585)))))) (q (q (q (q (q (w 0x7b4039806c8f1f 0xcc437983530006 0x29423e878f0612 0x87c07880ce80e7) (w 0x3c6052847d0662 0x1a7c0b282650449 0x8ac0a281110306 0x7b418580f10452)) (q (w 0x14642af83d50006 0xbec16782a30542 0x29416382c305fa 0x1ba2039c07308fa) (w 0x744088828304ca 0xd4e2d8855e81e3 0x16b42b183fd01e2 0x146400181ed0616))) (q (q (w 0x10401e80310a7e 0x11f40528073004e 0x3c6184833080e7 0xbec2d6c2c9071a) (w 0x44434f45b188fa 0xcc2374c6fb0a32 0x1e3e23e83090732 0x117422787010ac9)) (q (w 0xa141128243049a 0x14640e982650222 0x1e3c16486fb0dd2 0x14fc1fe83e30296) (w 0x11f4114822b0a9a 0x16c42af82a10ac6 0xe416382c305b6 0x1fc06645b1814a)))) (q (q (q (w 0x29403980390b62 0x1fe044875480e7 0x11b42d8c0830639 0x159237dc3030dd3) (w 0x1c0639e83d108ce 0x641eb80070005 0x86c227846103da 0x1d3c1e84755843e)) (q (w 0x1d3e226845f07ae 0xc400181ed0baa 0x8ac06280c30072 0x1bc2e540c38452) (w 0x156a062c3150652 0x157406180c50dd2 0x172c19445d580e6 0x156c2ea874f010e))) (q (q (w 0x8a411580c3018a 0x186a061c0730aba 0x118406683d700de 0x16ac3aa81e1089e) (w 0x2542b3847704ee 0x157406183290c0e 0x1a4c2b340c580e6 0x153419285cb8706)) (q (w 0x157c039855d018a 0x30c325859c818b 0x1ce06280730aba 0x31408d876d0195) (w 0x1bc03f40c38186 0x26c01c800280ff 0x1ce03980c3002e 0x1dc204dc15902f5))))) (q (q (q (q (w 0xac438d407780ee 0xf8c037814b019a 0x29423e83f5062a 0x1a6a061c4070ac6) (w 0xc0c03b831d0de6 0x30e03980c30ab6 0xf8c0a585e70b61 0x15741fa864b0ac6)) (q (w 0x31603984070186 0xf4132869f0a31 0x32c066821b0212 0xf8c03780950296) (w 0x3142ad83150652 0x1cc1fa84070ac6 0x157a061c0c30aba 0x3162b2873d0242))) (q (q (w 0x28406286b50195 0x30c233846d0ab6 0x31639e83528187 0x119c23685650ab6) (w 0x3121a9c47d089a 0xe442af40c588fa 0xf9c3a8459d8e7a 0x9fa1f3c3f50296)) (q (w 0x89413285d583a6 0x11f42ce832f07ce 0x31612680c508c6 0x28c055c0ab0005) (w 0x4843b280390562 0x12a420884408147 0xa1428c824305e2 0x2aa1f3c109023e)))) (q (q (q (w 0x1d9401c82b10062 0x10942b3848707ce 0x101c2b181d307be 0x28c2af870906b2) (w 0xfd418780c50aca 0x15341a9822b0a7e 0x1bec2ad40a38452 0x28e06180730146)) (q (w 0x118c055c2770449 0x10942b385b108ee 0x158c1f183df0296 0x11b403983f5080e) (w 0x7cc0888284818b 0x14641da81710abe 0x9c01e82bb03a6 0x1bc1c081130192))) (q (q (w 0x1c2418a832506b2 0x28c2ae80c50ab6 0x8ac29f807307ea 0x28406182290a9a) (w 0x28e13784f080e7 0x1572061c1a10e01 0x134404b40c58686 0x25e1948325070a)) (q (w 0xd042ae84ad016a 0x18ba158c0730abe 0x131408080c3085a 0x119c243811307ae) (w 0xd242ad873d0aca 0x101c1df847b04ee 0xe0415880730142 0xac61a180728187)))))))) (q (q (q (q (q (q (q (w 0xac42ae80c30649 0xac630380c48187 0x30e061856700e6 0x30c15dc34b0abd) (w 0x11f411240c380e6 0x134623b864286a7 0x159c1c08423090e 0x181c19283df0aca)) (q (w 0x15742ad83fb0e7a 0xd2c1a183490abe 0x1ce061856300e6 0x30e0a581590ea1) (w 0x15343a485a90a7e 0xca42b385cb012a 0x15841ff8607064a 0x1d2429f459d80e6))) (q (q (w 0x8a4115854d0b63 0x1cc2b0859d0b97 0xd3c1bd82c88b3b 0xcc419982e30632) (w 0xcf423e80a50606 0xc5a171c59d0aba 0x6c22780cf0e3a 0xe04171869d0cca)) (q (w 0xcf418183310666 0x15742e580a508fa 0xb8e03985610b3a 0x153419ec0410b61) (w 0x1bc2b280cd0bba 0x172c05283150e7a 0x56429f434f8ab6 0xfe420185630c37)))) (q (q (q (w 0xb8c1a1834e8c87 0x1cc2b0859d0aba 0x1cc1ff856085c7 0x1cc19e8560869f) (w 0x167605080ce867b 0x167215dc2e30575 0xb8c2af833d0242 0x8ac2d842bb8576)) (q (w 0x1cc2b082bb05c7 0xdbc23483168577 0xdbc2638594867b 0x16c60ac82208b3b) (w 0x1a6e04484710415 0x111c12a80a10375 0xf2409282050416 0x794039856100fe))) (q (q (w 0xd3c15d854d0452 0xd642cc856480e7 0x184422a859f0d22 0x90c04c868d0ace) (w 0x1a6c31b82090026 0x794039808908e2 0x1fe14680728027 0xaee03f84910e6d)) (q (w 0xad42b082e3019d 0x1cc08d83b5051a 0x15943c2836f0692 0x8a4009411b8576) (w 0x4c08d854c8027 0xc942ae40138692 0xba416982c9072e 0x18c425e84a10702))))) (q (q (q (q (w 0x46e243847700e6 0x14fc11580c30435 0x1cc14685610e92 0x19342ae40c384ee) (w 0x157c06185670c0e 0x30e15d85650026 0x1844303847d0ab9 0x22431b868d0ace)) (q (w 0x30c2a681e50452 0x159423480130abe 0x17b41f740138576 0x8842b1853f08c2) (w 0x158432183f90806 0xfd4039828d051e 0xfe43a140c38026 0x1cc061847b0ac6))) (q (q (w 0x100c3a140c38026 0x4c061822b0a7e 0x82a009c0a100e6 0x31a061c1e508de) (w 0x44c03980cb0572 0x33e02080ce8573 0xae2066c78b0199 0x4c2ad86b50142)) (q (w 0x9fa15dc5cb0573 0x7cc26f84450466 0x53c0b5812703e2 0x153418a822b0a7e) (w 0x4c2ad82b90452 0x105c21e42e389ae 0x17c4171817f084e 0x8ac29f81d30576)))) (q (q (q (w 0x98413742e38572 0x159c26385a10236 0x13d427b850305c6 0xd642b2835f08ce) (w 0xaec2b0855f0622 0xb22171c0130ab6 0x195c1da83090596 0xd0433e838f0b2e)) (q (w 0x25c2ae42cb80e6 0xd6405a85670596 0x156c05081210622 0x53a04bc55f0026) (w 0x93c271816b09b6 0x9a413385f103e2 0x9fc04b873b0902 0xc54115853f03a6))) (q (q (w 0xb8c12680130ab6 0x25e15c82290a9a 0x46c255841b04dd 0x26439e856508ce) (w 0x25c18883590522 0xaec2b080130ab6 0x1d2c2ae40a180e6 0xe9c0268325007a)) (q (w 0x106c24d844101da 0xf9c18a806f0822 0x1cc148809903a6 0x8ac29f831106b2) (w 0x1cf42b28467090e 0xae404b80130ab6 0x13605082bb0ac2 0x146419280c50eb9)))))) (q (q (q (q (q (w 0x90c14281110752 0xc54037804d0952 0x2640e9848708ce 0x1cf42b280730522) (w 0x156c04b831106b2 0x14fc15d85610026 0x1d12026c2b90456 0xc5403781090222)) (q (w 0x159c303855d014a 0x4c2ad8097009a 0x5c4089878280e7 0x14fc039828503e6) (w 0x156c18a806f0456 0x294114854d0026 0x1342b386070aba 0x512039c0970572))) (q (q (w 0xd0c03940a1833e 0x1342b386070aba 0xac42b34073812e 0x47c2fc8097009a) (w 0x29403981d10a32 0x1342b386070aba 0x14fc04b831500de 0x4c2ad82b90456)) (q (w 0x4e115853f080a 0xa942ed404d8572 0x5cc287813d044a 0xf440d080a3045a) (w 0x1341df840707ae 0x69c0c0407388ee 0x624118824d0496 0x7840f5844503ea)))) (q (q (q (w 0x8940b9822c812f 0x4940d0809709d2 0x7bc02683d707a2 0xf9204bc56708ee) (w 0x131411284230296 0x28e23b845908c2 0x10341f1822d0e55 0x158c051809707ea)) (q (w 0x159c146827700e6 0xe0404a81ef0c0e 0x15740268329064a 0xd142af407388da) (w 0x14b439c855b00e6 0x6643604073809a 0xc09a841102f2 0xa941578189090a))) (q (q (w 0x12fc1f7842d099a 0x11840f581ed07b6 0x159c13b822508ba 0xd14205855f0c0e) (w 0x1ce42ad847b02b2 0xca41928381012a 0x1d2429f804d0a5a 0x2dc1198280812f)) (q (w 0x9140f181f7088a 0x4b40a684d909c2 0xf8c1ef83c90362 0x1d2404b856307f2) (w 0x14b419480730ac2 0x2aa039c55d009a 0x17c42b3409788ee 0xf8c04a814b012e))))) (q (q (q (q (w 0x7942ae83fb0652 0x1462051c0730a9a 0x96c0e880ed008a 0x1bc05b82830ee6) (w 0xd142ad8315022e 0x14fc30381890abe 0x89c132827304da 0x1342968221044a)) (q (w 0x1cc2a681e50aba 0x254051856308f6 0xc02481888157 0x3a407680d301aa) (w 0x45c037877304aa 0x1342ad834d062a 0x46e303855e818b 0x57c0b180c5068a))) (q (q (w 0x1cc2a6855d0156 0x902055c0a30ac6 0x187400180d981b2 0x5040a181ff0312) (w 0x7941df84070bfe 0x1804363411f84ee 0x100c1e481250da2 0x11c4361811f0ac2)) (q (w 0x57c0b1853f018a 0x9dc2748097044e 0x79404a80ab0ace 0x28c2b180730a9a) (w 0xcec039c55d0652 0x89c09d80c28147 0x89419584c48157 0xa0c2b38265090e)))) (q (q (q (w 0x43c2b281d30be2 0x52c211855f0e7a 0xff41f183df067e 0x1cc23e80ab0a7e) (w 0x1bc39c854d03ca 0x156c026852d062a 0x1dac36d40c58146 0x47e0f2804d0a5a)) (q (w 0x159439e833f0abd 0x4b61e48125023e 0x1cc062856107f2 0xc5403787390a9a) (w 0x28c2ad804d0a5a 0x15340968072818b 0x14b418a806f0e72 0x4b6051855b009a))) (q (q (w 0x89c2af85dd0ed1 0x4b4201853f067e 0x1bc39c854d00e6 0x156c026852d062a) (w 0x122c06c412d8146 0x5040a181890006 0x954301811f0422 0x1cf40af81630aca)) (q (w 0x101c150855f07de 0x4b42b083bf067e 0xc5403780c50ac6 0x156c39c854d03ca) (w 0x14b4039847d0146 0x181404b4073809a 0xf8c1ef814b0846 0x31612682808147))))))) (q (q (q (q (q (q (w 0x10d206cc27103cd 0x11ec10e411f8372 0x53623d8612825b 0x1a3a0c0c3bf0a1d) (w 0x96437a41b185ee 0xbec16441d18312 0x80c25441e785ea 0x7c622f844d08b6)) (q (w 0x6220f9c26f0e25 0x129425081a3046a 0x8c604f821a8407 0x31a119c46d0e59) (w 0x76c0bc403d807a 0x60209ac035026a 0xbac21941818812 0x89c2f0425b8386))) (q (q (w 0xabe2e084e884e3 0x5da158c44d00d9 0x9cc10d42b9836e 0xb2e0af86688577) (w 0x1d32171c1410c71 0x12a2174c3030676 0xa141ac84110486 0xbc408883ad0882)) (q (w 0xe0426042f183ae 0x116c19b432b8846 0xd6c1894341898a 0xd0e19f832e8627) (w 0xd36236828d063d 0x107a1a7c2430bc5 0x123a1afc2d7034a 0x12921cbc22b0696)))) (q (q (q (w 0x116c18f43a786fa 0xe9e24383a68753 0xef2030c1d900c1 0xe0c3ad42dd85ba) (w 0xb2e23d82ca875b 0xa121f1c1eb0ce9 0x13429643e5821e 0x109e16b85e487cf)) (q (w 0x8ca242c73907cd 0xd2403b42338676 0x3de07b83e680ef 0x1e22247c46d0e5d) (w 0xd1428342cd859a 0xfde1fb85f08957 0x127226bc4710e05 0xffc362449d88e2))) (q (q (w 0x137e23986e689b3 0x77a27ac6370e61 0x13d20eec1dd0306 0x116c1e741df88e2) (w 0xdf425282d50db2 0xc7a1e7c08f04be 0xb5422d81a10ec6 0x23c12f85c90db2)) (q (w 0x183227ac46906fa 0xd7c07644f787f2 0x12ee26384ba86bf 0x162a281c4770da5) (w 0x141e2ab85390d26 0x1312296c18d0261 0xb741db4557885a 0x162e1bb84a885bb))))) (q (q (q (q (w 0x19822cbc2790cb5 0x129a2e4c4790542 0xbe416444a783c6 0x131c28145cb85fe) (w 0x112c22f831e8bb7 0x178e03d80028bc3 0x17962ba86ff0aed 0xefc0ac840907d9)) (q (w 0xdfc1b582c88bdb 0x17be22e85ee86d7 0x17e60d281a301d9 0x18aa301c2290375) (w 0x54430b4605844e 0x1312309c21b0d32 0x11ec2d8461784de 0x21c1a483188b63))) (q (q (w 0x24418f4087851e 0x11ec2f6462b88e2 0xeee1a283ba8c87 0x193610e8729043d) (w 0x8c232bc06f0699 0x79410e42318456 0x1986058832e8cb7 0x138a334c10f0505)) (q (w 0x994387467d89aa 0x133e26785088d1b 0x7ea1e3c12b078d 0x3c0a24509824a) (w 0x4a40e681708d1f 0x7b405386488253 0xcfc32a4649860e 0x10de21b85b48cab)))) (q (q (q (w 0x88a119c37d0465 0x133425e45b5844e 0x31608780c4897b 0xee2348c3450769) (w 0x2c419c46998602 0x99c273433988fa 0x23414b469d84d2 0x6bc0d983e0852f)) (q (w 0x137e1d084de8da7 0x176a34fc10b0d3d 0x6f40b245db872a 0x9dc36cc105003a) (w 0x1b6e1ca8117012e 0x13aa373c11d0779 0xa0c14281af045e 0x74c26c812902de))) (q (q (w 0x7bc19480f7016e 0xddc35340b7862a 0x14fa07bc46b04be 0x6a40a740b7816e) (w 0x12c2094c16d02e2 0x12520b6c4a908fe 0x5fc0a741a98906 0x4a4296813102de)) (q (w 0x132406b87808253 0xed417d82f50592 0x1ce2568073076e 0xf7426984dd0251) (w 0xe1436d84fb09fe 0x157c08b80730ace 0x4a60f2838103de 0x25c0a581d302dd)))))) (q (q (q (q (q (w 0xd6409483830ace 0x25405c831103ca 0xc540378325016e 0x162205bc53f0652) (w 0x2e6110847b08ee 0xc5403880b70a99 0x41412d84c4816f 0x8a42ee412984ee)) (q (w 0x91c0d4417f8102 0x5fe0bf85068353 0x87a1c2c16307dd 0x12c6228847f0dd6) (w 0x7ea269c0b707cd 0x92093c1270496 0x176c2c244dd809e 0x11dc11244fb8af6))) (q (q (w 0x41417584c489ff 0x14b624482c88a0f 0x14ea281c3810a05 0x2c05046e98bb6) (w 0x1bae34985328143 0x1bce239842d0975 0x110237ac41b0289 0x59c269444183a6)) (q (w 0x1544375858089a7 0xb5c2fc841e8dd7 0x121c23580ed0952 0xb3c31442d784be) (w 0x134c05b8528859f 0x134e13b8612816f 0x16ea309c06f0bb9 0x10c00a45bb888e)))) (q (q (q (w 0x7d622181f48c53 0x1bee1148227016d 0x139a204c4090ef9 0x1542122c2450496) (w 0x1632273c53300e2 0x29c0a8800304aa 0x9dc2d5821d015a 0x1c060f286ff88ee)) (q (w 0x10ac10183730591 0x11cc25d8631085a 0x5ea1b9c4c7090e 0x9e4260417b82a6) (w 0x1c0e08b83b88977 0x12a40228047083d 0x9e42ab470981da 0x1c0405b455788e6))) (q (q (w 0x2d40bf47018df6 0x157c188835b0e02 0x34404c80ca82ff 0x2dc04081210696) (w 0x79437d86ff0df6 0x76402e40b782fe 0x39c07680f304b2 0x2dc2a640d18086)) (q (w 0x11431740b7890a 0x5fe12c80ed01d2 0xd6e237813b0c09 0x9b6139826d0311) (w 0x9205bc0b70acd 0x12a202ac15300aa 0x71c2e041538bf2 0x18be1cd82c88b83))))) (q (q (q (q (w 0x16c237dc05100bd 0x19440c445b183ca 0xd2c3b3465184b2 0x2dc1c1855e8dff) (w 0x1dcc08b80728e03 0x1ad438080b70702 0x2de136823080e7 0xc92118c13304d9)) (q (w 0x67c0a4407380e6 0x1ab60bc86ad00c6 0x11ec0c086670bd9 0x1ce039854c8bdb) (w 0x9fa1cbc113072d 0x8fc34e84b30872 0x1256240824d092a 0x1ab2039c48500e5))) (q (q (w 0x622259c03f0602 0x9fa311c26d0c46 0x9640a946ad8d9e 0x1184112827304da) (w 0x1cfa0a9c4590896 0x143c1f6866704e6 0x1b3e04a80968d6b 0x40a380c66707d9)) (q (w 0x4dc31c425b84b6 0x62430e80d8826f 0x34c158820881b3 0x1ada158c1e900f2) (w 0x106c0c4402d805a 0x20412a82048d6f 0x5ee019817a8e1f 0xb22016c1db0059)))) (q (q (q (w 0x1312389c36506ea 0x9a4356471b8862 0xb1c16d82aa84d3 0xa441ea42ab8586) (w 0xf5a356c40d027a 0xa38ec44708a6 0x42c2fe46658cca 0x1cae13982248e53)) (q (w 0x19ea396c1590bda 0x19f4097467b881a 0x19f623d872c825f 0x80a036c45700d9) (w 0x18c41b986f306c6 0x90c0fd4203890e 0x7ec1a784f886c7 0xdce33a8188869f))) (q (q (w 0xf5a318c19d0289 0x19d623383d10dea 0x1bce148814307ad 0x15ea37ac4050a51) (w 0x151a396c5450806 0x10142a44547880a 0x1cbe202854a8a93 0xfb2398c3ff0af5)) (q (w 0x100c29a4737885a 0x14f6202853c8e77 0x1026148813d0811 0xfba39ec3fb00e5) (w 0x57c1b943ef8e02 0x1ca1b9c47b044a 0xfec2c14701880a 0x6240aa87368b07))))))))) (q (q (q (q (q (q (q (q (w 0xa24305415588e6 0xdce13683728c17 0x62239bc15f04b1 0x9b427843e387c6) (w 0x1ade24586b68e7f 0x12a420d826d07c5 0x129435b82d487c7 0xb3c25046b784b2)) (q (w 0x1cae0af872a859f 0xb2a0e5c1cb0489 0x11c16c4245885a 0x1064144837f05fa) (w 0x9b437281d085b3 0x34c04941d188f6 0xdfe23d872a8127 0x90403583550619))) (q (q (w 0x1722035c1eb029a 0x89c2d8414d867e 0xc361d185968483 0x1bca1aac46f079d) (w 0x11dc30b43cf88de 0x36612a80d88b2f 0x12c22d8c4670d6d 0x11cc10144b188ba)) (q (w 0x12ce09184b28407 0x54a1f1c46707c5 0xd5427a415388a6 0xb608a802c86ab) (w 0xf8a101c4c70405 0x45406843e384b2 0x122c09b818881a3 0x1ad227ac3e308b2)))) (q (q (q (w 0x24a2e4c15908f6 0x6940bc80eb0076 0x162c1b9819b0342 0x172422c846102a6) (w 0x24e08b837702b2 0x172412c846106fd 0x892049c1170126 0x10d20a9c45108ba)) (q (w 0x15416283f105c2 0x96152815b004a 0x9b40c4848b00d5 0xdfc17180558c02) (w 0x101c0f2846b077e 0x9b433f862282b7 0xe8c21581b0834b 0xb1626784288363))) (q (q (w 0x1c6a170c0d70201 0xee21b9c3a304f2 0xff42be43f185f2 0xff429b44298a8a) (w 0x1cec29444cf8a52 0x19fe20285448c2f 0xefc1e7872502b5 0x8b42a383fb0a92)) (q (w 0x1cc1fa830f0646 0xbd43bf415b809a 0x114c230821e85eb 0x70432584f08d6b) (w 0x1ade03983f50596 0x1b9603984850a79 0x152379c2a50005 0x56c18783230d6e))))) (q (q (q (q (w 0xefc37282e308ce 0xfd42a383fb0a92 0xfe42c4405580e6 0xfe429b415b8b0a) (w 0x42c05e42e38a6a 0x180435e818887f3 0x89c30946bd88d6 0x160a309c0710d42)) (q (w 0x112c25243ff87fe 0x184c2e8458388b2 0x184e0398055062a 0x26c0be8197016d) (w 0xffc0ac804107ea 0x15403986130456 0x11840f581548137 0x2de0ac826f025a))) (q (q (w 0xdac29d824509e9 0x5f60c0864305ca 0x181c0be80710a99 0x26c02a807307ea) (w 0x155403885368303 0xc5427383fb0302 0xfec2aa418180e6 0x1adc05b85ec832f)) (q (w 0xefc09b807307ea 0x8ac04d807307ea 0x1340c040b780aa 0xc3c10180928303) (w 0x604233807307ea 0xc941c08329012a 0x24e04d8055016e 0x1c41fd83970a6d)))) (q (q (q (w 0x24c0cb831500de 0x24e0c0805500e6 0x1af40a882b90439 0xf5438e849b093e) (w 0x97411381e50276 0x1bc05540b786b6 0x15404d8093062a 0x24e095834e80ab)) (q (w 0x72c125869d0505 0x19d400787168137 0x101c14685ff068a 0xde4164400f877e) (w 0xc1c2e7418186ce 0xbc26e41cb80f6 0x58c15280ad0407 0xa140b481fa848b))) (q (q (w 0xae61c184b082d3 0x106c1ac83ad0d71 0x117422784a3094a 0x99404a84f1043e) (w 0xa141218669017a 0xd3e23d840503a6 0xeb41d585030a95 0x121c2888594872f)) (q (w 0x68c25043ad88d2 0xeb42a582b9094a 0x25439f839706b2 0xd3c2a08469017a) (w 0xae60878055045a 0xdf41a7c0550ab5 0xc7c15b83ea872f 0xc04680110592)))))) (q (q (q (q (q (w 0x1b0420e84cb0c6a 0x117423181ed02c6 0x1ad410f821b04c2 0x11a4116847b09e2) (w 0xadc13b84ca856f 0xe5c1a783a5093f 0xae605e80950572 0x80e0b182a50405)) (q (w 0xa15cc10f0571 0xe5e076808d0406 0x1bb215cc2b907cd 0xc0437341c98392) (w 0x1604293836f068a 0x9940e982828947 0x11ec252845d043e 0x11a41be81690486))) (q (q (w 0x25411680550ab6 0xbe41dd44dd8182 0x99434f8515023a 0x12c4164821f0702) (w 0x129420e845d0912 0x152c1b784690e66 0x17bc2e342f98bb6 0xbe412181a30502)) (q (w 0x15042a2873f06de 0x8b404a805509ba 0x23400142f988f6 0x149c10184ab0bb2) (w 0x9dc15b42038996 0xdf423482030b42 0x110427282f28407 0x12a420884050136)))) (q (q (q (w 0x187a04dc4690962 0x1a7425784e505e6 0x26c20281d30506 0x8b4101812702d2) (w 0x26e02a855b06fa 0xa404d824302d1 0x14fc17c80c1012a 0xa605e854d0572)) (q (w 0x15b4208840309f1 0xddc13085b105aa 0x26e2b5873f0306 0x160439f837d0759) (w 0x11a42d084a2824f 0x57c2d8416986de 0x78409580b909f6 0x5a412181f703f6))) (q (q (w 0x49e1ee812706de 0x60c04985b10af5 0x5a633f873f06fa 0x106c17785470881) (w 0x8841c0862d0772 0x104422d845d0962 0x11ec3998583094a 0x882101c36f08d2)) (q (w 0x90c0fb81e10e6e 0x42c09381690406 0x8b404d847b0212 0x88422e83e28137) (w 0x5bc095814b0ada 0x10140e9837702e2 0x11ec2b5873f0306 0x5a61be849e824f))))) (q (q (q (q (w 0x88422e83e30ac1 0x5c40b7812b0296 0x1cfc0c1840503a6 0x8b40b4836f08f6) (w 0x15415c809b024e 0x8b404a80290176 0x98402283968137 0x1cfc28b80bb8bb2)) (q (w 0x153c2a8810b06de 0x15415c80950136 0xca40148109045a 0x7e40a585e88137) (w 0x3b2093c12b0c2a 0x1cfa0b4c043011a 0x17a05dc36f0176 0x5be06b80f30b96))) (q (q (w 0x234013817181ce 0x25439280bf0086 0x42c1b785150176 0xae404d85410a8a) (w 0xa4084822d00aa 0x26e02981048053 0x5a400140bb8726 0x101c2ff42038bb2)) (q (w 0xa4c1ec42b7877e 0x14d2149c4690832 0x49e093800f801e 0x14bc0fd812b001d) (w 0x14ac15c853300aa 0x14aa007c0290a52 0x14cc23d8529024e 0x10bc0af81c4824f)))) (q (q (q (w 0x12416481dd0312 0x3d407980430096 0x3a407680d701aa 0x2b40538003011a) (w 0x45c299836f024e 0x14bc116800f0486 0xa415c853300aa 0xa608f8178801f)) (q (w 0x18206ac1b70311 0x1d840fd4061822a 0x143c1bf866681eb 0x12942c1845d07da) (w 0x1bca093c15908f6 0x118c0f6850f0022 0x1c141f6401188c2 0xae613681528257))) (q (q (w 0x3b4254800d0751 0xdbc08b808d06be 0xbce04680d0801b 0xa1406081c70e15) (w 0x121c325812685f3 0xd7e1a7837d094a 0xdfc0bc80350e49 0x42c28f825903b2)) (q (w 0x78409282f9021e 0xd7c12181f703f6 0xbe21afc54d02b2 0xbc428d42f98a12) (w 0x4dc0bc86a303b6 0x7ac0fc8155024a 0x56404b81e108c2 0x66c3604397890e))))))) (q (q (q (q (q (q (w 0x7e40aa812502f2 0x5640f0846103d6 0x66e0ac8097090e 0xe5c0cd824305f1) (w 0x2f40608095004e 0x66a1cbc159021e 0x2f40608095004e 0x80c23086768753)) (q (w 0x56423d80970336 0xd4068420386fa 0x147c1018725011a 0xdf41d481090216) (w 0x96438a8556806b 0x1541cb856b006a 0x4f43204035890e 0xb400140d1877e))) (q (q (w 0x1a841788517026a 0x7ac0f68155026e 0x43c313809708c2 0x132c24380350aa2) (w 0xd6007835f02b2 0x96421681d90cdd 0x2f43678570826b 0x11a42b5810f0c0e)) (q (w 0x56402a8035089e 0x11642e44035801e 0x68407584a901f6 0x71c0bc8149033e) (w 0x19f4132800d0506 0x45c0ac847b044a 0x494172802881d7 0x11841ed81f90a1e)))) (q (q (q (w 0x156a014c15903c2 0x9c014837701d6 0x30404a82f90486 0x3ae0ac8055017a) (w 0x12a403184590255 0x11ec0bc81a1033e 0x9b401f81db02b2 0x11ec112837f0a32)) (q (w 0xa07dc37702b2 0x7b401486770076 0x3ea014c47b08c2 0x192c014837f04b2) (w 0x176c07581090216 0xb4c06f831e8053 0x143c0e1863d01fa 0x118423183db0bde))) (q (q (w 0x98412c826d06fe 0x49c1b78159022e 0x145a01dc5db06de 0x42c001802705e6) (w 0x189c05680a7017e 0xb428b40bf812a 0x9b4006869f0006 0x11ec112867d04ca)) (q (w 0x362ec85db02b2 0xebc2c882d30679 0x118423184a90b92 0x176c1b7800d08ba) (w 0x37c3ac400d822e 0x17240e183af01fa 0x744230846307b6 0x126c130825904da))))) (q (q (q (q (w 0xdbc0ac8117001a 0xdbc05f803b0bb6 0x3c02a80290a9e 0x12cc28d400d806a) (w 0x199c1bf809507f2 0x143c17285db023e 0x113c234846707da 0x15401a800d0896)) (q (w 0x36007815908f6 0xa6021811702dd 0x36007840b0019 0x102c05680330049) (w 0x2340e58002804b 0x14bc1a280250956 0x3437484ad00aa 0x78c0fb402d801e))) (q (q (w 0x66c03287228067 0x121c23481690e12 0x5f409a803586fa 0x4240888513007e) (w 0xee205853b02b2 0xd612181150069 0xfc01a80f50509 0x5642e882f10a26)) (q (w 0xd6205848708d2 0x34433d86470005 0xd4205847b077e 0x181c29d84870076) (w 0x14cc02a852f08d2 0x34295800f005a 0x3e1a28696801b 0x3c016c3450eed)))) (q (q (q (w 0x3e006806f06de 0xc7a01ac37d0b25 0x157a01dc50f055a 0x181c02a855b001e) (w 0xd1401284aa801f 0x12b426584ad00de 0x179a012c00d001e 0x12aa05fc1630c96)) (q (w 0xd143ac80bf00de 0x3425684cb00de 0x156c012800f045a 0x34c001400f80aa) (w 0x12241828632804b 0xec00840bf86fa 0x102c04b846108c6 0x3c2b3401182b2))) (q (q (w 0x11a43258010801f 0xc7a008c06f06fa 0x86c23181630a02 0xdf423485d909d2) (w 0x44116864b04ee 0x36007800d00de 0xd3a007c287063d 0x45c17a400d801a)) (q (w 0x4540bf40118592 0x104417784408077 0x3206fc4a1077a 0x48437f40eb8106) (w 0x3d63ac83070006 0x1c5c07a80090b45 0x3402a85a5013e 0x1ddc01a400981d6)))))) (q (q (q (q (q (w 0x169400484cb06fa 0x26006805501d6 0x183201ac04f00bd 0x3ae2a2857b0e5a) (w 0x11a41b38305062d 0x3ee1aa855881eb 0xc7a08fc45b062d 0x16ca093c3d90d1e)) (q (w 0xf1c29a412b8692 0xaa41f941358a52 0x17aa09bc42f02c2 0x11a424382cf068e) (w 0x15c176414986de 0x324183871082ab 0x2641a480870636 0x20c0b4c08702c3))) (q (q (w 0x5a20bec52902df 0x43c29a808306fa 0x49a0bfc4690212 0x53c0b54127851a) (w 0x152c3068558829f 0x13e407d419b8b0a 0xa140e9853e81f7 0x11a40be419f8486)) (q (w 0x11a4041831e82fb 0x161427c85588387 0x108c0e184550c7e 0x68c20f843d05a6) (w 0x16540cd41c38822 0x14ac09a85368337 0x66c20881c3001a 0x151c0e9827f04ca)))) (q (q (q (w 0x43c0be83550486 0x181c1be819f0212 0x121c07d8584826b 0x11a416a84a50822) (w 0x181c29f854706fa 0x11fc36f40fb826a 0x11a408f84a4826b 0x4de09b82c8823f)) (q (w 0x5ba0bec4310975 0x66e1be816f88d2 0x67e0cf810f07cd 0x70e23483a70a95) (w 0xd6421e832b0755 0x121c2db84a50822 0x72e0d986ae838f 0x15640d3824b0d5d))) (q (q (w 0x71c1be83550b62 0x1ac4141822f04ca 0x174a0e3c1d308d2 0x43c1be84a502de) (w 0x11a40e181c70212 0x6020b7c19f01f6 0x152425283bf07d6 0xfd439783fb090e)) (q (w 0x67c07d846902de 0x108c0f940fb8c0e 0x16541d68411087a 0x15142c081d30cfe) (w 0x1a1a0b7c37d01f6 0x49a09ac65d026a 0x1044250845908b6 0x242be84690d0e))))) (q (q (q (q (w 0x9842a8860d0af6 0x5bc256867f06aa 0x49e07d854503a6 0x49a0c0c0090af9) (w 0x1a1c0c0412786fa 0x74c0b784ad0822 0xdf41aa82d50a8a 0xb5a07dc12701f6)) (q (w 0x31a093c37d011e 0x1a2421e402b8056 0x23c12f86a682df 0x49a0c0c37d08d2) (w 0xbc4306854d0c42 0x121c29f840308d2 0x67e1d280fb0996 0x13bc2a9824b09c1))) (q (q (w 0x12b408a826b024e 0x104421e81b3045e 0x1ac414182430d82 0x11a4178852103a6) (w 0x132c29f817f090e 0x67c2a383a501f6 0x5fe0418318824f 0x67e17e82f70591)) (q (w 0xa341a4837d02fd 0x17ca0e1c12702ff 0xb240298329012a 0x4541c080bf05b2) (w 0x191424382f10a2a 0xc9409384690646 0x25420d81a4838f 0x146431083290d82)))) (q (q (q (w 0x132c121848705e2 0xc941c081c70d62 0x49c1d280fb08d2 0xc141b982c8838f) (w 0xdf41a6803b08aa 0x16a20e8c2d9090e 0x8b41f1815d015a 0x234047807b0006)) (q (w 0xdf4265848703a2 0xe9407d81c30a26 0x71c088810f024e 0x7461148610838f) (w 0x76623281fd0699 0x7640f5c3050591 0x182c1e883eb0932 0xefc23982b7001a))) (q (q (w 0x132c2a4828d090e 0x3ec23481c307f6 0x71c1fa8127074a 0x27c1a480ce824f) (w 0x103416340cf8456 0x70e14683490082 0x66a0e3c45f0c15 0x44c067419b8226)) (q (w 0x121c34440cf824e 0x159c23b827707be 0x158c19283830702 0x49c13880cf001a) (w 0x44e20685fe819f 0x1dc14686f30585 0x1de06883490082 0x4aa068c3fb0a6d)))))))) (q (q (q (q (q (q (q (w 0xb0c16d82c9038e 0xd2402081c301ea 0xffc068828d08d2 0x5cc112404187ea) (w 0x34623084530d6a 0x1784254806f06c5 0x1782095c45908d2 0x4f4089837d011a)) (q (w 0x49c06783ff051a 0x118c32b81f8827b 0x1c8c27f41c383c2 0x121c23b826f0c8e) (w 0x1b7411241c788d2 0x12920ecc45508b6 0x1bc17c82430572 0x43c23481d9069a))) (q (q (w 0xc1c39141d98386 0x25405e806f069a 0x71c26581d903c3 0x44c09281730386) (w 0x43c1be813d074a 0xfd414680b7032e 0xffc20d81270082 0x17040bc4173819e)) (q (w 0x2540138157044a 0x1ec05e80c10006 0x11841e585e100de 0x5440ec402788a6) (w 0xe9426984cb0b62 0x44c09281730836 0x43c09e837d004e 0x10414680b7032e)))) (q (q (q (w 0x49c06783ff07ea 0x43c1be813d03c2 0x33c093804107fe 0xf54092812a804f) (w 0x65c1be802707a2 0x11a41ff828d016e 0x9e06783f5024e 0x18140bb81b70c01)) (q (w 0x7940968231044e 0x11a40cd800d044e 0x9c0ac80cf07ea 0x4ec0064027824e) (w 0x51a020c2b700ee 0x22434d849d0c6e 0x1de0f284690452 0x11a436881250791))) (q (q (w 0x90c2fd40b7811e 0x74c24385a101be 0x37c166852c8183 0xdbc23482dd077a) (w 0x44e23486d6819f 0x9c07580770aa1 0x5fc013853301f6 0x154203bc0270a66)) (q (w 0x2da075c57b0c1a 0x15ec07580b784be 0x3ae01383fb0a7e 0xb24093c3050c69) (w 0x42c28f837305b2 0x121c1218259050a 0xf8c1b9862e8257 0x165c09ec477090e))))) (q (q (q (q (w 0x106420d843d0846 0x11dc09584a90822 0x121c0e9802708d2 0xdf41fd80fb0996) (w 0x1de29f807701d6 0x1a5c02a83f70b89 0xecc30f40eb868a 0x3ac29d8425026a)) (q (w 0x1bc23480930182 0xdbc1a2869703a6 0x24c04185348127 0x1dc1a283fb0d2e) (w 0xfdc2ac40938a7e 0xa14084816881d7 0xf1420884a90486 0x11a4044859f08b6))) (q (q (w 0x14ea07dc1d306de 0x13dc07580fb07ee 0x14fc03b84c707f6 0x20c090816081f7) (w 0x24c07d8535010e 0x20e03b836f08d2 0x109409a83b3087d 0x128c08487748127)) (q (w 0x74c0608093019e 0x9c234869700de 0x3aa049c34506de 0x24c26384f7016e) (w 0x14fc03b83fb0106 0x17ec06f40838ac2 0x11a408f824303a6 0x116c1a2828d07f6)))) (q (q (q (w 0x1dc041836f091e 0x5fc29d40938a7e 0x12a40ce868e816f 0x2dc343841107b2) (w 0x74c146846903de 0x3062e2853a816f 0x106414986310951 0x79c15f829f0592)) (q (w 0x21c3bc80030062 0xd1414680f508d2 0x123c183845f08b6 0x1c7c0f8408786de) (w 0x2dc06080870a56 0xa34016805503a6 0xdbc247845f08b6 0x2de0568224810f))) (q (q (w 0x1c94001815d0bcd 0xc1c22d829707c6 0x30605a81ef045a 0x108c14f839302a9) (w 0x1064001843d0592 0x15640f880910822 0x74c2f881e70182 0xc1c04984c7010e)) (q (w 0xa34247802d01ea 0x1dc1b783450106 0x1de2b183fb0a7e 0x1672041c0270abd) (w 0x20c2b3878d0822 0x21c01384fa810f 0x42043c3ff0be2 0x123c07a845f0c16)))))) (q (q (q (q (q (w 0x11a41a2828d081a 0x1c94068401186de 0x103435683d107aa 0x4f405f82c88127) (w 0xf8c04983730832 0x121c23b828d04ee 0x18205fc37d08d2 0x75c177851f007e)) (q (w 0x104421286870876 0x103427a82730126 0xdf405f8581051a 0x441fd802708d2) (w 0x522008c077010e 0x442b14061898e 0x4940ea851e8023 0x340c08113022a))) (q (q (w 0x442a2819b0a66 0x66c0064077804e 0x1dc13880878022 0x2203bc0270e62) (w 0x44006802700c2 0x1aa4106400980ee 0x1802013c4a9001b 0xa1c01384ab026e)) (q (w 0x116c231845f060a 0x11a43ac871708aa 0x2da013c34506de 0x23c013406182c6) (w 0x2603b80090022 0x564113847b0cb5 0x79c15282bc804f 0x1c9c07a807d0006)))) (q (q (q (w 0x50c041836f068a 0xf44020841b010e 0xefc15b828d080e 0x2623480110012) (w 0x6fc1f482e50865 0x130422d8153066e 0x194a008c477097e 0x100421e40418222)) (q (w 0x47434c40778826 0x20e011822480fb 0x11e4196845f07e5 0x24e1b48126810f) (w 0xcc205bc0b30151 0x114422d847f096a 0x3061448546817f 0x7bc12185cd0411))) (q (q (w 0x154004856a819f 0x37e126827e81a3 0x175203bc1d300ed 0xdd43b740eb849a) (w 0xb9c175834081eb 0x19aa07dc10508ea 0xd841db411386da 0x2fe19f80be823f)) (q (w 0xa093c0b10349 0x1c8203ac075010a 0x1b4c0d6412b8112 0xbe0178034826b) (w 0x4de1bd83690591 0x4f60ca818f0509 0x3220a3c1af0d5d 0x8dc07640c98132))))) (q (q (q (q (w 0xe1c078414981ce 0x5561b8869081e3 0x1aec1cc829b0665 0x58605883030cf2) (w 0xc7a0b1c6730771 0xdec18b416980f6 0x2c423e833682e7 0x5fe12d84c482f3)) (q (w 0x6061cc839f0591 0x1c420c7c13509d5 0x16e405440398072 0x45409340a9865e) (w 0xa341838168824f 0xa1c0b9416988da 0xccc19784470302 0x2bc181833b0546))) (q (q (w 0x23604685e2815f 0x6020b9c37b0301 0x1b20b9c1730b7e 0x2dc14d833106a2) (w 0x2bc14780030152 0x2da036c1730606 0xc6c2238331051e 0x1b60b9830300da)) (q (w 0xc7422380b10661 0x1b60b9830300da 0xcc418c8295016d 0x1b43af8173088e) (w 0x1b6036837b0606 0x23200dc01b0069 0x1b619d806d015e 0x352054c1c10869)))) (q (q (q (w 0xba057c2350332 0x242ad40b785fa 0xa941c240d58aca 0x2a41f6417388f6) (w 0x1ac104821104de 0x183a0c0c1e508f6 0x6660f28209042a 0x57c16581c10449)) (q (w 0x8d40c0419b88f6 0x11ec286822505ca 0x61423781e5077e 0x19c185830708b6) (w 0x844104418180d2 0x10820d6c1e5046a 0x6de1eb83d305a6 0x1ac342825703fe))) (q (q (w 0x116c0c2846f077e 0x1a6034830b060e 0x1a40d6818107d9 0x11bc1df847b00ce) (w 0x119430e83ee80d3 0x11ec1df81e500d2 0x1ae0c2818708de 0x1943428201036d)) (q (w 0x8e411d806b0332 0x1a4232823d0916 0x7941df847b030a 0x1e4106406988de) (w 0x6240a083d30346 0x11bc0f283bf02be 0x12e4054406b80d2 0x194033822508ca))))))) (q (q (q (q (q (q (w 0x1434172846f03ca 0x11ec1df806b07da 0xf4c0d1820c80cb 0x66a033c46f0282) (w 0x1940338189014e 0x1960f283bf00d2 0x19400183bf02e5 0x1f2032c3bf079e)) (q (w 0x192033c3590702 0x9741064065880e 0x12a2034c46f0282 0x11ec030406b86f2) (w 0xae04e802a80c3 0xce203cc3fb0a91 0x47405d407d8722 0x1ae234806a813b))) (q (q (w 0x692054c3a301f5 0x19429e40bb822a 0x151c03c873901f7 0x3ec2a3411d80e6) (w 0x3b207dc07300f2 0x2860508149033a 0x57e21385f90291 0xb22064c2b50191)) (q (w 0xed426483eb0712 0x30414880c9077a 0xd64050815f07aa 0x48418a806f0622) (w 0x1bd41a580fb03de 0x151c03c83bf023a 0x1e602a807307ea 0x1592050c0970cf9)))) (q (q (q (w 0x25412040c180aa 0x1cc350832907fe 0x1aaa064c48500f2 0x89c055825502f6) (w 0xfd40cb813b06b6 0x2860ac80a08157 0x113c0f684090005 0x2ac1df81730142)) (q (w 0x1cc1fa8329012a 0x1e6064848500f2 0x2861b2838b0e05 0x2ae1bb825f01d9) (w 0x1dea05bc047016d 0x242b7407b80f6 0x10c05540c980aa 0x48c35980030d56))) (q (q (w 0x326064857681f7 0xb6c330411d8722 0x45c30483b50592 0x3241c680c906ee) (w 0x47408b80f48243 0xcfc064411d8242 0xe2c08f411d823a 0xaf41688298823f)) (q (w 0x48e1b887408243 0x56606b836506ad 0x57e1828361091d 0x35e24680d702fd) (w 0x5ce246839b097d 0x1be2015c1190055 0x7942fa41198892 0x118c00686c082f7))))) (q (q (q (q (w 0xd1418d85f708b6 0xdf412f846b0996 0x1bf2006c08f06aa 0x234174417f839a) (w 0x61623a86be8303 0x420c3c6830c99 0x121c26640118162 0x66608b8154832f)) (q (w 0xc091c3450245 0x28a0cdc0ad014e 0xe540cc40a388ee 0x113422a81d08333) (w 0x68e1c982c8833b 0x5620d2c3690c9d 0xdc41db41598716 0x6de1b685be835b))) (q (q (w 0x5820e0c0370c51 0x6415f41618676 0x1e42b840238046 0x5c10d41c38af2) (w 0xd140db41c78032 0x15dc03c856e836f 0x64e0c981fa839b 0x582068c0d10ae5)) (q (w 0xe6c170416188fa 0x756221870c83a3 0x1ee3a0807b0005 0x19c20eac1d503ed) (w 0x4342a641d784ea 0x76612a80ec821b 0x40a0d8c29d0361 0x3620f0c05104f2)))) (q (q (q (w 0x7b60f080e5008a 0x141a0f8c28f0555 0xe8c04d41f38746 0x196032854c8137) (w 0x15320fbc08f0a99 0x36c08240818102 0x7a42a640db820e 0x23e04781d8820f)) (q (w 0x5ca0ecc4490d29 0x6340fa417384ee 0x92c09e82850e1a 0x6361fd85f0827b) (w 0x153209fc13f0a99 0x81c2a641338266 0x7d6105854c83d3 0x15320fcc20f0a99))) (q (q (w 0x8242a641fd8446 0x226044854c8403 0x1532101c20d0a99 0x166c2a64205840a) (w 0x8262c6854c840f 0x1532045c08b0a99 0x2442a64085810a 0x82e235854c8123)) (q (w 0x1532106c4710a99 0x4e42a6420f88de 0x846113854c8273 0x1532111c2290a99) (w 0x4ec2a641e583ca 0x5060a0854c8277 0x8b20a1c1430a99 0x7bc0a2422783de)))))) (q (q (q (q (q (w 0x7fe0ff854c828b 0x1532114c25f0a99 0x18642a6422b8bba 0x8c612a854c845b) (w 0x1532002c0050a99 0x18dc2a642358d26 0x6ee0dd854c846f 0x153211cc6810a99)) (q (w 0x142c2a6423b8d66 0x92e368854c847b 0x153212ac4d70a99 0x1c1c2a642578986) (w 0x97637b854c84b7 0x153212fc6ab0a99 0x1cd42a641df83be 0x336066854c84c3))) (q (q (w 0x1532061c0c30a99 0x18ac2a6426b86aa 0x9e6301854c84e3 0x153213fc5b50a99) (w 0x3642a642418482 0xa1e158854c81b3 0x1532144c35b0a99 0x1c3c2a6428f8b76)) (q (w 0x3de07b854c8523 0x1532013c0270a99 0x4ac2a640cf819e 0x5260f781488257) (w 0x1532034c0690a99 0x2ac2a641ef8d86 0x5ee0bd854c8157 0x153208cc1190a99)))) (q (q (q (w 0x342a640fb81f6 0x1d603a854c801b 0x15320cec19d0a99 0x23c2a641ed83da) (w 0x13140cb84c0811f 0x1744362419788e6 0x197c06c42938a6a 0xdc02f42978462)) (q (w 0x21c10b84c48533 0xcb422d832f0856 0x8c2043c2a108f2 0x4320f0c1ed03c2) (w 0x115c0fa41ed80ca 0x13b4282429b888e 0xc01885bc853b 0x8040a181070132))) (q (q (w 0x90c1078081040a 0x41e0a180988063 0x81609d80810185 0x7d214fc0010131) (w 0x83c14f807503ca 0xc43584107820e 0xaa14fc2050a86 0x42401e402b8102)) (q (w 0xac03a403d820e 0x32a015c29f007a 0x147402080810b4e 0xc414f81090056) (w 0xae08382050a86 0x892018c36f01a1 0xf61608019002e 0x1bc2010c0210105))))) (q (q (q (w 0xf2020c3a308a6 0x4fc12540218042 0x1334260403d8462 0x16ac11381f680eb) (w 0x112422d845d001e 0x4fc101400f86f6 0x9bc23f816e8107 0x62c1278415039e)) (q (w 0x10c04580ec8197 0x4862078120820f 0xfc20b7c1e70ca9 0x9cc1a9418b8726) (w 0x14fa0e7c0b302ba 0x1542bc42058512 0x7406d40558ae2 0x18ec37784c4803b))) (w 0x1b7 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,846777894210412596),(4,16980287575),(6,1144053408875585588),(7,77078282225337043929727126),(8,1153061707239317694),(9,1515673),(13,7674741838959682355335),(14,8191210144475529781383),(16,74357498132406382861107335),(17,972891881876021383),(18,10402971780),(19,127006345076788),(20,8301732974134400450693),(21,8449572657244570042420),(22,1031448024491663508),(23,936836693155217543),(24,1139532216122646624),(25,32989308690452),(26,7674566190327542120583),(28,10268852361),(29,1139531663681945745),(30,9002794829423112658996),(32,1148548762098589886),(38,153),(42,1144053407936053374),(45,113260906021007),(48,127006345150599),(50,15504023604),(51,1153045209396535389),(52,9335083923479846879284),(53,9335178530960543686844),(54,1761493),(57,6980034645),(58,9408974515554886598846),(59,68726859538473),(60,15100207189),(61,1098999269854716038),(62,15101255893),(63,15369674905),(64,10268876852),(65,73751411773999945809436724),(66,84122639835188),(67,9408879931166081867983),(68,117108257234996),(69,10000310324),(70,14295408774),(71,8117526754821082808372),(72,117107988668468),(73,17114554581),(75,140199679279254),(76,10268893316),(77,9408771827179080302737),(78,1013423728363749521),(80,140752589643984),(81,9408839381172819394663),(84,9408807865323961450646),(85,9335065899184054960180),(87,12819341489),(91,112710680453255),(92,6789203551128319410278),(93,122057334636689),(95,9261278953125920628798),(96,8322211925),(97,1031425480744665140),(98,563003283896442905),(100,139103657705574),(101,9408947485154384609325),(102,4949472509237705179582440242577460),(103,73751264200036356721188916),(104,139103255052384),(106,8322211924),(107,77078097834466849771208864),(108,140199410892852),(109,9408965512754617745598),(111,68723637919792),(117,68723637919785),(119,1004423673317326988),(120,9076811514592278274198),(122,1013431976446238880),(123,76472970819325192729428020),(125,9335065929420423348276),(131,8117414157132810461236),(134,8412152194057900466201),(137,9445746394417000456352),(140,1130504672546816052),(141,15033426007),(142,139103657795686),(143,9445746396066469290144),(144,569521334997426734977882046632),(145,15101239429),(147,122060220498065),(148,77078245480481431733141654),(149,7859159753297231028276),(150,1040435979876712614),(151,3689610048812018368549),(153,95119098552372),(154,57181517242400),(155,14832804046),(156,92919806599220),(157,125905424130100),(158,68723033874464),(159,95118829854772),(160,125905692565556),(161,125905155432500),(162,774711505958502453),(163,567488191557632039),(164,76170443977821176980406325),(166,127008694296791),(167,88859885123836129285840932),(169,138001461330070),(170,1013431976244936864),(172,137454054760658),(173,1144040764491153513),(175,125909182669013),(176,16980304085),(177,633893310382759229058416877628),(180,125908847075475),(182,626471413061253009550160543838),(183,1013430877068910752),(184,557139514502138156813596590216),(185,140754603131099),(188,122060220809414),(189,968375086095712308),(190,1153061707239252143),(191,68722496970784),(192,125908511531142),(194,140202632470741),(195,74357756485899307659444392),(197,9445746396615620690065),(198,1040487),(199,307040565614388319184289628192),(201,490925348289355796),(203,9408911461311812714686),(204,140202833780944),(205,15101239447),(206,950343644082241588),(207,14631444625),(209,123710025187532),(210,986405429000274068),(212,8389492795),(214,9445746397715736731808),(216,140203236384913),(219,123709353992340),(221,1107986675148177460),(224,882795696851394693),(225,1144038014773264510),(227,104465953792135),(228,69822142816288),(229,567514580172357676),(230,1035951623716372582),(231,118209446797447),(232,1148538314254712982),(234,563009331076177940),(235,1148544910921973935),(236,1130533264211607716),(238,11879645328),(239,557139516457641663908730273844),(240,77077212075461949636354100),(242,1466420),(243,15101280465),(244,9002857885867223318580),(245,117112150016204),(246,8522832658500157775897),(247,117107988676660),(248,574473699433001616000639090821),(249,77078245480468785201938582),(250,9002839868169239298100),(251,14295408692),(252,101166680678452),(254,1107989974287040564),(255,103916265316404),(256,9002857885867223187508),(257,9002857882567748780084),(258,125906698272808),(259,846764700742025268),(260,846777896357896244),(261,16980549684),(262,16443416628),(263,16443547700),(264,12416524340),(269,104465954029718),(273,12416393268),(275,101716101103669),(276,16980090932),(277,139100570157108),(278,139100570034228),(280,12685000756),(281,139103590605013),(282,17114013748),(283,9002839868169843277876),(284,8449437545956878884916),(285,14429610036),(286,604183654732187160241427783732),(287,68727664451629),(288,127004935634996),(290,15503335559),(293,1098981674178478132),(298,959367887646474292),(299,4949472500775003036319003790442548),(300,16980091054),(301,1026922426577354792),(302,140202162454580),(303,10000318516),(304,1031425481684066356),(305,1148553160883421371),(308,69827176136751),(309,140754468642868),(310,1564844),(311,17114325164),(312,8117526774614707970100),(316,1107981725869457460),(319,1107989973280407604),(323,846777895082942516),(327,1112492474402766900),(328,828757999954894900),(329,125354527137816),(331,77077138351539348116217908),(332,7674566190327676371077),(333,1112490274037334068),(334,2990397),(343,9408668237789909090336),(347,127008962683044),(349,101166815166614),(354,4649079462212430839852),(369,1035953268822188056),(372,125908511531156),(376,9335178535351274446865),(378,1013430876934627488),(390,1148531716178313370),(393,68725986992148),(400,9261364524272049627284),(410,123709488226454),(414,9335065929974743187652),(417,1013431976379072662),(425,968378385436033174),(437,16980353230),(441,1148555360443424943),(447,127005539819670),(497,1139548160047939758),(498,53330340872217),(499,24),(501,1148545463832297679),(532,1035951070872674400),(539,572025879468318782),(544,59380607877161),(578,696373),(583,1031448024491663570),(585,69827377856604),(586,222109872660533),(587,563000534983155732),(595,382838957635182617),(606,77078319285480922248118462),(615,1035920283473354776),(616,140204511707358),(618,3252517),(620,1024101),(621,3252519),(623,77078319285472674971312318),(625,217707194990636),(629,4575067281746565644332),(633,3318109),(638,1108004270019068039),(709,9335178535360133865660),(711,69827377741886),(716,69827377725500),(725,140200082030742),(726,74357239914028594380767382),(727,69827377872990),(737,5132068673494926748087891515539488),(741,123709689569425),(746,4161241129),(747,115458788458643),(749,17114833121),(751,855785096015585430),(754,70125593703468927250366550),(760,8523677799),(764,1067474069577007252),(766,4026794001),(767,1044961022799683748),(771,8523620439),(772,16980336855),(774,57181383073833),(779,1026913084218613784),(781,15503515688),(783,60480119504937),(785,999894786331902102),(786,68725651185684),(788,7231862348606625349765),(796,9335097462319832473764),(803,9224480056518695886995),(804,1745043),(806,74357424264358696855126184),(808,9335043388884110278804),(810,1013430876867526816),(812,8560262142083107954821),(817,9445881521099733999806),(818,9076694401757962453124),(820,53330475089945),(822,68727664844860),(825,121504558719036),(837,999900284091367574),(838,101166210342935),(850,68726255165481),(855,567488191557648428),(856,4026867744),(864,1139548160517644476),(866,8389460069),(867,16913301608),(868,69827377799228),(869,9408965508355497582782),(870,16913301545),(873,57181517373487),(874,118210252128422),(876,69521425837986203972141206),(877,9408875429213171417238),(880,69827377455136),(881,108312969494662),(885,1008875592206417944),(893,7674633752568625463432),(896,5839167529),(905,15101305038),(908,855785096015429767),(910,1112516666678870180),(914,1237124),(916,4026736657),(918,1026943871617933408),(926,6912925781),(931,8301967182757513920662),(932,6778429481),(937,1153061708313141438),(939,1062977070777933988),(963,1153061706366836926)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x5f2015c2230055 0x14fa0bec297099a 0x1174100413b8276 0x544118424f8892) (w 0xa2610881e5043a 0x8f214fc2350a6d 0x1cc02e852f041a 0xb8c0288151036a)) (q (w 0x7e4130804301b2 0x2b4053825f0006 0x9742d5821d0a62 0x6d613b847703ca) (w 0x14c405883a10145 0x9dc106852f00e6 0x60c02781648147 0x9dc1d08127020a))) (q (q (w 0x23c0df84bc824f 0x24007c37b001e 0x49c29880730a5e 0x74404d82c9008e) (w 0x9dc23b81e5044a 0xdc02e408f899e 0x3ba02ec0510086 0x18a2077c3a3026e)) (q (w 0x3b414a803703fe 0x6fe02181370592 0x1e1c101800700bd 0x6fc0be84cd01c6) (w 0x24c07781e101e6 0x1cc021852f0012 0x29c298825f0006 0x28c04780b1015a)))) (q (q (q (w 0x9dc0da8211099e 0x44414f82350a26 0x23e08481e5074a 0x784051c0370051) (w 0x66c03c852e81e7 0x23c29980b10a62 0x9fc36c822482fb 0x7941ca827702fa)) (q (w 0x23c29984770212 0x79436d408f846a 0x5f410885aa82fb 0x3c2b5417d83ca) (w 0x344214804700e6 0x9fc09382c90ae6 0x9dc04b81d10136 0x4240f2817d0a3e))) (q (q (w 0x43c08580b508ee 0x6e403a400f811e 0x20a02ec27700ba 0x17403ac0d90462) (w 0x1cc2b5820d01de 0x22c0f280d10852 0x2c42b987250086 0x844144820880bb)) (q (w 0x147c392827700ba 0x824001405d88ee 0x9dc23b82110512 0x1c4c17d83b88107) (w 0x10c403a40978592 0x198c3a98449012e 0x77203ac08b072a 0x95c02c81c50052))))) (q (q (q (q (w 0x4fc003814301b2 0x77204bc08b0406 0x1640e2830d0146 0x112425b80970462) (w 0xec4107812080b3 0x4fc076824b06e2 0x8c416f82e50092 0x1641b984c501b2)) (q (w 0xe5406b80750116 0x1cf428d40598212 0xdc03ac5230a3a 0x79c0aa828b002a) (w 0x1c4c02580ed03fe 0x79410a80590592 0xc06b808b0106 0x11dc05880ad014e))) (q (q (w 0x43c007805d072a 0x9dc084808f0216 0xa41388074802b 0x40c11e86e301c6) (w 0x112422d8119049e 0x193413084d1037a 0x22c00a821d030e 0x2b405380830006)) (q (w 0x7941ca82770162 0x43c007805d08ee 0x3e084808f0216 0x14c403c81230a5d) (w 0x624224803c802b 0xb1413184d1034e 0x104c03b81a90846 0x11dc065853f095a)))) (q (q (q (w 0xf4091856c807b 0x9c03283dd00f2 0x9dc030839504be 0x159429f840503ca) (w 0x12e2ed8277004e 0x42c02580f30a39 0x29c001825f002a 0xe5413b80610162)) (q (w 0x3c08481e5013e 0x15ac077803c802b 0x1cb4045857f00e6 0x15cc392804301a2) (w 0x42c087851f0af6 0x9c058806507ba 0x12e007801504ee 0x24077803d0ac9))) (q (q (w 0x1cc289852f0086 0x97c37586170222 0x12c29a85310006 0x9dc03080a7004e) (w 0x1941ee84ad03ca 0x8d400a80b1001e 0x1c4c22481f2802b 0x12409f80ed0406)) (q (w 0x8c412f80d30006 0xdfc1ca81010c46 0x11dc0f2827700c2 0x9e00780150212) (w 0x80c298844909bd 0xc297813f00e6 0xb24103836b06f6 0x144c04d8045052e)))))) (q (q (q (q (q (w 0x14cc12f86170222 0x8c406c810903a2 0x4fc16881c0807b 0x81c001808b020e) (w 0x147c04d80450592 0x8c401e810b021e 0x1841bf81d101b2 0x4240f2802704ee)) (q (w 0x3c00a824100ca 0x1e428d400f846a 0x111c11b40158a3a 0x71c00c826d0442) (w 0x9e4148402783ca 0x21406380070536 0xf604f82230212 0x67401385d70005))) (q (q (w 0x4241118081018e 0x1c62013c03d013e 0xa6c13986e3015a 0x7dc12a8649063e) (w 0x115422381e506e2 0x10c00386fa807b 0x42c001851b0b96 0x2b408483e700f2)) (q (w 0x5c400a4049814e 0xc08580070016 0x2b405380490a62 0x5aa003c0270212) (w 0x52c1fe858f04fa 0x1a2c10d853f0702 0x1a013c1090bbe 0x49413680270ce6)))) (q (q (q (w 0x8dc2b282430462 0x794115828f0536 0x11542288159088e 0xf40e1847b039a) (w 0xd2003c47d001e 0x3f416480dd05fe 0x56410c8019013a 0x9e027845508a2)) (q (w 0x114024c301005d 0x9c10d826d0097 0x97c1f3810b002a 0xf4003808b0e4a) (w 0x392003c10908fa 0x1602180050052 0x7f400282430cd9 0x15d42b2826d0902))) (q (q (w 0x22c11c822d03f2 0x6401a400583ca 0x8c402282870006 0x7f411081bb04da) (w 0x156c03c80050e4a 0x70c00a830103ca 0xf9c08580070212 0xa240ef4005801e)) (q (w 0x7dc12a820104e6 0x7940028371041a 0x19941a14005800e 0x8ec0fe826d03f2) (w 0x1c00280b10722 0x43c2af400583ca 0xbb2002c00507ce 0xbbc2118057054e))))) (q (q (q (q (w 0x110421e82c904be 0x74c208841d0bf2 0x99405f40078c12 0x11400d40198426) (w 0x182429385cb01f6 0x42422d81790032 0x3c1c883e70216 0x1c2c54019800a)) (q (w 0x14fc08484050032 0xddc114820b0422 0x32003c391000a 0x97a00cc1f700d2) (w 0x5401d80450092 0xddc1f3810b000e 0x42400780190306 0x741a9400783ca))) (q (q (w 0x5200dc0ad0722 0x3dc12f801b0096 0x114017401d83ca 0x18e400d82b3002a) (w 0x1a40ec845904be 0x741f181410836 0x7940c18019000e 0x14108800f0212)) (q (w 0x1e1bb83e70216 0xe2c164841902d9 0x27405d84250702 0x9b41bb801500aa) (w 0x54c20c806a8033 0x19443a3815d0592 0x82c00c81f7034a 0x47405683770452)))) (q (q (q (w 0x660f2826d00c2 0x13c07e80dd0091 0x6407b800d002a 0x92006c26d015a) (w 0x2ac12580e90016 0xddc114820b04be 0xe440e786228017 0x79400580ad001a)) (q (w 0x8440078109000e 0x1e1f3810b000a 0x2e081821301fd 0x17c01780370005) (w 0x62c00580d301c2 0x2e180839300a6 0x34c07c82990005 0x11c05b825f01ce))) (q (q (w 0x2c38982c90772 0x132408483010142 0x2e0078007000a 0x5416481f7036d) (w 0x52006c3910716 0x341db833f068a 0x194290400d8e26 0x42400640158a46)) (q (w 0x2c00780070992 0x124a006c3e70216 0x58c1ac827b086e 0x6608482ef0772) (w 0x110421284130029 0x341c980190c3e 0x2c2938525080a 0x14fc00780070992))))))) (q (q (q (q (q (q (w 0xf9c08580050422 0x161f3810f0abe 0x5ca003c0c101a9 0xd14089400b88ee) (w 0x3e1ce8086801b 0x75200ac24d019d 0x12041344019849a 0x760ed853e8037)) (q (w 0x14fa012c1330a7d 0x102c29f4027881a 0xbe01f853e8053 0x14fa01ac1390a7d) (w 0x54429f40378422 0xf60ab853e8077 0x14fa01fc1770a7d 0x59c0b2404382ea))) (q (q (w 0x12e0b381448093 0x89a029c167081d 0x684025405582ce 0x4aa025c3d707a2) (w 0x80a02bc1e50446 0xd240f84059841a 0xe442b440018002 0x126027804880bb)) (q (w 0xca027c13b0185 0x5435840338492 0x56002822303ca 0xfe10e80af007d) (w 0x68a024c0510091 0xd140d64051823e 0x11dc1d0812880bf 0xf4059817a80c3)))) (q (q (q (w 0x9dc0084069806e 0x45403040118742 0x42035c5130162 0x4d43574011899a) (w 0x1de242855a80eb 0x20601986d30d5d 0xec00181f901b1 0x16ac10e801f014e)) (q (w 0x11dc0f2803704ee 0x2bc021401f80ee 0x1cf42b94043842e 0x7403140838afa) (w 0x4200ec115008a 0x12402d40118922 0x184054810502a6 0xaba022c2770162))) (q (q (w 0x7941118005014a 0x126242801f03a6 0x65420b829d04a5 0x8bc3658423087a) (w 0x74c358828304ca 0xf0c086806a80b7 0x124191800500b6 0x82c00f840505e2)) (q (w 0x63a02dc487090a 0x1b2c211843d032a 0x1ac41418265045e 0x7c00281d3080a) (w 0x16c2be8485090e 0x12a202dc5650742 0x10ac21e841106d6 0x90c13281970846))))) (q (q (q (q (w 0x74c02d86b10506 0x1214105801f080a 0xe842428005090e 0xc8c0f6805a80c3) (w 0x18429c857f090a 0x46008801f0092 0x3d40a6800f0591 0x11400f400f867e)) (q (w 0x3a022c011071e 0x45c0228011071e 0x1c042ae400f8022 0x3e2ad800f003e) (w 0x4607580050505 0x1ac200fc185001d 0x7a022c24d021e 0x72c075401f8742))) (q (q (w 0x11440ac40498c3e 0x16e0b7830901e2 0x18619f83350b59 0x662031c4490641) (w 0x3242c3406b83ce 0x21e35780ea810b 0x22e253812f03f5 0xf7a047c03b0439)) (q (w 0x105404080df0872 0x162400f85768103 0x15cc00f8580812f 0x27600f85668137) (w 0x64c0ea409f8aba 0x7c2ba40a184a2 0x10ac02040a38b0a 0x24c035404187d6)))) (q (q (q (w 0x2960b0807680d7 0x29403b80090ab9 0x2c408b805a814b 0x2942b2405b867e) (w 0x17c0068050814b 0x3608b84c9068a 0xb22028c00f0ae1 0x1d5a020c0410126)) (q (w 0x1b42ae405f804e 0x120c222409380ee 0x4f40d586af03c6 0x93408780c507ca) (w 0x29e05280930c0e 0x18c0f581590591 0xdc41a281b705ea 0x1b142c24063822e))) (q (q (w 0x2a60378371005a 0x13cc1ae80710115 0x16643648495047e 0x6e12684810036) (w 0x104c092805f0ac1 0x1bc00c81fb0822 0x1e4028824d00c6 0x45402381488117)) (q (w 0x10400e8137011a 0xbc0d88245033e 0xa400782770016 0x15f42c084cd0a3e) (w 0x1ca4248801b0116 0x1ac054400b849a 0xfec04080188037 0x6400d855e8033)))))) (q (q (q (q (q (w 0xfec39e818d00a2 0x1bc031400b8016 0x2a00dc0510033 0x182005c0a5014e) (w 0x7608b80b101ea 0x15a402e833f08fa 0x2c03880190053 0x15cc036856a8033)) (q (w 0x29c0388019005f 0x3401440198016 0x2c18a84ad0922 0xc5401780a50032) (w 0x3600c800b014e 0xa603e806b0af1 0x15e4312835900b5 0x3404d8029001e))) (q (q (w 0x294053800b0032 0xcfc1c8801c8017 0x1964025400d88fa 0x158c15b83bf080e) (w 0x11b40f384050be2 0x1d242b0828d02be 0x46c0058077068a 0x1c400d40198126)) (q (w 0xadc007401b8032 0xf8432a80970af2 0x6bc1778359024a 0x7ec08480870366) (w 0x1ac42ea8049092e 0x1a9405180a1049a 0x29400d84050066 0x26a00dc00b0032)))) (q (q (q (w 0x2c052801b008a 0x1ac2c2401b8032 0x25402a8220803b 0x45c0aa8381064e) (w 0x1ec22a84630046 0x11b40f38371091e 0x183400e828d02be 0x1440058405068a)) (q (w 0x6600c801b00f2 0x2c00c80450abd 0x2e02683e7014a 0xe9425684cb04d5) (w 0x8a436040198016 0x1c7427e401b8016 0xa340c0833b004e 0x76005813b0606))) (q (q (w 0xf7a011c3450679 0x15e413780db0846 0x15cc00483fb0032 0x106422c845f0046) (w 0x1c742f285ff0836 0xf0c146802700be 0x1594004801d0276 0x1c7401f401d8016)) (q (w 0x79409d828d004e 0x8e0058205006e 0xec140868d0179 0xa61198564804f) (w 0xa00cc0190ac9 0x1640a183cd0042 0xdf40fb81690036 0xbbc005828d03ca))))) (q (q (q (q (w 0x19a412182650b86 0x83c08781d30d62 0x15e423b8487080a 0x7400c800b0012) (w 0x1fc2b280090a62 0x7dc01640198052 0x642b980310016 0x662b280090052)) (q (w 0x2c2be81f700c5 0x7bc01e80228037 0x760058037009e 0x86005802b0a61) (w 0x2c0fb82e90ab9 0x158c30380748047 0x74c3588011048e 0x64002817f00ca))) (q (q (w 0x8e005801d0046 0x5aa00dc5f10035 0x91c02c8125028e 0x74c35880110486) (w 0x140bf80230036 0x6400e81e500ca 0x74202800b03ee 0x6600581e88023)) (q (w 0x7e200dc00b03e9 0x2c0fb401d8016 0xa600580908047 0x792015c00b0419) (w 0x2c098402d8016 0xc6005823a805f 0x432019c00b09d5 0x2c12a403d8016)))) (q (q (q (w 0x106005825a807f 0x97a022c00b0199 0x2c03240478016 0x12e00580888093) (w 0x1201ac00b0069 0x2c01b40058016 0x960058024806f 0x13a026c00b0409)) (q (w 0x2c02b404f8016 0x56005801480ab 0x70a005c00b00d1 0x2c0234057801e) (w 0x156a023c037009e 0x9c12c40598022 0x90c06085650042 0xdc027806f009a))) (q (q (w 0x8602c8047000a 0x1bc02483130105 0x840238037009e 0x19c2d7402780b2) (w 0x17f421285990a3a 0x1e40e680570992 0x90c0248011001e 0x1640238005009a)) (q (w 0x4601380210922 0x5ac0c882670065 0xa0c13286d50296 0xb420282850392) (w 0x27400881d3000a 0x10142f8814e8043 0x135426d802f03a6 0x5fc37081c909c6)))))))) (q (q (q (q (w 0x27c00880050786 0x862ae80210646 0x44010870100b1 0xa401a801a8023) (w 0x7413640218056 0x2c4018821f0006 0x2c01b847d005a 0x441f3803d0007)) (q (w 0xaea005c55d0abe 0x7601f80370076 0x14d2005c6070015 0x7200ac011002a) (w 0xdc00ec0210e4a 0x2c2af4021805a 0x8e01180628017 0x44020802d0039))) (q (q (w 0x1574006800a803b 0x15b2003c007001b 0x340058079003a 0x1b3400384d90022) (w 0x1e00880070922 0x1c298801f0a75 0xb413a808e8017 0x15e2006c477006e)) (q (w 0x3c0ad80730006 0x1c1ee802100a2 0xb401f40038022 0x1624007800d006e) (w 0x1c2b3400d800e 0x10c00b808c803b 0xac01280190036 0x4b400e800f04de)))) (q (q (q (w 0xc006861b0172 0xe0038037005a 0x404c400d880a 0x12c0098349008a) (w 0x24323800b0072 0x11dc016802b090e 0x14c1e0801d003e 0xa4a000c0030022)) (q (w 0x1594142824300aa 0x140e983dd0002 0x962000c0030022 0x2c009805503ae) (w 0xb42b280850012 0x6cc162400b803e 0xa0c2098247087a 0x2c00a86b102fe))) (q (w 0xac0e9800d0002 0xc003801d000a 0x26a000c00700a2 0x1c0018011007a) (w 0xc00486c68007 0x8c0088001001a 0x6187800700a2 0x800f0039)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h33 h44 h56 h58 h59 h60 h64 h78 h79 h91 h96 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u3 := (R u33 (R u1 Z11 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u97 := (R u33 Z1659 33)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u39 := (R u37 (R u33 Z1878 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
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
  have u17 := (R u33 Z3989 33)
  have u81 := (R u33 Z3991 33)
  have u32 := (R (R u33 Z4065 33) u96 96)
  have u53 := (R u33 Z4091 33)
  have u117 := (R u33 Z4092 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1328,(R u56 Z2660 56),(R u65 Z19 65)⟩,⟨(R u78 Z497 78),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u57 Z3106 57),(R u78 Z497 78)⟩,⟨(R u79 Z773 79),(R u100 Z2055 100),Z3756,(R u79 Z773 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2382,Z4140,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z129 65),(R u91 Z1391 91),(R (R Z2803 u117 117) u120 120),(R u65 Z129 65)⟩,⟨(R u79 Z545 79),(R u100 Z1799 100),Z3205,(R u79 Z545 79)⟩,⟨(R u78 Z816 78),Z2169,Z3910,(R u78 Z816 78)⟩,⟨(R u85 Z1109 85),(R u79 Z2427 79),(R u85 Z1109 85),(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z187 100),Z1496,(R (R (R u56 Z2885 56) u64 64) u184 184),(R u100 Z187 100)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u100 Z1867 100),Z3261,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z927,Z2256,Z4023,Z927⟩,⟨(R u85 Z1170 85),(R (R (R Z2537 u81 81) u97 97) u117 117),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z404,(R u78 Z1546 78),(R u121 Z2943 121),Z404⟩,⟨(R u78 Z706 78),(R u101 Z1988 101),Z3519,(R u78 Z706 78)⟩,⟨Z981,Z2356,(R u33 Z4087 33),Z981⟩,⟨Z1235,(R (R (R Z2616 u49 49) u59 59) u179 179),Z1235,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1337,Z2677,(R u65 Z65 65)⟩,⟨Z501,(R u100 Z1750 100),(R u121 Z3137 121),Z501⟩,⟨Z777,(R u121 Z2102 121),Z3825,Z777⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2411,Z4153,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z158,(R u91 Z1423 91),(R (R Z2832 u39 39) u53 53),Z158⟩,⟨(R u79 Z551 79),Z1810,Z3209,(R u79 Z551 79)⟩,⟨Z896,(R (R (R (R (R Z2194 u35 35) u41 41) u44 44) u59 59) u171 171),Z3922,Z896⟩,⟨(R u21 Z1130 21),Z2439,(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨(R u78 Z290 78),Z1507,(R u121 Z2931 121),(R u78 Z290 78)⟩,⟨Z613,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z3312 u96 96) u120 120) u124 124),Z613⟩,⟨(R Z934 u81 81),(R u100 Z2264 100),Z4027,(R Z934 u81 81)⟩,⟨(R u32 Z1187 32),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z447 65),(R u32 Z1562 32),(R u121 Z2978 121),(R u65 Z447 65)⟩,⟨(R u78 Z720 78),(R u101 Z1998 101),Z3525,(R u78 Z720 78)⟩,⟨Z1001,(R u78 Z2362 78),Z4114,Z1001⟩,⟨(R u121 Z1271 121),Z2639,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u91 Z1372 91),Z2753,(R u65 Z70 65)⟩,⟨Z505,(R u100 Z1754 100),Z3158,Z505⟩,⟨(R u32 Z797 32),(R (R (R (R (R Z2138 u34 34) u41 41) u44 44) u58 58) u170 170),Z3870,(R u32 Z797 32)⟩,⟨(R u21 Z1081 21),(R u79 Z2415 79),(R u21 Z1081 21),(R u21 Z1081 21)⟩⟩,⟨⟨(R u100 Z176 100),(R u21 Z1456 21),Z2852,(R u100 Z176 100)⟩,⟨(R u91 (R u79 Z557 79) 91),(R u100 Z1854 100),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u91 (R u79 Z557 79) 91)⟩,⟨(R (R Z908 u2 2) u17 17),Z2219,Z3930,(R (R Z908 u2 2) u17 17)⟩,⟨(R u21 Z1142 21),Z2473,(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨(R u79 Z334 79),Z1518,(R u121 Z2935 121),(R u79 Z334 79)⟩,⟨Z617,(R u101 Z1936 101),Z3425,Z617⟩,⟨(R u91 Z967 91),(R u101 Z2311 101),Z4041,(R u91 Z967 91)⟩,⟨(R u32 Z1199 32),Z2588,(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨Z475,(R u79 Z1595 79),(R u121 Z2982 121),Z475⟩,⟨(R u79 Z760 79),(R u56 Z2031 56),Z3613,(R u79 Z760 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u78 Z2368 78),Z4123,(R (R Z1015 u28 28) u148 148)⟩,⟨Z1296,Z2645,Z1296,Z1296⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u91 Z1385 91),Z2796,(R u65 Z117 65)⟩,⟨(R u79 Z539 79),(R Z1763 u97 97),Z3198,(R u79 Z539 79)⟩,⟨(R u79 Z808 79),Z2165,(R u33 Z3904 33),(R u79 Z808 79)⟩,⟨(R u85 Z1104 85),(R u79 Z2421 79),(R u85 Z1104 85),(R u85 Z1104 85)⟩⟩,⟨⟨(R u100 Z182 100),(R u85 Z1482 85),(R u56 Z2863 56),(R u100 Z182 100)⟩,⟨Z567,(R u100 Z1859 100),Z3252,Z567⟩,⟨Z923,Z2250,Z3938,Z923⟩,⟨(R u85 Z1159 85),Z2485,(R u85 Z1159 85),(R u85 Z1159 85)⟩⟩,⟨⟨(R u79 Z346 79),(R u78 Z1536 78),(R u121 Z2939 121),(R u79 Z346 79)⟩,⟨(R u79 Z656 79),Z1957,Z3500,(R u79 Z656 79)⟩,⟨(R u91 Z971 91),Z2329,Z4049,(R u91 Z971 91)⟩,⟨Z1214,Z2592,Z1214,Z1214⟩⟩,⟨⟨(R u78 Z491 78),(R u79 Z1599 79),(R u121 Z3039 121),(R u78 Z491 78)⟩,⟨(R u79 Z765 79),Z2046,Z3747,(R u79 Z765 79)⟩,⟨Z1038,Z2372,Z4132,Z1038⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u60 Z2649 60),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1331,(R u60 Z2662 60),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u78 Z498 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u57 Z3112 57),(R u78 Z498 78)⟩,⟨(R u79 Z774 79),(R u121 Z2093 121),Z3814,(R u79 Z774 79)⟩,⟨(R u85 Z1060 85),Z2388,Z4141,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u91 Z1392 91),Z2806,(R u65 Z130 65)⟩,⟨Z547,(R u100 Z1800 100),Z3206,Z547⟩,⟨(R u78 Z818 78),Z2170,Z3911,(R u78 Z818 78)⟩,⟨(R u85 Z1111 85),(R u79 Z2428 79),(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨(R u78 Z284 78),Z1500,(R u57 Z2925 57),(R u78 Z284 78)⟩,⟨Z599,(R u100 Z1868 100),Z3262,Z599⟩,⟨Z929,(R u100 Z2258 100),Z4024,Z929⟩,⟨(R u85 Z1171 85),Z2541,(R u85 Z1171 85),(R u85 Z1171 85)⟩⟩,⟨⟨Z405,(R Z1548 u96 96),(R u121 Z2944 121),Z405⟩,⟨(R u78 Z707 78),(R u101 Z1995 101),Z3521,(R u78 Z707 78)⟩,⟨(R u91 Z982 91),Z2358,(R u33 Z4089 33),(R u91 Z982 91)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z2618 u35 35) u49 49) u59 59) u179 179),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1338,(R u100 Z2683 100),(R u65 Z67 65)⟩,⟨(R u78 Z502 78),(R u100 Z1751 100),(R u121 Z3138 121),(R u78 Z502 78)⟩,⟨(R u32 Z794 32),(R u121 Z2106 121),Z3854,(R u32 Z794 32)⟩,⟨Z1076,(R u79 Z2412 79),Z4167,Z1076⟩⟩,⟨⟨Z172,(R u91 Z1428 91),Z2849,Z172⟩,⟨(R u91 Z554 91),(R Z1817 u97 97),Z3210,(R u91 Z554 91)⟩,⟨Z898,Z2203,Z3923,Z898⟩,⟨(R u21 Z1131 21),(R (R (R Z2458 u44 44) u64 64) u176 176),(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨(R u78 Z291 78),(R u32 Z1511 32),(R u121 Z2932 121),(R u78 Z291 78)⟩,⟨Z614,(R u101 Z1932 101),(R (R (R Z3315 u96 96) u120 120) u124 124),Z614⟩,⟨Z936,(R u100 Z2267 100),Z4033,Z936⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2574,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1579 u15 15) u27 27),(R u121 Z2979 121),(R u65 Z450 65)⟩,⟨(R u78 Z721 78),(R u101 Z2000 101),Z3598,(R u78 Z721 78)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u78 Z2365 78),Z4115,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2641,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u91 Z1373 91),(R u56 Z2764 56),(R u65 Z71 65)⟩,⟨Z509,Z1755,(R (R (R Z3179 u58 58) u64 64) u190 190),Z509⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3895,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 Z1083 21),(R u79 Z2417 79),(R u21 Z1083 21),(R u21 Z1083 21)⟩⟩,⟨⟨(R u100 Z177 100),(R u21 Z1462 21),(R (R Z2855 u117 117) u120 120),(R u100 Z177 100)⟩,⟨(R u91 Z558 91),(R u100 Z1856 100),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u91 Z558 91)⟩,⟨Z920,Z2220,Z3931,Z920⟩,⟨(R u21 Z1144 21),Z2482,(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1525 u14 14),(R u121 Z2936 121),(R u79 Z335 79)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1937 101),Z3489,(R u79 (R u78 Z645 78) 79)⟩,⟨Z968,(R u101 Z2317 101),Z4042,Z968⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2589,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u78 Z486 78),(R u91 (R u79 Z1596 79) 91),(R u121 Z3036 121),(R u78 Z486 78)⟩,⟨(R u79 Z761 79),(R (R (R Z2033 u36 36) u38 38) u39 39),Z3694,(R u79 Z761 79)⟩,⟨Z1017,Z2369,Z4124,Z1017⟩,⟨Z1305,Z2646,Z1305,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u91 Z1388 91),Z2797,(R u65 Z118 65)⟩,⟨(R u91 Z541 91),(R u100 Z1796 100),Z3199,(R u91 Z541 91)⟩,⟨(R u79 Z810 79),Z2166,Z3907,(R u79 Z810 79)⟩,⟨(R u85 Z1106 85),(R u79 Z2424 79),(R u85 Z1106 85),(R u85 Z1106 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u85 Z1488 85),(R (R (R u56 Z2880 56) u64 64) u184 184),(R u100 Z183 100)⟩,⟨Z570,(R u100 Z1863 100),Z3258,Z570⟩,⟨Z924,(R u100 Z2251 100),Z3939,Z924⟩,⟨(R u85 Z1166 85),Z2486,(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u78 Z1543 78),(R u121 Z2940 121),(R Z349 u69 69)⟩,⟨(R u78 Z698 78),(R u101 Z1985 101),Z3501,(R u78 Z698 78)⟩,⟨Z972,Z2341,(R u33 Z4081 33),Z972⟩,⟨Z1220,Z2593,Z1220,Z1220⟩⟩,⟨⟨(R u78 Z492 78),(R u32 Z1609 32),(R u121 (R u91 Z3040 91) 121),(R u78 Z492 78)⟩,⟨(R u79 Z766 79),(R u100 Z2048 100),Z3752,(R u79 Z766 79)⟩,⟨Z1039,(R u78 Z2373 78),Z4133,Z1039⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u60 (R u56 Z2652 56) 60),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z1335,(R u60 (R u56 Z2665 56) 60),(R u65 Z63 65)⟩,⟨Z499,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R (R Z3129 u45 45) u53 53),Z499⟩,⟨(R u79 Z775 79),(R u121 Z2096 121),Z3817,(R u79 Z775 79)⟩,⟨(R u85 Z1062 85),(R (R (R Z2406 u15 15) u39 39) u45 45),Z4147,(R u85 Z1062 85)⟩⟩,⟨⟨Z139,(R u91 Z1393 91),(R u56 Z2811 56),Z139⟩,⟨(R u91 Z548 91),(R u100 Z1801 100),Z3207,(R u91 Z548 91)⟩,⟨Z883,(R (R (R (R (R Z2191 u35 35) u41 41) u44 44) u59 59) u171 171),Z3916,Z883⟩,⟨(R u85 Z1112 85),Z2435,(R u85 Z1112 85),(R u85 Z1112 85)⟩⟩,⟨⟨(R u78 Z287 78),(R u32 Z1501 32),(R (R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u59 59) u185 185),(R u78 Z287 78)⟩,⟨Z605,(R u100 Z1869 100),Z3263,Z605⟩,⟨(R Z930 u81 81),(R u100 Z2260 100),Z4025,(R Z930 u81 81)⟩,⟨Z1180,(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),Z1180,Z1180⟩⟩,⟨⟨(R u65 Z434 65),Z1553,(R u121 Z2945 121),(R u65 Z434 65)⟩,⟨(R u78 Z718 78),(R u101 Z1996 101),Z3522,(R u78 Z718 78)⟩,⟨(R Z985 u81 81),(R u78 Z2359 78),(R u33 Z4099 33),(R Z985 u81 81)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R (R (R Z2620 u35 35) u49 49) u59 59) u179 179),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1339,(R u100 Z2689 100),(R u65 Z68 65)⟩,⟨(R u78 Z503 78),(R u100 Z1752 100),(R u121 Z3143 121),(R u78 Z503 78)⟩,⟨Z795,(R Z2112 u97 97),Z3866,Z795⟩,⟨(R u21 Z1077 21),Z2413,(R u21 Z1077 21),(R u21 Z1077 21)⟩⟩,⟨⟨Z173,(R (R Z1446 u96 96) u124 124),Z2850,Z173⟩,⟨(R u91 (R u79 Z555 79) 91),(R u100 Z1846 100),Z3211,(R u91 (R u79 Z555 79) 91)⟩,⟨Z901,Z2217,(R u33 Z3926 33),Z901⟩,⟨(R u21 Z1133 21),(R (R (R Z2461 u44 44) u64 64) u176 176),(R u21 Z1133 21),(R u21 Z1133 21)⟩⟩,⟨⟨(R Z296 u69 69),(R u32 Z1513 32),(R u121 Z2933 121),(R Z296 u69 69)⟩,⟨Z615,(R u101 Z1933 101),(R (R (R Z3316 u96 96) u120 120) u124 124),Z615⟩,⟨(R (R (R Z957 u3 3) u17 17) u27 27),(R Z2272 u124 124),(R u33 Z4036 33),(R (R (R Z957 u3 3) u17 17) u27 27)⟩,⟨(R u32 Z1193 32),Z2580,(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨Z455,(R u91 (R u79 Z1591 79) 91),(R u121 Z2980 121),Z455⟩,⟨(R u78 Z723 78),Z2009,Z3604,(R u78 Z723 78)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2366,Z4116,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2642,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨Z87,(R u91 Z1375 91),(R u56 Z2768 56),Z87⟩,⟨Z512,Z1756,(R (R (R Z3180 u58 58) u64 64) u190 190),Z512⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R (R (R (R Z2141 u34 34) u41 41) u44 44) u58 58) u170 170),Z3900,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1085 21),(R u79 Z2418 79),(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩,⟨⟨Z179,(R u85 Z1475 85),(R (R Z2856 u117 117) u120 120),Z179⟩,⟨Z565,(R u100 Z1857 100),(R (R (R Z3234 u59 59) u64 64) u191 191),Z565⟩,⟨Z921,Z2221,Z3932,Z921⟩,⟨(R u85 Z1156 85),Z2483,(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨(R u79 Z343 79),(R u78 Z1532 78),(R u121 Z2937 121),(R u79 Z343 79)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1938 101),Z3491,(R u79 (R u78 Z647 78) 79)⟩,⟨Z969,(R u101 Z2320 101),Z4043,Z969⟩,⟨(R u56 Z1201 56),Z2590,(R u56 Z1201 56),(R u56 Z1201 56)⟩⟩,⟨⟨Z488,(R u91 Z1597 91),(R u121 Z3037 121),Z488⟩,⟨(R u79 Z762 79),(R u100 Z2042 100),Z3742,(R u79 Z762 79)⟩,⟨Z1036,(R u78 Z2370 78),Z4125,Z1036⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2647,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u91 Z1389 91),Z2799,(R u65 Z126 65)⟩,⟨(R u79 Z543 79),(R u100 Z1797 100),Z3200,(R u79 Z543 79)⟩,⟨(R u79 Z812 79),Z2167,Z3908,(R u79 Z812 79)⟩,⟨(R u85 Z1107 85),Z2425,(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨(R u100 Z185 100),(R u85 Z1490 85),(R (R (R u56 Z2881 56) u64 64) u184 184),(R u100 Z185 100)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u100 Z1865 100),Z3259,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z925,Z2253,Z4017,Z925⟩,⟨(R u85 Z1167 85),Z2487,(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨Z400,Z1544,(R u121 Z2941 121),Z400⟩,⟨(R u78 Z702 78),(R u101 Z1986 101),Z3503,(R u78 Z702 78)⟩,⟨(R u91 Z979 91),(R (R (R Z2351 u14 14) u38 38) u45 45),(R u33 Z4083 33),(R u91 Z979 91)⟩,⟨(R (R Z1233 u96 96) u120 120),Z2594,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨Z495,(R u32 Z1614 32),(R u121 (R u91 Z3041 91) 121),Z495⟩,⟨(R u79 Z771 79),(R u100 Z2050 100),Z3753,(R u79 Z771 79)⟩,⟨Z1040,(R u78 Z2374 78),Z4134,Z1040⟩,⟨Z1322,(R u60 Z2656 60),Z1322,Z1322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z1336,(R u100 Z2676 100),(R u65 Z64 65)⟩,⟨Z500,(R u100 Z1749 100),(R u121 Z3132 121),Z500⟩,⟨(R u79 Z776 79),(R u121 Z2100 121),Z3823,(R u79 Z776 79)⟩,⟨(R u85 Z1066 85),Z2409,Z4152,(R u85 Z1066 85)⟩⟩,⟨⟨Z141,(R u91 Z1422 91),(R u56 Z2815 56),Z141⟩,⟨(R u91 (R u79 Z550 79) 91),Z1809,Z3208,(R u91 (R u79 Z550 79) 91)⟩,⟨Z894,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3917,Z894⟩,⟨Z1129,Z2437,Z1129,Z1129⟩⟩,⟨⟨(R u78 Z288 78),(R u32 Z1504 32),(R u121 Z2930 121),(R u78 Z288 78)⟩,⟨Z612,(R u100 Z1870 100),Z3293,Z612⟩,⟨(R Z932 u81 81),Z2262,Z4026,(R Z932 u81 81)⟩,⟨Z1182,(R (R (R Z2563 u49 49) u58 58) u178 178),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z441 65),(R u32 Z1557 32),(R u121 Z2977 121),(R u65 Z441 65)⟩,⟨(R u78 Z719 78),(R u101 Z1997 101),Z3524,(R u78 Z719 78)⟩,⟨Z989,Z2361,(R u33 Z4101 33),Z989⟩,⟨(R u121 Z1268 121),Z2630,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1340,(R (R Z2695 u120 120) u124 124),(R u65 Z69 65)⟩,⟨(R u78 Z504 78),(R u100 Z1753 100),(R u121 Z3144 121),(R u78 Z504 78)⟩,⟨(R u32 Z796 32),Z2117,Z3868,(R u32 Z796 32)⟩,⟨(R u21 Z1080 21),Z2414,(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1449 21),Z2851,(R u100 Z174 100)⟩,⟨(R u79 Z556 79),(R u100 Z1853 100),Z3231,(R u79 Z556 79)⟩,⟨(R (R Z906 u2 2) u17 17),Z2218,Z3929,(R (R Z906 u2 2) u17 17)⟩,⟨(R u21 Z1140 21),Z2467,(R u21 Z1140 21),(R u21 Z1140 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u32 Z1515 32),(R u121 Z2934 121),(R u79 Z331 79)⟩,⟨Z616,(R u101 Z1934 101),Z3328,Z616⟩,⟨(R (R (R Z962 u3 3) u17 17) u27 27),(R u101 Z2304 101),Z4039,(R (R (R Z962 u3 3) u17 17) u27 27)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2586,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨Z459,(R u91 Z1592 91),(R u121 Z2981 121),Z459⟩,⟨(R u79 Z757 79),Z2011,Z3608,(R u79 Z757 79)⟩,⟨(R (R Z1014 u28 28) u148 148),Z2367,Z4117,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1288,Z2644,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u91 Z1384 91),(R (R Z2778 u38 38) u53 53),(R u65 Z116 65)⟩,⟨(R (R (R (R Z533 u3 3) u9 9) u15 15) u27 27),Z1758,(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R (R (R Z533 u3 3) u9 9) u15 15) u27 27)⟩,⟨(R u79 (R u78 Z807 78) 79),Z2164,Z3901,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1103 85),Z2420,(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u85 Z1481 85),(R u56 Z2862 56),(R u100 Z180 100)⟩,⟨Z566,(R u100 Z1858 100),Z3239,Z566⟩,⟨Z922,Z2222,Z3933,Z922⟩,⟨(R u85 Z1157 85),Z2484,(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨(R u79 Z344 79),Z1533,(R u121 Z2938 121),(R u79 Z344 79)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1941 101),Z3498,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u91 Z970 91),Z2325,Z4048,(R u91 Z970 91)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2591,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z489,(R u91 (R u79 Z1598 79) 91),(R u121 (R u91 Z3038 91) 121),Z489⟩,⟨(R u79 Z763 79),(R u100 Z2044 100),Z3746,(R u79 Z763 79)⟩,⟨Z1037,(R u78 Z2371 78),Z4126,Z1037⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u56 Z2648 56),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u91 Z1390 91),(R (R Z2802 u117 117) u120 120),(R u65 Z128 65)⟩,⟨(R u91 (R u79 Z544 79) 91),(R u100 Z1798 100),Z3204,(R u91 (R u79 Z544 79) 91)⟩,⟨(R u78 Z814 78),Z2168,Z3909,(R u78 Z814 78)⟩,⟨(R u85 Z1108 85),(R u79 Z2426 79),(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨(R u100 Z186 100),(R u85 Z1493 85),(R (R (R u56 Z2884 56) u64 64) u184 184),(R u100 Z186 100)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u100 Z1866 100),Z3260,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z926,(R u100 Z2254 100),(R u33 Z4020 33),Z926⟩,⟨(R u85 Z1168 85),(R u121 Z2516 121),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨Z401,(R u78 Z1545 78),(R u121 Z2942 121),Z401⟩,⟨(R u78 Z703 78),(R u101 Z1987 101),Z3517,(R u78 Z703 78)⟩,⟨(R u91 Z980 91),(R (R (R Z2353 u14 14) u38 38) u45 45),(R u33 Z4085 33),(R u91 Z980 91)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R (R (R Z2615 u35 35) u49 49) u59 59) u179 179),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u78 Z496 78),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z3105,(R u78 Z496 78)⟩,⟨(R u79 Z772 79),Z2052,Z3754,(R u79 Z772 79)⟩,⟨(R u21 Z1044 21),(R u78 Z2375 78),Z4139,(R u21 Z1044 21)⟩,⟨Z1325,(R u60 (R u56 Z2658 56) 60),Z1325,Z1325⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
