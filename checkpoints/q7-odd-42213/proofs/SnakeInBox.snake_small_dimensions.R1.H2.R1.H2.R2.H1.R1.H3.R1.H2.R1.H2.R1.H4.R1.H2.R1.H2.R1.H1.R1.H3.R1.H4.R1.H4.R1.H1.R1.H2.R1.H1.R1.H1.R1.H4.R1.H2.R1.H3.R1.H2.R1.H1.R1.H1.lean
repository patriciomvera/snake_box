import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98967321215016) (lf 57349) (lf 57349)) (lf 1925293) (lf 7583965263) (lf 140203907735759)) (node (node (lf 95117487743109) (lf 131956697071716) (lf 95117487743109) (lf 95117487743109)) (lf 132503030833321) (lf 135804250415255) (lf 8389566517)) (node (lf 17593662603272) (lf 4362575917) (lf 15101321435) (lf 9408965512754617893054)) (node (lf 55528357437477) (lf 963883583311200390) (lf 60480052543558) (lf 3277151))) (node (node (node (lf 1409359877) (lf 123157382692916) (lf 1409359877) (lf 1409359877)) (lf 11879686309) (lf 132506252353681) (lf 62129789829168)) (node (lf 7674638256168252850312) (lf 33538661720085) (lf 8255168603) (lf 8389615675)) (node (lf 2214764557) (lf 69823350956079) (lf 53332690051153) (lf 3350935)) (node (lf 125906229436549) (lf 1794253) (lf 132506789388457) (lf 3260783))) (node (node (node (lf 2617319431) (lf 17046683712) (lf 2617319431) (lf 2617319431)) (lf 7449468967) (lf 14295916691) (lf 958563)) (node (lf 3556941843) (lf 9002857885867424645268) (lf 68725987057749) (lf 563017031416119356)) (node (lf 10805764239) (lf 1630403) (lf 9445746397716005191888) (lf 3162411)) (node (lf 127004935774343) (lf 7315496973) (lf 68726792429645) (lf 123154966773776))) (node (node (node (lf 1140924423) (lf 139652204838996) (lf 1140924423) (lf 1140924423)) (lf 62126769446959) (lf 9003002018649834406036) (lf 2023651)) (node (lf 117110136283269) (lf 4501284810151336230938) (lf 1008927827197329612) (lf 2089087)) (node (lf 4362346513) (lf 125908377182341) (lf 522476937181675556) (lf 3342661)) (node (lf 101716705222821) (lf 7449731143) (lf 9298240007368015970476) (lf 14362001443)))) (node (node (node (node (lf 1106053) (lf 117659019165736) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 7583965261) (lf 140203773452463)) (node (node (lf 11745239183) (lf 131956831289446) (lf 11745239183) (lf 11745239183)) (lf 1080961229026328744) (lf 9076770979996205891734) (lf 16980549861)) (node (lf 2147647496) (lf 68723570810925) (lf 140202833862863) (lf 141304224686305)) (node (lf 55528894341157) (lf 4765294601) (lf 131407277777095) (lf 3162467))) (node (node (node (lf 2483200005) (lf 131953475846196) (lf 2483200005) (lf 2483200005)) (lf 12684992677) (lf 1080987069898670224) (lf 132507192107217)) (node (lf 1812111379) (lf 522446697188851732) (lf 14832853203) (lf 13946306041455445753914)) (node (lf 6241624097) (lf 17114325179) (lf 53332622934048) (lf 3277083)) (node (lf 8412526037914533249156) (lf 1925327) (lf 131957033566376) (lf 3252619))) (node (node (node (lf 4765048839) (lf 15302418532) (lf 4765048839) (lf 4765048839)) (lf 11879702695) (lf 51132995624981) (lf 1007699)) (node (lf 46732801122323) (lf 4161159206) (lf 8389402717) (lf 141304224768189)) (node (lf 12819030159) (lf 5704884293) (lf 9445746397715736690848) (lf 3309867)) (node (lf 1384489) (lf 15906513101) (lf 13429788193594314162220) (lf 131951059927056))) (node (node (node (lf 1140924421) (lf 15772336214) (lf 1140924421) (lf 1140924421)) (lf 62126769446957) (lf 1761367) (lf 2056403)) (node (lf 5838659603) (lf 12550824091) (lf 53332690034775) (lf 69827176546398)) (node (lf 15100813457) (lf 1630279) (lf 125909316706469) (lf 3293511)) (node (lf 128105521225897) (lf 4058707078566841466894) (lf 62129856897103) (lf 15301640227)))) (node (node (node (node (lf 1204359) (lf 15771959336) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 7583965201) (lf 9372026984762365821102)) (node (node (lf 1187857) (lf 16913358972) (lf 1187857) (lf 1187857)) (lf 3557187603) (lf 14564376788) (lf 16443547829)) (node (lf 12550627475) (lf 139100905971885) (lf 14967070935) (lf 3162371)) (node (lf 88255274414894044026257412) (lf 4698177544) (lf 9076870068535266394278) (lf 3178861))) (node (node (node (lf 13221568645) (lf 14227767360) (lf 13221568645) (lf 13221568645)) (lf 15906218125) (lf 6107603027) (lf 141303419314353)) (node (lf 10134659219) (lf 103915996995749) (lf 1810525) (lf 17114816731)) (node (lf 270233571573268492) (lf 35738356260897) (lf 141302345490641) (lf 3227941)) (node (lf 56628003282983) (lf 1679437) (lf 2056427) (lf 3342715))) (node (node (node (lf 11208351879) (lf 17047249022) (lf 11208351879) (lf 11208351879)) (lf 11745419407) (lf 522464291522641940) (lf 679987)) (node (lf 3556941829) (lf 1515700) (lf 8389369933) (lf 141304224522429)) (node (lf 999903581216882830) (lf 5704818693) (lf 1594330349893869602) (lf 3244337)) (node (lf 26940786647049) (lf 15906611405) (lf 132507057823917) (lf 11275624488))) (node (node (node (lf 2751602697) (lf 125359358771296) (lf 2751602697) (lf 2751602697)) (lf 62126769446929) (lf 51682885648454) (lf 1728691)) (node (lf 5838659603) (lf 4362575931) (lf 69825498701903) (lf 141304358985967)) (node (lf 417827) (lf 5839052807) (lf 9003074085041039229092) (lf 3244363)) (node (lf 8560118009301034123400) (lf 14966972615) (lf 69826438291535) (lf 1925155)))) (node (node (node (node (lf 1597587) (lf 12080119860) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 123709085573265) (lf 62129856946225)) (node (node (lf 6493974569610265067656) (lf 139654889193596) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12148170899) (lf 6376104027) (lf 16577781975)) (node (lf 2214813717) (lf 4362592315) (lf 17114587351) (lf 3252619)) (node (lf 99517145063557) (lf 745549) (lf 9076870067985174806694) (lf 3342701))) (node (node (node (lf 13221666949) (lf 15435874368) (lf 13221666949) (lf 13221666949)) (lf 4228259887) (lf 6107586579) (lf 9445818464107209818288)) (node (lf 12013756563) (lf 9002857885867424759972) (lf 68725718605909) (lf 68727731888189)) (node (lf 414364153214566412) (lf 35738289143840) (lf 123709890896033) (lf 3211559)) (node (lf 6912598055) (lf 5436448781) (lf 62129722662957) (lf 9664200720))) (node (node (node (lf 13356032135) (lf 126458065109076) (lf 13356032135) (lf 13356032135)) (lf 8781505959783715618958) (lf 119311307415701) (lf 2007267)) (node (lf 5704425477) (lf 4094124083) (lf 123709890928845) (lf 9445872513900345000124)) (node (lf 794657) (lf 55531042021381) (lf 59930162520133) (lf 3350935)) (node (lf 26391030824968) (lf 5436465223) (lf 139104127590605) (lf 1335360))) (node (node (node (lf 92918464454791) (lf 138553498501216) (lf 92918464454791) (lf 92918464454791)) (lf 97318524493969) (lf 122610110881991) (lf 958549)) (node (lf 2214780949) (lf 8389107771) (lf 12913288357932669026382) (lf 9445881521099734106302)) (node (lf 1466531) (lf 12027736550504854511622) (lf 9003074085041038983332) (lf 3178833)) (node (lf 483375) (lf 16040714383) (lf 13503584176538181550126) (lf 16912449571))))) (node (node (node (node (node (lf 155653) (lf 11274813480) (lf 155653) (lf 155653)) (lf 1433763) (lf 5436465169) (lf 140203907735727)) (node (node (lf 112161729912964) (lf 138553766936676) (lf 112161729912964) (lf 112161729912964)) (lf 132503030833297) (lf 9076798002144061571270) (lf 7852564565)) (node (lf 2147663892) (lf 68723839311917) (lf 123710025162959) (lf 141304359002353)) (node (lf 29139809902597) (lf 1035941177349128326) (lf 60480052543526) (lf 3293535))) (node (node (node (lf 2483101701) (lf 125356405981236) (lf 2483101701) (lf 2483101701)) (lf 12685025453) (lf 1080987069898670284) (lf 62129789599792)) (node (lf 7674638256168252833928) (lf 270245118056103956) (lf 6376087579) (lf 8523833435)) (node (lf 4093911061) (lf 8523341883) (lf 53332690051105) (lf 3244301)) (node (lf 6641602578041397330052) (lf 1925325) (lf 131957033582820) (lf 3285391))) (node (node (node (lf 4764803079) (lf 14228676692) (lf 4764803079) (lf 4764803079)) (lf 4228243471) (lf 14698602707) (lf 958547)) (node (lf 5704425491) (lf 4228276263) (lf 6510321749) (lf 563017031415988284)) (node (lf 12819112087) (lf 1728707) (lf 8302034753247350751392) (lf 3195179)) (node (lf 127005338427527) (lf 3984911095072614285324) (lf 68726792429613) (lf 125353990062096))) (node (node (node (lf 2751537159) (lf 123159664394326) (lf 2751537159) (lf 2751537159)) (lf 35737416605737) (lf 9002984002601856041108) (lf 2023635)) (node (lf 98966046916740) (lf 12819341499) (lf 1135030266232520908) (lf 69827243663455)) (node (lf 6509830161) (lf 954875284410613892) (lf 486444291670442020) (lf 3162439)) (node (lf 128104984289445) (lf 5302181903) (lf 9298226494919463764140) (lf 14362632278)))) (node (node (node (node (lf 1204357) (lf 123156577386536) (lf 1204357) (lf 1204357)) (lf 1925307) (lf 62128917192781) (lf 131407143362735)) (node (node (lf 13892722831) (lf 138553901154406) (lf 13892722831) (lf 13892722831)) (lf 1466419) (lf 9076798002144061472918) (lf 16980549845)) (node (lf 1269787) (lf 8389107765) (lf 15101321423) (lf 141304291885280)) (node (lf 55528894275589) (lf 5436399625) (lf 131407143526599) (lf 3195235))) (node (node (node (lf 4630683653) (lf 138550545711156) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 1080987069898653840) (lf 141303419363561)) (node (lf 5570207763) (lf 522450545680875540) (lf 16846135515) (lf 17114833147)) (node (lf 4093812749) (lf 17114325167) (lf 53332622835744) (lf 3293467)) (node (lf 1368103) (lf 1794243) (lf 1941739) (lf 3187075))) (node (node (node (lf 10134560903) (lf 15436636262) (lf 10134560903) (lf 10134560903)) (lf 12819243183) (lf 51132995510293) (lf 1007667)) (node (lf 172037) (lf 4161159190) (lf 68725718556749) (lf 141304224719037)) (node (lf 999887088542466190) (lf 6778626117) (lf 9445746396616225063072) (lf 3326251)) (node (lf 26940786663461) (lf 14832738501) (lf 13429788191944442740780) (lf 138548129792016))) (node (node (node (lf 2751537157) (lf 131955757547606) (lf 2751537157) (lf 2751537157)) (lf 35737416572945) (lf 52232641470535) (lf 2056371)) (node (lf 188423) (lf 16845856923) (lf 69825498701915) (lf 69827176546366)) (node (lf 1335331) (lf 5839118407) (lf 128108474179749) (lf 3342663)) (node (lf 6789194545579406164104) (lf 14027448519) (lf 62129856897071) (lf 15302156388)))) (node (node (node (node (lf 1335431) (lf 131952670539816) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 62128917192721) (lf 9372022478413690945710)) (node (node (lf 44533509529617) (lf 17047576702) (lf 44533509529617) (lf 44533509529617)) (lf 483379) (lf 15034163414) (lf 16443416757)) (node (lf 14698111123) (lf 103916332548268) (lf 17114587355) (lf 3187075)) (node (lf 99517413531813) (lf 5369282568) (lf 8781695141208057757862) (lf 3195245))) (node (node (node (lf 10000375941) (lf 14362001472) (lf 10000375941) (lf 10000375941)) (lf 8707709976289488437388) (lf 5704933395) (lf 9445818464107210014928)) (node (lf 10403094675) (lf 103916265447589) (lf 53332555817045) (lf 17114816699)) (node (lf 414348759649124364) (lf 35738356162593) (lf 123709890961617) (lf 3309861)) (node (lf 2751782919) (lf 5436448837) (lf 1941613) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 117661971955796) (lf 13355835527) (lf 13355835527)) (lf 16040452263) (lf 522468140014665748) (lf 549502932790951986)) (node (lf 5704425477) (lf 1515688) (lf 123709890978005) (lf 139104127525053)) (node (lf 1318945) (lf 6778560517) (lf 15504023779) (lf 3326257)) (node (lf 26391030841380) (lf 14832738445) (lf 139104396091597) (lf 12080021539))) (node (node (node (lf 139273) (lf 126458870415456) (lf 139273) (lf 139273)) (lf 91880723694654925561987088) (lf 51682885648406) (lf 9224480056518695862450)) (node (lf 5838659591) (lf 68723839311931) (lf 69825364451415) (lf 141304358985919)) (node (lf 811043) (lf 6912794631) (lf 8707908163813707907236) (lf 3260747)) (node (lf 8560118009301034107016) (lf 16040714439) (lf 69826438291503) (lf 1925283)))) (node (node (node (node (lf 873787397950718084) (lf 13087703092) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365933) (lf 132505178595473) (lf 62129856716849)) (node (lf 7674566190327676371080) (lf 12550824083) (lf 6241869907) (lf 2056315)) (node (lf 4093911067) (lf 69823350956091) (lf 17114587343) (lf 3260675)) (node (lf 125906229469349) (lf 181425459019852) (lf 132506789404901) (lf 3162479))) (node (node (node (lf 13221798021) (lf 1925184) (lf 13221798021) (lf 13221798021)) (lf 7449485359) (lf 12470404365078758055954) (lf 9445818464106941382832)) (node (lf 7748434236364146507923) (lf 9002857885867424759956) (lf 6241869909) (lf 68727329366077)) (node (lf 10805797015) (lf 35738289045536) (lf 141302345441489) (lf 3227943)) (node (lf 6912532487) (lf 6241755205) (lf 68727060930637) (lf 13087408144))) (node (node (node (lf 7305658333200028598407) (lf 15772319828) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1450033) (lf 121510330671253) (lf 2007251)) (node (lf 5704687637) (lf 8254890043) (lf 139103322218709) (lf 9445872513899808129212)) (node (lf 4362346513) (lf 11953940565911115702276) (lf 55531981545509) (lf 3178821)) (node (lf 92919941079177) (lf 6376005711) (lf 139104127590573) (lf 1597603))) (node (node (node (lf 92918464454789) (lf 139653010145376) (lf 92918464454789) (lf 92918464454789)) (lf 132503030849705) (lf 135804653084887) (lf 958517)) (node (lf 1543675913) (lf 35738221977645) (lf 12913288357382577635406) (lf 9445881521099733975230)) (node (lf 1859747) (lf 127008023109831) (lf 1892455) (lf 3293521)) (node (lf 1342104577880981538) (lf 8781650092566125265038) (lf 140203907735783) (lf 16912769148))))) (node (node (node (node (node (lf 155655) (lf 13087604776) (lf 155655) (lf 155655)) (lf 1532079) (lf 62128917192783) (lf 132507191861423)) (node (node (lf 1216014783430647814) (lf 139653278580836) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 132503030800529) (lf 8191327264458147414166) (lf 7852564533)) (node (lf 1476558856) (lf 8389140541) (lf 140202833862871) (lf 141304359002337)) (node (lf 55528894308389) (lf 1035945575395639430) (lf 56631426072614) (lf 3318163))) (node (node (node (lf 4630585349) (lf 126455917625396) (lf 4630585349) (lf 4630585349)) (lf 11879686285) (lf 1008921229322190992) (lf 62129655382064)) (node (lf 1204243) (lf 522450545680990244) (lf 4501428942933745877018) (lf 8523833403)) (node (lf 6241394709) (lf 8523341871) (lf 53332689952801) (lf 3326221)) (node (lf 8412526040113757855906) (lf 1695939) (lf 128108541542568) (lf 3309935))) (node (node (node (lf 2617434119) (lf 14362894422) (lf 2617434119) (lf 2617434119)) (lf 7449600047) (lf 14430134419) (lf 958515)) (node (lf 3556941843) (lf 3422871575) (lf 68725987057741) (lf 563017030879117372)) (node (lf 12819112079) (lf 1859779) (lf 9445746397716005191840) (lf 3244331)) (node (lf 783718705347707014) (lf 14027432133) (lf 13429788193594314358860) (lf 126453501706256))) (node (node (node (lf 73735) (lf 125358687682646) (lf 73735) (lf 73735)) (lf 62125695672361) (lf 9003002017000365523092) (lf 2023603)) (node (lf 1237015) (lf 12685107355) (lf 1135028616763703500) (lf 69827243532351)) (node (lf 6510092321) (lf 1026932878448541828) (lf 522473088689405988) (lf 3211591)) (node (lf 128105521160357) (lf 7449862223) (lf 1957999) (lf 15033172003)))) (node (node (node (node (lf 1335429) (lf 125355600674856) (lf 1335429) (lf 1335429)) (lf 1053944579064430754) (lf 7584096337) (lf 140203773255855)) (node (node (lf 13892968591) (lf 139653412798566) (lf 13892968591) (lf 13892968591)) (lf 434227) (lf 9076798001593970114710) (lf 16980549813)) (node (lf 6107389979) (lf 8389107757) (lf 17114603743) (lf 141304291786976)) (node (lf 88253503491431971867082756) (lf 5436383241) (lf 131407143297191) (lf 3309923))) (node (node (node (lf 4630814725) (lf 139650057355316) (lf 4630814725) (lf 4630814725)) (lf 12684992653) (lf 1728595) (lf 132507057660081)) (node (lf 5570224147) (lf 103916265447603) (lf 16846151899) (lf 16980599003)) (node (lf 6241296397) (lf 139650796044462) (lf 53332488618016) (lf 3326235)) (node (lf 3154452519) (lf 1925339) (lf 1958123) (lf 3219847))) (node (node (node (lf 11208302727) (lf 16107724912) (lf 11208302727) (lf 11208302727)) (lf 16040468655) (lf 522468140014780484) (lf 811091)) (node (lf 434197) (lf 3355754518) (lf 6241820749) (lf 141304224653533)) (node (lf 999903581619568790) (lf 5167947781) (lf 1859683) (lf 3178801)) (node (lf 22542605918217) (lf 15906480325) (lf 139104396091621) (lf 139647641436176))) (node (node (node (lf 73733) (lf 138552827412566) (lf 73733) (lf 73733)) (lf 62126769446953) (lf 52232641470487) (lf 1859795)) (node (lf 5838659591) (lf 1548349) (lf 53332690001999) (lf 69827176415294)) (node (lf 303139) (lf 6912860231) (lf 130307497435301) (lf 3162443)) (node (lf 8560118009301034123428) (lf 14966989007) (lf 69826572574799) (lf 15435874339)))) (node (node (node (node (lf 1597575) (lf 138549740404776) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 101553901350691461298487312) (lf 1974385)) (node (node (lf 2951623176328392572936) (lf 138554572243056) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 417811) (lf 15034163412) (lf 17114783975)) (node (lf 14698373275) (lf 138551150198956) (lf 140202699579599) (lf 3195139)) (node (lf 95119098552453) (lf 5369266184) (lf 9076843046387410583718) (lf 3244397))) (node (node (node (lf 13221601413) (lf 15033172032) (lf 13221601413) (lf 13221601413)) (lf 1433647) (lf 6107619411) (lf 9445818464107210014896)) (node (lf 12013707411) (lf 103915996881045) (lf 68725987057755) (lf 16846119099)) (node (lf 414364153214615564) (lf 35738221944865) (lf 141302345474265) (lf 3326245)) (node (lf 6912548903) (lf 6241787981) (lf 68727060930661) (lf 92368640737296))) (node (node (node (lf 11208417415) (lf 123159530176596) (lf 11208417415) (lf 11208417415)) (lf 16040583343) (lf 117112149942421) (lf 2023669)) (node (lf 5704687637) (lf 1531963) (lf 139103322218715) (lf 9445872513900345131228)) (node (lf 270353) (lf 55531042086981) (lf 8634112179769926238370) (lf 3244351)) (node (lf 22542538801160) (lf 15906480269) (lf 139104396091565) (lf 12080930868))) (node (node (node (lf 2751602697) (lf 15772418144) (lf 2751602697) (lf 2751602697)) (lf 91882494582086001678942224) (lf 47834259308566) (lf 1024117)) (node (lf 14429642899) (lf 4094124085) (lf 69825364418639) (lf 141304358953199)) (node (lf 1351843) (lf 56630687948871) (lf 9003056068993060733092) (lf 3293515)) (node (lf 483373) (lf 13893165199) (lf 13503521126143398363182) (lf 16107044899)))) (node (node (node (node (lf 1089541) (lf 116560312827956) (lf 1089541) (lf 1089541)) (lf 7315234829) (lf 132506252353741) (lf 62129722499121)) (node (lf 7674638247921714299016) (lf 837768498751226002) (lf 8255152219) (lf 8523849851)) (node (lf 6241394715) (lf 4362592303) (lf 9371954918371161194702) (lf 3293443)) (node (lf 125905424130181) (lf 1695949) (lf 128108608659625) (lf 3211631))) (node (node (node (lf 1105927) (lf 16107044928) (lf 1105927) (lf 1105927)) (lf 4228243495) (lf 14430150867) (lf 9445818463007429755056)) (node (lf 1220629) (lf 9002839869819446395028) (lf 8389369947) (lf 68726792364093)) (node (lf 10805797007) (lf 35738154827808) (lf 141302345441441) (lf 3309863)) (node (lf 88859811084653856798556166) (lf 7315497029) (lf 68727060930605) (lf 116557896908816))) (node (node (node (lf 1122313) (lf 131955623329876) (lf 1122313) (lf 1122313)) (lf 35737416622121) (lf 9003002018649834406084) (lf 2007219)) (node (lf 46732801122309) (lf 4228341787) (lf 139103322218701) (lf 9335178535360133824700)) (node (lf 6509830161) (lf 125908377247941) (lf 59930162274341) (lf 3227973)) (node (lf 101716705222823) (lf 7449747535) (lf 130307497500845) (lf 14227767331))) (node (node (node (lf 1155085) (lf 126459138850916) (lf 1155085) (lf 1155085)) (lf 132503030849681) (lf 135804250415303) (lf 8389566565)) (node (lf 2214780937) (lf 4362575925) (lf 123710025195735) (lf 9445881521099197104318)) (node (lf 1351717) (lf 118211393151111) (lf 56631493189671) (lf 3277139)) (node (lf 1433773) (lf 1712209) (lf 132507192058063) (lf 17046683683))))) (node (node (node (node (node (lf 1161947396767268868) (lf 116559507521576) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 1925295) (lf 6510223437) (lf 140203773452495)) (node (node (lf 9731956871) (lf 15772467302) (lf 9731956871) (lf 9731956871)) (lf 797232803100295312) (lf 9076798002144061571222) (lf 7852433461)) (node (lf 2147663880) (lf 4094074925) (lf 15101321431) (lf 141304358904033)) (node (lf 55528088969221) (lf 5436399685) (lf 60480052314150) (lf 3342687))) (node (node (node (lf 2483134469) (lf 15772057652) (lf 2483134469) (lf 2483134469)) (lf 15906250925) (lf 1080978823360118928) (lf 141303419363565)) (node (lf 1543675923) (lf 522450545680990228) (lf 14967087323) (lf 8255135803)) (node (lf 4093911053) (lf 11732696719620923932718) (lf 53332622934096) (lf 3211535)) (node (lf 8412490009117514285188) (lf 1794255) (lf 131957033582760) (lf 3342703))) (node (node (node (lf 4764917767) (lf 15033983072) (lf 4764917767) (lf 4764917767)) (lf 4058562945784431820814) (lf 1744981) (lf 1007715)) (node (lf 5704425491) (lf 4228177943) (lf 6510321741) (lf 563013732344234044)) (node (lf 14966595727) (lf 1613893) (lf 9445746397716005126304) (lf 3260715)) (node (lf 1035923583015338118) (lf 14832771277) (lf 13429734148748914294828) (lf 15771762704))) (node (node (node (lf 2751537159) (lf 126458199326806) (lf 2751537159) (lf 2751537159)) (lf 35737416605713) (lf 9003002018649834291348) (lf 2056419)) (node (lf 188435) (lf 12819325083) (lf 1826911) (lf 69826438225983)) (node (lf 53330676293649) (lf 1026937276495052932) (lf 522476937181429796) (lf 3227975)) (node (lf 128104447385737) (lf 7449731087) (lf 69826572574823) (lf 15033720928)))) (node (node (node (node (lf 1597573) (lf 126455112319016) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 6510223377) (lf 8855513644349823500462)) (node (node (lf 927837190414786694) (lf 16108052592) (lf 927837190414786694) (lf 927837190414786694)) (lf 3959857203) (lf 123709622509781) (lf 16443547861)) (node (lf 1270064576834265106) (lf 139100906021045) (lf 140202699612375) (lf 141304157569248)) (node (lf 88255274378863047984037892) (lf 5369282628) (lf 9076870068535266394310) (lf 3342691))) (node (node (node (lf 9463472261) (lf 1597504) (lf 9463472261) (lf 9463472261)) (lf 15906349229) (lf 5839167571) (lf 141303419314385)) (node (lf 3025491222364862709779) (lf 101716973740181) (lf 9224371956933029675162) (lf 16980598971)) (node (lf 6241624085) (lf 35738356260913) (lf 123710025212121) (lf 3178789)) (node (lf 25841275035655) (lf 1053962173398220994) (lf 1925347) (lf 3277179))) (node (node (node (lf 13355786375) (lf 16913031292) (lf 13355786375) (lf 13355786375)) (lf 12819226791) (lf 522468140014780436) (lf 811059)) (node (lf 696341) (lf 4161060886) (lf 8389369941) (lf 141304224653501)) (node (lf 999903581619536014) (lf 6778691653) (lf 6913040483) (lf 3211569)) (node (lf 26940786663433) (lf 13758931085) (lf 132507057823949) (lf 11274616867))) (node (node (node (lf 2751537157) (lf 139652339056726) (lf 2751537157) (lf 2751537157)) (lf 62125695639569) (lf 52232641372183) (lf 1859763)) (node (lf 712727) (lf 35738222026805) (lf 69825498701911) (lf 69826371108926)) (node (lf 319523) (lf 6912925767) (lf 9003074085041039229124) (lf 3195211)) (node (lf 8560081976655523119240) (lf 16040730831) (lf 69826572574767) (lf 15436374118)))) (node (node (node (node (lf 1335443) (lf 139649252048936) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 132506252353743) (lf 62129856946257)) (node (node (lf 2951695242168969035784) (lf 139654083887216) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 12550840499) (lf 1794139) (lf 17114783959)) (node (lf 119859250946194) (lf 1564735) (lf 14967038159) (lf 3227907)) (node (lf 125905692598437) (lf 647245) (lf 9076870068535266164902) (lf 3309933))) (node (node (node (lf 11074183301) (lf 15301640256) (lf 11074183301) (lf 11074183301)) (lf 3288719399) (lf 5839151123) (lf 8892402629997261095088)) (node (lf 12013723795) (lf 6936804533563976614036) (lf 6510321755) (lf 2072701)) (node (lf 414364152811913228) (lf 35738289143856) (lf 141302345474257) (lf 3162407)) (node (lf 56627600613383) (lf 7315529805) (lf 62129722662989) (lf 98965710602256))) (node (node (node (lf 13355901063) (lf 125358553464916) (lf 13355901063) (lf 13355901063)) (lf 16040452239) (lf 121510599237829) (lf 2056437)) (node (lf 3556941829) (lf 4228358203) (lf 139103053766869) (lf 9445872513900345131196)) (node (lf 532513) (lf 46734412128261) (lf 1876069) (lf 3277119)) (node (lf 26391030841352) (lf 1695823) (lf 132507057627309) (lf 524323))) (node (node (node (lf 335881) (lf 131956428636256) (lf 335881) (lf 335881)) (lf 91882494649641645491191824) (lf 51682885550102) (lf 958565)) (node (lf 14429642887) (lf 68723570860085) (lf 12913153249393756520526) (lf 9445881521099734106334)) (node (lf 1368227) (lf 56630687883271) (lf 9003074083391570215076) (lf 3342667)) (node (lf 385059) (lf 16040845519) (lf 13503584177088541343790) (lf 16107462768)))) (node (node (node (node (lf 872488965) (lf 117659824472116) (lf 872488965) (lf 872488965)) (lf 3984766962290204639244) (lf 123709085556881) (lf 62129789829200)) (node (lf 7674638256168252850316) (lf 1482805) (lf 6376087635) (lf 8389615707)) (node (lf 4093861909) (lf 8523358271) (lf 1843297) (lf 3326211)) (node (lf 125906229502117) (lf 1679555) (lf 132506789404841) (lf 3244399))) (node (node (node (lf 1543577607) (lf 16912449600) (lf 1543577607) (lf 1543577607)) (lf 3154436111) (lf 14698586323) (lf 1007733)) (node (lf 172051) (lf 9002857884217955877012) (lf 53332555767885) (lf 563017031416119388)) (node (lf 12819112091) (lf 1614019) (lf 141302345375905) (lf 3326247)) (node (lf 127005338443943) (lf 7315628109) (lf 62129722466349) (lf 117657408552976))) (node (node (node (lf 1140924423) (lf 138552693194836) (lf 1140924423) (lf 1140924423)) (lf 62125695688745) (lf 8117540287063797563540) (lf 2056439)) (node (lf 117110136283283) (lf 8254906427) (lf 139103053717709) (lf 9445872510601273245884)) (node (lf 6510092321) (lf 117111747289221) (lf 522476937181675588) (lf 3293509)) (node (lf 128104984289447) (lf 6375989319) (lf 8855504637150434525356) (lf 14228414548))) (node (node (node (lf 9887797121270329483268) (lf 15772450916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 97318390276241) (lf 119311441649815) (lf 8389566549)) (node (lf 2214764553) (lf 68723839311925) (lf 140202833862875) (lf 9445881518900173848766)) (node (lf 29140078370853) (lf 127008023044231) (lf 61029808136231) (lf 3211615)) (node (lf 1417379) (lf 6510223439) (lf 132507192058031) (lf 17046986878))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x40a44dc36f08e1 0x1974160489d81aa 0x1a7437642b7856e 0x197621784728583) (w 0x1afc44fc6490899 0x228e32486ec9143 0x1b6e36f86570db5 0x1a1c36fc0d5054d)) (q (w 0x145424148a5851a 0x193c16648a78d2e 0xdbc23b48a98b0a 0x15cc32c85789157) (w 0xc940d682c88ae7 0x1cbc3a2818f03f6 0x1c4438b87130e32 0x95c0474579800e))) (q (q (w 0x19943378590915b 0x22c60778102915f 0x177a459c5e70dd5 0xf3415f819b0326) (w 0x1bda22ac67108aa 0xd9245ac6630cd2 0x117423085cd0072 0x10fc34586ad0daa)) (q (w 0x22e632582ca916f 0x117a45dc65108e5 0xb2a22fc4670cb6 0x1aac36a4467851a) (w 0x10bc22748bd8d16 0x230634b8486917f 0x122a461c69d0d85 0xa9a242c4850cc6)))) (q (q (q (w 0x231617e848b819a 0x20a441585cd1045 0x232632f86d4918f 0x22f2465c54f0b01) (w 0x20f441b88cd8b9a 0x233e418883f1082 0x205c40a88cd1019 0x1dba466c8071026)) (q (w 0x1aac36c48d18f5a 0x2356195820c91a7 0x20b421e85191181 0x159246bc81f103a) (w 0x17342b748d98c9a 0x237634e86e891b7 0x121a46fc28d0551 0x192437448e18a0e))) (q (q (w 0x114a472c47111c7 0x239e26184538cf2 0x1b5a474c69d0dd5 0x21fc10648eb8d56) (w 0x23b60ba81930336 0x16a477c31f0dd9 0x1c1446948f18382 0x23d633282ba91e7)) (q (w 0x8447bc67b11bd 0x8fc16448f98046 0x16cc36e423f8486 0x191415142438962) (w 0x173436d42a38556 0x1a34345881c8557 0x7e00f81308c8b 0xe6c3a487850ee9))))) (q (q (q (q (w 0xf9c47248fb83f6 0xbb436c43e387c6 0x4c609981310962 0xf9e0fd87210e95) (w 0x15923a5c42f08a1 0x139c29548e58c9e 0x23fe2e986da91fb 0x1592480c31f0675)) (q (w 0x16cc36d49038a9e 0x1d2e33c874a920b 0x18ca483c6a30dd9 0x1ab425749098b9a) (w 0x243626e85409217 0x7ea487c65108a1 0x136c47947498e92 0x179c37749118d16))) (q (q (w 0x153c2f385809227 0x245e18f82c8922b 0x19ca48cc2710679 0xc2c152491b8d6a) (w 0x247e32882a6923b 0x24861cd88d10f39 0x192c47749238bea 0x13bc493c917124b)) (q (w 0x24ae35586f69253 0x1d14496c7a90e2d 0xc44106492f800e 0x24ce25884649263) (w 0x1dc2498c30f1261 0x24b61cd8007125a 0xa9249ac3050d85 0x191c2b04937851a)))) (q (q (q (w 0x24ee27784709273 0xb2249ec5d90ae1 0xb9c196493f851a 0x1c7a4a0c14f0296) (w 0xa6405d471f8e42 0x250e326855e8e43 0xd1c2b74945889a 0x252634e86be928f)) (q (w 0x11424a5c31f127d 0x1ab4339494d8c9a 0x130c06d844e929f 0x6142b249518d0e) (w 0x25561a7883692a7 0xeba4abc40d0a59 0x18ec31a83eb0bae 0x89c31949598682))) (q (q (w 0x9b419d495b8c76 0x18cc4ad85e292bb 0x2586359820c92bf 0x1b024b1c0ef08ed) (w 0x186436049658b7a 0x25a6072810692cf 0x14b24b5c34f0899 0x1c5c003496d87fa)) (q (w 0x19fc36147178e32 0xaa4328844e8e33 0x246e221891a92df 0x208a4b8c0770721) (w 0xbfc38c4973869e 0x25d61f387a68e33 0x40a4bbc5b30c6d 0xef435f497981ca)))))) (q (q (q (q (q (w 0x25f612d833a92f7 0x8324bfc0bd08a5 0x10341c94981837e 0x35446f498380ee) (w 0x24be49781fa91bf 0x26160be83470ae9 0x1c6417f864b054d 0x261e06a87198cfe)) (q (w 0x2626359829b0ce5 0x7ea4c5c40d071d 0x193c16447458e8a 0x113c32486be931b) (w 0x2646323855e931f 0x1b0a3b8c7710735 0x265622689938c92 0x265e20680771025))) (q (q (w 0xe3a4ccc4e70e01 0x174084499b869e 0x17762ee8570933b 0xaea4cfc90f0551) (w 0x35415449a18452 0x2e414e49a38d0e 0x269614582be8173 0x269e03b80730f69)) (q (w 0x1bb24d4c5db0ae1 0x12fc22649ab8c96 0x1c4c3888006935b 0x1c4e261844e8e23) (w 0x14a24d7c4c30a51 0x16c44b049b182b2 0x26ce289870092c3 0x3ac08349b58d62)))) (q (q (q (w 0x26e635586f8936f 0x9142fa831b12e9 0x4224bac6e90dda 0xa3416649bb80da) (w 0x2f42588460937b 0x270630d852a937f 0x270e23a86510599 0x1afa4e2c3610ae9)) (q (w 0x272633e89c78b6a 0x7524e5c0d10211 0x192c36149cd830a 0x30408149cf854e) (w 0x274e03b89cc93a3 0x275640484ef102d 0x8344ebc3290e01 0xa2c15e49d992c2))) (q (q (w 0x1a1c26188be93b7 0xc2c36f49dd81b6 0x2cc0a549df8d02 0x278e21e848693c3) (w 0xbae17582e90ce5 0x27962de83090d81 0x23461cd88d10efd 0x1acc4eb49e789f6)) (q (w 0x27a6135833c93af 0x27ae25881530a8d 0x15c24f6c64908a1 0x117a4f7c575079a) (w 0xfac2a149f1868e 0x27d62d9857093e7 0xcf24fbc43d08c5 0x27ee18289f982ae))))) (q (q (q (q (w 0xaa44fec64f0ac1 0x280603b81d693ff 0x280e23a864d0b01 0x1ba2502c0890141) (w 0x133c2274a078bce 0x282e304820c9413 0x1bea506c5030905 0xd1c2bb4a0f8a1a)) (q (w 0x255434184509423 0x153c2c14a13906e 0x285e26786c2942b 0x23ea50cc3f30c21) (w 0x161250dc5f10be6 0x16cc36b4a1d8c9a 0x28862838548943f 0x288e20b85030a91))) (q (q (w 0x1662512c5b50d81 0x16d42b34a2786d2 0x28ae20883949453 0x28b62a7836f0b09) (w 0x11d2517c6751185 0x123c4f14a31943a 0xdbc50e847093c7 0x19d433c885e943b)) (q (w 0x93c02a81c49467 0x28de2e686d6946b 0x11d251cc36f10d5 0x13c2ca4a3b86de) (w 0x28fe1b48392947b 0x2372504c6791411 0xd1c1ca4a418bce 0x1c7e38f80069487)))) (q (q (q (w 0x1652522c6950b21 0x291e2a9859b0d32 0xaf2524c0750729 0x141446049a19342) (w 0x29362f386209497 0x293e136826b0f91 0xe42528c54f0b09 0x22c1fd4a5386de)) (q (w 0x295e26d846094ab 0x258252cc5530b1d 0x296e37f86fb0c06 0x1bea52ec3051115) (w 0x192c34d82cb062e 0x275c46a8a5a94bf 0x15da46ac6950bf6 0x1bea530c6d50cce))) (q (q (w 0x298e4b0820d0652 0x1bf637e865f0dfd 0x22b237fc34f1105 0x5dc51a48ad87f2) (w 0xa760bc829c946b 0x183a309c5ad0c25 0xd041c1460f8b5a 0x15561a285548707)) (q (w 0xd8a1c0c3410701 0xcfc1b24363867e 0xd9e19f836686cb 0x71a0e2c1770389) (w 0xd041c241c782ee 0x18462d68610870b 0x17822efc5ab0bbd 0x16ac2f145e18b56))))))) (q (q (q (q (q (q (w 0x69e0ba81a68bc7 0x6a20d1c1750345 0x5d40d241a982ea 0x2e617480b8834b) (w 0x6f2174c5ad1431 0x5b40c641bd82de 0x63e0b6818e831b 0x237a0c8c16d0321)) (q (w 0x1a2449e48df8d0e 0x26a634489a8927b 0x254a4e2c68f1389 0x1a2453049538d0a) (w 0x256610089589433 0x115245bc3ab116d 0x13d41f144558b56 0x15e60b6857887c7))) (q (q (w 0x1a38ec71d000d 0x1c6c00347158e2a 0x1c6e3a081fa800f 0x7ea3a0c74303f5) (w 0x1db41cd41fb8e8e 0x1d1e3b7839a8e87 0xe6a3b6c7730735 0x1ddc1cd476f8eea)) (q (w 0x10ee3be843a8737 0x15423b9c78f0aa1 0x1e342a847758f16 0x15463c485508eef) (w 0x1aa23bec7af0d51 0x1eac39b46a98f62 0x1d8e3d587628e6f 0x1c6a3c4c7ab0f35)))) (q (q (q (w 0x1eac3a1471b8f56 0x15463d585508e87 0x1c523c5c7ad0f25 0x1eb43a047158f5a) (w 0x1d1e3d687468e83 0x1cc23bac7ad0ee9 0x1ea439d47318f52 0x1d763d4875c8e77)) (q (w 0x1e823b3c7a90ecd 0x1e8c003478d8f46 0x7ee3d181fa800f 0x1caa3b6c7a30ed9) (w 0x1e143af472b8f0a 0x1da63c287688ebf 0x1e0a3bdc7850ef5 0x1e1438e47838f0a))) (q (q (w 0x1dbe3c2876e8e3b 0x1cb239ac7590e69 0x1d6439f472d8eb2 0x1c963ac87248e7f) (w 0x6a3a9c7590ea5 0xd0c00d43a5874a 0xcfe19f801a8687 0x6a1a0c3410035)) (q (w 0xe7c00d4345868a 0xeae1d5801a873f 0x6a3acc8050035 0x210c00d47859092) (w 0x1e4e417801a8f1f 0x6a3cdc84f0035 0x213400d47a190a2 0x1ea6422801a8f47))))) (q (q (q (q (w 0x6a3d5c84b0035 0x206c00d47ad908e 0x6e3dd801a8f5f 0xeba00cc019075d) (w 0x3c1d747b18fb6 0x5600a83ae801f 0x15521d7c7f30f61 0x5e405c455582f6)) (q (w 0xd160bd83448173 0x1dda3b9c1730ee5 0x5cc2a8477782e6 0x1dd60b987748aa3) (w 0x1e123acc7d10eb1 0x1f7c3c747858fd6 0x1e4e3ec87928f1f 0x1e823cdc7fb0f35))) (q (q (w 0x1fdc3d147a18ffe 0x1ea63f187a88f47 0x1eb23d5c7ef0f55 0x1f543d747ad8fce) (w 0x6e3d9801a8f5f 0x11523d8c3a1116d 0x6144ff44558cb6 0x5400783428f77)) (q (w 0x1f6e22088b50c02 0xa92402c1850acd 0x24ba40dc18511ca 0x60c417c291051e) (w 0x206a421c2a3054e 0xbf419e481b8d0a 0x211e3408a24908b 0x18ca424c67d1449)))) (q (q (q (w 0x52425c5cf083a 0x1b62426c4ff0a12 0x21462ef884f845e 0x215a45bc28d054d) (w 0x23ea472c6790cee 0x15842b28215077a 0x29861b78824944b 0x11dc21b83710e2d)) (q (w 0x179c4124a6588e6 0x9c419d4a679052 0x214642886d494d3 0x29ae33a86771105) (w 0x1424536c4170a81 0x19dc33d882294df 0x11741e6885094e3 0x136c34588bd0d56))) (q (q (w 0x61434282a494e7 0x29de1a3846494eb 0x211e423864b14e9 0x1afa53cc16512ad) (w 0x29ee33e85610c8e 0x29f621984311259 0xe5253fc0cf08a5 0x33c0844a81881a)) (q (w 0xc74073892e9507 0x2a1e205852c950b 0x29f2544c22b0bbd 0xf445444a8b80c6) (w 0x199436b86d90572 0x139c2464a898cbe 0x2a3e48782a6951b 0x2a460d881b7125d)))))) (q (q (q (q (q (w 0x1882549c6ab0df5 0x26e42d98a958bca 0x2a2418f886111d6 0xcec19e831705da) (w 0x1854346816504da 0xdc11581a69513 0x1b6433582b90576 0x2a244184a978db6)) (q (w 0x1ac0318a849513 0x2a163ee81090206 0x32c0ec80630e2d 0x2f415b817d017e) (w 0x18842dc8a850e8a 0xc7428c87010bca 0xb5c34b86ab05da 0xcec386833d062e))) (q (q (w 0x185428f816504da 0x39c38b4a858fba 0x2a6e03b81089533 0x2a2442b8a851061) (w 0x2a260da8582950b 0x241a54ec54f0bce 0x102c1cd490789d6 0x1a8c2524a9f880a)) (q (w 0x2a8e14a80ae9543 0x422552c5b70c3d 0x6d450a4aa78196 0x14b412186249553) (w 0x2ab60e482d29557 0x2aaa542c853150a 0xb1c0eb4aaf881a 0x39c4964ab1820e)))) (q (q (q (w 0x61c149892e9567 0xcf255ac1d50592 0x2ae60ac8ab784da 0x2aee0b7816d03a5) (w 0x2af622280f50175 0x424227806b1515 0x102c545c4c3019e 0x130c2964abf880a)) (q (w 0x2b0e06781029583 0x172a562c0f90595 0x1c7a563c76f0f2e 0x34c0618ac981d6) (w 0x40a565c109020e 0x1c7a566c0e70186 0x2b2c567c06b00c6 0x39c1654acb959a))) (q (q (w 0x6b41f3871f0526 0x75c0c381810366 0xa541654ad183b2 0x2b4256ac0e715a7) (w 0x87a567cad5159e 0x12cc226421f8302 0x2ac603b8ab095a3 0x2a4a56bc4eb0a51)) (q (w 0x2a4a56cc6970a32 0x19441654adb8d2e 0x2b7e28c870095bb 0x2a1a570c6af0db1) (w 0x12dc56b4a87897e 0x2b8e1e7808295af 0x7640d9806b0e3d 0x2b3c563821903a6))))) (q (q (q (q (w 0x12dc26383e50736 0x1894311852d0a56 0x1adc5588ad5081a 0xd92567c1591576) (w 0x2fc0814ae58076 0x2b92574c0e715cf 0x6d42c24ae5879a 0x2bb603b81d895d7)) (q (w 0xf4436c4aef82fa 0x2bce070846095e3 0x14b257ac0bf0e39 0x2a1c2618a8b080a) (w 0x5400c87929517 0x15743124af7801e 0x1dc206839503b2 0x2bee3418a8a95f3))) (q (q (w 0xe5257ec64b0591 0xb3257fc077069e 0x543d04b018366 0x187a581c893001e) (w 0x15844424b058b66 0x5cc2b087e8960f 0xf9430f4b0982da 0x18745848abe9617)) (q (w 0x23945428acf1582 0x3ac54c4a8582b2 0x2b0603b81069533 0x14b41a380bd1265) (w 0x1dc20683950212 0x20cc346843d1267 0x5645428acf04da 0x41c0658ac8950b)))) (q (q (q (w 0x41a564c10915d2 0x16d42af4acf839e 0x2c3e260852c961b 0x217c42b869d1091) (w 0xb6c1f38a9e9623 0x1b1c35f852d0d3e 0x16d42608a7a9627 0x2c560b687e90ff2)) (q (w 0x2a2a55fcabf0a59 0x2a7a545cb1514d6 0x14b430e86bf0d3e 0x2a2e0ac8a8a962b) (w 0x16d40ac84c91625 0x2a2c42f88570fba 0x2a14132825f14d6 0xc9c0fd87569517))) (q (q (w 0x2bec4414b1785ae 0x130455f4afb9576 0x2a14535815915f6 0x215a55fca8b1576) (w 0x2a2e5458abf15f2 0x24ca55fc0bd08c1 0x24ce21e869302b2 0x28bc361869f13cd)) (q (w 0x2c4c30e852c95f7 0x2a2a589c1590992 0xa4c32949339266 0x2c6635086c29517) (w 0x1a5c3804b1b85f2 0x97c1328b12963b 0x21944368af90fc2 0x24ce5428a6b1266)))))))) (q (q (q (q (q (q (q (w 0x1baa542c1ad03ad 0x18e257cc2390476 0x422589c6eb0bca 0xb4c15b4b1f817a) (w 0x41c02281d49643 0x1c45414b2380c6 0x17243c5874e964b 0x1e2e10a83b704ee)) (q (w 0x2c9e3a187910b91 0x25aa594c215076e 0xf6c5948b2b8862 0x2512596c52d0a52) (w 0x56433b8b2d069e 0x8545934b2d9266 0x8dc57e8af8965f 0x1241bc4afd8472))) (q (q (w 0x84451281d50a9e 0x1d9457e827703ea 0xf7c27587470e9e 0x9dc38d874c944b) (w 0x2cce01585669663 0xb223bcc7430ef1 0x72c1644b358646 0x2cde2af85670c9e)) (q (w 0x2cd259cc2150b91 0x1c0c4954b358526 0x41c0e782cc9677 0x2cfe0158108967b) (w 0x289438f835312e1 0x41c05380eb0736 0xf6c33b80770212 0x5f44d24a2589d6)))) (q (q (q (w 0x24b24d2c5610ca6 0x289418f8b3706a6 0x2ca405380eb1612 0x1dc2038109020e) (w 0x13ac1ed86771266 0x28963818ada925b 0x5dc2d682531261 0x2d0e3eb8ac89683)) (q (w 0x156438881710ca5 0x2aa41bc897106a6 0x1e245a1825d0bee 0x1e6424f84a10ec6) (w 0x8542e48b270f22 0x3ac08480a707b6 0x20e22acc077020e 0x17942fd87639552))) (q (q (w 0x210438186971256 0xbc43a44b43907a 0xb1c1a983390e3a 0x2d1605381d50ace) (w 0x1c745a3c3190e91 0x2d140e58187156a 0x2c245a1825d04c6 0x41c05380eb0ab2)) (q (w 0x24b403b84070212 0x139c33b8933081e 0x15660ac852d0a52 0x2b22496c5f50dd5) (w 0x2cdc1d9839b00ee 0x13ac594883f063e 0x2ad63fc83db0cee 0xb82564c64f0b09))))) (q (q (q (q (w 0x1d2418c829305e2 0x12844b883530e3a 0x12344f383690946 0x41c05380e501d6) (w 0x98c03b84070212 0x226434b883f04ba 0x1fe442f843d156a 0x14a427383db0ab2)) (q (w 0x24cc59681590a5a 0x9dc3a9839a8ab3 0x1afc57c82130b82 0x1a7451784eb09e2) (w 0x8dc1674ab58cee 0xb643294b2d8472 0x2d160c381d4966f 0x179431c87f511f5))) (q (q (w 0xcbc179870b0dd6 0x2be437086b704b6 0x7525a4c2130d3a 0x2ad25a5c16f02da) (w 0x16cc2e08b49081e 0x1a7451784eb0d7e 0xff433b89330a3e 0x1b1a55ac52d07b6)) (q (w 0x2d362e18b498426 0x2d3e2e083551289 0x279a5a5c0771695 0xbcc58c4b2b9656) (w 0x2d3458d8b309633 0xde44b84b518cee 0x3ac554871f0ed6 0x75407381870aba)))) (q (q (q (w 0x1a7c35f8077020e 0x14b41ed867713ce 0xecc4c886be96a7 0x8dc5a94b558b82) (w 0x14b45aa8b510476 0x2d465a5867702b2 0x23ec49ac69f1269 0x2c642968b5507b6)) (q (w 0x9745a58b538cee 0x19dc0ac8b4d16a2 0x5642968ab5081e 0x21022acc5591266) (w 0x15644d84b4d8a32 0x2d4602385848ab3 0x2d5e11d82371429 0x20fa5acc5fb1115))) (q (q (w 0x34c0844b439686 0x153c2b04b5b80d6 0x29f25afc67716bb 0xd56227845306aa) (w 0x2d861ef83e50b01 0x2d4259fc06b167d 0x1c5c3a84b51808a 0x2d9632782ca96c7)) (q (w 0x744327878b0ac1 0x2d9e0838b3d165a 0x2c225b4c5191131 0xb220fbc1f70f16) (w 0x17ec31d4b6b862e 0x2dbe2a7855e96db 0x2cca5b8c07703a9 0x24c415f4b33830e)))))) (q (q (q (q (q (w 0xffc3b84b738d1a 0x2dde1df8b2696eb 0x2de61dd83bf0acd 0x2dee3b880bf0e2d) (w 0x1c5204ac12d0129 0x41c3a780eb01ce 0x8440e8818704ee 0x2acc59e412d82da)) (q (w 0x15842b3864f167e 0x2c8c5bc8b2f1612 0x1c9c042809484ef 0x42407580e70e2a) (w 0x7440c3812d020e 0x1264278827702da 0x17d2042c5230a42 0x1c5c374879f07ba))) (q (q (w 0x2c8c0738647167e 0x2d9c5af85610ace 0x19dc3c581f7025a 0x564295840f15fa) (w 0x19dc4998afd010a 0x19ac36c40858ab2 0xefc5974095857e 0x7de0238392825b)) (q (w 0x1d1c18d879d1259 0x15845af864711f6 0x276a13bc67716f2 0x42448b80bd05a6) (w 0x9dc0be81d10396 0x1264278812d1612 0x156433b89330392 0x214131825d02ca)))) (q (q (q (w 0xf9c3cc47278d1a 0xffc47d478b9672 0xbb419c831b096e 0x74408480bd1642) (w 0x9740e4817d02da 0x59429583b504c6 0x4b418d8906925b 0x191c4ba49db8f16)) (q (w 0x19dc4ed856116be 0x191c3c5856093b7 0xf7437786e90636 0x1e2e1da867713b6) (w 0x1c9c295892d1696 0x9740b285591266 0x2dea393c08504c6 0xeec1ca41f783ee))) (q (q (w 0x61c083810903ee 0x13c4096827703a2 0x9740b285210932 0x1bb2096c7f904c6) (w 0x9de18d81f78d4a 0x4b4295892d0f15 0x156449987270ff2 0x214131825d02ca)) (q (w 0x2104381883c810b 0x1c9e24c89e6825b 0x157a096c12d107d 0x131c1cd478b877e) (w 0x39c075871f096e 0x1a3404a492d820e 0x276e5a68b42812b 0x276a559c69310bd))))) (q (q (q (q (w 0x2d424edc933010a 0x10f42324b2f8a9e 0x2d9e17683389687 0xbb419c83190e89) (w 0x3ac05e8717056e 0x61c083810901ce 0x98c12e817d03a2 0x2de6178833883a3)) (q (w 0x1c743a48b7d8632 0x2a9a5bfc26304ba 0x39c5bf8aa780d6 0xb4c0e88b231582) (w 0x7464ed81650392 0x1c0c35585b30da9 0x1ff43fa8b090d1a 0x24cc04281d10ff2))) (q (q (w 0x2162ac84b10cee 0x1ba20e8c0770725 0x276e278852b07ba 0x2c262e182130d81) (w 0x1b025bfc31b0671 0xffc1c94b819322 0x2e1601d833e9707 0xe525c3c6bd0acd)) (q (w 0x24e45844b89881e 0x132404249398b86 0x2d1c19c40858ab2 0x424065812f0e3a) (w 0x2b0407380eb00ee 0x20dc3f4825d04c6 0x2d1e03189b68ab3 0x156604281590ab1)))) (q (q (q (w 0x101c1c88b3f06b5 0x10f4246836900ee 0xa40ea4b3f90ae 0x21f408481b51717) (w 0x2cfc38e869900d6 0x2d1c3f480e501ce 0xa54035871c967f 0x1d8459f8b3d020e)) (q (w 0x2d1c3f483e70e92 0x98c12e816516fa 0x1cc40c88b22967b 0x2c8e3a487450e3a) (w 0x194c375843109f5 0xb6c0da87730bea 0xc6414983390592 0x2b2c59187870f4e))) (q (q (w 0x2cf433c8b5b159a 0x14a429684e707b6 0xa7c0b2825d04c6 0x101c1cd47738fd2) (w 0x6400a87849597 0x171c35f4acd801e 0x2cf610a8b489647 0x2142ac8773106d)) (q (w 0x17ec38740859266 0x2d0a2acc6fb0e02 0x1ac0ec4773868e 0x7341664b3f830e) (w 0x2df6558833a9693 0x1a345594b8d810a 0x2e3e070879a9567 0x4241ca80bd0ee5))))))) (q (q (q (q (q (q (w 0x1c5c3b8807707fe 0x2ba45598b471062 0x2cfc26484b7098e 0x2e3425880851576) (w 0x2e12574c1590986 0x139c2424b8582ea 0x128c03f8134971b 0x1c5c38f839b0e46)) (q (w 0x60420383ff081e 0x14b42948045014e 0x42459f81d903ae 0x2bda251c077020e) (w 0xc1419e47239076 0xecc1db894495ef 0x2e361b48b8c9723 0x41c1c8852901ca))) (q (q (w 0x147c03b834f092a 0x1c025c9c44715d2 0x1e7c2fa4b958d36 0x2e6635286ea972f) (w 0x2aec58d81ad0e91 0x127c4d24b9b83ae 0xe6c3a282ed05b6 0x14a41ed86770946)) (q (w 0x60405e852d080e 0x29c38b871f03b2 0x75c08380450212 0x156c55d8b3f00ee) (w 0x6d40d6837912e2 0x2e6c2e487150eca 0x19dc29483db0e3a 0x42405387110f22)))) (q (q (q (w 0x2aec0eb8107008a 0x6042968407167e 0x2e6c559807703b2 0x11405381810e3a) (w 0x41c08481d903ae 0x24cc55d8b3f00ee 0x128e5748677010a 0x23aa2adc6011255)) (q (w 0x269634683110baa 0x27a251cb930945 0xfea574c08b0836 0x22c20d85fd06f6) (w 0x5642514b938a2e 0x2e6e0b28af68947 0x234e346870311a5 0xbb44698b9b1105))) (q (q (w 0x220a5cec165067a 0x14a42738b9b144a 0x24cc4408b9d0962 0x2140b2833b062e) (w 0x22125cdc4a3106e 0x59419d8b9b063e 0x2162518085106e 0x128e1d983b71141)) (q (w 0x2e6e3b787970b8d 0x14a25cec7a70be9 0xedc47d4b9f8982 0x6ac5a287149743) (w 0x17ec1bc85990eca 0x1b0a5a2c3690af6 0x2ce425b8ba38d3e 0xbb43cc839b067a))))) (q (q (q (q (w 0x5f40c38b210e3e 0x219c2a7855f0aca 0x11c1ec8407168a 0x198c3368391072a) (w 0x1a4c22f8461068e 0x19dc3f0886b0392 0x2d1605380bd1066 0x11c53e892d0899)) (q (w 0xd3c1ff84070722 0x41c33b8b5b15fe 0x2b5c1cd492d80ee 0x2ca25d2c0a70e3e) (w 0x25d42908ab509d6 0x159413186470a9e 0x2e940c38b3f1666 0xe5402383d9080e))) (q (q (w 0x2d141a3886f0722 0x2f4496885308be 0x124c03b81070212 0x19dc3f089330a3e) (w 0x2ad604288651066 0x14a412e826316a5 0xbcc5bf4b2995ee 0x9741318748968b)) (q (w 0x2dfe190833a96a7 0x2ca641987e11651 0x3c1b4860114a9 0x118c1a383650722) (w 0x124c03b8109017a 0xff427388690a3e 0x1c0c3ed840f0f7e 0x2ca443684df09ae)))) (q (q (q (w 0x21a4499886b0d26 0x14a4273852d0fc6 0x2144328ab50962 0x295638189a48fb7) (w 0x1f843ed892d10a5 0x17d23edc08510ca 0x1e9418d8b99165e 0x23ec05380cb0e2e)) (q (w 0x41c08487710ede 0x98c12e8077080e 0x13ac29683db0fc2 0x2df441984b10a52) (w 0x2ad43ed886f1066 0x21604288651266 0x6400780150f51 0x56404247db90d2))) (q (q (w 0x24b63338700810b 0x23ea499c43d0919 0x10c42264ab584ee 0x249649282ca9653) (w 0x16125bec3530721 0x6d42a78aa907c2 0x28c0a0809c974b 0x2e9e1b484848283)) (q (w 0xf2c1b24ba981ca 0x37c5d5c46108c6 0xe9c2714bad8016 0x2ec635786d6975f) (w 0x298a5d9c3db0a51 0x269456d892b04aa 0x24c42ea86d6934b 0xd1c1c84bb5841a)))))) (q (q (q (q (q (w 0x2ee600a8b84976f 0xd925ddc4c90a51 0x118c1e58bbd801e 0x199c2c74bbf88c2) (w 0xcac52d4bc18dee 0x13c4275876e9787 0x13c42758770978b 0x13ee24c84fa978f)) (q (w 0x2c0a568c43115a1 0x2182581c8930032 0x145c3914bc98a32 0x16d43124bcb8a22) (w 0x2f3e207852a979b 0x2f460bc81750571 0x3945e9c3690919 0x13042da894497ab))) (q (q (w 0x543d14bd78d06 0xd025ecc88f0032 0x1a7c35f4bdb81be 0x2f7e181833c97bb) (w 0x24925f0c5170905 0x94c0e24925863e 0x15525f1c5950b1e 0x95430745558b5e)) (q (w 0x287a5f2cadb1256 0x11141a14a1f85da 0x257e300895e888b 0x2f9e2e984df1179) (w 0x2fa6301832b0df1 0xafa5f5c0870131 0x1cc5c44bed88b6 0xe3c1ef852a9713)))) (q (q (q (w 0x2fc61828afa97df 0xd4c5f9c7350319 0x1a7c10b855f0736 0x1afc53d86c70c8e) (w 0xffc5f74bf58cfa 0x2fde032810697df 0x28225fcc3db13cd 0xf6c5f84bfb819e)) (q (w 0x2ff6596833a97e3 0x14b41ed8a5d15f5 0x5c41664a5d8a52 0x2fc42964bff82de) (w 0x19f45f8cb550a52 0x21c0a84c018a5a 0x40c3c9811701ca 0x1bcc05e80e101be))) (q (q (w 0xbb41458673057e 0x127c57d865313ae 0x153c5fc84970d3e 0x103c60088390f72) (w 0xf6c21e86970dc2 0x19f45aa852909ce 0xe2c08346f38a5a 0x147c379870a9807)) (q (w 0x2d5c19d46f38aaa 0x17042af4b57863a 0x20c2602c67d0696 0xf6c5aa8c011656) (w 0x1b8433e852d0a52 0xa4398818c9803 0x7943798c00980f 0x1c2c387862b0b3e))))) (q (q (q (q (w 0x2762379c2d30a3e 0xa1413d87c70f66 0x29723d9c6370502 0x14a427387b30bf6) (w 0x276634b852d07fa 0x194c2c082c51805 0x17944ec8a150a9e 0x16cc34f849f0f66)) (q (w 0x21414f8bf513ce 0x2d541fe86970dc2 0x14a41ed84e70cfa 0x194a3d9c52d081e) (w 0xa2c5fc869f093e 0x155441c86730a9e 0x18dc21e85fb0de2 0x2fd414288310b66))) (q (q (w 0x103c3d987b91656 0x1a5c3708085053e 0xf6c33e8b5507fa 0x8323d9c52d0a52) (w 0x18dc4eb828104f6 0x1c2c3d9870e93b3 0x1bce37982d30a3e 0x279a3d9c73b0379)) (q (w 0x14a420383ff126a 0x1bcc41b8a6b0a5a 0x1bce28f870b0dc2 0x2d8249ac3cd06c9) (w 0x2d842954a5d8a9e 0x27662fd89d89657 0x2d3a379c4c90de5 0x2ecc2964b4f8cfa)))) (q (q (q (w 0x300602e81ee9767 0x300e18e81b90591 0x2a64604c1bb0599 0x302e3a487450e3a) (w 0x30361ee83d90b01 0x167c4ec4b2b9656 0x303e1b4838e93b3 0x422379c1590de5)) (q (w 0x2f40be8565071a 0x304614582bb0572 0x27a609c79d0bed 0x18da60ac0a1005e) (w 0xcf260bc59f0bf6 0x2fc4296426784ce 0x1a7c5d04bf194d6 0x1b1c2968b3d0472))) (q (q (w 0xcf419c8b190d86 0x2fc43f483051766 0x120a5d0c4c914d6 0x8640c64bf18a1e) (w 0x194c1768c109833 0x2fe434f849f15f6 0x16cc60b88390a9e 0xffc3dc8bf5050a)) (q (w 0x14a41fe8407081e 0x1b8414f84c90a5a 0x29ac41b80851006 0x147c385870f1742) (w 0x114a379c1590de6 0x160a57dc35901a6 0xbfc3604ba18bca 0x16241f9838297eb))))))))) (q (q (q (q (q (q (q (q (w 0x30460b18bce97f3 0x27c050802f0105 0x306e0af89ae805f 0x20a60ec31f0671) (w 0x284112803307a6 0x1c2436a40338136 0xf4e2e686d4844b 0x2e0260fc5b51701)) (q (w 0xd3c2da8b818cfa 0x308e1a783909843 0x28f2612c5b30ae5 0xbfc60f4a3d809a) (w 0x16cc2af4c1f8d0a 0x30a6206852a984f 0x1602615c4130a59 0x2852616c5e906da))) (q (q (w 0xdbc1c74c2f8372 0xaf44d081a69863 0x30d621f84649867 0x15c261bc4c90a4d) (w 0x25aa61cc5d1033e 0x154c2b8496b8d06 0x30f621e84889877 0x1ba253fc34f14fd)) (q (w 0x8645934c3f8bda 0xdac1f183e89883 0x19f458643e38bda 0x2c36398877087d3) (w 0xd3c2b24c43831a 0x311e08b8150988b 0x1b6a515c0731455 0x133c53f4c4989b6)))) (q (q (q (w 0x31364a184509897 0x14a2627c34f08a5 0x314e25a8c5189d2 0x2cf61818b3d0679) (w 0x315624c849f089d 0x315e0b781710591 0x118262cc0ef08e9 0x2a0a62dc45d0072)) (q (w 0x5640814a8382b2 0x317e0ac852c98bb 0x564630c0cd0205 0x31960b2810298c7) (w 0x1baa473c0cf11cd 0xa34329496792ce 0x31a60af852898cf 0x1182635c6030df9))) (q (q (w 0xa9a636c4870caa 0x5a42a14c6f85fa 0x31ce210854698e3 0x17ec37b4c758e12) (w 0x57c19c4c778d2a 0x31ee182833898f3 0x27ca63ec2db1515 0x1a544ec49f38a06)) (q (w 0x180428486fc93b3 0x31be06d8c6e98ff 0x1192640c679051a 0x143437e4c838ada) (w 0x321e28d86fc990b 0xc2c1534c898c02 0xa342454c8b819a 0x2312646c3050cea))))) (q (q (q (q (w 0x1a2c52b48c5851a 0x231633d88c4991f 0x324625885d30da9 0x118a649c6ab17d1) (w 0x23ba64ac4610796 0x5a42a44c978d3a 0x120c02b84869933 0x32761e685de9937)) (q (w 0x229264fc37d0909 0xa140f74ca185fe 0x3dc2464ca380ba 0x329e2e68570994b) (w 0x1502654c0550911 0x174c1b24cab89ce 0x1cc0834cad8b9a 0x32c60778106995f))) (q (q (w 0x32ce1468681054d 0x123265ac1ab059d 0x12c44d8437d86fa 0xaec0f282be996f) (w 0x32ee0ad833a9973 0x2bda1e9c68907a5 0xce257bc15b04e2 0x32fe1828cbd82ae)) (q (w 0x179c4744cc1863e 0x331628685469987 0x2ec2663c5050a81 0x92c31c4bb18b9a) (w 0x332e2a985749993 0x28da485c4fd1215 0xc7c19b4a378d12 0xfb41f786fc999b)))) (q (q (q (w 0x25961818964999f 0xb2a668c19103b1 0x33561468cd3863e 0x188a64cc50d1931) (w 0x178266bc2710822 0x110c64d4cd9845e 0x3376136862299b7 0x122a66fc2ff0549)) (q (w 0x3386146848b8cf6 0x2692649c7031925 0x5f42b949a58e06 0x3396302863499c7) (w 0x18ea673c15f1089 0xe0c2414ce98c02 0x33b6667863899d7 0x121a677c1c50b21))) (q (q (w 0xbf43634cf18886 0x33d617e833899e7 0x9b467bc2fd066d 0x33ee18b833699f3) (w 0xaaa46dc68911b5 0x1c0c36a4cfd8e12 0x33fe34486ab0b9a 0x1172680c2410bed)) (q (w 0x22f2681c4db0d16 0x206a682c4db0e0a 0x12c436e4d0785fe 0x342e28286f69a13) (w 0xce22adc5090ab5 0x105c4af4d0d85fe 0xb324afc707073a 0x643c74d0f9176)))))) (q (q (q (q (q (w 0x344642d8015001e 0x1214243837f0889 0x21c47844458d32 0x29c49748f186fe) (w 0xb2460182cd0632 0x345621784749a27 0xe0268bc6950b1d 0x34662c885930d32)) (q (w 0x346e1df84990735 0x34762fd86950b2d 0x347e191832511f5 0x2652690c03b0345) (w 0x37c3904d238982 0x2c44f047218882 0x1354221890a93c3 0x349617381169217))) (q (q (w 0x198c693c705141d 0x22ec1654d298cd2 0x832695c0ef1177 0x1b6436a822f05c6) (w 0x223c0078bd89a5b 0x20be41782a697b3 0x2fc634b844317e1 0x1b0a0a5cd250295)) (q (w 0x9fc0f74d258612 0x183a0cac07b032a 0x11d21fcc25707f2 0x34be07982cd0092) (w 0x2eea5a5cb4b0f9d 0x11a40424bbb82be 0x2aee1368aba9a63 0x31160b9816d1889)))) (q (q (q (w 0x29ea699c1570205 0x139c2394d358b6a 0x22fe33c88be9a6f 0x245a471c8e308e5) (w 0x1ff269cc17102de 0x14145494d3b922e 0x315c3fe83170d2e 0x34f60b8816f122e)) (q (w 0xaf269fc5830fd9 0x34ec3eb4d418ce2 0x5c40b787051a77 0xb3407787e09a87) (w 0x350c0b8816f1a7a 0x3c1b14d3d8fae 0x2ffe0778bfe9a87 0x2b6662b831715b1))) (q (q (w 0x35162fd86951371 0x1ff40778ad90fc1 0x5c40b78917059a 0xbb436e4ad98fae) (w 0x189419e84b10b66 0x9c420981670a5a 0x23c603c88f09a8f 0x3526339858b0919)) (q (w 0x10ea6a5c3bd071d 0x182469f4d4d8eda 0x353e0b9816f0bca 0x90a6a8c31f0fad) (w 0x103453c861f1262 0x146438085e51a9e 0x1f5c07787e10d2e 0xc5c6a887fd0d56))))) (q (q (q (q (w 0x5c40b78c57059a 0x1f9434687f102d6 0x1c0c69d42439a7a 0x5c40b782430fea) (w 0x139c37e424395b2 0xd8a69dc5e515b3 0x19a42464d3d879a 0xda46a8c7011a9f)) (q (w 0x1a7427786e89aa7 0x355e264852c9aab 0x1bf42f285fb1a7d 0x5bc55d87f50e0e) (w 0x17946a94abb82e6 0x5cc0b785830b0a 0x350a69fc5190d2e 0x66c2ba8571079a))) (q (q (w 0x1f7462287e90b3a 0x1234247837b1a87 0x199c33486b1090e 0x1fe433a87f10cae) (w 0xd8a6a9c6970486 0x15c41e6820d032a 0x1a440cd857505d6 0x1f744568c450fd2)) (q (w 0x16242c6814f029a 0x14f4247858b06fe 0x1fc40b58487091a 0x65612187f90cea) (w 0x19b421e84431a85 0x1fe433a87f10cb6 0x1bea2c5c6070486 0x1c04304858b032a)))) (q (q (q (w 0x1fb428c86971aa6 0x146455d87cf1a7e 0x25820cacbff0fc2 0x66c0df85710ba2) (w 0x2d2c2cd86670cae 0x199c379859b0b22 0x17ec38086fd0cae 0x1a5c12187f902d6)) (q (w 0x1f945ff87e10a32 0x39462b8317032a 0x1ff40b8816f059a 0x132453c416b9a72) (w 0x1fe40b587f50b17 0xc5c0ca87e50486 0x5bc16680e518ae 0x5ae69c87fd02e2))) (q (q (w 0x6560b9816f1741 0x19a424683690b09 0x1a5c0b981950e02 0xc5c5ff87e10a32) (w 0x5bc16680e518ae 0x5be69c87fd02e2 0x1f5c0b7816b0fd9 0x5be0aa810882d7)) (q (w 0xa920b9c40d186d 0xbb4482419585fa 0x5b40b882a88487 0x11920b6c16b0fa6) (w 0x9e450241718cd2 0x1f3e2778c688cdb 0x1f4c33d80cd02d9 0x192449d416b82d6))))))) (q (q (q (q (q (q (w 0xcf20b6c9db07b2 0xec1b147d382ca 0x174c20e863c8faf 0x1a2c2478a568fbb) (w 0x1c0c6a247e1887a 0x1fa63838a6e8fcb 0x2bca3f6c6891761 0x3dc47847f18d26)) (q (w 0x1ec626b87b08feb 0x2eb23fcc6851009 0x19f458447fd8d26 0x22b62658b4e900b) (w 0x233a478c3a912bd 0x1c1453948cf825a 0x295e3438a8e92bf 0x25124cac67f1329))) (q (q (w 0x1a0c5c849458d06 0x264e321899294df 0x2a5a539c69717c9 0x1a143dd4a8f8d1a) (w 0x2a5e3468bb48f77 0x128a55dc67d16a9 0x84449c44a38cfe 0x2bce1ce8bae9273)) (q (w 0x35221f1c4f507c5 0x1a542ac4b098d32 0x10ac1ce84288ab3 0x164c33085968853) (w 0x164e22087fc8857 0x29ba2cbc67b116d 0xed455d47fd876a 0x128e26584a2916f)))) (q (q (q (w 0xf8a49cc67d1271 0x1a5c4d243e38802 0x29be0c288f6934b 0x2bd24a9c54f12a5) (w 0x320a55dc16b0196 0x1b6436d80950cd2 0x2bd600c8bb8812b 0x24ba5a5c67b054d)) (q (w 0x8e416b80a716a2 0xb340e982a9054a 0x5ac0da828d127e 0x74c10982a4925f) (w 0x24be0da828d125e 0xa3449780210551 0x62c154492f83aa 0x6dc03181d4969f))) (q (q (w 0x2e46382892a96ab 0x18f25d0c70718e5 0xb325d6c5d50506 0xf3436d4baf836a) (w 0x1f5e1e587d69763 0x2ed621b80e908e9 0x12442a24bb986de 0x5ac5b1827497cb)) (q (w 0xb5c16c82c896c7 0x26364c6858297ff 0xd92622c23b0472 0x315e64a803b0ad6) (w 0x153c634c36f0b01 0x34e62168a7698e7 0x2b3269fc0ef0209 0xc4436d4acd90fe))))) (q (q (q (q (w 0x19042274d438baa 0x3a42394d458c9a 0x1d1c3bf84f89a93 0xd2c2db855e9aa7) (w 0x2f6a6acc64d0c86 0xa541664bdb81c2 0x8440c84d5b81e2 0x357e39781909abb)) (q (w 0x14b26b0c0ef1a1d 0x576264840f02ba 0x1bc637a86f10ce5 0x282a37ac6090e01) (w 0x282e34a85990b5a 0x15942af82190b91 0x29f2321c64d0c86 0x16ec227845306a2))) (q (q (w 0x12326b1c16b0d7a 0x188a6b2c6970a0a 0x30fa6b3c2370482 0x123c6814c3f8c92) (w 0x188c10a8ac69ad3 0x127c21d4d6b8c3e 0x35be18186c29adb 0x1212133c16104cd)) (q (w 0x1112025c04b009e 0x5c005850701ea 0xef42dc88fa9ae3 0x35ce0b585650ac2) (w 0x35d635184f30dd1 0x11426bbc8b90dd5 0x13d447d435786ae 0x1b7a6bcc16b09e6)))) (q (q (q (w 0xed429446df851e 0x5ac4ba4d7b8a56 0x286e0b58a1a92eb 0x2a42421c16b1085) (w 0x5ac3884a9182d6 0x1e0b580068e23 0x29f238ac16b0e29 0x5ac38f4a7d82d6)) (q (w 0x1c5e0b587168e3f 0x1d2238ec16b0e39 0x5ac1f3474982d6 0x1d160b5874487cf) (w 0x1d0238dc16b0e35 0x5ac0fd474182d6 0x29960b58a6483f7 0x2ad21aac16b06a9))) (q (q (w 0x5ac47d4ab582d6 0x2d4e0b58b5291f7 0x2dea598c16b1661 0x5ac58b4b7b82d6) (w 0x2a660b58a98962f 0x344a605c16b1815 0x5ac68f4d1382d6 0x5ae0b5882e9a3f)) (q (w 0x157a417c3ff11f5 0x6f26bec8fb0696 0x1d226bfc71d0e7a 0x1c5c3cf4d818e3a) (w 0xf841b885f51b07 0x188a49dc89b1276 0x543d64d85881a 0x361e43a8019001e)))))) (q (q (q (q (q (w 0x2d4a6c4c71f0735 0x362e19c833d0632 0x36361ff836b071d 0x160a6c7c1b51459) (w 0x6d46c8c2cd0c9e 0x2ec61e58bb09b27 0x23ea6cac1850551 0x1b1c350869f0b82)) (q (w 0x195436a4d978d86 0x26060bb89809b33 0x366e22283830909 0x17b437483db0c3d) (w 0x114415085669b3b 0x11c26cfc67b069e 0xc4a6d0c4f506d6 0x5aa6d1c1fd040a))) (q (q (w 0xa8c07680230422 0x369633d81030212 0x1a640e0837f0b29 0x13b427487709b4f) (w 0x36ae11d85f49b53 0x273e26780db139d 0x3622637c68718dd 0x3842324dad8692)) (q (w 0x6ac5134daf8d26 0x36ce07782ca9b63 0x36c2294db5851a 0x36e60c2896e9b6f) (w 0x16ac2d886890dad 0x36f60d585989b77 0xb026dfc1ab0b21 0x1a2c36b4dc189de)))) (q (q (q (w 0x303a6e1c5ab0b62 0x166c2c84c0f868e 0x371e0c281d89b8b 0x163a6d9c28b1b65) (w 0x16b46e4c59100b2 0x1dc69f4dcb8b5e 0x32961bf8ca49b9b 0x16ac2d8868d0dad)) (q (w 0x37460da82c89b9f 0x37426e9c1b503ad 0x370c4484dd1851a 0x375650d86ea9b87) (w 0x224c27386970ded 0x16c46c285e70a4e 0x58c6154dd78b5a 0x12c46dc8acc9857))) (q (q (w 0xea41d186db1b76 0x28426dcc5ab075a 0x16ac0ec839502fa 0x3540824a118b5e) (w 0x376e03b88109bb3 0x21a432ec0ef0cb9 0x377e2d68c849bbb 0x16bc2d585a70ae1)) (q (w 0x136c45e4de18d1e 0x37962de88fa9bc7 0x36e26f3c1b51ac1 0x373c42d882701aa) (w 0xb3a6dcc5ab1892 0xbb46704de98dce 0x37b607788aa9bd7 0x1bf434b84e710d2))))) (q (q (q (q (w 0x37be2d885ad0df2 0x16c46f8c69715bd 0x1a5437c4df38b5a 0x37de1b4842a9beb) (w 0x1a6443484ef1ac1 0x16b4215858f0356 0x1dc5214df98b5e 0x1cc0aa81069bf7)) (q (w 0xf9c2dd8b9c9bfb 0x284603b8a109bff 0xadc2bb803906c5 0x16bc2d583a30d22) (w 0x380e07789c29c03 0x34862b88d210add 0x4402b8053188d 0x1540288c4680af))) (q (q (w 0x138436e40518022 0xbb415f44e18d1a 0xc1419b4c47866e 0x224412d831f1c0b) (w 0x1c1c449883b0e12 0x16b42d584210c66 0x81c10082870512 0x71428e8050850f)) (q (w 0x10ac68b8699065a 0xea410585ad0b1e 0x81c14385af075a 0xcb41d6805680a3) (w 0xd0202bc2070416 0x3462703c0390166 0x24a428e81ab00ae 0xeb41d485ad08d2)))) (q (q (q (w 0x20ec14388750b5e 0x33ba02bc89300a2 0x15c434869906fe 0x1442d782070b5a) (w 0x15e182889080a3 0xcec19e83170fca 0xa1c43a805102be 0x804144883b04b6)) (q (w 0xd3c4b84051840e 0x370a143c48f10b6 0x362228ec2ed05fe 0x2f4623492987b6) (w 0x19944498451063e 0x282c4138a7d0caa 0x6141ec87fd0b32 0x6ac0d9817d030e))) (q (q (w 0x75c0ec8391072a 0x82c3f985ad1bb6 0x19dc41d825b0b5e 0x166c43f834f1022) (w 0x81c100828900a2 0x33be1b48970988f 0x166c43f834f188e 0x81c100828900a2)) (q (w 0x14741524c479022 0x37d228ec28d030a 0x16c4666889319f6 0x20ec318825b0b5a) (w 0x81c100828900a2 0xbb46e780569a33 0x216c28e88271a32 0x166c43f8677188e)))))))) (q (q (q (q (q (q (q (w 0x204414480510c62 0x14641d82070402 0x20ea28ec15f1075 0x57c614497d92fa) (w 0x16c434586d4988f 0x23b42b84d198b56 0x16ac105820710fe 0x57c19d48ed8b5e)) (q (w 0x376e4d582c89b87 0x3162704c3171b85 0x38360778e0b95ba 0xc7c44986950e01) (w 0x383e2d685b1062e 0x96c708c1570675 0x35a2709c83b1c1e 0x10f462d4d69887a))) (q (q (w 0x295a70ac4db0d16 0x385e06a834f05fa 0x384c1b484e712c5 0x1d0270cc37f10d2) (w 0x6f46b98739042e 0x17b42f786470d46 0x9dc37788ef008a 0xc7c6ed8925199a)) (q (w 0x139c0e4857b04b6 0x167443f86771c26 0x14441d859f111e 0x35cc28c88929ae7) (w 0x14647094e1b9c26 0x387e49388929c3b 0x384c273883b1c3a 0x16b42d785910356)))) (q (q (q (w 0x38641c08e1b0d32 0x35cc4494e198752 0x16b4100842b1416 0x35ce2d7820b0fe6) (w 0x6ac0ef8d171c3d 0x20ec2d785ad1ae6 0x386470984e700a2 0x303460188fa80a3)) (q (w 0x191c35183b70436 0x29343118b990c96 0x221c12d85e71166 0x77e41d831f00a2) (w 0x223c142815b0f8d 0x77e666833b03be 0x35ce41d825b063e 0xafa709c1571075))) (q (q (w 0x40c05e82bb03c2 0x20ec176833101de 0xb342bf8c589c33 0x2124310864b0c92) (w 0x223c38288910b6a 0x1f1c28682850dfa 0x3bc0b2816110ea 0x221c41d825b0b5a)) (q (w 0x28ec4434e1b80a2 0xcf418b8e1a9c3b 0x20ec12d88ed1c32 0x224c34b88690cca) (w 0x96c70886551ae6 0x148c6cb4e1b9076 0xdd4250877d09f2 0x10dc23a84730ca6))))) (q (q (q (q (w 0x153c16681bb0e2e 0x1d043bf81fb0e8a 0x3cc1638d128a47 0xc640c4818b0a46) (w 0xcdc19e82a5054e 0xa34601867b04b6 0xbf441d8051110e 0x5f40ca45239076)) (q (w 0xa34291887f0ae2 0x21a470d88270cf6 0x19546b988930d2e 0x65641d85af0b56) (w 0x23ea291c2fd1075 0x2b7c449477d863a 0x14143804adf863e 0x224a70dc5ad0b62))) (q (q (w 0xc7c41d4e1f999a 0x388e28687009c43 0x16c418b8e211126 0x20ec12d8cf70b5a) (w 0x21d429187d299ef 0x65441d825b19ee 0x20ec12d87d28a47 0x16c4380850d10ea)) (q (w 0x96c67d81950b5a 0x20ec12d8e1f1076 0x21fc34888ec99f7 0x20ec346805691db) (w 0xdbc7064e1f904e 0x1444438e191c43 0x3896014818c9c33 0xcc43a28c070205)))) (q (q (q (w 0x85c07782cb0632 0x14ac43a4c078392 0x224c38084e70a1a 0x16c418b831f0662) (w 0x36cc70c4e278b5a 0x209c4348cfb1c3e 0x10d42384db38a46 0x1d046068c129c53)) (q (w 0xc7c713821b0c2e 0x301c6d985610632 0x38641458c0318d2 0x20ec4348cfb1c3e) (w 0x23b433b854f032a 0x1444438523104e 0x16c418b8ade8a47 0x86c2b04adf8b5a))) (q (q (w 0x384c19d4c07842e 0x65441d825b15be 0x1a5c44941958a46 0x342a291cadf063e) (w 0x2b7e2d685b10d2e 0x374a67dc717178d 0x221c12d8d0b80ee 0x1a3c2b84db380a2)) (q (w 0x6546d988109c33 0x6d45648916832b 0x36ce38f876a9593 0x28c61bb80f31461) (w 0x1a5c2738de710d1 0x16b42d886f90dfa 0x221c41d825b1c12 0x37bc4434e0980a2)))))) (q (q (q (q (q (w 0x13a44344def80a2 0xbcc47d85271bae 0x224410d85bb0d7a 0x17a46dd86250bd6) (w 0x223c2d1840d1b0a 0xbb40b387c7050a 0x37bc18b83370676 0x144443883b04b6)) (q (w 0x375e0ca8e091022 0x12c433289990a51 0x1a3417686dd0572 0x1c3c4228827067a) (w 0x7a428e897d062e 0x375c318828903c6 0x16b42d882010a3e 0x20ec12d85ab040e))) (q (q (w 0x1cc43a2451d832a 0x1afa4ccc18d12fb 0x27ea6ebc69f0972 0x1c14448883b04b6) (w 0x165a6f7c51d10ea 0xbb44fc4e0985fe 0xbb46dd80569c3f 0x15e41d825b066e)) (q (w 0x16b46ddc3171909 0x389c12d8e049c4f 0x147443a8def1076 0x195467b88269c0b) (w 0xcdc17686d71b9e 0x389c12d85ab0b62 0x147443a8def1076 0x224a28ece051122)))) (q (q (q (w 0x2b2267bc51d1ae6 0x224c028888706d2 0x35ce408883b0a3a 0x37be32a86650571) (w 0x1234145865b0571 0xbb4413817d1bde 0x333448b8dd103a6 0x224c18f825b1ae6)) (q (w 0x20440da883b0a3a 0x35ce028888719ee 0x6d46b984e71bb5 0x1444438cf71022) (w 0x20ec28e8893063e 0x35ce0da82ce99ef 0x3946b981df1021 0x144443825b19ee))) (q (q (w 0x20ec28e8893063e 0x18c402b85a483bf 0xc7c0ef81e90512 0x1440ca82070402) (w 0x15e28e88931076 0x15c4348e21110d 0x1474449831f00a2 0x16465440519076)) (q (w 0x6561f387a680af 0x1641c141df8bee 0xa2606a8a5683d3 0xa9228ec36f10d1) (w 0x17ac47d463182fa 0x33de150833c9953 0x2d724c3c4c1130d 0x1a743604d73830a))))) (q (q (q (q (w 0x38162778c289bdf 0x23ea715c17d0545 0x13bc2934e2d85ae 0x23ea718c40d1c5f) (w 0xe0a719c5b90b6e 0xbb42454e3580a6 0x38e60ac8d569c6f 0xe4a71dc0730725)) (q (w 0x10940398adf0a3a 0xff41d483a30f8e 0x141c24784848a3b 0x38f607280ef10d2) (w 0x302a71fc06d1531 0x12144344e418182 0x38f671e885a9c87 0x258a722ca990e89))) (q (q (w 0x85c3a2496389de 0x3ec54c88f7054e 0x37b2723c28d00da 0x39c0814ded89de) (w 0x392e03b8a3e9c93 0xa4408280ad0ca5 0xe541a987170182 0x159460c855e815b)) (q (w 0x393614782a49833 0x2cc2727c2930591 0x30144904b35966a 0x193421a8e518bea) (w 0x1ba2729c47306d6 0x369272ac4f10be2 0x1a5c4348493157e 0x8e438086550cc6)))) (q (q (q (w 0xbfc19e8339062e 0x21a255fc5ad0b62 0x355a379c6b70de6 0x16ac2d6863707fa) (w 0x20ec0b2888f00a2 0x1d3c60882749b4b 0x12d455f874709ce 0x30145958d970962)) (q (w 0x168443f854f1272 0x216c28f888f0392 0xcf419c8239130e 0x20ec0b2867505fe) (w 0x139c2588abe9b2f 0x59428f852b0a5a 0x37ca55fc98710b6 0x1d841ad4df3862e))) (q (q (w 0x3b41c88e578e3e 0x101c6f9886906de 0x41c08480a7157e 0x169403b85571396) (w 0x261c19c8d971022 0x20ec2bd816505fe 0x2cf46218564957f 0x13041a78ad115f6)) (q (w 0x310e60281650cea 0x17dc3ce8c530e8d 0x1bcc5168c730482 0x2cac621885b0d26) (w 0x168443f854f180a 0x1b840b2888f0392 0x209c35b851f0e16 0x1a7c3cc8b228de7))))))) (q (q (q (q (q (q (w 0xcec12e88fb07ce 0x2c642738701062e 0x1a5c2648529167a 0x2c8e33a85ad0b62) (w 0x2c8c621c0ef10d1 0x41c6ab840707fe 0x20442d280770aae 0x15ec6d28abf0de6)) (q (w 0x1adc28f870b02ca 0x148c63d46f39076 0x167c68b8dcb0702 0x5942d783a90b5a) (w 0xff47254abf8d2a 0x16ac2d686371a2e 0xce2591c0510b5e 0x41c17f89cd058e))) (q (q (w 0x3bc0424d9780ee 0x166c43f8d97104e 0x204403b81071646 0x1c2c3798887157e) (w 0x1adc447851f02ca 0xdbc72146f39076 0x250255fc39306d2 0x3bc4348da7011e)) (q (w 0x41c0728abf110e 0x10843e3807302c2 0xff4298853f0a76 0xea410385ad0c6e) (w 0x1c1c02885af0b56 0x41c59780ac811f 0x1d043a7827500e6 0x2d1419e8af90e8a)))) (q (q (q (w 0xbfc36085c30a9e 0x295a056c69d0cea 0x150a298c0d5069e 0x5aa29fc507091e) (w 0x17cc036806501fe 0x21a41b78c730726 0x12c405681530a7e 0x1a7436085c3145e)) (q (w 0x19d417f853110b6 0x272c597871c815b 0x10541488073020e 0x1d2424d877b0ca6) (w 0x2d1419e8af911f6 0xbfc36085c30a9e 0x30340ab869d0cea 0x21d417f8a2f015a))) (q (q (w 0x38f2056c54f180a 0xe541c9834f06d2 0x24e46c0449b820e 0x23a419d8ad50be6) (w 0x1943bdcb45063e 0x126e24d8abf80da 0x118c1b2801d0ef5 0xe8c349848f087a)) (q (w 0x2f443f8107165e 0x1ccc0c6477b8212 0x159438e85c31647 0x216c1a780d30abe) (w 0x4240538b2f0ef6 0x21fc2a78675020e 0x2afc0838c43104e 0x2ca23bdc87f10ea))))) (q (q (q (q (w 0x310e1a78abf8972 0x21fc05681570ef5 0x18bc2cf85a1110e 0x1c1c44981c9011e) (w 0x3602047c88f10ea 0x1241908029014e 0x2d1408381090606 0xcf4500833b03b2)) (q (w 0x7443e3826b02c2 0x2b603b83fd0842 0x2be4317c71b0f21 0xcf41df82150b8e) (w 0x2d1434e8a2f0d82 0x15fc1c8477b8cea 0x2a44197802b11d2 0x2c840be81d503b2))) (q (q (w 0xbb417f8303104e 0x42405380bd0ef6 0x1dc41d8b45020e 0x16940ab85571022) (w 0x204405686370af6 0x14441d88751126 0x1dee2d585ad111e 0xcf4022871d16a5)) (q (w 0x29c17f89cd1396 0x365e03b8109020e 0x1c741828b530679 0xe5402383531b4b) (w 0x372e053807703a2 0x1da40d58b531401 0x11a434c83790b32 0xda444385af0b5a)))) (q (q (q (w 0x60413181d89be7 0x25d423788689c7b 0x37ce02383d91be6 0x3692143c28713ed) (w 0x1a4c143886901da 0xd1c1a7835310b6 0x209c6e58df312e2 0x42405380bd1b2e)) (q (w 0x38f434e8b45020e 0x18dc443859b10fe 0x16b44478051015a 0x1052143c0770b56) (w 0x55c14344158ef2 0x224c04788110ef6 0x223c37988750e0e 0x30c082408f9076))) (q (q (w 0x61c1ac8564850f 0x6dc1bb8a5086b3 0x21d421087c6836f 0xcea379c16502c2) (w 0x1f1c449826b1c4e 0x18e43798421015a 0x2b602885ab0b5a 0x12d426283df0ee1)) (q (w 0x2b443a852d0a56 0x11c053802b0e2e 0x1dc1ca81070212 0x18e437983fd03a2) (w 0x2b602885ab0b5a 0x108428e849b1125 0x167c44386f307fa 0x2b440885a110fe)))))) (q (q (q (q (q (w 0x16b402886350c72 0x21d2056c88f0b56 0xff437980ad1aae 0x16ac2d6808f0c72) (w 0x23e41d888f00a2 0x14b2056c31b16f1 0x126e20383950776 0x14765e28b531a15)) (q (w 0x12c436e82ed1839 0x1a24056851d0a52 0x16ac2d8857b0b4a 0x1dc24d87031126) (w 0x21d441d81651022 0x223c04788910e12 0x1c5c02289cc8a3b 0x2c9c0428b33104e))) (q (q (w 0x13ac27884ef178e 0x21fc33b80a700ee 0x2ad45a98b7e8ef3 0xffc4ba86a30ede) (w 0x38f43bc82770a56 0x1474443859b10fe 0x42408387031126 0x59440880770936)) (q (w 0x224438488751076 0x33ea28ec88f011e 0xe5429580470056 0x147431b83fd03a2) (w 0x41c08480a70936 0x224c43a816500ee 0x16ac2d687030e12 0x224441d888f00a2)))) (q (q (q (w 0x25a28ec811011e 0x9ac19e81090256 0x204421087c700ee 0x18e441d86f307fa) (w 0x1442d585ad0a3a 0x2bfc42d4097911e 0x12c41e98d1910fe 0x1bcc04b88750a5a)) (q (w 0x204428e863907fa 0x1442d585ad0b62 0x23c448883b111e 0xd4c0148564812f) (w 0x42459780a70e2e 0x14762a78677020e 0x19438b8a9915cd 0x1de65e3851d00da))) (q (q (w 0x101c1a5878b0a59 0x14a424e88ee8ef7 0x2b9e54c81028f17 0x1474036806516f6) (w 0x1dec3bc878b0ee2 0x59433b854f1656 0x209c17e8c1c8a3b 0x1de643f85a111da)) (q (w 0x1b403287150e9d 0x84c1c9878b84ea 0xce456a836915fa 0xc7c6fc80910676) (w 0x167c31b83fd084a 0x16b43bc851d110e 0x1442d583a90746 0x59438188930392))))) (q (q (q (q (w 0x223c448870910ea 0x216c6b488688123 0xe4c1a3834f06de 0x10843e38073072a) (w 0x366449543a987fa 0x14ac44984b109ce 0xea443a851d0a5a 0xff4379888710fe)) (q (w 0x18d431c859f0b42 0x23c44880970122 0x16b42d8888f1076 0x2402047c0510b56) (w 0x2044048c26d02ae 0x3546684097811e 0x3154397802b01fe 0xea647d871b1652))) (q (q (w 0x3152212caef1bc1 0x48c517451d819e 0x1bce05e84650962 0x2dc23bcc1b50b0d) (w 0x47c227488f836a 0x2de625e88fa823f 0x424668c06b0e39 0x365e03b839499f7)) (q (w 0x75a04bc0971075 0x6cc38b4d99847a 0xefc2964da58e8a 0x3786136883a9b97) (w 0x23ec6f9c3231731 0x390e13683369bf3 0xbb46ef883b062e 0x378c42d86791b72)))) (q (q (q (w 0x204404785ab0e0a 0x37726dcc0971126 0x2bbc7004ddd8d2e 0xbb417f882705a6) (w 0x386c18b883b066e 0x224c6ee865d10d2 0x22444088447012e 0x23c4088de11b72)) (q (w 0x221c1b78c5895df 0xb3a6eec42f0d2a 0x19d407783a91ace 0xf942dd85bd0b6a) (w 0xcdc17986bd0c46 0xcec408808f062e 0x16c46ee8701062e 0x139c04b88930b5a))) (q (q (w 0xea407f8a849bbf 0xcdc35e82f3117e 0x377438083170676 0x16b42d88ddf07b6) (w 0x16d433a80971126 0x23c40885bb0b7a 0x21fc577883b09ce 0x23c6dc88910b6a)) (q (w 0x28040d683a8917f 0x209c3488a1107b6 0xcdc35e82f305fe 0x386c18b883b0676) (w 0x224c45f88690d2e 0x16ec2de8675012e 0x16d443f8aef1022 0x37840478db91122)))))))))) (q (q (q (w 0x388a1d4c08f1022 0x22fe18b85ad0b62 0x22fc34a8de7110d 0x21a434b8e1a917f) (w 0x384445fc317117e 0x25c44988111076 0x204434a84249423 0x2a16708883a884b)) (q (w 0x139c2128701062e 0x18542d685b11422 0x16d443f83a910b6 0x36e444880971126) (w 0x23c4088de1011e 0x25c45f88928753 0x20ec70888751022 0x23c408883b04da))) (q (q (w 0x192c4b28744884b 0x18c6ad82cd0e2e 0x374c07781b500d6 0x20ec43488870632) (w 0x91438086970d2a 0x224c2d685b1062e 0x10942738675012e 0x22441d488110c42)) (w 0xea604788751b72 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(15,2213753418328215461893),(23,62871669684270893737582734),(25,66800826099900788803485832),(37,999917878961578119),(40,1925297),(43,9076770979996205637767),(66,1026920227353051177),(71,1925232),(72,69826572197929),(74,5192923329947630627136762545610900),(75,15771959423),(86,69823350923296),(92,12081062043),(143,4280059003001081667611),(150,1157494381789184064),(152,633901773896676258801437016076),(160,7674638251220450508936),(165,67103426629303556386209934),(174,8389402641),(181,287220224957064504800886964228),(182,4685909891720273322016),(183,1342316552),(184,9261364524271848161428),(185,68727060832350),(198,10773132750418941878276),(199,10773348923201055662084),(200,10773348927599370608644),(202,201764276387884),(209,810742502202318980),(210,1026919682631073957),(211,1026915284316102788),(212,1026919682362613892),(219,463926292795170823),(222,10847144907794660253702),(226,95668787273862),(227,126455515504774),(232,5369282601),(239,38085295888475773427105836),(244,126457663250599),(251,69825297104955),(253,220455974060076),(271,32644723642140245988024332),(274,76473782561672966145056988),(287,3355828239),(289,1153060607592603709),(307,35738154803217),(315,69825297129531),(323,46730720731144),(324,46733808074805),(334,102266662445202),(337,32988905898004),(341,9445872508951536042172),(347,846777897163456660),(352,69827377741886),(372,1144046262788087982),(373,9076897086833086128283),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(426,287232617885737251576437850116),(427,4280027476154086752261),(428,4280099542544754745349),(433,116561924366468),(434,125358017388676),(435,125358554259588),(446,74357129229057803783684231),(448,117661570228358),(449,126457663250566),(450,126458200121478),(461,224306412503116),(463,923326993851793540),(466,932334193106534532),(468,1058438277851766832),(469,986377388634980484),(471,119860593524899),(489,9445872513900143747292),(497,69826572378191),(499,224854020571180),(500,563012082607079492),(508,131957436235919),(522,33853465129440271045066768),(532,131956429430928),(533,1071984270166769830),(541,14757800630218742456338),(546,69823657410009289765077124),(553,50583239688212),(554,594282855571058041966338416809),(559,990910679573102740),(563,4161183766),(578,999917878962077846),(581,4026966066),(589,53331481591816),(593,68725181653069),(624,5132068671078403787905528015323317),(637,12913288357382778961998),(654,63778050498645),(657,129207045201983),(664,55531041947701),(671,8302025743299115614368),(680,213861857525859),(682,15436906723),(684,77078319285472674971369662),(685,77380661434359820882550991),(697,1062977070777794724),(700,2576113625202888476894500503994372),(709,68727060832321),(713,1026939476591943827),(715,4026966036),(750,73753035317191154129543332),(751,1080994217999302828),(752,1135039063399170220),(753,1135037413527748780),(775,1080995317645164718),(776,1144046262788145326),(777,1144045712428351662),(791,200664764760108),(792,743157714217508914),(801,110016824881920224040419396),(802,139104663273524),(814,6308946005),(822,7674633757517434462344),(852,15053110685878018850874),(877,1153060608667254972),(879,522464290046173237),(888,77682892848727232232439986),(889,604179122219675339466679263253),(890,77078245480481981489201327),(894,1153061708313116862),(895,1135032458745126981),(904,213856219611140),(905,522470888793849876),(906,216055242866692),(907,218254266122244),(908,4612100396326712680468),(909,213858904293420),(910,222652312633348),(911,224851335888900),(912,959366236768223379),(913,119860593524800),(914,3350797),(915,4649007399672469897292),(917,3318043),(918,3350811),(920,3252517),(922,3350821),(923,3186983),(925,3252519),(927,3350823),(928,216057927548972),(929,213861052039244),(930,217707194990636),(931,216060075294796),(932,222105241501740),(933,47834460618772),(937,3350833),(940,756685010740740136),(942,3252549),(943,3318085),(945,1035888394213261353),(947,3252551),(948,3318087),(950,220458121805900),(951,222657145061452),(952,217709342736460),(953,9003002018100078084165),(954,216060880781411),(955,222108194734179),(956,60480052314153),(957,4280099542545560346656),(958,27203708975713965157335084),(961,3318111),(962,1026900988382969956),(964,3187055),(965,277313379838514095941117673481),(966,3285359),(967,954843394345042004),(969,80273342496832),(973,1134987379439861884),(976,1143994578694602878),(977,1080944183911415920),(980,963850593599782998),(981,1035908187637710950),(982,1008886589873487968),(983,810728206269186100),(984,9445872508950864920789),(985,14647174186978827886598),(989,486444288650321940),(999,572010485164728385),(1001,53330676514864),(1003,121510263562405),(1005,981902380337037398),(1006,77380587593332632860598448),(1008,1139534415213011092),(1010,1148557009375518910),(1012,9408924968811891458255),(1014,9445872508951535780027),(1016,8117540287063797440645),(1018,1040449722765156487),(1020,486444289657053225),(1022,55531042119757),(1026,563017030409003053),(1037,454900949786730537),(1047,29319771904421380357472300),(1057,287220224957064504802296365062),(1058,35737685065760),(1059,4612194980714644938793),(1060,563017031214735420),(1061,77380144857964065217847501),(1062,9408893443614701092999),(1063,77380587633871627382128813),(1064,633901773896676373164203933900),(1095,6912548900),(1101,56631157776466),(1102,46732801212438),(1103,554006532015693892),(1104,4612208495363965493316),(1105,69825297276990),(1106,5704745013),(1107,9408812373322977894598),(1108,56629546762262),(1109,56631157776406),(1110,68726255427661),(1111,1071984270166614182),(1112,5838733332),(1113,572024230469492798),(1114,1153061708313116883),(1115,68726255394893),(1116,8254898198),(1117,51682885484566),(1118,9445881522748330311893),(1120,9408839395470833500310),(1121,572025879938170940),(1122,532533),(1123,8744567407048492089396),(1124,9445872512251077689564),(1125,60480052568134),(1126,5192841602931646757680385245216808),(1127,66495569216819112572518464),(1128,192970331111500),(1129,9408979020803512697013),(1130,633902378027499746207540281506),(1131,65288635762665729982890036),(1132,522473087682773028),(1133,9335137996365948010692),(1134,69827377872990),(1135,5704687652),(1136,9076811512942943682710),(1137,572017632124526614),(1138,15302557813),(1139,6510256196),(1140,69827377872958),(1141,9445881522748867313852),(1142,1058473467928977508),(1143,69827176415297),(1144,77078319244940828349309135),(1145,9408979022453115945148),(1146,9113790554088039424148),(1147,3557064724),(1148,3556843525),(1149,3320765255823988736044),(1150,122602056712224),(1151,9445872508950931939516),(1152,69823350833184),(1153,522474188402360356),(1154,1153060607593250925),(1155,69825498669118),(1156,77380587593335931865440464),(1157,1139534415481462938),(1158,77380587521269540660576461),(1159,522464290582978580),(1160,1148557008301629628),(1161,572019281996005438),(1162,572019281996062790),(1163,69823350849574),(1164,508942496047562769),(1165,74357940935341591244529842),(1166,563013728652902436),(1167,522463190534496276),(1168,201766424133708),(1169,33854018585810625662386222),(1170,69825297129494),(1171,69825297129510),(1172,28715308994614063085436932),(1173,9445881522749001547998),(1174,9408947493957323702462),(1175,35062649239485333526331428),(1176,9335106447525834768546),(1177,9076798001594171441302),(1178,130307430326404),(1179,63775701377060),(1180,68726255132717),(1181,21103766337813157110295239067227537412),(1182,9335097462319832735908),(1183,4161183782),(1184,9371945884229978734734),(1185,522476937181552708),(1186,486444291267928132),(1187,9003074085041039228997),(1188,572025879938302044),(1189,69823350874150),(1190,522471988305362964),(1191,76473634987712128990462130),(1192,53332018872373),(1193,463926291520200745),(1194,125350030385216),(1195,62128917282848),(1196,633898146676441616215547707565),(1197,9445818464106941382829),(1198,508942496181854240),(1199,631425893449098665299034153170),(1200,1148555905367113890),(1201,69825498636358),(1202,4612235521361185349677),(1203,314474553411877580654560903217),(1204,10133700616),(1205,55531511914578),(1206,114905475416096),(1207,4280059002999135305748),(1208,4698177577),(1209,1026919676791791668),(1210,314473646348514927369418973228),(1211,8892402627796626964589),(1212,10133700628),(1213,4612235521359776161861),(1214,161082346160172),(1215,81919790981188),(1216,8634116660276118233255),(1217,62128917102633),(1218,9003056068993059692581),(1219,563003285440045109),(1220,77078097897519442973646995),(1221,62128917102660),(1222,60480052248614),(1223,4612208495363965493268),(1224,554006533089566788),(1225,68725651431484),(1226,563000536661000252),(1227,1080956276055875593),(1228,17531343052985563626119172),(1229,55531042111558),(1230,9194176532),(1231,4280027468455894876180),(1232,9002839869819446468756),(1233,46732801359908),(1234,631425893486019173394882666658),(1235,11275468809),(1236,9335097462319832473764),(1237,69825297104947),(1238,4280081520999218651204),(1239,53332622876704),(1240,6510329948),(1241,9408965512754617868478),(1242,1148553160883396798),(1243,2147549191),(1244,9445881522749001547966),(1245,2147647493),(1246,3557081110),(1247,9002984002601855197205),(1248,4169464113549619372064),(1249,47833453740054),(1250,8560320698775009263749),(1251,4612235521361185644636),(1252,563017031214735452),(1253,29139205685253),(1254,454892702174330888),(1255,563013730800468021),(1256,29139205799955),(1257,55528894308390),(1258,9371909852130196578344),(1259,1148553160883421371),(1260,5172611207365368985342241506926754),(1261,572024229395554336),(1262,53332153114677),(1263,68725181423666),(1264,999887088206897294),(1265,9076811516241478590614),(1266,4612235521361185251373),(1267,4649007398023202455628),(1268,292766963879641105),(1269,9445746397715198877729),(1270,554006531545792532),(1271,9003056068993060806820),(1272,990910679572709445),(1273,68010194893611054185111712),(1274,9003056068993060470893),(1275,9002984003701568995476),(1276,4362567728),(1277,8389140528),(1278,522476937181290532),(1279,4280131069389266255892),(1280,3221561382),(1281,495452589698629654),(1282,7674638264415596716168),(1283,572024230469492830),(1284,68725181661204),(1285,631419243840446821342454792354),(1286,74357239914028594649227462),(1287,9445881521099733999806),(1289,1026867449788104724),(1290,60480052568102),(1291,563017031415930940),(1292,77380587570812985120686244),(1293,38387490413869084560539692),(1294,56631157776422),(1295,9445872513900344090685),(1296,9445746394417134698656),(1297,77380144799408473029337248),(1298,9408979020803647135934),(1299,9076870067985174544455),(1300,4612208498113348403236),(1301,7583858705),(1302,56631627538470),(1303,69827377725500),(1304,56630687612935),(1305,16913170549),(1306,105014636109975),(1307,9445872513900143747260),(1308,1080981565830127687),(1309,56630687973398),(1310,9076843046387410083975),(1311,13355319304),(1312,572025879736934494),(1313,13221101576),(1314,9408911461862038323366),(1315,8892371100950437871782),(1316,43985028849681),(1317,9408852906269715611798),(1318,572019282331623472),(1319,1080943079768596521),(1320,56631627399206),(1321,56630687858696),(1322,1148557009375109293),(1323,382843355748802580),(1324,9076870068535266418886),(1325,633902378211998707192077582498),(1326,56631627604047),(1327,9445881518899099295766),(1328,1035926876180766772),(1329,633902378211967181993612247202),(1330,1787980734951243780),(1331,8855473082259450224692),(1332,508942496181780497),(1333,16913301621),(1334,77380144799411771899838671),(1335,55528894308372),(1336,15302295669),(1337,633902378470248625024578281678),(1338,454896551270432809),(1339,9003002017000365129797),(1340,62128917282881),(1341,563009333827960868),(1342,3136320334185749331972),(1343,6778749013),(1344,62128917086216),(1345,6510256136),(1346,15771090992),(1347,508960089911697440),(1348,60480052543529),(1349,549502932790951995),(1350,9076766473646993752159),(1351,633901773084911518939671339176),(1352,31131979875570177766735876),(1353,9445881522749001416894),(1354,131399223705648),(1355,5192923331761462141452026243301538),(1356,26642407428),(1357,2751725588),(1358,572019281996062761),(1359,1837530776884428881),(1360,4685896383670841393178),(1361,369309464572100627),(1362,508967237811044429),(1363,2751725573),(1364,60480052568105),(1365,5132068673494926788620288161873952),(1366,1515561),(1367,626473226744986180251499757600),(1368,34637837836320),(1369,134702322122836),(1370,314465183056012789434441646124),(1371,508942496047636512),(1372,508960088569380905),(1373,27179261958),(1374,968371786755506323),(1375,563013731203326020),(1376,2751725590),(1377,5704515606),(1378,34088216174613),(1379,37480722248671019093557292),(1380,572013782223036457),(1381,1837521980321570894),(1382,1026940575633997924),(1383,220698924347031574),(1384,522470889196527684),(1385,4160929811),(1386,507923),(1387,69825498669088),(1388,1153061708312854623),(1389,9445881522747390746814),(1390,5570543638),(1391,1153061708111814871),(1392,9445872510600199241915),(1393,108313439215748),(1394,130307430326437),(1395,218255205761028),(1396,8892262985418631422092),(1397,56631426072617),(1398,3221561380),(1400,77380587633871627382005948),(1401,138553499295951),(1402,8634058124478226407589),(1403,68727060570129),(1404,69827176046639),(1405,55531511914501),(1406,8523227183),(1407,55531042111529),(1408,27490542338055),(1409,1144034165945630846),(1410,130299712094288),(1411,76775201828343896121032740),(1412,5071206587893929989214439466221718),(1413,508966137896763471),(1414,161084493905996),(1415,563003285440167968),(1416,76170739305852197136924732),(1417,633898146602546530435076145214),(1418,1010196855268886846670392139808),(1419,4648867771589669011500),(1420,563013731270271035),(1421,68727262117947),(1422,9408965508355497582782),(1423,9999482888),(1424,846776247023599764),(1425,14905203422929881440260),(1426,46731995906065),(1427,37480832969667857997201452),(1428,522468140417458244),(1429,463924644199129120),(1430,3288719382),(1431,56631627014151),(1432,33852284393686771224117264),(1433,4280131069388460826629),(1434,314470622262839742549553627152),(1435,4501528025423478759483),(1436,13429788193594314162225),(1437,9408979023553701462238),(1438,4612208486566060204064),(1439,55528558764037),(1440,1139542110049312935),(1441,9003002018100078477460),(1442,572025876515348512),(1443,2751725575),(1444,225202523840102409),(1445,32988906012692),(1446,122609975935040),(1447,4280099517803394138117),(1448,56631425687559),(1449,1819489987478298665),(1450,56627600588807),(1451,463926291318824992),(1452,9408974517205159870566),(1453,46731995906053),(1454,522476937315917860),(1455,59380540940324),(1456,56631426277455),(1457,2271751207637107473949635981131780),(1458,6644285462),(1459,103908211408928),(1460,1135029716073300092),(1461,12818202662),(1462,77380661380308928101482672),(1463,522476937315917892),(1464,2751774756),(1465,626468388717372965990725599380),(1466,1783478784793124940),(1467,37480832969669508069965868),(1468,37782363308677427955613740),(1469,3320765255821505380356),(1470,55530034888709),(1471,571992890025566240),(1472,563009333827764284),(1473,53331616120840),(1474,108312969494662),(1475,37783211962496956544557092),(1476,6510116881),(1477,184668476852469765),(1478,972895727079120967),(1479,76170185763930494244798588),(1480,9408979023553500029150),(1481,1085494518219399313),(1482,9408947493956987895931),(1483,14610325770565971460142),(1484,69826370846779),(1485,33853944789827131569438764),(1486,15053047628335000698926),(1487,563003286044188704),(1488,77077913344508114605703313),(1489,563013731270484028),(1490,56631627472937),(1491,999917878961684551),(1492,999917878961037335),(1493,73752887684684622807072900),(1494,77380587593332631719485585),(1495,56628204609558),(1496,1153060606586691772),(1497,53332488609824),(1498,5839044627),(1499,13221019656),(1500,6912925715),(1501,68725987065921),(1502,8634103167071704154309),(1503,4949487368146208612756414021615764),(1504,633902378211985201893505482950),(1505,633902378211998707191070949538),(1506,1824027674583752780),(1507,1783495277937418316),(1508,1004420928631717972),(1509,122609976574016),(1510,563012082606932016),(1511,53332622442513),(1512,1098981675520925859),(1513,9076798001593969721415),(1514,9076798001593969074199),(1515,4612194980717128228932),(1516,1080983771162443888),(1517,7859209291242790887558),(1518,563013732344234075),(1519,562985690770808864),(1520,9076770979996205965510),(1521,74357498236005667501834374),(1522,77379554490089514397761696),(1523,9445881522748665798861),(1524,9445881521099734130863),(1525,6493974569610130817159),(1526,604181540181999570305777287332),(1527,53331616104480),(1528,1148538315999994054),(1529,15089670863666976956420),(1530,4612235521360849805365),(1531,2147663879),(1532,131407277514886),(1533,8389304402),(1534,292768063793922070),(1535,4094124070),(1536,8560081976655523119113),(1537,56629211316271),(1538,68726255534157),(1539,522473088689348653),(1540,56628204453895),(1541,31131979902594524645572612),(1542,56631426162767),(1543,13356277840),(1544,6510329873),(1545,14462814868921438027822),(1546,7674638256168252850309),(1547,77077913394052657503928489),(1548,722992045518114597826852093956),(1549,53332622876737),(1550,69823350931488),(1551,4612194980715181908021),(1552,563012082606972988),(1553,55531042029576),(1554,1044961020786016365),(1555,1067416890140016708),(1556,62128917299232),(1557,62128917282833),(1558,62129319985231),(1559,60480052568111),(1560,56630687957060),(1561,604183654732200676539210301572),(1562,9003002020299101733012),(1563,68725987065936),(1564,73753367372096930460377261),(1565,9003074085041173471396),(1566,9076770979996407218326),(1567,572019281391935567),(1568,37480832969667857997201445),(1569,563013731874463829),(1570,56628137549862),(1571,62128917299265),(1572,9445872506202488479932),(1573,8389435477),(1574,4280131069391414001684),(1575,55531511914516),(1576,436899747497435168),(1577,563003285842878496),(1578,522469789684899860),(1579,604185167070210948325298184340),(1580,5839142982),(1581,9003002018649834406021),(1582,6509740052),(1583,6510313552),(1584,3557031958),(1585,6509994006),(1586,53330676203540),(1587,549502932790951989),(1588,60480052543575),(1589,9445881516150320775343),(1590,549711876332749477534313398420),(1591,46733606690866),(1592,8302034753247350751377),(1593,60480052568151),(1594,76473450434700800018350225),(1595,9445881521099398504670),(1596,53330676531260),(1597,68723839320096),(1598,522471438348165179),(1599,9445881516150522241214),(1600,5704785973),(1601,604186376475677435718452682900),(1602,1153061708313141438),(1603,1153061708312993982),(1604,1153061708514320574),(1605,68727261798450),(1606,8389140533),(1607,9335065929974743187604),(1608,77380587633871627650441309),(1609,1148557009711145135),(1610,9002984002601856114836),(1611,69827377741889),(1612,9445881507353825247377),(1613,9076798002144061571207),(1614,1080994217999245484),(1615,8191327264457945694343),(1616,68725181521973),(1617,72846340682231216505757705),(1618,9076838537839242788999),(1619,76473561187228334476247204),(1620,279808000370424894123485380652),(1621,9445746396616225063007),(1622,1139543212782297220),(1623,2147663889),(1624,5838733320),(1625,68723503702036),(1626,11207688214),(1627,14831853662),(1628,73753072026006976002859156),(1629,35738289045521),(1630,4362584124),(1631,8389140542),(1632,8523849793),(1633,572025879736934462),(1634,9445881507354093682848),(1635,77380661308244735987212496),(1636,77380144857966262831538351),(1637,9003056070092773687460),(1638,69823350931504),(1639,1153061706366836926),(1640,1823980390281453574),(1641,69823350849558),(1642,69823350874134),(1643,62129789476881),(1644,1135039063399170237),(1645,9076798003793396162695),(1646,508967236401635369),(1647,4612208471721847963684),(1648,491573),(1649,1062977070777794597),(1650,77380144848956864486310063),(1651,53330676457520),(1652,77380661380308926557970608),(1653,609136020754362200886062203014),(1654,633902378027517763353822347440),(1655,13355221033),(1656,9076798003793396162710),(1657,4612208495363965329461),(1658,35738289086496),(1659,2398315446753254703125),(1660,508942496181952553),(1661,14942047364882987368454),(1662,9335137994716412084412),(1663,1148557009375502556),(1664,13503584177088541343783),(1665,9335065929974743187652),(1666,1148557009039925461),(1667,4612140919377510178857),(1668,9335178535360133562461),(1669,6912606249),(1670,562985691710398496),(1671,51682885287958),(1672,981901280825409620),(1673,255035294982229660999998291972),(1674,47834460635158),(1675,9408911461862038323398),(1676,1153060608600146133),(1677,1837528577726980174),(1678,9408924972660920205478),(1679,4685878361574743728172),(1680,604186074354943536044875022504),(1681,4612208489316181639228),(1682,4612235521359775965229),(1683,9408979025753060155582),(1684,1148557008301613246),(1685,6308945982),(1686,5192923331761572821935160869372066),(1687,47834259144711),(1688,1026938924687958057),(1689,4362256404),(1690,563012082607030308),(1691,122601385639958),(1692,9003002016996203847749),(1693,1153061705090981983),(1694,130306356584580),(1695,5838635016),(1696,9002961468658854166676),(1697,9445872508950931742893),(1698,54432000286740),(1699,76473782561602588071436305),(1700,51682885648403),(1701,59928753053766),(1702,27204004159657838140555282),(1703,9261373532570748764310),(1704,631423777755100336306609701014),(1705,4649011904371877331020),(1706,572025879535558743),(1707,68725986951200),(1708,62129185644621),(1709,5838782483),(1710,10773348927599706152964),(1711,14315123789751604518916),(1712,6308945958),(1713,2535588436701749188387379249053702),(1714,9408852905719624155286),(1715,62127776063527),(1716,1139534415213011140),(1717,307043285955912527111399260236),(1718,14757823148216879308818),(1719,4612235521359776063533),(1720,1040455223477985427),(1721,4280131070491999248425),(1722,69826371084375),(1723,69826370846742),(1724,38386900045993434027507756),(1725,53332622811168),(1726,2353026939601072323791944402976812),(1727,30829305680793252013326340),(1728,2140029502323630850052),(1729,201761591705604),(1730,62129789739056),(1731,1008926177124515936),(1732,3320765255821304053764),(1733,1819489987612450848),(1734,53332153065540),(1735,56631627538473),(1736,60480052051990),(1737,60480052076566),(1738,4280099517803394310164),(1739,5369266217),(1740,283753167957860360),(1741,549710667369995814319500083332),(1742,572024230469533775),(1743,3984951630218375176245),(1744,69824827506767),(1745,12685050031),(1746,17531121683047830522052612),(1747,8560329705974398263431),(1748,1783478785128718412),(1749,13503521126143398363185),(1750,27203967239140392348729348),(1751,8117526774614708363397),(1752,9076870067985173766183),(1753,179771359150084),(1754,5838979125),(1755,50583239688245),(1757,1153061708313141311),(1758,9076870067985174806567),(1759,9076870068535266394151),(1760,572025878663061566),(1761,53330676531248),(1762,74357830308926942525276326),(1763,454892702644117512),(1764,9076870068535266394247),(1765,490945691066671136),(1766,5838807060),(1767,1153060608599883957),(1768,56629010014249),(1769,56628070391816),(1770,314473646016419480950440149036),(1771,563013732344225877),(1772,46732801130504),(1773,69825297104934),(1776,129200199966761),(1778,309519165997544756920166334510),(1779,56631157776425),(1780,572018181947047958),(1781,1548341),(1782,69825901371479),(1783,572025879938302012),(1784,1148555359906619582),(1785,8523726907),(1786,9445881521099197178046),(1787,1071984270166507591),(1788,38387453461827544915755052),(1789,13221101609),(1790,180241),(1791,2535576056092172229027221800861740),(1793,5839044646),(1794,572019281593294880),(1795,7342691439533838475398),(1796,68723839246356),(1797,47833453936662),(1798,5839044670),(1799,1058472920923775039),(1800,4362584112),(1801,1925153),(1802,9335065929974877429893),(1803,55531041988661),(1804,8707908163813708046500),(1806,1058472362108403734),(1807,12684107824),(1808,6912925758),(1810,10773132750418941878293),(1811,1153061708111814719),(1812,51683154124870),(1813,90713736257556),(1814,27203708975712865511391276),(1815,572010485164728400),(1816,572019281593335895),(1817,34156176249234388490338350),(1818,126457663250575),(1819,12684009522),(1820,8389402704),(1821,5369282577),(1822,454899299512557576),(1823,26642407433),(1824,255033179472752825838554226692),(1825,508942496182009897),(1826,261234070107906052),(1827,4279905863019148795913),(1828,2147647507),(1830,522450546083668004),(1831,4161232934),(1832,2535578532576713813189424635822126),(1833,20771459338868439557629750568408170518),(1834,572024229798355023),(1835,30226244885681618611650564)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109634f84990d7d 0x378441d83a91c21 0x21a21d4c811011e 0x12d454f48bf9be2) (w 0x221a508c5290a56 0xda40d581b51416 0x80407784771a1e 0x224c2d7820b0fe6)) (q (w 0xc5c45f8811012e 0x25c44985ad0b62 0x3a4076871e917f 0x36e66e1883a95df) (w 0x1d2245fc8bf0752 0x160c31282450432 0x1c7c3278293153e 0x74c6ad82cd0e3a))) (q (q (w 0x374c0da806b00c6 0x21a444384e901de 0xc5c38086970d2a 0x25c44985ad0b62) (w 0x139c04783a91022 0x25e1d48db9117e 0xea635082f70d81 0x23c4088de1012d)) (q (w 0x224c3828e26812f 0x34ac43a8811863e 0x346626d8d18917f 0x22fe44888bf1075) (w 0x2a146dcc5231075 0x34aa45fc8bf10d2 0x2046448883b1022 0x6f2542c70515bd)))) (q (q (q (w 0x1ce46ed88b9008a 0x1bbc13b85e70e82 0x9a404b81c90dda 0x224c291808f04c2) (w 0x84c47d4adf950a 0x21a456f883a9bbb 0x224443a88bf1022 0x1d1c6ac887e9023)) (q (w 0x6f421587390b3a 0x16b45038c3f110e 0x6ac04b81c9011e 0x22ac44345ad8c92) (w 0x10d42d688931416 0x6ac11e804906d2 0x3bc687847708e6 0x16bc10587f30402))) (q (q (w 0x36e443442019a56 0xd3c1f442018402 0x32fc41d45ad8a9e 0x1fce13483368b5f) (w 0x80610085af1021 0x804408c1591851 0x85430f4201811e 0x26c2505c623117f)) (q (w 0x3b45fb4adf8992 0x36e61a5838e97ef 0x345469f83890e95 0x32f23a5c0ef019e) (w 0x377e41d8d15863e 0x1b7438282ed1126 0x216c26d868b1a32 0x22442d585b10e96))))) (q (q (q (q (w 0xecc47d4d1990ea 0x4cc03e80a29bc3 0x373c36e84b10a6e 0x1442d585b10d1a) (w 0x209c1778e468267 0x5a40a6810b0266 0x29a41768afd0f8e 0xc7c19683390676)) (q (w 0x139c047820b040e 0x42402e80e50402 0x224c33c80cf0206 0x21a45428e131076) (w 0x42e43a88911a32 0x1a2c36e82ed1bbd 0x224c085885b09b6 0x16c468c8869150a))) (q (q (w 0x42e43a88910b56 0x1c5a099c4bf0a59 0x41c06180d30086 0x36a407788b118b2) (w 0x13820a6c201085e 0x16ac1d683a30b62 0x148c19c82ed0a3e 0x391c084420782ca)) (q (w 0x209c06a889d05de 0xce419d8261040e 0x2a1c0a688690a46 0x19e4223808f02ca) (w 0x53608588911076 0x3bc02180411385 0x13a42768b7a840f 0x14b2105c0210402)))) (q (q (q (w 0xe8e205832d898e 0x40c08382070415 0x42c0ac83a301de 0x12c453c420b811e) (w 0xce417686dd075b 0x23c2d585b10a46 0x255a217c1590d16 0x10bc41d44e18962)) (q (w 0x53442d820b10d2 0x3182085c10b1122 0x1d0439c414d81de 0x10be0de82930417) (w 0xb3c16585ef0092 0x25947068cc311d2 0x25c0e4869d063e 0x16ae047810b0cea))) (q (q (w 0x38722d8c3170671 0x16d443f88ed0b3a 0x80404b849f084a 0x1f1e047810b0cea) (w 0x221c1ef83e51405 0x216e2738e0f1aa6 0x13e43bf8bb90e29 0x383c42d8887072e)) (q (w 0x8410387c718f6 0x3bc2d58103020e 0x384c085820109ce 0x806434883b104e) (w 0x16ec35f83b50c3d 0xbfc31881ea8b57 0x6ac02e883b05a2 0xa3407782cd020e)))))) (q (q (q (q (q (w 0x21a4100829f1c26 0x42c33a809700a2 0x42c29185ae80a3 0xf7c1c7405180a2) (w 0x146028883a812f 0xd1c04bc3db012d 0x6f2291c8fb0403 0x13244ab420b8416)) (q (w 0x42c02885af82b2 0xc6c3a44051811e 0x5fc421408f8642 0x19ec4e7410b8546) (w 0x1f1e32385828c63 0x188a413c1250b2d 0xc5c56c483b848a 0x216e07987169087))) (q (q (w 0x21a619b81cb127d 0x160a43ac1bb1461 0xa9243fc23d048a 0xcdc49f88878396) (w 0xd442294891851a 0x23b610d86249127 0x24be0c2854f125d 0x31e246cc34f11b1)) (q (w 0x19444a849cf85da 0x6043a44a3198de 0xf6c3114a698ede 0xc040474a8587ca) (w 0x10946a94a87867a 0x346601681d895b3 0x373e19d8123066d 0x1c145494ddf84da)))) (q (q (q (w 0x1c7c1bb84749bc7 0xf8446e437795de 0x380627a84711be3 0x1142707c1690f99) (w 0x14345d04e13869e 0x386e38388169743 0x2e8e33c84b91745 0x1b0270ec49916f5)) (q (w 0x19e47094e238b86 0x389e03181049c27 0x1b02723c04903a9 0xecc2964e4b8d42) (w 0x396e10986249cb3 0x35760ea8d5d03ad 0xb3a72ec3890209 0x9c43124e5f8afe))) (q (q (w 0x2d4c543833a9cc3 0x398e17e82a2950f 0x3c00a80190f5d 0x1c4e33c87129ccb) (w 0x399e17d81890545 0x26e2711c3031c45 0x39a634a86090656 0x20a438286ab07a5)) (q (w 0x2084415882d1046 0x39b60c881d29cd7 0x187a737c2f31c95 0x9468c4e718b96) (w 0x2e2e0108b8a9a33 0x39ce010802903b1 0x187a73ac4150729 0xe6a73bc3d907c2))))) (q (q (q (q (w 0x17bc3774e798d46 0x7de19181f69cf7 0x39f6146817f0af1 0x39f273fc5db0aed) (w 0x21c02d4e7d830a 0x1a9416b86ec80b7 0x17ec2a98d169d03 0x1dbc3bb4e838b36)) (q (w 0x3a1e1b5836f1d0b 0x1d123bbc7770ca5 0x172a744c26504be 0xbdc7264e8b877e) (w 0x127416d86a89c9b 0x3740c188f685b7 0xb7e16f86528d53 0x20643ec8b73107d))) (q (q (w 0x1c0c43b4b7380a2 0x38ac50c4e8d8e0a 0x38ae2e682ab05da 0x752723c0431c8d) (w 0x391c23a8045007e 0x3a3e38488349c8f 0x3a4642087051069 0x3a4e0bf83070545)) (q (w 0x237a057c0f1015d 0x17ec6e24e95830a 0xe426e2c6950aa6 0x20a274bc37100ce) (w 0x1dda74cc8210e12 0x1cca371c6e30bce 0x156c73247778ebe 0x39ac41484d509ba)))) (q (q (q (w 0x144410882d0e0a 0x39ae333856e9ccb 0x3a6e34a86091721 0x166c2b74e9d9262) (w 0x2b4e0788ad29d3f 0x23cc3ec8e9d1071 0x20a274ec0510d1a 0x208c41688251b8a)) (q (w 0x3a8e13686249d43 0x1a2474fc5531d3d 0x208c41288c71052 0x836028820c9d4b) (w 0x24c246ac05111a9 0x144531493180a2 0x3e028800e94c7 0x6200ac0510029))) (q (q (w 0x144426401980a2 0x269602889a4909b 0x2efa54bc051152d 0x1445de4bbf80a2) (w 0x276602889d8977b 0x2bd2696c0511a59 0x1444c04af580a2 0x189411d85f880a3)) (q (w 0xb0c32949818c3e 0x3a9e10c81908587 0x1ffc3fb8dc50fdd 0x11d2754c1770fd6) (w 0x2a2a755c0f306e2 0x3c3d74a8b8d42 0x3abe18e87489d5b 0x1b02758cd1f1aa5))))))) (q (q (q (q (q (q (w 0x133c3634eb38c96 0x643cd4eb58cf2 0x6400a87aa9d6f 0x167c68e4eb9801e) (w 0x34be1468d2e9d77 0x3af600c80151d59 0x3afe0cb85d10ae1 0x3b0600780190eb1)) (q (w 0x24c4761c32b18d5 0x3b1e195820c9d8b 0x23d20a5c14b029d 0x192c15248f58caa) (w 0x332e2ce8cca9d93 0x3ade00780151d6d 0x3b2e17782fb0e91 0x1b0a766c0d51041))) (q (q (w 0x5d415e4ecf9d92 0xcac5494ed182f2 0x3b4e15e89310cca 0x1bd276ac32b0df9) (w 0x1bf237ac6950656 0x3b144694ed78bca 0xbcc19c48d38e06 0x1a440cd8cca9d8b)) (q (w 0x3b6e04480989db3 0x83202fc05f020d 0x63a76ec27b0502 0x146c3914edf8e5e) (w 0x1a7c2524ee18a26 0x3b961fe83949dc7 0x1aac43b8e8d07a5 0x3b0600a8ec09d1b)))) (q (q (q (w 0xcea6cfcd9f1701 0x6f2773c31d04c2 0x356c5698ee9847a 0x3bb62d985609dd7) (w 0x18d2777c0b10f5d 0x20a441188c70b42 0x36b61a88dac9de3 0x3bce06180d30e3d)) (q (w 0x85c77ac2110679 0x3be66d684509def 0xe4277dc5ef0dd5 0x3bf61b88475007e) (w 0xcda77fc08f11d1 0x151a780c6eb1b56 0x20fa781c709082e 0x17bc3104f058e12))) (q (q (w 0x17343448e6a9e0f 0x1dc2735c3d30b42 0x85c0c74f098e76 0x3c361da838e9e17) (w 0x26a2174c2e90b21 0x17fc2c849a9832e 0x3c462858f029e1f 0x214436a83c90a8d)) (q (w 0x3c4e35587050a1a 0x1b4c13d86050c71 0xedc1c74f159262 0x3c6638483d29e2f) (w 0x3c6e2e685a10ae1 0x271a769ced3056d 0x34f42b849919322 0x3b4e7688ed2938f))))) (q (q (q (q (w 0x35fa78ecaf91e0d 0x3c7e375806d0bde 0x15d42b880391a79 0xa5c0c9820c9a7b) (w 0x3752790c2bb056e 0x6e42c14dd59a3e 0x16ec6f24f238bd6 0x3c9633f844c9bcb)) (q (w 0x1882793cd671afd 0x32ba794c62507ba 0x2f0c5314f2b82c2 0x3c5620b8f149787) (w 0x3cb630386951721 0x1eda797c5531e35 0x1447874f3180e6 0x3cce33386af041a))) (q (q (w 0x3cd626a84dd1d79 0x41279bc2611e0d 0x17942154f3980ca 0xff412d86249e77) (w 0x30961a38c249e7b 0x3cfe0a783f90e01 0x295a7a0c3711b11 0xc643be4a57805a)) (q (w 0x3d0e0d582cc8efb 0x3d1626584b911f5 0xb347a3c23d162d 0x18be31785c69e93) (w 0x152a48cc1611231 0xda479d4f4b883a 0x3d364be818e9e77 0x3d3e18c831d1b01)))) (q (q (q (w 0x23aa757c3191d5d 0x8c1514f518bb6 0x5d478d87f69ea7 0x39f60c18e7c9eab) (w 0x3d5e15182430f75 0xcac4988f5114c5 0x1a1c6334f519526 0x3d6611481a298cf)) (q (w 0x16527adc5b3128d 0x1a246534f5d80aa 0x3d7e3048590994f 0x3cbe348819b1e5d) (w 0x42a174c2e90b29 0x54c081410b81da 0x237c78588a49ec3 0x3d962588e2a9ec7))) (q (q (w 0x3d9e26a84dd0e45 0x1a5410680511ebd 0x3da67708c769ebf 0x834028860b0b21) (w 0x197c35686af0e46 0x17f4581460b8fb2 0xca41064f6b8bf6 0x175411186349edb)) (q (w 0x281613e8a049edf 0x18ca7b8c2490c69 0x94c7b84f738c0a 0x348411485709ee3) (w 0x3cee0d58f3a9eeb 0x30ea763c3291d8d 0x5840844c3b8b36 0x1c74765407180e2)))))) (q (q (q (q (q (w 0x3de673e82a49eef 0x41a507c317141d 0x144c75c4f7b80c6 0xb8e17183129efb) (w 0x32a27bfc2611d95 0x5fc1524ca98bd2 0x19e03381d69f03 0x3852571c03515c5)) (q (w 0x1ae416d4e15891e 0x156e382855a85b7 0x252235cc7090fb9 0x5a45d047dd8cea) (w 0x2e863448f1a9293 0x269278dc17b1ea9 0x1a0469249a58a32 0x2d3e3428b4e9a4b))) (q (q (w 0x3a9236fc6870dbd 0x1a0c1ac4ea58d6e 0x279634089e486b3 0x310a057c295015d) (w 0x19f45144c438d06 0x2fd63408bf49453 0x3c82679c68119e5 0x19fc6914f2197a2)) (q (w 0x25be343896e9a47 0x1b0a732ce651055 0x6e46224f558cea 0x3e0e3418564988b) (w 0x3c52002c0051dd5 0x199c3054eeb8e12 0xd5634183548c17 0x3c6a35dc6bb1ac5)))) (q (q (q (w 0x10dc0574d638d12 0x18c61858630815f 0x34b26b9c6851ae5 0x2a5a78aca931d36) (w 0x1fac1958f1b8652 0x101c5934f858d56 0x3e2618f8db49f0f 0x5847c5c0730211)) (q (w 0x3e3e18b8dd09f1b 0x234a7c8c21b0c41 0x3c6c3f24f938a1a 0x3e5638186ab1cd2) (w 0xaa2578caf111d5 0x36a42944f978306 0x17943bc4f998e2e 0x3e7620c85469f37))) (q (q (w 0x3e7e696824b0c75 0x3ab27d0c207020d 0x142427f884d0032 0x3ab64988f20909b) (w 0x3c3a790c3c506c5 0x8a46904fa38cbe 0x3d7a114c5531876 0x12ba7d2cedd12b2)) (q (w 0x25b431e4fa7822a 0x3ab27d4c33d04b6 0x2b841064ead8d1a 0x2912570c68d1262) (w 0x5dc0bd87ff0bf6 0x3eae0ab88b0948b 0xaa27abc1851ead 0x23c19d4fad8522))))) (q (q (q (q (w 0x3ec607481029f5f 0x399c151818b02d5 0xda45db418b8d0a 0x17341148cfc9ccf) (w 0x10642a14fb38b36 0x135c26f8ec09f6b 0x3ee62ff863a9f6f 0x3eba7ddc03708bd)) (q (w 0x213c45e4faf96a6 0x2d4a427c68b0d56 0x30a44094fbd85de 0x2dfe12e8b7e9f7f) (w 0x3f06384870310f5 0x3dfe19c8f7f0675 0x53a7e1ca9b1001 0x34427e2c50b0116))) (q (q (w 0x152a7e3c4d509ba 0xd742bb4fc98922 0x2d8a7e5c68b0bb2 0x102430f4b6380da) (w 0x3f3e2778cb69f9b 0x38127e8c269011d 0x6744e24fd382ca 0x5ec6964fd58aa6)) (q (w 0xc043a44fd78cce 0x3f4419e4fd985e2 0x10241e14fd18672 0x2a827edc5b70696) (w 0x3f32550c4f3086a 0x3f366ba839b0b6e 0x3f7617a83070e91 0x299421a8d590ee1)))) (q (q (q (w 0xf141b24fdf88e6 0x13a42638d889fc3 0x255c07480ed09da 0x143478a4fe39852) (w 0x3c5635586950e0a 0x13cc3b784091b71 0xa3c1534fe588de 0x2b4c78f8d3e9fcf)) (q (w 0x22e47068371059e 0x37dc7064f1f81de 0x32d40778d770bca 0x37de2cf8cb581de) (w 0x8f403282170415 0xb3469f859705ae 0x3bc14688f70596 0x3fa47d588189fd3))) (q (q (w 0x35fa7f5c1c90af6 0x3cec4714fed886e 0x23dc5a48fe89e77 0x20025a4c0ef051a) (w 0x3fac69f8b491b9a 0x10646884b498af6 0x11cc1928fec9fd7 0x3fb60778d2b1a1e)) (q (w 0x3bd617d8ef50545 0x11da6cac6851b29 0xda41c84fef8092 0xfcc00a83809fe3) (w 0x1441ae85950b22 0x19a435786ad08ca 0x16742a9868b0cbe 0x3fd60b48c749fe7)))))))) (q (q (q (q (q (q (q (w 0xcfa7fbc26b03b1 0xd741d780150032 0xd0c2324ff986c2 0x540078bbd0032) (w 0x3345a44bbd875e 0x14ec4f883949ff7 0xd2c7a0453b87fa 0xe424f8c3950726)) (q (w 0xf845cb4d399a72 0x2e5e23b88e314ca 0x1dc423284091bf5 0x11cc532842d086a) (w 0x3d060a981069bf7 0xe427fec75b06b5 0x3b47bd4fff8766 0x11cc12288a29ef7))) (q (q (w 0x158a5cbcb9711c6 0x208c719802b0052 0x167432782931afe 0xb3c5698efb09e6) (w 0x32d41f183710596 0x22e42bd8e0d124a 0x158e0e480ef063e 0x20a42b18ddf1001)) (q (w 0xc7c6fb4563863e 0x1e7471e87409bbf 0x6b441185f500ee 0x35dc27a859b0526) (w 0x249465a82cb059e 0x158c30a8ddf1002 0x15ec0668819063e 0x258a2b1c0ef1692)))) (q (q (q (w 0x3bc6878fed0092 0x3aac6bf4ddf89de 0x3834695846b059e 0x3fbc7f64df781de) (w 0x2b027f6c0ef1a1e 0x40060778fef82b2 0x2d4a67bccf703b1 0x400e19e83390636)) (q (w 0x34e2802c4db1e29 0x346c4c04d3986e2 0x3bf438a871f0f3a 0x117c2308347085a) (w 0x29e4614849309da 0x260628f8469081a 0x206277ec28d1e85 0x2fc05e857b1302))) (q (q (w 0x20840ac8b490196 0x19142b1882d200a 0x20a43a5881d0faa 0x29e440c49819ff6) (w 0x208441489810962 0x19142b1882d200a 0x3fec3a5881d0faa 0x2d2626f8ebc9303)) (q (w 0x2fa469685130a36 0x1f5438187e518ee 0x26045f4c6950d56 0x20b43a58645103a) (w 0x2d222b1cffb0ac6 0xb94189498189ae 0xd4018809a85cb 0x10d42394b4986ca))))) (q (q (q (q (w 0x3522804c4f3200f 0x2b5c5ba4d49886e 0x29d25bacd7b0a56 0x6b449f500b8246) (w 0x402c5ba500d864a 0x13bc5cb80f30e2e 0x402e06280d7051a 0x26a673c26d19cd)) (q (w 0x1c747ee409b810e 0x2c060798b00a01f 0x27f60c289fd14e9 0x3d5c40d80bd14ed) (w 0xf9c5ce4a778d16 0x340e1b28d02973b 0x29d2808c6891875 0xbf453a5013851a))) (q (q (w 0x135c21f845ca02b 0x5640a650178d16 0x2ebe1468baea033 0x5ec2cc83f10701) (w 0x8a280dc01302ee 0x42a114c5cd0b36 0x106c31c410b819a 0x42c081501d8f9a)) (q (w 0x22c2085c67b019a 0x3bc5d7501f82b2 0x36e62038db8a043 0x32225f6cbed0aed) (w 0x2a5c39183298652 0x40962498460a047 0x19ca813c4350735 0x5e40bd83af087e)))) (q (q (q (w 0x40ae0718464a053 0x40b6355832b1a59 0x29d2817c667146d 0x287e1468d73143e) (w 0x1dc6b9c0cd0211 0x39ac3568ff8a063 0x564818503387a6 0x11941a387f8a06b)) (q (w 0x89281bc6690b66 0x29d4334864f1dda 0x61426d868b14ee 0x312481b86d89ddb) (w 0x3d5c05e8eed05da 0x1172776c4db0d16 0x3e3c4394f578cd2 0x119405e8e2a9f1f))) (q (q (w 0xfdc31c50378d16 0x21f281cc4171e06 0x13fc63b503ba042 0x1bf42d28f9ea07b) (w 0x156c28486010d2a 0x3e7e20b84db0d16 0x40dc81fc34712e1 0x205c446904186de)) (q (w 0x1a2c7d98cff105a 0x3ece26d83d30cd2 0x1f9c6c78f9510e5 0x3b0a821c80b10e2) (w 0x106c3e050458a36 0x411e12d826b0c72 0x136c3e88f93102d 0x11945728ed2a093)))))) (q (q (q (q (q (w 0x3e7c5de843f09fe 0x1aac26d868b1da2 0x3e4a572cd0517ce 0x34cc3ec4bbd89b6) (w 0xb4c57280bd177a 0x3b4e0ab8ac095cb 0x3bc8248ae51082 0x61c1a9856495cb)) (q (w 0x166c529888c9f3f 0x3fe420b86050c66 0x2c7c3348465068e 0x1ffc570815700ee) (w 0x1d2c35b88cf119a 0x155c6a186150d16 0xf4c35685cd19fe 0x10d444d48cf89b6))) (q (q (w 0x1aac71b86d894a7 0x2c7e410828d0d16 0x40942168d371169 0x3bc2348103017a) (w 0x2c7c570860302ae 0x20d43f3868b109e 0x55c0a68820963f 0xfb463b4e37906a)) (q (w 0x7845af863b10e6 0x16cc15f817d03ca 0x3ab454b88eb052e 0x40c05e90451262) (w 0x1f9c07781570d56 0x137c6c341e18c02 0x339410641e589ae 0x199c35789a91dba)))) (q (q (q (w 0x1c72672c5a10b9a 0xb942574ead840e 0x89436c85d50a02 0x136c34586ad087e) (w 0x1794639888c85cb 0x412635c86390b3e 0x153c825cd7f0599 0x11941a3855f0c9e)) (q (w 0x2f406580bf040e 0x19dc0778103020e 0x10fc11285b3209b 0x136c0e4868b0d5a) (w 0x4122827c885046a 0x413c58185d3083a 0x2ef4442884102ae 0x136c6a18ae104f6))) (q (q (w 0x17946398838977b 0x412635c86390b3e 0x107411286af1dba 0x1a2c17287230ba6) (w 0xb9641b87d909b6 0x54c0aa8c750f71 0x16cc280904d209f 0x1a2c356843f044a)) (q (w 0x1f6457082350392 0x414641b84db1a86 0x1c8c2e9841d2091 0x2b8413d883720a2) (w 0x136c1728d430fb2 0x20e418b8e2085cb 0x180428486950dfa 0x1bf2710c8410ab6))))) (q (q (q (q (w 0x1804427850905c6 0x412626d868b11e6 0x5a43e680cd1f19 0x4124416850b1e06) (w 0x2992710c4db1c42 0x1d1c5778377093e 0x17dc3ce87a70f3e 0x2ee446583530696)) (q (w 0x19dc2a7836f0abe 0x167c7c98885111a 0x181431c863b0b66 0x1854570823504f6) (w 0xdde6a1841707ae 0x3c0c0a2838507f5 0x180428486fd0d2a 0xddc00987ff0ab6))) (q (q (w 0x105c26d84691c42 0x1a2c62d8d02828b 0x3394819437789b6 0x3c8c1498d80870b) (w 0x61c1668d5b10ea 0x29960da854f16be 0x31a2681c4e71175 0x2992710c89b0c9a)) (q (w 0x40844444a6581de 0x6d41b78e029e07 0x10b469b8a92a043 0xc5c05e84650cc6) (w 0x3bc3458db50b2e 0x139c74d88889a6f 0x10b462c84731472 0x20f44408157209a)))) (q (q (q (w 0x16cc26d868b08d2 0x28e611a80ef1a0a 0x11cc51d84e71d39 0x21441e68465085a) (w 0x341434586ab09b6 0x40c0a98f129d37 0x136c3458e9b017a 0x28e651c89309d37)) (q (w 0x383450183171dad 0x198c2324e9d81de 0x3c4e05880e28cc7 0xdda6b9c1571ae5) (w 0x2743da50498cd2 0x414e1d78342a0a3 0x2b82796c5091e59 0x17fc7e390559a86))) (q (q (w 0x11da82bc7df0bfa 0x3a760778e9d09ce 0x3442497c1b5125d 0x410c41050598ba6) (w 0x20dc33d892ea087 0x3da441c505b9006 0x3da65f386ab20b6 0x40b41a386631371)) (q (w 0x1a2c2d986d30abe 0x3edc1718cce8cc7 0x2f433188bd0c66 0xa7c1768f6f0b2e) (w 0x3db2171c7d10cf6 0x3edc331cc89208a 0xb8c47586d90baa 0x287c3e88c730bca))))))) (q (q (q (q (q (q (w 0xb8e355868b0a9e 0x28744dcc3171a75 0xdbc0da8dd10ef2 0x15ec2d282e3101a) (w 0x146c2898acc85c7 0x333e80a880e943f 0x146c28990151d81 0x2f9c3558ccf18ee)) (q (w 0x21f450f8c76999f 0x2f9c355828d199e 0x2d4c723871c943f 0x194414782910056) (w 0x61453a881b0546 0x3da41718a1e851f 0x363c7ca88388523 0x20dc40187d91032))) (q (q (w 0x13a452942e38522 0x1dec2fb879d0e8e 0x31cc0dc815f1656 0x1b8430a854f145a) (w 0x146c7be4a1f8cee 0x2a5c1948eb894a7 0x294c4698ec309ae 0x2f9c35587ef104a)) (q (w 0x406c7ca8be88653 0xca434a8c770bf6 0x1aac3458469143e 0x135c28988d28653) (w 0x208c7c28c89159a 0xb8c5f383290fd6 0x228a148c2912086 0x2874455889b058e)))) (q (q (q (w 0x202c234881713aa 0x29ba171c67b125e 0x1854407888d2016 0x21ca194c29f0ac6) (w 0xa7c17183290ac6 0xca641b82e38522 0x287e1469015102d 0x294e1ff876f16a5)) (q (w 0x294a53ac24111f5 0x21142958d7b15ae 0x2214277827702be 0xca41718871101a) (w 0x32c08142e38522 0x3bc6ef81590653 0x56408348459bda 0x2a5e13e802e94a7))) (q (q (w 0x40044224acd83fa 0x1ee2422c2911082 0x211441a4be9881e 0x9047cf893a908b) (w 0x228c3778ddb0c8e 0x13bc18f88ef1a92 0x333e400882d1277 0x2dd444d82410f65)) (q (w 0x3cc45186ef1bb6 0x2754492831f02be 0x3f623d9c469102e 0x350c5708d8b046a) (w 0xffc25884b70ede 0x57c29585291af6 0x377e7ec8d8a9a87 0xcea196c4070659))))) (q (q (q (q (w 0x377e6ef831d04ba 0x13b4274832d0ede 0x24ec3ff815f1a86 0x19dc30a8ccf0f66) (w 0x2b5c3b78a868f67 0x1a8c44d89749277 0x1ecc422489b886a 0x3fda171c29105c6)) (q (w 0x2aec7d747b380ea 0x2a6c08380ed1c7a 0x55c056880b00ee 0xa4442282e310f6) (w 0xa46800880c815b 0x21c2171cfd90679 0x234a056c0ad0522 0xa465f387d91dc2))) (q (q (w 0x135c7708ec32045 0x1f645f386ab0522 0x2116045802e8523 0x1aac64490451e35) (w 0x2aa45d285f6950f 0x72c50a4ba58f3a 0x24ea0e5c67716ba 0x333e2958d7b02da)) (q (w 0x33ee55d8fb119f5 0x33ea171cb5305c5 0x9dc1718cfb9ef6 0x37b680c88189a87) (w 0xa466f682911081 0x2c046a483231ef1 0xaac176867b051a 0x13bc1e9869b0dda)))) (q (q (q (w 0x9f45f44ded8522 0x56429583fd0c72 0x37b43ec881920aa 0xf4c34d86e90bca) (w 0x32dc14884ef0b9a 0x2b4401829109de 0x23344ea88ee8523 0x2825f4c69b08d2)) (q (w 0xdbc4b84ded84b6 0x18e278dc88d1d73 0x14ac19e83fd04b6 0x1ba42f281651ed3) (w 0x2fa478d84ef1edb 0xa7c1149037068e 0x1854345874b0d6e 0x19a42e68cff0aae))) (q (q (w 0xaac17683d30d36 0x286415a846497d3 0x9ac80e42b58d16 0x3fe4302833d04b6) (w 0x1ffc82a815f056a 0x185435b88cd105a 0x19a467f85cd0aae 0xaac17683d30d5a)) (q (w 0x1a6c2e68f6c919b 0x13bc15582ed07a6 0x23363a58be9119a 0x3edc0af85b11911) (w 0x97408545b1902e 0x57c1768a19867a 0x16c646682ed0b62 0x205c0af82fd1431)))))) (q (q (q (q (q (w 0x173434585b111d6 0x16c646684b10f9e 0xce412d831719d9 0x20b475e8601067a) (w 0x3da250cc2ed0b9a 0x24c430183391086 0xbb42e68b03075e 0x18043ff89309087)) (q (w 0x25b431c4be98c0a 0x2fa4676c33d04b6 0x12c42e68a191086 0x16c417684df09ae) (w 0x101c47d4843919a 0xbc4294852d09d2 0x8d43028ced0602 0x2fb41eb819f041a))) (q (q (w 0x19ac3ff8b03105a 0x28dc3f688eb0cce 0x1734345815f1086 0x233426f84d70962) (w 0x233425887cf0b62 0x2a1a148c0ad0522 0x3e3c64445b18fce 0x7942d888210452)) (q (w 0x18543458e8d11d6 0xa4440580ad0b9a 0x1f3e13e820c8b63 0xa7c114904110e5) (w 0x19a4148880b0d16 0x27e2421c0ad07a6 0xad47fc8605208e 0x1ab442188211262)))) (q (q (q (w 0x2b42e683d30cd2 0xa4441a880b0fce 0x2dfc085484385da 0x202c410815705da) (w 0x106c566410b906a 0xcf40a9815b0f82 0x24c43029047011a 0x210c26f81e50216)) (q (w 0x1f9c05685cd05da 0x16c443d88351016 0x193c443410b8522 0x21cc1b78c690b0e) (w 0xcf482385e50bfa 0xc846f048438cf6 0x35d41c983910636 0x179402e836f0dd6))) (q (q (w 0x166c31c80a110e6 0x8341078bad0506 0x1f0420d808b159a 0xbf4421815302b6) (w 0x2861eb87e70b9a 0x56c3e0841b152d 0x23418f833b02a6 0x67c1068605208e)) (q (w 0x794050882117da 0x199c335869b09be 0x42c51b87ed0556 0x202c41a85b110f6) (w 0x2b42e682910fce 0x103430f408d8d16 0xbb44fe88368143 0x29c42d988031032))))) (q (q (q (q (w 0xbb453b8836815b 0x1b5433488031032 0x2dea056c68b015a 0x72c41c410b8196) (w 0x56e2f286090c42 0x2044148c4e71da9 0x210445e85b302b6 0x20dc3ec8ae1107a)) (q (w 0x20f40ac8e0482b7 0xc44401815b0b63 0x1bf2056c08d015a 0x404c40c415b8c1a) (w 0x3b52421c2ed106e 0x2102306c60d1dc2 0x1c8c498860d1c62 0x200c42187d9107a))) (q (q (w 0x2b425884d709be 0x2f480f40ad811a 0x391c062871e9087 0x2ccc1d9864d0736) (w 0x6143dd87f90ac2 0x32c23ddc4e909da 0x1ee4045809d00ba 0x56429683fd0826)) (q (w 0x12c426b82270e46 0x1b641e885df0462 0x20f442086ab11d6 0x1a2c81244138d16) (w 0x11a436c86691086 0x104c7e780ad0d16 0x20a2056c08d015a 0xa3e1368881051e)))) (q (q (q (w 0x104e42883b10ef9 0x9a435584ed09d2 0xa3c40988171f7e 0x1fe619c833d0d16) (w 0x9a420284b70ef9 0x61c5bd48879026 0x6dc5ae810907ba 0x274444805d0396)) (q (w 0x16cc1ea80891cd2 0x1aac45e84b710a2 0x220444b89310cee 0x221c1368a4f0fee) (w 0x14a42958d7b07fa 0xcf412d83390d16 0x23405682ed0ff2 0x9a43558412910f))) (q (q (w 0x2222209c813102e 0x39a42d985e50396 0x225c49888bd0dfa 0x104c13687f71102) (w 0x221c27384ed09d2 0xcf419c83170ff2 0xbb404680ad0d16 0x23ea0e5c0ad02be)) (q (w 0x204c134840b0632 0x56c49844138472 0xa3c3fb889717b2 0x13b4274841304da) (w 0x14a4296831709ce 0x57c176833d0672 0x72c25884d709be 0x1dba0adc08d015a))))))))) (q (q (q (q (q (q (q (q (w 0xcf47e8861b1aea 0x72c49d88128397 0x9dc2958d7b02da 0xbb40ad815f09de) (w 0x3f620adc08d015a 0x72e19d833904c2 0x13a4205876f1d5e 0x83c0af85290a5a)) (q (w 0x12c47db85df07ae 0x1aac47586d907a2 0x311a147c8130d16 0x11a4409828f13aa) (w 0x363c34a8888851f 0x2f459047f98df6 0x1cac1dc810f0262 0x9741788fd911f6))) (q (q (w 0xc5c19d833915a6 0x13a43dd88290ff2 0x83c11583d709ce 0x177c5ec85290a5a) (w 0x16cc1e884b109ae 0x19dc35588eb0db2 0xa3c3458881112e 0xee63b78fd88263)) (q (w 0x16cc3108245096e 0x35ec25884050db6 0xcec19e85290a56 0x1dbc171440584da) (w 0x3a8c310840b048a 0xb8e13686db0b66 0x13b4274840b0ef9 0x23ec12286208e57)))) (q (q (q (w 0xc0439547bb958e 0x13a417184b10a5a 0xcec16b840509da 0xa3c098826d067a) (w 0x333c147413182be 0x57c09884ef04ee 0x2b604680ad02b6 0x23ea098c08d1079)) (q (w 0x8ec132831305aa 0x14b430f8625098e 0x31438f8a9e82b7 0xa342cb8b0101ae) (w 0x13b4176815b018b 0x11bc6c840d789d2 0x35c40c415b8ef2 0x17940da815a81af))) (q (q (w 0x83473482911072 0x16cc06b830f0fb2 0x30a4420884f117a 0x31206bc8030262) (w 0x14a4274852d05da 0x1c8c3068930818b 0x210406287d91032 0x35c25884d709be)) (q (w 0x3160ac88030262 0x1a2c35584e10db1 0x21040ac80c50262 0x31404685b0818b) (w 0x1a2c7ab86d8818b 0x4c65e887d481af 0x3bc6878acf0679 0x314176815f1026))))) (q (q (q (q (w 0x158c781415b811a 0x17946c9428f9052 0xcac73486fd1112 0x139c077828f1262) (w 0x204c3fb889702b6 0x226c3b7415b811a 0x14ac6bd808f02da 0x13bc19e82630672)) (q (w 0x56c0af881305da 0x22f20adc0c5011a 0x179429684b1160a 0x13b427486fd0826) (w 0xce418b8c2909ce 0x3140468817067a 0x2adc702815b05da 0x57c0ad82ed018a))) (q (q (w 0x2f447a415b818a 0xb4c147901f1ea2 0x204c3fb852909ce 0x1aac36c815f0962) (w 0x24ea147c68b112e 0x14ac0b68d7b04ee 0x56c147881309de 0x57c062808d015a)) (q (w 0xeb436c416d818a 0xa3e34588170d56 0x12c43108d3b0a51 0x1aac47586d90b66) (w 0x25634580948523 0x13b4274840b0f75 0xb5625885290a5a 0x20b416a88430129)))) (q (q (q (w 0x155c35b8ce70602 0xc5c1488ab705ae 0x57c345826d0676 0x56c06280ad051e) (w 0x3140b68fd302da 0x2b613689f8812b 0x21dc17688351016 0x321a062c095011a)) (q (w 0xcdc2f2815b862e 0x20d413682fd0c42 0x16cc04688771016 0x1aac36c81e511d6) (w 0x254062868b10f6 0x24ac18b8d0282db 0x21cc34a86071bea 0x83c35580ef14ca))) (q (q (w 0x21dc40588710bbe 0x23ac1e885b3011a 0x1a2c35586d903ca 0xcda147c095018a) (w 0x8c0c8415b82b6 0x374c3a281d30e62 0x24aa148c5eb036a 0xa4443986950a36)) (q (w 0x17940ad830105e2 0x155c41a826d0c42 0x21dc405816d051e 0x79447585b3011a) (w 0x1a2c43d86ab0db2 0x3582062c095018a 0x179c6c9415b9bd2 0xa3e04a883482db)))))) (q (q (q (q (q (w 0x2dfc19e8cfb1fb1 0xa3c062826d02ae 0x254405808d10ee 0xce41348eae811b) (w 0x7c0844095867a 0x1ac577401f8196 0x41c0318b7a818b 0x272a031caef0206)) (q (w 0xdd4465428f80d6 0x18c1cd42918bd2 0xb560448acc80c7 0x13a4553832d00c5) (w 0xbb4557406389da 0x9142fa42e3956e 0x3f742cb43758dd2 0x15cc2a985a6880b))) (q (q (w 0xd1c2d9817d0aee 0x1d4524862503b2 0x1c443ad426f84de 0x26e79e809a8827) (w 0x138627484b70a51 0x98428dcfd90129 0x177e09488268b63 0x14ac29484b7153d)) (q (w 0x2547738fd88bd7 0x3f7a395c76f0c1b 0x3c442d47bb86d6 0x1d1c1208c1281e3) (w 0x3ea23fccc73145a 0x209e51b84b105da 0x17343558cff0e06 0xe3c012835a9087)))) (q (q (q (w 0x1684421484f8726 0x221e1d1872a90b7 0x11da44dc36f1d39 0xcb46d4852b0716) (w 0x8405f8717117b 0x3bc0818107040e 0x11ac2c048cd82b2 0x942b348f58c9a)) (q (w 0x3347f4493b8046 0x17344138cfe93ab 0xf142b748278d56 0x115433943c98792) (w 0x1a547af830f052e 0x9ec7dc44558d56 0x33473149f9a0aa 0x3d4c08449fd905a))) (q (q (w 0x292681088389433 0x24bc4104a4f9006 0x2996439880b10e2 0x208a50fca1f1109) (w 0x29de40088251b1e 0x3bc74e8cd5143d 0x40ea50fc80f06de 0x1c2453b8a1f1dda)) (q (w 0x287e4668a7114ca 0x29961b78ac91f81 0x2334439808d1016 0xdbc18f8e0c94ef) (w 0x2b9254bc80f150f 0xb4c54782ed1a2a 0x29dc547c70909b6 0x3a3a50fca4f143e))))) (q (q (q (q (w 0x21cc046880b14ca 0x3c447fc4a65919a 0x107481b8ebc94ef 0x139c81c85471ff2) (w 0x54c66688ef04b6 0x3124176831f0672 0x19a4356869b0e12 0x136c34585cd044a)) (q (w 0x299450f87091f66 0x54c81c4aaf949e 0xc7c666833904b6 0x233c15a8ff90e12) (w 0x19a43568a4f155e 0x1c24624822505da 0x287c2e68a6509b6 0x55c54d42b58d16))) (q (q (w 0x1c7250fc0bd119f 0xc6c5a98abb1f62 0x29960ab8339067a 0x23474885e70ef1) (w 0x2abe466836f1016 0x2b364398d8f10e1 0x5f422f86cd0ae5 0x3ae424981d9068e)) (q (w 0x9b45668077143e 0x2344058877155e 0x169c466846910e6 0x3346e6408d856a) (w 0x3a7454b8816943f 0x2a5e527902106de 0x41c1ad8aef0ec1 0xecc3b0c157154e)))) (q (q (q (w 0x2abe03b8eb903a2 0x204c4068915102d 0x2a5c382836f2042 0x22ca566c08d056a) (w 0x179c6348647063e 0x2aba567c813102e 0x2b3c1b785570e96 0xad454b8acd0e0a)) (q (w 0x23ca54bca4f011a 0x136c345888d1c3e 0x3f947ec4aaf84da 0xcf45bf81071a86) (w 0x1dc13683e302ae 0x293c444887d155e 0xad40468a97101e 0xff40a98cc4955f))) (q (q (w 0x16cc1768ea3067a 0x1a2c682870511e6 0x365a566c26d09b6 0x3f62567cea3184a) (w 0x2dfc74b8ae19576 0x55c3b08a9b067a 0x7640be8acf0812 0x155c566888d00ee)) (q (w 0x203c444826d155e 0x169c0468a4f152e 0x34a2046c2b50e96 0xb0a15ac705205a) (w 0x34da161cd770dca 0x136c34588f305da 0x3a6a372c8cd106a 0xf34372881901de))))))) (q (q (q (q (q (q (w 0x1a2c3558d0510a2 0x1b96466883509b6 0x2ef23b0cadd1475 0x29320a2c709028a) (w 0x78471b4a4f8422 0x3f0443d8b1f03ca 0x78646688710d16 0x2df254bc15719e9)) (q (w 0x2aec28d4aaf80da 0x23ca566c1571a66 0xe1478c4a399472 0xe1630a8d6309b6) (w 0x2b3e50182c70b0d 0x20d21c2c7090709 0x6e45664add919a 0x3bc43a8e03160b))) (q (q (w 0x3a744204b1f86de 0x22ac3738a029667 0x3a441b78b3296fb 0x2df47064b33919a) (w 0x2eb61b78b7d81de 0x1b41c84b339666 0x1dfc38a834d177b 0x10d41f284f91aa6)) (q (w 0x21d462c8a0308ee 0x2f465dc836f01de 0x1cf438a8abb1375 0x23345e84bd98e72) (w 0x2752543cb33150e 0x2cce543808d0392 0x55c11a82b52099 0x16cc59988251262)))) (q (q (q (w 0x1a2c4468d0511e6 0x136c3f7808d0392 0x20e443e88cd10e6 0x3b40c542b5950e) (w 0x33417e8c610642 0xad443e8157152e 0x19b25f4ca871072 0x1f1402e842102d2)) (q (w 0x41540ab8dfd020e 0x19b626d87ef0e12 0x1dc4097812b1fb5 0x1c7438b84f31fa2) (w 0x8405f80651fbe 0xf8c0ab8d33020e 0x3bc43e866d1112 0x20e415a8be9104a))) (q (q (w 0x23345438873011a 0x4be7d08acc8257 0x24c40ab823501de 0x22344798b33104a) (w 0x222426d87ef0d16 0x2334439812b070a 0xad65438839011a 0xc7c56688b91df5)) (q (w 0x19b60ab810700ca 0x20e415a87c581de 0x23409583851112 0x2364668a8710e6) (w 0x163c2c880590701 0x377c5a38aba8257 0x2a1e0778ed2856b 0x2cce56e88cd1016))))) (q (q (q (q (w 0x11da5f4c5630119 0x81c56647bb8f76 0x3bc43b81071dce 0x2ccc56e815703c2) (w 0x2bf46fb41e1919a 0x55c458833b0196 0x2342bd831f15a6 0x2ccc56e81e10392)) (q (w 0x2fb618f8cb483c3 0x7843848ae517d1 0x41c273904e95cb 0x18544018077172e) (w 0x2e5c0658dcc972f 0x2342bd8ae51006 0x2b960f080ef09b6 0x2b945f48a8f03c1))) (q (q (w 0x2b966e68802951f 0x3a440778e9b1081 0x304e0f08be9119a 0x38cc47d8265043d) (w 0x48408c8aa11fb6 0xc8c0838123024a 0x1dc6e683e3064a 0x20dc41e80ef196a)) (q (w 0x16a40468c131006 0x2f4572421f951e 0x1a2c802881695cb 0x2d1c38e8d8a9827) (w 0x55c69980bf0196 0x9b45764c139826 0xadc44b881702fa 0x136c60982ed11e6)))) (q (q (q (w 0x2fb4609c68b1da2 0x2fa404682d301de 0x87c54785a903c2 0x2aec4dd871c951f) (w 0x309605e8faa9377 0x27e210fc21f151e 0x136c3ec82e5082e 0x23410f859f17d2)) (q (w 0x512172c1e10e12 0x23410f859f148a 0x21020a2c1e117d2 0x233474882e50dca) (w 0x1b9c2f78df68dcb 0x81c7f6871f1f9a 0x40c0838021017e 0x2342bd80ef07c6))) (q (q (w 0x1b941728837107a 0x3aaa4fcc21f0392 0x3f6c1cd871f1a72 0x48408c80bf1542) (w 0x48607f80cb024a 0x3f3439f80050e3d 0x81c0368fed0dce 0x3bc1f18f1f020a)) (q (w 0xf8c4fc8121151f 0x15ec3458837107a 0x7240f084db011a 0x48637282e5043e) (w 0x2f441b8a8f1079 0x15ec17286e50242 0x48610f81c9011a 0x2342cf8bed0289)))))) (q (q (q (q (q (w 0x7c20a2c121043e 0x225a159c1ef0566 0x136c34587f71472 0x87c0e48be903c2) (w 0x55c0974145828a 0x1a54693412f81de 0xc7409741e18d56 0x34cc1308dce85cb)) (q (w 0x4840a2812f05ca 0x9a42fa414581de 0x1cfc66687410f4e 0x32e40de82ed0e72) (w 0x12414582930482 0xb3c1658d7709ea 0x2fb418f89251c1a 0x15ec34580ef028a))) (q (q (w 0x87c0e48be9011a 0xc5c65e41458242 0xb964dd8748843f 0x4860908c250289) (w 0x1b720a2c6cf1ee9 0x1b9633586711906 0x1cfe36e856d057d 0x3bc4fcc157020d)) (q (w 0x115634584549473 0x15c422a8bed10f5 0x2fa4797819b1db2 0x2ccc2ce89a915ba) (w 0x154c466868b0fce 0x30d2547c08d0242 0x10646cb8723068e 0x139c2a383fd083e)))) (q (q (q (w 0x2e5c41e83e31bf6 0x54c3dc90051082 0x37340838dfd0196 0x1a2c401807701de) (w 0x23454784db0af6 0x93451383909667 0xbc1a386650492 0x1a2c7e58577057a)) (q (w 0xec43b84a278aa6 0x96c0d9802f0e2e 0x289c0be81d903aa 0xc4436789310112) (w 0x2c8437282ba805f 0x1ee4550802f0577 0x32c0a981250232 0x41c6fe853b017e))) (q (q (w 0x1dc07783e31b9a 0x3a4440182d3107a 0x23343458b330e12 0x4845478be909b6) (w 0xbe3ec8ae5011a 0x3e8a08ccc1d1825 0x3c642cd85cd1ee2 0x3bc08c43118aa6)) (q (w 0x2fa404682d302ae 0xc4208cca8f005e 0xbb449881190e12 0x2fa426d8121011a) (w 0x1a2c16982bb151e 0x4845478be909b6 0x1f4208cc02f184a 0xbe0178119150e))))) (q (q (q (q (w 0x3b9208cc26d1201 0x224159809f00ba 0x37f43dc827902d2 0xc3c498805115c6) (w 0x9340f742b3868e 0x1441068a3d115e 0xa6414b87930577 0x3bc15943118cca)) (q (w 0x154c2ce89a90e7e 0x7ba159c7d91db2 0x1ee402e81530136 0x3bc6fe8d3f1162) (w 0x37c3c98ae30382 0x182c18882b3017a 0x3f541c287d9107a 0x3f2c26d8ed91352))) (q (q (w 0x154c0cd85710b66 0xbc5f4859d0d16 0x26e0468121151e 0x16745f6812f112d) (w 0xcfa097c931046a 0x199414c82970576 0x3fcc097873e8567 0x115404d84db08d2)) (q (w 0x2a3c1c2868b0ae2 0x2fa40cd8ed90566 0xbc2ce8fd51352 0x309404681210aa6) (w 0x3cb4814412f8136 0x2fb43ff86ab0d2a 0x1674345809b025e 0x2fa42a9819b1f96)))) (q (q (q (w 0x2340908a8f005e 0x23638d874c805f 0x59c5e7409b84ea 0x3a8c2ae81d88243) (w 0x4be206826d1502 0x2f5a0b3c31f102d 0xd3c7c142b3869e 0xc462608f548577)) (q (w 0x115621e848f0905 0x120a29dc5fd14b1 0xe0c246455d8cb6 0x1b3e48f844e8c17) (w 0x3692372c0d10e2d 0x16cc5fa473f835a 0x14042698542915f 0x247e2858fb4919b))) (q (q (w 0x171a1e0c3c100fd 0x16d43104a27877a 0x1cfc54c82cc94b3 0x2a3e14680c101a2) (w 0x16442c780590389 0x29ce3828a7295cb 0xe841d387b1084d 0xe4c1b589f08f63)) (q (w 0x215c08480bf0196 0x1ef42138f1900e6 0x125c1d3874b005e 0xff426a86ad0742) (w 0x4ec51f84849667 0x1ef442980731216 0x5a459983fd0f62 0x13542a0854502a6)))))))) (q (q (q (q (q (q (q (w 0x28fe0678f8a8f63 0xe0c12c80130419 0x33c4242869903d2 0x28fc3df41e9874e) (w 0x18b431481e9147f 0x4ec09f813d084e 0x2ccc1d083a7022a 0x15140b487b102a6)) (q (w 0x1b5436c822f0a82 0x28fa09fc6ad09aa 0x54c599813f1216 0x15042a281690f62) (w 0x121c51f413f89aa 0x195432d84af0276 0x5a459987b1027e 0x15140a985410d5a))) (q (q (w 0x1954243413b89aa 0x20c40178832827f 0x41c5ea839283d3 0x18a61768596884f) (w 0x207c34580cd0db2 0x18b626a86ad10a6 0x20740a6815317c9 0x53626a862d005e)) (q (w 0x18b609d802f0921 0x42405e8a4308c9 0x135421f87bf00e6 0x19456647b187fa) (w 0x53c0728a3f820e 0x2244358339062e 0xbb42a387b11fea 0x135411a81570db2)))) (q (q (q (w 0xc7c43740898d5a 0xcf4138886b1d86 0x2240b487bf0672 0x1b643f1893105da) (w 0x214c35684d502ae 0x53455981e90c5a 0xc7c43040898d6e 0x53619c831715b6)) (q (w 0xbb417e86450db1 0x20c20a6c831029a 0x224247814d02ae 0x22609d84d50d5a) (w 0x208a0a6c03f0211 0x34ca316c973189a 0x5ec33947b1819e 0x269c0844a4382f2))) (q (q (w 0x20743a5881e9667 0x2f3e03987bc972f 0xbc5ebc74b0f1d 0x3400987e317cb) (w 0x14040444be9802e 0x38540718c8e8113 0x762609c43d091e 0x61403b89cd046e)) (q (w 0x30d61a78b6e83b3 0x1b6c22885b31285 0x34424a1c28905da 0x2e42623c7db0e96) (w 0x541c14c618d2e 0xbd42bc4c8387d6 0x232632a88c88af3 0x1572643c4fd0275))))) (q (q (q (q (w 0x19ec40e455d8caa 0xc3458b4c898cf2 0x18fc3634cb1860a 0x17b437746c58d8a) (w 0xdec68b4cb989e2 0xc2c6704cc58c0e 0xc0c1798d78999f 0x2cf458c874499cf)) (q (w 0x1a5c2828de299db 0x42401f835499eb 0x1c321aacafb0206 0x1c3636d86dd0d56) (w 0xef4605806d1501 0x103430f8d6b0b7e 0x1646e245bf89d6 0x136422e4cfb9d06))) (q (q (w 0x3e02682cff91a07 0x167c7994d118612 0x34a62d986c49a4f 0x113c01f802514f9) (w 0x34de081810908a6 0x41c02080430b09 0x1046c04d39965e 0xb3c19481070526)) (q (w 0x34ee56a8bfd0596 0x199633286710905 0x350e1a083430905 0xc5c18f8cf50f41) (w 0x364e385863c9b1f 0x20ca60bc59f182e 0x37860f48da58e96 0x172a137c41104dd)))) (q (q (q (w 0x2a926f1c3e70f32 0x5844f4440b8816 0x192c457857293d3 0xbfc15182a702fa) (w 0x1d2c0178854915f 0x337e33a8cde954b 0x20744b98d971001 0x14542878ebc9bd3)) (q (w 0x207c0178b969beb 0x2d7410a81d29bef 0x17348084dfb8302 0x10f43458a429c07) (w 0x96c60087d09c0b 0x10346c28cdd0726 0x11c2600c17702ea 0x3c3270fc4350932))) (q (q (w 0x18744274e318776 0x1aac7024e338b6a 0x234646884f69c6f 0x1faa630c50518c1) (w 0xc7c6bb4e478b3a 0x3a3635890289cd3 0x3862747c26d14b1 0x22aa70cc17b02ea)) (q (w 0xdb41c74e91858e 0x1a5c71b4c0d981a 0x1a6c34b8a429c6f 0x3a760af8c1c9d37) (w 0x3b0e3558703146d 0x5d434485cd0aed 0xf7c47d4ed182f6 0x6ec1b985869dab)))))) (q (q (q (q (q (w 0x3b96219844e9dc3 0x182a776c4e70905 0x1bec37e86690c02 0x264c227460b8d2e) (w 0x5ec0ba89ee9e07 0x15dc34487fa93df 0x5ec0ba85b30d7a 0x1aac58e87a89e1b)) (q (w 0x1ffc37e870f17ca 0x5c00685e50dce 0x3c6e18b84e70026 0x183c600899b1c8d) (w 0x1f7c4f383d707be 0x1aac34b8e370e02 0x139c10186150ffe 0xc5c0b28c290932))) (q (q (w 0x187c1df8cdd0fa2 0x2f943d48a79081a 0x80e0098017001a 0x148a600cbc5011d) (w 0x1fac34785770632 0x1fec26085b50f1e 0x16cc1df8c010406 0x361430f826904c2)) (q (w 0x5ec0ba86151e36 0x30a424c840d0a3e 0x5c0068a7902ca 0x2c2c47d42038026) (w 0xce476284c50d7a 0x984134849902ca 0x38fc08445239b86 0x266c3ef4b0b8206)))) (q (q (q (w 0xd1c7868e370f0a 0x13c404b861f0ffe 0x3400b83e507be 0xee2600c40d0026) (w 0x2f943d48c01098e 0x370c13085230ff6 0xce46148a790932 0x1034009800d002e)) (q (w 0x9ca101c20302ca 0x80c3ec43b9811a 0x148e26487dc8407 0x30061d383a11d19) (w 0x22861a485bb1141 0x2f72723c4c90d89 0x19d44c74bdd896a 0x391e1768e46931f))) (q (q (w 0xbdc06880c11b01 0x24dc6ca8d110366 0x1a140c281d9139a 0x278a4e6c28d00ee) (w 0xf1c2a249e38a0a 0x7fc18a81309b2b 0x363c19c41318412 0x1c740e54e8d85da)) (q (w 0x1b46c780e70397 0x1ea40818109007e 0x4c00b800d17ca 0x2f410187e702ae) (w 0x1a340ba8179057e 0x3400b80130f26 0x1ea43c981571d1a 0x4c10187e717ca))))) (q (q (q (q (w 0x3c0a6c7c00d002e 0x14fa746c675019e 0x134c2a24f0387fa 0x8246c783149e1b) (w 0x309415f41ff83fe 0x1a4c0ff817502f2 0x5c006874b0f1e 0x1e3a104c7d90026)) (q (w 0x2f406782bf0d26 0x4c0068179002e 0xc7c3ff431582ea 0x40c63d80e51496) (w 0x80c3f3848f087a 0x1e4c0ab8d8f0ff6 0x8243d481ff062a 0x80e00680170026))) (q (q (w 0x133c104c9931411 0xc5410187df1413 0x1fec0ff8793060a 0x4c00b800d1b1e) (w 0x80e2008a7c83ff 0x1a7418f89671999 0x333c3fd43158cea 0x3400b801317ca)) (q (w 0x5c00681ff0f5e 0xbf42cb49678026 0x3c6e64087929b1f 0x340ff87af0fbe) (w 0x1e4a78fc013002e 0x3c7c71b87fb191a 0x7fc3d789670f52 0x259e00b800d0026)))) (q (q (q (w 0x241625889050abd 0x2a5a646c0eb08cd 0x259c3ff8793063e 0x5c00681ff0f5e) (w 0x146424641ff8026 0x2541818eae92cf 0x394561878e952f 0xd042828d6508aa)) (q (w 0x1a5c0ab81ff0686 0x30a424a8eec9587 0x55c34b83430682 0xe7c1d28ac31b0e) (w 0x3bb622381ff0756 0x40c61480e51519 0xd0419f8b43017a 0xeb61d681ff0686))) (q (q (w 0x2b0c6c3869702ae 0x7fc1d5839f074a 0x3bb43c7868b151b 0xf9c2648b149ddb) (w 0xcec134833905e6 0x361c33a81571dce 0xeac1cf83a51586 0x2c56776879b03fe)) (q (w 0xe94561858b1b0d 0x162e0ff83ab073e 0x1d2404a82691f21 0x41c02080c30e3a) (w 0x3bb6166832918ca 0x179477683ad0f1d 0x1a3433987010516 0x3942c5879b0d56))))))) (q (q (q (q (q (w 0xc7418c8519091a 0x55c1a18341068a 0xe945618d870d2e 0xc5c0ff83ab073e) (w 0x22743c743ad962a 0x1ebc0ab8a8d162b 0x1a2c58a4a8d875a 0x162c3cd8157151a)) (q (w 0x259c07283ad0f5e 0x1a5c0ff83430682 0x1bbc4e08d86875b 0x16fa2c5c4e70a0e) (w 0xf7c27b88fb0ef6 0x12843a485810f06 0x2e64325863f0c8e 0x179c4898cc31166))) (q (q (w 0x162c24686990f56 0x9a41308d3b01ca 0xeac18f833b15aa 0xd0c1cf83a50682) (w 0x1e840ab846903fe 0x132c45043ad875a 0x16fe03982728b17 0x22ce06180d30e39)) (q (w 0xeac1d283ad0e45 0x346a4b3c1ff073e 0x27066088c2b09e2 0x2a36247868f08c5) (w 0x16542c782530c21 0x1d3c4e08272962b 0x187c10a874107ce 0x1dc6ec49c19b0a)))) (q (q (q (w 0x30ae247845c9733 0x1212776c69308b9 0x1e343c04f1f892a 0x3cbe58b85968f03) (w 0x279418481891d91 0xd3c6cf41898d0a 0x124c271845c8d0b 0x1d2c3c78343067e)) (q (w 0xe944b387db17ca 0x138e0ff83ab073e 0x2d2c6cfc64b1ea9 0x12c45a5c30b019a) (w 0xd0c19f829f2056 0x2f943cd874b0f1e 0xe7c1d289670fb6 0x1f6a799c1ff0756))) (q (q (w 0xe7c1d28967175a 0x23ea79ec1ff0756 0x12f417c830d1e3a 0x16d478ec84909a2) (w 0x1eac76c87851392 0xcfc34e83e31e7a 0x259c3ed8be50f36 0x7fc1d5839f074a)) (q (w 0x2f409488b09e7b 0x212425884651163 0x1d2c3c783431392 0x259c3ed8be50f36) (w 0x1e141d5839f074a 0x3d460ff833f1db2 0x8f41b58f090379 0x22e47558c59059a))))) (q (q (w 0x192434f8c0501de 0x1e147a8864b0c8e 0x1e6c19f87ab1db2 0xe944b387db17ca) (w 0x1d640ff83ab073e 0x3d4628f8bd09e13 0x3ccc3d78f3d1e12 0xe944b387db0eb2)) (w 0x138c0ff83ab073e 0x1e13 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1324114371378741267),(3,220453289377796),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,32987496529925),(23,16980287575),(25,66800826099900788803485832),(37,999917878961578119),(40,1040433780048076967),(43,9076770979996205637767),(45,7305658333200229924999),(47,17593662578695),(49,436901396496064544),(51,26391030841351),(56,35736879530001),(66,1026920227353051177),(68,1153060607929049172),(70,167679415926828),(71,1819524072808636460),(72,69826572197929),(74,1819516376227217440),(75,6375989316),(77,33852062992223840661471248),(80,62129789829217),(86,62126769537065),(87,47830500802579),(92,12081062043),(98,1842020079101992969),(107,77380587498748243787415740),(120,218258896773124),(133,405366852517273606),(140,572019279445434400),(143,4280059003001081667611),(144,53332622712849),(149,74357719601440902302318798),(150,1157494381789184064),(151,4169419077551399444488),(152,1135041258865319988),(153,436895898468458528),(157,9445872500154973249752),(159,9039904513996642467990),(160,7674638251220450508936),(162,5213205739551393018564695593222312),(165,8191336241416805433486),(166,17593729712135),(173,572018181410177046),(174,8389402641),(179,1144006668691431464),(181,287220224957064504800886964228),(182,572019281995571222),(183,1342316552),(184,9261364524271848161428),(185,68727060832350),(196,563012082606710829),(197,30527775292244086690578438),(198,10773132750418941878276),(199,10773348923201055662084),(200,10773348927599370608644),(202,201764276387884),(209,810742502202318980),(210,1026919682631073957),(211,1026915284316102788),(212,1026919682362613892),(219,463926292795170823),(222,10847144907794660253702),(226,95668787273862),(227,126455515504774),(229,34154552760083626718183428),(232,5369282601),(236,55528894357545),(239,38085295888475773427105836),(240,1148557008704381118),(242,9335061429123894853728),(244,139102582898752),(251,8523595835),(253,220455974060076),(255,1335409),(256,13221224527),(257,34155290724449109202223108),(259,5838544903),(260,563000536660934676),(261,30829748429675369062522886),(262,102266259734690),(271,12818325564),(274,76473782561672966145056988),(276,626471413245770012427306827944),(287,3355828239),(289,1153060607592603709),(307,35738154803217),(311,73753330465064441470066705),(315,69825297129531),(323,46730720731144),(324,46733808074805),(327,29139809861637),(328,508963389520404559),(334,102266662445202),(337,32988905898004),(341,9445872508951536042172),(345,563012082607071317),(346,35736879628309),(347,846777897163456660),(349,55531914567716),(352,69827377741886),(353,314471832885980515282333261846),(362,8892267504412428337297),(365,1837537925454864445),(367,4280086022948303364146),(369,5132068673492159704934043357618208),(370,2140029502324570472454),(372,628947897750361596845895303334),(373,9076897086833086128283),(392,563017030140862524),(394,572025879736623164),(404,2147663877),(406,6510190624),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(426,3726656680789526446100),(427,4280027476154086752261),(428,454917444138770437),(433,116561924366468),(434,125358017388676),(435,125358554259588),(442,906210496653181138927253831743),(443,76472970819351584565772492),(446,74357129229057803783684231),(448,117661570228358),(449,126457663250566),(450,9335137994716412027049),(461,224306412503116),(463,923326993851793540),(465,62128917159968),(466,932334193106534532),(468,563013732343963701),(469,986377388634980484),(470,7932757550916841644097),(471,119860593524899),(476,19344953156848290564997136),(480,9887945740058032709636),(484,9003056068993060839629),(489,9445872513900143747292),(497,69826572378191),(499,224854020571180),(500,563012082607079492),(508,131957436235919),(514,222104905957396),(517,508967237811183693),(521,178671847522308),(522,33853465129440271045066768),(530,563013732344258651),(531,74357129229057795259891720),(532,131956429430928),(533,1071984270166769830),(535,30829490175258337128800262),(541,14757800630218742456338),(546,69823657410009289765077124),(553,50583239688212),(554,9076811516241478590662),(559,990910679573102740),(563,4161183766),(578,999917878962077846),(581,4026966066),(589,53331481591816),(593,68725181653069),(624,53332421566496),(625,9003019994560134676593),(637,12913288357382778961998),(653,1819516376227102752),(654,63778050498645),(657,69827377856609),(664,55531041947701),(669,74357830281905344760897734),(671,8302025743299115614368),(680,213861857525859),(682,15436906723),(684,77078319285472674971369662),(685,9408979023553701355727),(686,1103503968993730758),(689,139103724535895),(697,1062977070777794724),(700,21103522825090609554189205278069669892),(709,563013732679721037),(713,1026939476591943827),(715,4026966036),(725,4612235521361185718349),(726,563012082741321813),(727,8389533793),(728,1819516376227127328),(735,91880723694654925561987081),(750,73753035317191154129543332),(751,6241558561),(752,1135039063399170220),(753,1135037413527748780),(757,1837530776884461600),(773,5192928280801130306443336580513926),(774,222108932644896),(775,1080995317645164718),(776,1144046262788145326),(777,1144045712428351662),(788,12684009492),(790,68915413068377334504390676),(791,33853944789819433645621292),(792,8389304373),(801,110016824881920224040419396),(802,139104663273524),(814,6308946005),(817,9445881516149313994914),(818,999917878962077875),(822,69826572197910),(834,4612172462718186045493),(852,46732801286149),(860,9335137996365679403184),(861,309519165997522238921022537734),(866,68726725247036),(871,4280059002999605207060),(877,1153060608667254972),(879,46733271195701),(881,8194407951708271570803958917775410),(882,1787958190533656582),(888,77682892848727232232439986),(889,604179122219675339466679263253),(890,1148555359436914863),(894,1153061708313116862),(895,1135032458745126981),(902,76473561182726933536538812),(904,213856219611140),(905,53332018872340),(906,216055242866692),(907,218254266122244),(908,4612100396326712680468),(909,213858904293420),(910,222652312633348),(911,224851335888900),(912,959366236768223379),(913,119860593524800),(914,3350797),(915,4649007399672469897292),(917,4169369527510876299296),(918,3350811),(920,3252517),(922,3350821),(923,3186983),(925,3252519),(927,2140020493476518051844),(928,216057927548972),(929,213861052039244),(930,217707194990636),(931,216060075294796),(932,222105241501740),(933,712789),(937,3350833),(940,756685010740740136),(942,3252549),(943,3318085),(944,56630687809558),(945,1035888394213261353),(947,3252551),(948,3318087),(950,220458121805900),(951,222657145061452),(952,217709342736460),(953,9003002018100078084165),(954,216060880781411),(955,2662693),(956,60480052314153),(957,4280099542545560346656),(958,3320765255824458637356),(960,3006815),(961,3318111),(962,1026900988382969956),(964,3187055),(965,277313379838514095941117673481),(966,3285359),(967,954843394345042004),(969,80273342496832),(973,1134987379439861884),(976,1143994578694602878),(977,1080944183911415920),(980,963850593599782998),(981,1035908187637710950),(982,1008886589873487968),(983,810728206269186100),(984,5704785942),(985,35736879661073),(989,4169419075903608242180),(994,69826572378177),(995,67627347927078),(999,8892168410377017901201),(1001,53330676514864),(1003,121510263562405),(1005,981902380337037398),(1006,69827377856604),(1008,1139534415213011092),(1010,1148557009375518910),(1012,9408924968811891458255),(1014,9445872508951535780027),(1016,8117540287063797440645),(1017,508942496182009901),(1018,1040449722765156487),(1020,311994743623349231121865490508),(1022,55531042119757),(1026,563017030409003053),(1032,7584096350),(1037,454900949786730537),(1043,5192928284428313638700532328046624),(1047,29319771904421380357472300),(1053,508950742586228783),(1057,631425893486010170035998826528),(1058,62871780490838325389951121),(1059,4612194980714644938793),(1060,563017031214735420),(1061,77380144857964065217847501),(1062,9408852910117267865652),(1063,11953940565911384195142),(1064,633901773896676373164203933900),(1069,631425893485996626251767881760),(1076,2398355985748044619813),(1082,6912925703),(1087,56631426015279),(1091,4169401059305471877152),(1095,6912548900),(1096,4279937393165282484265),(1097,50583239294981),(1101,140754601959511),(1102,46732801212438),(1103,554006532015693892),(1104,4612208498112744562765),(1105,69825297276990),(1106,5704745013),(1107,9408812373322977894598),(1108,56629546762262),(1109,56631157776406),(1110,68726255427661),(1111,574473396463276075697048035348),(1112,81919858106429),(1113,222656809050118),(1114,1153061708313116883),(1115,68726255394893),(1116,8254898198),(1117,51682885484566),(1118,14610258203372723290121),(1119,508967236401504301),(1120,9408839395470833500310),(1121,572025879938170940),(1122,532533),(1123,8744567407048492089396),(1124,1153060609405583580),(1125,60480052568134),(1126,8302021240249244057760),(1127,4362412052),(1128,3542202753600629358668),(1129,77078356138423477673042082),(1130,77380661380308377741394082),(1131,65288635762665729982890036),(1132,522473087817113636),(1133,9335137996365948010692),(1134,69827377872990),(1135,5704687652),(1136,9076811512942943682710),(1137,572017632124526614),(1138,15302557813),(1139,6510256196),(1140,69827377872958),(1141,9445881522748867313852),(1142,508950742452011053),(1143,69827176415297),(1144,77078319244940828349309135),(1145,9408979022453115945148),(1146,495452590235639891),(1147,3557064724),(1148,3556843525),(1149,3320765255823988736044),(1150,122602056712224),(1151,9445872508950931939516),(1152,69823350833184),(1153,522474188402360356),(1154,633901771608703570847132786756),(1155,69825498669118),(1156,77380587593335931865440464),(1157,1139534415481462938),(1158,77380587521269540660576461),(1159,522464290582978580),(1160,1148557008301629628),(1161,572019281996005438),(1162,572019281996062790),(1163,69823350849574),(1164,62126769537041),(1165,74357940935341591244529842),(1166,563013728652902436),(1167,8302025743848468381841),(1168,201766424133708),(1169,33854018585810625662386222),(1170,69825297129494),(1171,69825297129510),(1172,28715308994614063085436932),(1173,9445881522749001547998),(1174,9408947493957323702462),(1175,522474188402237481),(1176,1139514621721690274),(1177,9076798001594171441302),(1178,130307430326404),(1179,63775701377060),(1180,68726255132717),(1181,522476937180946437),(1182,9335097462319832735908),(1183,4161183782),(1184,9371945884229978734734),(1185,5192923322689906209289596683329556),(1186,486444291267928132),(1187,9003074085041039228997),(1188,1148550411231920273),(1189,69823350874150),(1190,522471988305362964),(1191,76473634987712128990462130),(1192,53332018872373),(1193,463926291520200745),(1194,125350030385216),(1195,62128917282848),(1196,633898146676441616215547707565),(1197,9445818464106941382829),(1198,508942496181854240),(1199,631425893449098665299034153170),(1200,1148555905367113890),(1201,69825498636358),(1202,4612235521361185349677),(1203,968354193227153521),(1204,10133700616),(1205,55531511914578),(1206,114905475416096),(1207,414377898519330836),(1208,4698177577),(1209,1026919676791791668),(1210,314473646348514927369418973228),(1211,8892402627796626964589),(1212,10133700628),(1213,4612235521359776161861),(1214,161082346160172),(1215,81919790981188),(1216,9335047913926496256052),(1217,62128917102633),(1218,9003056068993059692581),(1219,563003285440045109),(1220,77078097897519442973646995),(1221,62128917102660),(1222,60480052248614),(1223,563009333223923732),(1224,37783212016548400625057860),(1225,68725651431484),(1226,563000536661000252),(1227,1080956276055875593),(1228,17531343052985563626119172),(1229,55531042111558),(1230,9194176532),(1231,4280027468455894876180),(1232,9002839869819446468756),(1233,46732801359908),(1234,9408979020803177095330),(1235,11275468809),(1236,9335097462319832473769),(1237,69825297104947),(1238,4280081520999218651204),(1239,53332622876704),(1240,6510329948),(1241,9408965512754617868478),(1242,1148553160883396798),(1243,2147549191),(1244,1153061699789250623),(1245,222653252255750),(1246,3557081110),(1247,9002984002601855197205),(1248,2576145827361679707859188527251496),(1249,47833453740054),(1250,8560320698775009263749),(1251,604184865318429938479120285828),(1252,563017031214735452),(1253,29139205685253),(1254,68726255165481),(1255,103910358917182),(1256,29139205799955),(1257,55528894308390),(1258,56080931921960),(1259,1148553160883421371),(1260,631422266524079377970911060130),(1261,572024229395554336),(1262,53332153114677),(1263,68725181423666),(1264,999887088206897294),(1265,9408947486809692741782),(1266,563017031214342189),(1267,4649007398023202455628),(1268,35738154770449),(1269,9445746397715198877729),(1270,554006531545792532),(1271,1099005867796832419),(1272,250091091976681944363867111428),(1273,68010194893611054185111712),(1274,9003056068993060470893),(1275,9002984003701568995476),(1276,4362256392),(1277,8389140528),(1278,1144013269854855204),(1279,4280131069389266255892),(1280,3221561382),(1281,495452589698629654),(1282,8892267488468502978696),(1283,572024230469492830),(1284,68725181480980),(1285,62129789599789),(1286,74357239914028594649227462),(1287,9445881521099733999679),(1288,15053106176229332729888),(1289,1026867449788104724),(1290,60480052568102),(1291,563017031415930940),(1292,270245116848013317),(1293,38387490413869084560539692),(1294,56631157776422),(1295,5838905385),(1296,9445746394417134698656),(1297,77380144799408473029337248),(1298,9408979020803647135934),(1299,13429734148748914237484),(1300,563012082606833700),(1301,7583858705),(1302,56631627538470),(1303,69827377725500),(1304,53332018733109),(1305,16913170549),(1306,105014636109975),(1307,9445872513900143747260),(1308,5839003656),(1309,56630687973398),(1310,9076843046387410083975),(1311,508942495108038678),(1312,572025879736934494),(1313,1126035163149123747),(1314,1085495069048594558),(1315,8892371100950437871782),(1316,126449676189737),(1317,9408852906269715611798),(1318,572019282331623472),(1319,4685981960860659458085),(1320,56631627399206),(1321,6509740040),(1322,1148557009375109293),(1323,3136216737647807332357),(1324,563012083211083824),(1325,633902378211998707192077582498),(1326,56631627604047),(1327,9445881518899099295766),(1328,1035926876180766772),(1329,77380661402821424854696098),(1330,38386604799000265638330372),(1331,8855473082259450224692),(1332,250091091644622525645348741157),(1333,16913301621),(1334,77380144799411771899838671),(1335,55528894308372),(1336,15302295669),(1337,631425893449107672498691563726),(1338,33551012259561783586816039),(1339,5132046386042113369233624588132512),(1340,62128917282881),(1341,563009333827960868),(1342,3136320334185749331972),(1343,6778749013),(1344,62128917086216),(1345,6510256136),(1346,62128782958640),(1347,5839003689),(1348,60480052543529),(1349,563013731673063483),(1350,69219305176161721517637780),(1351,14646976032443782733845),(1352,31131979875570177766735876),(1353,9445881522749001416894),(1354,131399223705648),(1355,14905532223637508579360),(1356,26642407428),(1357,2751725588),(1358,572019281996062761),(1359,1837530776884428881),(1360,572007736318550042),(1361,369309464572100627),(1362,139103254085719),(1363,2751725573),(1364,60480052568105),(1365,5132068673494926788620288161873952),(1366,1515561),(1367,6778568709),(1368,34637837836320),(1369,134702322122836),(1370,314465183056012789434441646124),(1371,508942496047636512),(1372,508960088569380905),(1373,27179261958),(1374,968371786755506323),(1375,563013731203326020),(1376,2751725590),(1377,631417430045654814006472220737),(1378,34088216174613),(1379,37480722248671019093557292),(1380,572013782223036457),(1381,1837521980321570894),(1382,508942495107956742),(1383,495452589698629695),(1384,522470889196527684),(1385,5838979091),(1386,507923),(1387,69825498669088),(1388,311998673111909853079594975308),(1389,9445881522747390746814),(1390,15033098304),(1391,8389402718),(1392,292767513970909190),(1393,13221855373),(1394,74357719601440902301991080),(1395,218255205761028),(1396,8892262985418631422092),(1397,56631426072617),(1398,3221561380),(1399,224855966539780),(1400,77380661434362020106969276),(1401,138553499295951),(1402,981897982156251301),(1403,68727060570129),(1404,69827176046639),(1405,55531511914501),(1406,8523227183),(1407,55531042111529),(1408,47832111587335),(1409,1144034165945630846),(1410,4169428067156723154950),(1411,76775201828343896121032740),(1412,5071206587893929989214439466221718),(1413,26642481172),(1414,161084493905996),(1415,563003285440167968),(1416,76170739305852197136924732),(1417,633898146602546530435076145214),(1418,628947897750361596845895565510),(1419,4648867771589669011500),(1420,563013731270271035),(1421,68727262117947),(1422,9408965508355497582782),(1423,62129319895105),(1424,846776247023599764),(1425,14905203422929881440260),(1426,46731995906065),(1427,37480832969667857997201452),(1428,522468140417458244),(1429,463924644199129120),(1430,3288719382),(1431,56631627014151),(1432,33852284393686771224117264),(1433,92368640671764),(1434,314470622262839742549553627152),(1435,4501528025423478759483),(1436,13429788193594314162225),(1437,9408979023553701462238),(1438,4612208486566060204064),(1439,55528558764037),(1440,1139542110049312935),(1441,9003002018100078477460),(1442,572025876515348512),(1443,2751725575),(1444,68916446482411162749247630),(1445,8389361717),(1446,122609975935040),(1447,454892702778163205),(1448,56631425687559),(1449,1819489987478298665),(1450,56627600588807),(1451,463926291318824992),(1452,9408974517205159870566),(1453,46731995906053),(1454,522476937315917860),(1455,59380540940324),(1456,56631426277455),(1457,2271751207637107473949635981156358),(1458,6644285462),(1459,103908211408928),(1460,1135029716073300092),(1461,12818202662),(1462,77380661380308928101482672),(1463,522476937315917892),(1464,2751774756),(1465,53803619178460360269627444),(1466,1783495277937410080),(1467,37480832969669508069965868),(1468,37782363308677427955613740),(1469,3320765255821505380356),(1470,69825901289542),(1471,571992889958408224),(1472,563009333827764284),(1473,53331616120840),(1474,108312969494662),(1475,37783211962496956544557092),(1476,6510116881),(1477,22542538678277),(1478,972895727079120967),(1479,76170185763930494244798588),(1480,9408979023553500029150),(1481,1085494518219399313),(1482,9408947493956987895931),(1483,117661972725812),(1484,46732801286166),(1485,33853944789827131569438764),(1486,33854018585804027250196524),(1487,563003286044188704),(1488,9335137994716478775460),(1489,68725584339004),(1490,118479379406200023820910633),(1491,999917878961684551),(1492,999917878961037335),(1493,73752887684684622807072900),(1494,8523669591),(1495,56628405936150),(1496,1153060606586691772),(1497,53332488609824),(1498,5839044627),(1499,13221019656),(1500,6912925715),(1501,68725987065921),(1502,4698177541),(1503,604183655986736918782690312340),(1504,633902378211985201893505482950),(1505,77380661402831873436385442),(1506,1824027674583752780),(1507,1783495277937418316),(1508,1004420928631717972),(1509,122609976574016),(1510,563012082606932016),(1511,116557896908809),(1512,69276145549399),(1513,9076798001593969721415),(1514,9076798001593969074199),(1515,954843394345042007),(1516,162180112728070),(1517,7859209291242790887558),(1518,563013732344275035),(1519,562985690770808864),(1520,9076770979996205965510),(1521,74357498236005667501834374),(1522,1139490979067232343),(1523,9445881522748665798861),(1524,16980295843),(1525,6493974569610130817159),(1526,1044962115666501697),(1527,53331616104480),(1528,1148538315999994054),(1529,15089670863666976956420),(1530,563017030878896181),(1531,5838733319),(1532,131407277514886),(1533,8389304402),(1534,292768063793922070),(1535,4094124070),(1536,9408947497255321641123),(1537,56629211316271),(1538,68726255534157),(1539,522473088689348653),(1540,56628204453895),(1541,31131979902594524645572612),(1542,56631426146372),(1543,13356277840),(1544,6510329873),(1545,9335065929424987127954),(1546,7674638256168252850309),(1547,623994626288367097421027999913),(1548,722992045518114597826852093956),(1549,53332622876737),(1550,69823350931488),(1551,4612194980715181908021),(1552,563012082606972988),(1553,55531042029576),(1554,9999933505),(1555,1067416890140016708),(1556,62128917299232),(1557,73752777022235678772707524),(1558,62129319985231),(1559,60480052568111),(1560,56630687957060),(1561,604183654732200676539210301572),(1562,522476937315917909),(1563,68725987065936),(1564,73753367372096930460377261),(1565,9003096605238333579428),(1566,9076770979996407218326),(1567,572019281391935567),(1568,37480832969667857997201445),(1569,68726255476821),(1570,6912614447),(1571,981902380739707084),(1572,9445872506202488479932),(1573,8389435477),(1574,4280131069391414001684),(1575,55531511914516),(1576,436899747497435168),(1577,563003285842878496),(1578,522469789684899860),(1579,604185167070210948325298184340),(1580,5839142982),(1581,9003002018649834406021),(1582,6509740052),(1583,6510313552),(1584,1148557009174143191),(1585,6509994006),(1586,53330676203540),(1587,549493036313886773),(1588,60480052543575),(1589,9445881516150320775343),(1590,549711876332749477534313398420),(1591,46733606690866),(1592,8302034753247350751377),(1593,60480052568151),(1594,76473450434700800018350225),(1595,9445881521099398504670),(1596,53330676531260),(1597,68723839320096),(1598,522471438348165179),(1599,9445881516150522241214),(1600,5704785973),(1601,1035947775090065607),(1602,1153061708313141438),(1603,9445872500154771898583),(1604,14228553845),(1605,68727261798450),(1606,4161183751),(1607,9335065929974743187604),(1608,77380587633871627650441309),(1609,1148557009711145135),(1610,9002984002601856114836),(1611,69827377741889),(1612,9445881507353825247377),(1613,9076798002144061571207),(1614,1080994217999245484),(1615,8191327264457945694343),(1616,68725181521973),(1617,72846340682231216505757705),(1618,9076838537839242788999),(1619,9335137996365948010660),(1620,34156250045217882449068076),(1621,9445746396616225063007),(1622,1139543212782297220),(1623,2147663889),(1624,567522276753776686),(1625,68723503702036),(1626,1044962115666501694),(1627,14831853662),(1628,572019281593229374),(1629,35738289045521),(1630,4362584124),(1631,8389140542),(1632,8523849793),(1633,572025879736934462),(1634,9408884439714182652111),(1635,77380661308244735987212496),(1636,77380144857966262831538351),(1637,9003051565391419875492),(1638,69823350931504),(1639,1024053),(1640,1823980390281453574),(1641,69823350849558),(1642,69823350874134),(1643,62129789476881),(1644,1135039063399170237),(1645,9076798003793396162695),(1646,508967236401635369),(1647,562985691106394148),(1648,491573),(1649,1062977070777794597),(1650,633901773933556344464017268898),(1651,314474552415622775944287592494),(1652,77380661380308926557970608),(1653,609136020754362200886062203014),(1654,119688268350334854356123680),(1655,13355221033),(1656,9076798003793396162710),(1657,563009333223759925),(1658,1148557008301646014),(1659,19647000139804861551255560),(1660,508942496181952553),(1661,1148550411634647175),(1662,9335137994716412084412),(1663,1148557009375502556),(1664,13503584177088541343783),(1665,73752777004220180550230212),(1666,4949474987839121394242693149343949),(1667,4612140919377510178857),(1668,9335178535360133562461),(1669,6912606249),(1670,562985691710398496),(1671,51682885287958),(1672,4612208465124576829481),(1673,255035294982229660999998291972),(1674,8523358268),(1675,9408911461862038323398),(1676,37936372719621),(1677,1837528577726980174),(1678,9408924972660920205478),(1679,4685878361574743728172),(1680,604186074354943536044875022504),(1681,563003285440069692),(1682,563017029805056045),(1683,626473529050466815860102471842),(1684,130300517253180),(1685,6308945982),(1686,633901773896676362166604251298),(1687,47834259169287),(1688,1026938924687958057),(1689,4362256404),(1690,563012082607030308),(1691,35062243352582663004487700),(1692,463926293533294599),(1693,292768063592595478),(1694,73753035317191154599231637),(1695,5838635016),(1696,9002961468658854166676),(1697,609133602681357510002217107588),(1698,54432000286740),(1699,76473782561602588071436305),(1700,6308945939),(1701,59928753053766),(1702,27204004159657838140555282),(1703,9261373532570748764310),(1704,631423777755100336306609701014),(1705,4649011904371877331020),(1706,572025879535558743),(1707,68725986951200),(1708,62129185644621),(1709,5838782483),(1710,88255274414892394825711620),(1711,14315123789751604518916),(1712,6308945958),(1713,1139536611148849264),(1714,9408852905719624155286),(1715,62127776063527),(1716,1139534415213011140),(1717,307043285955912527111399260236),(1718,14757823148216879308818),(1719,4612235521359776063533),(1720,1040455223477985427),(1721,4362510344),(1722,69826371084375),(1723,69826370846742),(1724,38386900045993434027507756),(1725,53332622811168),(1726,2353026939601072323791944402976812),(1727,30829305680793252013326340),(1728,2140029502323630850052),(1729,201761591705604),(1730,62129789739056),(1731,1008926177124515936),(1732,3320765255821304053764),(1733,1819489987612450848),(1734,53332153065540),(1735,4362510356),(1736,60480052051990),(1737,628949711176002521885207822512),(1738,77379554490087315038904480),(1739,5369266217),(1740,283753167957860360),(1741,549710667369995814319500083332),(1742,572024230469533775),(1743,68725651243059),(1744,69824827506767),(1745,12685050031),(1746,14361993280),(1747,8560329705974398263431),(1748,1783478785128718412),(1749,13503521126143398363185),(1750,3320796782121629925382),(1751,8117526774614708363397),(1752,9076870067985173766183),(1753,179771359150084),(1754,5838979125),(1755,50583239688245),(1756,55531847393350),(1757,1153061708313141311),(1758,9076870067985174806567),(1759,9076870068535266394151),(1760,572025878663061566),(1761,53330676531248),(1762,1148550411634647206),(1763,454892702644117512),(1764,9076870068535266394247),(1765,490945691066671136),(1766,5838807060),(1767,35738289045525),(1768,56629010014249),(1769,56628070391816),(1770,314473646016419482050891300908),(1771,563013732344225877),(1772,46732801130504),(1773,69825297104934),(1774,27203708975711765798461486),(1775,222105711222816),(1776,16980295744),(1777,37480722248663321169739820),(1778,37783101318059662709833774),(1779,56631157776425),(1780,8412670159699879526452),(1781,1548341),(1782,7674566190327676338225),(1783,572025879938302012),(1784,572025878461669447),(1785,8523726907),(1786,9408843898519966613556),(1787,139102583685172),(1788,38387453461827544915755052),(1789,4280108551390592573478),(1790,180241),(1791,2535576056092172229027221800861740),(1792,572025877991931983),(1793,1139543212379906212),(1794,9335178536458236108963),(1795,7342691439533838475398),(1796,68723839246356),(1797,47833453936662),(1798,5839044670),(1799,1144038011215790096),(1800,4362584112),(1801,55531042127892),(1802,1139534415213011077),(1803,55531041988661),(1804,1062977070777933987),(1805,9482711945103239266344),(1806,28715419661567706661961732),(1807,51133398310982),(1808,60480052510807),(1809,4612235521360380043309),(1810,10773132750418941878293),(1811,22541464928263),(1812,51683154124870),(1813,633901773564567414845756317716),(1814,27203708975712865511391276),(1815,572010485164728400),(1816,6241755206),(1817,802222928558244474498673328177),(1818,126457663250575),(1819,1148557007630540963),(1820,8389402704),(1821,5369282577),(1822,454899299512557576),(1823,26642407433),(1824,255033179472752825838554226692),(1825,508942496182009897),(1826,261234070107906052),(1827,103912238317665),(1828,2147647507),(1829,563013732343971899),(1830,563013729055580196),(1831,4161232934),(1832,2535578532576713813189424635822126),(1833,20771459338868439557629750568408170518),(1834,572024229798355023),(1835,30226244885681618611650564),(1836,436899746557763616),(1837,508966136889974829),(1838,39037293477908),(1839,499956188252192790),(1840,508966136890007569),(1841,35737684967444),(1842,609120905639427768071194673204),(1843,13356277768),(1844,69826370871318),(1845,77380587593330983257538729),(1846,722987208006830026910370938884),(1847,563013732344012859),(1848,901257829469624505229298466860),(1849,26391030702085),(1850,277327586340361188502256353288),(1851,62129655373895),(1852,1837538475210555468),(1853,572019281391763503),(1854,38385534833790349327089670),(1855,76473561133181838197891236),(1856,69825297096763),(1857,1148550411634647238),(1858,3763586205431351590988),(1859,3689794720588882346055),(1860,1783487578738401321),(1861,13429788191944442880044),(1862,68725651447868),(1863,4612194985665198825513),(1864,463922444504653863),(1865,29140078370836),(1866,55531041890345),(1867,47833319546887),(1868,9482765963555997745204),(1869,9408938474112543907963),(1870,69825498456124),(1871,9003096605238333579460),(1872,54407786769205916978675764),(1873,508966136890007593),(1874,76471790025011701868167220),(1875,10773389486384832880644),(1876,734156016010969188),(1877,5839142919),(1878,1824005679048892420),(1879,222105711403052),(1880,29017724957491957525372972),(1881,563013732343971891),(1882,68726725189692),(1883,1135026966690889852),(1884,56630687858729),(1885,9408924972108949561510),(1886,981897982156111924),(1887,73753367372096930460311721),(1888,981897982156013608),(1889,1148557009375502524),(1890,562985691710447648),(1891,140200551743650),(1892,554006529867948068),(1893,1819489987679658030),(1894,1008905279020638229),(1895,4612208486565724725284),(1896,1139543212245418147),(1897,4362412054),(1898,28715308972093318854197292),(1899,1153061707239112815),(1900,1040457421158785193),(1901,6494042131851214160008),(1902,1085469776657326242),(1903,14315123785353289572356),(1904,7382818823),(1905,4612109407376003186714),(1906,522468140014272531),(1907,62126769430560),(1908,10847144917140509089798),(1909,5132046384833039917103665514881186),(1910,8117540287063797563573),(1911,6641507992001781465140),(1912,5192886172401683367290121199845428),(1913,224855832305670),(1914,292763115857379348),(1915,35737148104736),(1916,287229293081465383515391672326),(1917,572024230469156911),(1918,11207614486),(1919,14905541237436853002284),(1920,7423676388582859890083266424193084),(1921,8302025743299115221073),(1922,1157557610485874752),(1923,572019282331172911),(1924,9002668707191995637800),(1925,10773348932546904498180),(1926,77379554490088964776173728),(1927,74357830281905344559308966),(1928,9335137992517053178016),(1929,98966181159044),(1930,77078356151939224693342370),(1931,59928551669828),(1932,9335178533710396661980),(1933,657599221734219829),(1934,314474553411864067109517238350),(1935,8265141262350884061334),(1936,116562259910788),(1937,62129319985199),(1938,563000536661114948),(1939,279805279438555332391464910852),(1940,62129655373872),(1941,4362256401),(1942,1148557008704381135),(1943,38083524784858170495696916),(1944,98965710602249),(1946,9335065932723052249140),(1947,572019282331312175),(1948,1476558855),(1949,574473998380395573308752715798),(1951,5172633493308612027649046307143830),(1952,10804707336),(1953,11207589910),(1954,37782363340203724858834988),(1955,4648867771589668995111),(1956,38083524784862568810643478),(1957,77380144799410672119685280),(1958,30225285519868054475153412),(1959,2398360480549229871108),(1960,123703514685527),(1962,68727664771132),(1964,851279296895164548),(1965,9003056068993060020293),(1966,74357498236005667501695111),(1967,631419546256495266526410383522),(1968,10804707348),(1969,10773348945741916471300),(1970,633901773564567401644704571412),(1971,1139534415615606848),(1973,8892407130847169839230),(1977,77380144848956864553672879),(1979,19647295310230786880356356),(1981,47831507533831),(1983,14905478154053499658272),(1987,307042983687550624507871477804),(1988,69824827367477),(1990,4362240017),(1991,8486511185232728072233),(1992,508967235126427693),(1993,77078356138425126940483746),(1994,9408979020804250837154),(1995,4279883343371408932869),(1996,240188176125290669791984533508),(1997,131398552305705),(1998,77379554490089513927573649),(1999,522473088689184773),(2002,2854842513474000280329566383196065650500247714),(2003,9224371956933029675195),(2005,5839003668),(2006,522446696249196563),(2011,9335047913926496157736),(2013,8117540287062857785477),(2014,14905261979071758606377),(2017,810740295393345556),(2018,8301967182756507205777),(2019,9335065932723455115348),(2020,77379554481079016473886880),(2024,14905541230836763295776),(2026,8560329707623531487365),(2027,77380587606840682627981486),(2028,222105711386670),(2030,222105442885678),(2032,125358352932996),(2033,4169401057653117083652),(2035,522450546083667988),(2036,459414994304696340),(2037,68010121088617062100770900),(2038,4685932413567103205380),(2039,6509895702),(2040,13355221000),(2042,9335137992517187502225),(2044,1031444175731146949),(2045,127005673316405),(2046,14315123807345938309124),(2047,44535388880904),(2048,6510272553),(2049,14905541204448148529184),(2051,51683154124822),(2052,69825095983126),(2054,69822545518633),(2055,2250741493062791380996),(2057,55529364168745),(2059,1139531116745236676),(2061,9076870067984973611171),(2063,6510272532),(2064,6912925737),(2067,1837516482293645388),(2071,9445872508951536099516),(2072,3557105696),(2073,633901773564567414846898421929),(2074,6509994025),(2078,77380661420846272550281435),(2079,13221019689),(2082,1153061708514320559),(2084,76473819383094722090934476),(2085,252554881284243369806314651652),(2088,515036255277526834930159779856),(2089,65894242622850078675615876),(2090,77380587593326032837787810),(2091,5192923329041305246853459437068372),(2092,76473450488741795987046484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x297c799c1231ea9 0x1194258852f0a6a 0x1eac05e869508c6 0x3bc8108dcd020e) (w 0x1d2c3c78be50f36 0x1f6c1a1833f00ee 0xeac1cf83a512ce 0x138e78484e303fe)) (q (w 0x41a297c1570f25 0x1e840778dcd0de6 0xcfc784807709c6 0x1e6c3a5878f0686) (w 0xe944b387db17ca 0x138e0ff83ab073e 0x102420090271a5d 0x17940e4861f037a))) (q (q (w 0x1eac2ca85990b52 0x19541a083450c2a 0x1e142da86930f5e 0x1e6c3a5878f0d1e) (w 0xe944b387db17ca 0x6ac0ff83ab073e 0x2ee45578c0a837b 0xf9c39d81bd06de)) (q (w 0x36d4166823d0e8a 0xea40c480ef051a 0x1ebc34787850b6a 0x1d2c3c784e30d26) (w 0x1f6c5f2879b0cea 0xeac1cf83a512ce 0x1094238418983fe 0x13f464d41bd886a)))) (q (q (q (w 0x1acc7d28d168753 0x17ec2cf86670d62 0x11d2238c70718ee 0x1c1409d44e38c92) (w 0x379418686c08277 0x367478e46f387ce 0x259e2da869d0fba 0x243e63780db121d)) (q (w 0x1b1268bc0c10e29 0x23642264d2f860a 0x26ec28d48d98d06 0x14b278ec0e71e13) (w 0x3d4e2038f3d898a 0x118a29dc37b0a75 0xec7dd4c5798ae 0x3da613681d29eaf))) (q (q (w 0x1e827b6c4ed08ed 0x337a7b7c0f501ee 0x33447b4cdf851a 0x3fe46818b029ee3) (w 0x1a3c21e850309fa 0x3dd60ab88409a07 0x66c40b8f799536 0x23dc4164f7d817a)) (q (w 0x3df605e817d1efa 0x122425383f11ff1 0x3e0634c843d088a 0x205a7c1cc29112d) (w 0x3dba7c2c19b00ee 0x3df421e84630076 0x205a7c5c8610d1e 0xe4431b8077050a))))) (q (q (q (q (w 0x225c242836907e6 0x14a44ab83fd09ce 0x135c7fc81590a5a 0xd1c5c487cd0962) (w 0x1c2e38586329f43 0x3e8e1f983f70909 0x3e963e6841b0e15 0x2e361c78b8d0a4d)) (q (w 0x366c041804b0139 0x129c0fe827d04ae 0x1c2c7d18af50c26 0x2e341fe840d112e) (w 0x147c5c487cd1f42 0x12c42b68347192a 0xec7c58f8118ae 0x3df421e846308c2))) (q (q (w 0x20e3ff88610d1e 0x333c1c88f851059 0x323c242889906d2 0x3e2c041887b1a06) (w 0x1a3c21e8463068e 0x205a041cf7d10c2 0x20b40cd8257911e 0x9f60be888d199e)) (q (w 0x19403680a50e2d 0x1dc41c887a10c27 0x123424b836906fe 0x1c2c13e86991ed6) (w 0x2fbc19683fd112e 0x564264852d12ae 0x362213ec87b1132 0xffc2038497014a)))) (q (q (q (w 0x2bd43d0806500da 0xdec1bf8391071e 0xd1c34c848d06d2 0xd1c13e470b8076) (w 0x123c1ae856d0076 0x9f6430843d0106 0x66c32089371059 0x7542f288170b06)) (q (w 0x41c12d82c70c6e 0xbb40b28c79067a 0x197c46486dd025a 0x225c1fe8369091a) (w 0x5f454083950722 0x115c2b683470d1e 0x21ec1ae870b111a 0x218421e8083091e))) (q (q (w 0x20b213ec27d0d6e 0x1dc40b819b1ee2 0xa9213ec17d04fa 0xa2c158882d0cf6) (w 0xff431e86c90ce6 0xcf47c1852b04b6 0x5f4176884102ca 0x1ab428b8ff8854b)) (q (w 0x1a3c21e82a50dba 0x15b42b4848f10f6 0x11ec273886108ae 0x2bb440b42a58106) (w 0x3e92158c25b050a 0x144457a447b87ee 0x5647c1447b88f6 0xd1c5c4856d08f6)))))) (q (q (q (q (q (w 0x9f4152887b09ce 0x20c430835d091e 0x2ee33580ba84fb 0x23ec40b81ad16e1) (w 0x14b441683db0336 0xc2c196830d0a52 0x1a7c350817d02b2 0x226433a86bf0d8a)) (q (w 0x2d0c25885b30b9a 0x21ec13e8f7d0d1e 0xa964308083091e 0x11ee0328045020d) (w 0x23dc2b4c0c10dc9 0x9042fb879f08f6 0x12341b485850b02 0x56429484e716c2))) (q (q (w 0x10f40be819b105a 0x223412b86150962 0x15bc74f86610a9a 0x1a3c5a1817d054a) (w 0x123c43d827d1efa 0x317a12bc8610106 0x95c44b82a5881a 0x1a3c13e8b430962)) (q (w 0x20c247887b1efa 0x56443d425790c2 0x9f64308083091e 0x205c2d08957112d) (w 0x5f434c888d111e 0x12c4041848f10f6 0x1a3c12b856b1686 0x11ee13e8f7d10c2)))) (q (q (q (w 0x41c01580a71cad 0x1dc54d8b550722 0x1684246881706d2 0x14a4203889709ce) (w 0x10f40be852d12ae 0x20c247887b0aae 0x95c2b58b430962 0x9f47be88610d1e)) (q (w 0x1dc213456b88f6 0x205c20684e70adb 0x166c2ce88971f06 0x19042b5888c8c83) (w 0x10f412b827d08f6 0x2184041848f10f6 0x20b45d7881684af 0x3947b781a1033a))) (q (q (w 0x3bf42ca427d84ae 0x3940cd859d105a 0x20c12b847f0902 0x11ee13e888d0aa6) (w 0x19022b5cf5d17c5 0x21ec21e856b02b2 0x9f4446847b0aa6 0x123c12b848108fe)) (q (w 0x205a041c8610106 0x283212bc0e51fde 0x3a13ec69906f6 0x11ee7ab84d909a6) (w 0x21ec247827d1ede 0x225a23fc43d04ae 0x8841158637108e 0xc2c1f583f30b4a))))) (q (q (q (q (w 0x1a4c2ae882d034a 0x11ec23188990a06 0x3dbc01d80371c2a 0x205c442843d091e) (w 0xc2c76741a588fe 0x11fe0728fee8457 0x6960d2825710f5 0x20b212bc9031119)) (q (w 0x20c40b8d31206a 0x118c281813e8903 0x123c21e803708f6 0x1e842818c9e827f) (w 0x136426980df1606 0x6a43498eed08c6 0x4fe247843d027e 0x141c3ff844504ad))) (q (q (w 0x123c442867702fa 0x21ec09f803b068e 0x218404181a50902 0x13f42698c6c827f) (w 0x195447041a5887a 0x10f45d5843d0353 0x139c56f447b8076 0x195434584871132)) (q (w 0x10f423d887b1756 0x11ee01d8f6f0076 0x4f40f8872105a1 0x18dc04e80a30b1a) (w 0x103444b859f0562 0xda41c8838f00ba 0x28a240cb890f9a 0x2c520a3c09d028e)))) (q (q (q (w 0x16520f1c1e3050a 0x78c0a381e703b6 0x1fd43d08481091a 0x153c3e6888d0d32) (w 0x5f42b28b890a9a 0xec1a38677087a 0x19dc12b41db90f6 0xf147b781da83c7)) (q (w 0xd9449a839d079e 0xec442847b091e 0x78e0f1888483cf 0x145c1e783c503b5) (w 0x11141b289350a0e 0x22140be87ff03c6 0x79c22c803b068e 0x3dbc4308083027e))) (q (q (w 0x34d444c41db8076 0x118c258868b03cf 0x21ea12bc89708be 0x12c444b8d69054a) (w 0x1174258889703ce 0x27fa0f3c43d02fa 0x22642da8257017a 0x79c349868b105a)) (q (w 0x19dc21e817d112e 0x95e18582a283cf 0xc745b142a5817a 0x3e34084833d01ce) (w 0x55c1828d3318f6 0x29ec01e85c31082 0x3bb406f84b10f42 0x2f401b82a5105a))))))) (q (q (q (q (q (q (w 0x18540e4843d02fa 0x218409f81db03ce 0x77a0f3c083110a 0x153c2c288cb0482) (w 0x1a4c115882c83bf 0x79c22f84630962 0x76c33b843d02fa 0x79e4308083110a)) (q (w 0x327a115c4d91e95 0x40c27387a101ca 0x57c41685290b26 0x137c58188411cc6) (w 0x21ec05e80370962 0x35a480b846308ba 0x5f40f388990d16 0x218404181db087a))) (q (q (w 0xe1c47e842683cf 0xf4460b42a58712 0x125c5c98b0309be 0x225c4f387cd0562) (w 0xff41ff840f080e 0x12c42968a790a52 0xac643d816508d2 0x3e343d087f50f99)) (q (w 0xac45a180bd01be 0x85419e42b18d26 0x1274296447b8436 0x10e40838653071a) (w 0x1dbc38e829501ce 0x17246b68c288903 0x2b547628c7d000e 0x1e5c3a48eaf0672)))) (q (q (q (w 0xd2c1a9847b0902 0x2d5c5af8b2b1a72 0xac444681e30a9e 0x5f40b289fd0332) (w 0x79c247887b08d2 0x4fc0ed88850cee 0x26da003c8610106 0x1c420408380ca)) (q (w 0x4fe0668256800f 0x66609181250d89 0x76e18685bd0d89 0x346a0f1cee71599) (w 0x3d5436081e787ce 0xb2c45c836b0526 0x98c19988bb1c1a 0x2bb4083825d066a))) (q (q (w 0x226433a817d00ee 0x3bc4208861005e 0x23212bc00710de 0x1cc59682750632) (w 0x55c083833d0672 0x66c44285b50b86 0x5f435e8937105a 0x3bc01788990cea)) (q (w 0x66c583408d902e 0x24dc360882d0c8e 0x19d4046830502fa 0x23640b802f1132) (w 0x33cc442819b1059 0x12158c17d14f6 0xdac3be44819772 0x3d5423a869f1172))))) (q (q (q (q (w 0x170c2e083051326 0xac4077819b110a 0x210412b8817011a 0x1c437802f1132) (w 0x210466f882d10c2 0x21bc430802f1132 0x9d2003c17d000e 0x1c743a780ed00be)) (q (w 0xce411c87490e82 0xf6c47d405f867a 0xcb42708bbb1632 0x23633a84c90a5a) (w 0xd6a12bcf490595 0x1a1c4a142b18766 0x113c1a38f64893b 0x33c2270c68708a2))) (q (q (w 0x14447fc456b89fa 0x110406f84608b27 0x197c25745a58d26 0x6942b584fd0166) (w 0x84415141a5887a 0x2d41a046418426 0xc1460e46c9806e 0x1c2e2838d9a8dcb)) (q (w 0x38a390c70716d9 0x118462d8f13034a 0x110c34784d3091e 0x1304251852c834b) (w 0x129408d86c28947 0x1dc429484350d3e 0x11da252c4c91b52 0x2062076c37101da)))) (q (q (q (w 0x87403f477d860a 0x43c3be81350d8e 0x14941cd872d0e4a 0x57438b80ed09d2) (w 0xffc25284c91636 0x1fe2348df71056 0x9c396810f026d 0x36342b2839b0052)) (q (w 0x57c40c402786a6 0x4de26480ed8a5a 0x4d2013c02700fd 0xf040ac81390152) (w 0xe6c39280270006 0x17042e1813707fe 0x1b0c36386470d3e 0x208c33e815d1636))) (q (q (w 0xf1c75e40278992 0x3af203fc4a707da 0x106475e40a989a6 0x1dc5414135883e) (w 0xd1c7358972826f 0x3dc07a8d428273 0x35fc5ff421d888a 0x2600480e28783)) (q (w 0xfb620b841d1d79 0x11162a2854b09fa 0x2a2252c3f51c69 0x123c2228a230456) (w 0x11161b983908153 0x2d72292cc270c69 0x19dc2dc8a4d0422 0x1c96149873e8acb)))))) (q (q (q (q (q (w 0x1cb61b4897312e1 0x208a3fac2650c49 0x146441648479392 0x1a3c6828ebc9173) (w 0x121c25686729193 0x19ca05ac0b1016a 0x118c2558f81016e 0x1a3c21e80b508c2)) (q (w 0x14ea05ac5530d32 0x2ec25740b78d32 0x115c7fc85110226 0x148a05dc43d08b2) (w 0x15bc41584598b66 0x3d7a255c68f1d4a 0x316c77745239312 0x134c2b583a908c2))) (q (q (w 0x1a3c21e827d1192 0x2c05a43a98d32 0x1844102829c8a77 0x12b46fa85990ce6) (w 0x10f402b8c9b06fe 0x3f0a02bc3a10d32 0xdc665820582b2 0x1ebc1b08463017a)) (q (w 0x10f43ea853b00ae 0xea441085530d1e 0xa760ac8a9a80af 0xf442b7859d0409) (w 0x3fe464a845d017a 0x1a3c21e80571d7a 0x15e1d488210aa6 0x10f402b837b17c1)))) (q (q (q (w 0x56415240578d32 0x81603b89831502 0x208434c843d1002 0xa964148057091e) (w 0x6fc1fb85190c21 0x1a6423c85950b1e 0x3af21fbc59d0aa6 0x213c14d83b11236)) (q (w 0x1c442c8875b00a2 0x187c03680650bca 0x10342ab84470726 0x65c1b480a51052) (w 0x2ec2b785b31996 0x10f434c848d06f6 0x123c41083f701ea 0x15c6d38fd50f5e))) (q (q (w 0xa942ce868f0aa6 0x15e07a80ba80a3 0x155c24788210956 0x20b405b86150af6) (w 0x1ebc21e86990a46 0x166c75f8da71faa 0x1f542a980510d1e 0x20847fc84aa8177)) (q (w 0x155c05d83a9016a 0x20b405b86150af6 0x1ebc21e86990a46 0x166c75f8da71faa) (w 0x1f542a980510d1e 0x15e02b853a816b 0x68c2e785751d7a 0x154c34787d51a42))))) (q (q (q (q (w 0x2d4028859b016e 0x15c7fc400b8016 0x1f5400585d10ade 0x166c05b85530d1e) (w 0x26141c8400b80a2 0x6ac1b4807703aa 0x155c4168ea11d06 0x166c30a85530af6)) (q (w 0x12c401b846480af 0x16cc2e887dd0346 0x3a9474f85751056 0x154c2bd868f0aae) (w 0x1d1201bc59b0c2a 0x37cc3b3821115fa 0x17941bc81d703aa 0x291c2c783d90356))) (q (q (w 0xdfc03b83911b2e 0xd1c1b087af007a 0x15ec21e8469006e 0x2c2cd85530d32) (w 0x14405a880100ae 0x336c1c1400b8d1e 0x394529403797e2 0xd1c1c88369090a)) (q (w 0x273c36e403d80ee 0x3e8c22b86dc80a3 0x1bac07282ed0d36 0x179418f8d7718f2) (w 0x1edc142841b0c6e 0x594421882d1712 0xd1c34783851042 0x19438b40578b42)))) (q (q (q (w 0xff407640b580da 0x55408140bb8962 0x207406787b701ca 0x14cc26d8419090a) (w 0xfac03f80bb1042 0x12c44b641a39bee 0xea641082a582b2 0x3d0a0d1c1a31e6a)) (q (w 0x33ec1c043f78ca2 0x2bcc21144ab9d06 0x148e0d183c7095b 0xb3416587391dd1) (w 0x194421987150a77 0x41422781d100ca 0x394269881d019e 0x120c2438ebd06d2))) (q (q (w 0x742bd84b104fa 0x15ae3ea8699043a 0x39408381611031 0xfac3db848500e6) (w 0x15ac2218ebd026a 0x1fc1fe85230a66 0x68c4158675078e 0x15ae0778dfc8a47)) (q (w 0x207426981350f6e 0x12b4291881f0e96 0x38ea291c1a3078e 0x207c34c848306d2) (w 0x134c254881d0e96 0x14cc21083ed0f6e 0xea4291807f07fa 0x12a61a484528753)))))))) (q (q (q (q (q (q (q (w 0x10cc1b9836d1b59 0x1cc22784530726 0x1edc24b881d019e 0x14e421083ed0152) (w 0xff415288210a6e 0x68c41586750962 0x3512054c3a9104a 0xa961b48581019e)) (q (w 0x20b4291c77d145d 0x76c65482a517e2 0x134c40e88a11636 0x20a433a84b1092e) (w 0x20ac1d488250152 0x22d445342a58346 0x299c66b88188a73 0xfbc3db8539105a))) (q (q (w 0xa9475e81351906 0x20a41e3807f0a6e 0xf1c25683a90152 0x12b203fc1a30152) (w 0xf1c054807f0a66 0x2bdc3db407f8346 0x208426981350153 0x20740d1882b0176)) (q (w 0x206403f881f0e96 0x68e26983ec8177 0x20a40d18c5f1041 0x207425883fd0176) (w 0x1fe03f881f0e96 0x3a8a05dc31f0dd5 0x147c21141a38b6a 0xa9630a83a1074e)))) (q (q (q (w 0x9843a2875d109d 0x19d458c8ca90c46 0x16ec2de849707fa 0x179c77f43a98b6a) (w 0x1dbc2478bf1105a 0xda4530836d103e 0x16ec15288210752 0x15ec40e84970b7a)) (q (w 0x9a45f942a59a5e 0x68c312802d0736 0x2d745b78c05185a 0xff4411854f0b6a) (w 0x207a0d1c675092e 0xff41a38c31034a 0x104a1d4c81d0346 0xe4c427802500ca))) (q (q (w 0x29845dc8c311c62 0xea422e848f103e 0xff40d185570d1e 0xa942bd843f00fe) (w 0x132441041a3903a 0x68e15281a30753 0x37dc48580b31825 0xe841d384228167)) (q (w 0x123c0598c8e854b 0x37dc30a843f054a 0x2ce40e81a31056 0x2c42887050845) (w 0x207403f86451bee 0x68e35883a1074e 0x1bc2152c0bd1a65 0x208c34785530172))))) (q (q (q (q (w 0x1c042f2861f0b6a 0x1a5463d83170df6 0x68c41583fd02ae 0x12bc05988250c2a) (w 0x1fc358881d087e 0x133c1828e8c8167 0x33c0ab8d368173 0x12b65a88c088347)) (q (w 0x14ce28885171d79 0x1d2229bc0f50f5d 0x141453945399576 0xb8614982e08c23) (w 0x35ea322c6971675 0x145432246f182b2 0xa422845158c02 0x26b239cc19106a2))) (q (q (w 0x166c05b47678692 0xdd61ba86ec816f 0xffc37483e1071d 0xfb42a046e989e2) (w 0x210e4b988e68efb 0xe3c1ca804306f1 0x22861ff852690a3 0x3bdc2b348e189e2)) (q (w 0x23f640c816508f6 0x250e2a4807f0a89 0x25b60698a7d0899 0x261624f80ab1a99) (w 0x1594791840b1bf1 0x2062205c5e70a9e 0x15e41488c700ae 0x3fc4244498992ae)))) (q (q (q (w 0x118422f8655068e 0x139c65b49ad887a 0x272626c8ebc936f 0x129c4db88210a06) (w 0x14de07b8536936f 0x20a2088c1111579 0x51c400840d050a 0xda402e8077071e)) (q (w 0x1edc29b8489135a 0xf141e7835f1712 0x208422f83470caa 0x159a244c43d08c2) (w 0x122429949ad842e 0x2002244c9b70a0e 0x260401e81591312 0x19d433b8a711056))) (q (q (w 0x103402b49898962 0x12c4415898118be 0x16846c940578aae 0x26de35b86e1050a) (w 0x16ec27582391c59 0x299c5208d851986 0x16cc10d89b71052 0x1edc02b8a2f0fba)) (q (w 0xf45c488e11002 0x12c41a3800b104a 0x2c9a005c82100fe 0x2e4c4128b6f11fa) (w 0x2b5c203840d1052 0x20ac4c08c5f02b2 0x2e2447087b70a46 0x12c44c4800b1046)))))) (q (q (q (q (q (w 0x2e1a384891042 0x1a2c41584c90a45 0x208421e800b08c2 0xb3c1498a748017) (w 0x13ac68f88e90596 0x26c4278803d9362 0x1f74072821b0b82 0x121c4158823145e)) (q (w 0x1954345868f0962 0x2084005846308be 0x20aa005c489087a 0x12c421e8c8f0a46) (w 0x31c43db40578016 0xe441c7807307fa 0x117c2ae834706d2 0x10f4005805708c2))) (q (q (w 0x39401e400b8912 0x1a646ea882480af 0x2b5c2738057090e 0xbe4186852913b6) (w 0x20ac34e8159145e 0x12c426c84df1042 0x2a2a02bc3b1087a 0x179c50d85c70a9e)) (q (w 0x1a64474843b104a 0x1db468f879701ce 0x13ac5e2803d090e 0x1f744d8821b09ce) (w 0x19d421e844708d2 0xec403fc4c9145e 0x5644ed443b9042 0x208434e843b08c7)))) (q (q (q (w 0xa144ce81468877 0x20042738c291052 0x5640088a9b1b36 0xf3c5c487b701c6) (w 0x117462d8347078a 0x208421d882b0d16 0x2c05e843d0faa 0x1c2a0a3c057073a)) (q (w 0x1f5401c80e30022 0x6a422e4039873a 0x51c02b800b0072 0x107429f4039887a) (w 0x208c02b89671052 0xe744648c131056 0xe405883a1087a 0x39405e8f610016))) (q (q (w 0x208202bc00b0072 0xe4072805718ba 0x2201cc00b017a 0x2a643b840098022) (w 0xcb4071c06d00af 0x51e0ac8ebd07ae 0x13c43ee83b700fd 0x26042948c5f1056)) (q (w 0x3940a383a70962 0x2c05e81030212 0x1fe01c815915ae 0x1fc22e8e07095d) (w 0x121c32a865f028e 0xe421e87d5090a 0x40c072810915ae 0x2c00480bd02b2))))) (q (q (q (q (w 0x3af203fc0390a66 0x14fa0a3c4fd0a06 0x1edc09a808b0066 0x4140a9815500ba) (w 0x27ca0d4c0bd0206 0x1cc3db81690066 0xce1fa83eb00ba 0x4240a989e10295)) (q (w 0x39424283f50066 0x2c75e80bd0352 0xe403f8821028e 0x4045d483928067) (w 0x10843db815500e6 0x5a43db410187fa 0x4042a188191f1a 0xddc41589671052))) (q (q (w 0xcc26981a51046 0x51c00580bd087a 0x2e01c807f1042 0x4242958e3f178d) (w 0x20840ac8103065a 0x422019c00b091e 0x56456b810301c6 0x208401983ff080e)) (q (w 0xcea019c00b091e 0x34ec74e80398426 0x32ba03fc165063e 0x2f1c5ba40e382c6) (w 0x2fc19687170203 0x564194810700ca 0x2c24788210066 0x126c54c8bc6828f)))) (q (q (q (w 0xcc0a380f901f6 0x52e005848f1042 0x1a2c0238bb71685 0x2dd4258882b0e2e) (w 0x123c410852915be 0x2f4065814b0016 0x51c07c80fb014e 0x102c6b5400b8066)) (q (w 0x299c2068cc31972 0xce48388251052 0x2d0a0a3c6751bdd 0x22e20a5c68f06c2) (w 0x1c0c5f341a98016 0x34b412a892a86ef 0x221a1fac6ab0df6 0x1b742d9861f07ca))) (q (q (w 0x12c418b8c7905da 0x30a424c840d0d56 0x1b240f7440b9056 0x183c5fc8b090b1a) (w 0x3942468da30012 0xd1c5a180bd0206 0x96c3868727012e 0x179430f86230b66)) (q (w 0x1dc400840b0e02 0x1034614842700ba 0x10f423487d50a3e 0x6a440c84b10d2e) (w 0x1aac34583b1073a 0x2c41683771052 0x1c1441081651056 0x1f54415868b07ea))))))) (q (q (q (q (q (q (w 0x12c4005882d0d2e 0xea4004c1a91032 0x11840588ac28817 0x123c5258c9b18b6) (w 0x20a42058697087a 0x6a440c800b105a 0x1c1c3be40b18962 0x12c4005882d091e)) (q (w 0x2c41d4840b8352 0x117a058c0090742 0x16d45c08347054a 0x292c20580e51052) (w 0xc142648821091e 0xe84005882d087a 0x208c40c80090962 0xfd2004c0b10d1e))) (q (q (w 0xdf2058c68b0e06 0x11a44f3437d81ee 0x27409e80a28743 0x4543868313045a) (w 0x187c12d84af0b66 0xf945428ebd0846 0x1edc02e83a107ae 0x10346148d47084e)) (q (w 0x1a2c35580b11052 0x132425b84c71056 0x20b434b843d1042 0x1f5425881a90016) (w 0x8b640c81570012 0x2e044fd861d1051 0x1bec1a38707071e 0x31ec152831708be)))) (q (q (q (w 0x4ec411882b060a 0x55c25881a50d62 0x10f452580e51032 0x8b422a8369091e) (w 0x2c41686970352 0x2fc05a87708277 0x40c08384d1097a 0xf5c1f98c611056)) (q (w 0x55c004813b1d7a 0x1a5c0d484551032 0x2c4168a4b01ca 0x26116848f087a) (w 0x26a209dc4d31391 0xd8a0d2c5530b3a 0x31320d4c035079e 0x345a116c34f0b6a))) (q (q (w 0x23e44e542a581a2 0x16642a985a88627 0xda40eb81ab0856 0x7246cb83910c36) (w 0x17946de43a180ee 0xea61368cdd03ae 0x20c21e7c67d17b9 0x8bc15f440b860a)) (q (w 0x10ee348819f0ae2 0x1fda244c74b0f51 0x148e0ba81ff1c06 0x14ce437874b10c1) (w 0x30e2291c5230ff5 0x271419f45438d22 0x6243d145a98aea 0x1a442d481a10c37))))) (q (q (q (q (w 0x1b260ff87f68b53 0x253a385c4cf0fb9 0x1d2c435477d8886 0x22e61768ab68f47) (w 0x27ea464c0cf1411 0xc1410448fd84da 0x253e3a588088413 0x67c73f4989900e)) (q (w 0x106404e499d8d22 0x277c43649a98116 0x25124dbc853103e 0x12e477149c9869e) (w 0x136476049cb8862 0xedc47d49cf89a6 0xcf419c86c70472 0x2ba363cb3d1632))) (q (q (w 0x3fc3aa832705ba 0x3ba4296873b02ca 0x2b4c11e8bb90716 0x2be6a484ef1ab6) (w 0xb7619c83011a75 0x1d560778157063e 0x3f1c27f90590da9 0x1aac34a8f2d0dee)) (q (w 0x2acc418875510c2 0x1d2c35b856320ae 0x5ba2b1c709005e 0x1f5c7014755819a) (w 0x10ba3ebc5cd1d3e 0x10c16782cb039e 0xeec1ca8e3108de 0xefc490442f876a)))) (q (q (q (w 0x19d451786c11e02 0x1a7436184990d3a 0x23a416083e50cea 0xd4c49d83949243) (w 0x277e3288eaa9277 0x2b4c078871d0596 0x20f4238880281e3 0x31e24f0c7d9106a)) (q (w 0x324422749f3860a 0x290c3be842d075e 0x7fc3fb817b02f2 0x34009874b0f52) (w 0x12c424e417b802e 0x1f543f5834f08a6 0x19e40bd868d0d12 0x38dc28a87df019e))) (q (q (w 0x2f9438187a90d2e 0x4c00680170d56 0x232a0bdc1ff0fee 0x1fea24eca511a02) (w 0xc5c3ec817b197e 0x31dc12589608fd7 0x3e419c424b8e42 0x278e34b89e28fef)) (q (w 0x14a429584b5105d 0x3ba4166482f9af6 0x10cc70949fd8596 0x1cbc39987111166) (w 0xea24ffc06500da 0xda42bf88250aa6 0x7241c98cdd1bd2 0xea61368a0100ee)))))) (q (q (q (q (q (w 0x17941d0857f1049 0x6bc45943a18c2a 0x12e458c844f0e8a 0x1a243a1882b0862) (w 0x15dc39787330e62 0x5f42d982191d4e 0x2cdc19b41af9046 0x17e4218831b0d4e)) (q (w 0x1e242a887430e36 0x64633c81910e5e 0x9040c882170159 0x20942a981af0c42) (w 0x9b45768a010cf2 0xd241a38c231046 0xe4c200839106a2 0x9b403b8dd300ee))) (q (q (w 0x209434c83a0815b 0x1884312857f070e 0xea434c88248323 0x9b450086170afe) (w 0x3bcc2188450835f 0xe863b2876b0e8e 0xe1c1d08dd306f1 0x6bc31184090802)) (q (w 0x280405680490322 0x2e5c3a5867904da 0x114a056c077088e 0x1024468419192da) (w 0x10bc31241af950a 0x339c6f284090fba 0x17bc4b2831505e6 0xf94279831f0cea)))) (q (q (q (w 0x6521d0c69d11de 0x24820cacdab15fa 0x207c18f83a1060a 0x3c5a1d0cdf71056) (w 0x38c438e87dd069a 0xea62f98a1b0e92 0xc0c19b82150d81 0x171c1a9838e885f)) (q (w 0x15463b783e307ba 0x1d242a883971bfd 0x213a2a8c3e70f32 0x38c43b783dd1276) (w 0x1d7c38e85510fba 0xea416083250e92 0x19d43a580f308da 0xedc6a540f3886e))) (q (q (w 0x23721d4ce310fba 0x3aa221bc2c1048a 0x7fc6b1455183fe 0x1a9e52286c883ff) (w 0x3f1a3c4ced10d91 0x136c0f2493b89b6 0x44614d811083cb 0x3f1214dc6591fad)) (q (w 0x10f4546465982d2 0x283633f8dd692db 0x8a20ffc1ff19c9 0x1a0c61a42298d12) (w 0x29163408d109487 0x872538c65f1a4d 0x1b2c0a2421d8d32 0x1b2e1b58f6c828b))))) (q (q (q (q (w 0x2362539c6811d9d 0x3047d648d9869e 0x2a0e18e8bfc94eb 0x9ba546c15f110d) (w 0x16cc671426f8392 0xd1c2258cf314e6 0x9ac65d444b85fe 0x16441248ae494e7)) (q (w 0x1ac481e4abd8c6e 0xc0c1334ac38e0e 0x11c6286847084cf 0x199c4b082490b21) (w 0x143463b4af58d2a 0x2c1e007861a9607 0x271a584ce850ca5 0x154c3488ed90336))) (q (q (w 0xe6c2798374938f 0x1bca3d3ce790f4e 0x1bce1cd869d0cea 0x1b0a186c30d028d) (w 0x215a58ac69f0932 0x2cee4328b378e96 0x42408380eb1de5 0x4ce203813296bb)) (q (w 0x2d8e54c8b7b18c9 0xe6c5ae806d00ca 0x12fc25981650ee2 0x1c7c7798e4896db) (w 0x2d765ae806d00ca 0x20c25b8c2110ac1 0x1a046454b759b4a 0xb6416b82ca971b)))) (q (q (q (w 0x1a5c2828c9a85b3 0x2ede3848c489753 0x6840cd8f211579 0x3a7c61d85530d32) (w 0x28820d0c6910b36 0x2162510c5071b2a 0x187a5eec74b005e 0x31544684be19bc6)) (q (w 0x2f9605a874497c7 0x3e325eecbdd10cd 0xf7c6f84be781aa 0x48c0928a2e97e3) (w 0xf741ed88dc97e7 0x2054017880697f3 0x8f4122858697fb 0xe4c15883909813))) (q (q (w 0x14062808f0c8563 0x1dc453e80b50889 0x11162188433181a 0x1cfa609c0d51c25) (w 0xb2c16782931c7a 0x309e0da88a8982f 0xa4c05582df15a9 0x3064397871b0e22)) (q (w 0x240c5b780290432 0x15fc47140ab8a9e 0x3bc5be84ef05bf 0x30d60d58d5a9863) (w 0x30e635885130df5 0x13b427484c70e55 0x57c2068c290a5a 0x10ac02982589893))))))))) (q (q (q (q (q (q (q (q (w 0x17aa029c59b0386 0x70e38b871f1b52 0x9664e48f870a59 0x113c21884331b59) (w 0x2aec72445eb88a6 0x2a9c6ef871d189b 0x32e45464c5782ae 0x1d34084806904ea)) (q (w 0x3f6438d871d1576 0x39c480890715fa 0x1fc178830101d6 0x315c18f81651d3a) (w 0x2dba03fc07f01d6 0xefc53e4a8d8cee 0x31b61a784531c26 0x1c408380471de5))) (q (q (w 0xf641cd841502c2 0x25c44568c4315fe 0x2802038c077069e 0x233a63ecb530e7e) (w 0x322e4198c83819e 0x29c075871d18f9 0xda44b88a9b0056 0x2c6429484e7091a)) (q (w 0x3940b28675167a 0x20b434b8009087a 0x3e6263ec81d0016 0x3140844c919ef6) (w 0x98c5ef40c58206 0xe6c54f8f3c97bf 0x284650884ed09d2 0xf6c27483050d8d)))) (q (q (q (w 0x178a54fc5290a5a 0x51a1eac23107aa 0x28ba2f1c5c3180e 0x12d455085290236) (w 0x13bc21b411b89de 0x2d47ff8392886f 0x17dc3ce879f0e8e 0x8ac42689428bef)) (q (w 0x256c125479f8e0e 0x17ec56186fd07da 0x4ba125c7070faa 0x33c316412f80ee) (w 0x31b2316c6770aae 0x2cfc50080cf0366 0x2bfc200862d0c3a 0x2084247895e8c5b))) (q (q (w 0x2c4168819025e 0x37dc316881d087a 0x4be30a85571056 0x1a7c1228a690ac1) (w 0x392c42483370c8e 0x9b452c83dd0cfa 0xc142da8ea3116e 0x18b628c86f68ac3)) (q (w 0x11ca424c165161d 0x6f46c4484d81de 0x250e004881c837b 0x4be09785611031) (w 0x147c09780711031 0x1e7c0728f408ac3 0x10f4247882d1496 0x31cc412479f8016))))) (q (q (q (q (w 0x3cca4afc5e50bf6 0x54c2a38a4b8962 0x1a6c0778105020e 0x1a541f6850d0dee) (w 0x207c4af87071586 0x4bc41480770f3e 0x12745578d8292bf 0x20945308bb9036e)) (q (w 0x1e7c40f882d12be 0x6de097882900ee 0x28b455785e31521 0x2094530854f1772) (w 0x2fcc083449d8cfa 0x1e9c5778105145b 0x22dc4f84a598752 0x27c638f87a70732))) (q (q (w 0x22de1a588b70729 0x27c457780bf0209 0x365c1b8835313e3 0x1dc45b87a703a2) (w 0xe1c1a98a5894d3 0x22dc4f887a694b3 0x2be440283e693e3 0x296474b89f1167e)) (q (w 0x12742bd87a714d2 0x207c45b81b70d3a 0x20a42b0881d0f3e 0x20b20dbc077025e) (w 0x100c5fc87b71292 0xf5c1b5813b0726 0x20743cf881f036e 0x1dc09788290ac2)))) (q (q (q (w 0x100e1b58b82836f 0x61c2a68dbd03a9 0x4004410449d9f3e 0xa0c3e741b7836e) (w 0x158632b86f68507 0x2e7a3d3c8b30e91 0x13143b747cf82ca 0x20160b28a9714f2)) (q (w 0x14aa45bc67d1c45 0x171c50649f187fe 0x51a52cc7990736 0x1a3c61d4a6988f6) (w 0x1a8c24c89749523 0x10540478a7292eb 0xde24bac9750ede 0xe441ca876b07b2))) (q (q (w 0x3062539c0fb1de6 0x384c03689ff0c9a 0x5940464a978212 0x6dc0fc895f1042) (w 0x20ac5cb80771c7a 0x9a046c81f1bee 0x37dc415881f060a 0x31f456040278aae)) (q (w 0x1e7c410881902ca 0x1c020dbc077088e 0x1c3a2c6c48d0b1a 0x6a4119495f8d56) (w 0x33c25481a28467 0x19e42588f3507ae 0x16cc4b98a8c8347 0x68c67e86db1046)))))) (q (q (q (q (q (w 0x12a628f86151d32 0x14b462883ff0d8d 0x1b1e363852c9543 0x260257fc4c9060a) (w 0x2c524c0c0b10a2a 0x115440f4b0f860a 0x161a5c1c36914c2 0xcec5cbc2370476)) (q (w 0xedc35f4c6d9812 0x2072639c4c50a4e 0x114a63ec801026e 0x130425183490246) (w 0x1dc454c803c993f 0x2e6c57d89b109d6 0x13044d884f109d6 0x31f4410403d903a))) (q (q (w 0xb345ea85849363 0x1616328842d0c9a 0xb825eac31d0e35 0x1fd2170c6a50646) (w 0xdbc2fc46a58b7a 0x1dbc3ae87a5109e 0x30dc27684e91b52 0x111c312861f0476)) (q (w 0x352420947a5881a 0x13b4427820700de 0xb3a037c36b0806 0x97c0d68d85048a) (w 0x3a1c2378a8b1bca 0x36a43ae884f08d6 0x1e94037817309d2 0x10344008675088e)))) (q (q (q (w 0xf0c1a680f082e7 0x1d1409387491962 0x1b1431286a104be 0x13142dd852d0d7e) (w 0x19d420686a502e6 0x3a0c53040f19002 0x6dc013412786d2 0x200441088191362)) (q (w 0x5ce077881e804f 0x309c23a83f71d41 0x9c411812702e6 0x26c430a81b7103e) (w 0x29e2013c82d1002 0x4bc078881f0012 0x200441080271052 0x38ba013c8191362))) (q (q (w 0x1a9468f40f18992 0x1ba093c40d0bda 0x193423b80f30bc6 0x248c6d0836b07fe) (w 0x7dc63981271bce 0x10dc6aa811b0582 0x2c34e881f09de 0x20044108675004e)) (q (w 0x20a2013c9b1088e 0x29e428c806f9302 0x2440c882d0d2e 0x3ce3ea8df70016) (w 0x26c407980271055 0x30c468740279042 0x1f7410d803c81e7 0x327c34e8f550016))))) (q (q (q (q (w 0x1a747aa881d0c2a 0x2ffa01ec8210016 0x1a642a9859d1b7e 0x299c42385ef1bca) (w 0x23a42f2803d1052 0x9c34e8f550fba 0xf6410890711c2 0x154c2c78c0f0add)) (q (w 0x49e2f28a670d32 0x4be37586490ecd 0x155c34481271ad6 0x241c0058c89103a) (w 0x49e414840d1056 0x313c0b9c0ff1501 0x14b440e882312e6 0x6de0058829081a))) (q (q (w 0x1674533812f0065 0x207401381b7024e 0x20840058c8911c2 0x962019c5b3007a) (w 0x25ac10c8651158a 0x18544118c4f11b2 0x2b1c07c8132825f 0x20620dbc6510596)) (q (w 0x6dc10a821b199a 0xb2416580450bd6 0xcc09785570ca2 0x32244708907007a) (w 0x6de410800b103a 0x1d9c3a187910b89 0x18540978557036e 0x241c470881d0066)))) (q (q (q (w 0xf4410800b1912 0x29c5a88dac8067 0x6ec14a8dac825f 0x153409782cf0596) (w 0x16843448ea50ade 0x113441188c7068e 0x2074013896b089e 0x4be30a882b1912)) (q (w 0xe44203802114f9 0x291c41241b7871e 0x208c0d583690afe 0x36b42f589c9036e) (w 0xb2416586eb008a 0x4bc32886490866 0x322448388e1103a 0xcc01e88210016))) (q (q (w 0xb24145877c825f 0x17641bd81ab1d7a 0x1a24093858f0b22 0x208c34c85530b3a) (w 0x187c4e485e514ce 0xcc0978829081a 0x2074013803d1056 0xce410800b11c2)) (q (w 0x130c019831f1031 0xce410800b103a 0x379468f8e5b028d 0xc8c19283e318e6) (w 0x20a420682c10236 0xf634e867509de 0x20aa093ce911439 0xcc40f8df701e2))))))) (q (q (q (q (q (q (w 0x49c49183ff1042 0x46c1928c731aaa 0x1a7433a84ef0582 0x37dc415803d0c2a) (w 0xce4108033103e 0x13b4077836b08ed 0x2bc5da403d9042 0x41c10383290e3e)) (q (w 0x9c0e48acb01de 0x20ac4108c53007a 0x20840ac84691bee 0x20ac264882118be) (w 0xf641084691bee 0x14a2057c15f15fd 0x59460d881d0012 0xf440f88211032))) (q (q (w 0x1f5453c806e81e3 0xcc41686971042 0x207c00480f109ce 0x19d4587406f807a) (w 0xcc20389e701e2 0x20ac07880ed07b6 0xf440f800900de 0x2640e88211032)) (q (w 0x1c5c52c864f1a71 0x2c6467683e71816 0x34dc06180d3167a 0x311419d406f8cf2) (w 0x2764412806f063a 0x28342d98a791052 0x21241fe83db13ce 0x9c3ea84c10946)))) (q (q (q (w 0x139c01e8033105a 0x2064004816501e2 0x216c421403d9042 0x2084019882d004e) (w 0xd3c1348e70804f 0x2db404b8a8507ca 0x9c4148957081a 0x20ac5ae81330f32)) (q (w 0x20640b28009007a 0x2bfa004c0f11042 0xc1458a852d07b6 0xb3c0da83a0804f) (w 0x37dc077882b11d2 0x206418f800b103e 0x2e7411a8ae48067 0xf94179859b0aa6))) (q (q (w 0xb0449088230bca 0x1a7403888e9085e 0x322418f86150a3e 0x207c41286991032) (w 0x2004019881d0e96 0x8a4155403d8012 0xf744ba819080df 0x179424e8c1701d6)) (q (w 0x3b603b831f15aa 0xf644ba889f0dd5 0x308c3fe8e3d01da 0x208c4b9872d1bd2) (w 0x20ac38481a300de 0x147c4128699007a 0x1d2c40f831f0c2a 0xcc40e8c890012))))) (q (q (q (q (w 0xf640080771032 0x1cbc54c83590e71 0x1944149871b0e8a 0xb3c108825d0c9e) (w 0x6d44478dd3122e 0x322418f8077007a 0x20644008033103a 0x1414695881e8067)) (q (w 0x207201ec00909ce 0x1dc038808d0f3e 0xf4125859b1046 0x206430a80090a3e) (w 0xf6019882d1002 0x1c60048c611bed 0xf4046cdbb0011 0x1c1c2fd80711056))) (q (q (w 0xf60048033105a 0x2bac40f83691ac9 0xb3c32780e501de 0x143404688b50592) (w 0x283a046c009036a 0xb2434b8d650cd2 0x3bc1b4864f103e 0x36442c3858301ca)) (q (w 0x6d4004808d0bca 0x20b4383803d104a 0xce00488010066 0x25cc01ec157152d) (w 0x155c33b881d019e 0x20ac7328f350162 0x206430a851f0faa 0x180437080330392)))) (q (q (q (w 0x23634b80090a0a 0x232c5c180b91039 0x206434b80090a0a 0x1f5453140ed904a) (w 0x1a5c00485050e0e 0x7cc02681c681e3 0xa042d0819703da 0x1340768822809b)) (q (w 0x179401982d101e2 0x22026c08d0c06 0x23640f88251ea2 0x232026c6e1009a) (w 0x290c4a1408d8dc2 0x16842d988230d7e 0x3b741f6863b0c72 0x1bdc34d86b30d62))) (q (q (w 0x19d404685050d2e 0x1c1c02680711056 0x209401980090faa 0x10847988394809b) (w 0x16cc31c807187fa 0x2441189731486 0x1f747378f44811b 0x16cc21785f30be2)) (q (w 0x3bc431a869d11d2 0x185404685570b42 0x207418f88250066 0x2064026882d1912) (w 0x24040b087b6811b 0x2064019825b050a 0x2d1404187a681db 0x1a7421781611f1a)))))) (q (q (q (q (q (w 0x310c52c40f1863e 0x46e3c384f70732 0xf9c13a82f31999 0x17c4078811b0ea6) (w 0x23a4160842f0be6 0x234384882b0d3a 0x72430a80090a3e 0x11a418f88250066)) (q (w 0x2c644881d01da 0x236026882d1032 0x20ac4748e5f1c19 0x3c640f8df701de) (w 0x192419c80f908a1 0x12a473486eb05da 0x20ac38481a30272 0x207464485e511d2))) (q (q (w 0xc7c078800b011a 0x24412804d105a 0x27b2026c0331032 0x39a437580eb14e6) (w 0x1c431d408d863e 0x4e4076808d0bca 0x2c40e8c890346 0x242b18df70e12)) (q (w 0xcc026859f0af6 0x315477c40719032 0xb3c07c865101d6 0x6541208901122e) (w 0xf9418f8ad5173a 0x132c25c892281db 0xf9407681f91632 0x2074474842f0582)))) (q (q (q (w 0x1a7465a881f0016 0xc7c038882b0cea 0x167c2bd88190c2a 0x20b2038c033009a) (w 0xcc026807108e2 0xe52019c0090faa 0x33c0b7404d80da 0x3b60758f3880e3)) (q (w 0x78a078c0cf0bd6 0x3bc01988290106 0x11cc2048d528237 0x1a7c27186251cee) (w 0x25942de82690c92 0x207c0ab811a824f 0x1b4825411b9032 0xe4c5968651040e))) (q (q (w 0x2a1423a8bb503a2 0x632097c0ef06d6 0x2e4059413993fe 0x20a479587b7026a) (w 0x2064019811b0a0a 0x22059c009105a 0x4d641680b31932 0x5be40e80b91031)) (q (w 0x46c0048135091e 0x6563d88818826b 0x22c4fd825b1829 0x207446b813b0a6e) (w 0x46c2348535032a 0x2409a881902d2 0x1ec440e41358166 0x20640b481350a7e))))) (q (q (q (q (w 0x2a405980090236 0x2a640c80331052 0x2064059c15705b9 0x2a44158cf5062e) (w 0x2a641680090236 0x20b407289e302dd 0x4d6054811b0012 0x3b9c09dc9bb1fb1)) (q (w 0xc5c40c81570672 0x39c09a882b19ea 0x2a4019882901d6 0x2a6004882d0236) (w 0x187c31182150b95 0x36b43ca84010bda 0xeec1a884bb1532 0x3ac7098451089e))) (q (q (w 0xb1c2c1411b81ce 0x1a644128a670dd6 0x1924216864d091a 0x2406785070236) (w 0x2c40e8c891052 0xcc41580a91bee 0xa544fe411b81ca 0x188c10a83b8826b)) (q (w 0x46c0ca416f8c3e 0x2a46fb800b103a 0x259c414411b9056 0x37320d1c0a90066) (w 0x71e03b81b7945a 0xc320adc0ef02b5 0x2c40f8d790b7a 0x19d428e41f9903a)))) (q (q (q (w 0x206418283148453 0xcc41480a90236 0xa4c0d18b088237 0xea470586f308da) (w 0x46c1b4881f09e6 0x17b42f7869d0af6 0xb0433a80331052 0xb643a241a38152)) (q (w 0xe4c56a80b501f6 0x315458a85bd0c2e 0x2428f88d1141a 0xcc41485ed0bde) (w 0xea423482c10cea 0xda4054800b103a 0x28ba0d1c1a30236 0x3d1421889cb023e))) (q (q (w 0x17b42f785bd1bca 0x19d401988290152 0x207a08fc0a90e16 0x2074379800b1c52) (w 0x46c1b483a9023e 0x20a405485ed0bde 0x68c37383230066 0x7e446e411f8152)) (q (w 0x68e05480331052 0xc940d1822911b9 0x1a742d588e90646 0xcc41480a90cea) (w 0x1dc2df41f9823e 0xe4c2de87410e9e 0x23445fc8d9d150a 0x23740d1874b03f2)))))))) (q (q (q (q (q (q (w 0x16ac18f8323064a 0x19d434e811f11d2 0x20a405480090a3e 0x47e08d83690066) (w 0x37dc00581951039 0x656054811f1056 0x1ebc75e81131215 0x15d42b7819d0bb2)) (q (w 0x25cc34485530b3a 0xdfc1bd8009068e 0x206405688010236 0x20ac6fb800b103a) (w 0xcc41480a9023e 0x2b653e84508013 0x29cc2f6840900da 0x24046838f0722))) (q (q (w 0xda440c819501d6 0x3224234857b0236 0x2a46fb800b103a 0x47c41580331052) (w 0x191c05d88188013 0x244128a670b02 0xcc054811b06d2 0x2e38489088013)) (q (w 0xce26a84dd0fb5 0x214a046c3bb12f5 0x3ec0ea40a99916 0x47e06f8b8e8237) (w 0x4020cac0e71815 0x166c2a141a38936 0x1ac437d41f98aa6 0x277c58042298d2a)))) (q (q (q (w 0x32c54c8ac08497 0x1dc0ac81a31536 0x966384890c8347 0x2e6a186c02f166d) (w 0x347a18ac8fb04c2 0x1c921a6c8a3187e 0x316c3c94359852a 0x217a1d0c6930b4a)) (q (w 0x23da1dcc86d0e96 0x39c0758e7d0236 0x6d449f8baf0646 0x6e462282468237) (w 0x8fe192823f0be6 0x91e017874b10b9 0x941d980eb1251 0x14b408484330862))) (q (q (w 0x1c4c47389af0206 0x5641d9c4c3019e 0xd565d983548777 0x2e3418584c91b3d) (w 0xfb6072889c87bb 0x113a1fbc3dd1129 0x2c943df44039e8a 0x25ba209c8531012)) (q (w 0xd1c671444d81aa 0x219c3a5885888d7 0x11be3478b4288db 0x2192238caa510c5) (w 0x1f5c1e9449d861a 0x1b7a0d2c1a514e2 0x3b2c80144a985de 0x1d2c431453596fe))))) (q (q (q (q (w 0x150e18183e68a6f 0x16fe41b8e951061 0x28422e5c71f1421 0x21400440c5818a) (w 0x17f41bd842a810b 0x17f658a8afe8857 0x1a9614c80df057d 0x264236fc4e9200d)) (q (w 0x3b12389c5b50cfa 0x16ec18a47258632 0x9a43628b190b6a 0x1ce628c821c8e5b) (w 0x1c4c11684490d09 0xd6416744498b6a 0x301c6be43598596 0x641d68c468d0b))) (q (q (w 0x137426d800f002a 0x22445808f4e875b 0xd3c4034753851a 0x1e7e00790528f2b) (w 0x1eb43d489630d4d 0x20523d2c3690682 0x25440947af860a 0x3847ab8d408f63)) (q (w 0x1ebc40147b78fe2 0x1fd618288328fab 0x200600c8015160d 0x1e7a40cc6a311a1) (w 0x3bcc573479f802a 0x200240ecb4716b6 0x41a40fc4d709be 0x8d41744821979e)))) (q (q (q (w 0x208e2bd81ab0416 0x3ff2412c1ab1a39 0x2a3c3a248298e86 0x20ae1468a451966) (w 0x32a2416c50710c9 0x210e3108625076a 0x1e4a423c347115d 0x3da242dc0f501ee)) (q (w 0xc645ea489d836a 0x110c2888fa6913f 0x231e2878ec0915f 0x10e632984390e2d) (w 0x3d8a46bcff908b9 0x20ea470c71d0e66 0x130c403483b965a 0x1b406881049213))) (q (q (w 0x24a62868816921b 0x15242a58509139d 0x5c632b81708a97 0x273c76084ff0a89) (w 0x13fe115854b082e 0x15160dc81bb0f4d 0x239c2618e591a6d 0x15f4161454b819e)) (q (w 0x281c5be88f51b22 0x1bca161c0ef0bce 0x37cc2d584f5064a 0x19d46ba88dd11d2) (w 0x32c54c47a78d3a 0xcec5cb8fd891cf 0x29a404748f598f2 0x2f6c6c78008811f)))))) (q (q (w 0x363c60c4943817a 0x18fc323814b101a 0x205c05283750eb2 0x2c439a871f0f3a) (w 0x14841cd874716f6 0x1b4032840d132e 0x11e41c8838f17de 0x250c5a18461068e)) (q (w 0x12c42bd81650fa2 0x1a6440183691c62 0x1a2c25b843d06fe 0x29648484c9102a) (w 0x20243a584c917f9 0xa5814a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,1324114371378741267),(3,139649050722388),(4,1474612),(5,76473450493253093336817872),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,32987496529925),(19,37783211944483659157348384),(23,16980287575),(25,9335065932723589333078),(27,631423777459952433327488295118),(28,292768064733552672),(30,287232617627406266206161010708),(37,999917878961578119),(38,5369266181),(40,626473226745202411857485766718),(41,596759038545247553771170816135),(43,405366852517289988),(45,7305658333200229924999),(47,18610956671574681050394330355585925124),(49,436901396496064544),(51,26391030841351),(55,633901773564576426994425036968),(56,5704392712),(63,8523620417),(65,262151),(66,1026874047126208553),(68,1153060607929049172),(70,563017031415865413),(71,122106193817057960648998944),(72,69826572197929),(74,1819516376227217440),(75,6375989316),(77,33852062992223840661471248),(80,62129789829217),(82,8523292070745146630184),(84,117661971955753),(85,2353014560199572494190393604349958),(86,287227781665909421101667106820),(87,4612208489316517265473),(88,631425893670518139329705582754),(89,4362584086),(90,26642366473),(91,1085494519158989007),(92,8389304385),(93,69827176546369),(98,37783101264014815430705172),(107,77380587498748243787415740),(113,6509740049),(118,163847),(120,63777849122894),(121,4685936918816468164630),(128,1783495277937262624),(133,405366852517273606),(136,118210050556051),(140,572019279445434400),(141,69825901010985),(143,9298118379386046562428),(144,53332622712849),(147,2555893130132949983864380214059030),(149,74357719601440902302318798),(150,1157494381789184064),(151,4169423580052991901775),(152,1135041258865319988),(153,53332018831392),(154,10847144904494917246982),(155,6510256169),(156,250089579527973190441698926596),(157,2398351474450426380294),(159,8389042212),(160,7674638251220450508936),(162,636377653311096785366848798888),(163,69827377856572),(165,8449599695888791535749),(166,17593729712135),(173,69826438160422),(174,8389402641),(179,1144006668691431464),(181,287220224957064504800886964228),(182,572019281995571222),(183,279807697290302658488111005712),(184,1130524467044843668),(185,508960088770486293),(189,17114833059),(196,80273342496881),(197,30527775292244086690578438),(198,10773132750418941878276),(199,10773348923201055662084),(200,35062243352582663004782598),(202,31131979902594524645613572),(204,68726724763669),(208,596759038729724023150615363765),(209,8523620393),(210,5192923329948073398542925179461794),(211,1026915284316102788),(212,14228693133),(215,34155696606866874814832688),(219,4686035992507154874376),(222,20771540461074679608144308315275444228),(225,279803768539697356875224891396),(226,95668787273862),(227,572025877991596054),(229,34154552760083626718183428),(232,5369282601),(236,55528894357545),(237,68727060791341),(239,311994743623349224523654709292),(240,1148557008704381118),(241,508942494168432646),(242,1139532216055480416),(243,32946733884750300017180716),(244,139102582898752),(251,8523595835),(252,1085494519158710445),(253,220455974060076),(255,77380587638373577205080233),(256,13221224527),(257,34155290724449109202223108),(258,9076766473641289064489),(259,5838544903),(260,563000536660975636),(261,30829748429675369062522886),(262,102266259734690),(270,8523395679932774629508),(271,12818325564),(274,76473782561672966145056988),(276,9445881510652762874046),(277,77380144799408472895103136),(278,4612208498113348542484),(281,71334445664062866655125668),(287,69825900986415),(289,1153060607592603709),(291,139104327958615),(293,5838807047),(299,4648867770489419169814),(300,76473450434700799750308045),(307,68723839180817),(311,9003092097782495125521),(315,69825297129531),(318,8523409190731657134287),(321,1085469776657268881),(323,46730720731144),(324,46733808074805),(327,29139809861637),(328,508963389520404559),(333,9445872501254350430382),(334,6509895700),(337,32988905898004),(338,216057591799814),(341,9445872508951536042172),(344,11953940565910712549380),(345,563012082607071317),(346,35736879628309),(347,846777897163456660),(349,55531914567716),(352,69827377741886),(353,4686022497656023867479),(362,8892267504412428337297),(364,4094124054),(365,1837537925454864445),(366,35738288914454),(367,38387195225429858958237718),(368,69823015378970),(369,5132068673492159704934043357618208),(370,2140029502324570472454),(372,628947897750361596845895303334),(373,9076897086833086128283),(390,139103522553943),(392,563017030140862524),(393,3557031941),(394,2211030262009598127979195036737580),(404,2147663877),(406,6510190624),(415,887298196832829572),(416,896305396087570564),(417,950348591616016516),(418,124804368744580),(422,38387564160312983222321196),(426,3726679202636423757844),(427,4280027476154086752261),(428,279247368904425476),(433,116561924366468),(434,125358017388676),(435,125358554259588),(443,1148557009375371469),(446,9076798001593970188423),(448,117661570228358),(449,126457663250566),(450,9335137994716412027049),(461,224306412503116),(463,923326993851793540),(464,66498890031626628633772096),(465,62128917159968),(466,932334193106534532),(468,69827377602630),(469,986377388634980484),(470,76472860120873842840051777),(471,119860593524899),(473,6510256160),(476,138552828133500),(477,794709),(480,252558206309889687446362308612),(484,9003056068993060839629),(487,563009333828001883),(489,9445872513900143747292),(490,138554371768461),(494,8389402677),(497,69826572378191),(499,224854020571180),(500,563012082607079492),(502,83018832584736),(506,633902378470275654318923940002),(507,1135039055009685557),(508,131957436235919),(513,2535588428238272295368801196015636),(514,222104905957396),(517,116556621840445),(521,7896161319037331750944),(522,33853465129440271045066768),(530,563013732344258651),(531,74357129229057795259891720),(532,131956429430928),(533,8892375605649576943782),(535,4612235521357964099629),(539,572025878663061551),(540,982961267710176212354966011908),(541,70126147164347284642439316),(546,31133455799766751480676356),(548,37783212016544551260422197),(549,574473393843658247406673633301),(550,50583239565348),(553,50583239688212),(554,9076811516241478590662),(556,130300651741281),(559,990910679573102740),(561,69827176439887),(563,4161183766),(565,1062977070776754213),(566,126458200227942),(567,8449599695888791928980),(568,139103255052384),(573,59927746158624),(575,10134233129),(576,161634048081939),(578,999917878962077846),(580,963850593599782997),(581,4026966066),(589,53331481591816),(590,139103523487844),(593,563003285440143392),(594,15436669071),(596,46733606740021),(597,9408924972111030304974),(598,56631425908743),(624,633901773564567340621071032340),(625,67625804152854),(637,12913288357382778961998),(639,5192928280800945811979900732833832),(640,9445746396066469290144),(650,1148557009375387855),(653,1819516376227102752),(654,63778050498645),(657,127008962273404),(658,5192893617573409530840947704479812),(663,80273342496801),(664,55531041947701),(665,139652339761278),(666,14905541204447678767136),(667,123159664394325),(668,261234070107889670),(669,14462706748440755486726),(671,8302025743299115614368),(673,15089999637986056552494),(674,3800412117041284440085),(677,522470888793817120),(680,89618654216292),(682,15436906723),(684,77078319285472674971369662),(685,9408979023553701355727),(686,1103503968993730758),(688,9445881518900643741918),(689,1139543212379873367),(690,572019281996062765),(692,218256615055366),(693,712721),(694,74357129229057795259965472),(697,1062977070777794724),(700,21103522825090609554189205278069669892),(706,9076798001586788524070),(709,563013732679721037),(710,42374213577181429352227435052864430230),(713,8449613206687674122437),(715,4026966036),(722,990910679572979859),(724,4868352778273971378819967776604294),(725,4612235521361185718349),(726,563012082741321813),(727,8389533793),(728,1819516376227127328),(735,1026937267568418857),(741,309519165554809363059594805252),(750,73753035317191154129543332),(751,6241558561),(752,1135039063399170220),(753,4686036008454100631597),(757,4280059003000812896262),(763,311994743918447590107106361362),(766,309520072249210128120416796704),(773,5192928280801130306443336580513926),(774,222108932644896),(775,1080995317645164718),(776,77078356133924276428005582),(777,26643423241),(781,131951194325124),(788,12684009492),(790,9445881521099734106327),(791,33853944789819433645621292),(792,8389304373),(800,29140346839060),(801,110016824881920224040419396),(802,9408979020804720935127),(812,1013423728363749521),(814,6308946005),(817,9445881516149313994914),(818,999917878962077875),(822,69826572197910),(834,2353026939601072323791944604401710),(850,9002970478057132163219),(851,127558852305022),(852,46732801286149),(860,9335137996365679403184),(861,309519165997522238921022537734),(866,68726725247036),(867,2535588431865418743148354831089696),(868,1966243),(869,53332153065494),(871,4280059002999605207060),(877,1153060608667254972),(879,53332421566486),(881,8194407951708271570803958917775410),(882,69827377504288),(884,572024229395554372),(888,6510329933),(889,314474553079719074496963362862),(890,1148555359436914863),(894,1153061708313116862),(895,1135032458745126981),(901,69827377856597),(902,76473561182726933536538812),(904,213856219611140),(905,563012082607030340),(906,216055242866692),(907,218254266122244),(908,4612100396326712680468),(909,213858904293420),(910,222652312633348),(911,224851335888900),(912,77077913376038260135559344),(913,119860593524800),(914,68723839295520),(915,4649007399672469897292),(917,4169369527510876299296),(918,2535588436701122021606871529914417),(920,3252517),(922,3350821),(923,3186983),(924,9408879927867479441540),(925,3252519),(927,2140020493476518051844),(928,216057927548972),(929,213861052039244),(930,217707194990636),(931,216060075294796),(932,222105241501740),(933,712789),(937,2352974935237687842087255090020356),(938,3556909064),(942,3252549),(943,3318085),(944,56630687809558),(945,1035888394213261353),(947,522470888793849933),(948,3318087),(950,220458121805900),(951,222657145061452),(952,217709342736460),(953,9003002018100078084165),(954,216060880781411),(955,2662693),(956,60480052314153),(957,4280099542545560346656),(958,76473634987712128990503090),(960,3006815),(961,3318111),(962,1026900988382969956),(964,139103590449315),(965,277313379838514095941117673481),(966,3285359),(967,954843394345042004),(969,80273342496832),(970,954855486757838888),(973,1134987379439861884),(975,981900731069595794),(976,1143994578694602878),(977,131955757547605),(978,574474001959604417141375287428),(979,572025879736991831),(980,963850593599782998),(981,1035908187637710950),(982,1008886589873487968),(983,1134999469436674088),(984,122110362974873402783105056),(985,35736879661073),(987,73752592536779441709686917),(989,4169419075903608242180),(994,69826572378177),(995,67627347927078),(999,563003286044188737),(1001,53330676514864),(1002,138549739888680),(1003,76473561187227784720392404),(1005,981902380337037398),(1006,69827377856604),(1008,1139534415213011092),(1010,1148557009375518910),(1012,9408924968811891458255),(1013,17114325155),(1014,9445872508951535780027),(1016,8117540287063797440645),(1017,508942496182009901),(1018,117656133484605),(1019,292768064666263573),(1020,311994743623349231121865490508),(1022,55531042119757),(1024,131956026753228),(1026,37783101264016467181445183),(1032,7584096350),(1036,38387933104204405648506956),(1037,454900949786730537),(1038,1842190506357235744),(1039,1139542661952872654),(1040,954842291477151766),(1041,345767763420896643920313983711795510304774),(1042,9408924972660920205351),(1043,5192928284428313638700532328046624),(1044,30226466282644251840389124),(1045,4611956266294424485929),(1046,1026944425064693846),(1047,37782510954677715259981856),(1053,508950742586220566),(1057,279807093676073700546348187692),(1058,62871780490838325389951121),(1059,574473393843797858995122118676),(1060,563003285440168001),(1061,77380144857964065217847501),(1062,6308946002),(1063,11953940565911384195142),(1064,12027736550504988786756),(1069,118207634505792),(1076,2398355985748044619813),(1082,6912925703),(1087,56631426015279),(1091,4169401059305471877152),(1095,6912548900),(1096,4279937393165282484265),(1097,50583239294981),(1101,140754601959511),(1102,508963387104108580),(1103,213859374194732),(1104,53332622934095),(1105,69825297276990),(1106,5704745013),(1107,9408812373322977894598),(1108,56629546762262),(1109,56631157776406),(1110,68726255427661),(1111,1126020867820282043),(1112,81919858106429),(1113,222656809050118),(1114,1153061708313116883),(1115,563017030409134125),(1116,851242456342405152),(1117,51682885484566),(1118,14610258203372723290121),(1119,508967236401504301),(1120,9408839395470833500310),(1121,572025879938170940),(1122,532533),(1123,77077249216676667621441576),(1124,8389304380),(1125,60480052568134),(1126,8302021240249244057760),(1127,4362412052),(1128,3542202753600629358668),(1129,77078356138423477673042082),(1130,77380661380308377741394082),(1131,604183958291987807583545737422),(1132,55531511914532),(1133,9335137996365948010692),(1134,69827377872990),(1135,5704687652),(1136,30226281675571031682629636),(1137,572017632124526614),(1138,15302557813),(1139,26642407445),(1140,69827377872958),(1141,9445881522748867313852),(1142,508950742452011053),(1143,69827176415297),(1144,77078319244940828349309135),(1145,9408979022453115945148),(1146,122105308247244381937451040),(1147,3557064724),(1148,3556843525),(1149,3320765255823988736044),(1150,68727060570153),(1151,9445872508950931939516),(1152,69823350833184),(1153,522474188402360356),(1154,633901771608703570847132786756),(1155,69825498669118),(1157,1139534415481462938),(1158,3556950021),(1159,522464290583093301),(1160,1148557008301629628),(1161,572019281996005438),(1162,572019281996062790),(1163,69823350849574),(1164,62126769537041),(1165,74357940935341591244529842),(1166,563013728652902436),(1167,8302025743848468381841),(1168,38388006963242141405921340),(1169,33854018585810625662386222),(1170,69825297129494),(1171,69825297129510),(1172,1013432522980180008),(1173,9445881522749001547998),(1174,9408947493957323702462),(1175,522474188402237481),(1176,1139514621721690274),(1177,9076798001594171441302),(1178,130307430326404),(1179,63775701377060),(1180,68726255132717),(1181,1139534415615606868),(1182,9335097462319832735908),(1183,4161183782),(1184,9371945884229978734734),(1185,7859209280796557885505),(1186,486444291267928132),(1187,9003074085041039228997),(1188,1148550411231920273),(1189,69823350874150),(1190,522471988305362964),(1191,117659019157544),(1192,53332018872373),(1193,463926291520200745),(1194,125350030385216),(1195,62128917282848),(1196,633898146676441616215547707565),(1197,9445818464106941382829),(1198,508942496181854240),(1199,1157565308813050080),(1200,1148555905367113890),(1201,69825498636358),(1202,4612235521361185349677),(1203,69827377897573),(1204,10133700616),(1205,55531511914578),(1206,8449622213886928781460),(1208,4698177577),(1211,8892402627796626964589),(1212,10133700628),(1214,161082346160172),(1215,81919790981188),(1217,62128917102633),(1218,28715161434176124608938005),(1219,563003285440045109),(1220,117661972627496),(1221,62128917102660),(1222,60480052248614),(1223,563009333223923732),(1225,68725651431484),(1226,563000536661000252),(1227,1080956276055875593),(1228,17531343052985563626119172),(1229,55531042111558),(1230,9335083949869669720237),(1231,4280027468455894876180),(1232,9002839869819446468756),(1233,46732801359908),(1234,9408979020803177095330),(1235,11275468809),(1236,8301967175058919096456),(1237,69825297104947),(1238,4280131069390273093677),(1239,53332622876704),(1241,9408965512754617868478),(1242,1148553160883396798),(1243,9298122900030184144946),(1244,1153061699789250623),(1245,222653252255750),(1246,3557081110),(1247,9002984002601855197205),(1248,2576145827361679707859188527251496),(1249,47833453740054),(1250,8560320698775009263749),(1251,70126220964851420994281604),(1254,68726255165481),(1255,8302030245798761267240),(1256,29139205799955),(1257,55528894308390),(1258,56080931921960),(1259,1148553160883421371),(1261,572024229395554336),(1262,53332153114677),(1264,77077544396055360070746152),(1265,1148541614467752086),(1266,563017031214342189),(1267,4649007398023202455628),(1268,35738154770449),(1269,9445746397715198877729),(1271,1099005867796832419),(1272,53332622827552),(1273,68725986828350),(1274,9003056068993060470893),(1275,9002984003701568995476),(1276,4362256392),(1277,8389140528),(1278,10847144909993683369990),(1279,161085232160777),(1280,3221561382),(1281,495452589698629654),(1282,8892267488468502978696),(1283,572024230469492830),(1284,68725181480980),(1285,62129789599789),(1286,68726725238869),(1288,15053106176229332672544),(1289,1026867449788104724),(1290,60480052568102),(1291,563017031415930940),(1292,270245116848013317),(1293,38387490413869084560539692),(1295,5838905385),(1296,9445746394417134674080),(1297,77380144799408473029337248),(1298,9408979020803647135934),(1299,13429734148748914237484),(1300,563012082606833700),(1301,7583858705),(1302,572025873629356040),(1303,69827377725500),(1304,53332018733109),(1305,16913170549),(1306,105014636109975),(1307,9445872513900143747260),(1308,5839003656),(1309,56630687973398),(1310,9076843046387410083975),(1311,508942495108038678),(1312,572025879736934494),(1313,59380540940373),(1314,562979093835259945),(1315,8892371100950437871782),(1316,126449676189737),(1317,995364245313167381),(1318,572019282331623472),(1319,4685981960860659458085),(1320,56631627399206),(1321,6509740040),(1322,1148557009375109293),(1323,3136216737647807332357),(1325,633902378211998707192077582498),(1326,56631627604047),(1327,9445881518899099295766),(1330,38386604799000265638330372),(1333,16913301621),(1334,77380144799411771899838671),(1335,55528894308372),(1338,63775231475731),(1339,5132046386042113369233624588132512),(1340,62128917282881),(1341,563009333827960868),(1342,3136320334185749331972),(1343,6778749013),(1344,62128917086216),(1345,35737282281494),(1346,62128782958640),(1347,5839003689),(1348,60480052543529),(1350,59380540940356),(1352,8892393620049025999012),(1353,9445881522749001416894),(1354,131399223705648),(1355,287232617627406259058530058260),(1356,26642407428),(1357,2751725588),(1358,572019281996062761),(1359,37783211944482009554362400),(1360,309520072249196622269337010208),(1361,369309464572100627),(1363,2751725573),(1364,60480052568105),(1365,5132068673494926788620288161873952),(1366,1515561),(1367,6778568709),(1368,34637837836320),(1369,134702322122836),(1370,314465183056012789434441646124),(1371,508942496047636512),(1372,508960088569380905),(1373,27179261958),(1374,4990069521537040652818874308886696),(1375,563013731203326020),(1376,2751725590),(1377,1148550411634614491),(1379,37480722248671019093557292),(1380,572013782223036457),(1382,508942495107956742),(1383,495452589698629695),(1384,522470889196527684),(1385,5838979091),(1386,507923),(1387,69825498669088),(1388,311998673111909853079594975308),(1389,9445881522747390746814),(1390,15033098304),(1391,8389402718),(1392,292767513970909190),(1393,13221855373),(1394,74357719601440902301991080),(1396,8892262985418631422092),(1397,56631426072617),(1398,3221561380),(1399,224855966539780),(1400,77380661434362020106969276),(1401,138553499295951),(1402,631425288912419899384035377314),(1403,68727060570129),(1404,69827176046639),(1405,55531511914501),(1406,8523227183),(1407,37783211944480909438754848),(1409,9445881521099398504673),(1410,4169428067156723154950),(1413,26642481172),(1414,161084493905996),(1416,76170739305852197136924732),(1417,633898146602546530435076145214),(1418,563013731471810620),(1419,4648867771589669011500),(1420,563013731270271035),(1421,68727262117947),(1422,9408965508355497582782),(1423,62129319895105),(1424,846776247023599764),(1425,14905203422929881440260),(1427,37480832969667857997201452),(1428,522468140417458244),(1429,463924644199129120),(1431,56631627014151),(1432,33852284393686771224117264),(1433,92368640671764),(1434,314470622262839742549553627152),(1436,13429788193594314162225),(1437,125358688600164),(1438,4612208486566060204064),(1439,55528558764037),(1440,1139542110049312935),(1441,9003002018100078477460),(1442,572025876515348512),(1443,2751725575),(1444,68916446482411162749247630),(1445,8389361717),(1446,122609975935040),(1447,454892702778163205),(1448,56631425687559),(1449,1819489987478298665),(1450,56627600588807),(1451,463926291318824992),(1452,9408974517205159870566),(1453,46731995906053),(1454,27448221728),(1455,59380540940324),(1456,56631426277455),(1457,982953710964482848851849428996),(1458,6644285462),(1459,103908211408928),(1460,1135029716073300092),(1461,12818202662),(1463,522476937315917892),(1464,4280131069392286261293),(1465,53803619178460360269627444),(1466,14363033664),(1467,37480832969669508069965868),(1468,37782363308677427955613740),(1469,3320765255821505380356),(1471,571992889958408224),(1472,563009333827764284),(1474,108312969494662),(1475,37783211962496956544557092),(1476,6510116881),(1477,22542538678277),(1480,9408979023553500029150),(1481,1085494518219399313),(1482,9408947493956987895931),(1483,56629546852399),(1484,46732801286166),(1486,33854018585804027250196524),(1487,563003286044188704),(1488,9335137994716478775460),(1489,68725584339004),(1490,118479379406200023820910633),(1491,999917878961684551),(1492,9408852906269715611783),(1493,73752887684684622807072900),(1494,8523669591),(1495,56628405936150),(1496,1153060606586691772),(1497,53332488609824),(1499,9335137998564702724284),(1500,6912925715),(1501,68725987065921),(1502,4698177541),(1503,604183655986736918782690312340),(1504,633902378211985201893505482950),(1505,77380661402831873436385442),(1506,1824027674583752780),(1507,1783495277937418316),(1508,1004420928631717972),(1509,122609976574016),(1510,563012082606932016),(1512,69276145549399),(1513,9076798001593969721415),(1515,954843394345042007),(1516,162180112728070),(1517,7859209291242790887558),(1518,139103657705574),(1519,562985690569449504),(1520,2515298598550835377058386100469804),(1521,287231106839147705184037732372),(1522,261234070107865097),(1523,46733606690833),(1524,16980295843),(1525,6493974569610130817159),(1526,1044962115666501697),(1527,53331616104480),(1528,69827377619015),(1529,69827377242133),(1530,563017030878896181),(1531,5838733319),(1532,69827377635407),(1533,8389304402),(1534,756672912958324776),(1536,9408947497255321641123),(1537,56629211316271),(1538,68726255534157),(1540,56629546967087),(1541,31131979902594524645572612),(1542,56631426146372),(1544,6510329873),(1545,55531042127925),(1548,722992045518114597826852093956),(1549,53332622876737),(1550,69823350931488),(1551,4612194980715181908021),(1552,563012082606972988),(1553,55531042029576),(1554,9999933505),(1556,62128917299232),(1557,73752777022235678772707524),(1558,62129319985231),(1559,60480052568111),(1561,604183654732200676539210301572),(1562,11207893011),(1564,1153061708849963198),(1565,9003096605238333579428),(1566,9076770979996407218326),(1567,572019281391935567),(1568,37480832969667857997201445),(1569,68726255476821),(1570,6912614447),(1571,981902380739707084),(1572,62128917241921),(1573,8389435477),(1574,222653252263942),(1575,55531511914516),(1576,436899747497435168),(1577,563003285842878496),(1578,522469789684899860),(1579,4362412038),(1580,5839142982),(1582,6509740052),(1584,1148557009174143191),(1585,6509994006),(1586,53330676203540),(1587,549493036313886773),(1588,60480052543575),(1589,9445881516150320775343),(1590,463909248888594464),(1591,46733606690866),(1592,8302034753247350751377),(1593,4612235521360111845453),(1594,76473450434700800018350225),(1595,9445881521099398504670),(1596,53330676531260),(1597,68723839320096),(1599,9445881516150522241214),(1600,5704785973),(1601,5704785961),(1602,1153061708313141438),(1603,9445872500154771898583),(1605,117653516230697),(1606,4161183751),(1607,9335065929974743187604),(1608,240188176125290674740726480900),(1609,1148557009711145135),(1610,9002984002601856114836),(1611,69827377741889),(1612,9445881507353825247377),(1613,9076798002144061571207),(1614,1080994217999245484),(1616,68725181521973),(1617,72846340682231216505757705),(1618,9076838537839242788999),(1619,9335137996365948010660),(1620,34156250045217882449068076),(1621,9445746396616225063007),(1622,1139543212782297220),(1625,68723503702036),(1626,1044962115666501694),(1630,4362584124),(1631,8389140542),(1632,8523849793),(1633,572025879736934462),(1634,9408884439714182652111),(1635,77380661308244735987212496),(1636,77380144857966262831538351),(1639,1024053),(1640,1823980390281453574),(1641,69823350849558),(1642,69823350874134),(1644,1135039063399170237),(1647,68723839246372),(1648,491573),(1652,77380661380308926557970608),(1653,609136020754362200886062203014),(1654,119688268350334854356123680),(1655,13355221033),(1658,1148557008301646014),(1659,19647000139804861551255560),(1660,508942496181952553),(1661,1148550411634647175),(1662,9335137994716412084412),(1663,1148557009375502556),(1667,4612140919377510178857),(1668,9335178535360133562461),(1669,6912606249),(1670,562985691710398496),(1671,51682885287958),(1673,255035294982229660999998291972),(1674,8523358268),(1676,37936372719621),(1679,4685878361574743728172),(1681,563003285440069692),(1682,563017029805056045),(1684,130300517253180),(1687,68726725247041),(1689,4362256404),(1692,463926293533294599),(1693,292768063592595478),(1694,73753035317191154599231637),(1695,5838635016),(1698,54432000286740),(1700,6308945939),(1703,9261373532570748764310),(1704,631423777755100336306609701014),(1705,4649011904371877331020),(1706,572025879535558743),(1707,68725986951200),(1708,62129185644621),(1709,5838782483),(1710,88255274414892394825711620),(1711,14315123789751604518916),(1712,6308945958),(1714,9408852905719624155286),(1715,62127776063527),(1716,1139534415213011140),(1717,307043285955912527111399260236),(1718,14757823148216879308818),(1719,4612235521359776063533),(1720,1040455223477985427),(1721,4362510344),(1723,69826370846742),(1724,38386900045993434027507756),(1725,53332622811168),(1727,30829305680793252013326340),(1728,2140029502323630850052),(1730,62129789739056),(1731,1008926177124515936),(1733,1819489987612450848),(1736,60480052051990),(1739,5369266217),(1740,283753167957860360),(1742,572024230469533775),(1750,3320796782121629925382),(1751,8117526774614708363397),(1752,9076870067985173766183),(1753,179771359150084),(1754,5838979125),(1755,50583239688245),(1756,55531847393350),(1758,9076870067985174806567),(1760,572025878663061566),(1761,53330676531248),(1762,1148550411634647206),(1763,454892702644117512),(1764,9076870068535266394247),(1765,490945691066671136),(1766,5838807060),(1767,35738289045525),(1768,56629010014249),(1769,56628070391816),(1772,46732801130504),(1773,69825297104934),(1774,27203708975711765798461486),(1775,222105711222816),(1776,16980295744),(1777,37480722248663321169739820),(1778,37783101318059662709833774),(1779,56631157776425),(1781,1548341),(1782,7674566190327676338225),(1785,8523726907),(1789,4280108551390592573478),(1790,180241),(1792,572025877991931983),(1793,1139543212379906212),(1794,9335178536458236108963),(1796,68723839246356),(1797,47833453936662),(1798,5839044670),(1799,1144038011215790096),(1800,4362584112),(1801,55531042127892),(1802,1139534415213011077),(1803,55531041988661),(1804,1062977070777933987),(1805,9482711945103239266344),(1806,28715419661567706661961732),(1807,51133398310982),(1808,60480052510807),(1810,10773132750418941878293),(1811,22541464928263),(1813,633901773564567414845756317716),(1816,6241755206),(1817,802222928558244474498673328177),(1819,1148557007630540963),(1820,8389402704),(1824,255033179472752825838554226692),(1825,508942496182009897),(1826,261234070107906052),(1827,103912238317665),(1830,563013729055580196),(1831,4161232934),(1832,2535578532576713813189424635822126),(1833,20771459338868439557629750568408170518),(1834,572024229798355023),(1835,30226244885681618611650564),(1838,39037293477908),(1839,499956188252192790),(1840,508966136890007569),(1841,35737684967444),(1843,13356277768),(1844,69826370871318),(1846,722987208006830026910370938884),(1847,563013732344012859),(1849,26391030702085),(1850,277327586340361188502256353288),(1853,572019281391763503),(1856,69825297096763),(1857,1148550411634647238),(1860,1783487578738401321),(1861,13429788191944442880044),(1863,4612194985665198825513),(1865,29140078370836),(1866,55531041890345),(1869,9408938474112543907963),(1870,69825498456124),(1871,9003096605238333579460),(1873,508966136890007593),(1875,10773389486384832880644),(1878,1824005679048892420),(1879,222105711403052),(1880,29017724957491957525372972),(1881,563013732343971891),(1882,68726725189692),(1883,1135026966690889852),(1884,56630687858729),(1885,9408924972108949561510),(1888,981897982156013608),(1889,1148557009375502524),(1890,562985691710447648),(1891,140200551743650),(1892,554006529867948068),(1893,1819489987679658030),(1894,1008905279020638229),(1897,4362412054),(1898,28715308972093318854197292),(1899,1153061707239112815),(1900,1040457421158785193),(1901,6494042131851214160008),(1902,1085469776657326242),(1903,14315123785353289572356),(1904,7382818823),(1906,522468140014272531),(1907,62126769430560),(1909,5132046384833039917103665514881186),(1910,8117540287063797563573),(1913,224855832305670),(1914,292763115857379348),(1917,572024230469156911),(1921,8302025743299115221073),(1922,1157557610485874752),(1923,572019282331172911),(1924,4169256919925052817414),(1925,10773348932546904498180),(1927,74357830281905344559308966),(1928,9335137992517053178016),(1930,77078356151939224693342370),(1932,9335178533710396661980),(1933,657599221734219829),(1934,4169256919925052858374),(1935,8265141262350884061334),(1936,116562259910788),(1937,62129319985199),(1938,563000536661114948),(1939,279805279438555332391464910852),(1940,62129655373872),(1941,4362256401),(1942,1148557008704381135),(1943,38083524784858170495696916),(1947,572019282331312175),(1949,574473998380395573308752715798),(1951,5172633493308612027649046307143830),(1954,37782363340203724858834988),(1955,4648867771589668995111),(1958,30225285519868054475153412),(1959,2398360480549229871108),(1960,123703514685527),(1961,68725986926624),(1962,68727664771132),(1964,851279296895164548),(1965,9003056068993060020293),(1969,10773348945741916471300),(1971,1139534415615606848),(1975,1144032512986611838),(1977,77380144848956864553672879),(1978,17046683681),(1979,19647295310230786880356356),(1980,139646432780308),(1981,47831507533831),(1983,14905478154053499658272),(1988,69824827367477),(1990,4362240017),(1991,8486511185232728072233),(1992,508967235126427693),(1993,77078356138425126940483746),(1994,9408979020804250837154),(1995,4279883343371408932869),(1997,131398552305705),(1998,77379554490089513927573649),(1999,522473088689184773),(2005,5839003668),(2011,9335047913926496157736),(2014,14905261979071758606377),(2020,77379554481079016473886880),(2024,14905541230836763295776),(2028,222105711386670),(2030,222105442885678),(2032,125358352932996),(2033,4169401057653117083652),(2035,522450546083667988),(2036,459414994304696340),(2037,68010121088617062100770900),(2038,4685932413567103205380),(2042,9335137992517187502225),(2044,1031444175731146949),(2045,127005673316405),(2052,69825095983126),(2054,69822545518633),(2055,2250741493062791380996),(2057,55529364168745),(2061,9076870067984973611171),(2063,6510272532),(2064,6912925737),(2071,9445872508951536099516),(2072,3557105696),(2073,633901773564567414846898421929),(2074,6509994025),(2079,13221019689),(2082,1153061708514320559),(2084,76473819383094722090934476),(2088,515036255277526834930159779856),(2090,77380587593326032837787810)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x59a1bac6790a95 0x17f423cc815134a 0x152e0b287d118f2 0xd1c5c286130721) (w 0x3edc40b8b43178e 0xbb43d78b21134a 0x204c29483690fa2 0xdfc1bd840714f2)) (q (w 0xffc1ba88070d26 0x200c0b280a50a5a 0x152c33a84788bfb 0x244a185fd18f2) (w 0x14a43e8837f118a 0xdd44038a791026 0x594052852d07fe 0x19d457f44799006))) (q (q (w 0x11e44048bfd09d2 0x14b41ff852906ea 0x2964018165014a 0x14540588377118d) (w 0x2ff21bac6970fa2 0x3f643d844798e96 0x39c40b89bb0162 0x40c0b287d100fe)) (q (w 0x2d0c23e80bd18da 0xe3429684b11dda 0xda4052880f00ca 0x2314004868d09ce) (w 0xecc403843d102a 0x11e4404880302ca 0x1fc40b447d868e 0x204c2fec9a50a97)))) (q (q (q (w 0x1f4423e8393081a 0x2314004880906d2 0x11f6401881508f2 0xe441c785fd132d) (w 0x1f44462800908fa 0x202440a83691006 0x59c47a447d88f2 0x12dc403876f06ea)) (q (w 0x2944078369135e 0x35ec23c8809102a 0x14a42588c291026 0x59423e852b07fe) (w 0x2cbc1ad447d9006 0xe6c3a1871f0eb6 0x17f62948b9f096a 0x10943cc8b2f144d))) (q (q (w 0x33b447d83e70e2e 0x17f42908b19167a 0x10341ff802b014e 0xe4c08481070936) (w 0x59433a8c6d0722 0x2c6459e853887cf 0x1324032867502ca 0x11f41f3816518da)) (q (w 0xda440180a5101e 0x17f6264847c8a73 0x40c2fe8a9919d9 0x59433a8c6d0a72) (w 0x203c23e83e700da 0x2961b48803014a 0x27e21f3cb1509f1 0x1d1439d8005016a))))) (q (q (q (q (w 0x124c33a851f024e 0x202407788130af6 0x49e18e831f0632 0x2d847a888051015) (w 0x28ec23b864d086a 0x204c093880f06de 0x49e18f880901de 0x96223ec6b70fa9)) (q (w 0x54c5ae4259883a 0x332437c45398736 0x14645e145fd8c06 0x18fe27689f08c27) (w 0xde1d3850f006d 0x14a214cc2990011 0x2be431143a7896a 0x86452646f98bde))) (q (q (w 0x55c0668ef48eb3 0x2fd41088ec88f63 0xbec33d847b067a 0x107e20f8fea900b) (w 0x1f7426885ef0de5 0x17bc1f184351bca 0x10241ca43e39d02 0x64c00448c7811a)) (q (w 0xae615c80088327 0x2215ec2bd0011 0xadc00442bf857e 0x37e06f8008856f) (w 0x22070c0e10011 0x1a4c004468d8d1a 0x1a4634880088d27 0x22156c2ad0011)))) (q (q (q (w 0xa5c00442af855e 0xc3e1878008852f 0x220cdc19b0011 0xa7c168419f833e) (w 0x23d64d0800885a3 0x22484c9310011 0x295400449319566 0x25be4d280089287)) (q (w 0x224b9cb410011 0x2f6c00447f18fe2 0x25ee6d7800892eb 0x224c0c29f1d99) (w 0x3b6400448d391a6 0x265e77580089323 0x224d0cf930011 0xa7c7fd49a59f2a))) (q (q (w 0x51614f8144935f 0x224d8d0550011 0x3bb400445a58b4a 0x272e14f8f589393) (w 0x224eccc330011 0x10ec00445a98b52 0x271e4e380088877 0x224dbc29f136d)) (q (w 0xa7c037499d933a 0x6860d0800880df 0x2214fc3a10011 0x47c00443a18d4a) (w 0x7e60fc8008823f 0x32f2004c7b70011 0xc7c4808afd1fb2 0x8c4cf46a582ae)))))) (q (q (q (q (q (w 0x5f448e47b7804a 0x24762b785730d22 0x389a078c67901e1 0x554209499f81d6) (w 0x193460949df8f7e 0x27e61f288d093db 0x283e34e86eb0582 0x28765fc8bf10725)) (q (w 0x289e06e8a570545 0x29360eb8db10725 0x15ca3aac0730ea9 0x29562e7863d078a) (w 0x377252bc0d11f2d 0x188421282d715f2 0x237447481471b3a 0x16ae34e86750b56))) (q (q (w 0x1a54380895f0df9 0x1acc14b867292bf 0x10f434788d694b3 0x1a5c49948d7891e) (w 0x150e17985429267 0x19e39f80670e39 0x16d42de897d1d4d 0x29862f38e6892fb)) (q (w 0x32f2531c31f1061 0x29a618f8a678816 0x22f439d84810169 0x56442980ef020e) (w 0xf8437889228903 0x11dc47181b5035a 0x3bc30a8d0f0dbe 0x1206240885309de)))) (q (q (q (w 0x1bc66878f3b08ed 0x56e0da815b1b21 0x21642b181b710bd 0x214c077902100ee) (w 0x1f720dbc48110aa 0x1b9c378448189a2 0x1a122b1c0ef196a 0xb6427986e716ca)) (q (w 0x1a141f184728d0b 0x167442b8b110b6a 0x1adc2f785ed0ac6 0x71a1f1c0ef0cea) (w 0xf8c40381c781de 0x1a7416188590f4e 0x32d2161c8530cea 0x2eb442c859f14c6))) (q (q (w 0xb0c42e81b7100e 0x193c57541b790a6 0x78443042c38592 0x7864188317063e) (w 0x26621f1c21516e1 0x29ec3898b1b005a 0x143c37b45ef8b6a 0x35a2342c6970d62)) (q (w 0x1bc65db8e15195a 0x87237bcccf107d 0x1bda45ec48f0fb2 0x1c8a45ec8bd1c2a) (w 0xa7a4ccc4d909a6 0x141c64d8999117a 0x1a6421e848f04fa 0x266c6ac8202917b))))) (q (q (q (q (w 0x80e41b8a13155e 0x102453e8dad1779 0x266621884330802 0xd1c1a888e11321) (w 0x155c2198999071e 0x1c4407389fc91c3 0xa347b1872f0e6e 0x11441a383511322)) (q (w 0x19e42bd880311c2 0x36b2470c55701da 0x100407385eb0976 0x1dc0e881050722) (w 0x19e4076820311c2 0x20c41b4883d019e 0x6d41614203917a 0xc5c76b87788587))) (q (q (w 0x2f415e48e18586 0x15740728baf020a 0x1b3a2aec4850cca 0x2e1c46c46658d0e) (w 0x171a367c34f0cfa 0x1a043618bf5077e 0x227c76f499985fe 0xbfc2258d229337)) (q (w 0x24fa225c4c10e32 0xc9a38cc241048a 0x304a0fdc1fb0eae 0x1f54550432794fa) (w 0x1d5e33a88091016 0x1e7a531c4db08e1 0x26ca21fc441087e 0x15ca3cfcc390c4e)))) (q (q (q (w 0x248a4d9c5d1033e 0x258c4718bf10afe 0xc9426284b51ac2 0x3bc2778dc10fba) (w 0x258c16f8fec91c7 0x34427780ef1ac2 0x56e077815a85bf 0x15ca496c6611259)) (q (w 0x19d435f4a719a52 0x1b447b9890894e7 0x172e19485ca8da3 0x205253dcb0d031d) (w 0x202c401815f0eae 0x1d5e28f88150992 0x3d540a3847b03cd 0x1a7435b87af02ae))) (q (q (w 0x1ebc65e831b0642 0x79e23c86b709ea 0x1ed2047c08f0671 0x273c75782671292) (w 0x23c40b870718fe 0xce45fb83171376 0x202c6a48157060a 0x1ed2047c47915be)) (q (w 0x23c401456b8ad6 0x1ebe6998802811f 0x2cf4083823917c9 0x55c58c8c7b13f6) (w 0x1a4c23088030962 0x205433a80bf019a 0x123c21e80bd191e 0x31c23d7c0e50f5e))))))) (q (q (q (q (q (q (w 0xe441c789a707fa 0x28ba22ec45d068e 0x12c426d88150faa 0x121c1b4865508ba) (w 0x205c247843d090a 0x117628387af13c6 0x27ec361869f0e59 0x1cb640a88030faa)) (q (w 0x1cb45178e1b1025 0x152425886750faa 0x10640b4850b123e 0x202423c83d7005e) (w 0x1c1c63f441988ba 0x11742b588088a93 0x43c00f44198832 0x20240f3808e803f))) (q (q (w 0x5aa087c80308ba 0x272405e847d100a 0xd1c012806108be 0xdbc1c7839318da) (w 0x10fc3da8ac3101e 0xff420e84211d82 0x54c4018419139e 0x43c40b870709fe)) (q (w 0x117440484790cea 0x942868540804b 0x205c3838419139e 0x1a3c4064025821e) (w 0x10fc2308693183e 0x309422f8347078a 0x204c20c89cf1006 0x11744048479004a)))) (q (q (q (w 0x26ec7e8892880c3 0x55c2738d4917ee 0x1f5457b87b518e2 0x9440980611006) (w 0x11e40178419139e 0xce2012c45d1012 0x11e40128157024e 0x2b3a012c45d1012)) (q (w 0x17942fd880f06de 0x79c40b87070dfa 0xc5c012808f09ce 0xbc3ea81570672) (w 0x96401845d1012 0x18649184351099 0x1c7a047c0cd0209 0x11a43ab410f8086))) (q (q (w 0x49e012880b005e 0x2eea0f3c4eb074d 0x1a7c29680af07b6 0x10fe26484198d86) (w 0x202c40181650faa 0x117633a86b7004a 0xdd61ba85151f6d 0x2f45bd820108c9)) (q (w 0x39403680651a66 0x12dc2738933084e 0x30a405284b1098e 0xdd4409840d14f2) (w 0x49c404843d0d2e 0x56422e88150d16 0x152c40180251016 0x96012880b1006))))) (q (q (q (q (w 0x179c37081670ddd 0x188410d8336824f 0x49c401420184d2 0x9460d8806824f) (w 0x3d143ea88c286eb 0x205401288070cfe 0x11742678d6e88bb 0xc8440a869d0cfe)) (q (w 0x17c401288070636 0xc6e40a82c111ba 0x89434d81670dd9 0x1a242e683751016) (w 0x49c40986e10636 0xdd440141279006 0x1a5c28283f4844b 0x1f444c486890e0a))) (q (q (w 0x1f54464431b804a 0xdd640a8025100e 0x1a7c7aa445d8636 0x205a22fc8fb1e8a) (w 0x202c093847988ba 0x211c1444127844a 0x89617f867f01aa 0x114223ec3211cf5)) (q (w 0x17b46bf8dad01a6 0x228c56a86a3008a 0x23bc49389250dde 0x201c33c847d02ce) (w 0x117a022c817004a 0x200a22fc1470b7a 0x49c409845d008a 0x114408880a808b)))) (q (q (q (w 0x9344d840459026 0x1c2435c800b00de 0x1a242a9859b0792 0x202c0b283b28017) (w 0x200c01d83630016 0x1a242e68e031d3e 0x11401288070fa2 0x201a005c127101e)) (q (w 0x1be40180250f9e 0xece37081670581 0x2b0c383884b1d81 0x202405b859b0bf6) (w 0xf2601288070e96 0xf2440b83b31005 0x2c40a806f1016 0x2e093880f008a))) (q (q (w 0x23a2022c3bb1015 0x348a037c81702ce 0x187c19a85b3128e 0x204c2068d850a5a) (w 0x112c348806f0bf6 0x201c40a84c10aa6 0x205a093c5e5004a 0x19e43ee86bf172a)) (q (w 0x204a1d9c025100e 0x6841a3847d9316 0x1a441d985b30ade 0xda4572824f0896) (w 0x200c093858f0b22 0x1a642a9800b09ce 0x9440388150982 0x8546c285c4824f)))))) (q (q (q (q (q (w 0xec43a18ac70f22 0x15bc2b8803b06c6 0x8721d9c5570b66 0x380c01d851f092a) (w 0x28440985cd0ade 0x9435b84eb0766 0x13c409386890aa6 0x17943e8800b09ce)) (q (w 0x1c340a289088767 0x204c206861f0b66 0x205c2fd860907ea 0x139c3e885e50766) (w 0x147c34c85530016 0x2b920a2c1270d12 0x205c67f895f049e 0x154c2c8800b09ce))) (q (q (w 0x36c0d0847c8767 0x15bc1a384c308a6 0x154c2c783690d12 0x201c34c8127028a) (w 0x1b9c164444b804a 0x204c3be80a10516 0x16cc2ec85cd1d82 0xdec0d583b30896)) (q (w 0x1a240a2858f0b22 0x154c005851f024e 0x245c40141278d32 0x1764760877d0516) (w 0x27e20a2c6990aa6 0x20541d485ab141a 0x16cc234800b028a 0x11e401288071026)))) (q (q (q (w 0x187a0a2c1ab1016 0x49c0a243a98802 0x163c1bd83690b22 0x205a0a2c6990aa6) (w 0x17341e488150e16 0x9440385b3028a 0x41420a2c1271016 0xe3c1c8841100ba)) (q (w 0x2af412482511026 0xda42c88dc9038a 0x6a401d8f210b1e 0x5142b78571068e) (w 0xee34c8553004a 0x1a4434486311029 0xee01288070076 0x3c6441182011025))) (q (q (w 0x192c34d80eb122e 0x154c0b380bb1cd2 0x200c18d88171be6 0x1794093880b0d32) (w 0x1bc40141458076 0x205401d85e50dc2 0x49c4058479028a 0x121406789788077)) (q (w 0x94403849502ca 0x162422e880b1006 0x205c01d800b09ce 0x121451a859880df) (w 0x202c4af8495014a 0x2c273802508ba 0xec2cd86990aa6 0x200a037c06f102e))))) (q (q (q (q (w 0xec2cd88130cda 0x26ec352403b80de 0x2b54075812782ae 0x1b844018167028b) (w 0x114a01dc03b00de 0x12fc1a4813302e6 0x13c40508de51ad6 0x94403840d09d6)) (q (w 0x1d02037c80f0bce 0x1dfc311861f042a 0x11a446884f70812 0x19e428e40a18bce) (w 0x5ce01288070016 0x155c005806f0142 0x378a037c03b101e 0x187c10a85b3123a))) (q (q (w 0x2a141a3864f0a9a 0xe5c04b8b610802 0x201c2d3867900de 0x18540058557004a) (w 0x1be01d880f0bce 0x28640785e71be5 0x92637c8d670f8d 0x94640785e7081a)) (q (w 0x2342124c5e70491 0x9241ed840902e6 0x1bc128880f08d2 0x1be005803b0142) (w 0x59c375869b00a1 0x101c1c740a18dc2 0xe419c41678692 0x125405284828073)))) (q (q (q (w 0x19a432f851f004a 0x284373805109ce 0x28606d866480a3 0x1a2400580511005) (w 0x14603788130b9a 0x36c637865109c1 0x55c7fa8b32814b 0x1444058803019e)) (q (w 0x1bc409800b09ce 0x1461ba8025100e 0x1be57c82370f8d 0x5ce1ed88bf1509) (w 0x94625984bf13cd 0x19fc4f387d51629 0xc6e0128807102a 0xc6c33f8399015d))) (q (q (w 0x200c234800b102a 0x2be012880700a2 0x2bc67f8a791025 0x94402888171006) (w 0x201c02884690016 0x15347ad40af804a 0x169c61680970c3e 0x203c3448cff1026)) (q (w 0xf9402888170076 0x2e05783ff0016 0xffc00588491029 0x200c0128807015e) (w 0x2c22e880a8017 0x201c4a78051102e 0x824403400b804a 0x200c00584b1004a)))))))) (q (q (q (q (q (q (q (w 0xee0128807019e 0x201a028c4a5029d 0x3b041eb802501e2 0xec40a84dd09aa) (w 0x2c32005c00b0962 0xb40c784310692 0x354226844f08a6 0x10c06e8db28077)) (q (w 0x114c54088510866 0x1a1c1a4876702ce 0x2c02240af881a 0xafa005c025100e) (w 0x8e40c5404592fe 0x3760b28c79067a 0x26b2078c0971141 0x22cc59141678436))) (q (q (w 0x3e34597818b81a6 0x10c473a418f9e56 0x62c54b845101fa 0x30343418903165e) (w 0x8c222418b8a9e 0x308a104c451020a 0x3064000802306f2 0xe6c3a387350eca)) (q (w 0x193415d84310d06 0xe541ec8c228003 0xc6e35e845284a3 0xf634180cf0079) (w 0x1a0c3ca8803121e 0x94403800b101a 0x9626a83ac8017 0x13542f583d71001)))) (q (q (q (w 0x23fa1bac4b109ba 0x142c7ce437989ba 0x1c603b8070872f 0x49a033c0670e91) (w 0xc7c0ab808315aa 0xbc419886f0733 0xf21d9c911075b 0x2dd442983c9869e)) (q (w 0x23bc20f8caa888b 0x1b64430869b0d5a 0x3264430444b91e6 0x3eac04180bf024e) (w 0x112c26a841f02ae 0x1d2c0778f2b0f7a 0x2dd459d8491088a 0x49e34681c90766))) (q (q (w 0x1c24123c7c5048d 0xece5ba87050a66 0x7241d984451675 0x49c38283ad024e) (w 0x7a41238532824f 0x1d2c3848705005e 0x107c502885c848f 0x224566805d02d2)) (q (w 0x20c54181071042 0x1f7c0ab80ef1212 0x91c3a5802f03d2 0x39c4dd4247824e) (w 0x21ac04a8acd075b 0x21bc382850d18d6 0x20c19c8317063e 0x20cc4848157046a))))) (q (q (q (q (w 0x49c17682470fc6 0x1040248c22824f 0x122c17e8de0848f 0x4122093c127051a) (w 0x136c06b86d91762 0x24ec47940d78d16 0x8d44a043b39e5a 0x28040d98c56883f)) (q (w 0x17942e98638888b 0x139c18f86ef0fb6 0x31d4044886f1e22 0x1c244a481690842) (w 0x9b4135886b0f7e 0x2a426d844504b6 0x49c0058de11916 0x49c0058de1150e))) (q (q (w 0x1d2c54381e88153 0x11165f68860824f 0x78419b82ed0766 0x7a401786890b3a) (w 0x1c1464241e18e96 0xc7c56785330bca 0x26a462343b3862e 0x24f40d480310112)) (q (w 0x26bc0cd8991138e 0x69442e82710f7a 0x1f7c34485530b3a 0x96c3a581e9005e) (w 0x6943828444834b 0x7a4017859d03c2 0xbc1d941a58e96 0xdbc706874b03d2)))) (q (q (q (w 0x49c00581a517ba 0x1c7429a41278152 0x26fc36141a5851e 0xe3c010810e83c3) (w 0xc747224021872a 0x10ec14582c9059a 0x3ac388410f841e 0x1044fe427181ce)) (q (w 0x1cdc13889bd1bb2 0x29ca020cf630e5e 0x20d2147cf250c92 0x14144f043b38406) (w 0xa340204445906a 0x112e5aa81a48083 0xcb40368a990201 0x40ca226c1090206))) (q (q (w 0x398222ec3d303fe 0x1c1436a44118822 0x27a43df44798d56 0x136c15582ed02d2) (w 0x33fc054447d8e12 0x139c63a448389b6 0xce40b087bf11de 0x2c34d82ed08fa)) (q (w 0x2a422e83d30556 0x136c241886f063e 0x20ca22ec8330e12 0x10747e4448382ae) (w 0xf4c3568f110fb6 0x1814484448b8e12 0xcf412d8639014a 0x20cc3f18033082e)))))) (q (q (q (q (q (w 0x122c17687090b9a 0x29dc0b8448b90a6 0x2c3568a9b017a 0x122c26d838507a6) (w 0x265a241c4830e12 0x5a406784130cca 0x12c40a982ed0fc6 0x120c26d88530066)) (q (w 0xe1423e800a8917 0x1ae43ed43859066 0x104c0ff85a11dba 0x1ab4357838502d2) (w 0x120c0a9848b07a6 0x277a1c2c7090fc6 0x6a44ce441382d2 0x22c141820d013e))) (q (q (w 0x104c05289df05aa 0x13743f688330fc6 0xcc0ff84170cce 0x214c3848a3719fa) (w 0x27e2e68385176e 0x2a0f9c1f30015 0x784659419b8336 0x6ac4e141e18d02)) (q (w 0x3bc2c7859106d2 0xe161b4882483ff 0x24b418b8e0d059e 0x1a542fd80ef03fe) (w 0x145c2888d8683ff 0x1aac34b862c8827 0x120e1f28b9c88fb 0x192c4d5848b8176)))) (q (q (q (w 0x131e1928efa8923 0xce43d8823902d5 0x424081833d007e 0x5ae06682fd0cf6) (w 0xf4625383d10fb5 0x129e25c84cb141d 0x19d42e0808d1519 0xde6384837889c3)) (q (w 0x41227fc6ab15e1 0x1dc42f580b516a2 0x315461684330692 0x19e46a2844f08a6) (w 0x142e2d088da8693 0xebe27e8503075d 0xd741d782d30ab9 0xebe5c2800b091e))) (q (q (w 0x14462ab8bf30aa1 0x273434982d313b1 0x373405e85110f0a 0x1dc3a581070fbe) (w 0xcfc0bc800b2042 0x1e4a288c7a901de 0x38642d98147060a 0x1e4a28ec33f06c6)) (q (w 0x27bc3c78691044a 0xcfc3d0851d06ba 0x12340a983ec8a3b 0x151c3c7865b0d22) (w 0xf141ae89ef0706 0x1a5c19f839d0796 0xf16282861b0e0e 0x30047fc87eb0a91))))) (q (q (q (q (w 0x1a5c1e283630d1e 0x1e6a1e2c61b067e 0xd1430d8ca70a3a 0x37141e243ed970a) (w 0xfb419f81770c36 0x25c41b483ae878b 0x2c03b87ab068e 0xcfc1e2859b0b42)) (q (w 0x10c420a43af8c36 0x1e4c0678f8d08a2 0xec46cb839107b2 0xebc3c783630cf2) (w 0xf142d0800b00ee 0x147c1a381890c36 0xf163838cc6875f 0x1e8419f8cc10fb1))) (q (q (w 0x123c1b284d9078a 0x186c1d78fe106ce 0x1f640a98c1c87b3 0x1c2406b822b05da) (w 0xf143d083d90ff6 0xd947f0848f09b2 0xcfc30d83af06ce 0x8ae5f6879281af)) (q (w 0x186c5d687ef0b3e 0xbc3cd85110f52 0xebe19f80d70f52 0x144475d889b0f55) (w 0x1e6c1ce838102ee 0x1c1c06b87a9005e 0x186c19f83af0ffe 0x1c1c44d438186ca)))) (q (q (q (w 0x155c1d787ff0aa2 0x1ea419f861b0702 0x35c3d48bd701ae 0xe064a9808481af) (w 0x1e4427582770e35 0x372a13bc5c9164e 0x2d5c5958277076e 0x240c10c87d902ca)) (q (w 0x6243d5854f151a 0x1e843c28677068e 0x1eb43d483671c6e 0x9de19f87fb01ae) (w 0x1bac4838af91245 0xec43ec831f1b86 0x38141b2869b0dd2 0x62413b857b0d32))) (q (q (w 0xd9c71b87a1068e 0x1fec06b87ad0f52 0x328c1c84277867e 0xda400d89710016) (w 0xd1430d85951712 0xcfc0bb8b85068e 0x2cc21d7c0d70f5a 0x39340ec8d070436)) (q (w 0x61440d8aed0ace 0x167c00580851712 0x62430d8699075e 0x1e1433b87a9068e) (w 0xf6606b87ad04ee 0x1d1c1d3cb15074d 0xc1419e82750e9e 0x1e4c33b816516ae))))))) (q (q (q (q (q (q (w 0x170448182190312 0x2e242a78c0d16de 0x1e1433b87ab068e 0x1eac1c080d70f5a) (w 0x1eb41a3827707b2 0x2ad213bc78501ae 0x1a7427789db03ce 0x1a4c169813083cf)) (q (w 0x1e6c0e487d91a0e 0x1e1419f8347005e 0x1fe2098c27706ce 0x167c3d5854f181a) (w 0x1b7c083805d03de 0x8e42e081e701de 0x1f4c5c0825b042a 0x1f640b2830513e6))) (q (q (w 0x62430d802f0f36 0xcfc0bb8b85068e 0x35c3d683670f0a 0x4c6098800b04ee) (w 0x26540bbc2ed0089 0x13040bb8d2283cf 0x5e42608db702ef 0x2e8409b800a84ef)) (q (w 0x2e141a2861b0ff6 0xcfc09880d70f5a 0xc2c69143678f1e 0x1e3c1b382770d22) (w 0x35c3d68b85068e 0x1ea213bc33f0262 0xebc2d9869911c6 0x186c2cd8a910d4e)))) (q (q (q (w 0xcfc13b8b850312 0xc2e06b87ad0262 0x16cc0668e47057d 0x9dc05e868f02f2) (w 0xcfc06b87ad0262 0x13243d64367970a 0x3a6c3ff438181ae 0xbb41c08a2f1eaa)) (q (w 0x1a3c0bc8b85057e 0x9dc21e8131067e 0x34942e38a728703 0x1e641cd84b50d3e) (w 0xe0406080d10e3e 0x1ea41b68373080e 0x2c75c89711b2e 0x1eac1b38e190b42))) (q (q (w 0x62430d80bd0616 0x35c3d68277068e 0xc2e19f81310aae 0x15c43ec85b31a5d) (w 0x2a1b3c68f0b42 0x186c2648367053a 0xcfc13b8b85068a 0xc2c06b87ad0262)) (q (w 0x35c0ac87ac853b 0x69416982bc81af 0x2b0405e80a70fb2 0x25c41b980d71536) (w 0x1eac0058e370f42 0x1fec2918ba117d2 0xd1c1a2861b053a 0x9dc3478179170a))))) (q (q (q (q (w 0x35ca06bc131067e 0x35a43d6808500ee 0x35c3c484690fb2 0x1f62098cbe90016) (w 0x4c43c780cf119e 0x2c4a098c79b0016 0x157c21082850b66 0x3e34324864d0036)) (q (w 0x1e3c067834f1c26 0x186c6b48709063e 0x1e1433b817b0f42 0x1eb20bcc0d70f12) (w 0x5ec3d0817900fe 0x2fa43cd87d90262 0x33422641318f36 0x1e6a0d2c15902f3))) (q (q (w 0x1fc3d04277805e 0x15a14ec3411266 0x14a429584b707fe 0x1b4196829d09ce) (w 0x59462e810901ca 0x1e4c6b487ad0262 0x9dc3d4879b01ae 0x2f1c4b787a085a7)) (q (w 0xa740728107016a 0x14b4203852909ce 0x35a43d6861b02ca 0x9dc3d480bf0f26) (w 0xb4c05e84650962 0x4c41a1879b0d16 0x112c3d0429d81ae 0x2a6c3d58ec30182)))) (q (q (q (w 0x2c74f817d1396 0x186c28585cd0aee 0x372169c0d7068a 0x424081803f05fa) (w 0x59434582d30f0a 0x9dc3d48d690f5a 0x1e6c14e80cd0f26 0x3c6c3c7403f81ae)) (q (w 0x5c09840dd807e 0x9de34983a08263 0x104a14ec6b5115d 0x1a5c01b42d38a0e) (w 0x263498008806f 0xe5a185c67f157d 0x1a243eb433f82d2 0x14e2ff805286cf))) (q (q (w 0x1e7a1c0c6970c25 0x17cc61743978d62 0xebe36485a88743 0x1ba1ecc6770bc5) (w 0x19fc2c5406f8476 0x8b6341822c87db 0x1b42209c6950b19 0x16ec71944158da6)) (q (w 0x85610a83148897 0x1eda18ac6810891 0x153c69c40d381a6 0x9fe13f800a8893) (w 0x2a140c2810015 0x168400541938326 0x13ae2ce800a896b 0x2a285c59f0015)))))) (q (q (q (q (q (w 0x9ec0054285850a 0x9e613c800a84f7 0x2a0eec1dd0015 0x1e4005407b80f6) (w 0x6fe0df800a80f3 0x2a0e0c1c10015 0x6740054197832e 0x7b60f6800a833b)) (q (w 0x2a0f5c1eb0015 0x7bc00541f183e2 0x7160e481c48017 0x169a0d3c1c9034d) (w 0x39c4e841c98392 0x144633e85ee83df 0x512137c61504dd 0x186c4b787a1063e))) (q (q (w 0xeac623879301ba 0x4c41cf803f074a 0x1e8418f80b30f36 0x37430d896f0f26) (w 0xe7c1d283ab188e 0xfe01f879b0262 0x2ce25887dd0f41 0x15d206ec5191265)) (q (w 0x6320a2c6910336 0x313c39a80d5010a 0xe6c367816715f6 0xc2c4568d230982) (w 0x2a7a1cfc5570cea 0xfc264867502ca 0x7121d2c7930f5a 0x12d40a243ab849e)))) (q (q (q (w 0x348c1508c4e8a3b 0xa861a784c111b2 0x17ec35383410b1d 0x148e3d083450c36) (w 0xd3c521831b0a61 0x142c291431b81aa 0x333c01f45238c36 0x150634785768a6b)) (q (w 0x182a2a5c6950a45 0x1e8438386fd0bf6 0x3942838793063e 0x154630d8317020e) (w 0x1e4c2a88c7b007d 0x157657c809a8aa3 0x3014621836d0edd 0x2d5c3c788cb0e92))) (q (q (w 0x179459e8b190a9e 0x18e425887ab091e 0x1c1c4a485231932 0x1e1433a86e10d2e) (w 0x1740b480a307aa 0x1cc00d82850842 0x1dc28e803f0d6e 0x35c1a285350aa2)) (q (w 0x22dc2ae401b8c36 0x1e8434e8901168a 0xfc0c487930036 0x1dc28e878500e6) (w 0x35c1a285350aa2 0x904248401b8c36 0xf5616582cf0526 0x14a200dc52f0035))))) (q (q (q (q (w 0x9e2648675004e 0x1eb43c98165007e 0x1f744f344918036 0x152c3d043cf879e) (w 0x122624884888a5f 0x186c285822b0a5d 0x1fe2115c4910f52 0x11dc373843516c2)) (q (w 0xdbc0778e0b18b2 0x624602854f18d2 0xfc11587ab0a9e 0xb3a115c4910f52) (w 0x6d45548de71372 0x292c0b8452f81de 0x186c01f8c7714be 0x3bc244878f01ae))) (q (q (w 0x2f434a84910f52 0x35841a08dbc82e3 0x41c0b884e72036 0x17ec34a80771b9a) (w 0xd1430d852f0f56 0x12443d480ef0456 0x5c438383a482e3 0x5c624887a90c36)) (q (w 0x258c63983e100c1 0x1a7427784371aaa 0x2ec45b83d480c3 0x39421d2c69d063e) (w 0x13d427982410c9e 0x22ec6bb82cf0596 0x56c077803f0312 0x12443d481710f42)))) (q (q (q (w 0x394c23b43d58456 0x3bc01f81890dce 0x62619284910f52 0x2bb221bc5c10901) (w 0x10dc6bc89390302 0xc94191818911ba 0x5c43d0815b07aa 0x12443d4803f0456)) (q (w 0x3a0c059415b8f0a 0x5d41a1834108ca 0x3a7c2cd85b30aea 0x40846e687ab017a) (w 0x1e3c349815b0a3a 0x14d424887a90912 0xfc30d80d7068a 0x2ce0db885e807f))) (q (q (w 0x35e234812708e1 0x35fa0adc6791dc9 0x5c6024836f121a 0x34408280230551) (w 0xa040cb800a82eb 0x9fc03d80a28303 0x1a4c15f41898102 0xbf450c816a836f)) (q (w 0x714285416b819a 0x17ec333858f0b32 0x18244af41c598ee 0x12d431b422b8656) (w 0xa0413d820c8683 0x24fc0238f4e8687 0xd742b94345859a 0x10f4615435d8b9e))))))))) (q (q (q (q (q (q (q (q (w 0xea62f483a887ab 0x3bc62c857d1379 0x1d2c05944378c9a 0x124614581b688cb) (w 0x13ce23489af17b9 0x1fca297c4d31001 0x394233453585f6 0x154645e88388a97)) (q (w 0x156215bc2ed056d 0x2dac58e455d862e 0x1de457585e50c9e 0x6744e2456b836a) (w 0x27da0cec4eb0aa6 0x144242457786c2 0x906120820a80a3 0x23da1dac3b51aa5))) (q (q (w 0x3f9a015c02d0056 0xf7c239457d85ee 0x38c4539447588ea 0x162e75885898b76) (w 0x98c5a98eaf1c9d 0xbcc181873e8b1b 0x167603c8bea8b2b 0xc8619085f311d1)) (q (w 0x232c46e887f1da9 0x1a742a78a1b0dd6 0x16862878d868b3f 0x21e423887e712dd) (w 0x24241e385fc8b4f 0x1aac2e984ff0daa 0x31dc7c743c78d1a 0x1aac238850f15b6)))) (q (q (q (w 0x614052887089ff 0xddc42a80db1cc6 0x11c428a84ff1b0e 0x13fe43c88350b4e) (w 0xddc0f285a107e9 0x1a5c28a87e70d16 0x215470b887083cb 0x20d443c847103ca)) (q (w 0x79442a8835014a 0x1a12052c87908e2 0xf1c48487230c06 0x20c20f2c5150d2e) (w 0x12c426b80a18142 0x3b0c0f28cff05da 0x1c8c1bb80a08b43 0x33fc17684b10b42))) (q (q (w 0x28676181e50a2a 0x4c600680130261 0x3c7a2d0c95508a5 0x31021c1c3831266) (w 0x153c5218903181a 0x16a62fd847c8b4f 0xdbc47084e71bcd 0x142c0df8f0e8b8b)) (q (w 0x17260da898c8b8f 0x3c00a80190035 0x29b200dc4dd09aa 0x153429244d58a06) (w 0x142c2ff85c704f6 0x14963268b5089bb 0xec22785eb1732 0xecc2a5848c8ba7))))) (q (q (q (q (w 0xd1c144454b8a3e 0x3541558e2b05da 0x30340b38b768557 0x14c452184530862) (w 0x20dc4aa8a130a9e 0x19e435b80d50556 0x29fc2e942ab8c2a 0x33c33c8665060e)) (q (w 0x174e8178ca68a63 0x41422785250bd5 0x18f2292c67900ee 0x178e25a85d10502) (w 0x110c0398161084d 0x10742108eb70f96 0xe520b0c41707fa 0x169c3fe8d970272))) (q (q (w 0x251457d8b290432 0x4e644186ff11b2 0x169e25a819b0ae5 0x1a5c2828ba919d5) (w 0x91c1b98a508bdf 0x153c4568c0d0322 0x64633f8955106e 0x169a123c6550ac1)) (q (w 0x212a2b0cff90b9e 0x256c57a45f18b36 0x22022fec5fb0e42 0x65c2ee46059d2a) (w 0x1acc4008609041a 0x1bec11486fd0cae 0x17ba114c5530d92 0x123c22a86fd07e6)))) (q (q (q (w 0x14ba2eec505087a 0x14be4ba8461192a 0x179407288b51ac9 0x23842e482cf06d2) (w 0xfa304c505036a 0x3e00c8015001e 0x7142cc80551ac9 0x199c2fd88b50d2a)) (q (w 0x18e200ac50518ee 0x3c00cc41d0bae 0x3a00ac01506f6 0x123c51085011446) (w 0x65c2e88a9080ab 0x176c0cb8570838b 0x1c747bf45018d12 0x176e10988ec8baf))) (q (q (w 0x168a305cc811069 0x7ae0f581f10336 0x378c386831916cd 0x5cc1a7861f0b66) (w 0x12c44f38bef07ca 0x30a4773852d0932 0x57c206874b0266 0x168e56a85d683e3)) (q (w 0x23142ebc3bb1061 0x215463788348c27 0x232a309c28d0c26 0xefc6f188fb07be) (w 0x1c042f2861f1416 0x139c18b8319063a 0x38c44f3462d8932 0x12142d983690752)))))) (q (q (q (q (q (w 0x34ec17680e50dba 0x1a5c3168c790072 0x12c420686e108d2 0x594614849909ce) (w 0x21d40f146398d56 0x24c431c885301de 0x2520f1c16510be 0xea422586bd0ebe)) (q (w 0x226c4f38a8507be 0x78c35b84c50e1e 0x29e40b28c290932 0x1b841dd885910ba) (w 0x78e2eb8613092a 0x3b9c0678f1d1a65 0x20d443b844b8106 0x78c42a883502ae))) (q (q (w 0x1c0c25a882683c7 0x184e1e3800e898b 0x1c0c34b8515006e 0x65231cc6b70262) (w 0x189c58e41959dea 0x26cc33383811d8e 0x12d428c81450b4e 0x20bc52e88fa8c4f)) (q (w 0x3d4c1d383191336 0x300c17f8d0d100a 0x382466f8029051a 0x132420584188c7b) (w 0xf8e1f18eae8833 0x314232ac15f0831 0x153c3bd87f91c3e 0x131431f88e5061a)))) (q (q (q (w 0x13161b786150dc2 0x197e0b2816b0c71 0x197c519841910bd 0xeec0b2849503c6) (w 0x1b1c290884e8833 0x17dc2a1875d1c42 0x314c3fc839b0ee2 0x28cc42f8c6d1ea6)) (q (w 0xdbc5dc84c50c7e 0x21640b2841910a6 0x78c30a86e10776 0x1c0c05244198bae) (w 0x12d411244c590f2 0x20d4262831b10e2 0x15342e78570844b 0xc6e1eb8c0d1b0e))) (q (q (w 0x742a2828b1a25 0x2c6459e81e708a6 0xe6c1d884cb06c6 0xc2c33c808316ba) (w 0xd1c18d8157068e 0x12d40cd86910c4e 0x21543a588630fce 0x1cd4712820883cf)) (q (w 0x170c0c7839b0316 0x153c52182bb181a 0x21c41a788ad1886 0x89431c887903ce) (w 0x1d2c4318495006e 0x215443988350cf2 0x62e0f186150832 0x11440f1c42d1ac9))))) (q (q (q (q (w 0x196c1fa41e781ca 0x12ec29c85468413 0xfbc29884b1099a 0x1c143088c6107ae) (w 0x29ea112c8390a0a 0x192c32789e5185a 0x289c5d182a70546 0x1af46a242bb87da)) (q (w 0x160a185cc2d0752 0x8dc5cb8387129a 0x3d1465488430c3e 0xc2c01d84b90d7a) (w 0xfb42be82bb0612 0x354112883f0b5a 0x32045ba8839107a 0x33d201dc6790316))) (q (q (w 0x2a64551421f843e 0x146c04183ac844b 0xc740ab80cf1a66 0x87c44a42bb997a) (w 0x1bfc01e42bb8576 0x33c1ba431b9106 0x1a3447985e51dc2 0x39c17243ad98c2)) (q (w 0xc041788ee70106 0xaec0ab80cf1a66 0xb941d6889485cb 0xaee33c82bb05da) (w 0xfd4084806506e9 0x1c1434680cf02ae 0x141434b82bb1116 0x112a15dc6790d92)))) (q (q (q (w 0xaec43582e582ae 0xaee01d818b0e96 0x53c33484a51ac9 0x53e34b85051e7e) (w 0x3abc3a288b31615 0xdd618e83310106 0xeb215dc0b90575 0x33d463082551212)) (q (w 0x232441f42558d92 0xeb641c867904aa 0x33c076830b0bd5 0x20fc185c679099e) (w 0x20e441e83ad04aa 0x19e40c582bb16ea 0x55c51f403b8076 0xc5c18e814f01ca))) (q (q (w 0x299c3de816910ba 0x217448c821f10be 0x9560c5803b1062 0x55c31089bb0b61) (w 0x17942d98ad51dc2 0x33d463086d7062e 0x217c49887050d56 0x954176830510ba)) (q (w 0x2164418818b118a 0x1b845e842558076 0x49c42942bb8a3e 0x62c15d8858875b) (w 0xee01d825510a6 0x9561fa855b0035 0x14542ea801b0db5 0xb9c48542bb8e0e))))))) (q (q (q (q (q (q (w 0xaec301800f041a 0x33d4630851506f2 0x25240c787ca8577 0x220c37f84b11206) (w 0x18540b085e30272 0x83c34b85050cf2 0x222c38381310702 0xec0c5813112de)) (q (w 0x105c67441319902 0x12d40cd8a55001e 0x8cc31341398e0e 0x5860c982810ba2) (w 0x4c418288c90261 0x63e04f80a88263 0x63c1dc87f51191 0xec0c5874b0262))) (q (q (w 0x8ce00d83f48263 0x1a5c282870704a9 0xaec6f5896e84ab 0x2aec7c6827485cf) (w 0x227c04183b18e9a 0x55c4fd831d1d5e 0x217c1c0820f14ce 0xec383861505ce)) (q (w 0xb9e09887df0316 0x2164173889b10a5 0x62c01d87070262 0x25bc00d82aa8263) (w 0x2dd43ec87070a2a 0x5840c842e79062 0xe0446484cf05da 0x20e4173883f0c62)))) (q (q (q (w 0x4c43ec883116ea 0xee0c5803b0e0e 0x114a098c30b1191 0x23e454041618bbe) (w 0xeec431418b8056 0x12b46c041918e96 0xc1c17a802b1e46 0x22940ad84530c9a)) (q (w 0x20f406d84c312a2 0x6a173c28d1072 0x9a472043078a2a 0x31e43e985970632) (w 0x5941898ee7051a 0xfbe31883b88617 0x13e220cc6551061 0x112e34f847308ea))) (q (q (w 0x11220cc41910bd 0x15cc2b883470cde 0x11d62d980458d22 0x16d4256c7f51d69) (w 0x340098488898b 0xeec43c4489802e 0x26541a38a7089f3 0x14c626783050a43)) (q (w 0x106229cc54d13e9 0x143c00744199466 0x11d617684748a8b 0x3d322a3c2170d89) (w 0x165c47b857d0612 0x5641d143098cf6 0x122624487de8ae7 0x36c51884c30b41))))) (q (q (q (q (w 0x15f6275860b01b7 0x25c56880af158d 0x130c2b78527068e 0x1794505861f0b66) (w 0x1a242808ec712be 0x154c2ab857b0d6e 0x359c18440af881a 0x8a418b80d5127e)) (q (w 0x62c057870f107e 0x155c33c8695081a 0x331423485191902 0xec244857d0aa6) (w 0x2bc640883c815f 0x319a057c60b01b6 0x1c7c16d88c1085a 0x7bc1aa80e501d6))) (q (q (w 0x354370816518ca 0x7be00e873881b7 0x2bc114cc8116e9 0x78e07281e2815f) (w 0x10401681e702e9 0x155c10180d51346 0x5d614686790af6 0xc5c7b382090a95)) (q (w 0x20fc3828cf51e5a 0x5d44aa8837062a 0x12242828c81107a 0x8a4057803b0d2a) (w 0x5d61b38cfe815f 0x36a0f3c70308f9 0x27b40f3887916d2 0x1b8445281ef0082)))) (q (q (q (w 0x125465085fb0af6 0x36e01d80af0912 0x25840cb85d11875 0xc5c5a68b1d0cae) (w 0x171c0d5828d0592 0x122437085531b8a 0xec05785fb0d2a 0x20fc09685a8832f)) (q (w 0xa840f3c6150dc2 0x36c41a8197106e 0x4aa06dc03b015e 0x18d420d83d10536) (w 0x4843df82850c76 0x139c432834f09ba 0x1c0c3f2892b02ea 0x1a543a583b910c6))) (q (q (w 0xec28585fb0cf2 0x4844c385368243 0x36c5ba80db015e 0x331420e800e81b7) (w 0x141463b86670bfa 0x26da090cac30e0e 0x1224090874b031e 0x2bc28580db051a)) (q (w 0x103479340af8076 0x2e441a40db8316 0x16cc1a3828e8257 0x66c34885710aea) (w 0x1a1400741758aa6 0x65e28a8703078e 0x34f410682970579 0x7e40cd86910b8e)))))) (q (q (q (q (q (w 0x7be28584890aa6 0xeec41a83c910e1 0x832104c4eb0407 0x143c2218a590456) (w 0x1404662893d1002 0x1a5424485530336 0x2bc10482030d1a 0x154c0a242038076)) (q (w 0x279c04b83470dfe 0x29e461484b3097e 0x20fc43c889502ca 0xec37082090406) (w 0x5d2101c469015e 0x130453c417589d6 0xd3c07880008413 0x82444088ad12d6))) (q (q (w 0x15ec0ba84c108d2 0x626080af0076 0x13041598175106d 0x2bc01d8001107a) (w 0x133c0ba40018406 0x80c104c0af0076 0x1cbc13882ca8453 0x3894327802906ea)) (q (w 0x157c73785670606 0x16d4610834f045a 0x80c057822910e2 0x19e4000883510ee) (w 0x80e34a8bc08003 0x1a542fd819709f1 0x171c33386f48453 0x25842ae428f8d2a)))) (q (q (q (w 0x96c140827b1b86 0x279c50685b30c6e 0x128c1fe84e707b6 0x1b840b288490a52) (w 0xa06260850b0bf6 0x1a542fd819708d2 0x3c41cf429b8452 0x13040ba883712aa)) (q (w 0x2bc24482290536 0x3c601d800108d2 0x17ec0cb812b10f1 0xec34a80af0002) (w 0x21aa000c0f10912 0x20cc1dc868d03e2 0x405786e10e96 0x1d2c53c886a81e3))) (q (q (w 0x407884c116ea 0xee2078c0010a6e 0x40578489134a 0xa02095c03b01e2) (w 0x3c424486b70e96 0x45ba812b0076 0x197427381fe8257 0x3c4285812b10c6)) (q (w 0x8ca000c03b0002 0x43a078c5050e0a 0x2c0d582c90632 0x3c441f85e1044e) (w 0x1ac422186730516 0xd8c400801d0062 0x15d469e8cc5079a 0x13ac0cd86910ae2))))) (q (q (q (q (w 0x405786950aa6 0x8ca087c4890076 0x1a54382868d1e5a 0x3dc02d412b8a0a) (w 0x16e1bf81c100f2 0x4ac087831b107d 0x122401d80af0002 0x27fc1288742821f)) (q (w 0x5d6014818d0e5e 0xb3418b80e50825 0x19ac33881ab0592 0xc415f800b0516) (w 0x1784113822f06c6 0x15c42ba8d3d079a 0x154c275819b0d22 0x59c0ba418d8076))) (q (q (w 0x3084621822d1452 0x111441b895507da 0x63433c851f0172 0x1224282812b021e) (w 0x43e00080af0076 0x1a3479680331e29 0x1d2c057803b0912 0x8241dc40338002)) (q (w 0x131443241758066 0xcc1dc886b02ea 0x184a019c74b021e 0x7ba087c7070ab6) (w 0x1a546e2813903ba 0x1d2c25641399586 0x1c1c20e86330b66 0xee409c88f1001e)))) (q (q (q (w 0x142c5618121021e 0x1a5424480330bf6 0x600080af0076 0x1639d80050e2d) (w 0x4019c8c51061 0x80c1a18958815f 0x1a5428689d711aa 0x1c1c561850b0bf6)) (q (w 0x17e43c084fa821f 0x16cc30f813987ca 0x2424555870d04c2 0x30a425884e70456) (w 0x1224370840d14f2 0x11a442e803b0af6 0x1aac000885502ca 0x215420c80af0d1a))) (q (q (w 0x5d600088310002 0x214c42a8c4910b9 0x4418800102ea 0x65e54c8acc82eb) (w 0x9a41a981dd8e8a 0x27ec5c0831d0106 0x39bc2058a6702ae 0x215c42e8a330b6a)) (q (w 0x1224095885f031a 0xec05781750a0a 0x9478a418d8002 0xec244868d1e5a) (w 0x40ba885d015e 0x5d61e68cd8804b 0x299c0ab831d147d 0x634429885d01de)))))))) (q (q (q (q (q (q (w 0x20c4000802510be 0x2bc4d280258002 0x215420c84890076 0x269420c40018002) (w 0x940878000815f 0xce2000c4890076 0x1bea012c33b1f7a 0xc5c07283691a9e)) (q (w 0x1a5c6e88baf11c2 0xaa423584528077 0x7be6548be0831b 0x15aa0f8cc8105cd) (w 0x121c242866906d2 0x3240ad42038d2e 0x82631888948193 0x53a0f8c1f10c15))) (q (q (w 0xc5c07282030a7a 0x14146e88baf0076 0x33e20a7c00103e2 0x320441c41f1862e) (w 0x2a4a0a7c14f0407 0x20ca0f8c70503e2 0x53e3a5814f1902 0xc42114c5db162d)) (q (w 0x36b2116c2f70d42 0x8be0e889710802 0x28045cc80e70e7d 0x9a61dd860a8467) (w 0x9b472182430c41 0x179418b86890b7e 0x318467a801b01e2 0x1a5424487051e5a)))) (q (q (q (w 0x90e0008269029e 0x20fc13684a90465 0x90c46f8a5702fe 0x18c433c8001051a) (w 0x3c4344860482ff 0x5fc10486951e5a 0x53c000848904d2 0x218c518883281e3)) (q (w 0x11e20bfc74b01e2 0x7c2104c6890bb2 0x1d2c41986950a1a 0x5fc0a783ef0002) (w 0x3c607887a301e2 0x19441a8873f0591 0x4a4227845302b6 0x390c6e782f10602))) (q (q (w 0x8320a7c26d0cf2 0x320c000415b94b2 0x7c61dd883502ff 0x2bb4033897d0a8d) (w 0x90e685888a8467 0x182441c814f12b9 0x9a63828cf5062e 0xa0613680b90485)) (q (w 0xa0441f81311071 0x4c600081f104d2 0x19a134c2971235 0x282418e80c701b2) (w 0x2c6c13683051c86 0x19e33c84cf03b6 0x78a063cc83107d 0x2e45fd81050766))))) (q (q (q (q (w 0x1dc063851f019e 0x7c409884890256 0x8ba06cc00101e2 0x10b421880e517a6) (w 0x409b88768263 0x22cc54d413781b2 0x3d1429241e3968e 0xb3c1f0829301f2)) (q (w 0xccc2e482c30592 0x974131858d03c6 0x87a117c1b51402 0x163444a81e3066a) (w 0x22240da8a01045e 0x4ac05c8894843f 0x3c4244883d043e 0x2e606c81370002))) (q (q (w 0x39cc44940d98322 0x16cc54a8c84826f 0xcec176831711d6 0x378a0c8c705067a) (w 0x2aa444e83b70432 0x179423686230c42 0xc745498c850d2a 0x413683170632)) (q (w 0x53c28683b90e0a 0x3c41dc868d0322 0x1d2c06c883304da 0x20cc03380010172) (w 0x1e8c000874b0172 0x2ae442a40678172 0xbf4000806710ba 0x55c49882e28173)))) (q (q (q (w 0x217413688550172 0x19c42f86ab0002 0x12545d3898281b3 0x21545e4847f10aa) (w 0x1b84033800110ba 0x3ec3978d5c81e3 0xca0a7cb8b04e2 0x172442c403380ce)) (q (w 0x33d409585e5062e 0x19c244885f18c2 0x23f401980f10002 0x20c4033800110ba) (w 0x2e4418403380ce 0x36441840b980ce 0x3a3c73640d980ce 0x150c7398245047a))) (q (q (w 0x284406283030e6a 0x9b46e181650fa6 0x172c0e68d5a818b 0x5640778f7b020e) (w 0x2154429885d0002 0x2bb403380d90066 0xa4c0fd40f18002 0x294a095c2cf059a)) (q (w 0x97c132812b039e 0x36406280ef01e2 0x217437088550172 0x19c01988530002) (w 0x2e401983ac8173 0x316033885f00ce 0x11ca06cc77f0895 0x3a8c79486c5076a)))))) (q (q (q (q (w 0x25942de86490d3e 0xf9a078c26d0606 0x39cc69f412b950a 0xcc4558406b80d6) (w 0x9b439f8d490256 0x3c475787830632 0x3ab40eb412b81de 0x3c4757812b1ab6)) (q (w 0x9b4035867501de 0x9b4078806b06b2 0x31441880ef0cea 0x217401988530a3e) (w 0x2e403386e10002 0x14541e385448067 0x19e34b8703144a 0x2e94035c89f1abd))) (q (q (w 0x2e618e83190e82 0x31614a80a70599 0x218c38180a500cd 0xcc244874b10f2) (w 0x1794544887280cf 0x1a6c32387010ab2 0x1a5c35b8519142e 0x418b83bb00ce)) (q (w 0x19c43183050cf2 0x20d43a583170776 0x27ac36140a58776 0x90c20e8305067a) (w 0x17ec34d86b1001e 0x33d428286fd0df6 0xcc2a487070d2e 0x38241dc40f18002)))) (q (q (w 0x8c689809f00d6 0x74c021864f10ca 0x6d447085831552 0x17942fd846d1ba6) (w 0xc5c078850d190a 0x8e00080330e0e 0xae2021c2430001 0x20dc556803b033e)) (q (w 0x450b82ed1072 0x1a6c33586570cf2 0x296c37d86fd0bf6 0x20cc28284890d2e) (w 0x1ae01987070e96 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114497064),(2,14647174209518815985668),(3,139649050722388),(4,8117540287062052216884),(5,8560081975006121230376),(7,14631420108),(10,348491517758056674542464919523248844423341),(12,77380144857960215316136109),(13,1139534415615680718),(15,85232590967012490163142661),(16,1842016232623218706),(17,5172571586026202850776006869254188),(18,14905261979621514354720),(19,68725986828320),(21,4630945797),(23,16980287575),(25,17114726612),(27,1148544363515281623),(28,35738289020960),(29,77380661294731180741402665),(30,3726625146245413765160),(31,9798992004),(32,3763586197732286857220),(33,9408974511156033978416),(34,584377824689692690899568074804),(37,999917878961578119),(38,5369266181),(40,69521425955105634350530710),(41,72846304058972241673969799),(42,9445818456958974992544),(43,405366852517289988),(45,1040449721154461736),(47,18610956671574681050394330355585925124),(48,38388006981262039956856919),(49,436901396496064544),(51,77077286096645214696112213),(53,631417429935172502997869174848),(55,69825900978223),(56,5704589329),(60,79723788034088),(61,79723788017704),(63,8523620417),(65,262151),(66,1026874047126208553),(68,1153060607929049172),(70,563017031415865413),(71,3556950024),(72,69826572197929),(74,1819516376227217440),(75,6375989316),(77,33852062992223840661471248),(79,9335137994716412035158),(80,633902378470253128073979641920),(82,1148541064509562943),(84,139103523578070),(85,2353014560199572494190393604349958),(86,287227781665909421101667106820),(87,631422266339526335848096890932),(88,631425893670518139329705582754),(89,1135024768069656660),(90,26642366473),(91,1085494519158989007),(92,20937612818523329447203482304902373380),(93,69827176546369),(98,2550308883),(99,138546787295273),(100,50583239565331),(105,522464289576001541),(107,16979329111),(108,970583076575296010303868387350),(109,279805280065803178243910680582),(110,1148536116775272598),(111,117107988783156),(112,117107988668468),(113,6509740049),(118,163847),(120,631417430045952082367130116144),(121,4685936918816468164630),(128,1783495277937262624),(133,405366852517273606),(135,9408924972110761443368),(136,118210050556051),(140,572019279445434400),(141,69825901010985),(143,9298118361792853803060),(144,77077913376038260135616674),(147,139103322161239),(150,1157494381789184064),(151,4169423580052991901775),(152,40878264097666545946064128715442503686),(153,53332018831392),(154,10847144904494917246982),(155,414377898183827461),(156,38085258954464577559642158),(157,2398351474450426380294),(159,8389042212),(160,7674638251220450508936),(162,8560320698773867495464),(163,69827377856572),(165,8449599695888791535749),(166,17593729712135),(167,3689583024465072283669),(173,5172623589183318235867086624931892),(174,8389402641),(176,382843355278876692),(179,522473086676082733),(181,4362510368),(182,572019281995571222),(183,279807697290302658488111005712),(184,215423027224516386889220145170),(185,508967237408383021),(186,1135039063399112893),(187,604168542421333484611220045876),(188,69825498357792),(189,17114833059),(191,140201960316993),(192,72846340952451042572828712),(196,7674624745369370665000),(197,62128916963333),(198,4787223139855305868439623884488724),(199,1139543211977130070),(201,95118829191208),(202,17115128945972093891309668744850210820),(203,14647223737020491808772),(204,68726724763669),(205,125905154768936),(206,1040457422299242536),(208,596759038729724023150615363636),(209,8523620393),(210,8523620405),(211,1026915284114505769),(212,14228693133),(215,34155696606866874814832688),(219,7859159749997756579892),(222,20771540461074679608144308315275444228),(223,127005338427432),(224,127004801294376),(225,279803768539697356875224891396),(226,8892371100950303449128),(227,69827377684521),(228,131957033582633),(229,34154552760083626718183428),(232,5369282601),(236,55528894357545),(237,68727060791341),(238,34154552742076926534926340),(239,311994743623349224523654709292),(240,604180029024783564175888056373),(241,222656809213984),(242,5192928284428313562117352792260660),(243,9408924972110090043456),(244,139102582898752),(245,594280738880804917057249771560),(246,8560118009300832780328),(247,20605326101997283227819880855571382316),(248,140202766663765),(249,8560118009300698333224),(251,8523595835),(252,1085494519158644788),(255,9408924972660920402007),(256,508967235394977837),(257,126450682994741),(258,9076766473641289064489),(259,5838544903),(260,9408979014206778736845),(261,30829748429675369062522886),(262,102266259734690),(266,269901155030468521481835331633),(270,8523395679932774629508),(274,14647084103989821857796),(276,38085332642344636151996462),(277,9408920468511067455663),(278,563003285439995957),(281,20771479574223021724451855800174002180),(287,69825900986415),(288,33551454891329966674599942),(291,1153061708783010014),(292,572019281995890735),(293,5838807047),(296,454910296910757896),(298,77078356151944722251440290),(299,4648867770489419169814),(300,9335137992517187469517),(307,68723839180817),(308,74357940935341591244529716),(311,1099004210743418897),(315,959370085729984564),(316,97318524297256),(317,132503030849576),(318,8523409190731657134287),(319,97318390079528),(321,1085469776657268881),(322,132503030603816),(323,46730720731144),(324,46733808074805),(327,9408924972110560223272),(328,508963389520404559),(331,12550823988),(332,12013690932),(334,120960977658043),(335,66498890031626625479082036),(337,32988905898004),(338,216057591799814),(341,633901773564526818120230764597),(342,103916265431092),(343,101716839276596),(344,11953940565910712549380),(346,35736879628309),(347,828752501322260532),(348,9002857885867223318580),(349,77078356138425126604996770),(350,9002839868169239298100),(351,9002857882567748780084),(352,69827377741886),(353,56629546958889),(360,1515573),(361,122609976574048),(362,8892267504412428337297),(364,4094124054),(366,35738288914454),(367,4685909891718393954325),(368,69823015378970),(370,7583998017),(372,628947897750361596845895303334),(373,9076897086833086128283),(387,9408979020803848511703),(389,4169428084750654341173),(390,139103522553943),(391,139100906020916),(393,3557031941),(400,572025879065534511),(403,30528513243084473218678788),(404,2147663877),(406,6510190624),(415,1153045214430617745),(416,72846562344935913623519272),(417,1085469776657268776),(418,175807132578672812746151706628),(420,4169428083652954857492),(422,38387564160312983222321196),(427,4280027476154086752261),(430,8892375604549931081892),(433,116561924366468),(434,125358017388676),(443,1148557009375371469),(444,1139543211977056444),(446,9076798001593970188423),(448,9445881516149850865826),(449,631418941535313043726579974278),(450,9408924972660919164967),(459,9408947495607262208190),(460,1040449),(461,224306412503116),(464,69825901404207),(465,62128917159968),(466,38388006963242143821864982),(467,4612208489316584226848),(468,62129655570511),(469,105014568730665),(471,594281345004146896826260308020),(472,8215336564801733223432831086428166),(476,138552828133500),(477,794709),(480,252558206309889687446362308612),(482,77077913344507014826090704),(487,2535568626033900486645018843005004),(489,9445872513900143747292),(490,9003024538847128756420),(492,572025878931587117),(494,8389402677),(497,122105787880620090058072113),(500,563012082607079492),(502,68727060734029),(506,633902378470275654318923940002),(507,1135039055009685557),(508,131957436235919),(513,2535588428238272295368801196015636),(514,222104905957396),(520,62129655259153),(522,5132046386948660105942762339450932),(524,138552692973652),(527,9371945876532726186031),(530,563013732344258651),(531,74357129229057795259891720),(532,131956429430928),(533,8892375605649576943782),(535,4612235521357964099629),(539,56631493320757),(540,982961267710176212354966011908),(541,70126147164345635039248436),(543,4612208489314839396384),(548,56631627087879),(550,69825498185748),(553,50583239688212),(554,9076811516241478590662),(556,130300651741281),(558,9335137992516650573910),(559,2576175538828874190838386907365422),(561,69827176439887),(562,1135024768069656663),(563,4161183766),(566,126458200227942),(567,8449599695888791928980),(568,139103255052384),(570,574473395282612384192801513524),(573,59927746158624),(576,69827377856589),(577,33854018585813373099032620),(578,999917878962077846),(580,1736867),(581,2576168110887034289506732560728108),(584,7859159742300100657203),(589,53331481591816),(590,139103523487844),(594,15436669071),(595,38388006891179600975142974),(597,9408924972111030304974),(598,963839046982484053),(602,132506789388328),(611,69827176570927),(618,77380144799410672119767247),(624,563017030543646797),(625,67625804152854),(629,128108608659496),(633,139095066730549),(639,77380661380304522873405481),(640,9335097462319832473640),(645,132506789404712),(648,309519165702405844644403707944),(650,1148557009375387855),(653,1819516376227102752),(654,8892362092100639424552),(656,70126146885093315647807548),(657,74357460959660969791832104),(663,332155471518786503118086315572999228538932),(664,8560320664684242575425),(665,139652339761278),(666,508942496181952557),(667,123159664394325),(668,9003056068988899270755),(669,14462706748440755486726),(671,8302025743299115614368),(672,8707894651364685938852),(676,1148550411231813822),(680,1013428127953371200),(682,15436906723),(684,77078319285472674971369662),(688,596756317982466026143079628840),(689,1044962115666698327),(690,572019281996062765),(692,218256615055366),(694,74357129229057795259965472),(697,7584096333),(699,73752924578173869939130501),(700,21103522825090609554189205278069669892),(706,9076798001586788524070),(708,563017031214538822),(709,20771662167914422621367140965862072364),(710,1819489986874253350),(713,8449613206687674122437),(714,37781330214428863826640900),(715,4026966036),(718,6493974569610130808872),(719,314474552710833739215743172652),(721,34154552760095172529799172),(722,990910679572701236),(723,8892393618947298459688),(725,572025879736991852),(727,8389533793),(728,1819516376227127328),(735,1026937267568418857),(738,1153061699252314153),(739,9076883578784056729640),(740,60480052248617),(745,77380587593332633128894628),(749,62127776178221),(750,633902378211949169247122006206),(752,1135039063399170220),(757,4280059003000812896262),(759,77077507516135194125549774),(760,77380144857963515462033613),(763,311994743918447590107106361362),(766,5192928283823850728894325843427490),(772,77380661308241979623587881),(774,222108932644896),(775,1080995317645164718),(781,131951194325124),(787,631422266265752889048200282152),(788,12684009492),(790,347129557624005317137678903435791748833343),(791,33853944789819433645621292),(798,309520072470580057056555106336),(799,53332153065504),(800,29140346839060),(801,110016824881920224040419396),(802,9408979020804720935127),(812,1013423728363749521),(817,9445881516149313994914),(838,16980549684),(840,16443547700),(841,16443416628),(852,46732801286149),(861,309519165997522238921022537734),(868,1966243),(869,53332153065494),(871,563005484463267876),(879,53332421566486),(881,8194407951708271570803958917775410),(882,69827377504288),(888,9335137992516717682876),(889,314474553079719074496963362862),(891,16911958069),(894,1153061708313116862),(902,76473561182726933536538812),(904,213856219611140),(905,563012082607030340),(906,216055242866692),(907,218254266122244),(908,7449518127),(909,213858904293420),(910,222652312633348),(911,224851335888900),(914,68723839295520),(915,4649007399672469897292),(917,4169369527510876299296),(920,3252517),(925,3252519),(927,2140020493476518051844),(928,216057927548972),(929,213861052039244),(930,217707194990636),(932,222105241501740),(933,712789),(937,2352974935237687842087255090020356),(938,434193),(940,4685981958108189401125),(943,3318085),(944,56630687809558),(945,1035888394213261353),(948,3318087),(950,220458121805900),(951,222657145061452),(952,217709342736460),(953,9003002018100078084165),(954,216060880781411),(955,2662693),(957,4280099542545560346656),(961,3318111),(965,277313379838514095941117673481),(966,3285359),(977,131955757547605),(978,574474001959604417141375287428),(979,572025879736991831),(985,35736879661073),(989,4169419075903608242180),(995,67627347927078),(1001,53330676514864),(1006,69827377856604),(1008,1139534415213011092),(1010,1148557009375518910),(1012,9408924968811891458255),(1016,8117540287063797047348),(1018,117656133484605),(1019,292768064666263573),(1020,311994743623349231121865490508),(1024,131956026753228),(1036,38387933104204405648506956),(1038,1842190506357235744),(1039,1139542661952872654),(1044,30226466282644251840389124),(1045,4611956266294424485929),(1046,1026944425064693846),(1053,508950742586220566),(1058,62871780490838325389951121),(1063,11953940565911384195142),(1064,12027736550504988786756),(1069,118207634505792),(1076,2398355985748044619813),(1082,6912925703),(1091,4169401059305471877152),(1095,6912548900),(1096,4279937393165282484265),(1101,140754601959511),(1103,213859374194732),(1106,5704745013),(1107,9408812373322977894598),(1108,56629546762262),(1109,56631157776406),(1112,81919858106429),(1113,222656809050118),(1116,851242456342405152),(1118,1040455223410860096),(1122,532533),(1123,4612235521361185447944),(1125,60480052568134),(1126,8302021240249244057760),(1128,3542202753600629358668),(1129,77078356138423477672886324),(1130,77380661380308377741394082),(1131,69219305198682468769243342),(1134,69827377872990),(1136,9445881505696973373481),(1139,26642407445),(1140,69827377872958),(1146,9002839868169843277876),(1147,3557064724),(1149,3320765255823988736044),(1150,68727060570153),(1152,69823350833184),(1153,522474188402360356),(1154,633901771608703570847132786756),(1156,1139514621251829812),(1160,1148557008301629628),(1161,572019281996005438),(1162,572019281996062790),(1163,69823350849574),(1164,62126769537041),(1168,38388006963242141405921340),(1171,69825297129510),(1173,9445881522749001547998),(1175,522474188402237481),(1177,9408839394920943370390),(1178,130307430326404),(1179,63775701377060),(1180,68726255132717),(1181,1139534415615606868),(1183,4161183782),(1184,9371945884229978734734),(1185,1148557009375043636),(1188,1148550411231920273),(1189,69823350874150),(1194,125350030385216),(1195,62128917282848),(1199,77077876509571710413684926),(1200,1148555905367113890),(1202,4612235521361185349677),(1203,69827377897573),(1204,10133700616),(1206,8449622213886928781460),(1208,4698177577),(1209,1139542110049198132),(1210,7859209280796557885492),(1211,8892402627796626964589),(1213,8117526774614707970100),(1216,1008859098793811989),(1217,62128917102633),(1218,28715161434176124608938005),(1221,62128917102660),(1223,563009333223923732),(1225,68725651431484),(1228,901258132033129809411611992108),(1231,2751627271),(1232,77078356138425126940327988),(1233,46732801359908),(1242,1148553160883396798),(1245,222653252255750),(1246,3557081110),(1248,2576145827361679707859188527251496),(1257,55528894308390),(1258,56080931921960),(1259,1148553160883421371),(1262,53332153114677),(1265,1148541614467752086),(1266,563017031214342189),(1267,4649007398023202455628),(1270,55531981676597),(1272,53332622827552),(1275,9002984003701568995476),(1277,8389140528),(1278,10847144909993683369990),(1280,3221561382),(1281,495452589698629654),(1283,572024230469492830),(1285,62129789599789),(1286,68726725238869),(1287,38388006891177951707627582),(1289,1026867449788104724),(1290,60480052568102),(1294,69827377618952),(1295,5838905385),(1298,9408979020803647135934),(1301,7583858705),(1302,572025873629356040),(1305,16913170549),(1308,5839003656),(1309,56630687973398),(1310,9076843046387410083975),(1312,572025879736934494),(1314,562979093835259945),(1315,8892371100950437871782),(1316,126449676189737),(1318,609138438938087785239549386760),(1319,4685981960860659458085),(1323,522446697188892677),(1324,77078097897519442973646900),(1325,633902378211998707192077582498),(1328,572019281995767830),(1329,1139532216122646624),(1330,38386604799000265638330372),(1332,954832948380205121),(1333,16913301621),(1335,55528894308372),(1337,68727664902236),(1338,63775231475731),(1340,62128917282881),(1342,3136320334185749331972),(1343,6778749013),(1345,35737282281494),(1346,62128782958640),(1347,5839003689),(1350,59380540940356),(1352,8892393620049025999012),(1353,9445881522749001416894),(1356,26642407428),(1357,2751725588),(1358,572019281996062761),(1363,2751725573),(1364,60480052568105),(1365,5132068673494926788620288161873952),(1366,1515561),(1367,6778568709),(1371,508942496047636512),(1373,27179261958),(1376,2751725590),(1377,1148550411634614491),(1380,572013782223036457),(1382,508942495107956742),(1383,495452589698629695),(1385,5838979091),(1386,507923),(1387,69825498669088),(1388,311998673111909853079594975308),(1390,15033098304),(1391,8389402718),(1392,292767513970909190),(1393,13221855373),(1396,8892262985418631422092),(1397,56631426072617),(1399,224855966539780),(1401,138553499295951),(1406,8523227183),(1409,9445881521099398504673),(1410,4169428067156723154950),(1418,563013731471810620),(1419,4648867771589669011500),(1421,68727262117947),(1422,9408965508355497582782),(1423,62129319895105),(1429,463924644199129120),(1434,314470622262839742549553627152),(1436,13429788193594314162225),(1438,4612208486566060204064),(1439,55528558764037),(1441,9003002018100078477460),(1442,572025876515348512),(1443,2751725575),(1444,68916446482411162749247630),(1445,8389361717),(1446,122609975935040),(1447,454892702778163205),(1451,463926291318824992),(1452,9408974517205159870566),(1453,46731995906053),(1454,27448221728),(1455,59380540940324),(1456,56631426277455),(1457,982953710964482848851849428996),(1465,53803619178460360269627444),(1466,14363033664),(1468,37782363308677427955613740),(1469,3320765255821505380356),(1471,571992889958408224),(1472,563009333827764284),(1476,6510116881),(1480,9408979023553500029150),(1481,1085494518219399313),(1484,46732801286166),(1486,33854018585804027250196524),(1492,9408852906269715611783),(1493,73752887684684622807072900),(1494,8523669591),(1497,53332488609824),(1500,6912925715),(1503,604183655986736918782690312340),(1506,1824027674583752780),(1507,1783495277937418316),(1508,1004420928631717972),(1509,122609976574016),(1510,563012082606932016),(1512,69276145549399),(1513,9076798001593969721415),(1516,162180112728070),(1518,139103657705574),(1519,562985690569449504),(1521,287231106839147705184037732372),(1523,46733606690833),(1526,1044962115666501697),(1527,53331616104480),(1528,69827377619015),(1529,69827377242133),(1533,8389304402),(1537,56629211316271),(1538,68726255534157),(1540,56629546967087),(1541,31131979902594524645572612),(1542,56631426146372),(1544,6510329873),(1548,722992045518114597826852093956),(1556,62128917299232),(1558,62129319985231),(1562,11207893011),(1564,1153061708849963198),(1566,9076770979996407218326),(1567,572019281391935567),(1570,6912614447),(1572,62128917241921),(1573,8389435477),(1574,222653252263942),(1578,522469789684899860),(1580,5839142982),(1584,1148557009174143191),(1585,6509994006),(1586,53330676203540),(1590,463909248888594464),(1595,9445881521099398504670),(1596,53330676531260),(1597,68723839320096),(1601,5704785961),(1602,1153061708313141438),(1603,9445872500154771898583),(1606,4161183751),(1608,240188176125290674740726480900),(1609,1148557009711145135),(1611,69827377741889),(1614,1080994217999245484),(1618,9076838537839242788999),(1619,9335137996365948010660),(1626,1044962115666501694),(1630,4362584124),(1631,8389140542),(1632,8523849793),(1633,572025879736934462),(1639,1024053),(1640,1823980390281453574),(1641,69823350849558),(1642,69823350874134),(1644,1135039063399170237),(1647,68723839246372),(1648,491573),(1655,13355221033),(1658,1148557008301646014),(1659,19647000139804861551255560),(1661,1148550411634647175),(1663,1148557009375502556),(1668,9335178535360133562461),(1670,562985691710398496),(1674,8523358268),(1676,37936372719621),(1679,4685878361574743728172),(1689,4362256404),(1693,292768063592595478),(1694,73753035317191154599231637),(1695,5838635016),(1704,631423777755100336306609701014),(1705,4649011904371877331020),(1707,68725986951200),(1710,88255274414892394825711620),(1712,6308945958),(1715,62127776063527),(1716,1139534415213011140),(1718,14757823148216879308818),(1720,1040455223477985427),(1723,69826370846742),(1727,30829305680793252013326340),(1728,2140029502323630850052),(1730,62129789739056),(1733,1819489987612450848),(1739,5369266217),(1740,283753167957860360),(1742,572024230469533775),(1750,3320796782121629925382),(1752,9076870067985173766183),(1754,5838979125),(1756,55531847393350),(1761,53330676531248),(1762,1148550411634647206),(1763,454892702644117512),(1766,5838807060),(1768,56629010014249),(1769,56628070391816),(1773,69825297104934),(1775,222105711222816),(1776,16980295744),(1777,37480722248663321169739820),(1782,7674566190327676338225),(1785,8523726907),(1789,4280108551390592573478),(1790,180241),(1792,572025877991931983),(1793,1139543212379906212),(1796,68723839246356),(1797,47833453936662),(1798,5839044670),(1799,1144038011215790096),(1800,4362584112),(1801,55531042127892),(1802,1139534415213011077),(1806,28715419661567706661961732),(1810,10773132750418941878293),(1820,8389402704),(1826,261234070107906052),(1834,572024229798355023),(1835,30226244885681618611650564),(1838,39037293477908),(1839,499956188252192790),(1843,13356277768),(1844,69826370871318),(1847,563013732344012859),(1857,1148550411634647238),(1860,1783487578738401321),(1861,13429788191944442880044),(1865,29140078370836),(1866,55531041890345),(1870,69825498456124),(1871,9003096605238333579460),(1879,222105711403052),(1881,563013732343971891),(1889,1148557009375502524),(1890,562985691710447648),(1891,140200551743650),(1893,1819489987679658030),(1897,4362412054),(1901,6494042131851214160008),(1904,7382818823),(1907,62126769430560),(1913,224855832305670),(1917,572024230469156911),(1921,8302025743299115221073),(1922,1157557610485874752),(1923,572019282331172911),(1924,4169256919925052817414),(1925,10773348932546904498180),(1934,4169256919925052858374),(1937,62129319985199),(1938,563000536661114948),(1940,62129655373872),(1941,4362256401),(1943,38083524784858170495696916),(1947,572019282331312175),(1955,4648867771589668995111),(1958,30225285519868054475153412),(1961,68725986926624),(1962,68727664771132),(1975,1144032512986611838),(1978,17046683681),(1979,19647295310230786880356356),(1980,139646432780308),(1981,47831507533831),(1988,69824827367477),(1990,4362240017),(1992,508967235126427693),(1997,131398552305705),(1999,522473088689184773),(2005,5839003668),(2028,222105711386670),(2030,222105442885678),(2032,125358352932996),(2033,4169401057653117083652),(2036,459414994304696340),(2042,9335137992517187502225),(2044,1031444175731146949),(2052,69825095983126),(2054,69822545518633),(2055,2250741493062791380996),(2057,55529364168745),(2063,6510272532),(2064,6912925737),(2072,3557105696),(2074,6509994025),(2079,13221019689),(2082,1153061708514320559)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ec2f287630001 0x1d2c41985050dfa 0x1ae03580330e0e 0x141437e85fb0086) (w 0x19e4011883319ea 0xcc05287070e96 0x141452d4023862e 0xee2021c7070d2e)) (q (w 0x74c04f8219095a 0x11b455481b510ca 0x143464288d50bca 0x1c1c011820f0086) (w 0x122418b80a50e96 0x3844011c0330002 0x8c6e180668087 0xda40728d5080cf))) (q (q (w 0x172416182cf0bca 0x19a052c697036a 0x19e0118337060a 0x28940528b590df9) (w 0x1b8409685190257 0x64600080330c2a 0x24fc11680c90e7d 0x5f40bb40c98982)) (q (w 0x68441b89550d9e 0x1a6c36186bf0b66 0x17ec2ac86570cd6 0x130409b80c91072) (w 0x401980a5106a 0x19c0c886b70cf2 0x32441a40678046 0x146403340a58d52)))) (q (q (q (w 0x3260118dc280cf 0x4de6e28cfb0755 0xc1427f870310f1 0x8c00083370066) (w 0x374441c40c98192 0x5de01981e70002 0x122404280a1107d 0x1854370812d0002)) (q (w 0x4dc04240a18066 0x1d2c0bb80a0825b 0x16141c48f248143 0x13046e981b50586) (w 0x5dc096883882ef 0x28434b874b0066 0x2945a680010046 0x19c01186e10142))) (q (q (w 0x32441a80c90002 0x20cc6e1886280cf 0x19e3a5802300ce 0x2863a580a11065) (w 0x1afa052c28d1489 0x20e2096cf550436 0x20cc28c86b70ab2 0x1a6c16481b51d8e)) (q (w 0x284260812d0c96 0x19c10780230912 0x19e4000874b0192 0x3a033c0c9106a) (w 0x1c1c2a486fb0d62 0x792050c5050d2e 0xc1c15d8cff0b7e 0x4aa064c7070912))))) (q (q (q (q (w 0x1d2c419850500d6 0x4ae01987070002 0x1dc4b88db103ad 0x17ec09b869712aa) (w 0x4ac41c8c770cce 0x141401180010c12 0x1c1c3a580431066 0xea011c03300ce)) (q (w 0x3a5443e403b8a32 0x220a01dc0010076 0xec381888b125e 0x1a3400086790066) (w 0x1224183825519fe 0x78a01dc1f10066 0x6d4304858d0666 0x8c383803b1116))) (q (q (w 0xee00081f10066 0xec2fd8c61018d 0xee01981f10002 0x1d2c01d818f0771) (w 0x5201dc1f10066 0x7f438385fb1586 0x20cc064883e802b 0x1d2c01980010076)) (q (w 0xc5c035403b83e2 0x20cc01d87070c12 0x7c43a5803302fe 0xee0bf88390002) (w 0x25841278cef0b31 0x166c3338955002a 0x17ec0908c770dfa 0x1c1c011825b0912)))) (q (q (q (w 0x20cc28286970002 0x7c43a5803302fe 0xc5c2e440238076 0x10643228a250bca) (w 0xee01180010066 0xc7418c82ff1055 0x2a6c01480b88087 0x2f2401d4067911e)) (q (w 0x216442a80230dc2 0x1c0c2e2403b8046 0x214c00088590066 0x215420c80230076) (w 0x2f24495403b8046 0x17ec34a86e10e06 0x1e4434d899880d7 0x21a418b889f0ab2))) (q (q (w 0x337c17f80a5030a 0x1854035885f0a32 0x401d80230066 0xc5c17e889080d7) (w 0x30d46e240b98fca 0x6140c188570ea6 0x217c66f82ff014a 0x19ec03588530172)) (q (w 0x401d80230066 0x21540198489015e 0x33fa01dc03b0046 0xc5c42b85491276) (w 0x433d8dd1125e 0x24ea035c0230066 0x1ac4a189a10cc6 0x217c01987070912)))))) (q (q (q (q (q (w 0x2c0c42c406b8046 0x8c42f86ab00d6 0x1ae019803b0e0e 0x31464283451f35) (w 0x29470483170306 0x1c1c1468dd119be 0x6d403580330076 0xccc03340a58002)) (q (w 0xe0418b820f01e2 0x185424486e10c12 0x1c1c052806b0cea 0x19e00080330076) (w 0x2384033836f10a5 0xec38380230a1a 0x2242033c0010066 0x88415c40a585fe))) (q (q (w 0x91c00a8aad0446 0x143463b866b0bf6 0x16540eb40158e0e 0x1ecc03a8337030e) (w 0x64272407584d6 0x1d43de89490506 0x321418b86b70912 0x544298ad30e0e)) (q (w 0xc5c09b8857014a 0x143464289d711aa 0x216434a85fb1586 0x1224035867500ce) (w 0xec38380010046 0x17c400740018066 0x562fd87071586 0x601180011061)))) (q (q (q (w 0xa34601819518c9 0x3114797401982ca 0x17946c28a0b019a 0x103437083170e02) (w 0x359c38e84048047 0x119c49f8ad501f6 0x10f404184270046 0x20e40c5840d0002)) (q (w 0x1a5c355883d106a 0x2d34462883502b2 0x19ca011c6e1118a 0x30b40f5854d055a) (w 0xefc38689e712e6 0x361430f825b0b66 0x1264258840d0bca 0x16cc1d488868077))) (q (q (w 0x18b419c82ed0e1a 0x30a429684b10932 0x434586ab0d6e 0x2a6409a4067881a) (w 0x3abc3a2871d0e76 0xc7438085e51416 0x1d22035c3170632 0xe438e82610782)) (q (w 0x1ac56a8c791b86 0x19c213806500da 0x421e8697081a 0x7aa033c1650d56) (w 0x19cc440846f055e 0x153c1a3824d04a6 0x2cac5f7860f0a9a 0x17419689e707ae))))) (q (q (q (q (w 0x14b421384b10932 0x1a5c23486e10a56 0x434586ab087a 0x2d8c3b840759112) (w 0x2bc001801e815f 0x1db447d87290602 0x186a001c165096e 0x2f40a8814b01ee)) (q (w 0x29646328299022e 0x22042a682c70ce6 0x10f446585810b0e 0x1a5c18b87010bca) (w 0xe2c4b48932803f 0x115c45340af86d2 0x207c0cd854107e6 0x7c440854d0d9a))) (q (q (w 0x125c05788cb0b02 0xffc001852913ce 0xfe47708075080e 0xc6418e87010bca) (w 0x1a5c23486e1062e 0x434586ab087a 0x1e2a001c88902ca 0x2b84084401f80e6)) (q (w 0x311469d80eb003e 0x2b5463c8dc30072 0x59403388890006 0xe28c870f0046) (w 0x1c042f28a0b03b9 0x1a5c18b8319063a 0x1d628c88770d56 0x72a05cc71d0b61)))) (q (q (q (w 0x194036807515aa 0x21dc21e8697084e 0xb1c56640758a32 0x179477080c58b0e) (w 0x1a5c18b831d0e02 0x31e28c88770d56 0x34ec13080eb1e11 0x31c56a80390676)) (q (w 0x21dc0008075015e 0x21cc0ab80758a32 0x9ca001c70f0006 0x2d45558751188a) (w 0x3b1c56a8909041e 0xec58e83170656 0x139c213805d00e6 0x11a43708c2912ae))) (q (q (w 0x1aac364843d0d2e 0x1c3c01180010d16 0x20d441e840d1072 0xc41a81590006) (w 0x1e403d861a8007 0xdb42a7884e8077 0x3abc4f3875f185a 0x179430f8a0b077e)) (q (w 0x126437083170dfa 0x2e46e1407989ce 0x1b4032816515aa 0xf7c3af884e8173) (w 0x187c4f38eaf0b6a 0x179433a8f5312ca 0x1bec37e888b0d36 0x19c05c831700f2))))))) (q (q (q (q (q (q (w 0x30a424c84e7084e 0x111c3708a79081a 0x421e869708d2 0x2252033c1650006) (w 0x59433d80230c7a 0x3f6203cc0671112 0x3b844dd80b9988a 0x179456a8c791b86)) (q (w 0x594549892b062e 0xe9c10a86c0818f 0x2f415f82ed0fa6 0x2204163819b18ca) (w 0x1a6c2f288cb0b0e 0xc6437d86fd0cd6 0x43498165062e 0x3b1404d40c98cea))) (q (q (w 0x3246368dc30072 0x355c20783ff015e 0x1e406388951ea6 0x59403388890a32) (w 0xe600186970002 0x21dc213806d032d 0x19c05780c480cf 0x1a6c2f289650e8a)) (q (w 0xc5c18c86fb0dfa 0x428c843d0d2e 0x19d404188771dce 0x31ec439807510f2) (w 0x21cc001807510f2 0x1bda01cc1570072 0x20fa011c0390046 0x8c34983f50992)))) (q (q (q (w 0x30a44ab84e70962 0xc36480010d2e 0x56401c8835107a 0x3a001c039106a) (w 0x1454058802389ae 0x10fa01cc69706ee 0xbbc00c4067860a 0x660b283130b2e)) (q (w 0x1d6000817b0071 0x232c10681811105 0x1794301862b022a 0x1ac438081511872) (w 0x2b5409d8c7880f3 0x15842aa409b82ca 0x1e408b800f05d6 0x31b404d831702a2))) (q (q (w 0xda4252804f00b2 0x1a5c00880f7091a 0x5940418693087a 0x4603a80011116) (w 0x220c027c3610c4d 0x1f4c59c821116be 0x2aec57087971d5e 0x40c54182dd007e)) (q (w 0x441c180e501ea 0x222c19680830c2a 0x4603a800102ca 0xd4118834106c9) (w 0xe4402e809d15c6 0x106c04583fb06d2 0xd0c1a38b890f96 0x2bcc4eb811f1686))))) (q (q (q (q (w 0x441ce860106fa 0x4349843d0d2e 0x9c00188c500ea 0x3dc06e401182ca) (w 0x16040898369007e 0x15c42f284af0a9a 0xdc1cb89b508ae 0x189c0278ff90d62)) (q (w 0x10f434b819b096a 0xec43a440278d26 0x9c43889390e36 0x31ec62283170632) (w 0x21cc30a808313f6 0x55c000807510f2 0x11ec1df8b78804f 0x2c7434d86c11eaa))) (q (q (w 0x31ec62283170632 0xf5c33a830513f6 0x21e401381570c02 0x1d4462801110e6) (w 0x4c01f40118006 0x20fa006c017001a 0xbfc7a34013918a 0x195c34d89e503c2)) (q (w 0x119c4de8317163a 0x4c4f180e50dc2 0x1a5c22a83f31722 0xc247843d0bde) (w 0x231441e40178002 0x22a200bc017004f 0x13e41f888b160a 0xd843e181691691)))) (q (q (q (w 0x1c4c02cc0f50c36 0xe445158065009e 0x12c44fb834701ca 0x1a4c21e848f08c2) (w 0x6ec0558058809f 0x3cac33a8d330372 0x222441e88951152 0x25d44fb8347009e)) (q (w 0xfcc5c880170d26 0xe741b484a507d6 0x17bc5d4845501ca 0x1a5c00189e3091e) (w 0xe0068001087a 0xda44ba87731315 0x24fa00bc00d0d26 0x36c5428fdd0472))) (q (q (w 0x39c2cb89e71376 0x126463180cd0746 0x1b844ab8c290106 0x15ec234802702b2) (w 0x231441a404f8006 0x19a027c04f00b3 0x323406d406782be 0x119a03acad5127e)) (q (w 0x22f203ccd0d01f2 0x40278003118a 0x187c1308138809f 0x29e4614840d0c4a) (w 0x64c10640ab82ca 0x3406f811104ee 0x62409e809c8163 0x2ac20887c0813b)))))) (q (q (q (q (q (w 0x1f245c488768157 0x89c257809d0156 0xd1c64e88010846 0x25ec1af80350062) (w 0x16cc0588523033a 0x8ac65289090e1a 0x10f434b86e108d2 0x13c34980030af6)) (q (w 0x34000881f0d56 0x108c0a087b8813b 0xd401880e304b6 0x394312897b06be) (w 0x2c424685b30a46 0x329448480170e1a 0x20f441a840d0456 0x1a5c370881f013a))) (q (q (w 0x13c3498003087a 0x19a00bc00d0002 0x3c7456640358cea 0x55c0418ee7013b) (w 0x21dc01a88948157 0x16bc41f40358156 0x5c01a883d106a 0x20413f8098802f)) (q (w 0xfec291842900f6 0x50c0a48ec701ea 0x123430386e106fa 0x257c006869706f6) (w 0xc21e80170c0e 0x9f429740178002 0x1a5c2478ba908aa 0x5c0068693087a)))) (q (q (q (w 0xe0008003009e 0x5e00680111069 0x5c00883dd107d 0x3400080030072) (w 0x401c8012806b 0x13e00183dd001a 0x1d1403dca991379 0x7b418e83190356)) (q (w 0x165c0be802900f2 0x21e441a82ff19be 0xd0c106820f009e 0x142c14789d705a2) (w 0xe434b80350bf6 0xd600680010006 0x189c1a086011ff1 0x4b42d981df106e))) (q (q (w 0x279c24b869f084a 0xff41ff80af050a 0x38e456f8b1b0f72 0x564264815d065a) (w 0x4441c883f0cea 0x18543708469002e 0xd400080030072 0x12441644011801a)) (q (w 0x13e62689ba802f 0x26c1768237002d 0x13c75783390676 0x20fc08f81650106) (w 0x29ac03340178002 0x275c10681f900f3 0xe414785fb0d2e 0x26600680010006))))) (q (q (q (q (w 0xff41ff8977079d 0x13241968e3915be 0x5c04c883702b2 0xd0c21e8ca508d2) (w 0x8340c981f9041e 0xa3c2fd869713ae 0xe401a80110a16 0x5e00680010006)) (q (w 0x3abc01ac083009d 0x21e441a8cbf02ae 0x275c106820f002e 0x1a5c00885fb051e) (w 0x3400080030072 0x7e40df815a8023 0x5e0068dc50aa6 0x48204cc1430bb9))) (q (q (w 0x15404c800d0a16 0xc008870713c6 0x15da001c0010d2e 0x5642b640118d1e) (w 0x421e8697081a 0x16602c80270006 0x2a6a021c0430149 0x9204cc07719ee)) (q (w 0x98c073871d1d5e 0x59404c8ac1168e 0x20fc33d828d14ae 0x402c80390006) (w 0x10a012c3dd001a 0x21e400188350cf6 0x402c8039004a 0xad454d4025801a)))) (q (q (q (w 0x25c45538e568073 0x126c5a380af01ce 0x111c34b856d1582 0x155c03b8001087a) (w 0x5640018469010a 0x55c01c4025804a 0x9400188350073 0x10e03b808e804b)) (q (w 0x944f180e50006 0x40fc4fb40598002 0x1644ba869306d2 0x123c34b84551752) (w 0xc0128001087a 0x2182001c519001a 0x3c2c53a40258986 0x2f1c1938731016a))) (q (q (w 0x16603280d309e2 0x14ac1ff838d0159 0x19ec02c8596811f 0x23c06a81090266) (w 0x945d985ea80b3 0x1b4032813300b2 0x19ec00180cd0212 0x940bc8860804b)) (q (w 0x1c6437740258006 0x179c03a4059864a 0x92047cdf30646 0x32347bb402582b2) (w 0x403433d831f1122 0x2962e683408137 0x164a056c4eb0ae1 0x135400740af8a2e)))))))) (q (q (q (q (q (q (q (w 0x2c63848259190e 0x10740078ac3006d 0x3b6a01bc3c50fd2 0x6d444640c584f2) (w 0x326016835a818f 0x1a64652819d007d 0x2a6408340d3887a 0x1a6465240dd816a)) (q (w 0x13f428188d681c7 0x1361a8804c81e3 0xc7c66a80eb0b45 0x126024839281ef) (w 0x242207dc00d0419 0x344ba4111801a 0x45600688d28227 0x105208bc00d0439))) (q (q (w 0x34331411f801a 0x4ae00683428243 0x43a099c00d0bf9 0x3c4058400d801a) (w 0x75a087c48f09b6 0x2212037c1b100de 0x4fa09ac8611d2a 0xe6c0218aef0306)) (q (w 0x2b2021c4bd09a2 0x2112056c5530d1e 0x277443d41378836 0x13bc079413990c2) (w 0xf4c3338ca681e7 0x13a427687f88277 0x4fe1928f4c827b 0x2d438b80490599)))) (q (q (q (w 0x1d419287451532 0x126146808f081a 0x1d40c5808f027d 0x113209fc83d011f) (w 0x85c09f414182b2 0x4fe146867b0552 0x34420685db0091 0x33409f40498182)) (q (w 0x176c04782a8827f 0x1892024c40d0092 0x15c411485b30472 0x103403a84eb0aa6) (w 0x23e44b888d000e 0x23a0a4c2df1fd1 0x23e223868f027e 0x23c44080491109))) (q (q (w 0x12641a828d0cf6 0x361203dc20b00f5 0x1d411487190472 0x23e0d28897081a) (w 0x234203dc07b0e89 0x12845428f070b6e 0x1ec263805915fa 0xaa45a7821705ea)) (q (w 0xa3433d8fe901da 0x21dc43d80cd027f 0x1266708049011e 0x940a483bb10a5) (w 0x23c09c886e811f 0xd32012c049004a 0x114420484e70862 0x74015804d022e))))) (q (q (q (q (w 0x4fc43182170082 0x21cc3a588a51346 0x21dc42a887b1302 0x1254146867b004a) (w 0x20c03d40258092 0xce410882390632 0xc4c33d833d126e 0x2bf4646820a8093)) (q (w 0x59418f894b1202 0x20c773807a809b 0xbec177804d112e 0x1260b283130092) (w 0x13633d87f7054d 0x1646b384a1035d 0xbbc10584c715fa 0x252c6468535009a))) (q (q (w 0x21ec18f8cd31f12 0x94146804910ee 0x1c646228d84804b 0x323456a900e8093) (w 0x12467085db162e 0x69444b840d0316 0xc2c74e88968093 0x304041871d1d96)) (q (w 0x64601816501a2 0x293a00cc28d0092 0xa40608c0b0432 0xa3433d8937054e) (w 0x153c35184388053 0x18846f188fb169e 0x5bc13984010812 0x1d14770867b0eaa)))) (q (q (q (w 0xa3411f871b0e9a 0x15a466785e71be6 0x3b84146823f0e8a 0x3e42024c5e71be6) (w 0x231402440598426 0x8fc6f9802900b2 0x6443b887b0bce 0x109a00cc025051a)) (q (w 0xe4a012cc1109ce 0x1ee1b9806580ca 0x15e2047d0350031 0x23dc07380eb14ae) (w 0x19ec1468a6f0b2e 0x41409cc0cd1d26 0x5820a4c077019a 0x52400c414b819a))) (q (q (w 0x3bea00cc08f10f6 0x7a2047c25f1b32 0x30a404184e700d6 0x2f7434a86ab081a) (w 0x56403a818b0006 0x5c4032406b888e 0x304166883b01b6 0xa3403a8fe901de)) (q (w 0x1034001806b10da 0x2144010876a80cb 0x19603280328043 0x318c084806d1fc5) (w 0x19400c406b819a 0x13cc1fb406587ba 0x64001806510d6 0x1d65ee888a80cb)))))) (q (q (q (q (q (w 0x2aaa032d03500c9 0xc2c2d182ed065e 0x62c355868b1066 0x103403d800310da) (w 0x19400c803300d6 0xbc44a406582b2 0xc019806510d6 0x14ea032c3dd0032)) (q (w 0x3fa40778083054a 0x1ae0018863051a 0x100420484351aa5 0x5c41c98c5908ee) (w 0x30407f89bd047a 0x1ac7f480ef1b6a 0xc43188770dc2 0x742035c0650032))) (q (q (w 0x2d2a03dc36b0802 0x11c443c80438086 0xc431806b00f6 0x1ae03288770032) (w 0x30b421a89e50b15 0x10dc62c88ab09c6 0x3061b780ef1b6a 0xc431847110f2)) (q (w 0x19400c806b10ee 0x19628381168033 0x4c07b8e15111a 0x1ae2a8848f0626) (w 0xe5419880fd08cd 0x35a405e83470b2e 0x36e00c80130fc2 0xff400984db0a7d)))) (q (q (q (w 0x54c00c855101b6 0x2292035c01900d6 0x210406a8041027e 0xc4c020c51f1062) (w 0x36e0b5806b0032 0x20c4020802b0295 0x1ac06d81570032 0x55c0b588328057)) (q (w 0xae01580419066 0x20c45cc81391081 0xac41980190aa2 0x3941b48c3c80d7) (w 0x2f41a3810512e2 0x1dc24787e11ad2 0x39c04d40db8d32 0x55c04c409b99aa))) (q (q (w 0x333c015806b04da 0x1ae0b580488057 0x1ac0fa80590051 0x206448940298bce) (w 0xc9426384010812 0x147c014806b8492 0x19043ac82a28053 0x6202cc059019a)) (q (w 0x122014c02b0052 0xac2f3805902ae 0x5ac42040298052 0x3543f088608093) (w 0x3dd40244059817a 0x3de2014c0290093 0x46c437889900b2 0x333c014802b0032))))) (q (q (q (q (w 0x21b431489108053 0x3824419402b8006 0x64019802b0006 0x3fa4014c0cd0052) (w 0x1660148dcd0057 0x11a40938bad1131 0x166014801900b2 0x3fa4021c07b0085)) (q (w 0x6402c851f0182 0x4a02cc0cd0052 0xa402c8033005e 0x18841fe8dec8067) (w 0x33401540598c3e 0x30401980290086 0x6428f80290066 0xa6071803e8033))) (q (q (w 0x21ca00cc019004d 0x103c0124027834a 0x1fc3e0402582c6 0x56441a402b8f72) (w 0x6ac02e89170212 0xac14281ed03e6 0xa3447b817d0eaa 0x9c16880cd0a16)) (q (w 0x23142a840278032 0x1bc4009402b90ce 0x63c43640138032 0x3354176804c8067) (w 0xa342a88013063e 0x4e00c80270066 0x2412021c20310b1 0x255441b845313da)))) (q (q (q (w 0x4aa026c67b1062 0x7b400d800f053a 0x13448b81ab0856 0xa3438483791c06) (w 0x5f42cb82ed0a16 0xa140f6407b91ee 0x2f9c48b87cb0356 0x5f403d885f107e)) (q (w 0x334285828d11ee 0xcc009804305a2 0x219a009c0270032 0x122013c88d0006) (w 0x4e00980410006 0x35414482ed0099 0x34a024c83112aa 0x13624785071ae2))) (q (q (w 0x1ee44c800310d9 0x40d4009c9d50025 0x21cc01580428133 0xda4523402b8132) (w 0xd1c0ea89710356 0x17347018e9f02fa 0x3602021c0770d12 0x34407c82d90426)) (q (w 0x404c6e381b314ea 0x274c0c28a6f03b2 0x19ec81a903110e2 0x64021801300ee) (w 0x11c204cc02b0026 0x2660098099206a 0xa3452b809b0091 0x36c02187090cf6))))))) (q (q (q (q (q (q (w 0x6401580990082 0x26c41f402b8026 0xac33d828d14ae 0x26403d402b8026) (w 0x36c09a40418056 0x10401980030086 0x64015802700f6 0x287c009402b8026)) (q (w 0x20ca009cccf0056 0x92015c8410006 0xc43d402580e6 0x69441a403390c6) (w 0x26625a85d28083 0x123c04dc4db0161 0x1734258818c8163 0x12406a82ab096a))) (q (q (w 0xa3428380b11062 0x20cc41f8f050cf6 0xac00980190082 0x17da020c8c5199e) (w 0x280c604843516c2 0x36d421b8c591156 0x2eb45dc836f01de 0x4c00c80410c2a)) (q (w 0x10635184f68033 0x4c462811b0055 0x35b432940498032 0x6481080488183) (w 0x27c43b740138026 0x57c1968ad7178a 0x8e26f80228033 0x2192024c14d0205)))) (q (q (q (w 0x225a066c8850006 0x21aa068c86b0006 0x443040d5813e 0x13d461f8e0081ef) (w 0x3f62d9854081f3 0x105c284813318ed 0x270200ac707002a 0x13345f140ff9be6)) (q (w 0x2a444464103889e 0x4114011411b910a 0x1c0c7618cff0222 0x4c134413390de) (w 0x14747fc80fb026b 0x154c0fc80b70b8e 0x4e600986910d32 0x17da09fc07f00f5))) (q (q (w 0xc745678bb90dbe 0x3bc365836f1c1a 0x5c22087a48293 0x1a5434884b5033a) (w 0x5e0098cfb1d06 0x3a0c1f8859b03fd 0x11a40a480750956 0x185403f8899027e)) (q (w 0x2254624813e8297 0xe6403d413f8296 0x2eb45f680748297 0x5360a58469096a) (w 0x298403a84eb17d9 0x3bc234814d112a 0x226c03a414d8296 0x21e425a8707002a))))) (q (q (q (q (w 0x22640a58469027e 0x28f4005413f829a 0x89c13b83af0382 0x5141e685e119b2) (w 0x154c27580ad0d2a 0x4fc44a8b1f00ea 0x11a40cd814d1132 0x3bc76980130296)) (q (w 0xcea09fc83f0296 0x55c00c8e9d0172 0x92407f4019863e 0x6da05cc40d0bce) (w 0x3fe00986dd08b6 0xda43ad80b50561 0x2fc24687430ee2 0x303456b832d0196))) (q (q (w 0x5640a080af10b6 0x155c68a8839106a 0x4e4087843d088e 0xd841a3854d0cc2) (w 0x199c33780ff05da 0x17342d384b5194e 0x2d600986910336 0x16041fe85e50149)) (q (w 0x3dbc2468369071e 0x9ec05a811b015e 0xd1c1b080ff0222 0x1984333866f0a9a) (w 0x173425a8ca70b4e 0x10f40cd86910aae 0x146a052c0130006 0xf7c130884f0ebe)))) (q (q (q (w 0x12642b9872b150a 0x59453c840d1852 0xbc06880b5888e 0x146c0b4841e8237) (w 0x55c02787cd094a 0x3dbc0768f8d090a 0x123c0268507017a 0x46c43d87e11c2a)) (q (w 0xbc2ab839901a2 0x13609f80a50006 0x2fc27888290041 0x2e456b8c290196) (w 0x10340ac85730282 0x155c0178447107a 0x5a4781816e8043 0x28ac6f987b900d6))) (q (q (w 0x154441e83470bce 0x8441a84db1ad2 0x13409f80a5005e 0x4fc017804d0056) (w 0x102424b88d08043 0x64649886e809b 0x19bc07f81111bc2 0x169c03a86610cce)) (q (w 0x12d47018ca710c6 0x66c348845d0b9a 0x4c09f802f0042 0x3c19f87be8033) (w 0x82417680891232 0xe6443789110e0a 0x155c05a886314c6 0x7a4017886b088e)))))) (q (q (q (q (q (w 0x8409f84470032 0xd8405780288033 0x53c5604021887a 0x6d40ac80131536) (w 0x10c2ab81a3111a 0xa600c8003027e 0x255c02383df1c39 0xcb454d8ac11852)) (q (w 0x3444c18159154e 0x4fc01780290346 0xe6441a40298032 0xa4087887b008f) (w 0x162035c13f0006 0x5a40438d970c3a 0x12c1a385e71ba6 0x15443dc80f1053e))) (q (q (w 0x9bc26d848f1ad2 0x10f4348883d106a 0x2f4a025c01300ee 0x2bc010897101ea) (w 0x8634c843d068e 0x6409f83990095 0x2802025c06b0052 0xcc13680db018e)) (q (w 0x1ac02580d10056 0x4fc01780030052 0x68c00c40298032 0x4fc01780290266) (w 0x2a9c0ee404b8026 0x370c16b8301063a 0x5941368ab7168e 0x12c435844703d2)))) (q (q (q (w 0xa409f802f0032 0x55c08c80d48097 0x12c41988630032 0x16609f802f0052) (w 0x16443788b91221 0x218c06a883302ae 0xa409f802f0096 0x38400840198032)) (q (w 0x1c2425a813a8023 0x1e9a014c0130336 0x5d42ba404b8bce 0x1adc34884eb015a) (w 0x166009819b0032 0xb3a035c0670055 0x1132043ce0b1b62 0x2b5c7a980830216))) (q (q (w 0x3954044c01902b2 0x29602380190d3a 0x6434e84630111 0x21cc09c88768113) (w 0x2b2044c0a50112 0x224431886708b2 0x4c00c819b014a 0x6433a806a8113)) (q (w 0x62035c0890066 0xc7c41a40898b5e 0xb4c06940a59986 0x1640a283cd04ee) (w 0x21cc2a984eb015a 0x640cd8089014a 0x218a044c0130c2a 0x1ac00c80890b5e))))) (q (q (q (q (w 0x2242d780328113 0x182035c01900d6 0x186077867501e6 0x2eb44398bed1069) (w 0x640308877096a 0x18fc0418b7a80c3 0x56480f80cb1ea6 0x22607780190dbe)) (q (w 0x2f4443940a580d6 0x29443d8877002e 0x5e035846900c2 0xc140418abb0129) (w 0x1ac41a81571f56 0x5e00b80a50032 0x2b8c0b4859d007d 0xf543e685a50fe2))) (q (q (w 0x4c21e8003091e 0x21bc4a487be80c3 0x99c59e84b100c2 0x3e32030c675041e) (w 0x1d3413a8dfd11ce 0xc64030889f0e8a 0x32f412d8239063e 0x1a44182815713f6)) (q (w 0x342030c0130032 0x25b2030c0610732 0x39405e84851cce 0x123c0398dfd0212) (w 0x20442d894080d7 0x3c574808b026e 0x10840b482d5119a 0x1ce5e5848f050a)))) (q (q (q (w 0x1cc3dc815500d5 0x1b8425a835d1796 0x1840158833107a 0x18600980170336) (w 0x902008c0130021 0x10bc167829306e2 0xc7c05d8cd31c16 0x3bc33a869d175a)) (q (w 0x11ec75989fc80d7 0x2a0c041801f17b2 0x55c4fd80bf020e 0x2f440778fab060a) (w 0x6433a806b0a3e 0x4ac02980fa803f 0xa5c45881b680a7 0xbb413b803f00a6))) (q (q (w 0x16cc18b87dd028e 0x2b40ce81c5196a 0x66c00c8bad1072 0x20e2029c013096a) (w 0x210400a87071136 0x5625a801f00a6 0x18400a801f1079 0xd404a4015802e)) (q (w 0x7e00c830502ae 0x1d240288153009d 0x16ac00885bd10b6 0x139c00c8833091e) (w 0xc5c19183251dc2 0x15ec66185e71482 0x20ca029c01f0032 0x7c02980618aa2))))))))) (q (q (q (q (q (q (q (q (w 0x158a029c01f0056 0x2eb43d3883909d6 0x1ae00f801900a6 0x704005803b0f71) (w 0x17841d78a2b044e 0x5141e68277068e 0x154c27580ad00b2 0x18540cd80190d6e)) (q (w 0x17a46a9400b8026 0x2b3c2718589086a 0xdbc45587611476 0x1ac005883901de) (w 0x147c00a8053003e 0x2e72005c019002e 0x9c4748ec5143a 0x53c0da81ad058e))) (q (q (w 0x2f7c03b8a9b020e 0x122c64b40158026 0x5e34e8b7f168a 0x371419c8007056d) (w 0x2f40a781ab058e 0x5c03b8a9b020e 0x155c00a857b17be 0x560098019088e)) (q (w 0x6400a86e501a1 0x2ab400c88fd02ae 0x560058a870016 0x1e743c687750181) (w 0x287447482c10bea 0x6b401380178d3a 0x53c16382c5036a 0x19d454d8107014e)))) (q (q (q (w 0x2cd200fc01300ee 0x223c6e9806f0422 0xd6a01dc077036a 0xb40468d5d0eee) (w 0x374c01d80931b2e 0x1dc33a81b5111e 0xaa016c0130d3a 0x7c0aa88390076)) (q (w 0x14e00c84470aae 0x15d200bc675002d 0x5c41980070042 0x6b416382c51b8a) (w 0x41c053814f0356 0x111c34885571536 0x154c2bd80770032 0x5e00980530b36))) (q (q (w 0x56441988bd1069 0x7a00bc053002e 0x7e0688889005a 0x21dc247801100c9) (w 0x344435801f0346 0x642238557002e 0x5e02786e28023 0xb1447482c1130a)) (q (w 0x2a6c083814f058e 0x231c50e84470106 0x4c33a80770d3a 0x640088159003f) (w 0x394028402d8aae 0x5b4247831709ce 0x20e441a8cc31482 0x16ac29c858280a3))))) (q (q (q (q (w 0x6d444785e702fa 0x142029c0130d22 0x155c00f8153005a 0x14c43380190022) (w 0x4400c86150392 0x109200fc00b002a 0x139c468856d0c2e 0x53c16388e90582)) (q (w 0x231c50e8a9b020e 0x4c33a80770d3a 0x187468c8232805b 0x2d0c25887dd1636) (w 0xda4089897103a2 0x23c33a848d01c6 0x1a6421e80770d3a 0x18643ee40518026))) (q (q (w 0xb1c3798a01097a 0x139c16088dd03ee 0x394073802100a2 0x8140168bf3020a) (w 0x1a442ab843d0d32 0x1a74463808f143a 0x6433a801100ee 0x127c00b40218026)) (q (w 0xb1447482c1141e 0x2a6c083814f058e 0x1dc34e88c70106 0x365a00bc0130cea) (w 0x185c30c82331a32 0x2c54212849905f2 0x23c47482c1141e 0x19d403b869d118e)))) (q (q (q (w 0x3f43ee402d8026 0x125c25e817d1ff2 0xb1c32c86f303aa 0x39c01683170646) (w 0x5c5f9810501ca 0x843df81a310c6 0x23c463801f0aa6 0x19d42ab869d143a)) (q (w 0x64348826f00ee 0x4c00580150022 0x34fa008c0150056 0x120200ac0ef145a) (w 0x71c005401f8b76 0x42010c0190022 0x264c06c402d8112 0x49409187151eaa))) (q (q (w 0x41c01680bf0196 0x2c03b824b1b9a 0x8400c801101de 0x2b7c0ac80628017) (w 0x1a4468480448023 0x11d43ee40198026 0x2182010c0130a42 0xeec005800100fe)) (q (w 0x1160058830805b 0x17aa016c02d0776 0x4c15e4051933e 0x16600980de80a7) (w 0x1a32031c01301c1 0x4c34940658026 0x1be009869080d7 0xc3a03fc013052d)))))) (q (q (q (q (q (w 0x4c47a40818026 0x22e00981108113 0x212046c0131285 0x4c3f840858026) (w 0x2560098b728127 0x3062052c0130229 0x4c21d40ad8026 0x2d600981a0815f)) (q (w 0x7e205cc01304ed 0x4c00440bb8026 0x30600985108013 0x512063c013023d) (w 0x4c0cd40d38026 0xf6009803c81ab 0x53a06cc0131c49 0x8d407d40138026))) (q (q (w 0x17fc07d40db826a 0x37e00580bb016a 0x23a417983030905 0x23ea070c9210582) (w 0x39bc00784cb01b6 0x173c1f287dd141a 0x2d42178c970b66 0x1bc18f88e90bca)) (q (w 0x2ec2a9867f0016 0x2d634c80b70d3a 0x199c65e82ed0031 0x215406a84b5194e) (w 0x443d831f0b9a 0x4c08140198016 0x376c16783df0ca2 0x640da8ac9122e)))) (q (q (q (w 0x21ec33c8557063e 0x2c01688550002 0x18ba00cc02d106a 0x114c32883bd047e) (w 0x2fec3ee812d1636 0x1a7433c80cf099e 0xa4c00984028177 0x36e16482cf0ca2)) (q (w 0x11a400c80bb10f1 0x443d88770aae 0x14dc005802d10aa 0x66005802d10aa) (w 0x4d436e83cb001d 0x3a7c06f80810d5e 0x218c2e680b70d32 0x2154037874b10f2))) (q (q (w 0x2062a9800b005a 0x20442a80b51069 0x21ec43b801910e6 0x14dc016800b0002) (w 0x66016800b10aa 0x26400d8417018d 0x12d406a87090052 0x6c234814a8037)) (q (w 0x129c01040298032 0xc7c016800b14d2 0x12d406a84690103 0x14c407b40998052) (w 0x26425a80d50016 0x320c07b40298052 0xa601483990016 0x4c39f82f31b15))))) (q (q (q (q (w 0x20c5ad80c31166 0x1dc5ef8109020e 0x34f414580528027 0x754199817d0592) (w 0x1dc005806f1402 0x27e093809e8133 0x10bc0da832101b5 0x23a464b83e50d3a)) (q (w 0x12d404040b5863e 0x6b404c40b781aa 0x11b407085530b36 0x2dc5568013016a) (w 0xee40598a330e96 0x4299831f013e 0xa400c800b0aae 0x35426780208027))) (q (q (w 0x6c41f8045096a 0x4c01580190026 0x1c401d401b88d2 0x8600580131062) (w 0x8441c8043107d 0x6c23480130056 0x2c00988308043 0x33c26780508053)) (q (w 0xa433a8077143a 0x4c015801b0042 0x1194419401b88d2 0x2c0008533013e) (w 0x4e00c80130036 0x4c00cc3991079 0x1e8c009846901a2 0x4e005801310ba)))) (q (q (q (w 0x3a2a00dc02d008d 0x10042f68f291416 0xb846d687911d12 0x47425d87110e2e) (w 0x114422783510252 0x263c4cf86ba8043 0xa622f80cf099e 0x194421983511815)) (q (w 0x133c5fd845303b6 0x11e0b981ee8087 0x1e1c38a8ef306ad 0xf7c46884f70efe) (w 0x191c32486a30b02 0x1bac56a891301d6 0x14633c85e71aee 0xb1c0678e5d08a1))) (q (q (w 0x191c32487c70b02 0x100402340718bce 0x31541a484cd17c6 0x37cc0388a07019e) (w 0x14419286790bce 0x2c01685571062 0x11e23480130732 0x1d2477088b30085)) (q (w 0x179c6f985ab0b7a 0x11c0228cc3064a 0x20e2021c0130732 0x249a021c0430732) (w 0x6ac1c7800f009a 0x163c2c8836906f6 0x1a6423485e50bda 0x39a46f98e44808b))))))) (q (q (q (q (q (q (w 0xc7c79b80450402 0x3ec03f8094808b 0x1ee40b48501018a 0xb45158045107e) (w 0x6a41a385b31a7a 0xf341b18031003a 0x2c03780d50ae2 0x13ac06980130036)) (q (w 0xb22018c0430aa6 0x132c25c8d9d1a3e 0x2c04087dd1062 0xa2c0d580130d3a) (w 0x7f410780af05d2 0xf3401886b70bc2 0x34f42b880d30b66 0x10c2a9869909d6))) (q (q (w 0x1854005806f01aa 0xc623486e10026 0x11601880910025 0x11e132825f0e91) (w 0x82026c0e7050d 0x2a6c4cf81050262 0x1dc283804d019e 0x1a6401885570cf2)) (q (w 0x10c022800b1062 0x293200dc0130036 0x179421286170c32 0x231c47482c1141e) (w 0x2142010c6750d3a 0x1d7c3b4861d0192 0xb1c3a48a0103aa 0x12f40828a7303b6)))) (q (q (q (w 0x8419186f317e6 0x5c04788c7143a 0x11a4016855700ee 0xc400d86750d3a) (w 0x10c34c85530af6 0xfb401440178026 0x1dc50e869d011e 0x5c03b80210646)) (q (w 0xb402185530d32 0x4c00d803108d2 0x5c1cc8832802f 0x6c06b84648037) (w 0x5e00b802d0016 0x5c07b82e50025 0x2c00088410016 0x1a4084400b802e))) (q (q (w 0x2a643a68ae104ea 0x34ec3a2871b01d6 0xce457e821305e2 0x402009c31f1202) (w 0x50419680cb01ba 0x5e0ac8141017e 0x6e02c8063007d 0x5e1cc80171069)) (q (w 0x1dc417c810d05c1 0x37f40278a990e92 0x17cc6028f9f02aa 0x2aa46fd854f0076) (w 0x28744b38677036a 0x153c575837300ee 0x1c7c53e82248043 0x2074023811d167e))))) (q (q (q (q (w 0xe6c3b8876f03ee 0x133425d899f17c6 0xb6017883e8053 0x2eaa018c089034d) (w 0x1274441403b8ce2 0x397c1d240438016 0x3bc18f8e691c16 0x11e0748ac0808b)) (q (w 0x4240098cd11bbd 0x4e06781570092 0x2b5441680b110ae 0x219400b8837063e) (w 0x2c441800b1102 0x12423480428093 0x12600588371982 0x26a01ec34f0079))) (q (q (w 0x20c4247883f0a0e 0x5545ae404d802e 0x190c7fa87990f72 0x29fc50984b1099a) (w 0x141c1a7883f019e 0xe6400b804d0016 0xc8c2cf404d8092 0x138400b851f141e)) (q (w 0x1462a783d90d3a 0x1cc21084d90a7d 0x1b840a981550f72 0x12f458d4059802e) (w 0x16401a80510e92 0x1842a783a107b2 0x14633b80171062 0x8402cc0611061)))) (q (q (q (w 0x1241cc801700a2 0x312c0244021809a 0x4a010c04d0042 0x21b422e885315aa) (w 0x4e18f8021002e 0x20cc18f87f51979 0x4e01088330026 0x6c04984d3177d)) (q (w 0x141c071811704fa 0x2c247843d00d6 0x4e00980188043 0x15fc03a850b17d9) (w 0xc7c6bb82cf1c1a 0x4a026c46901de 0x4c0268049008a 0xf64567820a808b))) (q (q (w 0x194432686e7059a 0x316423b83250646 0x4c07780491c1a 0x170426883c2809b) (w 0x5a4051877100fa 0x1ee40028421050a 0x37f403683890716 0x81c0268bf1175a)) (q (w 0x3bc804801500ba 0x5c0228b75005a 0x116024801308d2 0x1263a5802d1061) (w 0x29947ec80470e39 0x55c5bf8f7b154e 0x4a023c0450026 0x4a023c0470092)))))) (q (q (q (q (q (w 0x4e0228047038e 0xc6005803100a5 0x2a2009c0130031 0x2c41b40198016) (w 0x1bac1ef8040808b 0x179c00b851f1226 0x55401a40418026 0x1d043a7874904e6)) (q (w 0x240c06c8104808f 0x11c31183870716 0x1cbc48a86770bce 0x15942a78f230e36) (w 0xb1c1cc80450026 0x37cc3a487830082 0x24542b2854f1e46 0x179c1cc8045142a))) (q (q (w 0x25c5f140418026 0x19342af85b9069a 0x33c25d84cd1c26 0x19dc02c895514fe) (w 0x147c1cc80450026 0x106020800b002e 0xe640228013153a 0x33c0148a7e808f)) (q (w 0x11428f86770082 0x94400980170732 0x11c02c895500ee 0xe6400b8041008a) (w 0x378441f40178016 0xa600b84690732 0x1dc4103806d0009 0x4024025801f002a)))) (q (q (q (w 0x5c00980f901de 0x71c01440058052 0x1e2002c017000a 0x1400580cd061a) (w 0x1400580cd17a2 0x2c44280030086 0xf8c63c4013800a 0x11240278fd90fa6)) (q (w 0x19dc2a7816516ae 0x3e34707853e802b 0x38546b480bd1fc2 0x5401984db0fc2) (w 0x5600580050006 0x8c00785130149 0xddc381808d0242 0x30a43938a78802f))) (q (q (w 0x11c40b28b2b0ef6 0x5c06886770a9e 0x64002801510de 0x56002807b002a) (w 0x36e40b281c30291 0xdbc5e88bb9155e 0x14009801510ea 0x5401e80f6802b)) (q (w 0x32fa00ac0050026 0x55c4fd803507c6 0x54009854f0cfa 0x18dc2ff808a8027) (w 0xfc7f089350172 0x15c4fe40158016 0x2b4007864f092e 0x2fbc00a801d06be))))) (q (q (q (q (w 0xa140118b43068e 0x1834068850b1726 0xcb401a87330e7a 0x20c3e6805b0036) (w 0x840198165004a 0x1a6407b8007087a 0x19dc009888d10de 0x2c0028065110a)) (q (w 0x1401e8884800f 0x19c019400f8016 0x19dc009888d0042 0x2c002886f110a) (w 0x1407b80071132 0x2b3402f4007801e 0x2a0c19480bf1272 0x3eac4fd80830e4a))) (q (q (w 0x22640778157060a 0x1c3a580f7005e 0x1e0058005110a 0x34436806710c5) (w 0xd430680d1002e 0x334013867702ae 0x1c00180010026 0x11da006c00b000a)) (q (w 0x7fc2738d61070a 0x2204007c0ef0a16 0xe24056887d013a 0xb34327865118b2) (w 0x81c55d8d7f0e66 0x41c5418329017e 0x4c07781571a66 0x4006802f14d6)))) (q (q (q (w 0x2104003c00b000e 0x101c09e400d800a 0x3c71c8adf1072 0x20cc41e8837005a) (w 0x14003800d0006 0x132406040138016 0x2f3430f823b1272 0x20cc41b802d0b6a)) (q (w 0x3dc009840d000e 0x14005800d0006 0x226c00788388027 0x20d441e8707000e) (w 0x1c00680031066 0xd4c0de400f8026 0x2a3443a836f180a 0x19dc2a782911772))) (q (q (w 0x193c12b40158b6a 0x19dc5c083e902ce 0x4ba00bc0050b6a 0xd2c56c40198802) (w 0x5c1a987bb0032 0x19dc2da80ef002a 0x1c4198837005a 0x34001801301ee)) (q (w 0x1e0058005001e 0x3400384470001 0xbc0088898800f 0x2c0038005010a) (w 0xc2006c00510f6 0x1c005806b0076 0x21424d8c90801f 0x1dc0838109014e)))))))) (q (q (q (w 0xca008c00b000e 0x24258801101de 0x41c05e800f003a 0x124c55681570212) (w 0x1c00280770006 0x2b744194009801a 0x292400340038006 0x24001800c801f)) (q (w 0x21a001c00501ee 0x31dc37e8667062e 0x1a004c5fb0d2a 0x50c050400d8072) (w 0x123c01b805509b2 0x2102008c70713c6 0x22009c005001a 0x1c1c007850d01de))) (q (q (w 0x4c07b80111066 0xe002800d0006 0x1c03b8a3901a1 0xc41e8003000a) (w 0xaa004c0ab0007 0x1407b8009005a 0x14004802a801b 0x2c0048836800b)) (q (w 0x37340cc81068013 0x16d4003807701de 0xc00680050012 0x40094003888e) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h33 h36 h44 h52 h53 h60 h64 h79 h91 h96 h100 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4017,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1064 85),(R u36 Z2017 36),Z2840⟩,⟨⟨Z285,Z4144,Z285,Z285⟩,Z1221,Z2206,(R u57 Z2953 57)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R u14 Z1514 14),(R u79 Z2412 79),Z3263⟩,⟨Z896,(R Z1813 u100 100),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3754⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4041,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1103 85),Z2057,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z404,Z1305,(R u37 Z2290 37),(R u57 Z3112 57)⟩,⟨(R u14 Z682 14),Z1562,Z2437,Z3328⟩,⟨Z929,(R u101 Z1891 101),Z2686,Z3822⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4078 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1142 21),(R u121 Z2100 121),(R u57 Z2916 57)⟩,⟨(R u12 Z462 12),Z1340,Z2341,(R (R Z3180 u64 64) u190 190)⟩,⟨(R u79 Z755 79),(R u101 (R u65 Z1698 65) 101),Z2482,Z3517⟩,⟨Z972,(R u37 Z1915 37),Z2770,Z3909⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4123,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1191,Z2166,(R u121 Z2936 121)⟩,⟨Z505,(R Z1470 u157 157),(R Z2377 u78 78),Z3211⟩,⟨(R u12 Z794 12),Z1758,(R (R Z2563 u52 52) u178 178),Z3641⟩,⟨Z1026,(R u37 Z1970 37),Z2803,Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4024,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),(R u36 Z2023 36),Z2850⟩,⟨⟨(R u79 Z334 79),Z4150,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1230 u96 96),Z2220,(R u121 Z2977 121)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1518,Z2416,Z3304⟩,⟨Z901,(R u36 Z1822 36),Z2626,Z3765⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4046,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1107 85),(R Z2062 u100 100),Z2888⟩,⟨(R u1 Z411 1),(R (R Z1312 u28 28) u154 154),(R u101 Z2307 101),(R Z3129 u53 53)⟩,⟨(R u14 Z687 14),(R u79 Z1595 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3446⟩,⟨Z933,(R u101 Z1896 101),(R (R Z2699 u100 100) u124 124),Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4088,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1156 85),Z2124,(R u57 Z2924 57)⟩,⟨Z469,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u14 Z2345 14),Z3188⟩,⟨(R u79 Z767 79),(R u36 Z1723 36),Z2486,Z3524⟩,⟨Z989,(R u101 Z1934 101),(R Z2777 u53 53),Z3914⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4128,(R u12 Z152 12),(R u12 Z152 12)⟩,Z1197,Z2170,(R u121 Z2940 121)⟩,⟨(R u12 Z516 12),(R u85 Z1490 85),Z2383,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z812 79),Z1765,Z2577,Z3649⟩,⟨Z1033,(R Z1983 u167 167),Z2812,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1077 21),(R u36 Z2030 36),Z2856⟩,⟨⟨Z353,Z4159,Z353,Z353⟩,(R u57 Z1245 57),(R (R (R Z2273 u76 76) u100 100) u124 124),(R u121 Z2981 121)⟩,⟨(R u79 Z656 79),Z1544,(R u79 Z2421 79),Z3317⟩,⟨Z908,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2642,Z3810⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4068 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1112 85),(R u57 Z2070 57),Z2903⟩,⟨(R u65 Z434 65),Z1319,Z2329,(R u121 Z3143 121)⟩,⟨(R (R u14 Z692 14) u142 142),Z1609,Z2469,Z3491⟩,⟨Z943,Z1905,(R u101 (R u85 Z2746 85) 101),Z3872⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4102,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1167 85),(R (R Z2141 u44 44) u170 170),(R u57 Z2928 57)⟩,⟨(R u12 Z473 12),(R (R (R (R Z1443 u76 76) u91 91) u96 96) u124 124),(R u14 Z2349 14),Z3200⟩,⟨(R u79 Z776 79),(R u36 Z1727 36),(R (R Z2511 u33 33) u53 53),Z3547⟩,⟨Z1001,(R u101 Z1939 101),Z2792,Z3982⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4133,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1202,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨(R u27 Z528 27),(R u14 Z1503 14),Z2390,Z3239⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1774 36),Z2589,Z3665⟩,⟨Z1040,(R u101 Z1995 101),Z2823,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4035 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1083 21),Z2046,Z2863⟩,⟨⟨Z400,Z4167,Z400,Z400⟩,(R u121 Z1271 121),(R u37 Z2278 37),(R u121 Z3039 121)⟩,⟨(R u14 Z672 14),(R u27 Z1554 27),(R u79 Z2427 79),Z3322⟩,⟨Z923,(R u37 Z1875 37),Z2646,Z3817⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4072 u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1131 21),(R u57 Z2083 57),Z2909⟩,⟨(R u65 Z449 65),Z1336,Z2335,Z3168⟩,⟨(R (R u14 Z697 14) u142 142),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2476,Z3500⟩,⟨(R u27 Z954 27),(R u37 Z1909 37),Z2766,(R Z3903 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4117,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1180,Z2158,(R u121 Z2932 121)⟩,⟨(R u14 Z477 14),(R u21 Z1452 21),Z2366,Z3207⟩,⟨(R u14 (R u12 Z790 12) 14),Z1732,Z2547,Z3613⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1959 37),Z2796,(R Z3988 u96 96)⟩⟩,⟨⟨⟨Z173,Z4139,Z173,Z173⟩,Z1214,Z2201,(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u12 Z566 12),(R u14 Z1510 14),(R Z2406 u15 15),Z3259⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1791 u33 33),Z2593,Z3689⟩,⟨(R u21 Z1050 21),(R u101 Z2000 101),(R Z2832 u53 53),Z4013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4019 u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1065 85),(R u36 Z2018 36),Z2841⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4146,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1224,Z2217,(R u57 Z2954 57)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1515,Z2413,Z3292⟩,⟨Z897,(R Z1814 u100 100),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3755⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4042,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1104 85),(R Z2058 u100 100),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z405,(R (R Z1309 u28 28) u154 154),(R u37 Z2291 37),(R u57 Z3117 57)⟩,⟨(R u14 Z683 14),(R u27 Z1566 27),Z2439,Z3375⟩,⟨Z930,(R u101 Z1892 101),(R (R Z2694 u100 100) u124 124),Z3823⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4082,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1143 21),(R u121 Z2102 121),(R u57 Z2917 57)⟩,⟨(R u12 Z463 12),(R u27 Z1352 27),(R u14 Z2342 14),(R (R Z3181 u64 64) u190 190)⟩,⟨(R u79 Z756 79),(R u101 (R u65 Z1703 65) 101),Z2483,Z3519⟩,⟨Z981,(R Z1931 u166 166),Z2771,Z3910⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4124,(R u12 Z149 12),(R u12 Z149 12)⟩,Z1193,Z2167,(R u121 Z2937 121)⟩,⟨(R (R Z506 u76 76) u78 78),(R u85 Z1475 85),(R Z2379 u78 78),Z3225⟩,⟨(R u12 Z795 12),(R Z1760 u100 100),(R (R Z2564 u52 52) u178 178),Z3642⟩,⟨Z1028,(R u37 Z1971 37),Z2804,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4025,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1073 85),Z2025,Z2851⟩,⟨⟨(R u79 Z335 79),Z4152,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1235,Z2221,(R u121 Z2978 121)⟩,⟨Z618,(R u14 Z1519 14),(R u79 Z2417 79),(R (R Z3313 u96 96) u124 124)⟩,⟨Z903,(R u36 Z1825 36),Z2632,Z3767⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4048,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),(R Z2063 u100 100),Z2890⟩,⟨(R u1 Z415 1),(R (R Z1314 u28 28) u154 154),(R u101 Z2310 101),(R u121 Z3132 121)⟩,⟨(R u14 Z688 14),(R u79 Z1599 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3447⟩,⟨Z936,(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101),Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4090,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1157 85),Z2135,(R u57 Z2925 57)⟩,⟨(R u14 (R u12 Z470 12) 14),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2346,Z3197⟩,⟨(R u79 Z772 79),(R u36 Z1724 36),Z2487,Z3525⟩,⟨Z990,(R u101 Z1936 101),(R Z2778 u53 53),Z3916⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4129,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1199,Z2181,(R u121 Z2941 121)⟩,⟨(R u27 (R u12 Z520 12) 27),(R u85 Z1493 85),Z2385,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z830,(R u36 Z1770 36),Z2583,Z3651⟩,⟨Z1036,(R u101 Z1985 101),Z2813,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1078 21),Z2031,Z2858⟩,⟨⟨Z373,Z4161,Z373,Z373⟩,(R u57 (R u27 Z1248 27) 57),(R (R (R Z2274 u76 76) u100 100) u124 124),(R u121 Z2982 121)⟩,⟨(R u79 Z657 79),(R (R Z1547 u78 78) u96 96),(R u79 Z2424 79),Z3318⟩,⟨Z920,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2643,Z3811⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4069 u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1128,(R u57 Z2074 57),Z2906⟩,⟨(R u65 Z437 65),Z1325,Z2330,(R u121 Z3144 121)⟩,⟨(R (R u14 Z693 14) u142 142),Z1614,Z2472,Z3495⟩,⟨(R u27 Z944 27),(R u37 Z1906 37),Z2753,Z3899⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4114,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1168 85),(R (R Z2143 u44 44) u170 170),(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨(R u12 Z474 12),(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124),Z2356,Z3204⟩,⟨Z777,(R u36 Z1728 36),(R u121 Z2516 121),Z3551⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1940 101),Z2793,Z3983⟩⟩,⟨⟨⟨(R u36 (R u12 Z159 12) 36),Z4134,(R u36 (R u12 Z159 12) 36),(R u36 (R u12 Z159 12) 36)⟩,Z1203,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2945 121)⟩,⟨(R u27 Z532 27),Z1504,Z2394,Z3241⟩,⟨(R u21 (R u1 Z849 1) 21),(R u36 Z1775 36),Z2590,Z3666⟩,⟨Z1041,(R u101 Z1996 101),Z2824,Z4008⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4037,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1085 21),Z2047,Z2869⟩,⟨Z401,(R u121 Z1280 121),(R u37 Z2281 37),Z3105⟩,⟨(R u14 Z674 14),Z1557,(R u79 Z2428 79),Z3323⟩,⟨Z924,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2674,Z3818⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4074 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1133 21),(R Z2086 u33 33),Z2910⟩,⟨Z455,Z1337,(R u14 Z2336 14),Z3176⟩,⟨(R u79 Z751 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2478,Z3501⟩,⟨(R u27 Z956 27),(R u37 Z1910 37),Z2767,Z3905⟩⟩,⟨⟨⟨Z139,Z4119,Z139,Z139⟩,Z1182,Z2161,(R u121 Z2933 121)⟩,⟨(R u14 Z478 14),(R u21 Z1456 21),Z2367,Z3208⟩,⟨(R u14 Z791 14),(R Z1737 u33 33),Z2551,Z3632⟩,⟨Z1018,(R u37 Z1960 37),Z2797,Z3992⟩⟩,⟨⟨⟨Z179,Z4140,Z179,Z179⟩,Z1215,Z2202,(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u12 Z567 12),Z1511,(R Z2408 u15 15),Z3260⟩,⟨(R u85 (R u65 Z875 65) 85),Z1808,Z2594,Z3694⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2009,Z2837,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4021,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),Z2019,Z2842⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4147,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1227,Z2218,(R u57 Z2955 57)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u14 Z1516 14),Z2414,Z3293⟩,⟨Z898,(R Z1815 u100 100),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3756⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4043,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1105 85),(R Z2059 u100 100),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z406,(R (R Z1310 u28 28) u154 154),(R Z2299 u173 173),(R u57 Z3118 57)⟩,⟨(R u14 Z684 14),(R u27 Z1571 27),Z2444,Z3380⟩,⟨Z931,(R u101 Z1894 101),(R (R Z2697 u100 100) u124 124),Z3824⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4084,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1144 21),(R u121 Z2106 121),(R u57 Z2918 57)⟩,⟨(R u14 Z465 14),(R u27 Z1355 27),Z2343,(R (R Z3182 u64 64) u190 190)⟩,⟨(R u79 Z758 79),(R u101 (R u65 Z1704 65) 101),Z2484,Z3521⟩,⟨(R Z983 u91 91),(R u101 Z1932 101),(R Z2774 u53 53),Z3911⟩⟩,⟨⟨⟨(R u36 (R u12 Z150 12) 36),Z4125,(R u36 (R u12 Z150 12) 36),(R u36 (R u12 Z150 12) 36)⟩,Z1195,Z2168,(R u121 Z2938 121)⟩,⟨Z512,(R u85 Z1481 85),(R Z2380 u78 78),Z3227⟩,⟨(R u12 Z796 12),(R Z1761 u100 100),(R (R Z2565 u52 52) u178 178),Z3644⟩,⟨Z1030,(R u37 Z1972 37),Z2806,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4026,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z2028 36),Z2852⟩,⟨⟨(R u79 Z346 79),Z4153,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u57 (R u27 Z1239 27) 57),Z2222,(R u121 Z2979 121)⟩,⟨(R u14 Z628 14),(R u14 Z1520 14),(R u79 Z2418 79),(R (R Z3315 u96 96) u124 124)⟩,⟨Z904,(R u36 Z1831 36),Z2639,Z3773⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4049,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1110 85),Z2064,Z2901⟩,⟨(R u1 Z421 1),Z1315,(R u101 Z2316 101),(R u121 Z3137 121)⟩,⟨(R u14 Z689 14),(R (R Z1601 u91 91) u96 96),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3449⟩,⟨(R u27 Z941 27),(R u101 Z1901 101),(R u101 (R u85 Z2742 85) 101),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4096,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1159 85),(R (R Z2138 u44 44) u170 170),(R u57 Z2926 57)⟩,⟨(R u14 (R u12 Z471 12) 14),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u14 Z2347 14),Z3198⟩,⟨(R u79 Z773 79),(R u36 Z1725 36),Z2488,Z3545⟩,⟨Z992,(R u101 Z1937 101),Z2790,Z3917⟩⟩,⟨⟨⟨(R u36 (R u12 Z156 12) 36),Z4131,(R u36 (R u12 Z156 12) 36),(R u36 (R u12 Z156 12) 36)⟩,Z1200,Z2183,(R u121 Z2942 121)⟩,⟨(R u12 Z521 12),Z1500,Z2387,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1771 36),Z2586,Z3661⟩,⟨Z1037,(R u101 Z1986 101),Z2814,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4032,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),Z2035,Z2859⟩,⟨⟨(R Z375 u136 136),Z4163,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u57 (R u27 Z1251 27) 57),(R (R (R Z2275 u76 76) u100 100) u124 124),(R u121 Z3036 121)⟩,⟨(R u79 Z660 79),(R (R Z1550 u78 78) u96 96),Z2425,Z3319⟩,⟨Z921,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2644,Z3813⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4070 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1129,(R u57 Z2076 57),Z2907⟩,⟨(R u65 Z440 65),Z1331,Z2332,(R u121 Z3150 121)⟩,⟨(R (R u14 Z695 14) u142 142),Z1620,Z2473,Z3496⟩,⟨(R u27 Z945 27),(R u37 Z1907 37),Z2764,Z3900⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4115,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1170 85),Z2152,(R u121 Z2930 121)⟩,⟨(R u12 Z475 12),Z1447,Z2358,Z3205⟩,⟨(R u14 (R u12 Z788 12) 14),Z1729,Z2537,Z3609⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1941 101),Z2794,Z3984⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4136,(R u36 Z160 36),(R u36 Z160 36)⟩,Z1205,(R (R (R Z2194 u44 44) u59 59) u171 171),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R u79 Z551 79),(R u14 Z1506 14),Z2399,Z3242⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,Z2591,Z3668⟩,⟨(R u21 Z1046 21),(R u101 Z1997 101),(R Z2829 u53 53),Z4009⟩⟩⟩,⟨⟨⟨⟨Z35,Z4039,Z35,Z35⟩,(R u21 Z1086 21),Z2051,Z2875⟩,⟨Z402,(R Z1282 u91 91),(R u37 Z2284 37),(R u57 Z3106 57)⟩,⟨(R u14 Z675 14),(R u27 Z1558 27),Z2429,Z3325⟩,⟨Z925,(R u101 Z1889 101),Z2677,Z3820⟩⟩,⟨⟨⟨Z88,(R Z4075 u96 96),Z88,Z88⟩,(R u21 Z1140 21),(R u121 Z2093 121),Z2911⟩,⟨Z459,Z1338,(R u14 Z2339 14),Z3178⟩,⟨(R u79 Z752 79),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2480,Z3505⟩,⟨Z959,(R u37 Z1911 37),Z2768,Z3907⟩⟩,⟨⟨⟨Z141,Z4120,Z141,Z141⟩,Z1187,Z2164,(R u121 Z2934 121)⟩,⟨Z479,(R u21 Z1461 21),Z2369,Z3209⟩,⟨(R u14 Z792 14),Z1755,Z2560,Z3635⟩,⟨Z1020,(R u37 Z1961 37),Z2798,Z3995⟩⟩,⟨⟨⟨Z247,Z4141,Z247,Z247⟩,Z1218,Z2204,(R u57 Z2951 57)⟩,⟨(R u12 Z570 12),(R u14 Z1512 14),Z2409,Z3261⟩,⟨Z883,Z1809,Z2610,Z3703⟩,⟨(R u85 Z1060 85),Z2011,Z2838,Z4015⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4023,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,(R u85 Z1068 85),(R u36 Z2022 36),Z2849⟩,⟨⟨(R u79 Z331 79),Z4149,(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1229 u96 96),Z2219,(R u57 Z2956 57)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R u14 Z1517 14),(R u79 Z2415 79),Z3298⟩,⟨Z899,(R u36 Z1819 36),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3757⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4045,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1106 85),(R Z2060 u100 100),Z2887⟩,⟨(R u1 Z408 1),(R (R Z1311 u28 28) u154 154),(R u101 Z2304 101),(R u57 Z3124 57)⟩,⟨(R u14 Z685 14),(R Z1577 u15 15),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3384⟩,⟨Z932,(R u101 Z1895 101),(R (R Z2698 u100 100) u124 124),Z3825⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4086,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1154 u151 151),Z2117,(R u57 Z2923 57)⟩,⟨(R u14 Z466 14),(R u27 Z1358 27),(R u14 Z2344 14),(R (R Z3184 u64 64) u190 190)⟩,⟨(R u79 Z759 79),Z1712,Z2485,Z3522⟩,⟨(R Z988 u91 91),(R u101 Z1933 101),(R Z2776 u53 53),Z3913⟩⟩,⟨⟨⟨(R u36 Z151 36),Z4126,(R u36 Z151 36),(R u36 Z151 36)⟩,Z1196,Z2169,(R u121 Z2939 121)⟩,⟨(R u27 (R u12 Z515 12) 27),(R u85 Z1487 85),Z2382,Z3231⟩,⟨Z797,(R Z1762 u100 100),(R (R Z2567 u52 52) u178 178),Z3645⟩,⟨Z1031,(R u37 Z1974 37),Z2811,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4027,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R u36 Z2029 36),Z2855⟩,⟨⟨(R Z349 u69 69),Z4155,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1242 57),Z2250,(R u121 Z2980 121)⟩,⟨(R (R Z644 u5 5) u15 15),Z1533,Z2420,(R (R Z3316 u96 96) u124 124)⟩,⟨Z906,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2641,Z3774⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4066 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1111 85),(R u57 Z2067 57),Z2902⟩,⟨(R Z429 u137 137),Z1317,Z2325,(R u121 Z3138 121)⟩,⟨(R u14 Z690 14),Z1608,Z2462,Z3488⟩,⟨Z942,(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2745 85) 101),Z3870⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4100,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1166 85),(R (R Z2140 u44 44) u170 170),(R u57 Z2927 57)⟩,⟨(R u14 (R u12 Z472 12) 14),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u14 Z2348 14),Z3199⟩,⟨(R u79 Z775 79),(R u36 Z1726 36),(R u57 Z2490 57),Z3546⟩,⟨Z995,(R u101 Z1938 101),Z2791,Z3981⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4132,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1201,Z2188,(R u121 Z2943 121)⟩,⟨(R u27 (R u12 Z522 12) 27),Z1501,Z2388,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1773 36),Z2588,Z3663⟩,⟨Z1038,(R u101 Z1987 101),Z2815,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4033,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1081 21),Z2045,Z2862⟩,⟨⟨(R Z379 u136 136),Z4164,(R Z379 u136 136),(R Z379 u136 136)⟩,(R u121 Z1268 121),Z2276,(R u121 Z3037 121)⟩,⟨(R (R Z669 u69 69) u78 78),Z1553,(R u79 Z2426 79),Z3321⟩,⟨Z922,(R u37 Z1873 37),Z2645,Z3816⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4071 u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1130 21),(R u57 Z2080 57),Z2908⟩,⟨(R u65 Z446 65),Z1335,(R u14 Z2333 14),Z3158⟩,⟨(R (R u14 Z696 14) u142 142),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2475,Z3498⟩,⟨Z946,(R u37 Z1908 37),Z2765,Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4116,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1171 85),Z2154,(R u121 Z2931 121)⟩,⟨(R u14 Z476 14),(R u21 Z1449 21),Z2361,Z3206⟩,⟨(R u14 (R u12 Z789 12) 14),Z1730,Z2541,Z3610⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1958,Z2795,(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R u36 (R u12 Z161 12) 36),Z4137,(R u36 (R u12 Z161 12) 36),(R u36 (R u12 Z161 12) 36)⟩,Z1206,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R u79 Z556 79),Z1507,(R Z2404 u15 15),Z3258⟩,⟨(R u85 (R u65 Z868 65) 85),Z1785,Z2592,Z3670⟩,⟨(R u21 Z1049 21),(R u101 Z1998 101),(R Z2830 u53 53),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4040,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1102 u150 150),Z2052,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z403,Z1288,(R u37 Z2287 37),(R u57 Z3111 57)⟩,⟨(R u14 Z677 14),(R u27 Z1560 27),Z2435,Z3327⟩,⟨Z927,(R u101 Z1890 101),Z2680,Z3821⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4077 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1141 21),(R u121 Z2096 121),(R u57 Z2915 57)⟩,⟨(R u14 (R u12 Z460 12) 14),Z1339,Z2340,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u79 Z753 79),(R u101 (R u65 Z1692 65) 101),Z2481,Z3506⟩,⟨Z969,(R u37 Z1913 37),Z2769,Z3908⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4122,(R u12 Z146 12),(R u12 Z146 12)⟩,Z1189,Z2165,(R u121 Z2935 121)⟩,⟨Z495,(R u21 Z1462 21),Z2372,Z3210⟩,⟨(R u14 Z793 14),Z1756,(R (R Z2562 u52 52) u178 178),Z3639⟩,⟨Z1022,(R u37 Z1969 37),Z2802,Z3996⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4143,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1220,Z2205,(R u57 Z2952 57)⟩,⟨(R u12 Z576 12),Z1513,Z2411,Z3262⟩,⟨Z894,Z1811,Z2613,Z3752⟩,⟨(R u85 Z1061 85),(R u36 Z2016 36),Z2839,Z4016⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
