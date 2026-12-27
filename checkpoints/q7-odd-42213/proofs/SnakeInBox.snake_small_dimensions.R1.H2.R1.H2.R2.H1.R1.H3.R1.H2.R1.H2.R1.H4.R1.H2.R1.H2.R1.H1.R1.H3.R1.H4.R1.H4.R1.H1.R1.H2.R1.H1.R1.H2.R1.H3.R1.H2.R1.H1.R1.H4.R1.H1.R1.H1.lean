import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885778496) (lf 57349) (lf 57349)) (lf 12684992677) (lf 15906513101) (lf 140203773452463)) (node (node (lf 13490266249) (lf 17047576702) (lf 13490266249) (lf 13490266249)) (lf 522446697188851732) (lf 522468140014665748) (lf 8523849851)) (node (lf 4093861909) (lf 17114341567) (lf 69825498701911) (lf 3309861)) (node (lf 56628003282983) (lf 56630687899719) (lf 1908841) (lf 139647641436176))) (node (node (node (lf 4630585349) (lf 1925187) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 7449862223) (lf 958563)) (node (lf 1187857) (lf 4228358203) (lf 135254830145746) (lf 563017031416119388)) (node (lf 279240770828025870) (lf 141300197744817) (lf 53332690051153) (lf 3244351)) (node (lf 468400752277372964) (lf 118211393151111) (lf 57731139051561) (lf 786467))) (node (node (node (lf 1105927) (lf 14227865684) (lf 1105927) (lf 1105927)) (lf 3288703017) (lf 6510223439) (lf 2023603)) (node (lf 12013707411) (lf 8389107771) (lf 14967070875) (lf 572024230805094462)) (node (lf 303139) (lf 811075) (lf 59930162274341) (lf 3178833)) (node (lf 8560081976655523119240) (lf 128106595147913) (lf 876643) (lf 13087604776))) (node (node (node (lf 40134926016521) (lf 876640) (lf 40134926016521) (lf 40134926016521)) (lf 3959857203) (lf 5704933395) (lf 7852564533)) (node (lf 14295408773) (lf 139101174472877) (lf 8389402717) (lf 17249042624)) (node (lf 88255274378863047984037892) (lf 117111747322053) (lf 4353927054535982596166) (lf 3342715)) (node (lf 1532067) (lf 1695939) (lf 139104127590605) (lf 117659824472116)))) (node (node (node (node (lf 1106053) (lf 13422362691) (lf 1106053) (lf 1106053)) (lf 15906349229) (lf 13758931085) (lf 7449976937)) (node (lf 95117487743109) (lf 103366241173668) (lf 117112082825364) (lf 8523833403)) (node (lf 6241624097) (lf 1144019871287689390) (lf 8523620447) (lf 3227943)) (node (lf 11745435815) (lf 56630151012359) (lf 57731273498665) (lf 12080930868))) (node (node (node (lf 4630814725) (lf 17046683715) (lf 4630814725) (lf 4630814725)) (lf 11745419407) (lf 14966989007) (lf 974931)) (node (lf 6493974569610265067656) (lf 8254906427) (lf 1794139) (lf 4612235521360850026556)) (node (lf 532513) (lf 141300197728417) (lf 436900847076114464) (lf 3293509)) (node (lf 468400752277356552) (lf 8486466157489704943750) (lf 7047028777) (lf 15435874339))) (node (node (node (lf 2617434119) (lf 15772319828) (lf 2617434119) (lf 2617434119)) (lf 4362477585) (lf 6510223433) (lf 1859795)) (node (lf 1220629) (lf 4362575917) (lf 1810525) (lf 141304358887647)) (node (lf 1351843) (lf 1859779) (lf 4280131071041755185188) (lf 3309923)) (node (lf 385069) (lf 1044945627757707400) (lf 1925347) (lf 11275075624))) (node (node (node (lf 11342520455) (lf 126459138850916) (lf 11342520455) (lf 11342520455)) (lf 12550840499) (lf 14698586323) (lf 974951)) (node (lf 5838659591) (lf 1564735) (lf 8389369933) (lf 3227907)) (node (lf 125905692598437) (lf 117111478853765) (lf 4353927053985891008550) (lf 105562780467216)) (node (lf 3288703013) (lf 1925339) (lf 1067481769849749676) (lf 12080472116)))) (node (node (node (node (lf 1204359) (lf 14362001475) (lf 1204359) (lf 1204359)) (lf 3288719399) (lf 8707854109071898083468) (lf 7315726385)) (node (lf 112161729912964) (lf 103366241058964) (lf 531476438915366982) (lf 16980599003)) (node (lf 414364153214615564) (lf 35738289143840) (lf 69825364418639) (lf 3195179)) (node (lf 15503532199) (lf 98531217821735768159698950) (lf 7047274569) (lf 1335363))) (node (node (node (lf 13221568645) (lf 13422559304) (lf 13221568645) (lf 13221568645)) (lf 16040452239) (lf 16040714439) (lf 1007667)) (node (lf 7674638256168252850312) (lf 12819325083) (lf 6376087635) (lf 139104127525053)) (node (lf 6510092321) (lf 1153027620231151776) (lf 6913040483) (lf 3293511)) (node (lf 97318121824393) (lf 44535120453641) (lf 128108474212521) (lf 1925283))) (node (node (node (lf 13355786375) (lf 125358687682646) (lf 13355786375) (lf 13355786375)) (lf 106114751783057) (lf 101553310987325458780586000) (lf 1024117)) (node (lf 3556941829) (lf 68723570810925) (lf 68725718605909) (lf 9445881521099734106302)) (node (lf 1351717) (lf 55531042054213) (lf 1062977070778040484) (lf 3342701)) (node (lf 10994736881380318609442) (lf 745549) (lf 7315693645) (lf 15771959336))) (node (node (node (lf 92918464454789) (lf 139653278580836) (lf 92918464454789) (lf 92918464454789)) (lf 12550824083) (lf 14698569875) (lf 7986798679)) (node (lf 1310868) (lf 69823350956079) (lf 138553297944788) (lf 3326211)) (node (lf 99517413499013) (lf 125908377182341) (lf 128108608413863) (lf 116557896908816)) (node (lf 3020201997) (lf 6241787981) (lf 7449927759) (lf 12885450816)))) (node (node (node (node (lf 1597587) (lf 15301640259) (lf 1597587) (lf 1597587)) (lf 3154436111) (lf 7449747535) (lf 495455339618631728)) (node (lf 113809185431687) (lf 16510238886) (lf 531476438915268630) (lf 2072701)) (node (lf 6375858209) (lf 106115691421873) (lf 140202699612375) (lf 3178801)) (node (lf 15503515783) (lf 127008023060679) (lf 7047258185) (lf 14227767331))) (node (node (node (lf 11074183301) (lf 15772221512) (lf 11074183301) (lf 11074183301)) (lf 3288719401) (lf 16040714383) (lf 4501537042519412064306)) (node (lf 3422724115) (lf 4362575931) (lf 16846135515) (lf 1139548160517701820)) (node (lf 53330676293649) (lf 1597507) (lf 1876069) (lf 3244363)) (node (lf 128104447385737) (lf 468418346611163144) (lf 128108407095464) (lf 17046986878))) (node (node (node (lf 891803995215036551) (lf 138552827412566) (lf 891803995215036551) (lf 891803995215036551)) (lf 106114751733905) (lf 114912791199888) (lf 8389566565)) (node (lf 12147925139) (lf 139101174472891) (lf 68725987057749) (lf 9408965512754617893054)) (node (lf 55528894308389) (lf 55531042021381) (lf 1892455) (lf 3187075)) (node (lf 1925293) (lf 1695949) (lf 7315497005) (lf 12080144436))) (node (node (node (lf 110512261111941) (lf 139653412798566) (lf 110512261111941) (lf 110512261111941)) (lf 33538661720085) (lf 51132995510293) (lf 16577781975)) (node (lf 221203) (lf 11732696719620923932718) (lf 53332690034775) (lf 3326217)) (node (lf 6641602578041397330052) (lf 1630279) (lf 8781695141208057757862) (lf 126453501706256)) (node (lf 11879686309) (lf 5167947789) (lf 69826438291535) (lf 117660629778496))))) (node (node (node (node (node (lf 155653) (lf 15772155968) (lf 155653) (lf 155653)) (lf 11611185293) (lf 14027432077) (lf 140203773255855)) (node (node (lf 7379454313395251101828) (lf 139654889193596) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4279914870218672078868) (lf 121510330785989) (lf 8389615707)) (node (lf 6241345557) (lf 140200686117039) (lf 6510338135) (lf 3326245)) (node (lf 56627600613383) (lf 47833655336967) (lf 7047274597) (lf 11274616867))) (node (node (node (lf 4630618117) (lf 1925315) (lf 4630618117) (lf 4630618117)) (lf 12819243183) (lf 7449731087) (lf 958547)) (node (lf 26939175854089) (lf 4094124083) (lf 135254360342726) (lf 563017031416119356)) (node (lf 423372451980984334) (lf 141300197744801) (lf 53332622934096) (lf 3350935)) (node (lf 3837138962656239321096) (lf 127008023044231) (lf 860233) (lf 1335392))) (node (node (node (lf 1543577607) (lf 125358553464916) (lf 1543577607) (lf 1543577607)) (lf 4362477613) (lf 53331750395977) (lf 2056419)) (node (lf 14161191059) (lf 35738221977645) (lf 14698569883) (lf 572024230804963390)) (node (lf 319523) (lf 1614019) (lf 4280131071041755430980) (lf 3318163)) (node (lf 1044928033423917192) (lf 1044949476249747652) (lf 1007723) (lf 109962437656616))) (node (node (node (lf 9740205138888510980100) (lf 1925216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3557187603) (lf 6107619411) (lf 7852433461)) (node (lf 14295670933) (lf 139100905971885) (lf 68725718556749) (lf 3162371)) (node (lf 88255274414894044026257412) (lf 125907840344261) (lf 4353927054535982596134) (lf 10939924496)) (node (lf 1925307) (lf 1794255) (lf 139104127590573) (lf 12080382004)))) (node (node (node (node (lf 1204357) (lf 13423370312) (lf 1204357) (lf 1204357)) (lf 15906218125) (lf 15906611405) (lf 7449976913)) (node (lf 112711552868493) (lf 103366241173652) (lf 990909030104334484) (lf 8255135803)) (node (lf 6241296397) (lf 1581121) (lf 69825364451415) (lf 3309863)) (node (lf 96218610196615) (lf 56630687883271) (lf 860263) (lf 12885426211))) (node (node (node (lf 9463472261) (lf 17047249022) (lf 9463472261) (lf 9463472261)) (lf 16040452263) (lf 16040730831) (lf 974899)) (node (lf 7674566190327676371080) (lf 3959840795) (lf 6376104027) (lf 563013732344234044)) (node (lf 794657) (lf 141300197630113) (lf 53332622835744) (lf 3342661)) (node (lf 97318121824421) (lf 1646665) (lf 128108608659657) (lf 15436374118))) (node (node (node (lf 4764917767) (lf 138552693194836) (lf 4764917767) (lf 4764917767)) (lf 91880723694654925561987088) (lf 53331750363153) (lf 1859763)) (node (lf 3556941843) (lf 68723839311917) (lf 53332555817045) (lf 141304358756543)) (node (lf 1368227) (lf 1613893) (lf 128108474179749) (lf 3342691)) (node (lf 483373) (lf 1044949476249747592) (lf 2056427) (lf 125355600674856))) (node (node (node (lf 13490004103) (lf 15301697636) (lf 13490004103) (lf 13490004103)) (lf 12148170899) (lf 14295916691) (lf 974935)) (node (lf 10805747849) (lf 4362592315) (lf 139103053766869) (lf 3252619)) (node (lf 99517145063557) (lf 125907571875973) (lf 131407277777095) (lf 9664225296)) (node (lf 4094042157) (lf 1053962173398220994) (lf 1135037413930401964) (lf 15772057652)))) (node (node (node (node (lf 1335431) (lf 14362894422) (lf 1335431) (lf 1335431)) (lf 4228259887) (lf 1695823) (lf 7315529777)) (node (lf 3154255887) (lf 12752142502) (lf 423386199232135190) (lf 16980598971)) (node (lf 4228128795) (lf 292768064666468384) (lf 6376054863) (lf 3244331)) (node (lf 127004935774343) (lf 118211393167559) (lf 7047274537) (lf 1597603))) (node (node (node (lf 10000375941) (lf 125357748158536) (lf 10000375941) (lf 10000375941)) (lf 1450033) (lf 13893165199) (lf 811091)) (node (lf 7674638256168252833928) (lf 9224227824150620029082) (lf 8255168603) (lf 1153060609606910172)) (node (lf 4362346513) (lf 9445602264933595480224) (lf 106993846205060452603936802) (lf 3342663)) (node (lf 128104984289447) (lf 44535120437257) (lf 128108541542600) (lf 16912449571))) (node (node (node (lf 11208351879) (lf 126458199326806) (lf 11208351879) (lf 11208351879)) (lf 106114751766697) (lf 114912858284177) (lf 958565)) (node (lf 5704425477) (lf 8389107765) (lf 6241869909) (lf 9445881521099733975230)) (node (lf 29140078370853) (lf 46734143692805) (lf 1044961022799544484) (lf 3211631)) (node (lf 1433773) (lf 745551) (lf 7315693613) (lf 138549740404776))) (node (node (node (lf 110510650499205) (lf 15435915366) (lf 110510650499205) (lf 110510650499205)) (lf 1482805) (lf 8043744303020015894674) (lf 17114783975)) (node (lf 1212552) (lf 8523358271) (lf 138553297944780) (lf 3350935)) (node (lf 125906229502117) (lf 7822338331541218279556) (lf 131407143297191) (lf 117657408552976)) (node (lf 7315234853) (lf 7315529805) (lf 7449927727) (lf 13087801408)))) (node (node (node (node (lf 873787397950718084) (lf 15302418532) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 6375989319) (lf 60480119504944)) (node (lf 113811198713999) (lf 16510337190) (lf 122609976631495) (lf 68727732019293)) (node (lf 1812127759) (lf 106115691421857) (lf 140202699579599) (lf 3326257)) (node (lf 8486285992611741450374) (lf 118210990497927) (lf 7047258153) (lf 14228414548))) (node (node (node (lf 13221666949) (lf 138551887888456) (lf 13221666949) (lf 13221666949)) (lf 4362477615) (lf 1712209) (lf 2056439)) (node (lf 3422740499) (lf 68723839311931) (lf 14832853147) (lf 1153060608667254972)) (node (lf 12953329809) (lf 565315) (lf 59930162520133) (lf 3260747)) (node (lf 128104984289417) (lf 468418346611146760) (lf 1925227) (lf 98967321215016))) (node (node (node (lf 1122313) (lf 139652339056726) (lf 1122313) (lf 1122313)) (lf 864788446912544936) (lf 1728595) (lf 8389566549)) (node (lf 14295408787) (lf 139100906021045) (lf 6510321749) (lf 141304359002305)) (node (lf 55528088969221) (lf 97926090784102505085681668) (lf 61029808365639) (lf 3219847)) (node (lf 1433763) (lf 1679555) (lf 68726792429645) (lf 13087703092))) (node (node (node (lf 11342585993) (lf 16912449643) (lf 11342585993) (lf 11342585993)) (lf 270245118056103956) (lf 522468140014780484) (lf 2023655)) (node (lf 483355) (lf 12953575611) (lf 69825498701915) (lf 3178789)) (node (lf 8412490009117514285188) (lf 47834058006599) (lf 9076843046387410583718) (lf 9664552976)) (node (lf 12685025453) (lf 7315628109) (lf 69826438291503) (lf 12885688384))))) (node (node (node (node (node (lf 155655) (lf 138551351017536) (lf 155655) (lf 155655)) (lf 15906218149) (lf 14832738501) (lf 1076488969238724782)) (node (lf 3020038157) (lf 522450545680875540) (lf 120960574963908) (lf 8389615675)) (node (lf 4093911061) (lf 17114325179) (lf 69825498701903) (lf 3162407)) (node (lf 10846892702916925472774) (lf 56629748359175) (lf 7047274597) (lf 11275624488))) (node (node (node (lf 2483200005) (lf 16912449603) (lf 2483200005) (lf 2483200005)) (lf 16040468655) (lf 4058707078566841466894) (lf 958515)) (node (lf 2951695242168969052172) (lf 8254890043) (lf 135254830145734) (lf 563017031415988284)) (node (lf 1318945) (lf 106115557105825) (lf 436900847076114464) (lf 3178821)) (node (lf 468396903785332744) (lf 7896134315035445444742) (lf 860201) (lf 15301640227))) (node (node (node (lf 2617319431) (lf 126458065109076) (lf 2617319431) (lf 2617319431)) (lf 4362477609) (lf 5436448841) (lf 2056403)) (node (lf 14161240211) (lf 4362575925) (lf 16846119067) (lf 572024230268092478)) (node (lf 417827) (lf 1630403) (lf 4280131071041755430948) (lf 3162467)) (node (lf 1044931881915957384) (lf 936859236700815496) (lf 1941739) (lf 116559507521576))) (node (node (node (lf 9731907719) (lf 16912449632) (lf 9731907719) (lf 9731907719)) (lf 11289668610479358230546) (lf 5839151123) (lf 2023543)) (node (lf 117110136283269) (lf 864795044787683500) (lf 6241820749) (lf 3187075)) (node (lf 99517413531813) (lf 112713432342661) (lf 4353900032388126785574) (lf 92368640737296)) (node (lf 1053944579064430754) (lf 1925327) (lf 130307497500845) (lf 125356405981236)))) (node (node (node (node (lf 1335429) (lf 14227767363) (lf 1335429) (lf 1335429)) (lf 8707709976289488437388) (lf 14832738445) (lf 7449976881)) (node (lf 94567664820356) (lf 99517749035156) (lf 120960574849172) (lf 114248139091603012690067514)) (node (lf 6241624085) (lf 292768064666468384) (lf 6376087639) (lf 3326247)) (node (lf 127005338443943) (lf 98530627489893313900199942) (lf 7047274569) (lf 12886237248))) (node (node (node (lf 10000343173) (lf 116561655005256) (lf 10000343173) (lf 10000343173)) (lf 12819226767) (lf 14027448463) (lf 1007715)) (node (lf 7674638247921714299016) (lf 12819341499) (lf 6241869907) (lf 141304224653533)) (node (lf 4362346513) (lf 869299194305052832) (lf 53332488618016) (lf 3211591)) (node (lf 92919941079177) (lf 44535120453701) (lf 128108608659625) (lf 1925155))) (node (node (node (lf 4765048839) (lf 139652204838996) (lf 4765048839) (lf 4765048839)) (lf 106114751783081) (lf 5436416017) (lf 1728691)) (node (lf 5704425491) (lf 8389140541) (lf 68725987057755) (lf 140203773386943)) (node (lf 1466531) (lf 46734412161093) (lf 130307497435301) (lf 3195245)) (node (lf 876591) (lf 1044949476249731208) (lf 1941613) (lf 126455112319016))) (node (node (node (lf 110512261111943) (lf 15772450916) (lf 110512261111943) (lf 110512261111943)) (lf 1532083) (lf 14698602707) (lf 8523800679)) (node (lf 10738630792) (lf 69823350956091) (lf 139103053717709) (lf 3260675)) (node (lf 125906229469349) (lf 125908377247941) (lf 131407277777063) (lf 13087408144)) (node (lf 7315267629) (lf 1679437) (lf 1957999) (lf 138550545711156)))) (node (node (node (node (lf 1597575) (lf 786499) (lf 1597575) (lf 1597575)) (lf 7449485359) (lf 5436465223) (lf 60480388137040)) (node (lf 3154239495) (lf 135252682358950) (lf 531476438915366934) (lf 17114816731)) (node (lf 4228128791) (lf 35738289045536) (lf 8523604055) (lf 3309867)) (node (lf 15503581351) (lf 127007486189767) (lf 57731273269289) (lf 13422362659))) (node (node (node (lf 11074117765) (lf 126457259802696) (lf 11074117765) (lf 11074117765)) (lf 35737416622121) (lf 16040845519) (lf 811059)) (node (lf 1204243) (lf 1548349) (lf 4501428942933745877018) (lf 1153060609606910140)) (node (lf 6509830161) (lf 1153027620231053472) (lf 15504023779) (lf 3162443)) (node (lf 128104447402121) (lf 468418346611163204) (lf 128108541542568) (lf 16912769148))) (node (node (node (lf 13355835527) (lf 14362173526) (lf 13355835527) (lf 13355835527)) (lf 97318390276241) (lf 114912724066449) (lf 958549)) (node (lf 5704687637) (lf 8389107757) (lf 8389369947) (lf 9445881521099197104318)) (node (lf 55528357437477) (lf 55530236715013) (lf 1062975421309026468) (lf 3285391)) (node (lf 1417379) (lf 876635) (lf 8389501005) (lf 139649252048936))) (node (node (node (lf 11342520453) (lf 15772467302) (lf 11342520453) (lf 11342520453)) (lf 33538661834789) (lf 1744981) (lf 17114783959)) (node (lf 1310856) (lf 8523341883) (lf 138553297895628) (lf 3178761)) (node (lf 125905692565637) (lf 8412634141899923931268) (lf 9076870068535266394310) (lf 9664462864)) (node (lf 7315365933) (lf 6241755205) (lf 8523735119) (lf 109964048269376)))) (node (node (node (node (lf 1089541) (lf 15435874371) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 7449731143) (lf 59380607877168)) (node (lf 113261375783055) (lf 135252682358950) (lf 1108007568553951430) (lf 68727732019261)) (node (lf 4228079639) (lf 141300197744829) (lf 122610177982670) (lf 3277107)) (node (lf 1384489) (lf 127007083520135) (lf 7047258185) (lf 14362001443))) (node (node (node (lf 13221798021) (lf 139651399532616) (lf 13221798021) (lf 13221798021)) (lf 35737416605737) (lf 53331750412361) (lf 2023651)) (node (lf 3025491222364862709779) (lf 4094124085) (lf 14967070931) (lf 2089087)) (node (lf 12886220944) (lf 581699) (lf 59930162520101) (lf 3293515)) (node (lf 792726454291169416) (lf 128106595147973) (lf 893035) (lf 105564391079976))) (node (node (node (lf 40134925950983) (lf 15301640288) (lf 40134925950983) (lf 40134925950983)) (lf 797232803100295312) (lf 5839167571) (lf 8389566517)) (node (lf 117110136283283) (lf 106115557138605) (lf 68725987057741) (lf 17249059068)) (node (lf 55528894341157) (lf 97926681079912863791333380) (lf 56631493189671) (lf 3277179)) (node (lf 1532079) (lf 1794253) (lf 68726792429613) (lf 109963242962996))) (node (node (node (lf 13490069641) (lf 16913358972) (lf 13490069641) (lf 13490069641)) (lf 522450545680990244) (lf 522468140014780436) (lf 2023639)) (node (lf 745499) (lf 140200686117051) (lf 6510338139) (lf 3195173)) (node (lf 8412526040113556504708) (lf 56630151028807) (lf 9076870068535266164902) (lf 15771762704)) (node (lf 11879686285) (lf 14027432133) (lf 110621361574202983892762670) (lf 125357211287616))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139650862661696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992653) (lf 15906480325) (lf 1144045712696787118)) (node (lf 3020005381) (lf 103915996881045) (lf 120960574963860) (lf 8523833435)) (node (lf 6241394709) (lf 17114325167) (lf 6510338127) (lf 3211559)) (node (lf 10847144907794593103878) (lf 56630687948871) (lf 57731273498697) (lf 12080021539))) (node (node (node (lf 4630683653) (lf 16913031292) (lf 4630683653) (lf 4630683653)) (lf 12819226791) (lf 14027448519) (lf 1007735)) (node (lf 114910844690577) (lf 4228341811) (lf 1108007568553951430) (lf 563017030879117372)) (node (lf 270353) (lf 141300197728433) (lf 53332622934048) (lf 3227973)) (node (lf 468400752277372936) (lf 8486430125394151096454) (lf 7047028777) (lf 15302156388))) (node (node (node (lf 4764803079) (lf 14227955796) (lf 4764803079) (lf 4764803079)) (lf 3288670225) (lf 6510223437) (lf 2056371)) (node (lf 945853788618653843) (lf 68723839311925) (lf 9224371956933029675162) (lf 572022031244836926)) (node (lf 811043) (lf 1728707) (lf 4280113054993776934948) (lf 3228003)) (node (lf 1044931881915941000) (lf 8560226109437932765320) (lf 1958123) (lf 117659019165736))) (node (node (node (lf 92918464454791) (lf 17046683744) (lf 92918464454791) (lf 92918464454791)) (lf 1482931) (lf 14430150867) (lf 1040503)) (node (lf 5838659603) (lf 1135012671898730668) (lf 8389369941) (lf 3195139)) (node (lf 95119098552453) (lf 125908377215173) (lf 4353927054535982366758) (lf 98965710602256)) (node (lf 1417261) (lf 1794243) (lf 139104127393965) (lf 126455917625396)))) (node (node (node (node (lf 1597573) (lf 14228676692) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 15906480269) (lf 7449747505)) (node (lf 112161729937549) (lf 846776247694688404) (lf 1761367) (lf 17114833147)) (node (lf 270233571573268492) (lf 35738289143856) (lf 8523604059) (lf 3162411)) (node (lf 11342766215) (lf 98531217785703672605851654) (lf 7047274537) (lf 1597475))) (node (node (node (lf 11074084997) (lf 117661166649416) (lf 11074084997) (lf 11074084997)) (lf 16040583343) (lf 14966972615) (lf 1007699)) (node (lf 7674638256168252850316) (lf 12685107355) (lf 8255152219) (lf 141304224522429)) (node (lf 6509830161) (lf 1153027620231151792) (lf 1859683) (lf 3227975)) (node (lf 128104447402149) (lf 40136939708425) (lf 128108608430249) (lf 1335403))) (node (node (node (lf 11208302727) (lf 14362083414) (lf 11208302727) (lf 11208302727)) (lf 97318524493969) (lf 6510223377) (lf 1126035161941164210)) (node (lf 46732801122323) (lf 4094074925) (lf 6510321755) (lf 9445881521099734106334)) (node (lf 1859747) (lf 55530505183301) (lf 1062977070778040516) (lf 3309933)) (node (lf 876603) (lf 647245) (lf 8389501029) (lf 11275165736))) (node (node (node (lf 9731907717) (lf 138553766936676) (lf 9731907717) (lf 9731907717)) (lf 1466515) (lf 14430134419) (lf 8523800663)) (node (lf 10738630792) (lf 4362592303) (lf 121510666338508) (lf 3293443)) (node (lf 125905424130181) (lf 125907840311429) (lf 135805324288167) (lf 109960827043856)) (node (lf 4094009381) (lf 5436448837) (lf 8523735143) (lf 139650057355316)))) (node (node (node (node (lf 1335443) (lf 1597536) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 6376005711) (lf 60480388137008)) (node (lf 96216999387271) (lf 16510337202) (lf 531472590289027094) (lf 17114816699)) (node (lf 6375612439) (lf 35738154827808) (lf 8523604047) (lf 3326251)) (node (lf 127005338427527) (lf 113812943986823) (lf 860261) (lf 13423108168))) (node (node (node (lf 13221601413) (lf 13422649416) (lf 13221601413) (lf 13221601413)) (lf 26941189333009) (lf 14966972559) (lf 679987)) (node (lf 1543675923) (lf 35738222026805) (lf 14967087323) (lf 1153060609606779068)) (node (lf 6510092321) (lf 1153027620096835744) (lf 8634112179769926238370) (lf 3195211)) (node (lf 97318121808009) (lf 468414498119122952) (lf 128108541313192) (lf 17046683683))) (node (node (node (lf 13356032135) (lf 15772336214) (lf 13356032135) (lf 13356032135)) (lf 106114751766673) (lf 114912791199944) (lf 958517)) (node (lf 46732801122309) (lf 106115557187765) (lf 53332555767885) (lf 9445881518900173848766)) (node (lf 29139809902597) (lf 55531042086981) (lf 1062977070777794724) (lf 3252619)) (node (lf 1532077) (lf 12175328519692063703106) (lf 8389500973) (lf 105565196386356))) (node (node (node (lf 13490004101) (lf 138553901154406) (lf 13490004101) (lf 13490004101)) (lf 33538661834773) (lf 51132995624981) (lf 2089207)) (node (lf 10738630792) (lf 8523341871) (lf 1826911) (lf 3211529)) (node (lf 125906229436549) (lf 8412670172895966150788) (lf 9076870068535266394278) (lf 125353990062096)) (node (lf 3984766962290204639244) (lf 7315497029) (lf 8523735087) (lf 116561118134336)))) (node (node (node (node (lf 1409359877) (lf 15436636262) (lf 1409359877) (lf 1409359877)) (lf 7449468943) (lf 5302181903) (lf 1007733)) (node (lf 113261375774854) (lf 1531963) (lf 122060220809414) (lf 68726792364093)) (node (lf 6375858199) (lf 106115691323553) (lf 139652943790286) (lf 3309875)) (node (lf 26940786663461) (lf 127008023109831) (lf 7047258153) (lf 14362632278))) (node (node (node (lf 7231862348606289805445) (lf 117661971955796) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26941055115281) (lf 5436465225) (lf 2023635)) (node (lf 10403094675) (lf 68723570860085) (lf 16846151899) (lf 572024230805094494)) (node (lf 1335331) (lf 680003) (lf 55531981545509) (lf 3342667)) (node (lf 1044931881915957412) (lf 110514274869385) (lf 909419) (lf 11274838056))) (node (node (node (lf 40134925950981) (lf 15435874400) (lf 40134925950981) (lf 40134925950981)) (lf 1466419) (lf 6107603027) (lf 7852564565)) (node (lf 12147925125) (lf 139101174472885) (lf 6510321741) (lf 17249059008)) (node (lf 55528894275589) (lf 97926681115943859833552900) (lf 61029808136231) (lf 3309947)) (node (lf 1925295) (lf 1925325) (lf 110016824868412175078228012) (lf 116560312827956))) (node (node (node (lf 110512261177481) (lf 17046683755) (lf 110512261177481) (lf 110512261177481)) (lf 522450545680990228) (lf 522464291522641940) (lf 2056315)) (node (lf 14631256219) (lf 12953575599) (lf 53332690001999) (lf 3227941)) (node (lf 1368103) (lf 43435608825863) (lf 9076870067985174806694) (lf 138548129792016)) (node (lf 15906250925) (lf 14832771277) (lf 140203773452495) (lf 126456722931776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1242346c5c30d19 0x13fc24848858702 0x190414d4887870e 0x99c14b42938526) (w 0x222634086c28537 0x11ea445c45d0929 0x792446c6a10c5e 0x1b0a17ec2fd0606)) (q (w 0xf1a447c6290c5e 0x18a424943c78b5e 0x146c24e44938932 0xe0424944998cea) (w 0x190432585769123 0x22562f786c09127 0xfac04880990159 0x18fc32286ce8133))) (q (q (w 0x18ac31b8494912f 0x226e34786b29133 0x128244ec45d08f9 0x1a04352489f8cea) (w 0x127c31f84a49143 0x3941b48488893f 0x228e31d86b2894b 0x1ada452c5310ac1)) (q (w 0x121a453c68f0db6 0x1d6c39b48a981c6 0x22b616f88a69157 0x162457c58b0c35) (w 0x18cc2a340598736 0x22ce2d8854e9163 0xe6433c81910af5 0x22de1cc84a2916b)))) (q (q (q (w 0x1afa45cc6810d7d 0x22f624888bb8c5e 0x136c240c6550901 0x23061b08484917f) (w 0x792461c68f0d69 0x5240b2816d10da 0x231e1cd849e918b 0x1b02464c58510b9)) (q (w 0x190414548cb8cce 0x233e12981e4919b 0x1ae2468c2e90629 0x9ea469c4c90b9a) (w 0x1f7213dc2850c4a 0x2132142c82d01c6 0x1b0a312c7ef01c6 0x19fc36148d58cce))) (q (q (w 0x1c543a1873c91af 0xa2a46cc1d107ae 0x22f246dc0dd04d6 0x6a211c41f0846) (w 0xba414b48bd8736 0x237e16f86b691bb 0x1c5e0e886f30e2d 0xa5a470c467090d)) (q (w 0x63c14948e38cee 0x239e22e847e91cb 0xb7c0b282fd065d 0x23ae137829691d3) (w 0x792476c6350a8d 0xff41e548ef8d26 0x7e40f248f18792 0x23d6137801a91e7))))) (q (q (q (q (w 0x22f2182c30503c9 0x193425148bd868a 0x23e6298854691ef 0x23ee0a4814b0385) (w 0x239a47ec5cd0d75 0x1a1c36148e78caa 0x18fc326829891ff 0x240e33b82989203)) (q (w 0x742482c63708fd 0x17bc36347158e2a 0x16bc0c981c4920f 0xe7447a82989213) (w 0x158247ac1910cf6 0x2436298890b8bde 0x243e1298165038d 0xa62488c88f0929))) (q (q (w 0x52c0a689138cfa 0x245e16986a4922b 0x246e32e891989c2 0x1aaa48ec15904f5) (w 0x1384352491f8b9e 0x12e625c864e9243 0x14a2491c07d01dd 0xd9c2a94925826a)) (q (w 0x24a631b827e924f 0x1d4e1eb88ab0ea5 0xc52455c1510341 0x24b6098892b85e6) (w 0x1ba2497c68f0d9d 0x1c38989318eae 0x154c10285ea9267 0xb8c0f249358a9e)))) (q (q (q (w 0x24c439c42db85b6 0x24d2498c3d7000e 0x1d5c39c493786e2 0x24ee31685449273) (w 0x24f633785010921 0x193a49fc5e10a9d 0xa2a4a0c2710d26 0x1bcc3784943856a)) (q (w 0x1bce13580c68de3 0x11ec4a2c6330a85 0x2526136864e928f 0x68246bc2e911ad) (w 0x25362cd894b82b2 0x1a824a7c26d03c9 0x1a4432749518d02 0x255606a847c92a7))) (q (q (w 0xa024abc66309b6 0x16842a3495982a2 0xd443fa495b82b2 0x91418a495d8ffa) (w 0x1a5e34b81e492bf 0x1a8a4b0c2c7062d 0x8cc18b49638bae 0x259e227852a92cb)) (q (w 0x1a4b4c35108f5 0x1a92374c6eb0dd2 0x18dc23e46eb8cb6 0xd443f2496b8502) (w 0xb1c375496d8fba 0x25be1fb86a08dd7 0xa5a4b8c2330629 0x25ce0a58195129e)))))) (q (q (q (q (q (w 0x7924bac2670511 0xba43604977831a 0x24ce49981d092f3 0x9fa4bdc17312e9) (w 0x1bac163897d8c62 0x11241da46eb8cb6 0x1c4e38981d092ff 0x1a824c0c2e90db1)) (q (w 0x150a4c1c47d0c5e 0x1ce41eb49858c5a 0x261e16b81e48e73 0x11ec4c4c62f0d49) (w 0xd442cc83b49317 0x25062378940931b 0xa2a4c7c2451299 0x113c3b749918402))) (q (q (w 0x178c2a849938892 0x265e31886c2932b 0x1a4ccc4d708f5 0x11f2371c6e50dc6) (w 0x136c29346e589b6 0x1a5e2e586969337 0x1b424cec4f70a4d 0xdc42a9499f8d1e)) (q (w 0x19642e786a09343 0x269627b84a09347 0x9fc4d3c6310d49 0x26ae224883c9353) (w 0x12324d6c25f052d 0x14043ea49af86e2 0x9bc32749b18f8e 0x6443de49b388d6)))) (q (q (q (w 0x198c26d889c936b 0x4ac29349b781aa 0x26ee23384a09373 0x26f62eb82d10d45) (w 0x261a4dfc08101ed 0x804173498785ba 0x270e2fb86be9383 0x185a4e2c34b0919)) (q (w 0x119c24449c78b9a 0x145417986c29393 0x273631a85449397 0x139c44e49cf8502) (w 0x27a4e8c65d01aa 0x12743f042298452 0x125c319856093a7 0x275e2f786be93ab))) (q (q (w 0x23624ecc4e708f9 0xc224edc0fb01fa 0x7924eec1d303ae 0x17bc30d49df8c02) (w 0x278e23784a293c3 0x22c423f49e58cfa 0x261a458c65f06a2 0x11fa4f3c2df10fa)) (q (w 0x14c42b149e98cbe 0x1a0427386a493d7 0x15c14c49ed8cb6 0x27c60a8829093df) (w 0x23624f9c4310c0d 0x15924fac5f90bf6 0x14d42bb49f78c66 0x27ee113819a93f3))))) (q (q (q (q (w 0x27f63268901052e 0xa6414b89ef13f5 0x17bc4f549fb8946 0x28062f7856293ff) (w 0x37c07b802f0519 0x281631685609407 0x1a8a4fdc91513f5 0xde42bf4a078b9e)) (q (w 0x3c2505c5ed1413 0x1232506c0f5005a 0xab44e04a0f8992 0xeea4e0c28d0516) (w 0xcd2508c061089a 0x191c1454a138442 0x11fc26480c90d6e 0x65414a4a1588f6))) (q (q (w 0x28661c08564942f 0x19444504a1b8a62 0xe044fb8496943b 0x28861bc8564943f) (w 0x2222511c34b0789 0x289e28a8a258cce 0x28a633b83010529 0x28ae016802f0521)) (q (w 0x1242516c5ed0ae9 0x11f24fbc38113ee 0x28be273845d0ca2 0x28c62d485931069) (w 0x28ce32886551095 0x241a51ac5ef1089 0xe0424b49078cce 0x23ce11188f2946f)))) (q (q (q (w 0x276251cc0510af5 0x19ac4454a3b8caa 0x28f607184889117 0xa2251fc5ef1171) (w 0x19cc2bd4a418c96 0x2916325828c9487 0x28f2523c6790afd 0x1bc40034a4988ce)) (q (w 0x292e03083ba8de3 0xa52526c44d0c39 0x289a509c2ff1426 0x66414c4a4f85d2) (w 0x294e1c0856694a3 0xc2252ac66f1395 0xc1c1824a57855a 0x29660ee82e6860b))) (q (q (w 0x1b4252dc1770519 0x8ac14a4a5d8bda 0x1a3c18386d114bf 0x89c14c4a618cee) (w 0x2782531c2670536 0x19ec50b49e1889a 0x299e33d829a94cb 0x295a534c3790921)) (q (w 0xf2a535c29b14c6 0x26441464a6d873a 0x29be17482929323 0x29ce3638a7182fe) (w 0x27c253ac5ef0c2d 0x17b436c49f1856a 0xb344504a7785d2 0x29ee182829a94f3))))))) (q (q (q (q (q (q (w 0xa2253ec5310ac9 0x1a044e54a7f82e6 0x29ac14549cb8cde 0x19dc53d4a6b84ce) (w 0x286e3388a1a94f7 0x2a0618086770535 0x29861338a6105b5 0xa34244836702f5)) (q (w 0x2a16123876e9507 0x792543c2470eed 0x28b2544c2e105b2 0x3544ec4a2d86f2) (w 0x8944cf49d98cc6 0xc42444a8b9512 0xf5c49c8726951b 0x1552547c35d1273))) (q (q (w 0x18ec36b4a918c86 0xd4443746d58daa 0x14c11446d79076 0xea61a283a88453) (w 0xe9a302c5c70c09 0xd2429b43a7868a 0xe961a283a48a6f 0xdda239c34708e5)) (q (w 0xd0c1b943778686 0xdd61a1837486e7 0x181a0cdc14b0335 0x17142f446078b8e) (w 0x17ae2e285ea8bd3 0x5e20bdc14902f5 0x5240be41798292 0x23ce0a488f282fb)))) (q (q (q (w 0x177a4f9c5c713e5 0x50c0c245df8b7a 0x61e0a18186830b 0xd7a132c14504c9) (w 0xcec1ae435f8676 0xe3619e838c86bb 0xe3a1c8c33d0721 0xcec1ad438f867a)) (q (w 0x17f62df85fc86b7 0x582299c5c10a65 0x5040b141618282 0x2426036890882c7) (w 0x221250dc5871435 0x19b444a4a938ce2 0x221e3388886912b 0x25ca4adc66112b5))) (q (q (w 0x18fc4fe49738cf6 0x23d61a288f493fb 0x26e2211c5110845 0x196c3504a9589c2) (w 0x2a2e1938a8a952f 0x23a24fac5bf13e9 0x16344f048e98292 0x26600a809893c3)) (q (w 0x1a51bc671146d 0x1b9c00346ef8dde 0x1e37680068dcf 0x742376c70f03a1) (w 0x1c7413241d18e22 0x99638f82648e1f 0xf5a388c73507ad 0x1cec1eb471d8e6e))))) (q (q (q (q (w 0x1cd639e83d68e3f 0x14ca1ebc73f07ad 0x1d2c29947378e8e 0x1cf63a485328e77) (w 0x1a32299c7450a65 0x1d84346473f8eba 0x1a363af868c8e8b 0x1bb2382c7590e09)) (q (w 0x1d6438846ed8eb2 0x14ce3ac85328e23 0x1d3237ec75b0df9 0x1d6c37347478eb6) (w 0x7463ad81d08dcf 0x1bfa38ec75b0e39 0x1d5c38446ff8eae 0x1c9e3ab87268e13))) (q (q (w 0x1cda397c7570e5d 0x1d5400347378eae 0x1c7e3aa871e800f 0x1cc2394c7430e51) (w 0x1d0c37747318e86 0x1cd63a187348ddf 0x1c32381c7230e05 0x1c8c37c470d8e46)) (q (w 0x1c6e391871a8df3 0x6a391c8230035 0xd1c00d43e187c2 0xd0e1a1801a868f) (w 0x6a3a1c78f0035 0xd1400d43398672 0xd261a4801a868b 0x6a1edc3db0035)))) (q (q (q (w 0x1f0400d43e787ce 0x1d2e40d801a8e93 0x6a3a6c80b0035 0x1fcc00d4755901e) (w 0x1d66413801a8eaf 0x6a3adc82b0035 0x207c00d475d9026 0x1d8640b801a8ebf)) (q (w 0x6a3c7c7db0035 0x641f5401b8eda 0x1db63c983ea8033 0xfaa007c00f07d5) (w 0x1ec43b64015802a 0x1c8e3d8872287d7 0x1d0a29bc14f0a6d 0x1e4419c4743827e))) (q (q (w 0xd260a783488673 0x1cf239dc1470e75 0x51c299473d828e 0x1cde0a387368a67) (w 0x1d2a3a4c7850e91 0x1e5c3a6474b8f4e 0x1d563cd87548e9b 0x1d623abc78d0ead)) (q (w 0x1ee43ad47598f6a 0x1d763cf875c8eb7 0x1d823afc7ab0ebd 0x1e243c747618f46) (w 0x6e3b1801a8edb 0x108a3b1c9730525 0x169c50844238cde 0x1e4e18c8a8a8f1f)))))) (q (q (q (q (q (w 0x2623e0c67d13f5 0x18d414040998012 0x1fce0ac89ce8fb7 0x1aac405c5cd0aa9) (w 0x12242648649101f 0x5642a44813891a 0x564476827c902f 0x98c13089329037)) (q (w 0x207e13d827f02ae 0xa344c8802f02f5 0x206e330881a9047 0x281a413c2c5062d) (w 0x1964503482b8cba 0x25ce33d857a91db 0x29cc4f549cf8322 0x82435b49fb8bde))) (q (q (w 0x5f2508c5e9140f 0x16bc48481c303f2 0xc144714a738326 0x2a6617983109517) (w 0x1d2254dc0d508fd 0x293254ec0db01c2 0x2a6254fc2490b9e 0x194c4214aa1858a)) (q (w 0xfdc46c4aa38caa 0x15142a385bd03da 0x1f741c087e6954b 0x11941c186e8954f) (w 0x1cd2554c4950926 0x1f9a555c5130a1a 0xd4441e4aad8bde 0x92418a4aaf90e2)))) (q (q (q (w 0x2ace0b5828c9563 0x165c3f24ab584ce 0x2ae62cb8870956f 0x2aee41e859d10e1) (w 0x2af62cb85a31065 0x210a55fc59710dd 0x63c1a34ac18b2e 0x28443594ac39202)) (q (w 0x1944329886e9423 0x194c32b87e4958b 0x12142038a10958f 0x29362d18a4c9593) (w 0x2b2e0ac866104f9 0x2a243c983030669 0x2b3617f83348f27 0xcc2567c34b0915))) (q (q (w 0x18c456547938f26 0xad418b482b9056 0x88c11680a895a3 0x2b4e01c8288845b) (w 0x1a8256ac72506b5 0x2b5e32c85450c5a 0x24c6230845f1261 0x14b256cc4490775)) (q (w 0x5442a34adb888e 0x11ec06486330522 0x17a256ec65f0902 0xa242058adf840a) (w 0x18ec32086b50d6e 0x2b8e27b84a695c3 0x23ba482c90504fd 0x23be35d86b703fe))))) (q (q (q (q (w 0x2b960c081831265 0x792573c68f0da5 0x149a574c25704a2 0xba41964aeb8a12) (w 0x2bbe27d88fe95db 0x2bc6220844707ad 0x128a579c5d10c29 0x234c30e4af58c8a)) (q (w 0x13f429348d38a5a 0x2be6122831695ef 0x2bee2de85bf0c2d 0x2bf60a181410341) (w 0x1d3e39a874f0bbd 0x2bda57fc45f08f9 0x13ec2934b018996 0x2c1633a8ae69607))) (q (q (w 0x1ada583c6690ac1 0x135c56d4b098d26 0x2c0e2678b0295b7 0xf12585c2c9062d) (w 0x102c35b4b0d872e 0x2c461c98498961f 0x1d5a460c4ed1181 0x2c4e00780150032)) (q (w 0x185258ac6db15cd 0xbd43614b178b9a 0x2c6e34485091633 0x2c762de85bf0c29) (w 0x5040a385450f49 0x2c8628486be963f 0x2094591c5cf0a85 0x2c9619d83411032)))) (q (q (q (w 0x16f42e186a310f5 0x173c26c8ad6964f 0x2cae283852a9653 0xc0436c4b2d95e2) (w 0x2cc633488a4965f 0x1a92599c5c30d41 0x2cde1608b358d0a 0x158a59cc6750db1)) (q (w 0x1b0259dc5f30302 0x11ea59ec213042a 0x1b1a59fc33f0676 0x230a5a0c213042a) (w 0x1bc43954b438db6 0x2d1619d802706b6 0x15125a3c2670515 0x16f45994b498b82))) (q (q (w 0x50c0a081a49667 0x2d360f586aa9697 0x2d3e2ed8357128d 0x1a8259ac2bb1669) (w 0x176c1f78b51930a 0x2d56025856496a7 0x85610a821113d5 0x194c5abc5310a89)) (q (w 0x106c210856096b3 0x2d7616f8b4696b7 0xd6a5aac04916a9 0x14c42a1435b87de) (w 0x2d8616f897496bf 0x2d8e14786470d6d 0x2d962e185bf0d7d 0x2356176868911a9)))))))) (q (q (q (q (q (q (q (w 0x15d25b3c3fb0a85 0xae40874b698732 0x29f63348a7c96d7 0x2db617482b50621) (w 0x141429584190d7d 0x2d262de8b4896df 0x2dc62ee81eb0d45 0xd0a4c2c9850d45)) (q (w 0xbac1884b73807a 0x24ec5b84b758576 0x543a545dd8bba 0x2d325b8c00f0032) (w 0x119c45b4b4d83da 0x2de633489ea96ef 0xa6a5bdc5091449 0x1ed44f34b7d8cfa))) (q (q (w 0xba436149e785be 0x2dce0a48b7296ff 0x1522589c8031625 0x17042a14b8182a2) (w 0x1a243604b838b7a 0x122420284f2970b 0x2e2600c8344970f 0x2e2e1f783f31119)) (q (w 0x149a499c2cb1265 0x1a0c3524b8d89b2 0x8d411e8714971f 0x3c00a875c9723) (w 0x2a0a5c9c8570032 0x129413580dd1322 0x19f41cd84a29507 0x1b1c31386c4972b)))) (q (q (q (w 0x1b1e1bc849e8d8b 0x121c244840506e9 0x2e6600580dd172f 0x149a5cdc5091105) (w 0x28842534b9d89c2 0x141427d87389443 0x2e8621886d8973f 0x2e8e2e586cf1101)) (q (w 0x2e960a681490511 0xa325d1c5c71745 0x2e7c35f4ba78c8e 0x2eae1d184a29753) (w 0x2eb656e82b51315 0x197c26c85cf128d 0xe4c1cd8b88975f 0x2ec606e83449713))) (q (q (w 0xc5a5d9c4670949 0xddc1e44bb58596 0x172429b48f191e2 0xf2c01883c28a6f) (w 0x2ee606e8488976f 0x1812569cad30515 0x2c144978bbb845e 0xd9422a83c4977b)) (q (w 0x11bc1a3407380e6 0x2efe215860686cb 0x10f41da841b0a55 0x2f0e10a83149783) (w 0x19641a785db0a85 0x2f1659f880c8bb7 0x14aa5e3c43d1655 0x1341c64b5b96b6))))) (q (q (q (q (w 0x70602d81c09793 0x2f2e20c84150ac1 0xbbc5e14b5b96b6 0xcec1da88089787) (w 0x19645d64bcd867a 0x2f3e0c48294975b 0x158a5e8c5190939 0x19fc31686d90bda)) (q (w 0x1a8a5e9c6690d4a 0x10c41d34bd5858e 0x140c2934bd78ad6 0x13d41ee84f097b3) (w 0x13d61b3817a89e3 0x2bc058802b0121 0x2be09b899a8057 0x24251fc66d147d))) (q (q (w 0x2c40fe8033081a 0x37c07b40ab8156 0x19dc4cf41fd80ee 0xc0433b879297b7) (w 0x2eb61a88bac8f27 0x2612528c67b14a1 0x19644c24bdd8b9e 0x28e60278a38930b)) (q (w 0x2f7e14c804f01e5 0x2f7633082c717b9 0x1e4a5f0c5970f95 0x1b6c4cf47938db6) (w 0x2f96224852a97c7 0x266a5f3c06f01ed 0x24042514be9824a 0x15ae2b5860497d7)))) (q (q (q (w 0xd1a5f6c44f0c39 0x113c2964bef80d6 0x2fce21783a697e3 0x2fd62f8837d0ac1) (w 0x2fde1798509120d 0x1f325fcc4f71335 0x266a5fdc7c30b22 0xca41484bfd8a12)) (q (w 0x2ffe018803d01ee 0xd7227ac36909e9 0x5ea600c6e30e4a 0x32444e4c039322) (w 0x4942934c058caa 0x30262f186b8980f 0x236253ac58b14e9 0x1b0c20e85f70d12))) (q (q (w 0x14aa605c4910d8a 0x4d45f24c0d8256 0x30462848be4981f 0x140c2914c138256) (w 0x305e2708522982b 0x148a60cc4db0a59 0x140c2954c1b8892 0x25a260fc131183b)) (q (w 0x16745d64c218cbe 0x308e3378888975b 0x128a52fc22f14bd 0x10d43024c2588ce) (w 0x30a62fa86be984f 0x1092615c1ff065d 0x108e2fa837b0846 0x2c8a212c66d13ad)))))) (q (q (q (q (q (w 0x119c24249d78cb2 0x30b61a885469647 0x11fa617c3670909 0xd442404c31928a) (w 0x14c42c185449867 0x133427c8526986b 0xb2c5a68316986f 0x232e34088ca9873)) (q (w 0x12c625584b108f9 0x2c9640c85971649 0x121a61dc2c71055 0x2dca61ec4850076) (w 0x2dce148828b04d6 0x4bc4b34c3f8916 0x194434c8b249883 0x311628189b89887))) (q (q (w 0x168c4bf4c4789c2 0x2f124bfc33b067a 0xd9c4044bc589b6 0xe542ba4c499032) (w 0x312e33985ff072b 0xa42626c59f0a8d 0xcf449e4c4f82da 0x19e45b44c51867e)) (q (w 0x64007833898a7 0x29e63288a7898ab 0x35462bc2c504fd 0x316e33c84a298b3) (w 0xd0419d81591899 0x8140bc4c4d8cae 0x204e1b3881298bb 0x205262fc5611039)))) (q (q (q (w 0x2040794c6192fe 0x20345e2881498c7 0x22de33c88b698cb 0x2072633c3670911) (w 0xb8435a4c6994fa 0x128a635c5e30d1e 0x3b2636c4a1085e 0x10142444c6f80f6)) (q (w 0x2e1c2434c71890e 0x31ce0988526970f 0x1b4a34ec69d0a85 0x153a5ddc6cf1776) (w 0x1a40e24c7586ce 0x1934357828a98ef 0x31e60718a3d091a 0x301a63dc4671181))) (q (q (w 0xe741e44c078992 0x14d40c98a4298fb 0x17bc4654a43873a 0x31fe1b3848c9197) (w 0x11bc0634c8181c6 0xf32641c0d904d6 0x5462a4c858102 0x82c2f54c559042)) (q (w 0x32262358c66990f 0xeda645c5350aa5 0xf12646c33b067a 0xb2c4b14c8f80ee) (w 0x324623684a092c7 0x186a649c0db0671 0xb1c13e4c95848a 0x326623788b6992f))))) (q (q (q (q (w 0x208a649c0e11925 0x5442ab4c9b8102 0x327e09b8826993b 0xf12650c1370621) (w 0x328e24f806b0852 0xce2652c06b07c1 0x2382653c06900ea 0xd9c59148e181c6)) (q (w 0x279465283c89647 0x20843c88b8918aa 0x22fe45f880c994b 0x9bc06380c901b6) (w 0x2e542608339102a 0xcec652846d0942 0x2a2c28f4ca58cfa 0x20843c887c102d2))) (q (q (w 0x19f425083dd07b2 0x155c19c826f08de 0xf24200839b0732 0x1f02652cca5079a) (w 0x32a6137846f116e 0x3294040806b0672 0x2ac609c8ab0994b 0x3cc06480e1117d)) (q (w 0xcec6528077102a 0x3296098852a917f 0x22fc630cc611011 0xa4c13688f2917f) (w 0x6440e181c50532 0x16442d4881d0f7e 0x2a544124cab9042 0x121427b84ed102a)))) (q (q (q (w 0x32b633e84670942 0x11fc657c0c901e5 0x32ce13782989963 0x20743df8191194e) (w 0x153a653c5910b52 0x3176324855318ba 0xcfc19e85030921 0x22fc4088cb58cd6)) (q (w 0xb1418848bf902a 0x32e633d881c996f 0x322265dc1910385 0x1ac07a4c8981b6) (w 0x323402d8cb0997b 0x323632a833b067e 0x128425b842f18a9 0x119c65684850946))) (q (q (w 0x32344064cad8cfa 0x323645f8581195a 0x5fc07983c117d5 0x195423f85650192) (w 0xd0419d833f067a 0x2074334867d0b02 0x38419c43c18b56 0x119c6448489172a)) (q (w 0x323440483c1101a 0xb141874339917e 0xba418087f1048a 0x5fc2f782931052) (w 0xd0419e85650ac2 0x3cc03589fc8783 0xf043ec80e3147a 0x160440e87bf0f22))))))) (q (q (q (q (q (q (w 0x16c419c88110cd6 0x319219cc8bf0b56 0xce41e0c80d0caa 0x4a418b433998c2) (w 0x32aa4fec245117f 0x14542484c65994e 0x242a646c33f067a 0x31a2653c341067a)) (q (w 0x2042634c17f0322 0x1212655ccb51392 0x324c02880f5180e 0x128425184f71956) (w 0x32d4408867d08ce 0x32ae1808292980f 0x2f1640686531789 0x167c40e81910f7d))) (q (q (w 0x301c5e24cad8b0a 0xce640a83391032 0xa325e2c1910531 0xec0794c0781c6) (w 0x1445f54cb18062 0x147a65ac67d009e 0xd9c6304cbf87ba 0x31a2621cc430672)) (q (w 0x19f44dd4c61867a 0x1dac2258bcc98d3 0x31923b5c13b102a 0x2f362c085911972) (w 0x1242550c1291541 0x31841494c658cd6 0xd9c40c8c4d0f7e 0x25fe19c897f1012)))) (q (q (q (w 0x17342f185431031 0x4c418882b50d72 0x1e444bf82e9060a 0x20541a0833b1042) (w 0x310c412868f0cae 0x17fc3358c5e92ff 0x227c36c88110bda 0x149c18884f705d2)) (q (w 0x120c62a8137058a 0x25fc26484ed09d6 0xd0419e86770d1e 0x310c41288150672) (w 0x120c55088288907 0x24f433e88108907 0x264453d882914d6 0x120c3ec826701c6))) (q (q (w 0x20843c8833d102a 0x2d72241c30b067e 0x13ac62a497f81c6 0x128c2438c71085e) (w 0x209433e84670942 0x1dac4044c559886 0x324c65a839b01ea 0x19f423384a318aa)) (q (w 0x1fc43338c8d1022 0x30ac461476b8906 0x9b41158a8903ca 0x2f8c36d82970526) (w 0x1dac41486770602 0x20843c884830fe2 0x15ea241cc43104a 0x20743df864b11ea))))) (q (q (q (q (w 0x32b42c2859f0532 0x20241b383691032 0x160419c8791179a 0x1614624476b8906) (w 0x1dac33d881d179a 0xa3219cc4830672 0xce41e0448384ce 0x5b406c828c8673)) (q (w 0x1dae04080f48783 0x202618a812501e9 0x61a40ccc9b01e5 0x4c418b481d8e12) (w 0x2f361018178904b 0x120a2b4c17f0ad1 0x37c3aa4c2b82da 0xe8c1b24c4381b2))) (q (q (w 0xd9633c849f0942 0xa22624c2250c0d 0x233a62ac16d04d2 0x19ec14a48cf849a) (w 0x3186339857498bf 0x32361fd84ab07ad 0x25225bbc67916ed 0xf40bc49498cf6)) (q (w 0x159410d81849927 0x14d44e74c9b8ac2 0x16362c68bf4995b 0x2fd606780d70de1) (w 0x2f6a65cc4d91315 0xab40f24bdb860a 0x330635b86b30412 0x330e01c802d0379)))) (q (q (q (w 0x2f4633a846d17a1 0x264248cc6811231 0x17942aa4cc581be 0x32b2664c36f198f) (w 0x7cc3554cad8b5a 0x8c421c86049997 0xb44665827c8463 0x333620a838e9997)) (q (w 0x2442667c50317c9 0x244628a866705e6 0x16143c18c2b0f49 0x37c52d4cd18b26) (w 0x335617f8bce99a7 0x51c0a186711431 0x1e942e78b1e9433 0x261c53f81e499af))) (q (q (w 0x335c14d8a6305f6 0x194413387ad027e 0x29fc53c878a94ff 0x14042124a7989c2) (w 0x19f433d879d0f52 0x29e62c0868114f2 0x1e82500ca010f51 0x3945594a7994f2)) (q (w 0x6bc182829494ff 0x1eb409f828d1322 0x38c559c67704ce 0x336e094831099b3) (w 0x264453d4cdd859a 0x99c3d6813f01c6 0x337e3cc8a790f6e 0x2bf2670c1371739)))))) (q (q (q (q (q (w 0x33962c08ce3848a 0x33943c185b119ad 0x1d0a66bc6510b02 0x339e14c80df031e) (w 0x33a61338c2b0782 0x5046748c2d0f49 0x19dc3288581028e 0x335c3ca8a790f6e)) (q (w 0x5046164cd799be 0x338c3c14c2d828e 0x1e2a66bc58119ae 0x29e43db8cd71502) (w 0x1e542d78a0094f3 0x51c0a18c2d19af 0x30b633386530b02 0x1e94616897f0f31))) (q (q (w 0x6bc51487b702da 0x99c53c87b316c2 0x199c6088cd6835f 0x1edc2c081470286) (w 0x6bc3c5813719b2 0x335e46888e2835f 0x19dc55980d919cd 0x16b45004ab384ce)) (q (w 0x1edc3338c2d0f4a 0x50c0d787991566 0x1e0a0d7c581028e 0x223a559c1af19ca) (w 0x1e745be82e90a12 0x32426d889d08fa 0x1954559878b16ba 0x2a62559ca790f66)))) (q (q (q (w 0x1e2c1458137056a 0x2acc3cc897f01c6 0x2ace53c87b304ce 0xa640b981990b69) (w 0xa2406c874314f6 0x1eb409f8ad30516 0x29ea616c67704ce 0x2acc3db8c2d05c6)) (q (w 0x29e43d987ad027e 0x2ad20d7c7a1035e 0x4a454c4a7981be 0x2c7a559c28b056a) (w 0x1ecc26486b90b9a 0x1e942c28a27113a 0x70c174828702da 0x19540c780690526))) (q (q (w 0x36406f87990e86 0x18ec0d780c901c6 0x19f43ce86770f6e 0x1e520d7c67b0f52) (w 0x1e741338a191032 0x19ec3d48cd10cfa 0x29aa0d7c1af1856 0x59453d81e505f6)) (q (w 0x298c3d6813f0906 0x1d0a09fc1af0536 0x4fc143c0d901be 0x99c0d78299031e) (w 0x6be1668310827f 0x1e0a3cac19513f1 0x1e9609f87998b4a 0x26e23d6c6551139))))) (q (q (q (q (w 0x14244dc47b389b6 0x1eda4fcc4db1033 0x51c2b18a810bde 0x286633481430f4a) (w 0x1ea450c82450f15 0x1e9457e82870332 0x99c14c813f0f06 0x50c0d2805b01e6)) (q (w 0x4fc3c187a50282 0x19ec50087b6827f 0x51c09f86650cee 0x125209fc7a50286) (w 0x32d407a41439176 0xa1e326828c828f 0x319a3c5c1731329 0xad435c47a588ce))) (q (q (w 0x187418b84c90b9a 0x92422781390a5a 0x1ede29a8b688f53 0x1b5245dc165037d) (w 0xdca500c5ed09ee 0x19142534a19880e 0x13842964afd8db2 0x2da602d81a4963f)) (q (w 0x3152541c46b1505 0x10c41d24c2d85ae 0x33664e78cd18aee 0x153a66fc4c917b1) (w 0x9b414a4ce38802 0x23f615a88fc99cb 0xcd24e2c0c91389 0x4145ec4ce78276)))) (q (q (q (w 0x51413e8281021a 0x4fc3c386570282 0x4c466747a18f42 0x1054317893c99d3) (w 0x19ec3ca4b6f96de 0x19dc1808be28f2b 0x10bc0c883a699d7 0x33be09d833699db)) (q (w 0x22d253ec58514f9 0xf41b948b58a6a 0x33ce2378ac299e3 0x33d607a83230525) (w 0x9bc2508ced0531 0x1d43a1846f13ca 0x19f40798cb50102 0xa0406487a10f3a))) (q (q (w 0x1e1c32b8141028a 0x13dc5f24743827e 0x1e663a187988f3b 0x3245a5805b01e5) (w 0x195c3a187830502 0x50409f8787028a 0xd0439e413f8f32 0x5161a087368283)) (q (w 0x14ca39bc3410e75 0x103c64343418682 0x1cee36d8c6a8a67 0x2de239ec0e31885) (w 0x19f461247438b0a 0x1e1e3368ca68f07 0x22d23ccc5bd1919 0x160c48647a18b5a))))))))) (q (q (q (q (q (q (q (q (w 0x205e3308816916b 0x2d62486c599153d 0x5c5414a9f8b0a 0x2d2e33e8bea9507) (w 0x23a248cc65d1231 0x2453948e98db6 0x2416331890494e7 0x1d3a4c5c65b1315)) (q (w 0x197c4a3474f8b7a 0x2d3e32d8b4e928f 0x2ef2311c6231311 0xec5ff4b598cea) (w 0x2b165628b2496f3 0x275a4eac67113a9 0x19843f949d78b2e 0x2c9632c8b528fe7))) (q (q (w 0x17725a9c65b1715 0x144421145dd83d2 0x50e33781428847 0x15f25c5c65117a5) (w 0xf022bcc5790c7a 0x19b445a43c184d6 0x22d62358b988afb 0x2d3a539c06d14e5)) (q (w 0xfc45924b4f89c6 0x2d4e2718b52964b 0x108a2eec6590bb9 0xec4784423887e) (w 0x167c4344b998792 0x5945b04bbd8b26 0x564330854697a7 0x28c45fd4beb8a62)))) (q (q (q (w 0x2fee2c28bea9463 0x1c4a5ffc65704fd 0x310e09f85bf0ba6 0x3002635c15f0501) (w 0x1a41a34c01827e 0x524326802f1046 0x32361c08560990f 0x21b45b84ca78a62)) (q (w 0x1a3c33b864e96e3 0x33de48a8a8a99db 0x70a310c6210fb5 0x14b23edc069031e) (w 0x3945d84cf98992 0x11ea67dc4871763 0x24ca4b7c4e312de 0x11f423d86a5004e))) (q (q (w 0x7a40b14933827e 0x33fe06f8be699fb 0x301a680c0d901e1 0x29fa601c0e31806) (w 0x4d42964a7f84ce 0x1384682c44b1a07 0x14ce299803e9a0f 0xf9c1a184f30915)) (q (w 0x4ac5f24d0987b6 0x1424281885a9a17 0x343e0958cce9a1b 0x5240718c871a11) (w 0x34466868526990f 0x23b2689c18b0379 0xf0445a493b9276 0x71463b8c869a2b))))) (q (q (q (q (w 0x31de0b682df14fe 0x321e19281b701ed 0x71463b80811169 0x22d60718c8702da) (w 0x1a44678d1303c9 0x9ac5c38d0907d2 0xb7c16b814d0c9a 0x38c148828d05ba)) (q (w 0x6b40794a7f94fe 0x2d1a0d6c0e314fe 0x6e40794c7781c6 0x29fc0d68c77116a) (w 0x171c4ef41ad81c6 0x22d6339857f0373 0x113c41c8ae90edd 0x6400d49df8892))) (q (q (w 0x29fe3be8015001e 0x321e108821b0c35 0x18a631786291851 0x1d3a614c1911451) (w 0x342630a861b03da 0x127a689c057093d 0x174c46c4d1780a2 0x4fc2a3854507ee)) (q (w 0x1a1c28586be9a33 0x3476399838e9a37 0x4fc285851111b1 0x14ac1f885269a3f) (w 0x276e09f89da9a43 0x207a4fac13f13e9 0x4fc572481f827e 0x2a9609f8aa495cb)))) (q (q (q (w 0x1a371c13f0dc5 0x4fc3734007827e 0x24c609f89308dcf 0x1ba2378c13f0de1) (w 0x4fc37746e9827e 0x1c5609f87148ddf 0x1c4a38bc13f0e2d 0x4fc3764713827e)) (q (w 0x74609f81d08ddb 0x2362554c13f1551 0x4fc5c848d9827e 0x2d1609f8b449723) (w 0x2fd2605c13f1815 0x12dc28e413f827e 0x348e21e88d897eb 0x7124cbc62b132d))) (q (q (w 0x3282692c069031e 0x12dc28f4d2785e6 0x1ede2d587b69a53 0x1252695c3850ac9) (w 0x11244174d2d81d2 0x6442d685769a5f 0x5643e34d318a6a 0x1ec0de4d3390a2)) (q (w 0x20ec225877e9a6b 0x1bd637186f49a6f 0x61269cc6ef0e01 0x1b1269dc7130e12) (w 0x112430d4d3d8a22 0x350603480f49a7f 0x6400780150ec1 0x1bc41eb4d4390c6)))))) (q (q (q (q (q (w 0x351e33e84a09a8b 0x5641404d4988de 0x71401781be9a97 0x353e32386b29a9b) (w 0x3546333866910f1 0x192c32085af0aed 0x25de0a589769aa7 0x1666898d1700b1)) (q (w 0x344e326863f052d 0x1bc57480890151 0x1afc20b86149aab 0x9e42a44d578bea) (w 0x195c1a8859d08fe 0x35661bd84908a93 0xb926adc6670a22 0x15ea6aec1d303ba))) (q (q (w 0x357e33c81930746 0x14b423e843d1261 0x1ce26b0c34d06a6 0x2bba6b1c4ff09f2) (w 0x6244a74d658cde 0x26a24a7c2931516 0x1b624d4c4e701aa 0x198c62c4d67860a)) (q (w 0x35a61a68d4498b3 0x31ca5e2c67b1789 0x3842464d6b89b2 0xb41e24d6d86d2) (w 0x15fa016c369091a 0x227442b4d6f8322 0x17242e385af18a6 0x5644b5489d8cae)))) (q (q (q (w 0x227632b889d0fa2 0x22026b8c7ad10ad 0x172c35a4d738602 0x33c42a84d758b8a) (w 0x17242e283df0a9e 0x13ec15f88d899e3 0x20842dd85f7143a 0x19cc5d144fb8842)) (q (w 0x148c27b84fb1102 0x13ee26c85d50bae 0x187427d86b510f9 0x172c11989df1a7e) (w 0xc842e281e30f62 0xf946a188390632 0x20e42d183e907be 0x277e33d8d3089f7))) (q (q (w 0x21f25d1c4d908f9 0x171426484d90d76 0x16ac6298d709aef 0x3546bb889d10da) (w 0xf7c2e38d4309f6 0xc842e483e907ca 0x16ac63a44fb8632 0x308a44ec5c90b8a)) (q (w 0xba418088811a1a 0x13dc4444d71891e 0x22046bcc66718d2 0x22026bdc2e90602) (w 0x215c1748301144e 0x35fe02883a49afb 0x35d443e8d7b1af9 0xc8418c84fb1092))))) (q (q (q (q (w 0x35ee2d1883889f7 0x35f62cb886d113a 0x3c26c0c64d1479 0x1fac18f8d8381c6) (w 0x27bc2bf4d8589f6 0x361e2e485c70332 0xa2c32780c30e45 0x30e2e485cb15a6)) (q (w 0x30a6c4c0c9145d 0x13ec3f583191b0e 0x1ce4397838e8187 0x215c6c4887c9b0f) (w 0x30c33c86b50516 0xc6419085c50b96 0x361442484fb0fd6 0x13ec13387ea8187))) (q (q (w 0x190456940c38186 0x38c6c4884889f7 0x36266ba887c9b0b 0x32d442b8515144a) (w 0xba4180888101ea 0x362e18c8321063e 0x363632b845d12a9 0x3d404089e11071)) (q (w 0x96453f83011102 0xfa41f283df0466 0x27860618875063e 0x215c35a8a2710f9) (w 0x9bc48088810f82 0xba42e285cb0602 0x362c39189e10336 0x30c18c832103be)))) (q (q (q (w 0x31d2061c31f141a 0x14b218cc5c90b8a 0xb7c35a4321824a 0x194432b887d0fd6) (w 0x148a4f0c5c50b96 0x16c07a4c758a12 0x362e3e8858f034e 0x362c6c7c17f0525)) (q (w 0x362e19580c30466 0x2c82363c6c70acd 0x2c8633485ef0d02 0x1b4436a86750a39) (w 0x171c2e58b211102 0x1aca6c8c3e907ca 0x172c6c8887d09de 0x36462e283e907be))) (q (q (w 0x172c6c9c6770da1 0x36444314d958b8e 0x16da6c8cd8b0186 0x17142a8855506ce) (w 0x1ba45d44d978b92 0x60c0658631088e 0x68413d827d0c36 0x1fac0bc801d1a86)) (q (w 0x7646ba82df056a 0x16ec1f483e507be 0x19a43e8858f1042 0x27862f7815113c2) (w 0x278443e8b211a85 0x36446cb8d951102 0xfa41f283df0466 0x362c43685590186))))))) (q (q (q (q (q (q (w 0x2c862eb88d893c3 0x1c8a5d4c37914f9 0x30c6c94d8b81b6 0x1faa6c8c5cb0b8e) (w 0x194c61a81591502 0x364436d887d0b9e 0x66a6c8c7d113c2 0x15640ef8293196a)) (q (w 0x149c2708d889b27 0x49419583250a12 0x22040618d9301ea 0xf941f48b931b22) (w 0x21f26c4c86307be 0x99c5b0828d1b0a 0x36462528c029b0b 0x5ec27d83251405))) (q (q (w 0xa6c13381d91b0a 0x36244f085390186 0x8cc6c781a089f7 0x27840ac85890186) (w 0x13ee27d87eb0fa2 0x20e24f0c5b10631 0x13dc0978be50ed6 0x171c2e586750db2)) (q (w 0x361628e86d89407 0x172c2e38a030cee 0xfa41f28a7f1a86 0x9646ca832b07be) (w 0x22ba501c0c309f6 0x29fc1198d43089e 0xf7c1f483e504b2 0x13ec50188810bde)))) (q (q (q (w 0x119c33e864e89f7 0x280e13385c90b96 0x347253fc6730da1 0x17142a74d1d8de2) (w 0x35dc6a14d898b92 0x32407b832b064a 0x36241a5847f08f6 0x227442486550102)) (q (w 0xf941f484fb10ea 0x324c2a7489d87be 0x19ec2bb4c938aa2 0x227422e88569aef) (w 0x21b43e8884918a6 0x165c2d28d7d1072 0x172427d88750b46 0x17246bb489d8b8e))) (q (q (w 0x21d46bec1910b8e 0x15444364d8989f6 0x5fc0d0894d02a2 0x35dc2e487d10b8a) (w 0x171c119889d1b12 0x227627d88750b92 0xa4a6c4c4650c71 0x23ac3914d8f8186)) (q (w 0x155401d80ec9b27 0x56402d813b10da 0x6840d3825d02a2 0x17242e281df03b2) (w 0x8cc0bf87d10b02 0x363c2b781991b26 0x30c44e84fb10ea 0x15be169887c84bb))))) (q (q (q (q (w 0xa4a6c7c67317c5 0x30c44e825d0366 0x21d40618a6684bb 0x30e12e87eb09f6) (w 0x97606c80df0e45 0x172c43e84ef0d71 0x13ee2e283e907be 0xd1244ec0db01e5)) (q (w 0x300a05fc03b017e 0x76412d4c0384ce 0x200a6cac0c303be 0x25c44014d978262) (w 0xde44c649718186 0x21b446285509b33 0x17242e281e303be 0x231648084a083c7))) (q (q (w 0x20226cdc13117c9 0x35f40dd829305d2 0x30c40182330322 0x19ec6b748099b2a) (w 0x362a6b7c5c90b8e 0xb144014d7d81c2 0x39c3784d8b8186 0x99c14a4d9d87ae)) (q (w 0x7bc0fa85449b3f 0x21b418c88389b43 0x23626d1c5850b22 0xb0c38b4da5843a) (w 0x1f41e54da7856e 0x36ae37887329b53 0x194c424831910d9 0xd445f543198caa)))) (q (q (q (w 0x1bd637a806297d7 0x30c6cb8a6f12e1 0xc2414a497190c6 0x1fac50188489b2f) (w 0x66a501c6570caa 0x1e0a0d8c04f0362 0x128a6d6c19b00ae 0xe9c2514daf80ae)) (q (w 0x20244b883e51b5e 0x15426d8c4670cea 0x17242e281b30356 0x21b412d8db392e2) (w 0x30c0ef81d91436 0x202443a897102fe 0x36c641c8db110ae 0xe042b2862d14a9))) (q (q (w 0x2204334897102fe 0x164406188031b62 0x36d640488751072 0x5fc6d989ff10d9) (w 0x20e42c8866912e2 0x36c4440880910ea 0x77c6da88571b5a 0xc4a4ffc9711012)) (q (w 0x12ac15a88d905d6 0x172c296852b11a6 0x107411988210b76 0xf2c21d89eb0be6) (w 0xc642a185d10ba6 0xf241a589d710fa 0xde40ef81b113fe 0x30c401886314fa)))))) (q (q (q (q (q (w 0x25c40bf81b31b46 0x36cc43685310cd2 0x4c440488751b2a 0xc66061880310c6) (w 0x96a4ffc057074d 0x30c0ef81d9033a 0x36546d987d09b2b 0x368e0a8827c9b2b)) (q (w 0x20926d8c5f311b1 0x200c43182331b16 0x4c443148258186 0x2e626c5c0c31006) (w 0xde418c81df0362 0x21d46ca886d14fa 0xa440d9817f1012 0x25c40d588250fd6))) (q (q (w 0x136435c887c8363 0x6c441c8c330992 0x17142e582910192 0x365443683191092) (w 0x6ac41287eb10c6 0x362c18b41ab92e2 0x200c11981ab056a 0x77c0ec825b0186)) (q (w 0x56461a40c38186 0x6c634086a28357 0x3d20d9c15104f5 0x340467f872300ca) (w 0x1404291425b8276 0xd2c50743198892 0x209602a83a69013 0x5e24b8c1510aa9)))) (q (q (q (w 0x138450e4b998072 0x98413e4cff856a 0x14142fc86be9b17 0x55411e81a89b2b) (w 0x60c1c58a7c9b67 0x36de01285469b6b 0x110c1a78b670a59 0x36ee1768b849b73)) (q (w 0x18a620a86290921 0x1a826dec245061d 0x1c4a6dfc6830956 0xd444eb4dc18bee) (w 0x314c43a4dc38a62 0x17242e385810b16 0x371626b852c98a7 0x22026e3c23b11b1))) (q (q (w 0xba41884dc98a12 0x1a841f886149b97 0x19dc36c4dcd8baa 0x37466d181bc9b9f) (w 0x1c526e9ccff065d 0x2cba6eac2f105da 0x2cbe2e385cb0cee 0x22562f78a051129)) (q (w 0x15fa4b7c45d12dd 0x1940774dd78cf6 0x45e08b83109bb3 0xb1c6de4ddb823e) (w 0x377e122892c9bbb 0x13ea6f0c8631102 0x378e34c82df12fe 0x21f436e8d711ba5))))) (q (q (q (q (w 0x218c44080c31bc6 0x1df26b8cde11006 0x1f426e9c52b0896 0x33fc5764d719ae2) (w 0x2bb643180c3144a 0x2f1443a8bf710c5 0x2fde6b8888104ce 0x140457681251719)) (q (w 0x279c27d4aed90c6 0x200c0d6884915da 0x22040ef8d7117ee 0x2bb6316856289f7) (w 0x2fde2f78b8d884a 0x348467fc41911b1 0x1b146b282c31682 0x349c4968131183e))) (q (q (w 0x20842dd88d505e6 0x218c44085010cd6 0x34626b8c4fb0fd6 0x16ec2d5886d02b2) (w 0x21226f0c6571042 0x259c3be4de39336 0x379643181250276 0x259c21d802b0ef9)) (q (w 0xa4c114812b0a56 0xf941ef81d91bca 0x218c28088630186 0x37966b888031102) (w 0x21d433d8de10ae9 0x17242e389070bee 0x115c0154de18d8a 0x30c1f283df03b2)))) (q (q (q (w 0x19ec2bf82290276 0x303c549877d10ea 0xde420e8de11072 0x1b0c49e862d0d12) (w 0xba444786c51aca 0xf942e387d11bca 0x2204280866b0b92 0x200c27d87eb10c6)) (q (w 0x241c43a41d99ae2 0x223c49e83791ade 0x14040ec8de505d2 0x36120ecc8631102) (w 0xf942e385cb05d2 0x764247867707d2 0x13ee098895e87bf 0x13ec3e845c790c6))) (q (q (w 0x35961ef880310c6 0x193c561846b1bc5 0x17243d885cb14f2 0x218c0ec85030cee) (w 0x200c431813104ce 0x4c465b4a799aca 0x29e43f583df1acb 0x2cba1efc80310c6)) (q (w 0xfa41f283df0a3a 0x14b20ecc1d9091e 0x8742b143df826e 0x32844314a79842e) (w 0x19f414d82e91adf 0x3ca6b8c1d910ae 0x9fc39180c900ea 0xa4c12f826f031e)))))))) (q (q (q (q (q (q (q (w 0x27f43e88723852e 0x76442b867d1406 0x35c61748d710fd6 0x200a6c2c0e101e5) (w 0x35bc4014d719ae2 0xef42514d6f9ae2 0x49409d8dd29ae3 0x15446b8883901e2)) (q (w 0x5440ac886d0aaa 0x171413f827d0192 0x76442b88630b92 0xa5c3f5825f1ade) (w 0x280c33e8d1316fa 0x280e3e881d910ae 0x218c4b3813510c5 0x35c412d877c9ae3))) (q (q (w 0x248c097877c84b7 0x280a491c12510c6 0x96c6b74d7185d2 0xba433e87229ba7) (w 0x195c6b881d910ae 0x1df2391cdd30fd6 0x3b441c807b181e 0x32443181251246)) (q (w 0x1df409d8c6e9247 0x318c41c844b18df 0x32443189230a56 0x128c5d4886c9247) (w 0x2fa44314d718b62 0xc6c1918d749bc3 0x265c13f80c901e2 0xc044408a2510fa)))) (q (q (q (w 0x195c3918d6f1406 0xa5a43ecdd30fd6 0x280e12f89971ae6 0x318c41c8c0f18dd) (w 0x136c619883898df 0x15544248d7110da 0x1d401d80e1038e 0x63c0c88d9310ea)) (q (w 0x17141498d1302fe 0x19f443180c30b92 0x3d46f088488b93 0x33ca43ac0811376) (w 0x27fc05484a70066 0x1ec0de81910452 0x20e4607877d0276 0x1724180851f10ea))) (q (q (w 0x30c1f483e50f62 0x544637867d10c6 0x195c43189230506 0x76442b867d1406) (w 0x21f46e987eb0e46 0x5440de40339ade 0x4c44cd88628507 0x132463945c990c6)) (q (w 0x215c2e4884911c2 0x17263f5886303b2 0x5641a8862112b5 0x1ae42648c1a8c43) (w 0x172416280328e47 0x97c4ac45c99006 0x96e12d85c88efb 0xc04440888f12ad))))) (q (q (q (q (w 0x30c6f0832d05d2 0x1fac2e48033056a 0x148a061c86304b6 0x21d622487b189b6) (w 0x31a414983010a3d 0x22dc6d683e907ca 0x212423385c903be 0x21f60ec88570186)) (q (w 0x218c2e285cb0e45 0x21f42b7c8390ade 0x96c3f58033056a 0x128c33a851e8b8b) (w 0x4ec04e839b00b2 0x77c631876b1afa 0x15bc23383e907ca 0x76442b80c31092))) (q (q (w 0x96c3f58033056a 0x171a019c5c90b8a 0x215c33e829b05d2 0x200c3f587d103b2) (w 0x316431b8956813b 0x218c401809d0187 0x77e5978dc8813b 0xcc04e84f710c6)) (q (w 0x119c44f8dc8813b 0x218c04e825b9092 0xcc27b81d910ae 0x20e41cd83c4813b) (w 0x104034834b1ac2 0x16ec064825d0902 0x19540ec88571042 0x112441c425d90c6)))) (q (q (q (w 0x14b421d825d18c6 0x136c4018137013a 0x30c3f5409d90c6 0x2764318803013a) (w 0x218c01984f703bd 0x215c431825b013a 0xce01984f703b2 0x1ba204ec59703c5)) (q (w 0x169401941d981ae 0xcc2c0809c83bf 0x1faa04ec1df0fa2 0x274431845d12ae) (w 0x314c019409d90ae 0x1674678886c83c7 0x160404e81e31072 0x21b204ec4750066))) (q (q (w 0x27442489e10b2e 0x35ec0ef87d10066 0x107430d40338066 0x1cd40aa8714813b) (w 0x11c02681a683bf 0x105c30d41e3871e 0xb246ea425b8842 0x2721f2c31704bb)) (q (w 0x1bc439981e3199a 0x19ac44584910096 0x36ac666409d88ba 0x2d4c2ea861c87d3) (w 0x16ee15584b48adf 0x17161ab8b6708f5 0x170c0e7870f0c71 0x171e6668490839f)))))) (q (q (q (q (q (w 0x2e3a2e4c5c1039d 0x9922e5c65509a2 0x9922ddc6310b76 0x19ec43c42a7854e) (w 0x61a387ca810536 0x1c8e0d281a90422 0x1f223e8c04d0349 0x19ac68d47eb8a06)) (q (w 0x58c0e582649007 0x1ae433f86be9043 0x212634286a29073 0x58c0d381c9030d) (w 0x1c8a42bc72319fa 0x1a3431c48638e1a 0x1c1c38088568d1b 0x69a436c6e70dde))) (q (q (w 0x300243ec1a519fa 0x21e2440c021075e 0x248e14c867b0cee 0x23545c883e50629) (w 0x2566162827a87cb 0x1c8a4adc55f0d89 0x1bbc13249e18abe 0x342438689e09407)) (q (w 0x27860d2833d07ae 0x18c1878db31ba9 0x2e441f281330212 0xce41eb87350df2) (w 0xba469e410991aa 0x1ffc20e867b0536 0x11743358491070e 0xce407386f107ae)))) (q (q (q (w 0x117433584910096 0xbcc69e413386b2 0x4cc084c109083a 0x19ac248804b07ea) (w 0xd441ac888b08ba 0x4cc08487d68267 0x12c23e83f509a6 0xd64445866b0922)) (q (w 0x195422e847f06a2 0xfd419c8d9c8213 0x11fc1ac804b08fa 0x29ea099c65508ba) (w 0xcc13389230296 0x66406c87608df3 0x248c6628991165f 0x217c43382670df2))) (q (q (w 0x12444458133070e 0x11f408484d30cd6 0x3252084c45d0caa 0x1f5c6ce8415083a) (w 0x12c1fa83390212 0xd64445866b0922 0x195423e847f09a6 0x1ac3ac410988ba)) (q (w 0xa645698b2e8267 0x217c1338b470cf6 0xb7c456886713f6 0x28bc3f1866b10ca) (w 0x117423e84c90212 0x1c0e741098caa 0x170c2e086390176 0x11fc19c83590212))))) (q (q (q (q (w 0x19ac248804b0caa 0x215a084c88b08ba 0x1c4439c86fb0e12 0x2cbe12281a8839f) (w 0x2d4e19c80e71801 0x1cdc37d870d10ad 0x256c3ff43418682 0xa4c14c82e90cf6)) (q (w 0x2d4a4adc17f04ce 0x73a5a9c04b07ea 0x2ec1a08639095e 0xebc1c081cf90da) (w 0xce422e8b5306f6 0x1cda1a0c04b07ea 0x218e0d2855d10c6 0x840148b2f0ff5))) (q (q (w 0x124444586550682 0x35121a0c45d0cd6 0x11fa597c35306f6 0x117432a847d0682) (w 0x157443e43418212 0x12bc39586390e06 0x3004547835d0176 0x11425a9c04b07ea)) (q (w 0x1d040d489e1048e 0x6942af88030e22 0xfd432a8b530052 0xe1c1c0888b0096) (w 0x114622e866b0922 0x12bc31c855b1005 0x844408a8f0176 0x19541c0838708a2)))) (q (q (q (w 0x19ac248804b07ea 0x215a228c88b08ba 0x1c9439587050e06 0x177c30a470386ba) (w 0xe3c666841d0482 0x1c1c38587470e62 0x1c0c01481a90e46 0xd4c1bd81ce8e07)) (q (w 0x117433586550e06 0x22020e7c04b07ea 0x11440e7870381ce 0x19ac248804b07ea) (w 0x219a0e7c88b08ba 0x32ac3f744519502 0x39c371445188a2 0x6940148cfd0df6))) (q (q (w 0x1c0c0258339034e 0xfd419c845102fe 0x124419c81cf0096 0x28bc445845d0cd6) (w 0x195423e847f0682 0x2bea084c10908ba 0x218408441cf848a 0xe1c0c088d88213)) (q (w 0x1b8e40e87128683 0x18e2381c415183d 0x107458b4705854a 0xc0414b4741882a) (w 0x11f426d81088e8f 0x241a084c45d0caa 0x15ea4f0cbf714e2 0x235c1984b538332))))))) (q (q (q (q (q (q (w 0x2dfc14b48d78d6e 0x7925b3c63b0cfe 0xa6417d82ff0296 0x2e025bfc033052e) (w 0x2d8e35d8b630b9a 0x34c26984e51a89 0x7c01281a89703 0x2e3e1338902803f)) (q (w 0x2e440d380a500c5 0x48c17782eb030e 0x105420f837b070e 0x1bdc38385c91702) (w 0x40c37386ef000e 0x195406981070216 0x124402580b70672 0x18e445845d0cd6))) (q (q (w 0x1bde2e185c10c71 0x30ce08480630ff5 0x314e20a841d0c29 0x1bdc35c87411701) (w 0xb7c145825f0c8e 0x132406483390caa 0x219422e866b0922 0x2dc248804b09ce)) (q (w 0x1174335888b1866 0xf923a0c2730212 0x256c5b443e58252 0x99c146815101e6) (w 0x1bbc13985c907ca 0x19ac248804b000e 0xd341eb43e58672 0x2dc06483e492b7)))) (q (q (q (w 0x11743a0847b004e 0x195413981091116 0xb5410e871287cb 0x27b445c8a25166e) (w 0x8de11b871296d3 0x9cc08480c916b9 0x2da443243e587ca 0x16f44a8887a96d3)) (q (w 0x12c37483e516d2 0x2dc23d8491004e 0x117433586551116 0x1d0413981090672) (w 0x54c0f5827a87cb 0x2c663448b188e83 0x2da63a08b410e25 0x1b0c20e868707ad))) (q (q (w 0x36844404c338d8a 0xa0413d81a90c6a 0x30cc17b871302a6 0x11fc1fa8b1916d2) (w 0x1bc4374865508fa 0x117433584910096 0x19ac5b283391116 0x1c8a5b4c88b01ce)) (q (w 0x8443898709084a 0x694318826103d6 0x84140827b0352 0x195423f8b6902ae) (w 0x222c22e84910096 0x1b125b4c66b16ca 0x3545b44c6f8bee 0x9c1a8886c96d3))))) (q (q (q (q (w 0xf961f287e290db 0x33161d783810e45 0xf92678c0a50de9 0x134c1a043e596d2) (w 0x1d0438987090e46 0x107439a47418422 0x18c44cb86bf054e 0x1ecc1f24b6996ca)) (q (w 0x69c10d861887cb 0xbbc18746198472 0x34f633b874699e7 0x177c13086190e25) (w 0x50425784d10c72 0x1d441c08b2f075a 0x1ba437788811802 0x55c0ac81530de2))) (q (q (w 0xeb61fa833908ba 0x134c0d083410139 0x30046d087130472 0x1ba43738707198a) (w 0x12c23e847f07ea 0x222c22e866b0922 0xa04130863504f6 0x1d040d4409d8caa)) (q (w 0x98404e8021034a 0xfd419c83ad0502 0x12c32a847d08fe 0x222c22e866b0922) (w 0xeb639a8140813b 0x1a3230cc37b0702 0x1a361bd86190e6a 0x27644580e70139)))) (q (q (q (w 0x97c3a381cf1001 0x27443f86f70cee 0x117433586550212 0xc043c6409d87ca) (w 0xcc33b899f17b6 0xc043c683048213 0x8e438947418066 0x8fc11b48818482)) (q (w 0x84437a81a4846f 0xce43748713046e 0x8fe15f8d8a8423 0x331617582ef0e25) (w 0x24c10c86f5034d 0xae408087130246 0x1ba46628129061a 0x107c09140938672))) (q (q (w 0x40e08381031702 0x8661c083af10d9 0x1aa2186cb8f0fad 0xa2a436c6850582) (w 0x69a6b0c26714c2 0x35404e4cf199e2 0x18e031847a9adf 0xce422e86550432)) (q (w 0x2e4415c83109ae3 0x1bbc3748093198a 0x2c2a049c1290672 0x4a42e48093047a) (w 0x12c05b8339000e 0x117433586550922 0x9c03140939116 0x27405b8d710126)))))) (q (q (q (q (q (w 0x19ac32a84910096 0x18e6b7888b08ba 0xdec10c8b8108f5 0xce4678409388ba) (w 0x14f629e86148433 0x2c2e39182470de9 0xaa431c81410a7a 0x5fc10c821305f2)) (q (w 0x107c1c382a708a2 0x2e040818415083a 0x1bbc3fd810b020e 0x1b9c38386e90e42) (w 0x12c00385c90126 0x2dc335845d0922 0x40e32a83391116 0x49c052811b0221))) (q (q (w 0x18e42ae81a70dea 0x9943558d1d0e8a 0x7c41e783d107de 0x30040e581ef03e6) (w 0x1bbc38086f102c6 0x48a052c04b0672 0x1bd410e821f024e 0x347457281a713d6)) (q (w 0x1ba438983d301fa 0x105430e40fd8672 0x46e34586388217 0x42c1eb85bb01fa) (w 0x55429f83570a82 0x172437786f1014a 0x117419c804b000e 0xc3454087e2814b)))) (q (q (q (w 0x219c05281a102fe 0x16ec08d8712814b 0x1bc468e83d7042a 0x1c2e486ef0dd2) (w 0xd5c2a08c5301fb 0x11740f48cfd0a7e 0x42e19c86ef0e02 0x1bd43a288630c71)) (q (w 0x9941088237169a 0x172437786e90de2 0x185208dc339000e 0x1c0437a887d0abe) (w 0x218a0f7c3390dde 0xa9409186390146 0x49c08882a10546 0x347408d80fb03de))) (q (q (w 0xf441f783f707f2 0x28e19c8c01079e 0x3ee19c86e91101 0xce437387071615) (w 0xe1c29880fc8223 0xd5c07d81cb0222 0x11ec052810b0146 0x1c2e480930206)) (q (w 0x124402580b70672 0x222c22e866b0caa 0x35bc04e83e501a6 0xfd4600400780c6) (w 0x1d12031c47d08fe 0x11ea049c4af054a 0x22b4432409d92b6 0x9fa051c8670fc6))))) (q (q (q (q (w 0x2cbc131868d0e0a 0xa42052c45d0c32 0x1ecc00340fb93ce 0x2961c180a4800f) (w 0x3f61a68383165d 0x3a424b80470fa1 0xfbc1fb861c8207 0x155401a8bcc8217)) (q (w 0x19dc1808b148223 0x48e07484968237 0x98c54786f1014a 0x117413d827f02ae) (w 0x191c3a340a587ae 0x68413a8638824f 0x185c2f9821b0282 0x1c5c39f874f0472))) (q (q (w 0xf5c38f82bd059e 0x11742898aab014a 0x11f423f84b107ea 0x296430833908ba) (w 0x219c0a0c6db0ff5 0x29606a80a48397 0x292093c1270db1 0x1c33586550a06)) (q (w 0x7be02e83b8814b 0x7c60a982cf04f5 0x29600385150149 0xd643cc82630de1) (w 0x11f423f87f30502 0xce422e851302b2 0x2940ac810301aa 0x1c22e866b0caa)))) (q (q (q (w 0x19dc18086d2814b 0xe0c02e83b68423 0x11744ec80a48433 0x28dc1d78856814b) (w 0x1bc405d821f892e 0x240c403423786ba 0x4a428a827588a2 0x140c0d2817f021e)) (q (w 0x8c13282ab0546 0x8dc00180290042 0xf5c380870b0e4a 0xce433587350e22) (w 0x11fc1fa84b104be 0x144c22e865508fa 0x8de38088208007 0xd7420d841703dd))) (q (q (w 0x40c11b87290e6a 0xfd400180050002 0x195423e847f0962 0xe19c845d0cd6) (w 0x21943fd8b610fc5 0x2940018006800b 0x11f426d88608007 0xe001845d0caa)) (q (w 0x2f607c80e70179 0x8f45c889db16d5 0x1c8c0d281a90302 0x1bc401480210046) (w 0xf5c3858129017a 0xce428983f50e6a 0x3e612e83148047 0x19ac00186f70045)))))))))) (q (q (q (q (q (w 0x11f423f80070962 0x48a011c45d0caa 0x48e0008a8f0706 0x21f41ae87290e01) (w 0x125c02180490772 0x10e000841b082e 0x17443e8049092d 0x1cd454787010706)) (q (w 0x2b9a021c0010086 0x99c3f787d70602 0x1fb2024c6410396 0x5fc13a804904ce) (w 0x1bc40148021034a 0x145427b8339017a 0xfd4021802307ae 0x1bdc23f84b108fa))) (q (q (w 0x1c05286550006 0x144c335845d0672 0xe0038503000e 0x33f424b838b03c5) (w 0x2e04081821901d2 0x1c0439680cd01a6 0x11e422e87350e3a 0x12ac28981cf09ca)) (q (w 0x29ea011c66b0672 0x99c24189910292 0x12601987ed1106 0x143428980431a89) (w 0x1c04385821e817b 0x2aac0218a8f016e 0x14342898027017a 0x73c122810b0087)))) (q (q (q (w 0x8c23d83390cd6 0x842011c65508ba 0x2f63f787d70d1e 0x2d743c68d61100d) (w 0x12401181cb017a 0x8e01980c909ee 0x2e02024c6430a9d 0x1454011410b819a)) (q (w 0xe00180a5000e 0x1fbc3eb86db0179 0x1c28180028047 0x2f62f181788007) (w 0xbf20d2c2450c39 0xcc0f241ef8066 0x266019809883cb 0x24da10fc03311d1))) (q (q (w 0xcc3b142378066 0x996019893484bb 0x23ca13ac033130d 0xcc18242a38066) (w 0xa9e0198a88854b 0x2982154c03305b5 0xcc53d42ab8066 0xb6e0198a8a859f)) (q (w 0x23ba007c033001d 0xcc57442f98066 0x56019801485fb 0x1e4a00cc0330031) (w 0xcc5c443058066 0xd760198cc0861b 0x233a1c1c03317b5 0xcc67b43af8066))))) (q (q (q (q (w 0xf4e0198d6687a3 0x25da1f2c0331aa9 0xcc4a743f98066 0x106e599887a8067) (w 0x48220fc503000d 0xa42080c101020a 0x97c4a1410584ea 0x170c3f486f70d52)) (q (w 0x58c08141218b7a 0x2d3444086ff0dd2 0x19ac32a845d0ade 0xfdc4368339014a) (w 0xce4052866b0086 0x11ec06980cd000e 0x10e32a845d09ce 0x117402184e70241))) (q (q (w 0x324052866b0caa 0xcb2021ca2f0006 0x3c3b641218466 0xe021800288a3) (w 0x173c56b89f10d55 0x125c10981e28087 0x2546da80e90202 0x1ce446c872f0dd2)) (q (w 0x280c31c40958cd6 0x36fc2a0853b0206 0x25435541018966 0x1ba408181550a82) (w 0x144c3358b370e72 0x1c19c80a50202 0x30845a780d3019a 0x2cdc22e847b0006)))) (q (w 0x139c3d686550cd6 0x2542738b32812b 0x297c1e940958caa 0x21945ae87e28203) (w 0x3c7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,468429342667087913),(2,738658515052658740),(3,468426044132204585),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,468400752277233669),(17,9335052399378812108852),(21,62871669684270893737582734),(22,8117526773515532419205),(25,1148522370128224418),(33,54709354136821520258605148),(36,1130533264413204676),(44,999917328266281095),(49,19275834390316237638592738916032364548),(57,923348437818286213),(73,15053110685878018875453),(74,563007133865123881),(76,539804728798110070748749037703),(78,67792980807015830055011877026336940098),(81,8117436656437840052276),(82,468422195707027497),(85,66800826099900788803485832),(87,53332622876737),(94,76473302878739515617616004),(95,7342691439533838475398),(97,53332018733109),(124,122106193731489567594643488),(125,7121258459652959666300),(126,2150158273491421285300415744196626),(128,631424986976067835772628467874),(129,35667148993257142550298631),(130,7121258459652959781012),(132,9445881522748464136256),(133,32039965697034236815646726),(136,71335072983970160288530573),(139,427877702889340951),(141,140204712902849),(144,869299194304921649),(145,160630891486090920759429394964380205465607),(147,9408947493956987920574),(153,9298064316948259307644),(159,15089819494550180372486),(160,1157565308946088000),(161,572017632124526614),(162,218259904036963),(163,14429716615),(176,10773348923201055662084),(177,10773348927599370608644),(188,810742502202318980),(189,1026915284316102788),(190,1026919682631049348),(194,1324083581899038726),(195,1324114368627269638),(205,1035923583082487942),(210,486445939729899561),(213,4280131070491999248425),(214,117110941851817),(215,68723839320096),(216,572025879938302012),(217,90713736257556),(220,9408915964908889538722),(224,8560081976655523119113),(229,1157564200911634496),(231,58830851940393),(232,1769972931565568044),(236,119989023840511190087385094),(239,17614319690372888063741565640026431525),(241,869276100265246772),(242,102266259734690),(247,1148524020670759074),(248,29140078370836),(254,110513066606725),(264,1153061709118423233),(266,4353900032388327940143),(268,3837314620635906121735),(271,77078355922228152618000549),(276,13825794191),(278,7047444454062500708488),(280,16040902799),(283,76170886956420413016080517),(287,563013729055580196),(301,57180980633648),(302,15503704236),(306,9298203974172413624516),(314,869298644079460514),(317,32988905898004),(321,792726454290939941),(322,900801844728102964),(323,116010624778388),(329,1556646),(333,16510337205),(337,105015844151461),(338,140200551743650),(339,1139516821281816738),(340,1139514621721690274),(341,9445881522745175875746),(359,140199880655010),(365,140199679328418),(380,77380587498732848208527522),(382,869296994543485073),(386,1148557006153728160),(390,65894390187793823386845316),(396,572010485164728393),(400,88517196349520),(412,67),(416,144296839210555928168030771995941166981159),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(429,11953868506667541897220),(430,77380587633858430155210914),(431,11953940565911115702276),(434,1040453574143000708),(441,954875284611965060),(442,1026932878649892996),(443,1026937276964839556),(449,9445881522748464136354),(454,12027664488512367419398),(455,12027736546106405347334),(456,12027736550504854511622),(458,74357719601440902302261449),(466,963883583378350214),(467,1035941177416278150),(468,1035945575865442438),(470,262474119626695511910847709250),(471,869296994543542434),(480,125906229469331),(483,69823140833611887920095368),(488,140202162405548),(489,77078245480485829779751074),(491,15053020595190753755202),(493,923326993851793540),(495,53332488618049),(496,932334193106534532),(498,477901076598071986981486837893),(499,986377388634980484),(500,252564251418715710793019604996),(501,119860593524899),(508,1040433780048076967),(525,138546250604636),(527,468427693399646249),(529,69824827482185),(530,69827176489054),(552,65894058146388948185825332),(569,981902380739747986),(576,50583239688212),(577,12148048020),(585,51682885550102),(588,1148536116574019782),(591,14899929286),(594,959382182841196677),(604,9076816019291618558130),(632,16913244372),(634,7859218307238809895077),(637,53330676531241),(665,76171071275208273185276037),(667,15436906723),(676,32644723754748930249170997),(692,6161744005855072501830),(693,1076488417872240814),(700,1071984270166769830),(702,69825901404230),(710,531481387455864905),(738,35062686146509021792321613),(739,6612357715470792687868834457649158),(741,68725584339004),(749,4612154448320548937801),(750,563007134804353069),(751,13429788191944442740780),(756,130307430383788),(757,138554371571884),(766,13503584176538181550126),(770,131407076245678),(771,139654017433774),(784,3726625148993387438100),(785,68725651431484),(786,1143996227424780340),(788,4686004471161141469263),(843,1148555905367113890),(846,309522188570411273565680205885),(866,69826371108926),(867,67103315620048850452799526),(874,1153061708313116862),(875,9298185943824139460677),(881,32040297616812779986280454),(882,522470888793849876),(884,1787965337157812228),(885,4612100396326712680468),(886,1751958533056086060),(887,1823994134176776196),(888,1842008532686258180),(889,945855437886095507),(890,21763099804354644795244548),(891,531488534885449778),(892,1148517422325547110),(894,3219749),(895,3252517),(897,436896997912928321),(900,3252519),(902,3350823),(903,869299193834881126),(904,14352044320389790793794),(905,1783483730447679532),(906,1819512527466643500),(907,1842030525603495980),(909,3350833),(910,14499618272979467206722),(913,88859885123832280323784710),(915,3252549),(919,3252551),(920,3318087),(922,14942340130748496445506),(923,224307217989731),(924,14610298737421724516418),(925,1148557008569901229),(926,99515802632276),(928,140200551743552),(929,60480052568102),(931,140204242903218),(932,756685010740740136),(933,1026900988382969956),(934,900800198816596040),(935,307042076661112988414421516332),(937,13540387581146570522690),(938,954843394345042004),(939,864771401797632064),(940,1134987379439861884),(941,1143994578694602878),(942,963850593599782998),(943,1035908187637710950),(944,80273342496864),(949,13490266272),(950,810728206269186100),(958,806235050793672724),(961,14430150854),(963,69825968529475),(965,9335097462319832539309),(967,40136738152465),(970,1071984270167023791),(972,15053034108739421585474),(974,122602056654880),(976,1040457422434017449),(978,1031442526463664276),(980,9335178458384990478353),(982,50583374045204),(984,53332622876752),(985,6510329941),(987,9076870067985376272585),(992,1035946125889519784),(1005,127554691563655),(1013,92365352788008),(1017,3984965149811403989012),(1025,69826371084375),(1028,117107921231941),(1029,1031448572636463213),(1031,567044849533374728412464906300),(1033,567040920708928434249730523196),(1035,3984965149812410720297),(1036,8523620444),(1037,3837377668281373466665),(1038,1787985130246430726),(1039,19275956037725488262696618095085256710),(1041,8412530547011919970441),(1042,1035941177416278159),(1043,35737685065760),(1045,563005482785480745),(1052,626468994619173821209320996958),(1060,563013732343971899),(1082,53332622876745),(1088,1783483730447704105),(1090,4353895523839958990921),(1091,463924093772251215),(1092,572025880072405054),(1093,51682885672982),(1094,4612208495363965493316),(1095,69825297276990),(1096,463922444504735766),(1097,1071984270166614182),(1098,4686004476659773259838),(1099,1153061708313116883),(1100,51682885394454),(1101,1153061709319864540),(1102,14295392392),(1103,140202632470738),(1104,572025879938170940),(1105,1153060609405583580),(1106,4353927054535982620742),(1107,1148557007965921468),(1108,120960574963893),(1109,743151116342337574),(1110,1148557007965921461),(1111,60480052396080),(1112,3837377677628094578708),(1113,8707894651363880632489),(1114,631419243840446821342454792354),(1115,127008023134409),(1116,572025880072536158),(1117,8560104498502420471974),(1118,7933005284632488460420),(1119,4362567728),(1120,1139527817807634633),(1121,1153061709319864508),(1122,135254830145702),(1123,122060220735623),(1124,125351372841056),(1125,69827377815614),(1126,135802303979668),(1128,105007722922016),(1129,626473224678572532830096982048),(1130,69825297129531),(1131,5192923322692747399731351181508702),(1132,262470492037476332793191841836),(1133,117110606307475),(1134,16510238783),(1135,9445872513898734166197),(1136,120960709206197),(1137,17114316978),(1138,12752068743),(1139,47834460618772),(1141,16510337171),(1142,68727664844860),(1144,70126110207819738898301060),(1146,8523301094991664005252),(1147,135254360244403),(1148,4280113056093489889316),(1149,127554691555464),(1150,1153060607592603709),(1151,572022030171070526),(1152,1728678),(1153,17114218662),(1154,382843355748802580),(1155,69825901346878),(1156,1040442026653720711),(1157,4686004476659773489222),(1158,563005483657994257),(1159,8560158544446727987336),(1160,69824827367446),(1161,14429864102),(1162,1761443),(1163,563017031415988277),(1164,69827377766453),(1165,68727664812085),(1166,454896551270359060),(1167,563013731874471996),(1168,563017031416029244),(1169,97867675975782),(1170,436900847076114449),(1171,8560320698775009566884),(1172,522463190534496276),(1173,69823350833184),(1174,69825498456112),(1175,9445881522749001547998),(1176,262468981064678267941168398340),(1177,11419342045013421804929676744779144666375417643014),(1180,11990861078954968186946),(1181,37783211994028203464687652),(1182,572010484829143110),(1183,9335097462319832735940),(1184,9335160511064610136211),(1186,4280131071041755308100),(1187,3984965149814021595204),(1188,1126026915603955899),(1189,3837377660034230853670),(1190,454892702644117542),(1192,572025879938302044),(1193,9335160511064878760114),(1194,522468140014780469),(1195,53332018872373),(1196,35737684967444),(1198,8412616123095850721344),(1199,35738288988192),(1200,562985691106377760),(1201,563017031415767085),(1202,97311141625888),(1203,53332622442513),(1204,4280099539246220197961),(1205,4280059002999135305748),(1206,8412616116498780954676),(1207,4612235521359440683085),(1208,1062975421309026341),(1209,1044962122311188646),(1210,12617949348),(1212,860257356004376686),(1213,125906699329709),(1214,554006529867948052),(1215,139102516682933),(1216,9408965512754617892927),(1217,4612208495363965493268),(1218,4612172464368527114300),(1220,563013731270418492),(1221,563000536661000252),(1222,454910296977907782),(1223,454899300049428518),(1224,99517749108884),(1225,109960827248721),(1226,9335097462319832473764),(1227,69825297104947),(1228,4280081520999218651204),(1229,53332622876704),(1230,122602056810528),(1231,9445881522749001547966),(1232,8560320698775009263749),(1233,68727664844892),(1234,135254360342623),(1235,563013731270230067),(1236,563013730800468021),(1237,1144024264971395153),(1238,16510337075),(1239,1031445275242299525),(1240,9371909852130196578344),(1241,1126035161941188755),(1242,1040437078246555688),(1243,53332153114677),(1244,6510329948),(1245,135254830145749),(1246,563017031415668781),(1247,110512261300372),(1248,9298023809293577765012),(1249,572024230804963375),(1250,120960573808661),(1251,130299510718512),(1252,118211795779732),(1253,69827377684545),(1254,4280131071041755045924),(1255,1044962122311188649),(1256,68725315903541),(1257,74357129206533206764601396),(1258,4058752127208035762198),(1259,68726255534148),(1262,139650863194285),(1263,130857387729065),(1264,572022030842257502),(1265,135254360244371),(1266,14430027923),(1268,454910297112084500),(1269,4353927054535982620710),(1270,69827377668156),(1271,135253286338695),(1273,139654017376430),(1274,314470321470415540720478142508),(1275,35667149065321336745304102),(1276,8523620437),(1277,4686004476659773513822),(1278,4362567721),(1279,1035941177416278183),(1280,1153061705090981983),(1282,4538430527368699109446),(1283,9445872513899875238061),(1284,9076870067985174544455),(1285,9076838540034976899143),(1286,1310853),(1287,117111142907997),(1288,9445872513899271258316),(1289,9445840957362442461344),(1290,633901771608996313068376571972),(1291,1108012514678292655),(1292,1067469673342738564),(1293,463926292795432998),(1294,69827377725500),(1295,35667149065317487514796054),(1296,4990022472863264601412292727029798),(1297,936859236700323909),(1298,69827377741886),(1299,69827377684542),(1300,140200686010534),(1301,103366240837765),(1302,9076843046387409870919),(1303,68725315903508),(1304,126457260343401),(1305,16913170549),(1306,1035944471051493460),(1307,463918595878494230),(1308,9076843046387410083975),(1309,68725181661204),(1310,117112082825397),(1311,69827377815646),(1312,124807187701924),(1313,77077581330140232613699719),(1314,124806717800596),(1315,8781690634858913120422),(1316,118211795779765),(1317,3837283095438514528273),(1318,59378527240209),(1319,105011884302423),(1320,15503605895),(1321,35667370430758768689618982),(1322,69827176357953),(1323,1144019871287713966),(1324,1135012671898640556),(1325,1031423832416747653),(1326,9445881521099733713007),(1327,135255970693295),(1329,16510263471),(1330,127006345150639),(1331,15503704245),(1332,896281203341713490),(1333,1144049558168707220),(1334,8560329696077853819015),(1335,1359935),(1336,516135),(1337,8523422693281852891271),(1338,69826236964912),(1339,9408965512753543241791),(1340,4353900032388126728239),(1342,56631627399206),(1343,9445881521099197178046),(1344,17114341557),(1345,959377233696587923),(1346,900799095143538729),(1347,1026899886588960809),(1350,959382179284066437),(1351,2150183033198643116711202311913476),(1352,1130533264211607716),(1353,463922444504809545),(1354,8389402718),(1355,563017030879117397),(1356,69823350931488),(1357,522464291522641973),(1358,959359089606967336),(1359,59380540940324),(1360,8523358261),(1361,15302557813),(1362,157908300264026684373581145366796356141092),(1363,8486403092793753395252),(1364,982960057972650308992139182084),(1365,14942340133497879494722),(1366,1035926878865449012),(1367,9371972920119111884869),(1368,53330676531217),(1369,815249399022084161),(1370,99517144924293),(1371,125356406022196),(1372,139653278580841),(1373,1144039663100477545),(1374,15302459497),(1375,138553766936681),(1376,125358553505876),(1377,950352440980553860),(1378,16913301571),(1379,15302295669),(1380,633901773896644841369205645522),(1381,454896551270432809),(1382,1153027619291521184),(1383,990909030103941189),(1384,103908211294240),(1385,103366241173637),(1386,14315051745353585434628),(1387,4612172464368527310884),(1388,468427692459982856),(1389,53332018831392),(1390,56826191711672146827321412),(1391,130307430383781),(1392,9445872512250003554485),(1393,1108003719927611487),(1394,2150190453584585897409895756611588),(1395,9445881522749001416894),(1397,69825498677280),(1398,4538430527368699109414),(1399,572022030372397118),(1400,15053020599039849799746),(1401,495453140394049613),(1402,138005219827910),(1403,53332488708128),(1404,35738154770464),(1405,7181500464),(1406,77078097870495646521802942),(1407,522468140417458196),(1408,53332421550112),(1409,69825498669088),(1410,9445881522747390746814),(1411,495453140528414790),(1412,1153060607593251003),(1414,7674777890300112208007),(1415,9445872513899875115196),(1416,1148536116574019785),(1417,981897982156210240),(1419,130299510718544),(1420,69826907979835),(1421,69826908004411),(1422,7181500496),(1423,68725986951200),(1424,2535571103424878000936832075251758),(1425,1031445275377049801),(1426,563007134804615245),(1427,138546250604604),(1428,4612154448320481894436),(1429,53331683303456),(1430,123314344747334449425301536),(1432,495453140528439366),(1433,68727262240860),(1434,563013731270271035),(1435,68727262117947),(1436,9408965508355497582782),(1437,4353900032388126597161),(1438,572024230804594735),(1439,63777849122883),(1440,572022030170726447),(1441,1148557009039663292),(1442,25390246441303524251942918),(1443,12617949332),(1444,522476387627212836),(1445,14430027942),(1446,563013731270139949),(1448,37783211994028203464949828),(1449,9076843046387410583687),(1450,4353900032388126400519),(1451,4280131071041889673252),(1452,77380661434351023514378446),(1453,35667149065323536439697440),(1454,139101174407316),(1455,4280131071041889673284),(1457,42540427859497475283016244316735316036),(1458,69826908086366),(1459,1130501371528659038),(1460,21103887990178701400275674759837409298),(1462,105016044560416),(1463,38387748641262869798314016),(1464,1026940575633997924),(1465,887312492832915590),(1466,68723839295520),(1467,127008023158985),(1468,1157533419083047045),(1469,69827377766462),(1470,14429962421),(1471,135252883685548),(1473,522476387627212868),(1474,572022031244574779),(1475,1135026967160701076),(1477,42374132388109497791028127430919815206),(1478,38387748699819012279484454),(1479,17114243238),(1480,14905446628855839596585),(1481,981902380337037398),(1482,118211594494087),(1483,8412674679794329354372),(1484,810742502202318997),(1485,1144052852139499615),(1486,68725987065888),(1487,119688342092277903713206338),(1488,77078245480477032680317118),(1489,4612208489316181753876),(1490,12617949347),(1491,138000857333908),(1492,109408320004134),(1493,1108012516356276359),(1494,6678284360167790911561),(1495,4612154448320481894468),(1496,7859209291242790887558),(1497,968391031363379333),(1498,562985690770808864),(1499,1044949476249747589),(1500,959382182505652371),(1501,77380661420849021262217422),(1502,126459138875433),(1503,139654017458350),(1504,3837359659931050475552),(1505,35667149065325183559393312),(1506,15503605929),(1507,53331616145440),(1508,12027664488512367419431),(1509,4353900032388126875727),(1511,1107989973884592297),(1512,140202431144134),(1513,1139516820744937641),(1514,4612235521360849805365),(1515,1076488417469587590),(1516,53332488675360),(1518,4612154448318535573557),(1519,135251876806791),(1520,125355600715816),(1521,9408979023553499766974),(1522,53332622778400),(1523,87970863521925),(1524,88517196365909),(1525,31435871794169839217975337),(1526,486445940870610961),(1527,7785431311700773118084),(1528,53332488224785),(1529,1035950523265114246),(1530,122610379309262),(1531,4686004476659773456422),(1532,122602056753184),(1533,463926291520200745),(1534,69825498619936),(1535,32988906012692),(1537,1026937825176912004),(1538,81919790997589),(1539,117110136520868),(1540,9335178527112722612397),(1541,172883050658942744867023392294504266973228),(1542,6510329936),(1543,53332622778385),(1544,69825498521632),(1545,8523620425),(1546,53332488675408),(1547,68725987065936),(1548,53332018855968),(1549,53332622934089),(1550,53332153073696),(1551,53332153073729),(1552,454914145604223049),(1553,572025878461734974),(1554,135254360367302),(1555,131407076384942),(1556,1148544911525953705),(1557,125906229469332),(1558,1031430430090764457),(1559,1031445275242807497),(1560,35062833733974059618172948),(1561,8275537590727082831315641160974398),(1562,522476937315917860),(1563,563003285842878496),(1564,4612208486566060204064),(1565,563005483121025065),(1566,120960574963845),(1567,66498779337639292866560134),(1568,6510329873),(1569,14610321265866765189166),(1570,6510313559),(1571,8389402711),(1572,139654017433777),(1573,9408884439714182586569),(1574,55529833930793),(1575,1031427680908943508),(1576,69825498636355),(1577,59380607868999),(1578,1031427681311695017),(1579,522453294460059668),(1580,46733606690866),(1581,127008023134406),(1582,70126147096801536703266948),(1583,127006345150630),(1584,9408911461862038323398),(1585,13490266260),(1586,51682885648454),(1587,1031441426750709908),(1588,14899929301),(1589,4280099517803394138117),(1590,135254360342735),(1591,69825297104943),(1592,117112082899092),(1593,53332622934081),(1594,69825498677328),(1595,14295728309),(1596,1157564206750924981),(1597,1139528917520589001),(1598,8560329692229227577479),(1599,1031445275242733716),(1600,1031445275242733749),(1601,118209647952019),(1602,1044949476249731241),(1603,57179973738535),(1604,125908377215123),(1605,1044962122512498852),(1606,35667370430758769427931209),(1607,936859236700815493),(1608,135254830178519),(1609,71335183677961894102401192),(1610,495453138984640553),(1611,4612208471721847963684),(1612,127008023060627),(1613,727944410248868925175312482310),(1614,1062977070777794597),(1615,53330676457520),(1616,53330676531260),(1617,7933032307332180639879),(1618,53332622835777),(1619,35667370430758769629257801),(1620,118210990243987),(1621,17114341542),(1622,127008962560169),(1623,1114133),(1624,1613957),(1625,16510140563),(1626,14429528199),(1627,35738289086496),(1628,4612208489316181639228),(1629,1044962118485704840),(1630,13490192519),(1631,139652943691981),(1633,792726454291046533),(1634,1783483730917580844),(1635,8449626711987856973988),(1636,8449626711986313396357),(1637,4612208486565254938669),(1638,12027736547755672788998),(1639,53332153016352),(1640,4990047236500344315685013342699654),(1641,125906229543045),(1642,1107991623152033961),(1643,1148515765876817952),(1644,4990047236500344315685011329433734),(1645,4362584124),(1646,8389140542),(1647,121502545141792),(1648,68725987065921),(1649,8560320698774741164228),(1650,135252682432678),(1651,1153027620231053457),(1652,53332153016385),(1653,140204713033921),(1654,1148557008368713906),(1655,1153027620096835729),(1657,35738154827823),(1658,141300197539976),(1660,121502545084448),(1661,66498779337645340180627590),(1663,2251609936497483573855380341899308),(1664,12148015251),(1665,53332488618001),(1666,53332488560657),(1667,68725986893841),(1668,2515291169097210980392989583048770),(1669,6510329929),(1670,139652338819167),(1671,6510272585),(1672,1144031959606591520),(1673,1728702),(1674,959376683940782227),(1675,122060220211335),(1676,157908632631880289472034510006674132418596),(1677,572022031244812375),(1678,252563344724350999821138575364),(1679,2576128491667288936085707345477676),(1680,53332622811168),(1681,17614238560735380151456110419145769004),(1682,127555161366663),(1683,69825498456124),(1684,139652943814862),(1685,35667149065323534828748807),(1686,531476438915366919),(1687,963880277930328145),(1688,1108016365720871081),(1689,8412679160296561352741),(1690,792726454291169425),(1691,9298059812248247607377),(1692,1319590975911280644),(1693,32038674249289998237229062),(1694,17114341554),(1695,495453140125556784),(1696,11342708871),(1697,119860593524832),(1698,262470492037476332790507159556),(1699,14899929298),(1700,14899929235),(1701,4280099517803394310164),(1702,1044931881915957381),(1703,1153060608667254963),(1704,17047535735),(1705,8781690621112601616550),(1707,4686022498755199959119),(1708,4353854987594686390345),(1709,572004986935435337),(1710,105565801316527),(1711,8560329705974398263431),(1713,119687567288493311217205314),(1714,53330676531253),(1716,17614096571487847391846150224063021060),(1717,563003286044188737),(1718,120960574890117),(1723,1071984270166999206),(1724,968391026396864574),(1727,963883583378350217),(1728,117111143178419),(1729,14295670944),(1730,14295302277),(1731,2150187984958800258232302042628102),(1732,36876591452319023966339091),(1734,50583374045237),(1735,9408979019154983493822),(1736,68916630976875698041798824),(1738,4686022498754864357455),(1739,76775866208406612676559014),(1740,896271856888840265),(1741,53332622778433),(1743,135252682383526),(1745,743157714217508914),(1746,2251609936497372893390938420232236),(1747,15089914069593136472110),(1748,1044949476249747601),(1749,1472713363241877508),(1751,1108003719927357575),(1752,2251609940426824538008949281472556),(1754,463926292795170823),(1755,35062686146509020650971141),(1756,287233524912201913119432843296),(1757,572022031244599355),(1758,35738289143849),(1760,14610393324560650289196),(1761,563006585048834121),(1762,436895898468458528),(1763,2150158270771006118245676664365100),(1765,105007723020320),(1766,4612235521360984342605),(1767,1148555359906676926),(1768,435805977069264160643717963826),(1770,14905541226988472623148),(1771,1071983720075411622),(1772,87970863521927),(1773,52231164887063),(1774,562985691710398505),(1775,69825498456105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x195422e80cd08f9 0x40c0a88004895f 0x144c28687390dd2 0x12bc33585030672) (w 0x294003835906ae 0x11ec22e80950006 0x1fea001c65508ba 0x8c3f640058146)) (q (w 0x140c26480048047 0x1c05280950006 0x11fa001c0070a2a 0x297c15440058216) (w 0x1a3c4c8828b07a6 0x1e8c43382670cee 0x4a41228cd6812b 0x240a051c86704ce))) (q (q (w 0x28c00143578296 0x107c05287e3083e 0x2182001c0070a2a 0xc00380a38a06) (w 0x10a003c7c90007 0x29643280c90caa 0xcd419b82dd03dd 0x9d40f78330883f)) (q (w 0x107e20f824d04a6 0x1f8a052c0a50f59 0x294432850313a2 0x62413a40a58a06) (w 0x6400a8450895f 0xcdc12981ee88a3 0x140c00344b18662 0x5340a4828c8967)))) (q (q (q (w 0x11ec1a5880e8a7b 0x5b46278a45056a 0x1174281885d10ca 0x1f8a2aec0c90caa) (w 0xc04196455f81aa 0x140c2af456f856a 0x29625980a50aba 0x219a259c48f1a19)) (q (w 0x52c514455d8a06 0x2943d645bb829a 0x172606a87d6814b 0xa2c10f8269075d) (w 0x87e16f8ba50522 0x186600780190e91 0xb640f783af0669 0xcd636d84b105c2))) (q (q (w 0x157e064821f0abd 0x243c302856d0379 0x1b3c0e9825302ca 0x13bc1f18ae10bd2) (w 0x2d0c258840b01d6 0xb7c456821f174a 0x11f210fc6db0d1e 0x117428180070abe)) (q (w 0xcba003c0a50caa 0x2e9439d83af03de 0x1b6c16f821f185a 0xcc417d83ae843f) (w 0xebc56644b1866e 0x12c625882d9054e 0x2d1a003c0070ab9 0x1724064878d0556))))) (q (q (q (q (w 0x2940e588070f5a 0x1c52003c0070a06 0x326a052cb351872 0x84c188455d96aa) (w 0x1aaa052c0a5062e 0x18c413e455f858e 0x1a2e2d68c8a8b93 0xade15b82c30e29)) (q (w 0x1ce409180cd0dd1 0xfdc16686aa8247 0x1aa62e486a48d1b 0x1b3e32a82cd123d) (w 0x9c335845d0245 0x2cfc289850d0d1a 0x195422e847b0d9e 0x318a003c0070f5a))) (q (q (w 0xc3e986d7180a 0x195422e853908f6 0x30146154123800e 0x1c3e9812310de) (w 0x25543f641238006 0x195422e80070246 0x1a3c33b8100800f 0x140c60280948203)) (q (w 0x1d9a003c00709ee 0x140c3f1409597e2 0x1eb406a80070247 0x40608082a8800f) (w 0xb3a346c4e7000d 0x402367c7a302ca 0x139c432897505c6 0xc3e487a30d9e)))) (q (q (q (w 0x99c281800709ee 0x1b5e1528bce8203 0x2a9a373c18f1205 0x48a380c379195a) (w 0xbac46c41018202 0x1c162dd83048247 0x9840f482ef11b1 0x316413d83170622)) (q (w 0x1fec09482c501aa 0x13dc28984e50236 0xce408080070956 0x1e346850310ca) (w 0x406369830706b9 0x144e3e9811b0f79 0x12ca346c16d12e9 0x1e0038867000e))) (q (q (w 0x324293812501e1 0x10d428e44b38f5a 0xca38fcae7133e 0x136c2594033854a) (w 0x18e2390c0070967 0x31ac378853f0126 0x24e23f828104fe 0x14fe3f18c2b10b9)) (q (w 0x1c843f18a810ff5 0xd5e0a683568e53 0x29225ac6830969 0xce406986ef0252) (w 0x117423e82cd016e 0x19ac248804b0caa 0x1b9a052c88b08ba 0x8cc46846e784ce)))))) (q (q (q (q (q (w 0x29627380a48e7f 0xb3c36782e30511 0x2194367c7a304ce 0x1ca405280030f92) (w 0x12052c0070e42 0x195422e837b01fa 0x2943f1400589a6 0xa403140a58e42)) (q (w 0x217c656885c86f7 0x20c41c083510e53 0x1d8e22c83c48e8b 0x219436d82e1065d) (w 0xc04019825313a2 0xc3e487fb0f46 0x49466283108f27 0x2dc06b80f10dd2))) (q (q (w 0x18a3e8c2c70192 0xa407e86a30a82 0x9ec23f863104c6 0x172c32a845d04fe) (w 0xcc0f387d080c7 0xb1c03187a3102a 0x12c00187c9102a 0xa04049837a80c7)) (q (w 0x2362049c47f08fa 0xe1c2b185f309a6 0x2f1414c885f02fe 0x24c12f863504c2) (w 0x79c33b88150756 0x39c1fa87a30066 0x18c06a847d08fe 0x117433584910096)))) (q (q (q (w 0x222c32a80030f92 0x1c05287210f26 0x195406a847f0e8a 0x12441bc80030f92) (w 0x294003845d0cd6 0x9bc5e240638e42 0x29600a86188127 0x219a1bdc2fb03c9)) (q (w 0x1e03180070f66 0x186a031c5491309 0x99c5e245498be6 0x1c8632589ce8c33) (w 0x209a3a2c5af178a 0x14043d947938492 0x203e00187c90fa3 0x1174410c6550dc9))) (q (q (w 0x218e28a800690af 0x273a407c80f000d 0x2192436c75f0b5e 0x156c6c3487d96ba) (w 0x39c5b480fd0c72 0x107419d804b0caa 0x117433584910d7e 0x222c27184d108fe)) (q (w 0x195422e86810f5a 0x1bc404e48cf800e 0xebc0e3409d8216 0x42e0b68c2d0b62) (w 0x27606980cd0139 0xba415a88cd0535 0x12cc43e8a2513da 0xdee17f837a91a3))))) (q (q (q (q (w 0x1d844328bd311ca 0x37c46784b30f46 0x1c46880c901b2 0x6f2407c863101e) (w 0x1fea0c5c18b00d2 0x203e40788630966 0x203c43184b30fc5 0xd4e1a98d688967)) (q (w 0x27d2407c2671565 0xc4420e8d870592 0x39c09486c501fa 0x11fc26983f505e6) (w 0x12c40780c90f5a 0x218c46a888b0922 0x12cc001845d0f7e 0x203e3358655000e))) (q (q (w 0x21b61a4886d0e99 0x1b02467c1e9062d 0x318c41948d18bee 0x2954343809c91d3) (w 0x222c248804b067a 0x19ac32a845d1ab6 0x2762598863000e 0x12c19e80e70009)) (q (w 0x1174248809d0f5a 0x276431888b0cd6 0x36da474cc2b11d1 0x17141eb86f1004e) (w 0x1a1c362841d11d2 0x203c52a82f30c5a 0x1174248804b067a 0x2dc04e866b0caa)))) (q (q (q (w 0x1c25988631116 0x39c3788c328b8b 0xcf4474835905e6 0x117433584910096) (w 0x17143d6847f07ea 0x218c445865508ba 0x27440780070966 0x10744838d8686b3)) (q (w 0x295417986870d8a 0x1174248804b067a 0xfd4003888b0cd6 0xd6406487ad08fe) (w 0x12cc22e8863013a 0x11e4499409d8caa 0x2ec5b44359816e 0x13446c3855b0c72))) (q (q (w 0xbc420e83590f5a 0x1a0451288b912de 0x1244025833d11aa 0x222c335865508ba) (w 0x34c21acc0070966 0x12ce33d8cad13e6 0x12c04e87d90009 0x11fc05b847b0922)) (q (w 0x222c32a866b08ba 0x318c3ee400590c6 0x32400187bb000a 0x27432a845d08fe) (w 0x11fe380896c800b 0xc3dd80c918c5 0x346c21d8d088ab7 0x19ac55683c513f6))))))) (q (q (q (q (q (q (w 0x1d143f380810fb2 0xd2c1d5835907ea 0xde43a287e7070e 0x124423f855b0f5a) (w 0xc3dd866b08ba 0x1c04e8863000a 0x2760f9827c800b 0x2a6a1acc5f70c2d)) (q (w 0x11fe002865508ba 0x156e0a68bc50f55 0x17166a6817d037d 0x3f2380c8f50e89) (w 0xe0439484cb01ce 0xde423f833b06a2 0x222c22e866b0922 0x1d1442f40fd90c6))) (q (q (w 0x3f44f089571062 0x19ac22e849106f2 0x1e4318005000e 0x363207ec7090e71) (w 0x1f22003c005000e 0x1c002845d12ae 0xfc41da40058006 0x6442b18872800f)) (q (w 0xfc62e085bf02fe 0xc3e7866b0532 0x12001c87f0cee 0x1afc00140a38146) (w 0x18e412f85bf0146 0x195422e85c30cd6 0x15ea001c0050b82 0x27cc2bb400599a2)))) (q (q (q (w 0x11fe29985568147 0x354c149822f13e5 0x14ce0c88745178a 0x99c4c88b7f14d5) (w 0x1d1666a82748e53 0x1d123d6c1650549 0x74377474584ce 0x203e0b48994803b)) (q (w 0x2812431c50318e5 0x26540f248e98bde 0x8841548c551482 0x16c4110c1c3038e) (w 0x1d62477c16d0102 0x3082479c07500d2 0x23ec11048f589b6 0x2cf41ac422182da))) (q (q (w 0x154401d8a189207 0x83c0f2403b8aa6 0xf641bb83c6923f 0x15e41128c49177e) (w 0x1b40c98909073a 0x9a40b281e49213 0x2e8a499c28b0522 0x175459049358cb6)) (q (w 0x250e3168d18926f 0x102c4a7c4b709dd 0x313c520803a92ab 0x256e1cb80148077) (w 0xea24b7c23b06b1 0x25de1e483cd084e 0x15f24c3c5ed0af1 0x17fc1d249958702))))) (q (q (q (q (w 0xa6014890493a3 0x23624ecc9ef0689 0x134446c49db8bea 0x171c29149e789c6) (w 0x15743848d628b8f 0xe2c1c38d4493db 0x261e1bc898693e3 0x277c259822f0525)) (q (w 0x6e444949f38322 0x290a0dccc5f04da 0xb0c0b049f58b62 0x7924fdc27f0502) (w 0x241a501c255049e 0x1243594a0585e6 0x2212024c5e106c6 0x182c45248858cde))) (q (q (w 0x278633789e09433 0x7ba520c6350ac1 0x29163698a438e76 0x1a3c368843515cd) (w 0x24f468d89f094bf 0xd4e19d835293e3 0x207a530c22b0525 0x23f43f94a7b83e2)) (q (w 0x19c464648fd84f6 0x2a2e11586049513 0x5e254dc2e102f9 0x17d44a141798402) (w 0x2c6436286c30bee 0x153c05e85528403 0x171c09f8732817b 0x1954335845d08fa)))) (q (q (q (w 0x1afc33f86b68b8f 0x135c2658d87083a 0x222c02585c70992 0x19ac22e8501127a) (w 0x250e2d28be08e67 0x1f22553c5a50f85 0xce43998ab38b4a 0x6cc2a94acd8006)) (q (w 0xad406a88e70696 0x16044a18535159a 0x9b462f41b38006 0x2b3635e853291cf) (w 0x6cc19c87331062 0x23ec1d781c48e67 0x2044db883095c3 0xb8416c83f915c2))) (q (q (w 0xc2c081b30e66 0x1cce4ab885e8367 0x1cca574c5a50f99 0x1f520d9c45d0366) (w 0x16943c24b0b8b4a 0x3c1a180bc962b 0x297c25b80150032 0x102c58a8a4315ce)) (q (w 0x2c2c33988a71186 0x2c862c089430a6a 0xa9c597c6011b1d 0x250c5858b151486) (w 0x165c42e4b219642 0x1c7a5a7c9b7167f 0x229c573cae7096e 0x219c5aac6731486)))))) (q (q (q (q (q (w 0x2d862478b4f136e 0x23ee3cb808111f5 0x19cc5b4c6010aed 0x5f40408535107a) (w 0xfe46a681bf038a 0xb8416c82a7075e 0x160459088fb16c2 0x11740d9873304e6)) (q (w 0x16943dd41b38006 0x12c3148d1c8e67 0x222c2918027016e 0x136c50a847d127a) (w 0x1954335845d0a02 0xc19c87331566 0xb7c39946298366 0x18a60d980030c52))) (q (q (w 0x28563f184db1889 0x203c1d783f9037d 0x2d8629a8c2d02da 0x28545b087d1167d) (w 0x18a447d81b30b02 0x217a314c0030b02 0x22b2314c6290fa2 0x2c2c521867315ce)) (q (w 0xb7c5908ba51286 0x2ada3e8cae91642 0x230a573c7ef16aa 0x2ae4456821f12aa) (w 0x123c23a8ae716c2 0x165c434421f8b02 0x255641a87e711de 0xfe43ee80810389)))) (q (q (q (w 0xb8416c82df075e 0x1f4447d8955043e 0x160424781b30c52 0xdec12e41b38006) (w 0xc2d181b2843f 0x34c02583e88367 0x24f44458523016e 0x140432a845d08fa)) (q (w 0x2c2c2d287c909b6 0x6cc00183390db6 0xdac0b7868a816f 0x14d4407821e87d3) (w 0x18a650a8b4f0b02 0x242406c85970e95 0x2af42c08ad30516 0x1f461fc8ae08d17))) (q (q (w 0x204487868b04d2 0x11d43148b61157a 0x2dc47d81b30db6 0x1f9a314c0030b02) (w 0x204434810b136e 0x23ec41a859710be 0x26dc3ee468b8b02 0xfe40e280811062)) (q (w 0xb8419382d905be 0x160405b868b0c52 0xc2d181b30006 0x2d54566887e816f) (w 0x16943e7859710d6 0xc43987af091e 0x2d920d9c0b7106e 0x1b6c430887f0a02))))) (q (q (q (q (w 0x6ce05b866b0366 0x1f3a193c0810fa1 0xb6419386298b4a 0x21cc41b81b305c2) (w 0x168c05b80030b02 0x162c00140b78006 0x1e1205bc0b70367 0x8943ca468b91f6)) (q (w 0x28e051857a8fa3 0xa9c17081ef165d 0x243e5e9837a9213 0x1d324aac62d0849) (w 0x285600c800f002a 0x21a22e2c1890b89 0x5b401d4acd8b16 0x162c29987fe8077))) (q (q (w 0x1af400185a50f7a 0x2da2569c0b70fea 0x2b9e33981e507f2 0x2c4c49fc363127d) (w 0x2b9c138864f08e2 0xfa43ab880f1896 0x1ffc4fa86730a6a 0x1a3c2cb858b0ffa)) (q (w 0x168c3fa8ad3100e 0x16043c685a50f7a 0x2d5a05bc0b70006 0x12f423942718b12) (w 0x193e302899e8b13 0x324a4edc5f713b5 0x23624fac6b30c86 0x10045084ad384c2)))) (q (q (q (w 0x193e52f864e9643 0x1aca597c2ad05c9 0x8ec15b4b219642 0x2d563008794969f) (w 0x2076177881d1989 0x20725abc5f11b61 0x263c0d482c3008a 0x5641228317062a)) (q (w 0x54c13e481d8b36 0x3142618472931f 0x31613689490566 0x1eda159c05d034d) (w 0x99c66944738cf2 0x1ede33388b88987 0x73a4a8c65112a1 0xcfc49841cf8b4a))) (q (q (w 0x2d863388ca69263 0x2faa1e9c67707a5 0x19f44624b698b42 0x1bd619c86f4918b) (w 0x26f237cc6bd0df1 0x19b46ca49bd8cba 0x2e0632e8bd496d7 0xc9a2afc65d0abd)) (q (w 0x142462043278b5e 0x24ce5d289329713 0x332a5dfc65b1971 0x198c4b54bcd8cba) (w 0xf9600683e492d7 0x2a3a4d4c65d1351 0xcf46c34a8f8676 0x24de2de8936979f)))))))) (q (q (q (q (q (q (q (w 0x2d5a5e9c66d17ed 0x19443524b578b7e 0x2f6e32f854697ab 0xd025b3c64716cd) (w 0x194c0214341867a 0x2f865a48d188087 0x2d825f5c66f1815 0x4ec1f24b618b0e)) (q (w 0x2fc616989a887cb 0x10a0d5c6610355 0xd444f440438b2e 0x111402f8d4493d3) (w 0x300628a8a0497ef 0xa72602c4050d65 0x185a605c63b0c8e 0x2fdc1db4c2183ea))) (q (q (w 0x230a1dbc5a7076a 0x28b43624b0f961e 0x31450b81e4945b 0x31615286770a6a) (w 0x1c5a50bc1e70e25 0x24ca5fbc2430476 0x16143e649338552 0x217a5decbbd0f96)) (q (w 0x312619c7c90b26 0x1a3c58a8b550552 0x14d43c582671616 0x16044a1858b15d2) (w 0x1e2e2d18aa6818b 0x1c0e22e87031279 0x171c26b84cb179d 0x19ac22e84950096)))) (q (q (q (w 0x1174280893d0e06 0x171e33f8a548997 0x2aca381c2f30d89 0x26de0018733136e) (w 0x19ac2808b650995 0x18f432582968997 0x1e54117825c8c7b 0x124212ec0030b02)) (q (w 0x19ec1798515145a 0xe741a2479588ba 0x11d406289b6945b 0x1e52062c003091e) (w 0x250c2c58ae90a6a 0x19ac06280030b02 0x161443c40c5816e 0x232442f479590e2))) (q (q (w 0xa7417486c49193 0x15ec2bc864b0bda 0x140433d893d06f2 0x26de26488628af3) (w 0x2a9e1548b0903c9 0x2c263d385850f55 0x1ada566c5971599 0xe46314b558c86)) (q (w 0x32ec0e281f902fa 0x64455e80810b02 0x18640628003159a 0x313e0018acd018a) (w 0x317c325826d15cd 0x1e9a573c191054a 0x8bc2594c558b2e 0x162c265887898d7))))) (q (q (q (q (w 0x1f9a265c0030b46 0x156c5734c8b8b16 0xc2c0825d0966 0x160429a880f0ab2) (w 0x9760628c4f0006 0x49431e873f038d 0xcc078880f02d2 0x132c2c588350102)) (q (w 0xce462788570192 0x3142c085a311f6 0x2dc001825d1916 0x12ce2c5885e816f) (w 0x2de001825d016e 0x23bc265c58b1069 0x160412e85a311f6 0x2dc62780c50006))) (q (q (w 0x3160ac88fc816f 0x1cd466684ad0921 0x1140c3425d8e62 0x13ac27680a4830f) (w 0x156e1808a5e895b 0x1232398c909114d 0x1cfe1b889a10072 0xbe6199825105f1)) (q (w 0xcce3478a071135 0x215e0a6814b0531 0xc4413f82e91359 0x223c20e8da491df) (w 0x1254249814308c6 0x19ac28088d51a42 0x26b60ca81e491fb 0x20e62e6860b1071)))) (q (q (q (w 0x281e1888b4f0629 0x17345a7c59f0fe5 0x1c8e0ab8722989f 0x323629a85ab124d) (w 0x6fc6a6820502f9 0x326e11181e49927 0x329e0c8867b19b1 0x268265cc2431ba9)) (q (w 0xa724d0c53502de 0x1afc17485ed1126 0x14042bc862f111e 0xd144e745798cf6) (w 0x31ac4ef48938692 0xae41648714939f 0xc4465c831698d7 0x33061528ce49973))) (q (q (w 0x9ea665c26104fd 0x352a467c2c3119e 0x641a146618cc2 0xdc41b683eb002a) (w 0x19bc0c88578999b 0x3e2668c5af0af3 0x271a07cccb9048a 0xf7428e49c7843a)) (q (w 0x13b4228451d87b2 0x17646e04cd389d6 0x2204222861d0c36 0x3a455444458e72) (w 0x91464f45d98dd2 0x327e26f88d89103 0x1d9266aca0b0921 0x219a66cc2450492)))))) (q (q (q (q (q (w 0x33543624ce59542 0xba428a8cd5911e 0x19ec14c82930c96 0x36c070876099e3) (w 0x69c123877499ef 0x3c4079813b00b6 0x6643e48ab319ee 0x1fec678817f0322)) (q (w 0x33963358ce510ce 0x10ac00a4cf18fc6 0x273456543fd87fa 0x32456749cd82b2) (w 0x3466062881b19fb 0x56440d89c504f5 0x156e33b855a938b 0x346e31f86411b21))) (q (q (w 0x1c7c68ec4eb1421 0x19dc08d83010a3a 0x98c5a2451d8d1e 0x11a42424d3184f6) (w 0xccc0194d4589d6 0x33f440b4d4b89d6 0x353454d86b499fb 0x123254dcc93037e)) (q (w 0x1a3c44d8a11080e 0x191c56f86b49927 0x6ac42f4adf8522 0x6ae3f187c910ba) (w 0x12126a6c34b102d 0x2e642454d538c8a 0x38c0f14b998aaa 0xa2a0f1c2730d32)))) (q (q (q (w 0x2b3c5b14d5581c6 0x13ac2768d42959f 0x53416f828896c7 0x17340d54d5b8292) (w 0x1e8c398889b115a 0x17120d5c8670ff6 0x93439888ad0b66 0x17163d188a7054e)) (q (w 0x171438f863f1181 0xccc1ee81ef0356 0x1a3c3d1848f1422 0x3ea0d5c7fb10ce) (w 0x18cc54440fb81c6 0x42427b85ed1526 0x1e8c398885f0236 0xd9c6a243dd8ff6))) (q (q (w 0x1cec1ee88310b8b 0x226c2f08d430ff6 0x2acc2ad886716c6 0x121a1eec7fb10ce) (w 0x35142a6818b19ee 0xa9c6a1824d08d2 0x2d8c44d88a70bc2 0xf743fd88670f46)) (q (w 0x15362ad87fa8317 0x38c649473b90ce 0x35861a184849927 0x132a4eac5ed13a9) (w 0xfac1a344cb8b46 0x286c10d8c4287d7 0x9c5a286e916c2 0x2b2c13d80b904c2))))) (q (q (q (q (w 0xfdc2e68b43056a 0x5646da8bfb0a8a 0x195c05b8c4d0a62 0x2d1609d87808173) (w 0x3552621c4df0a59 0x4a41338a99056a 0x3bc2358bee989b 0x300a6b1cd6d090e)) (q (w 0x2e442f4c039ada 0x78e0f187e28173 0x194c138819f0e85 0x2dbe3358b6e9acf) (w 0x24e26b4c4c91371 0x149c295835b099e 0x57c28984f717ca 0x14c454f8b5b0a86))) (q (q (w 0x1f543dd87310f9a 0x1f2c3c287cf0f7a 0x19ac05b86990f7e 0xfb42e68ac71286) (w 0x2b22a1c2090bd2 0x1124543883300fa 0x8c411286150c2e 0x42415387310bda)) (q (w 0x27343d387fd10e2 0x10042e68943056a 0x103e10485e9081e 0x7bc5f1863f0909) (w 0x24e63f787890fae 0x24e42f68d670c2d 0x1e243f787310fce 0x150c20787e50fae)))) (q (q (q (w 0x101c2e68ac71286 0x103e09582090bd2 0x1ef43c2837b19cd 0xb643b282fd0a87) (w 0x14043c287bd12ce 0x2a1e09d80f49273 0x20cc3bb8d6f80fa 0x27345f289670ffa)) (q (w 0x35c64a18501056a 0x61e0d481870341 0x1c5c0aa8241186a 0x1c2c6b9cb651632) (w 0x83c581873507ae 0x1f943eb8789054e 0x14ac5b789391ae2 0x17a41f685cd158e))) (q (q (w 0x250c5b28c510412 0x4ac335840f0a02 0x1f5468c87ee8413 0x65c1d2440f90e2) (w 0x23042dc85770aea 0x109415387cd032f 0x123c3c287bd014a 0x14ac3058d709273)) (q (w 0x23043ee4d718a02 0x2b1c6b8845117ca 0x19ac35f85ed1272 0x1a4415a840f0a02) (w 0x18ec32186450cfe 0x250c104889b0d66 0x1ff450982a69aeb 0x284e15a8d190f4e))))))) (q (q (q (q (q (q (w 0x1e245568197054d 0x49450987d708a2 0x1afc2f689391aea 0x19fc348840f0a02) (w 0x353c31d86430c8a 0x123c104889b0d66 0x65e4a182b50cd6 0x359a104cc93100d)) (q (w 0x35ca49cca750bde 0x2c0c2958af10e1a 0x194c40087f10cd6 0x4ac3f8c501041e) (w 0x1ff43c68aa70b9a 0xb7c17187bd0412 0x182c3f84c939286 0x1afc09585010a56))) (q (q (w 0x324c359867f0fe3 0x1ef455382090a02 0xb7c17187fd0f1a 0x65e4a1866b032e) (w 0xbf404d813b0055 0x14ac3b2843b0413 0x324e3c283d912ce 0x109c22985b90ae9)) (q (w 0x346617e809b0056 0x324c09281350eca 0x109417082a70f9a 0x14041ec87850f7a) (w 0xa9c10487669927 0x1e2421d844f05c2 0x2b1c6b8852b0fae 0x19ac35f85ed1926)))) (q (q (q (w 0xad4322840f0a02 0x190c33f86930d1e 0x250c1ec8a110c76 0x4d468c87668413) (w 0x1e2455682e1054e 0x8240928a130fae 0x140435f85ed1926 0x250c15a866b081e)) (q (w 0x191c32286430c76 0x284434786930cfe 0x14043f8420987b2 0x1e343de8807154e) (w 0x82416f82e30ffa 0xf64508867f0d1e 0x65e4a1866b032e 0x1b54104c4f71371))) (q (q (w 0xaa207c3030c06 0x10ec3b282fd0136 0x149c2918125026a 0xb84153840f1362) (w 0x1e143de84ad05b2 0xae27684c9091e 0x311204dc1151131 0x65e0cb82fd8992)) (q (w 0xbe2207c2fd114d 0x31043b242f98276 0x1b0c174878505f2 0x1f5433586b70cfe) (w 0x35a4247840f1362 0x123c3de840f1362 0x31667e80c4881f 0x191c0628d550fdd))))) (q (q (q (q (w 0x1adc43885cd0c8a 0x103c17e88a70d76 0xbf435b47f19286 0x1fc440382fd8d1e) (w 0x259c17c87768fe3 0x1d9a44cc5010f4e 0x3143c4896705f2 0x191435d85cd1132)) (q (w 0x19ac4a186c305d2 0x226635b867f0a02 0x19ac44c812511ad 0x1adc3238d550a02) (w 0x22660cb87f1081e 0x2faa198c1250661 0x1ad42f481e7088e 0x1b0c577888f0cfe))) (q (q (w 0x223e2808b6518a2 0x148c44782e90661 0x13b4280866b0a4e 0x65c3f888990992) (w 0x1f5c0718ace8663 0x1adc2e68645018a 0x35a43fe86530d76 0x103c3f885010662)) (q (w 0xf120cbc943032e 0x230403e845b14d2 0x1f0c50884070663 0x2f9466c868f1136) (w 0x10ec18b866b0faa 0x19dc369440f8a56 0x1f54207868f09ee 0xc441748317048a)))) (q (q (q (w 0x11042678122881f 0x65c15a840e8fe3 0x65c4db81970262 0x183c4018734881f) (w 0x34845b783171972 0x19ac5b28c510a56 0xad420781310a02 0x26dc35b440f832e)) (q (w 0x12c49e488f8d1e 0x375446c825d08c6 0x6540f281e711fa 0x109417487cd18be) (w 0x191c33f86930d86 0x20e45b786b712de 0x14ac6908be50992 0x1e143df866b0a4e))) (q (q (w 0x26c409b88d50f9e 0x250c247888f0faa 0x133c39a8c6a84bb 0x1a3c30b8829043a) (w 0x110435d86b70b9a 0x149c2958d210992 0x91418a8317039e 0x20a610e86168d27)) (q (w 0x9744a185030d25 0x2c0c39a46938262 0x14ac5b78d2101f2 0x19ac5b28c5104ba) (w 0x103c09886930a02 0x32413d40f9832e 0x92c23481e90916 0x17b43018617014a)))))) (q (q (q (q (q (w 0x2bc41b3871b0212 0x2f94267844f0f86 0x1f3c3df85270a56 0x226c2f085cd041e) (w 0x65c27b8512832f 0x1eec3e6858b0056 0xa9c17082df1212 0x1a643c287bd0faa)) (q (w 0x17b4084402b856a 0x226c2e683330c2e 0x171454241098b4a 0x19dc382813b0e3e) (w 0xb9414f88d8832f 0x1d040cb425d9002 0xccc247825d0666 0xcf419f8490832f))) (q (q (w 0x8e4120819684bb 0x11045f28d210212 0x133c335825d0a56 0x32043fa41098a4e) (w 0x4265f2810905be 0x35b409d8cbd0eb5 0x201c41e87811912 0x14ac5f2844f0212)) (q (w 0x337c07c802b0a06 0x42617e802b8256 0xd9c0cbcd530d6d 0x2f94293883d0992) (w 0x424095829f8a06 0xf32015c0f90056 0x9442a1410980fa 0xa9c28089670eca)))) (q (q (q (w 0x4ac3de82e10f0a 0x11602286f485cb 0x6a40d080d10196 0x23640a9824103e2) (w 0x34845b28c511606 0x169458c852b16de 0x1404335896717ca 0xcce153820f05fb)) (q (w 0xbf43d582f7120d 0xccc0a48797191a 0x339a199c50117ca 0x259c3b3825105fe) (w 0x14041998789054e 0x339a172c2df05ca 0x4ac172433384a2 0x2c4a172c0f90056))) (q (q (w 0x35141e28757072e 0x1f464483311ada 0xcf63b487f506ce 0x14ac4b384c90876) (w 0x14043358be50a4e 0x3e401582e50256 0x1094317888485cb 0x149c2648196867f)) (q (w 0x14045f287c306ce 0x103e6c08d54832f 0x30bc3cb82f90edd 0x1b0c17486b70c8a) (w 0x259c26486b70cfe 0x3e43358be50a4e 0xbe6172802b0a02 0xbe2289c2470c39))))) (q (q (q (q (w 0x2e943c442f98256 0x17b42d583948a87 0x109435f8b130ffe 0x178431d867f0d22) (w 0x132435d86b716aa 0x4ac5f285270fea 0xb9417c866b0a02 0x292015c0f90056)) (q (w 0x35143a483c5072e 0x32246b6807d0662 0x1f0c264843b06ce 0x19ac5f285270a56) (w 0xc5c66c850305cb 0x2be415a802b01f2 0xac09882b50056 0xe5644787d485f3))) (q (q (w 0x132430b8a010a4d 0x1a3c46186b70b9a 0x91418a82e9053e 0xac07c83950262) (w 0x312c256429f85f2 0x1a3c57486b70a6a 0x1694585858b0f16 0xbe407c829f0b02)) (q (w 0x377c09b8196853f 0x3e401582f9053e 0x242405c87e28057 0x2e63e487a305be) (w 0x217405c89fd0ff5 0xad40158ab30f92 0x3e60948ad08173 0x2e41ee87c9048a)))) (q (q (q (w 0x217a05cc02b10ce 0x347c1bd842514ca 0x97c31882610ba6 0x206c56589cd07ee) (w 0x83c3d18861102a 0x16dc1b38b98832f 0x1acc4fa86430c8a 0xa7e2ac8a750b9a)) (q (w 0x145448382e90665 0xa7c17cc2470eea 0x217435e8cf110be 0xb7c3f18657032e) (w 0x2e417087a3054e 0xac3e48ab3056a 0x3440c186f0853f 0x54c0f881a10196))) (q (q (w 0x186c1f983d70e9e 0x32e2f78a751006 0x104c678885f05f2 0x195c0cb829f16c6) (w 0xb8416f82a70fc6 0x1e8c43088150d32 0xad40158ab30f92 0x1f2205cc0b90d7a)) (q (w 0xad405c87fb13fa 0x33c442f40b98056 0x2734162854c832f 0x209a14fc5cd10ba) (w 0xcce12282f98252 0x1f2432b829f07ba 0x1adc5b188c31566 0xac05c88670d1e))))))))) (q (q (q (q (q (q (q (q (w 0x1a6407d87fa853f 0x38c14740fb8fc6 0xc541748a5f0c82 0x81407d82450252) (w 0x102c3e485e903a6 0x1a3c35b8b631186 0x3ee01587e30172 0x1e8c30b85ed0705)) (q (w 0x3ec1ee85e3048a 0x173455987c9053e 0xac05c88671186 0x3146aa87e281f7) (w 0x1adc2e686450c8e 0x217405c87c90d76 0x65a062c02b1566 0x984131802715ca))) (q (q (w 0x2b2c40d827b0ba6 0x9cc4308815139a 0xa7e0ac8653129a 0x14c40c0880317c1) (w 0xa7c15e81970bde 0x194c35e8815129a 0xe0e0ac82730826 0x8cc1238cef0ee9)) (q (w 0xe0e3fd8383072b 0x1f8c0718adf1aa9 0x3142768b630706 0x2e455987c910ba) (w 0x10921c1c02b01f6 0x19fc678885f0a2a 0x1af405c802b0d6e 0xac67843dd81f6)))) (q (q (q (w 0x32a256c0fb0d7a 0x104c256885f072a 0x1a6413983dd16c6 0x2acc3e48861102a) (w 0x14e407d80b90056 0xf76071887c872b 0xe0c1ca81e30ff5 0xa7a0f1c02b0ff6)) (q (w 0x91407d86bd058a 0xac55987c903c6 0x17a41028974853f 0xe0c2e386b48707) (w 0xa7c3f180c509da 0x78c07d80b910ba 0x29d40cb40c58056 0x91407d86bd0b9a))) (q (q (w 0xac13987c903c6 0x12b4065885e832f 0x65c35d8b630826 0x218440a869904e6) (w 0x91407d80b91566 0x14e401587c903c6 0x31dc3f140c5818a 0xae01580b9018a)) (q (w 0x11243b28d6f0f85 0x26c43de8c0d089e 0xac3de86db091e 0x149c3f8852a8173) (w 0x1f3c3df80c59a42 0x8ec1218503026e 0x1eec16288270622 0x2f943e140fb826e))))) (q (q (q (q (w 0x4dc07d8c030a06 0x2e605c89b70172 0x176207dc4471885 0xd6a0cbcaa901ce) (w 0x56440d827b01a2 0x20f46b7878083c7 0xa145ae87dc853f 0x36c65e876c86b7)) (q (w 0x360c6b687891ac6 0x355432688a88707 0xe0c09d83290ece 0x2d3a1adc0b706b6) (w 0x78c15a810d1072 0x2d9439c872706b6 0x250c33580b7053e 0xa7e36d84c90672))) (q (q (w 0x358c06d8cbd0e95 0x20cc3bb8d6d0276 0x1104227829f0f4e 0x348405c802b17ca) (w 0x14ac29384cf0992 0x43462786b8853f 0x78e26481e3056a 0x1c9c0f18c030fad)) (q (w 0x110434787f50e72 0x1ff440086df17ca 0x14ac26484cf053e 0xac05b8d210a4e) (w 0x78e19c89430172 0x5645658d311035 0x140c09581e2853f 0x17c1aa8ad883c7)))) (q (q (q (w 0x17c41c388a486ab 0xe0e5b7852a86b7 0x1a3c35c89c711b1 0xad416482b9062a) (w 0x9140e784410dbe 0x14ac26484cf15f2 0xac09b8d210a4e 0x2e42cf81e30616)) (q (w 0x2d9443f43878672 0xe1e2818386872b 0x300a1c1c5010705 0x112441988630992) (w 0x2be43f282b511a6 0x1b7c34781371102 0xe1c122802b0616 0x2e64a180b903c6))) (q (q (w 0x2e44b382e50ec9 0x1ef424786db1362 0x35b405e41e38056 0xf1205ec3671902) (w 0xcc46a2875b12b6 0xd9c6b68c8900fa 0x43a172c83d0f02 0x21c53a801f03ea)) (q (w 0x4744f887150482 0x604317868901ce 0x2f4c48384250286 0x110439a866b0bde) (w 0x21e29384cf0a56 0x19ac31789c305f9 0x12540258bce821f 0x43c3ee404b8922)))))) (q (q (q (q (q (w 0x376461f410f97ca 0x43c09d82df01c6 0x12c22d8c2f0ede 0x1b6c1ca82e5010e) (w 0x2f942278441067a 0x14ac26484cf0876 0x140c19c866b0a4e 0x200436d887e810f)) (q (w 0x2e404381e2821f 0x140c69040878056 0x1ab405e4087810e 0x2ba41b385350a9e) (w 0x164c05ec5810f16 0x2e401581e3010e 0x14d42db40878256 0x17340a885550aae))) (q (q (w 0x292c30e81a90696 0x4761d5824700c2 0x50e22a84530149 0x2f6015858b0179) (w 0xe04319855d0925 0x133c29341e39526 0x1d3c41442e589f2 0xc5416482b90e2e)) (q (w 0x91457c8af10882 0xb9434c8d210a56 0x333c3e18503106e 0x21c19c80b90a72) (w 0x1ac227801a8573 0x12441bc83c500fa 0x10ec6b68c2f08b6 0x19ac293852b0992)))) (q (q (q (w 0x207a17ecc8906ce 0xcc641388cf046a 0x2e415c850305f9 0x2e2043c0870262) (w 0x6f2043c087017a 0x113c040801b04b2 0x4c0a4814b0f2e 0x1d9a05cc017001a)) (q (w 0x133c57840bd8276 0x2d1215cc52b0a4e 0xbf622784b10a3a 0x113c0408a870f01) (w 0x2e417e86db107a 0x21c247852b17ca 0xbdc36240b98256 0x33444f0877885fb))) (q (q (w 0x2a1a19ec9670ede 0x4ac5f2833d00f6 0x1d6a05cc0b9010e 0x2d04635433d81b6) (w 0xe1e5b28a991256 0xd2c12a82830a8d 0x239424288070e82 0x2b0c4f08531031e)) (q (w 0x1c0406d87ff0eae 0x35b4227876901e6 0x1ff43fa86530102 0x20414144958f1a) (w 0x20dc4358b4907e2 0xbac220824311b2 0x209c18882330426 0xa0e19c8657058a))))) (q (q (q (q (w 0xe1c0e982db1079 0x1f7439a893304ce 0x318c19c88370f2e 0x125417282830882) (w 0x2f943358d210172 0x14ac04385270992 0xc5410a8c6a870f 0x29cc17487e70622)) (q (w 0x1fa43b6873511ca 0x38406d82850fca 0xa0c220838701c6 0x348419c866b05ca) (w 0x149c2648be5092a 0x2dc04380b90a56 0x16c41e640b98256 0xdea10ac3670102))) (q (q (w 0x63c47281bd02d2 0x3b407080db0e9a 0x1dbc03d813b04b2 0x8543cb87f5089e) (w 0x372c47242838876 0x36c142874d058a 0x90c38b438781c2 0xce417782eb0572)) (q (w 0x14ac21d8215106e 0x1f7441382c50622 0xa0c05b83871856 0x342c295843b042a) (w 0x2e609580870172 0x5240a58d350035 0x6e00b800d0026 0xee41da802106bd)))) (q (q (q (w 0x2e628180b88043 0x23ba141c649127d 0xbac38a43878192 0x1cd4121823b0622) (w 0x88224ac827058a 0x1b5c15444ad8b62 0x12c633b826705c6 0x32241b38a2d0791)) (q (w 0x20f227cc9a10102 0x13e43fa45478b46 0x16042cb85a30ffa 0x52427c454d8f1a) (w 0x93c09e44f9991a 0x26fc499818d038a 0x1ff20c6c0e30102 0x23022dbc7ff0b0a))) (q (q (w 0x109c1d480150506 0x20410a8d450792 0x2b34265828386ce 0x1604043848f0b8b) (w 0x16042e245c78172 0x1ffc2c887f48b8b 0x21e42c8883c8bb3 0x1f9c2c887dc8be3)) (q (w 0x1a4e2c587fe8d13 0x20457082fb11cd 0x2af40c885810a9a 0x153605c85c7010e) (w 0x59c57385791571 0x2045398cbb1126 0x16040438093031a 0x2e462a8abd0b8e))))))) (q (q (q (q (q (q (w 0x273a0c6c54d0616 0xe9400988e5054a 0x14d4218880f09f2 0x171c0c689df195a) (w 0x123c04380b90b02 0x31e44c884f4810f 0x2e613380e3180e 0xac0e58515067d)) (q (w 0x22420c6c0871062 0xc5c18781150232 0x217c12282c509eb 0x1f2441887e3010e) (w 0x1536043885f031a 0x91407cc0f918ed 0x217c3e4818d0a9a 0x38462e418d810e))) (q (q (w 0x15e604387c88a9b 0x1f8c5c282a1053d 0x174c2e8897f0682 0x24e42be89eb1006) (w 0x2dc3fd81cb0bde 0xac6da88610756 0x162c3358087031a 0xfdc14f42a18af2)) (q (w 0x5645fd82c504e2 0xd0405c87e28683 0x21743298db50542 0xac2c583ab016e) (w 0x2e6043818d0af2 0x186c28889551795 0x32e2f7866b0196 0x178c30a843b0131)))) (q (q (q (w 0xad435c85cd0bc2 0x91c11c877514f6 0x1a642f780cb0466 0x10429c8861102a) (w 0x18d453c40998cae 0xb1413f830f14f6 0x195c04c81cb048a 0x324322804100d6)) (q (w 0x31fc61787610fc6 0x20543358d6d1902 0x3514644808710c2 0x10cc058409986ce) (w 0x1f409d8453078a 0x32c11982470eea 0x1fec0e5840f0fc6 0x21c43088150d32))) (q (q (w 0x31dc17c87e28197 0x2d8c35780cb048a 0x2e429c83670132 0xac2bc858b031a) (w 0x266043885f010e 0x94c19285e91185 0x1a3c19a84ed1536 0x5fc0e588670356)) (q (w 0x16cc4188a1b132a 0x21743fd87a30132 0x239467b40b9810e 0x145448380f305d2) (w 0x63604381ab0197 0x21c0c680cb0395 0x5745f040cb8102 0x2c641c582171a76))))) (q (q (q (q (w 0x15f44f58803120e 0x194c33585ef0a2a 0x156c433415d8a62 0x2174430819d02ba) (w 0x2d8c0d687e30826 0x5740e5418d810e 0x32c5b18413031a 0x1fec0d687e30172)) (q (w 0x21c43088c910ba 0x2e619c8099033a 0xba4065c2c519b5 0x1f8c6a5871f02bb) (w 0x1e8c24786cf0cee 0x3004433418d810e 0x21c04c80b9031a 0x6ae0ae8292831b))) (q (q (w 0x21744188a1b02fe 0xa8605c80870fc6 0x2040438cf701e5 0xbe40ae88e485f3) (w 0x1b7c36787e30542 0x2e4043830b031a 0x1cec0c540b98132 0xa0a0c5c0870396)) (q (w 0x275436c418d8b62 0x1c240f184f7023e 0x19ac27a8243198a 0x19dc16282e90702) (w 0x1a3c0438861033a 0x219c0c688310196 0x2e40c58087091e 0x26424785c50132)))) (q (q (q (w 0x47c28a89e0823f 0x1f8c071853e823f 0x2e42e2811f0a72 0x26624780870132) (w 0x90c161809d14e9 0x21c04c885e813b 0x2e60438ce50133 0x1a6405c83dd0fc5)) (q (w 0x1fec0158141010e 0x72c28e40b9810e 0x21c3fd848f10ce 0x47c35e8cf0823f) (w 0x21c3fd8099035a 0x4a440e40b98172 0x1f8a08fc85d10c2 0x2642ac811f01f2))) (q (q (w 0x21c3e480b9048a 0x97c03a8dd081f3 0x239462f82330ec2 0x32c09482e9104e) (w 0x2e416281910126 0x26442e865301f2 0x317a08fc0870fc6 0x99c25882890f5a)) (q (w 0x1e8c04c88670322 0x313408f80f9010e 0x367a05cc11f0172 0x50207cc1910cf6) (w 0xac04c8cf10666 0xae04387c90fc6 0x31dc33d8a630551 0x21c04c802b0f46)))))) (q (q (q (q (q (w 0x1e8c5738cf08057 0x14d42d6880f010e 0x1d8208fc0990172 0xf04110818b80d2) (w 0xac2d689a1023e 0xae04c80b9010e 0x21e0bb83710aa9 0x6a204cc6ed0e31)) (q (w 0x91456c81a50a82 0x23fc10040b98892 0x6362188604823f 0x302c253822b0ae6) (w 0x19dc36986d50c8a 0x20dc3d0886a83c7 0x80631485a30b2e 0x1dea110c7211851))) (q (q (w 0x8843e782471b52 0x2c7421d8afb0732 0x88642a887f0402 0x1fa2150c44910c1) (w 0x21ac2a281590e1e 0x8842d785ab0f9e 0x16f458e82a1106e 0x21cc10083010b82)) (q (w 0x1f3a110c85510fe 0x2a0430c8801039e 0x200217cc87f10e6 0x15ea110c221039e) (w 0x2f6a192c3990b5e 0xa8458e433586a2 0x1f3c3d088370543 0xbe43f486570442)))) (q (q (q (w 0x2154439886b0402 0xe6403f83c68403 0x112422788370ef6 0xd2c4308b1d0876) (w 0x215411087cf1706 0x88643982010ca6 0x80611085970401 0x3612110c9ff0525)) (q (w 0x164c58342f980ee 0xe2e0728a5a8683 0x156c1e0ca8b0525 0x2004087830117c6) (w 0x13645ea410f90fe 0xfc41bc8b4a878f 0x73c2c587cf0ac2 0x43c33485c10b7e))) (q (q (w 0x15a2087c67d0ab2 0x16fc24f88c506f2 0x2a520e7c6690b82 0x21ec0e783dd89ee) (w 0x2154100810f10c2 0x1fa45c08800821f 0xa5c32689a4839f 0x199c35e83950cfa)) (q (w 0x199c2df85c312f2 0xba427b86c48403 0x43a1f8c293118a 0x11f2087c8550402) (w 0x153424242019252 0x169c69f44b1891a 0x105c31984908a23 0x166c30b451d9796))))) (q (q (q (q (w 0xb14482453f8b9e 0xac3fc454d81aa 0x30c43f245698fee 0xd443c7457992da) (w 0x1f7c05b87e08b83 0xac05b87548b8b 0x17a61a88b5e8b8f 0x26b230cc66710b5)) (q (w 0x18a629a857f0296 0x128a357c2f711a1 0x91c45746b58cfa 0x195c3ef46c38bde) (w 0x18ec57a46cf8caa 0x1a9c30f86aa8c77 0x128c25e851e8d4f 0x12dc18644bd893e))) (q (q (w 0x124236bc9e31376 0x1daa378c8b9130e 0x9b41d78a03027a 0x1bd648a867d0532) (w 0x1c063fa8be50ff5 0x231409284f7062a 0x6ec11982e901ea 0x9b448a8293075e)) (q (w 0x6ee37a867d0532 0xa6413682a30fb6 0x32ea387c2930cfa 0xe9c1a281bb00ea) (w 0xa8c1378915085e 0x19f414c826d0526 0xc220ddc70f0dea 0xa64111826d075e)))) (q (q (q (w 0x1a3c36f46f58526 0x1f7236fc6bb0d72 0x263a387c76700fa 0x1934638471985a2) (w 0x1c7e2e686a68e37 0x31e237826f018d 0x15a4390c0030ff1 0x476226811c8ad3)) (q (w 0x177e38b87510bbd 0xcfa39dc44715e5 0xb1469347518a02 0x1dde34189368edf) (w 0x1de62708b370d4a 0x224a3bbc6850eed 0x6440e187db00ea 0x1d40c5477b8126))) (q (q (w 0x2dc01588408317 0x1e863288c968f1f 0x324324897104f5 0x13242e68c7f185e) (w 0x1eb61b386a50d46 0x70c1d78c2d0b65 0x53c2bd47f1837a 0x1e7c33c83990296)) (q (w 0x146c28c84509037 0x1f8401585c4903b 0x53c0a58a468b8b 0x8cc124801a9053) (w 0x20e6163830e8037 0x4c00685a30e99 0x7043c2486b802e 0x34fc64a83b90466)))))))) (q (q (q (q (q (q (w 0x1e8c0a581490892 0x5c009800d0e9a 0x15dc1bc85ed10d6 0x53c0a586790af6) (w 0x4c00241c18f56 0x70433d814f0296 0x4c00687ab0eae 0xba408b4005802e)) (q (w 0x319424b867f0db2 0x1ed4335862317aa 0x19cc2bf83790b8e 0x3400980170eb6) (w 0x45e0a5814f0f56 0x70623184ab18c9 0x371a003c3f5000d 0x1e142d6874b0bba))) (q (q (w 0x4c00680171722 0x1ebc3c887350b02 0x173c30980208bbb 0xc3c2ee884910d7) (w 0x1ce43938003059a 0xde40e08791000e 0x1eac3ad86730afe 0x1604328814b029e)) (q (w 0x5c00985c70f6a 0x124a393c7af001a 0x177418b8119022a 0x704003872705d6) (w 0x15fc1bc842f022e 0x53c0a5875b0ce6 0x171c3da82cd0f56 0x160400680170026)))) (q (q (q (w 0x143a689cb0826 0x5c3ab85c70f6a 0x375a08ac013001a 0x52c3cf8115074a) (w 0x45600987ab029e 0x365a08bc4f718d1 0x76c0a5814d0d7a 0x4543d5867903c2)) (q (w 0x5340ea83d08233 0x3408a81190eb6 0x1e1208ac0170026 0x112469f8c950036) (w 0x343a687570f46 0x4c2f68581002e 0x14fa002c005022a 0x16bc3a58749048a))) (q (q (w 0x4c00680170b56 0x10ec64287848037 0x185c30a834b048a 0x32343a585cf130a) (w 0x206c0018755059a 0x4c00680170036 0x23ec58a401b8292 0x1eac00d85810756)) (q (w 0x4c00680170eae 0x1b3424f401b800a 0x1d740a5814d053a 0x4c00680170b8e) (w 0x46621a849e822b 0x19e41cc81150c0e 0x6c3da85c70eba 0x3400b81db0bda))))) (q (q (q (q (w 0x6e00287ab0026 0x1d2a08ac3991051 0xb3464681db91da 0x1eac0a480030eaa) (w 0x4c2e387b50d02 0x35dc2c0800d002e 0x4543cf814f0296 0x132435343d18f56)) (q (w 0x1e2439e85dd891a 0x1d541668c3b0b9e 0xef4001874b0e92 0x15fc2c085ab0b5e) (w 0xf443ad86730aee 0x4543cf85c70f6a 0x52c3d580050036 0x3400b8757029e))) (q (q (w 0x1eb40ed40058026 0x38c3b6827f0c62 0x4c00680170192 0x5240a68c068037) (w 0x2f7440486a6822b 0x1db4409874b0b9e 0x1d54166801b022a 0x19440a485810006)) (q (w 0x5c3ab85c70f6a 0x1db200dc013001a 0x1a9431881151596 0x123404084c90e92) (w 0x1d2c166848f12ee 0x15640a78149124e 0x1ed432880050eae 0x3400b80130b8e)))) (q (q (q (w 0xef60ac868a83b7 0x76c1a585cf16bd 0x524493874b1612 0x19440028559029e) (w 0x3400b85c70f6a 0x1e6a0edc01b0026 0x76e00281db0366 0xeac00185930d15)) (q (w 0x1d2c1de827a87a3 0xb3439e89270eda 0x76c06483d10eaa 0x140a781490036) (w 0x5c3ab85c70f6a 0x6e1d58013001a 0x15420edc0030f35 0x1ed21dec14f0292))) (q (q (w 0x5c00985c70b9e 0x5542ae43d1801a 0x108439a88d90e16 0x18bc3418a3718ca) (w 0xf4435188490a8a 0x2d8450d85db0436 0xe043d787910a62 0x19a42c88651059a)) (q (w 0x5c00985c70f6a 0xdb42f543d1801a 0xf443d383bd0aa6 0x1d540a7814903aa) (w 0x4c2e385910006 0x13d21dec00d002e 0x1c4439280210c1e 0x1c5448c650842)))))) (q (q (q (q (q (w 0x1a9c316862f0d06 0xe043d787910d46 0x1ed42c886510006 0x3400b80130b8e) (w 0x319429087a28043 0x1584316863317aa 0x17342aa834b076a 0x53c0a482cd0042)) (q (w 0x171c3da85910f4e 0x19a400680170026 0xd2c1da860b0702 0x1e9c01085cd0aaa) (w 0xb341c0814f0292 0x1d342e387b50b22 0x5c3ab80050036 0x16ca010c013001a))) (q (q (w 0x1d341de80210a72 0x3400b87570036 0x1600285590026 0x19f46348bf30945) (w 0x15042ee401b88ce 0x24543ae40218696 0x5c0068005029f 0x17842aa40058026)) (q (w 0x10cc21c8afc877b 0x33c0ec43d18cea 0x76621383a6819f 0x1ed421cc515147d) (w 0x3448a879f0b8e 0x16ec3dc8013002e 0x29bc46544f5800a 0x1e2416f85428aa7)))) (q (q (q (w 0x16ee18580048a87 0x52c0a6867d0539 0x1d7c3a887b88bb7 0x53400b8c5f1452) (w 0x1e340a58013001a 0x176e2ed879f0b76 0x28943da85c7029d 0x1d043dc850905d2)) (q (w 0x4c2dd85db03aa 0x92a0a7c00d002e 0x13d43af40998132 0x16ee095852c8497) (w 0x176e1a685d51119 0x177636c8bd7094d 0x1582345c4490b75 0x2d2a385c5631792))) (q (q (w 0x1d7427a87ab0732 0x53c3cb814b0b8e 0x52e0098017001a 0x16ac64681db1035) (w 0xb4c3b641db8292 0x1ed40a482b50522 0x3400b80c90296 0x136402147258026)) (q (w 0x20ac3c48c070f36 0x16940ed874b0e4a 0x13d43d583270e92 0x5240a681d5000a) (w 0x340a7879703c2 0x52c3da8013002e 0x202c35047258192 0x1d0632889828e4f))))) (q (q (w 0xc9c0ed85a50e91 0x1e9c00284f50f56 0x53c3cb81e103aa 0x76e0098017001a) (w 0x301c3cd84d90e81 0xc9c3a48b4f0f12 0x75400284f50f56 0x4c006814d002e)) (w 0x76c2e781e10292 0x1e5c0a587b50e4a 0x14b829e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(2,1573027),(3,468425493705203782),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1035946126091026566),(14,1824030971037630470),(15,468400752277233669),(16,64380760693730304969900069),(17,8191165085937522180148),(20,3136216737647807332357),(21,16980287575),(22,8117526773515532419205),(25,140199276650658),(29,70126147101307335890870441),(33,815232904803950684),(34,2656506796896321347588),(36,77380587552798586611278025),(37,19608263125813677294180403933310713928),(44,999917328266281095),(49,2535568626940742380267085696106549),(57,923348437818286213),(67,8707894651364685815941),(73,15503532179),(74,6641476438214268321824),(76,262462633281657466569179332624),(77,423386197956911137),(78,38387674881296076217139245),(81,76775866388575340004229286),(82,981897982156013608),(85,66800826099900788803485832),(87,53332622876737),(91,16979255381),(92,31435797989172548263550984),(94,869293694933958672),(95,7342691439533838475398),(97,53332018733109),(98,2150175606766890452641867815551008),(99,118207835963539),(101,4362584117),(103,14647097636781151133702),(124,127006345175209),(125,6510190624),(126,10884056434532395089986),(128,633902378470293669816945049762),(129,35667148993257142550298631),(130,7121258459652959781012),(132,1044949476249731217),(133,69218419633349396719222920),(135,876630),(136,71335072983970160288530573),(138,14295670947),(139,14430150751),(140,131406069620934),(141,140204712902849),(142,8449365447675876810769),(143,21103888044652899865263656882756108324),(144,869299194304921649),(145,2150158270771006118245676999884844),(147,9408947493956987920574),(153,9298064316948259307644),(159,15089819494550180372486),(160,1157565308946088000),(161,8043721778971679006760),(162,218259904036963),(163,14429716615),(165,1335393),(174,12818325557),(176,10773348923201055662084),(177,10773348927599370608644),(188,851279296895164548),(189,1026915284316102788),(190,1026919682631049348),(194,1324083581899038726),(195,88859885123836129285840932),(197,92918531563616),(198,131407076188334),(203,119990241451739539671891972),(205,1035923583082487942),(210,486445939729899561),(213,11140603957),(214,117110941851817),(215,68723839320096),(216,572025879938302012),(217,6912925781),(220,77077581330118790190776482),(221,8228216240207631294630),(224,51133398310982),(229,1157564200911634496),(231,7084360440965059412075),(232,1769972931565568044),(236,1035942826683719814),(239,17614319690372888063741565640026431525),(241,1153061707239317694),(242,102266259734690),(247,1148524020670759074),(248,29140078370836),(254,110513066606725),(256,4280059002999605207060),(260,14966071388),(264,1153061709118423233),(266,1031441426616492201),(268,3837314620635906121735),(271,127006546428066),(272,1035941177416278206),(276,13825794191),(278,7047444454062500708488),(280,16040902799),(283,76170886956420413016080517),(287,563013729055580196),(293,1035917534291869828),(301,57180980633648),(302,64877494984771),(306,9298203974172413624516),(312,4280131070491999150116),(314,869298644079460514),(317,32988905898004),(321,626467786062473783474191409321),(322,900801844728102964),(323,116010624778388),(329,1556646),(333,16510337205),(335,2109620688057955812204622354128902),(336,7181500489),(337,105015844151461),(338,140200551743650),(339,1139516821281816738),(340,1139514621721690274),(341,9445881522745175875746),(345,3837251556495415623687),(347,14905446628856040955950),(348,15053020599040118112288),(359,140199880655010),(365,140199679328418),(370,53332421566496),(380,14295834757),(382,69826371108911),(386,1148557006153728160),(390,65894390187793823386845316),(396,572010485164728393),(400,88517196349520),(402,74357461319993474833260710),(408,19275956037726999678257076961007534086),(409,4362510377),(410,3837377684775725768740),(412,67),(414,9371905338087692075134),(415,572013783833829449),(416,495452590436827177),(417,887298196832829572),(418,896305396087570564),(419,950348591616016516),(420,124804368744580),(425,262470492295739760873408970758),(426,3837377684225164386309),(427,2089123),(428,572016533283668015),(429,4353900032388328251471),(430,77380587633858430155210914),(431,11953940565911115702276),(434,1040453574143000708),(441,954875284611965060),(442,1026932878649892996),(443,1026937276964839556),(445,106115691282594),(449,572010484829118496),(451,74354435558486954620657696),(453,1031441424804364421),(454,12027664488512367419398),(455,12027736546106405347334),(456,12027736550504854511622),(458,139645896450142),(466,963883583378350214),(467,1035941177416278150),(468,1035945575865442438),(470,262474119626695511910847709250),(471,869296994543542434),(475,17614096554155175573891340048665821190),(478,9335083949870273822884),(480,131407076245694),(483,563017030140862524),(488,9408839394920540651663),(489,9408965508355497230498),(491,15053020595190753755202),(493,923326993851793540),(494,14966300769),(495,53332488618049),(496,932334193106534532),(498,7121280977100065587333),(499,986377388634980484),(500,1040457421494231173),(501,65894242622850078675615876),(504,118208641097838),(508,1040433780048076967),(510,1076480171736342663),(519,117111143235765),(525,138546250604636),(527,77380661164108104280064160),(529,69824827482185),(530,69827176489054),(540,69827377815639),(546,65799361919847723191458143597205340201),(552,981897982156111924),(569,1071983720276877513),(575,623991905946860888497117528197),(576,50583239688212),(577,12148048020),(585,51682885550102),(586,262470492037476332793661661216),(588,1148536116574019782),(591,14899929286),(594,959382182841196677),(598,9335083936124767641736),(599,7121294492298605027490),(600,70126147137343280272277672),(601,15435898976),(602,4612109407376003186714),(604,9076816019291618558130),(606,1144049559712415942),(609,15369412741),(613,15436677225),(632,16913244372),(634,1335399),(636,8560329707623531749545),(637,53330676531241),(648,495449290224042025),(649,486445939729702929),(654,35667149065317488052002886),(665,139653480521897),(667,15436906723),(670,12148039828),(671,563010433339228201),(673,139101174259764),(675,139651399532649),(676,468430991464464431),(678,46733808115765),(681,91267988955239),(685,1153061709319626945),(686,727944410248868925175312482327),(687,563009333223759925),(692,1139528366354661440),(693,1076488417872240814),(695,1148524019664027709),(700,4624884620054237022499286485991444),(702,69825901404230),(708,1004420378876600466),(710,531481387455864905),(731,1035953271506542656),(733,6510313552),(736,454910296507883537),(738,139102583685172),(739,1139490979067232343),(740,554006529867948068),(741,68725584339004),(748,1035937878343753792),(749,4612208486567402643529),(750,42374213577182033815137242368123060358),(751,307042076882518952194490089516),(756,35062833733975160203681865),(757,138554371571884),(760,1144040762612105321),(766,13503584176538181550126),(770,131407076245678),(771,139654017433774),(780,139652338999382),(784,3726625148993387438100),(785,68725651431484),(786,1143996227424780340),(788,74357719596936201284042924),(797,16846086342),(798,1859774),(807,77380661434359820144066734),(816,454892702778335252),(836,1035937877538447412),(837,6510313545),(838,125906699329705),(841,126456722956352),(843,1148555905367113890),(846,309522188570411273565680205885),(851,68726725247036),(852,4612208486565724725284),(855,69827176611887),(858,14430126278),(865,572013782893928465),(866,69826371108926),(867,67103315620048850452799526),(871,14228553845),(874,1153061708313116862),(875,4990019996983297098479083413725316),(879,1139540462862336188),(881,32040297616812779986280454),(882,522470888793849876),(883,140199880630407),(884,1787965337157812228),(885,4612100396326712680468),(886,1751958533056086060),(887,1823994134176776196),(888,4706091006520444934059429586460754),(889,945855437886095507),(890,9372053972270907179170),(891,531488534885449778),(892,140199880654950),(894,3219749),(895,3252517),(896,900825484899123232),(897,69826371108929),(898,140204712665248),(900,3252519),(901,6612357717889013334045957464637512),(902,3350823),(903,810723254305456144),(904,14352044320389790793794),(905,1783483730447679532),(906,1819512527466643500),(907,1842030525603495980),(908,4612208465124576829481),(909,117111747141780),(910,14499618272979467206722),(911,130300517253180),(912,963875880353570880),(913,727940178934488086356751859717),(915,567044849533374728412867756124),(916,139654486990996),(919,3252551),(920,9408979015305954599074),(921,98967321649204),(922,14942340130748496445506),(923,224307217989731),(924,14610298737421724516418),(925,495453140394188877),(926,99515802632276),(927,8560320698775479427205),(929,60480052568102),(930,9076667382909178814626),(931,140204242903218),(932,756685010740740136),(933,1026900988382969956),(935,307042076661112988414421516332),(936,572013784035156041),(937,13540387581146570522690),(938,954843394345042004),(940,1134987379439861884),(941,1143994578694602878),(942,963850593599782998),(943,1035908187637710950),(944,80273342496864),(945,62267206887067865901564040),(949,13490266272),(950,810728206269186100),(951,69825498456117),(955,4612240021110173220910),(956,309520072691940993088767885358),(957,1044962118485704866),(958,806235050793672724),(961,14430150854),(963,69825968529475),(965,13423149161),(967,16979329111),(969,35737684934673),(970,1144040764491153513),(972,15053034108739421585474),(974,122602056654880),(976,562985691106394148),(978,1031442526463664276),(980,9335178458384990478353),(982,567040920708752779570007474229),(984,53332622876752),(985,6510329941),(987,69827377872990),(992,1035946125889519784),(1000,1044962122512343215),(1005,127554691563655),(1013,92365352788008),(1016,4665449443192947628577975480631432),(1017,3984965149811403989012),(1025,69826371084375),(1031,9335097462319832473769),(1035,3984965149812410720297),(1036,8523620444),(1038,9408843898519966613556),(1039,19275956037725488262696618095085256710),(1040,53332018872340),(1041,8412530547011919970441),(1042,1035941177416278159),(1043,35737685065760),(1045,563005482785480745),(1052,562985691710398512),(1060,563013732343971899),(1067,2015395),(1073,53332488675393),(1077,6571810229540028448037765835702321),(1078,59848063728020279710761032),(1082,53332622876745),(1088,53330676457513),(1091,463924093772251215),(1092,572025880072405054),(1093,51682885672982),(1098,4686004476659773259838),(1099,1153061708313116883),(1101,1153061709319864540),(1102,14295392392),(1103,140202632470738),(1104,572025879938170940),(1105,1153060609405583580),(1106,4353927054535982620742),(1107,1148557007965921468),(1108,120960574963893),(1109,743151116342337574),(1110,1148557007965921461),(1111,60480052396080),(1112,3837377677628094578708),(1113,8707894651363880632489),(1114,631419243840446821342454792354),(1115,127008023134409),(1116,572025880072536158),(1117,8560104498502420471974),(1118,7933005284632488460420),(1119,4362567728),(1120,1139527817807634633),(1122,14899929254),(1123,122060220735623),(1124,126459138875488),(1125,69827377815614),(1126,135802303979668),(1127,292763115857379348),(1128,572024230804701231),(1132,262470492037476332793191841836),(1133,117110606307475),(1134,16510238783),(1135,9445872513898734166197),(1136,120960709206197),(1137,17114316978),(1138,12752068743),(1140,4686027002354558885958),(1141,16510337171),(1142,68727664844860),(1143,74353217843691759545352212),(1144,70126110207819738898301060),(1145,1135000024628928636),(1146,454916894383292489),(1147,135254360244403),(1148,4280113056093489889316),(1152,1728678),(1153,4686022498755199959087),(1155,69825901346878),(1156,9408979015304142626978),(1157,4686004476659773489222),(1158,563005483657994257),(1159,9334921801040624165026),(1160,69824827367446),(1161,14429864102),(1162,1761443),(1163,563017031415988277),(1164,69827377766453),(1165,68727664812085),(1166,454896551270359060),(1167,102266125434927),(1168,563017031416029244),(1169,97867675975782),(1170,436900847076114449),(1173,69823350833184),(1174,69825498456112),(1175,9445881522749001547998),(1176,32039670540121858879045636),(1178,563003285440184340),(1179,37782953658532082238308398),(1181,37783211994028203464687652),(1183,9335097462319832735945),(1184,9335160511064610136211),(1185,15302197353),(1186,4280131071041755308100),(1187,3984965149814021595204),(1188,1126026915603955899),(1189,3837377660034230853670),(1190,454892702644117542),(1191,122610379292876),(1192,69827377856604),(1193,9335160511064878760114),(1195,53332018872373),(1196,35737684967444),(1198,8412616123095850721344),(1199,35738288988192),(1200,562985691106377760),(1201,563017031415767085),(1202,97311141625888),(1204,4280099539246220197961),(1205,414377898519330836),(1209,1044962122311188646),(1210,12617949348),(1211,70126184003803232857030790),(1213,125906699329709),(1214,554006529867948052),(1216,9408965512754617892927),(1218,4612172464368527114300),(1220,563013731270418492),(1221,563000536661000252),(1222,454910296977907782),(1224,99517749108884),(1225,109960827248721),(1227,69825297104947),(1228,4280081520999218651204),(1229,53332622876704),(1230,122602056810528),(1231,9445881522749001547966),(1233,68727664844892),(1235,563013731270230067),(1236,68725181481013),(1237,1144024264971395153),(1239,1031445275242299525),(1241,1126035161941188755),(1242,1040437078246555688),(1244,6510329948),(1246,68727664451629),(1248,9298023809293577765012),(1249,572024230804963375),(1250,66498778860209895488528425),(1252,118211795779732),(1253,69827377684545),(1256,77077839584549018143350918),(1257,74357129206533206764601396),(1259,68726255534148),(1260,9076694398458353827972),(1261,314470321581096005162735452204),(1262,139650863194285),(1264,572014334193680471),(1266,14430027923),(1267,2535563671855448907461402672087084),(1268,454910297112125460),(1270,10779756656385511582251138867661867789127438893079),(1271,135253286338695),(1273,139653480751273),(1275,35667149065321336745304102),(1276,8523620437),(1277,5922750836580945777829956307550212),(1278,4362567721),(1279,1035941177416278183),(1281,837766848812695697),(1282,69825901346881),(1283,14905446628856108064800),(1284,9076870067985174544455),(1285,9076838540034976899143),(1286,1310853),(1287,117111142907997),(1290,981897982156275784),(1291,1783520567308533806),(1292,35667333537270622210105414),(1294,69827377725500),(1295,35667149065317487514796054),(1296,4990022472863264601412292727029798),(1297,936859236700323909),(1298,69827377741886),(1299,69827377684542),(1300,140200686010534),(1301,103366240837765),(1303,68725315903508),(1304,126457260343401),(1305,16913170549),(1306,1035944471051493460),(1307,463918595878494230),(1308,9076843046387410083975),(1309,68725181661204),(1310,117112082825397),(1311,69827377815646),(1312,4353927054535982366771),(1313,9408979014204631015586),(1314,5192928284428645743144262272819362),(1316,118211795779765),(1318,59378527240209),(1319,105011884302423),(1320,15503605895),(1321,35667370430758768689618982),(1322,69827176357953),(1323,1144019871287713966),(1324,1135012671898640556),(1326,9445881521099733713007),(1327,9445881522749001294014),(1328,16040575151),(1329,16510263471),(1330,127006345150639),(1331,15503704245),(1333,1144049558168707220),(1334,8560329696077853819015),(1336,516135),(1338,69826236964912),(1339,9408965512753543241791),(1341,2353021977261412141442458062061574),(1342,56631627399206),(1343,9445881521099197178046),(1344,17114341557),(1345,959377233696587923),(1348,4058752127208774099017),(1350,959382179284066437),(1351,262473514794756239832910438404),(1352,1130533264211607716),(1353,463922444504809545),(1354,8389402718),(1355,563017030879117397),(1356,69823350931488),(1358,959359089606967336),(1359,59380540940324),(1360,8523358261),(1361,15302557813),(1362,157908300264026684373581145366796356141092),(1365,14942340133497879494722),(1366,1035926878865449012),(1367,9371972920119111884869),(1368,53330676531217),(1370,99517144924293),(1371,125356406022196),(1373,1144039663100477545),(1374,15302459497),(1375,138553766936681),(1376,125358553505876),(1378,16913301571),(1379,15302295669),(1380,633901773896644841369205645522),(1381,454896551270432809),(1382,15436906601),(1385,2150158270771006118239079124811820),(1386,14315051745353585434628),(1387,4612172464368527310884),(1388,468427692459982856),(1389,53332018831392),(1390,56826191711672146827321412),(1392,8560158547195238596744),(1393,1108003719927611487),(1394,2150190453584585897409895756611588),(1395,9408884439710558396578),(1396,126455112343654),(1397,69825498677280),(1398,4538430527368699109414),(1399,572022030372397118),(1400,15053020599039849799746),(1403,53332488708128),(1404,35738154770464),(1407,522468140417458196),(1408,53332421550112),(1410,9445881522747390746814),(1414,7674777890300112208007),(1415,9445881522749269713084),(1416,1148536116574019785),(1419,130299510718544),(1420,69826907979835),(1421,69826908004411),(1422,7181500496),(1423,68725986951200),(1424,9445872513899271258321),(1425,1031445275377049801),(1426,563007134804615245),(1427,138546250604604),(1428,4612154448320481894436),(1429,53331683303456),(1430,123314344747334449425301536),(1431,864796144500637868),(1432,495453140528439366),(1433,68727262240860),(1434,563013731270271035),(1436,9408965508355497582782),(1437,4353900032388126597161),(1438,572024230804594735),(1439,15301681248),(1440,572022030170726447),(1441,1148557009039663292),(1443,12617949332),(1444,522476387627212836),(1445,14430027942),(1446,563013731270139949),(1447,486444288650321940),(1448,37783211994028203464949828),(1449,9076843046387410583687),(1451,33551491928950896100589612),(1452,77380661434351023514378446),(1453,35667149065323536439697440),(1455,4280131071041889673284),(1457,1139532216055480416),(1459,137997233078366),(1460,3800484189480675614761),(1461,572024229798355023),(1462,105016044560416),(1464,1026940575633997924),(1465,887312492832915590),(1466,68723839295520),(1467,127008023158985),(1468,1157533419083047045),(1469,69827377766462),(1470,14429962421),(1471,135252883685548),(1472,563017030878896181),(1475,1135026967160701076),(1476,8523620369),(1477,42374132388109497791028127430919815206),(1478,38387748699819012279484454),(1479,17114243238),(1481,981902380337037398),(1482,118211594494087),(1483,8412674679794329354372),(1485,1144052852139499615),(1486,68725987065888),(1487,119688342092277903713206338),(1488,77078245480477032680317118),(1489,4612208489316181753876),(1491,138000857333908),(1492,109408320004134),(1493,1108012516356276359),(1494,6678284360167790911561),(1495,4612154448320481894468),(1496,7859209291242790887558),(1497,968391031363379333),(1498,562985690770808864),(1499,1044949476249747589),(1500,959382182505652371),(1501,77380661420849021262217422),(1502,126459139391593),(1503,563003285440069692),(1504,3837359659931050475552),(1505,35667149065325183559393312),(1506,15503605929),(1507,53331616145440),(1510,563000534513369133),(1512,140202431144134),(1513,572014334193680422),(1514,68727664771132),(1516,53332488675360),(1519,135251876806791),(1522,53332622778400),(1523,87970863521925),(1524,88517196365909),(1526,486445940870610961),(1527,7785431311700773118084),(1528,8389304373),(1530,122610379309262),(1531,1842030526073356337),(1532,122602056753184),(1534,69825498619936),(1535,32988906012692),(1538,9445872513899808006341),(1539,117110136520868),(1540,9335178527112722612397),(1541,16845881510),(1543,53332622778385),(1544,69825498521632),(1545,8523620425),(1546,53332488675408),(1547,68725987065936),(1548,53332018855968),(1549,53332622934089),(1550,53332153073696),(1551,53332153073729),(1552,495453137709432877),(1553,572025878461734974),(1554,135254360367302),(1555,131407076384942),(1557,125906229469332),(1558,1031430430090764457),(1559,1031445275242807497),(1561,126455112343648),(1562,522476937315917860),(1563,563003285842878496),(1564,4612208486566060204064),(1566,120960574963845),(1568,6510329873),(1570,6510313559),(1571,8389402711),(1572,139654017433777),(1577,59380607868999),(1579,522453294460059668),(1580,46733606690866),(1581,127008023134406),(1582,70126147096801536703266948),(1583,127006345150630),(1584,9408911461862038323398),(1585,13490266260),(1586,51682885648454),(1587,1031441426750709908),(1588,14899929301),(1590,135254360342735),(1591,69825297104943),(1592,117112082899092),(1593,53332622934081),(1594,69825498677328),(1597,1139528917520589001),(1598,8560329692229227577479),(1599,1031445275242733716),(1600,1031445275242733749),(1601,118209647952019),(1603,57179973738535),(1604,125908377215123),(1605,126455917649972),(1607,936859236700815493),(1608,135254830178519),(1610,495453138984640553),(1612,127008023060627),(1613,860289795288826018),(1614,1062977070777794597),(1615,2150175606465544500002193808932908),(1616,53330676531260),(1617,7933032307332180639879),(1618,53332622835777),(1619,70126220951341722898866310),(1620,118210990243987),(1621,17114341542),(1623,1114133),(1624,1613957),(1625,16510140563),(1626,14429528199),(1627,35738289086496),(1630,13490192519),(1631,139652943691981),(1632,9408947465916085747874),(1633,792726454291046533),(1634,1783483730917580844),(1635,8449626711987856973988),(1636,8449626711986313396357),(1637,522450546083667988),(1638,1031444175731146949),(1639,53332153016352),(1641,9335047913926496256052),(1642,4990044759106894469259077324824638),(1643,1148515765876817952),(1644,92368640942129),(1646,8389140542),(1648,68725987065921),(1649,8560320698774741164228),(1652,53332153016385),(1653,140204713033921),(1654,1148557008368713906),(1657,35738154827823),(1658,141300197539976),(1659,117107988676704),(1660,121502545084448),(1661,66498779337645340180627590),(1663,2251609936497483573855380341899308),(1664,12148015251),(1665,53332488618001),(1666,53332488560657),(1667,68725986893841),(1668,2515291169097210980392989583048770),(1669,6510329929),(1670,139652338819167),(1671,6510272585),(1672,1144031959606591520),(1673,1728702),(1674,959376683940782227),(1675,122060220211335),(1677,9113718510239037694120),(1678,77380587633862830081089740),(1679,2576128491667288936085707345477676),(1680,53332622811168),(1681,17614238560735380151456110419145769004),(1682,127555161366663),(1684,139652943814862),(1685,35667149065323534828748807),(1686,531476438915366919),(1687,963880277930328145),(1689,8412679160296561352741),(1691,9298059812248247607377),(1692,1319590975911280644),(1693,32038674249289998237229062),(1694,17114341554),(1696,11342708871),(1697,119860593524832),(1699,14899929298),(1700,14899929235),(1702,7268503610982702424105),(1704,17047535735),(1706,117110606307506),(1707,4686022498755199959119),(1708,4353854987594686390345),(1709,139101174407331),(1710,105565801316527),(1711,8560329705974398263431),(1712,66498779337624996866474116),(1714,53330676531253),(1715,4058770141607484596265),(1716,14831853662),(1717,563003286044188737),(1718,120960574890117),(1719,13490462865),(1724,968391026396864574),(1727,963883583378350217),(1729,14295670944),(1730,14295302277),(1732,36876591452319023966339091),(1740,896271856888840265),(1741,53332622778433),(1745,743157714217508914),(1747,15089914069593136472110),(1748,1044949476249747601),(1749,1472713363241877508),(1751,1108003719927357575),(1756,287233524912201913119432843296),(1757,572022031244599355),(1758,35738289143849),(1761,563006585048834121),(1762,436895898468458528),(1763,2150158270771006118245676664365100),(1766,4612235521360984342605),(1767,1148555359906676926),(1773,52231164887063),(1774,562985691710398505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c00b800d0495 0x139c3118a3a801b 0x52e0a587a2802f 0x176a0a6c5d50d41) (w 0xd1435a414f89c6 0x76e0a581d5868e 0x15ec2ba822b0c0d 0x92e34089a283c3)) (q (w 0xc9e39c872f0e15 0x16042cb826516e1 0xb4c4be87ac89c7 0x1d5432e8c670192) (w 0x2b5c0648a0e8bb7 0x1d2c2e78159169e 0x169400187550bb6 0x76c5c983470686))) (q (q (w 0x52c1f383db07c2 0x76c5c985c70eb2 0x52c1f383db07c2 0xf6c1f083e7142a) (w 0xd1c6b045db8296 0x171c27947258296 0xf841f381db1726 0x1c96392814b07b6)) (q (w 0xd14001858b10d9 0x2e4c3aa85db0e92 0xf6c1f381db0e4a 0x1d522edc14b07c2) (w 0x171c2718003147a 0x2e4c1a383430692 0xf6c1f083e703b6 0x138e2ed876d0296)))) (q (q (q (w 0x18a2edc5eb0aa9 0x18c45ea406386a2 0x240c46c472597fe 0x13a426a82c105aa) (w 0x15d40c885b88e83 0xd1c24245b98afe 0x138c2d180030eaa 0xf6c1f081db1726)) (q (w 0x1d2e0a5834307ce 0x1db43a584c9122d 0x19441a38343147a 0x1d642d180030eaa) (w 0xf840ed8b930b8e 0x138c0a583e707b6 0x2dc46d185548e97 0xb4c35385cd0b9e))) (q (q (w 0x1d6432883430692 0xf840ed8b930b8e 0x18c40a583e707b6 0x28f43b643498e96) (w 0x1d541a383430692 0x2e4c27185a30006 0xf9c1ed83e103b6 0x132424243498296)) (q (w 0x168c00187550692 0xd1c0ed8b9309c6 0xf9c1a183e107b6 0xc0c17343498296) (w 0x992173c2ad03a6 0x1a8a181c3c319c6 0xf6e38b893705aa 0xf9e317861f12d1))))) (q (q (q (q (w 0x23b2271c0e10911 0x1a044a88d570e82 0x139c5d645c78b9e 0x1bc032875c8e83) (w 0x1d364d38aca8e97 0x1d5605b84d91105 0x1d5e22184dd0a59 0x1e36059842d0151)) (q (w 0x7923c8c3ff08b1 0x35423cbcb7f04da 0x1d6a332c6651756 0xe42338c89172a) (w 0x220a3d2c84d0f4a 0x1d6c36b84ed05a6 0x1ee413d867d172a 0x220a36bc0c908ce))) (q (q (w 0xc6c25b86b7173a 0x3d428f8647024a 0x201c4f7829319ea 0xe84028886712b2) (w 0x31a43c18daf09ee 0x18943ad84670cfa 0x2134064803901b6 0x45c29343a182a2)) (q (w 0x121c26480ef024a 0x219c42683a108ce 0x12241a58ad881df 0x1e941d0883d08ce) (w 0x3bc02d8867109a 0x12dc2178ccc81df 0x17c433c83650946 0x1224243803d01de)))) (q (q (q (w 0x1e9442684670f72 0x10c408c40ef8742 0xe8647c88788233 0x1ade23380390911) (w 0x22dc43c879511f1 0x21c4329846702a2 0xf42338b970696 0xe8632983a08f4b)) (q (w 0x19e425183a30679 0xcf63d2803d08ce 0x54419e87950741 0x2134077834b10e2) (w 0x121436b862481df 0x119c0a886b70912 0x1a2a19ec84d01de 0x119c24288670992))) (q (q (w 0x2134077833d107a 0x7d40f6831681df 0xe8629a8972867b 0x2a52312c46b1771) (w 0x213401588831a1a 0x3be43380ef10b6 0x1a72271c36909c5 0x7a413d469d8c5a)) (q (w 0x3041a246b783d6 0xf8c27940398072 0xe4c00740c187b2 0x25041fc430d861a) (w 0x19e440783250eda 0x322c29a83e91abe 0xc962c08ab70e66 0x10921f4c5f513cd)))))) (q (q (q (q (q (w 0x1cbc38e8b9f0d0e 0x23dc14e43f98e5a 0x158c2b0817f06f2 0x2b6c5ad83268daf) (w 0x1e961bc88a4864f 0x154e2b3817f0aa5 0x1f9a3c1c3a30f05 0x15f61bc83990afa)) (q (w 0x274a1f3c3e7152d 0x1c2a3d3c4f70a02 0x90430e47ab87f2 0x17b445c47ad8b4e) (w 0x20262d187dc8f5f 0x1d9a405c81d113d 0xc3ef480f9a0e 0x10ec2dd48138fc2))) (q (q (w 0x305240dc7e30992 0x225c24c48298876 0x21f627087e290db 0x10ec227870f0789) (w 0x188c23d834b0a5a 0x139c1668651026e 0x19fc5dd48858756 0x221433a83930d4a)) (q (w 0x149c50e84f70fde 0xc2c3f186e1026e 0xc3f086510d32 0x2212446c2cd09ce) (w 0xc3f0888d0732 0x11241ef48858fc6 0x22143ee87e3111b 0x22dc3f3488589ce)))) (q (q (q (w 0x113c492488f8cd2 0x224e28487029123 0x2a3a192c3250b89 0x136c2dd4897804e) (w 0x2c8c3ef843b0fc6 0x2ab244cc5c51036 0x1f9a461c5ed08e6 0x199c33487ef0e62)) (q (w 0x290c52f48d38f12 0x1e9c3d848d58cea 0x2c5c35988a30c8a 0x1e9c227870e8f4f) (w 0x1f8c44c83ab0796 0x230c59183250fbe 0x1e2446a87ef0b8a 0x1d9a1e5c7d70b8a))) (q (q (w 0x1b6c3f78b891b52 0x1e24228830d0796 0x1f5c2e287e31132 0x5fc03f8ae08797) (w 0xb642f78563011a 0x1f9c0bc81690fde 0x155c36d80350d72 0x1044321852f0a6a)) (q (w 0x178449f83630092 0x1fba01ac8d3064a 0x1fe36d80499032 0x14243f7873116b1) (w 0x1fc095899b09ee 0x2c8c3ef878909b6 0xf2c1f187d70b8a 0x22643eb87e3006a))))) (q (q (q (q (w 0x1b6c33a8a44806b 0x1a4425b804900ff 0x13243eb85c50f12 0x1eac3f34049806a) (w 0x13bc49f852f0a6a 0x123c3f487d908ea 0x230c33383250756 0x23622084470b8a)) (q (w 0x31ec1b3830d0785 0x4d4084876685b3 0x13bc04683630a5a 0x171416c87df0992) (w 0x225c23e408d8f12 0x13dc3d9410988f6 0x1fbc347807f0787 0x12416c87df011a))) (q (q (w 0x22643eb85c50f12 0x235201ac7e3006a 0x1ecc3ef40498db6 0x1fc27b881d18f6) (w 0x1f5c2e287890d1e 0x19f436b408d8fc6 0x1094362862d05d2 0xb6633483250b8a)) (q (w 0x342431985210211 0xb62084cadb064e 0xd42d587e70a12 0x2343f788c30fc6) (w 0x2f4422840358b8a 0x14d42d585ff127e 0x2362e2839908e6 0x1f7a16cc64d094d)))) (q (q (q (w 0xc54591860f1832 0x1b6449782e90d5a 0x1f8c33a85e1103a 0x17b446187ef0d1e) (w 0x1ae2193c0350b8a 0x13dc26486d916da 0xf2e347852b0a5a 0x1b7c36c84c91339)) (q (w 0xc5c18a82b505d2 0xc2c19383cb0c1e 0x1fbc3f1868f0cea 0xd42e285ed1186) (w 0xc9e01a87e30262 0x119c5918b1119a5 0x2c0408443cb8b8a 0x4dc4cd852d0882))) (q (q (w 0x123c3f487d90992 0x1f7c19385390756 0x19a401a83cb0d9e 0x1714192808d0fce) (w 0x2cbc36c41098d32 0x4dc4cd820709ee 0xd8c22a86b90822 0x171433a830b0bc2)) (q (w 0xd41e587df0d1e 0x1714084880b040f 0xd434787a90ece 0x13ec3dd4455864a) (w 0x114c6d482e90b62 0x2074228830d0db2 0x1ea43b386750f12 0x11b419280350d1e))))))) (q (q (q (q (q (q (w 0x11227dc5c508aa 0x6a40d08027019a 0x544410847b048a 0x22cc2aa84c90f76) (w 0x13ec2f08363040e 0xeac22a845b0c92 0x1a3c3d487670fbe 0xc9401a83cb0d9e)) (q (w 0x1ea41d5870e804f 0x11619280350d1e 0x1104092833d0e9d 0x32540588617088e) (w 0x12a43dd8225048a 0xe4c18685b10c0a 0x1e243ec83c5079a 0x1ea43b383270a72))) (q (q (w 0x8c419280350d1e 0x1714022808d004e 0x10ec1ef40458d32 0x1f7c23d834b008a) (w 0x11601a83cb0d9e 0x18cc24e83790ac1 0x136c02240cd88b6 0x19d4193881d019a)) (q (w 0x19a41e587df0b8a 0x116192808d0fce 0x17843028d5d0d71 0x9c084804507b2) (w 0x23401a868f0616 0x1ac1e240278fc6 0x1f9c1798894808b 0x13dc24f83790732)))) (q (q (q (w 0x9c3f786670e06 0xc942e28035064e 0x13dc24f85c4804f 0x9c3f285c50afa) (w 0xe6424f40358e06 0x91449687e2811b 0xd455685330f76 0x31ec40540358d7a)) (q (w 0x1f9a066c5c508ce 0x101c60241099662 0x1f9a103c49b078a 0x22dc44784a30f4a) (w 0x19d401387e5064a 0xc9e01a87ef0b8a 0x2fba1b1c81b1641 0xd8c10343cb80ee))) (q (q (w 0x1a3c01385c50d92 0xde41cc8108840f 0x11441e58207093e 0x464193846f08da) (w 0x1f9419287890bda 0xd43f785c5004e 0x14b430783148213 0x1f9c33488a509b6)) (q (w 0x127c17483790732 0x9c3f283250db2 0x1f7c2e2868f0cea 0x42401a87ef019a) (w 0x1fbc06687df17f2 0xd609487e3006a 0x1e2423783cb01e9 0x4ec04a40cd8b8a))))) (q (q (q (q (w 0xd43eb84db019a 0x4ac2e284670fbe 0x33628487ee812b 0x1f7a04ac0950fc5) (w 0x149c264802d1336 0x142424e83490852 0x1f8c33e8b9513ca 0x2c443f78789061a)) (q (w 0x4ac04a85c508a2 0x4ac3f1402d8fc6 0x1a4468e87de8213 0x81e5e880cc8233) (w 0x15f4193cb590fdd 0x171427b82070732 0xf8c3f180270fca 0x81c084899a840f))) (q (q (w 0x1f8c013802d0232 0x179c6b486ba805b 0x2d640f784f705c2 0x1fbc2f68675133e) (w 0x1f9c334857d114a 0xc943c483790732 0xd43eb80270fca 0x4263f185c507b2)) (q (w 0x171427b8509064d 0x31ec3ef83d90f66 0x4663f185c5005a 0x46433c83c30939) (w 0x171463d87df012a 0xb601681090fc6 0x1f942e2857d0d69 0x1b6c3f78095004e)))) (q (q (q (w 0x9e01a87d7005a 0x2662016c3d9197d 0x10741da4035869a 0x256282843d0d7e) (w 0xed41dd80470721 0x171462387ec8213 0x81e60787dc8233 0x32ca192c3a318b5)) (q (w 0x142401143278cfa 0x119c5ca402389ee 0x38454643638fba 0x1db413787c08723) (w 0xd8c0408077116e 0x1f5a1ddc4670fba 0x12dc28f8d3d18e6 0x9bc4f2839f09ee))) (q (q (w 0xeac264801b18d2 0x1db406d84870776 0x13dc607440788ce 0xeec0328d170ece) (w 0xeec1c884068777 0x1f8a1ddc7e308ce 0x101e3eb813b101e 0xd8a22ac4fd11b1)) (q (w 0x36c0ed812b17ca 0x227c27b87e301c2 0x119c4058c7108ce 0xd14203836288f7) (w 0x227407980f501c2 0x19f425183bb0f12 0xbcc6bc436388ce 0xd8e1b1847b0fde)))))) (q (q (q (q (q (w 0x11ec3f78c130fc5 0xd8c3f680270fba 0x121405f84c686c7 0x241c5388bd2817f) (w 0x6c632881b08777 0x402203c6951775 0x8bc30341018d1e 0x3640b98482845f)) (q (w 0x10241b9447b8df2 0x25144f44037806e 0x1472204c3510b9e 0x7ec64d4415882a) (w 0x11941db42ad855a 0x18c438c449b88c6 0x104224ec65d12c6 0x19ac30c41118222))) (q (q (w 0x1244319855c8823 0x10bc5d044938926 0xe745a944c7874a 0x11c425c44fb8cf6) (w 0x12e616687f688e3 0x141633d83a316a5 0xef228ec46d12a5 0xef60bb800f06de)) (q (w 0x14ce0bb836f0aa9 0x25ea2bec4ed0d71 0x29422f3c37b04ea 0x130c1a4460784ce) (w 0x298c2f346078c0e 0x183e0a5867b14ce 0x19ec2ac847b14d5 0x29aa23dc6070c1e)))) (q (q (q (w 0x183e133899105b6 0x11ee23d80d90c0d 0x181e3e280b70f8d 0x1dd230bc2cd15f1) (w 0x33342a7412d825a 0x190e1a889468c33 0x12d622f84d10969 0x199c187860d0d81)) (q (w 0x134616386811702 0xf8606d80e107c1 0x714151c26d0545 0x1dec0408bc50526) (w 0x2362356c1910b5e 0xc44355821307e6 0x1aae61c8b35062e 0x348a35ac14b03dd))) (q (q (w 0x3484293852b099a 0x1b162978a088d77 0x1b26611821d1171 0x156a367c58b15d1) (w 0x52401c455b8db6 0x5260eb83e48073 0x13e20ebcd5b121d 0x10dc1e843e58b62)) (q (w 0x10de17f85e687a3 0x17a21adc67106b5 0x16f42ef44f98cbe 0x179e33d86288bbf) (w 0x10422f4c61f0d39 0x146c436461f8cca 0xa0e1f282828c53 0x10521aac5a106a9))))) (q (q (q (q (w 0x197435443e58ce2 0x14f629e860e882b 0x1bd20cbc25d032d 0x19ec2dc425d90ae) (w 0x183e32c874c8b73 0x2e22e3c5970b8d 0x184443540b98b42 0x11162d384448b43)) (q (w 0x1aaa08fcb49023d 0x67408e45a79666 0x20ec2c88876823b 0x21dc2c2886e8cbf) (w 0xdec1d788ba8ccb 0x52c0c880f905f6 0xbee2d287d281f3 0x1c5234ec58b10ed))) (q (q (w 0x3272354c73511a2 0x11e42af84150b9a 0x73a23cc2c70696 0x1415241cf8b7a) (w 0x168c41d40058d6a 0x1b5e00783488d57 0x16043c5848f194d 0xc2658abd0a6a)) (q (w 0x1bdc1d686388dbf 0x64c28a86f0875b 0x132c35585470dbe 0x117405b866b0f16) (w 0x1f720c9c0030b02 0x11ec3dd46ab88f6 0xf6a355c6ab0b52 0xf6e1eb86810ca2)))) (q (q (q (w 0x1a9236fc1d314b1 0x210a378c6830956 0x110c6e246f5816e 0x1be60f485448def) (w 0x182e3db860b0a45 0x2112381c0df0521 0x1c6642980b70056 0x1eda0a6c3f50299)) (q (w 0x3da3a6c419082e 0x30723c5c07d01c6 0x1f123d2c44f025e 0x159a3d3c7d30056) (w 0x6fa10bc217043a 0xebe0b68c2d075e 0x2afc34e89f305f5 0x3643ac47a98006))) (q (q (w 0x1b9e37387ab81be 0x1f6c69281f90065 0x1a723d8c7b50eb2 0x1f6e2c087b50ef6) (w 0x5a43d880930cc9 0x1ec62c087db02ce 0x1ed43d88ae70d39 0xbec00187a90b02)) (q (w 0x32437242fb8006 0x4ce03b81328d3b 0x264415786df03c9 0x11ac13586f311b6) (w 0x27044728758855f 0x1ed41578267156a 0x212c0d682fb1096 0x2f9441d46e585f6)))))))) (q (q (q (q (q (q (q (w 0x1ea6281806b0de7 0x1ea43ac8c890105 0xbec42588230716 0x4ec09280f310ca) (w 0x34dc292438b81e2 0x1d64264806b0a4b 0x193413583911152 0x49409d85030716)) (q (w 0xbec42580f101e6 0x1d621c5c6e510ca 0x4ca372c06f00ca 0x38c0798c631506) (w 0x20c25b8d168267 0x29242338031170e 0x4ec1c5885911c2 0xc607180f31b06))) (q (q (w 0x38c68a88f301e5 0x2e6c69b852a8107 0x264415782db0dca 0x20c13380f30062) (w 0x219407187b50266 0x2762018cd83024a 0x20e13380df01b2 0x212a099c88d1009)) (q (w 0xe2e01882af89b6 0x1b96098895f0fa5 0x20ec37286e718c5 0xa5c174838b0266) (w 0x216433a880504ce 0x4ce018884b05f6 0x201401880af1095 0x4ce09988830a12)))) (q (q (q (w 0xd4a1c5c4f71a8d 0x120423e845f08c2 0xbec0a3885886a7 0x244a372c0311096) (w 0xbc3ac46e784ce 0x1b943d580f08eb3 0x11bc3ac82868dcb 0x21923acc4a11a2e)) (q (w 0x2fe43ac41338266 0x216433a812501e6 0x212c372886505f6 0xe6c29247598062) (w 0x116c44f84a309ee 0x4ec09287ab0d3a 0xbec42c867509b6 0x1b9409988650caa))) (q (q (w 0x4ce3ac80311096 0x149a292c3290da5 0x219426d81331736 0xc442586e5024a) (w 0x194c2c28b5e8063 0x27a41fd89308267 0x2ed21fdc3510902 0x13843f6423d847a)) (q (w 0x1b9627b8d0a8d3b 0x12a3acc44f1a05 0x1a74350862f0d06 0x187422484470882) (w 0x1fb4328866b0fd2 0xfec31780948d3b 0x1fbc2bc89e90cce 0x4ec07687050192))))) (q (q (q (q (w 0xd5456c805b00ba 0x1f8c1b187df06a2 0x1f742cd85390fd2 0x1fb42e28653004e) (w 0x107449888f4812b 0x17441b187df131a 0xd540d28c9500ba 0x166c3f484490172)) (q (w 0x1fb42e280270fba 0x25604a87d70fc6 0x171205cc3630fbd 0x1f7a1aac7ed06c6) (w 0x2543b383550b82 0x2563f680270fba 0x17a41aac71115a9 0x268c353815b0d06))) (q (q (w 0x56e2e7859b15ae 0x1a0c10e81df0a89 0x2124476830f0c5a 0x91429f84190cb2) (w 0x166c2e781a5164a 0x1f643f48095059a 0x1124290815a834b 0x2c943ec87e90fc6)) (q (w 0x1f8a0adc59b012a 0x187420c815b0d3a 0x1a642cd80030a7e 0x1f7a0adc0950b9e) (w 0x56c3f0836309ce 0x1c3c51141df812a 0xe643f1844f128e 0x166c0ef86430fba)))) (q (q (q (w 0x1f7c04a87e70b9e 0x10ec0ad87e106c6 0x2542e7859b0c3a 0x77e33385c682b7) (w 0x2544353856f0fdd 0x1d9c09d82330b9e 0x6943eb815b048e 0x138404a415b812a)) (q (w 0x2520adc7e302b6 0x359c29f41a590fa 0x2ea41e4421d8b9e 0x18743ee870f033e) (w 0x1a145ab8b25069e 0x2840d289a30d06 0x6742da859b0fb2 0x4cc1a585390ab2))) (q (q (w 0x19642e78c3502aa 0x28604a815b043a 0x1d9c1238bed0fc5 0x2542e7859b0142) (w 0x2862008556812b 0x1f92099c43d0a55 0x6643b64155812a 0x22dc1748d1282b7)) (q (w 0x1fb43f78813144a 0x1fbc3998509004e 0x21d20cfc7e3033a 0x1f7c0cf87dd019a) (w 0x132418c40cd8fc6 0x3841b887dd0916 0x19340cc876d05f2 0xba44d982970526)))))) (q (q (q (q (q (w 0x199c33d8c2316ce 0x1fbc3f187e10a02 0x14d41b185c50fda 0x3ca066c155019a) (w 0xe8c3b680751986 0x24c33d8b4b04ba 0x24e06687bb0322 0x6440aaca4f0525)) (q (w 0x1fb43f080cd0f76 0x24e3f780930b8a 0x3362d681690ef5 0x151431682cd11d9) (w 0x67e2e287ed0b9e 0x6962dc86cd094d 0x59c3b6819f0746 0x32ac3eb867b02a2))) (q (q (w 0x1ab440480930322 0x1e240668ac70fca 0x69633d81a4833f 0x1d40de81bb1189) (w 0x1ab40d283a30eda 0x192c137819f019a 0x24042ac86bd1246 0x1e2401981910526)) (q (w 0x280c0de41bb8126 0x1fb4486876700f6 0x1f940cf81bb0b8a 0xcc35687dd019a) (w 0x1f5c48082930f12 0x9b4137864b1956 0x24c2ac86bd1246 0x2543dd40338322)))) (q (q (q (w 0x331c22840cd8066 0x1a5c4a4419f999a 0x102c13241bb83ca 0x204c1b384b10a9e) (w 0xcc2d585c50e66 0x87606687e50a6a 0x126c1db850d0921 0x1db41a580b50432)) (q (w 0xf64209823704ca 0x15dc1bc8199074a 0x19ec3ec87e918c2 0x204c29a87bb0126) (w 0x19ac2e280330d56 0x29fa11bc7e10fba 0x15c46558c0b0dc2 0x87404982370b8a))) (q (q (w 0x22aa11bc0cd0fca 0x1a543eb819f048a 0x11ac4d98d3d0376 0x204c3dd876d04de) (w 0x1e2404980330d56 0x6640ca817f043a 0x14d433d82370afe 0x67a12ec0cd0fca)) (q (w 0x1a5434b819f82ea 0x34f437042658f12 0x17140cf85e704da 0x65412e826514fe) (w 0x204c33d82370afe 0x14d4019821d0d56 0x67e04980cd0fca 0x67c23484b70915))))) (q (q (q (q (w 0x3841b882650db2 0x1aac409809304ba 0x15fc0ca8033043a 0x1f9429a867b046e) (w 0x342c3f1419f819a 0x1324393425d89ee 0x19fc34b848b02ea 0xdc412e86d90c8a)) (q (w 0x58a12ec6510f12 0x69c02f805d1a72 0x1f5c0f382450342 0x9bc2358d3d0376) (w 0xf8412e876d016a 0x5fc0ca8199033e 0x1f643c482370afe 0x1fb43dd80930cf6))) (q (q (w 0x204c3ee85350b8a 0x1f94019821d0d56 0x179430c4163819a 0x1db44d9869508a2) (w 0x14d433d81990ada 0x1f8a0cfc0930bfe 0x32ac3eb82450a22 0x1eec3c481bb033e)) (q (w 0xcc35588130a6a 0x18042f680cd0fca 0x8743ee809302c6 0x11ac0ad829c833f) (w 0x204c33d819f0c9a 0x3343f2821d0d56 0x102c39f419f8066 0x317a0d0c3710a9e)))) (q (q (q (w 0x11a422881a10ada 0x1aac40985350c9a 0x67c01980cd0fca 0x87404981630bfe) (w 0x67c07083710912 0x1f9410e86ab1026 0x22da066c033019a 0xe6418141638c92)) (q (w 0x1f941b585ab0a6a 0x1eec3ee8027012a 0x15cc36c419f8066 0x332440e41a1894e) (w 0x87c32381750342 0x1e2469e8d131956 0x1f9429a80930cf6 0x33401987bb012a))) (q (q (w 0x87627b8ca4812b 0x78c36c868f0dc1 0x112464a85ed043a 0x24c0cf85a90cf6) (w 0x1eec04a87d7019a 0x1f8a04ac7e30066 0xd920cfc4f71ad6 0x87606680950f12)) (q (w 0x1f74013819f0fd9 0x13dc3f1813117ca 0x56a0cfc7d7043a 0x24c69e8cab04de) (w 0x33405c819f012a 0xc0409487d6812b 0x1eea05cc093012a 0xba418087d712be))))))) (q (q (q (q (q (q (w 0x2e40498033012a 0xcc64588848067 0x2562248c188127 0x9c3ee87e30262) (w 0x1fb2049c0930fda 0x1f8428185c519c2 0x24e04987df06c6 0xb3405cc5a70a59)) (q (w 0x24c3f140cd89c2 0x148c1f986a08127 0x123c08c415b89ba 0x8c01382068233) (w 0x1d620cfc0930fda 0x351a0cfc19f09b2 0x87618082079a26 0x1f8427b85090fde))) (q (q (w 0x8de04987d70232 0xd8c3ef84d91371 0x8de11b81190fc2 0x1f9c38283bb0fdd) (w 0x9c34480930fae 0x8dc3f680230066 0x24c3eb80bd0126 0x1f841b187df033e)) (q (w 0x28fa011c7e30232 0x112463a402789ee 0x112426c85ba8067 0x2f62eb87ac8127) (w 0x46622084ff0a45 0x101a0cfc1370199 0x7b404c423787c6 0x209204cc6150c36)))) (q (q (q (w 0x34343d9425d8866 0x2c4201809084cb 0x2460e98251045a 0x348429581eb19fd) (w 0x224c5a08aef1632 0xbcc09883151532 0x9d613a8022845b 0x2fd214ec2df0045)) (q (w 0x1a5436942df8182 0xc3e31f853c8607 0x1aa218cc02b0de9 0xd3e44486c10842) (w 0xd8e1da8a0b0c35 0x10921d2c3250691 0x36c1a443b791d2 0x104e1338c06880f))) (q (q (w 0x106642c82fb1095 0x2e8a11bc519046d 0x183a20ec4a708b6 0x353424644218992) (w 0xd22219c4c90d3e 0x11664c8399008a 0x114633a85191921 0x7f46808cbd0691)) (q (w 0x122e5b989c883fb 0x42a286c0d918c5 0x12bc1d7410b8102 0x12be1378348875f) (w 0x2ddc17c87c1172a 0x32a41a4452188ce 0x151665e876b141a 0x16044a180f91599))))) (q (q (q (q (w 0x153e367800281f3 0xf122b6c2631b11 0x6c22b7c057009e 0x19a4429457185a6) (w 0x13c14945738cd6 0x169e5fe883c8af3 0x13644a885090c15 0xebe1d7868c8b83)) (q (w 0x171617a82f711b1 0x1c0a2f2cc990335 0x17940ea417182e2 0x179e18684a68bcb) (w 0x20fa2f4c78f109d 0x34cc138460b89b6 0x181a138c7c710a2 0xac18c8a9f02b2))) (q (q (w 0x9c632b871904e2 0x115a18cc31910a1 0xdbc00744578856 0x183e3188b8086df) (w 0x10ca1f3c5cf07cd 0x56456b87f30192 0x100e20184568867 0x18a222bc9c311b1)) (q (w 0xd222ffc5ff073e 0x99c06f80d914a2 0xb2e16587168c33 0x2712314c60f04fd) (w 0xbfc53244218842 0xd240cc89008c87 0x196449d4653874a 0x1bc406646898b9e)))) (q (q (q (w 0x173c32c8b50819b 0x1a5e5bc80228cb3 0x1964204847700c5 0x8a031c5990b9e) (w 0x2b7401144098916 0x261401086888917 0x28e453640218b9e 0xe7451c83c88b33)) (q (w 0xfae00783ea873b 0x19663de82cd0fa5 0x6600c80150dad 0x1a763fb80b70ff1) (w 0x6200ac01507d5 0x1cc41f5c4eb09da 0x18722ffc14b0bfe 0x23621f7c81707de))) (q (q (w 0x2fc243469f88be 0x8a05fc69109d6 0x149407b44eb9b06 0x2a0c1e5840f0c7e) (w 0x2e1a207c36718ce 0x1f1a292c6450d2a 0x342c27b8503043a 0xac30346918f86)) (q (w 0x136c3e246958f8e 0x1a5428c80a518f6 0x1f4a34ac55b0236 0x1a46348869509c2) (w 0x1f1234ac26f1a79 0x2a7438d46a99336 0x19dc6558d3d1b5e 0x87427b86a908ce)))))) (q (q (q (q (q (w 0x146c05246a98256 0x296354821d0a32 0x2943e386911889 0x2362052c7c90faa) (w 0xbdc089874d096a 0x149c291815b03ea 0x1a044a8888917aa 0x142432a8b1909b2)) (q (w 0x246405241138cce 0x4ac57580a482b7 0x1f1a0fac7c909c2 0x7d423a87a70a42) (w 0x12d61c98ca283eb 0x1e142f3846f0e91 0xf8c21a842b176e 0x7842ba850507b2))) (q (q (w 0xe6433e80a50d7a 0x51c54e416382c6 0x78628480a4828f 0x148c2648147090d) (w 0x7d43e1844903c2 0x494608414788ce 0x7d43e180a5028e 0x1f1400187c6828f)) (q (w 0x199c284822c83c3 0x148600187a6845b 0x3092258c3670961 0x13dc48345758cea) (w 0x1a4609d80f08bcf 0x8a099c4ff0265 0x2b4c13f426b84d6 0xc4418b8213119e)))) (q (q (q (w 0x1aae26685268d53 0x1ab62fb8b3d0c35 0x1b0643d802b108d 0x2782366c2e9023d) (w 0x7cc53a46d78b16 0x2e040f485c883e7 0xb0c32b833d062e 0xee2d6803a867b)) (q (w 0x126c1d680bb092d 0xec41d986e9042e 0x1ab42228dcd0a7e 0x7342fb8b3d11a2) (w 0x108c34086510b52 0xce402f805d0cce 0x7362d482a08177 0x25440e684e907b5))) (q (q (w 0xce421180bb126e 0x2f40cb87128177 0x142c63286c90762 0x199c05d83d508c6) (w 0x59401140bb80be 0x5961448022817b 0x8a0e6c28d0045 0xa2c01142178536)) (q (w 0xa2e16b80228513 0x8a146c2dd0045 0xa3c01140e381c6 0xa461488022851f) (w 0x8a06cc0d90045 0x37c01140dd81ba 0x396072802281bf 0x8a0b5c16b0045))))) (q (q (q (q (w 0x9a4011426784ce 0x5b60b6802284d3 0x8a0b9c1730045 0x9cc0be417782ee) (w 0xa6e171802282fb 0x8a150c8a90045 0x2a0401142d792ea 0xb8e515802285bb)) (q (w 0x8a1d8ca3d0045 0x264401143b39492 0xf6e4e0802287ab 0x8a154c2a90045) (w 0xb3c01142ab8556 0x125e5be8022859f 0x8a24dcb470045 0x1294011450b9506))) (q (q (w 0x17264568022894b 0x8a374cc810045 0x237c01146f596e6 0x1c3e64180228e07) (w 0x317238dc73d0045 0x2ecc011472784e6 0x1cce61580228e63 0x8a241c4830045)) (q (w 0x33ec011473d91c2 0x6b60d680228e7f 0x8a3a6cd010045 0x298c01147679762) (w 0x130e26180228ed7 0x8a3b6cb8f0045 0x1ca401140438086 0x1d163a280228e53)))) (q (q (q (w 0x8a082c1050045 0x107c011468d8d1a 0x1dee4668022883f 0x8a0ebc1d70045) (w 0x346c01147899aaa 0x12b625680228f1f 0x8a043c0870045 0x45401147a98fe2)) (q (w 0x5e61398178822b 0x8a312c6250045 0x10dc01147ab91b6 0x73e13981ce886f) (w 0x8a29ec53d0045 0xef401145338a66 0x4461398110877b 0x8a23dc47b0045))) (q (q (w 0x1b9c011478b8f16 0xc601880228dcf 0x8a3d6cba70045 0x20c0114287850e) (w 0x1d063a080228107 0x8a209c4130045 0x7f401146198c32 0xebe1d7802283fb)) (q (w 0x8a07cc0f90045 0x5c4011430f861e 0x1436286802282e3 0x8a085c10b0045) (w 0x9cc258440f881e 0x8e01d802284e7 0xee28b850f0b89 0x1c541dc837f0ddd))))))))) (q (q (q (q (q (q (q (q (w 0x1a9c34287770c26 0xa413d44b18d4a 0x168c08e402981ae 0x184e50e885a8b8b) (w 0x3fa3d8c9370ae1 0x189c57644bb8976 0xaee15d82ca8c4f 0x1161cc8c8f0089)) (q (w 0x1552165c4671621 0x123432480e102f2 0x3844d74179890a 0x18a632e8628891b) (w 0xcb20f6c1ed0df1 0x96414e813b03ae 0x210441f87a50ee2 0x1be6169841483af))) (q (q (w 0x73217dc0b705f5 0x199c35747b58c82 0x80633182008f77 0x103a3e0c4d9109d) (w 0x38c29286e905be 0xb7c683882e85bf 0x38c078813b0ee6 0xa7442c82e7035a)) (q (w 0xb7e3cf8275109e 0xcb2173c68b105d 0x2162128c2510276 0xcb436d8125163e) (w 0xcac275432f865e 0x113c19782250da2 0x7bc0f282510ee6 0x5cc3238269109e)))) (q (q (q (w 0xb7c14882890ef6 0x6a2112c0e30f3e 0x91c41780610b4a 0x6a6071829102a2) (w 0x1d2c04b809104a1 0x319c0d487730276 0x1934134875d03ca 0xa243d5817702e6)) (q (w 0x1f1c071879f0522 0x213a048c7f9035a 0xad4112861309c2 0x1fe4048829d10b2) (w 0x18fc3268bde8123 0x3224633875d012f 0x132419080f08353 0x1dcc2258097090e))) (q (q (w 0x1fe4078884f0276 0x112c3b94097905e 0x896092813b0a5a 0x121c264884f01e2) (w 0x20bc04b875d08d6 0x20ba04bc7f90352 0x34143b941a9844a 0x2c0d480f70e96)) (q (w 0x6a6417848d0992 0x113c29487471a19 0x3dc092813b0ee6 0x123426481a900ee) (w 0xdc4244864d0c7e 0x25e04b87f9109e 0x1bac1638479177d 0x34bc29641a989b2))))) (q (q (q (q (w 0x85c33b885a84a3 0x9a665082e905e6 0x213a16fc6b10bd5 0xad4048826984d2) (w 0x24aa048c0e30936 0x5cc167885b048a 0x4a434687c705ae 0x213a0b9c2b50f3e)) (q (w 0x9ac14442cf845a 0x5ce0b982688643 0x136c16e881910b5 0x5cc3fc884f107e) (w 0x82c01f41738122 0x28720bac1750aaa 0x1ef43ea8521058e 0x18d4485420b8f8e))) (q (q (w 0x54420a827d10ee 0x195c01585eb0aaa 0xfcc04e85de84d3 0x36ec31a8a7505e2) (w 0x9146de8a1d192a 0x214c3fc85ef0ac2 0x15cc32b853904d2 0x9a616287f8813b)) (q (w 0x54416286f91009 0x9a401585eb0aaa 0x176a04ec4c9013a 0x27442d80ef0056) (w 0x160426484750416 0xf4c63f83d906f2 0xf841a2864902ea 0x16ac2188397085e)))) (q (q (q (w 0x8541b383c5079a 0x19142338c890796 0xac060409d8296 0x119c04e830b012e) (w 0xf141cb83e118fe 0xd9c644814b0796 0x21c16f828e812f 0x31fc0ba809702ee)) (q (w 0xf641cb83e1068a 0xf2c1e286490c9a 0x21e1b38c890296 0x196429384ff0199) (w 0x25e32887c70f92 0x21c1d4856f1201 0xd9c1e683c50b56 0x32240a583cb08ce))) (q (q (w 0x2761ff84f2810f 0x2192007c427001d 0x33642c877f0f4a 0x5d6234809d010d) (w 0x9fc40f86351675 0x2184169817783e2 0x82e32b87c910be 0x1c92147c2390a91)) (q (w 0x82c16fc2d309c2 0x133c64f432b8ae6 0x5dc14782bd0b76 0x21dc43281f1110e) (w 0xcac43d88590fa6 0x16042d580410ae6 0x31fc13983470192 0x116c19c81751ada)))))) (q (q (q (q (q (w 0x52c043843b08ce 0x520bac6571912 0x22cc1e48401084e 0x11a432483670b62) (w 0x21c644814b0796 0x1c9c49f800e84e7 0x15f2007c6490792 0x541f5840102f2)) (q (w 0x3ba00ac4690c8a 0x1fe430d86db0bde 0x1dcc09a8247104e 0xac38c85e90f8e) (w 0x19242aa846708ea 0x1f1c3618772826b 0x24bc077802b0e32 0x18fc23a8555026a))) (q (q (w 0x1dca09ac4670c92 0x5e601587c70a26 0x114c21481350b9a 0x16042d580150856) (w 0x119c1b38175001e 0x52c043843b0796 0x3e1398c8908d2 0x1ba4048802b0139)) (q (w 0x11a42338087001e 0x2d0c2f7885a801f 0x91c15a82690c36 0x1f1c3b985cd02ee) (w 0x304015871902f2 0x10ec1ff8b1d08b2 0x216200ac6570ae6 0x1dfa043c84f05be)))) (q (q (q (w 0x2192048c2df0eb2 0xfac04881358416 0x132400a83c5072e 0x2c3200ac5730082) (w 0x4945ec409188a6 0xf1402a80aa82eb 0x21c09a81751052 0x15cc00a809107d6)) (q (w 0x10426480c90672 0x16ac63e401580d6 0xfac25b809c80ab 0xe6c25a849f078a) (w 0x1b3c00a408780d6 0x29c0e24015810e 0xffc02b845901ea 0xa0c10a83c90182))) (q (q (w 0x319c1d880150b62 0xd24043806b00aa 0x3c61784e31912 0x1c7c2ab400f86ce) (w 0x15632886a0802b 0x1f4a043c4370525 0x1ef409b87bf012e 0x2463e984e10f92)) (q (w 0x1e9a04bc25f11c5 0x3c51840a785f6 0xc2c0484175977a 0x5e624787c90056) (w 0x1ef405286811241 0x99c3c482b502f2 0x5e63e480a70ca2 0xac0bc815b0121))))) (q (q (q (q (w 0x29e3e4848f014e 0x331437f85cf02c1 0x3443e487cf1942 0xb1c16f8415179a) (w 0x1a9431887c909c2 0x19443e484e10abe 0x246405287bd058e 0x12dc63440d18f92)) (q (w 0x1cf434c815b970e 0x1f1c23380d101c6 0x105c67040d1814e 0x1a94341852d033e) (w 0x8b20cfc4e102f3 0x315a105c7bf0f9e 0x82c3e442158cae 0x1f1c08b8be484d3))) (q (q (w 0x1f2409b87c3014e 0x45c0a387bc822f 0x45e05387c70f92 0x2fa0a3c4c91031) (w 0x15d41cd830d0a32 0x3443e988c10f0a 0x29c3e38467022e 0x7d413487bc814f)) (q (w 0x29e05387d5022e 0x112422383f90719 0x162c2f7861518a6 0x1ae44ab829c817f) (w 0x1343e480bf0b9a 0x10941db867f0c5e 0x1efc3e7858b17a6 0x2fe33680a70f8a)))) (q (q (q (w 0x1ef2068c04d1a75 0xbec3e980bf140a 0x2fe05387c5147e 0x2fc05280af0f79) (w 0x2fe3e480a70f8a 0x11ea08bc2f118dd 0x1f3405387c517e2 0x366c3e441f5817e)) (q (w 0x3022134c7c30f7a 0x199c10f8b6705c2 0x7d43e98269014a 0x7d605f87cd0f0a) (w 0x29c2d581630c0d 0x199c3d7847282c7 0x9a60b187d3014a 0x13644a886090d7d))) (q (q (w 0x1a0413481e10f92 0x29433381630fa6 0x1f220b1c0a70f8a 0x24605386070122) (w 0x10ac01780a108b1 0xdac5db83c90286 0xe741fe8598805f 0x14d44f2802f0e92)) (q (w 0xe6423986790b56 0x1f340fa81630122 0x2f443ea402f817e 0xe643e4802f045a) (w 0x7d40b187bd0122 0x1efc3e780bf0f9a 0x1f1406187c8805f 0x2943de847b014e))))))) (q (q (q (q (q (q (w 0xbc28487c88123 0x189a048c0910143 0x17bc33686ad190e 0xd3422183b4817f) (w 0x7d606a820082c7 0x9a6287851707ad 0x29dc18a42738e2e 0x33643e48139115e)) (q (w 0x4e621d81430eca 0x1b842f081110779 0x19241c9830d1776 0x11b43c2813906d6) (w 0x19d405287bd0c8a 0x2443e680a10faa 0x4e4647802f09ee 0x19d401784f706d6))) (q (q (w 0x191405287bd0faa 0x2443e680a108da 0x24446383468123 0xbc27b878508de) (w 0x24601784f71a8e 0x1ef4048888d0f85 0x1f1426d80a1014a 0xba048c7c9014e)) (q (w 0xbe04887c70fd6 0x10f4291823b04b5 0x58437d86ed0e22 0x6a420a80350b02) (w 0xf1c31786830d0a 0x35c163865b0a72 0x18c45e640918dd6 0x24616383c70122)))) (q (q (q (w 0x2943de84c907bd 0x1f24224802f0d7a 0x35c6d540a18f86 0x2b640848461008e) (w 0xd3401a81630902 0xca01ac4490cc6 0x1f543e187c90992 0x2562019c02f0142)) (q (w 0x155406a804782a2 0x1d2420584050a66 0x231c6a4864909de 0xcc3e28d4708a2) (w 0x29c01784f10c0e 0x82c3ea899b09ee 0xce09b80a70f8a 0x1ef40528147005d))) (q (q (w 0x1052017c7c90066 0xb1c2af8bbf0a82 0xbc4a1403389b2 0x29c24781e10143) (w 0xde450c89468223 0x19a41e68da90696 0x29c3e287cd0b6a 0x28421d802f0f96)) (q (w 0x2bc27b808d00fa 0x112422787c30eca 0x1f1426d81370a5a 0x1f2408887c7014e) (w 0x1f144fc87c8805f 0xbc3de80a5014e 0x1f62d482b2805f 0x852050c5e10031))))) (q (q (q (q (w 0xc3c15040a58192 0xbc468f40a781c6 0x232c51f8dcd1b76 0x44634089630bde) (w 0xba089c3390225 0x290413e41398d1a 0x35c06781610712 0x2f1c22a40d78dfe)) (q (w 0x2b9469541438d76 0x984131815702ee 0x9fc13d862b0c6a 0x161c27c41478b2a) (w 0x5de4c9852c82c7 0x216a0f0c4e1055d 0x15ea105c84d016e 0x1dca131c57713a2))) (q (q (w 0x13ba141c771016e 0x2fd2147c3d907c6 0x1b6c34782110ab6 0x14ac08385228423) (w 0x18542f686d509ee 0x32463f882f0892 0x158c2f68cea8543 0x9fc53d86350306)) (q (w 0x83c15a881110aa 0x24242b98719054e 0xabe32b85a50f3e 0x226c2e682a104e1) (w 0x84415780d5107e 0x1e7c170890903de 0x169442786db033a 0x229c2ad83ea8423)))) (q (q (q (w 0x253c08d42718422 0x8445a188a70816 0xb743fc421184e2 0x1dca150c85b04e3) (w 0x1af409d8d0d1882 0x20bc3c5883e855f 0xabc35e8c1304ca 0xc2c1508b890ee6)) (q (w 0xe6c61242a1909e 0x142c2528343055f 0x4540d6800f0f1e 0x219a159c4670766) (w 0x219425b86d30496 0xa7418d885d09e6 0x1bd407b87ad0f6a 0x241c8803d0d2e))) (q (q (w 0x132423380e3172e 0xacc39e83b3080a 0x12ec387403d8542 0x45437a83430516) (w 0x92e07183b30e7a 0x12dc3bd829d09e5 0x3cc0288d17184a 0x1cf41d9840501c6)) (q (w 0x92c1b8803c8567 0xf615083b30566 0xba125c0df01e5 0x287443341c7838e) (w 0xf9c2e2885c85bf 0x20c43ba803109ce 0x1dc037802f053a 0x2c125818b05c6)))))) (q (q (q (q (q (w 0xa22005c03d1082 0x1d343b0418b853a 0x19d4181424b8016 0xbc4450886685e3) (w 0xc6c19480ff0982 0x139c14482b50516 0x1c3c42086550496 0x364135818b0062)) (q (w 0x2c150803d0ec2 0xb0416a82728017 0x28743db8dcd017e 0x1a042738655089a) (w 0x127a05fc5ef0b16 0x2fc418839b004e 0x4ec3ba88610672 0x9c329885e804f))) (q (q (w 0x4642080090022 0x18ec016894f0e05 0x5b43d44027893e 0xee442e8061005e) (w 0xe8c0288057131a 0x168c226801306f2 0xc8c24b40579062 0x210402b8027804e)) (q (w 0x12d43b140578d7a 0xe6c00484ad06ee 0xe6c013406180d6 0x1af4008803100ae) (w 0x2d0a008c13b0eea 0x15e14e85c90816 0x2c00882dd10cd 0x2172008c03d0542)))) (q (q (q (w 0x167442f802f0046 0x22c2011c5910b52 0x5b401740bf82a2 0x32405f82d682db) (w 0x10dc027885d01da 0x20c400980230dce 0x4424b8841197a 0x46150803d0016)) (q (w 0xc40f784e705bd 0x4415a829d051a 0xf41508841092e 0x12c2005c00b0026) (w 0x9d400b820f01a6 0x13645a68289056a 0x21fc3dc80b504d6 0xce43ad884d107a))) (q (q (w 0x9ac0e640118ca2 0x2dec008401781b2 0x169408281510346 0x4406c81d48023) (w 0xba414682e30f12 0xdec17f830102fe 0x245413386e7092e 0x1b9a008c05b005e)) (q (w 0x1792008c011009e 0x2454373849705fe 0xa84008807700d6 0x16d447840118016) (w 0x37c07180830c32 0x19f424b80f3086e 0x127a011c2a1122a 0xa340b8403d933a))))) (q (q (q (q (w 0x8e0088022809f 0xf205ac3990079 0xf605a800d117a 0x125a05ac3dd0015) (w 0x36406f875b0602 0x19f4041841c817f 0x4e00980c90ca2 0x2fa069c43d0b75)) (q (w 0x2c15080130b82 0x1384345882c8027 0x2c05a801301c6 0x2dec42640138046) (w 0x2d624b830105d2 0x2d439e846702b5 0x4ec0bb40b58d32 0x136407b80bf824a))) (q (q (w 0x170441e40b5816a 0x8c00980b4820b 0x4600582a10022 0xa7424d8083004d) (w 0x26aa009c67d0a86 0x2c011c5bb1032 0x364135818a804f 0x2c26d80268107)) (q (w 0x2d6609882c804f 0x9c159884d0566 0x3ba0adc2a10016 0x1bd414883b3016a) (w 0x2c150815b0e36 0x9c0088031053a 0x38c1598408804f 0x7f414e8013016b)))) (q (q (q (w 0x4401882a1004e 0x1ad402783648027 0x644a78237160a 0x1b6c2e48057051e) (w 0x150c05a80130cea 0xa840088031053a 0x644a78c908023 0x6b42e48057051e)) (q (w 0x180c1d340138cea 0x19d436c84a70c02 0x9c26280fe804f 0xa2c13a831d0412) (w 0xd24387846f0296 0x7bc196402783fa 0x9c14880bd036e 0x1384076806900ea))) (q (q (w 0x52c20f80130062 0x3646a08348804f 0x5da013c02701be 0x37c01e404f824a) (w 0xf6631850d024a 0x1384013813b009e 0x4415080130062 0x41441640138016)) (q (w 0x136c609884c804f 0x13c26d882c809f 0x15e0d681fd009f 0x127a027c1ad009d) (w 0xd2445e8061005a 0x13c631806181be 0x78404180570276 0x182027c14b035a)))))))) (q (q (q (q (q (q (q (w 0x6b40fe8c630276 0x13c01180830296 0x264c02785ba8047 0x2fc19b405784b2) (w 0x9c095814280c3 0x1a9c34285d50bae 0x83c328841b0d4a 0x15c03082b504ea)) (q (w 0x13c0a581ad0672 0x8e01180310dba 0x13c011803d03f9 0x2c15080110026) (w 0x4606c83208017 0x2102009c8bd0945 0x78429340238a06 0xf62d28002804f))) (q (q (w 0x1de2027c1150f35 0x194427086a70232 0x29342e7885c80af 0x2322030c2470b8a) (w 0xc2c08c33075e 0x210413a86430f46 0x99c24d800b0f46 0x213433b87448107)) (q (w 0x3e40018a1d009e 0xc415a800b0e66 0x15a05ac49b053a 0xce40278275041e) (w 0xa74018800b056a 0x2d4017803d0936 0xc4005808309c2 0x3ba027c49b053a)))) (q (q (q (w 0xad42708a1d05ba 0xa74018841308ea 0x154a041c49b009e 0xe0416e88670bde) (w 0x1a2442e800f1062 0x19ac2098151056a 0x217c0d681750016 0x13c08a82750c86)) (q (w 0xa74018808304ce 0x153c426404f8936 0x210428089e08107 0x163c16e80830006) (w 0x2c2ac804f01c6 0x164c0014083805e 0x2fe0d9800a816b 0xc42e382dd1099))) (q (q (w 0x2fc42381d71086 0x123c19c80830216 0x19c427a804f01c6 0x1d4442640838016) (w 0x2104041828505ba 0x2fc005804f01c6 0x13c0648a3a8107 0x2e005845d05f6)) (q (w 0x2942034c069005d 0x20c42280bf84ce 0x13c071800b0e36 0x2cc216809e8017) (w 0x4ec0e982570292 0x2b24359404f80de 0xb4c27086a680df 0x13dc5f2883c8107))))) (q (q (q (q (w 0x27e4338c69172a 0x75433a8daf1955 0x304c41d40f9801a 0x5a40de40ff944a) (w 0xd7426580ff026a 0xba41bd82ff063e 0xce430f8cf50526 0x3d4020800d0016)) (q (w 0x12141ba80f30192 0x22f428f8d29097e 0x309463684f7005a 0x3e404f84a11b5e) (w 0x340ea80f5024a 0x76c192867d113a 0x70c017400d913a 0x3e6098812c813f))) (q (q (w 0x236207fc68f161d 0x4c41618da7165a 0xbac58088d8820b 0x14b41888441088e) (w 0x42e121823b0262 0x58a08ac6f10d55 0xbec360412d87f6 0x52651782fa826b)) (q (w 0xb620adc58306b5 0x170c0e741718c82 0x5de32e823e82eb 0x1fa0c5c51b0119) (w 0x19bc364407f8d1e 0x6b62c78b3a8347 0xd920dbc8570f2d 0x2402741c38296)))) (q (q (q (w 0x73e19d8354809f 0x29a0eac2c70c51 0x19cc13140a78016 0x53e32d814e83af) (w 0xeda0d0c6730341 0x17542d041db8cda 0x8de338849283df 0x18a11fc5d107dd)) (q (w 0x10cc21040638cba 0x99c1ab82da8497 0x94e129802e84b3 0xba12ac255005d) (w 0x2f4017416782ce 0x936126802e817b 0xba131c5ad005d 0x16bc01742738b62))) (q (q (w 0x93e127802e850b 0xba03dc07b005d 0x1d401740818102 0x1c6038802e80eb) (w 0xba033c067005d 0x5ac017406d80da 0x6d60da802e82d7 0xba0c4c189005d)) (q (w 0x5a401741918322 0x5be0b7802e82d3 0xba03cc079005d 0x6fc017418f831e) (w 0x6f60de802e837f 0x66a017c1c5005d 0x6740bd419b833a 0x446336811082f7)))))) (q (q (q (q (q (w 0x2bda0cec5bd069d 0x6442bd41c5899a 0x1fd400787f68513 0x19dc077428b8ffa) (w 0x11e0648046851b 0x1e82075c0eb038d 0x99c3c4429d8c1e 0xa2633d82888543)) (q (w 0x9f414f86370205 0x8de1c082368207 0x9f603a83270691 0xdea14fc081013d) (w 0xace04f8c5f02ce 0x22412a80710165 0x2ce0c7834880e3 0x32ac69e86470341))) (q (q (w 0x88c14941a19a26 0xdac23f42238312 0x32cc1a442c182de 0x6d603a8069036a) (w 0x1c5216ac1911451 0x135449b42d99556 0x3c216ec571143a 0x2ec39142df81b6)) (q (w 0x192c66a40bb8002 0x644149829905d2 0x145433382e38cf6 0x1bbc02f81a685e3) (w 0x3a415b82c30dc6 0x45c1228dbd01ce 0x45e28a82f31222 0x1c4c38480bb032d)))) (q (q (q (w 0x201434081a3137a 0x2c641ca81170ad2 0x199c24786bd0a2a 0x17c39140bb8b46) (w 0x638481970002 0x200c10f85f7142d 0x2c641ca8001088a 0x2ec0a586bd0a2a)) (q (w 0x199c211833905e2 0xce43d840018b46 0x2c640d188b90bea 0x20ec333805f8a2a) (w 0x1af40c9882d0056 0x34b41c784908177 0x17d439780bb08c6 0x2c6445c81a30e26))) (q (q (w 0x145441b8667137a 0x20b4015883b0d02 0x600086bd0326 0x108c19c82d305b9) (w 0x20d451282f505ee 0x123c38c88770a2a 0xac41640018002 0x17bc3db833f1076)) (q (w 0x600085150366 0x5dc13f802502c1 0x1bf40e882bf04c2 0x2ee0b781be804b) (w 0x92a08bc1670379 0xbcc26841618b9e 0x65e034800c8327 0x119c6128c6d0441))))) (q (q (q (q (w 0x2f446a141d18cfa 0x1cc431287608443 0xade2cf81608497 0xc9c47183070335) (w 0x1ac1a48c9904de 0x1ae07980770102 0x244a161ca7d10b9 0xadc42e42dd8322)) (q (w 0xbce463819a856f 0xc346a1851b093d 0x17fa181c4510f46 0x11445c341418282) (w 0xc9467b87fb0282 0x29743a1414188ce 0x32ac69e817f0c8e 0x34f2186c3010cee))) (q (q (w 0x66c14a430f8c8e 0xa845ef83db0dbe 0x38c005867704ce 0x219415580fe852b) (w 0xba402c8cdd0d96 0x1dac10b82290336 0xf6433a87a30eda 0x97c62c42ab8606)) (q (w 0xc6e1628af88607 0x38a155c3330555 0x8447680c912fa 0x3c403d813c863b) (w 0x1d46c2431f81e6 0xba418182968643 0x4a181c6750622 0xa440b280df0c9a)))) (q (q (q (w 0x63c65540118022 0x21740a886888027 0x17a4432800f167e 0xc8e06d802082cb) (w 0xf341e2856b1b9d 0x2fd4047845903a6 0x4ec18780c1081a 0x3dc6b68369007e)) (q (w 0xc040098cf70692 0x20459f81650646 0x2c2f4886505a6 0xb0a047c00f10ba) (w 0x6dc12981c704e6 0x5fc0c483790072 0x4c65584a31a7a 0xf1201cc67500d6))) (q (q (w 0x31ec1b08485013a 0xb2c2338bd11a86 0xe6429b847081ef 0x3c5b1826b170e) (w 0xe6c39f88bd0ece 0x19d43d184a501ee 0x88207bc2cb08ce 0x5961658361077e)) (q (w 0x3dc0b282af0495 0x5fc36340f78cea 0x17bc1dd83f109ee 0x2465a800c82cb) (w 0x119c0cb422188ce 0x9b415940098012 0x94c126817d03ca 0xa140c8802f013e))))))) (q (q (q (q (w 0x22dc0c8890082fb 0x92e21789fe832f 0x9ae06f816b0521 0x9f2028c0511849) (w 0x89c0cd42af8322 0x89e1378327052e 0xa4c14c82a3005d 0xa4c0c481e48547)) (q (w 0xa9616d82a504da 0x123c2f4843910c9 0xb0e0b684828567 0xb2e15982f110bd) (w 0x123c2f4815510c9 0x2c4e587fa82ab 0xb6e24785e910ca 0x167c001884102c2))) (q (q (w 0x123c2f488650596 0x210400780008597 0xb6e28a82db1116 0x9bc38a801d0ec1) (w 0x39c10f829703ce 0x5540cc82db01d2 0x68c58c87fb05d2 0x205428a8a55144e)) (q (w 0x19ec34088610f46 0x17a443282b310be 0xb2c42e866b091e 0x39e03d80ec803b) (w 0x32407181491081 0xad411d831281d3 0xbbc09480e90936 0xb1c11d8cf28293)))) (w 0x21943fd814902ab 0xa4c48f0bd2 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,109959686316085),(1,6980034645),(2,17114325164),(3,468425493705203782),(4,968391030826131496),(5,1581108),(6,7933059333877411152004),(7,15369674953),(8,74356870911578279553286196),(9,140200685658152),(10,70126147029229946415054908),(11,11007057972),(12,14631420108),(13,1035946126091026566),(14,8523612247),(15,468400752277233669),(16,7858979576871576707132),(17,116554608599124),(18,7971296494307687750636969910435880),(19,1135023660840239136),(20,46733271146501),(21,16980287575),(22,17047478477),(23,1044931881714384936),(24,16912449588),(25,4612140935321771057205),(26,141574414263678196994625320855263875973173),(27,116561655931021),(28,5172546826624090661779920399368232),(29,38387305910391853193617452),(30,5839167529),(33,666601471106318388),(34,1040449725382860996),(35,90719709044789),(36,77078356084376432981581986),(37,19608263125813677294180403933310713928),(39,869289845570240645),(40,1108003720128438407),(42,68727664902236),(43,4612122915424428326958),(44,999917328266281095),(47,4686036009552873971765),(48,563002734878728209),(49,4612140928723896008757),(51,79723788034088),(52,9195020328),(53,140202162593940),(54,110510113611816),(55,77380587633862830148198610),(56,7674624745369370665000),(57,923348437818286213),(58,9195003944),(60,110510113595432),(61,9731907624),(62,328789163828887559),(63,77078356084380281809150114),(64,13490004008),(65,68726725287989),(67,1031430428681322548),(70,127008492937417),(71,77076917166273392076914728),(72,311719419437189378006093817532618314784808),(73,68725986992201),(74,53332018798624),(75,17114316851),(76,2231327531125035324546893402669072),(77,423386197956911137),(78,138553297944785),(79,1044926384022028328),(80,1139541013222342862),(81,76775866388575340004229286),(82,81917978779698),(83,14765695028),(85,66800826099900788803485832),(87,53332622876737),(89,91819019894824),(90,56630687997993),(91,16979255381),(92,20771540433841510343871323326378377248),(93,8560320671284064198696),(94,95118829191208),(95,15503253556),(96,16913244367),(97,53332018733109),(98,2150175606766890452641867815551008),(99,118207835963539),(101,4362584117),(102,138552827576444),(103,14647097636781151133702),(104,32039153918680209994088487),(105,53332488609865),(107,2433691227575066044113307092194609515432728911984596418581),(108,10000425012),(110,117107988783156),(111,10000310324),(113,14295408692),(114,117107988668468),(115,87970863521832),(116,81920059433012),(117,8560081973906408382504),(119,139649050722388),(123,9408807868623234007092),(124,9664208929),(125,6510190624),(126,10884056434532395089986),(127,1153061709319610556),(128,77380661434359819607441570),(129,1315901875013570764798486632463878536372232228),(130,17614238560733868625210679112688377902),(132,807168341448901064183173947460),(133,262472608174210024855231234097),(135,876630),(136,2576175539736343435908890120175681),(137,572025879267123285),(138,4612208489316584226848),(139,6494033127949890265128),(140,53332488675407),(141,140204712902849),(142,1031381494171770897),(143,2576158208575719640092998600474660),(144,869299194304921649),(145,2150158270771006118245676999884844),(147,9408947493956987920574),(150,2150190464163683096357859592552452),(153,436896997912944672),(154,8322375767),(156,125906698272808),(159,15089819494550180372486),(160,9408879927317588869184),(161,20771337609740637496645279236191780896),(162,218259904036963),(163,19275956129336980658406907241673596948),(164,105559559430191),(165,163),(166,563017031415865413),(167,68725181620297),(170,68723839246383),(173,56631627538511),(174,12818325557),(176,7858875982535073374249),(177,486445391383535689),(178,968343746792718439),(179,95118829854760),(180,125905692565544),(181,90718635196456),(182,125905154768936),(183,125905155432488),(184,122060220711091),(185,125908443381812),(186,105561505751093),(187,68723436593188),(188,309520072249196610724464918560),(189,1026915284114505769),(190,571997214338024122295244988456),(194,1324083581899038726),(195,88859885123836129285840932),(196,11745419304),(197,1148544913002586313),(198,131407076188334),(199,11208286248),(200,15503515688),(201,69827377504309),(203,127008023060520),(205,1035923583015108649),(206,172884214058017037191232904768868437147692),(207,37783211944467714426765344),(208,9408879931166014578878),(210,5172586446146436418538114177876159),(212,70126146709437536547643445),(213,11140603957),(214,531481387455602729),(215,68723839320096),(216,69827377856572),(217,6912925781),(218,135255567704104),(219,135252883652780),(220,77077581330118790190776482),(221,77077544414123639885365410),(222,792724804889280552),(223,1044931881714614312),(224,51133398310982),(225,127008492937348),(226,68725987041312),(227,1044931881580167208),(229,1157564200911634496),(230,97867541938228),(231,262470492258846274375459053572),(232,1035946126091026622),(234,563009331411722260),(235,631419546256495281921452195974),(236,1035942826683719814),(237,572014334193680454),(239,572025879267156034),(240,138552692973661),(241,1153061707239317694),(242,102266259734690),(246,4280113054993776779309),(247,97927603565741934310375473),(248,29140078370836),(249,572013780746477605),(250,50583239622709),(254,13490192436),(256,414377898989232148),(259,14899929278),(260,14966071388),(261,1144053407936053374),(264,77078356016810335821799465),(266,35737685082132),(267,16510337076),(268,3837314620635906121735),(270,140202632470721),(271,127006546428066),(272,118211795755143),(273,11879702568),(274,64684652517727985229021257),(275,9076834030386760695849),(276,13825794191),(278,572015433302425665),(279,139654017433791),(280,16040902799),(283,88859885128365020432375848),(286,562985690569449504),(287,3837377673228705988649),(293,1035950523265114279),(294,106114751782952),(295,97318524297256),(296,7896107236805650858016),(297,106114751766568),(298,97318390079528),(300,17114169396),(301,57180980633648),(302,126457260597391),(305,128108608659496),(306,139652338819157),(307,1466420),(308,15053115179580162408514),(309,103363018915880),(312,1148535558495535156),(313,128108474212392),(314,869298643609600052),(317,32988905898004),(318,968365188544774184),(321,1139528367697166352),(322,128108608430120),(323,116009483796532),(324,1044962122311188520),(325,864746109674258496),(326,135800760025172),(327,14832795855),(328,103365100077108),(329,1556646),(330,9408974511156100497449),(333,139100905906228),(334,563009331411722276),(335,1044945625609961512),(336,14295728180),(337,9076843010649188532264),(338,140199276593192),(339,1139516821281816738),(340,1139514621251829812),(341,77077507471090943527493673),(342,105016045478050),(343,1040449720617582632),(347,8412674633058105073705),(348,15053020599040118112288),(349,15089999660526313381934),(352,623991905946883397698356027432),(353,125904013918248),(359,7895778478980252319809),(362,1148544911525953576),(363,12617809972),(364,262472003526792244406432153644),(366,127008022872104),(367,14295498899),(369,8522967784083983884328),(370,53332421566496),(371,963880277930377302),(377,69521425950594337068081193),(380,14295834757),(381,8322211925),(382,69826371108911),(385,77076953483226011476074528),(386,1148557006153728160),(390,1153061705292243045),(396,139103523487844),(397,35737685008416),(398,7858875989132344860732),(399,12886114344),(400,14295277608),(402,127008023134343),(403,14429765779),(408,19275956037726999678257076961007534086),(410,3837377684775725768740),(412,67),(414,562985691106353184),(416,495452590436827177),(420,9798992004),(425,287234129043011769866463117318),(428,572016533283668015),(431,11953940565911115702276),(433,4990044759106894365655393764933680),(439,1031444175261311109),(441,954875284611965060),(442,1026932878649892996),(449,572010484829118496),(451,74354435558486954620657696),(453,14430126175),(464,1044962122512515238),(466,1040449725516628100),(467,1035941177416278150),(468,1035945575865442438),(470,166077403523367881697326399971855178416178),(472,117112082825268),(477,69825968529502),(480,131407076245694),(481,14966071381),(488,1148536116372553871),(489,9408965508355497230498),(490,97868145918004),(491,15053020595190753755202),(498,468430991934496847),(500,21104030009140724628202379155176013868),(501,139103053717710),(513,131405666910349),(515,117107988676740),(520,17047404663),(521,14295531572),(524,138552828133500),(530,69827176489054),(555,172883715516359264338759220476671924060204),(573,15504023604),(576,50583239688212),(581,56823350899569048402034740),(586,262470492037476332793661661216),(588,1148536116574019782),(590,562985691106353193),(591,14899929286),(599,12013584516),(601,15435898976),(604,954868682508107837),(606,1144049559712415942),(609,15369019444),(611,631424986976031819071848169606),(613,15436677225),(637,1044962122311213191),(642,1044962122311327879),(648,495449290224042025),(654,9335160511064878801074),(667,15436906723),(670,135252816330804),(671,563010433339228201),(674,14430052512),(675,139651399532649),(678,46733808115765),(685,140204712779969),(686,727944410248868925175312482327),(687,563009333223759925),(692,1139528366354661440),(694,36876591452319023966363667),(697,15436791927),(700,12751806599),(708,1004420378876600466),(710,531481387455864905),(723,9371846762701945110560),(731,1035953271506542656),(732,8781690635959162962118),(738,125898980663313),(741,68725584339004),(748,1035937878343753792),(750,42374213577182033815137242368123060358),(755,122604070166590),(756,16980295776),(760,1144040762612105321),(766,13503584176538181550126),(770,131407076245678),(773,963886875000152150),(779,68723839148064),(784,3726625148993387438100),(785,68725651431484),(798,1859774),(807,77380661434359820144066734),(809,127008022610052),(815,1135033563357347945),(816,454892702778335252),(818,1135033565236396137),(836,563007134804443172),(837,6510313545),(840,12953223313),(841,126456722956352),(842,17114341523),(846,1139528367697559616),(847,2150145892881844370974055009206316),(851,68726725247036),(852,157908632347869603129126486432674708979732),(853,563003286044237856),(855,69827176611887),(859,29140346839060),(866,9076870067981147463751),(870,3874254706735039329250303535497252),(875,69825901346903),(882,14966071369),(883,14429765684),(887,1823994134176776196),(889,9298059801251319365664),(891,436895898267099168),(895,3252517),(896,900825484899123232),(898,140204712665248),(900,3252519),(901,6612357717889013334045957464637512),(902,3350823),(903,118207835955252),(905,1783483730447679532),(906,1819512527466643500),(907,1842030525603495980),(908,139103657705574),(909,81922609545268),(910,14499618272979467206722),(912,963875880353570880),(916,139654486720564),(919,3252551),(922,14942340130748496445506),(923,224307217989731),(924,14610298737421724516418),(925,495453140394188877),(928,563005484463366196),(929,60480052568102),(935,307042076661112988414421516332),(937,13540387581146570522690),(938,9371513496330056687701),(939,563003284903239712),(940,6510313489),(942,963850593599782998),(943,1035908187637710950),(944,80273342496864),(949,16510214196),(950,17114120244),(951,69825498456117),(955,4612240021110173220910),(958,806235050793672724),(961,127008023158919),(963,69825968529475),(966,7637744768020833730696),(968,121510062309520),(969,35737684934673),(970,1144040764491153513),(972,15053034108739421585474),(974,122602056654880),(976,562985691106394148),(978,6510272529),(985,6510329941),(987,69827377872990),(989,8523825199),(992,963839045975851093),(1000,1044962122512343215),(1017,3984965149811403989012),(1036,8523620444),(1043,35737685065760),(1045,563005482785480745),(1052,562985691710398512),(1073,53332488675393),(1088,53330676457513),(1096,53332622934033),(1101,1153061709319864540),(1102,14295392392),(1111,60480052396080),(1114,631419243840446821342454792354),(1118,7933005284632488460420),(1119,4362567728),(1125,69827377815614),(1132,262470492037476332793191841836),(1134,16510238783),(1137,17114316978),(1141,16510337171),(1142,68727664844860),(1143,74353217843691759545352212),(1148,4280113056093489889316),(1152,1728678),(1156,9408979015304142626978),(1161,14429864102),(1165,68727664812085),(1166,454896551270359060),(1167,102266125434927),(1169,97867675975782),(1178,563003285440184340),(1189,3837377660034230853670),(1190,454892702644117542),(1195,53332018872373),(1198,8412616123095850721344),(1200,562985691106377760),(1202,97311141625888),(1205,414377898519330836),(1211,70126184003803232857030790),(1216,9408965512754617892927),(1220,563013731270418492),(1221,563000536661000252),(1222,454910296977907782),(1225,109960827248721),(1227,69825297104947),(1229,53332622876704),(1233,68727664844892),(1236,68725181481013),(1242,1040437078246555688),(1246,68727664451629),(1253,69827377684545),(1259,68726255534148),(1260,9076694398458353827972),(1261,314470321581096005162735452204),(1262,139650863194285),(1264,572014334193680471),(1266,14430027923),(1270,10779756656385511582251138867661867789127438893079),(1271,135253286338695),(1275,35667149065321336745304102),(1276,8523620437),(1277,5922750836580945777829956307550212),(1278,4362567721),(1283,14905446628856108064800),(1294,69827377725500),(1295,35667149065317487514796054),(1296,4990022472863264601412292727029798),(1298,69827377741886),(1305,16913170549),(1306,1035944471051493460),(1307,463918595878494230),(1308,9076843046387410083975),(1313,9408979014204631015586),(1321,35667370430758768689618982),(1323,1144019871287713966),(1328,16040575151),(1330,127006345150639),(1348,4058752127208774099017),(1352,1130533264211607716),(1353,463922444504809545),(1360,8523358261),(1361,15302557813),(1362,157908300264026684373581145366796356141092),(1367,9371972920119111884869),(1368,53330676531217),(1373,1144039663100477545),(1374,15302459497),(1376,125358553505876),(1378,16913301571),(1381,454896551270432809),(1382,15436906601),(1389,53332018831392),(1393,1108003719927611487),(1400,15053020599039849799746),(1404,35738154770464),(1407,522468140417458196),(1408,53332421550112),(1420,69826907979835),(1421,69826908004411),(1427,138546250604604),(1428,4612154448320481894436),(1429,53331683303456),(1436,9408965508355497582782),(1451,33551491928950896100589612),(1459,137997233078366),(1460,3800484189480675614761),(1461,572024229798355023),(1466,68723839295520),(1476,8523620369),(1477,42374132388109497791028127430919815206),(1478,38387748699819012279484454),(1482,118211594494087),(1486,68725987065888),(1495,4612154448320481894468),(1504,3837359659931050475552),(1505,35667149065325183559393312),(1507,53331616145440),(1512,140202431144134),(1513,572014334193680422),(1514,68727664771132),(1522,53332622778400),(1523,87970863521925),(1524,88517196365909),(1528,8389304373),(1531,1842030526073356337),(1543,53332622778385),(1544,69825498521632),(1545,8523620425),(1547,68725987065936),(1549,53332622934089),(1551,53332153073729),(1552,495453137709432877),(1554,135254360367302),(1555,131407076384942),(1563,563003285842878496),(1566,120960574963845),(1568,6510329873),(1571,8389402711),(1572,139654017433777),(1580,46733606690866),(1583,127006345150630),(1588,14899929301),(1590,135254360342735),(1592,117112082899092),(1597,1139528917520589001),(1612,127008023060627),(1616,53330676531260),(1621,17114341542),(1623,1114133),(1624,1613957),(1627,35738289086496),(1630,13490192519),(1632,9408947465916085747874),(1634,1783483730917580844),(1637,522450546083667988),(1638,1031444175731146949),(1639,53332153016352),(1643,1148515765876817952),(1652,53332153016385),(1653,140204713033921),(1654,1148557008368713906),(1659,117107988676704),(1660,121502545084448),(1667,68725986893841),(1668,2515291169097210980392989583048770),(1669,6510329929),(1670,139652338819167),(1671,6510272585),(1672,1144031959606591520),(1673,1728702),(1680,53332622811168),(1684,139652943814862),(1694,17114341554),(1699,14899929298),(1700,14899929235),(1704,17047535735),(1707,4686022498755199959119),(1708,4353854987594686390345),(1714,53330676531253),(1717,563003286044188737),(1718,120960574890117),(1719,13490462865),(1727,963883583378350217),(1740,896271856888840265),(1756,287233524912201913119432843296),(1761,563006585048834121),(1763,2150158270771006118245676664365100),(1766,4612235521360984342605),(1773,52231164887063),(1774,562985691710398505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x294c42e800f1061 0xc420866b0e86 0x14fc10d894a8347 0x5fc655421b8472) (w 0x13e044804e8567 0x32ac0cc8cf701d9 0x8e415981a700b6 0x20c403087750276)) (q (w 0x219410d885d001e 0xf4420800b0b4a 0x74433848f0bd2 0x17cc0d1405b8292) (w 0x16c42f81810b26 0x17cc15981a280b7 0x162c0a4801d10ce 0x1d408b41a790be))) (q (q (w 0x9bc0dd834904a6 0x4c0c8864b0c9a 0x16c0d3811785aa 0x219c3d1820f0292) (w 0xafc665405b803a 0x20c400782b68293 0xa1426341a79082 0x191c32588b50aee)) (q (w 0x6440e981dd0c02 0x19cc08b82d50026 0x33dc5f341178602 0x9bc0cc813b0ec2) (w 0x18469e8cab0eea 0x45c01e8841034e 0x123c2f488650f46 0x186005801d10ce)))) (q (q (q (w 0x1b6427b89f7034d 0x191c0bf81a30bda 0x19dc1808d3d1956 0xc00e88670cd6) (w 0x18442f800b0b26 0x66624785e910ca 0x5fc00e8cab10cd 0x77603084b28377)) (q (w 0x774001808f1081 0x74433848f1062 0xc04093408f8332 0x18cc54984f70cee) (w 0x19ac0d185650bda 0x16440dd801d10ce 0x18442f808f0702 0x64450f885e80c3))) (q (q (w 0x3302047c66b02fe 0x376c54941278cee 0x11942b68737146e 0x1cac1af82190dde) (w 0x218440a87170e2a 0xb1c24e805b0ca2 0x1694335803d034e 0x1a6c2ea80610ff6)) (q (w 0x66624785e910ca 0x17a44328ddd05d6 0x55c03087fb091e 0x55c08381d482af) (w 0x1843fd82c715f2 0x41e24785e910ca 0x2f543bb825b1ab1 0x19ac16386230abe))))) (q (q (q (q (w 0x9ec00f819882af 0x55c083829d02ee 0x91401e85a5034e 0x2194163805b102a) (w 0x1843fd848f0bd2 0x258416c809a803f 0x17540bb87a11072 0xe8204dc29d0bae)) (q (w 0x217c083c19104c6 0x20c40f78a8906f2 0x21940018841001e 0x1844306848f0bd2) (w 0x175c38b872b0136 0x1e8414e81770c6a 0x219402d8861102a 0x1843fd848f0bd2))) (q (q (w 0x183431686a28137 0x23c1c081a30aba 0x98c0bf883110be 0x71c0de858104e6) (w 0x17a443286510cd6 0x1dd403d8233091e 0x1c1c03087fb0492 0x194443081e9004a)) (q (w 0x17a443282c700b6 0x54403087fb091e 0x9642e801f0136 0x6443698c270da1) (w 0x238c14981d30c8e 0x20e41748677054a 0x219c3d1801f004a 0x1b8443287fb003a)))) (q (q (q (w 0x7e030848f0bd2 0x217400f80e90585 0x960948616803f 0x219403087fb003e) (w 0x210200fc48f0bd2 0x7c2cb8003063a 0x123c2f488650ca2 0x219403087fb059a)) (q (w 0x27a00fc48f0bd2 0x63c036805b8546 0x1b61d38bd080c3 0x802047c95d0901) (w 0x3c32f409b89b6 0xf8c03640e98cca 0x27941258d4880db 0x1a403a827d0692))) (q (q (w 0x1464050889a82af 0x126024807f07d6 0x8cc05884030151 0x1fe2f68231115e) (w 0x132435c82b511dd 0x3e4050c6570a5a 0x11bc24c41779326 0x2c41a4822904ba)) (q (w 0x1c60c7825500e2 0x1c421d81310141 0x19d40bb8255037a 0x1c60a582a50d1e) (w 0x1cd427b8981140d 0x1bdc5808bc717ca 0x136c34540a18262 0x1c43fb87f50163)))))) (q (q (q (q (q (w 0x1dd407c879280e3 0x97c46e80ca8333 0x32403887fb014a 0x6d407685e302d2) (w 0x16cc33a814b054a 0x1dac15440718dc2 0x52c2d980710272 0x2882038c6e10cea)) (q (w 0x18f448986cb02fe 0x19d432586490a5e 0x5a42a840a58cd2 0x11bc67641a38bc6) (w 0x1d41a441a784de 0x8140e3407580d2 0x3240bb81bb83fe 0x19d40d3807501da))) (q (q (w 0x3b60a582a50d1e 0x1e640af813f0259 0x1d6447c8bc1070a 0x26340b1812f1882) (w 0x1fd43fe876912ba 0x68c4c980ed0fee 0x195c265814b054a 0x1e3411480a881db)) (q (w 0x9540e3802f0406 0x6643fd40a980f6 0x52c15280a901da 0x1b8426580a500e2) (w 0x1c6247810f0672 0x42429d85411549 0x186c68482ef05d6 0x17b4503872d0c2a)))) (q (q (q (w 0x141c05087350e3a 0x14b45f284ab09ae 0x20d442284490262 0x132c038885f0ffe) (w 0xce4370868f0d32 0x123c08786750cae 0x5c40ec80ac80e3 0xdbc471851b07a2)) (q (w 0xd24188806d05d2 0x6f4106818f056a 0x55c092813d04aa 0xa940b486e10bc6) (w 0x1fd201bc0370296 0x49401b87f7012a 0x21042a687fa806f 0x69c2aa834b006e))) (q (q (w 0x1b842d985e302d2 0x132c052814b054a 0xa8c0b380b2806f 0x1ae44c98cf880db) (w 0x1b40e381fb04aa 0x6ec33a868f034e 0x132c052814b054a 0xd442a640a18dc2)) (q (w 0x210441887fb10ba 0x29401b81a30142 0x52c15286e10996 0x211201bc157024a) (w 0xdc42f8835012a 0x3d201bc071024a 0x307c3054071836a 0xa9405489930a5a))))) (q (q (q (q (w 0x209a04ac1310296 0x1c404a40a18466 0xba404b40718cee 0x3240658215012b) (w 0x15a433b81b501e6 0x11c0e340978996 0x15a4079813d04aa 0xa5c1748ab0808f)) (q (w 0x1ec03a828304de 0x19dc0a582a5008e 0x1c404b85e90ad2 0xdc023c5e90ad2) (w 0xb5a01bc6e10996 0x9641548071817a 0x14f204bc6750ed6 0x37c05940a581b2))) (q (q (w 0x19dc052853d0eda 0x6f201bc0370153 0x1b9a033c18f00ce 0xa6c03840ad831e) (w 0x13dc264810080e3 0x19d40a587010a5a 0x359409587f50892 0xa940e9864f05d2)) (q (w 0x2ce01b86750296 0xa940e9815d0c9d 0x52c33a80b30ff6 0x11e2658047006e) (w 0xba45e38735140d 0x14b427b84ab03c6 0x2ce37b844917ca 0xb1c26c810b062d)))) (q (q (q (w 0xce409880b31076 0x2dd43ab8dc68167 0x4c45e38317022a 0x2cc416884b058e) (w 0xa940f386570672 0x24c3fa40b38296 0xdc05988050fee 0xde247810f008e)) (q (w 0x35c37f863513f5 0x2d5c46c87130b1a 0x3e406480e68127 0x24c5ba8149024a) (w 0xa40f3814f0b96 0xb1c6e18155054a 0x20c43fd88650cd2 0x43c01b884110be))) (q (q (w 0xce4265814b091e 0x2142014c0470cae 0x1364019882f0122 0x33a441f40338006) (w 0x132c19c8033105a 0xde39087f68067 0xdc20c81750065 0x7c42740338996)) (q (w 0x11c01480330123 0x136412840298152 0x333c41f40338006 0xf5a023c033105a) (w 0x5d443d409397ee 0x138425c81788167 0xba465b40cb901a 0x24c45f40d7824a))))))) (q (q (q (q (q (q (w 0x9841fa84d30b1a 0x31642a682010c6a 0x39e33482c501aa 0x3b667583010781) (w 0x13dc2ee40f98ab6 0x71c027877f181e 0x238c0b382530c8e 0x344c1a48075054a)) (q (w 0x219418080130d2a 0xa40a5867501f2 0x40407c883a8203 0x2fc400541018052) (w 0x2e2a080c0290202 0x7840bf82d30412 0x3e418082931096 0x21142c888410cea))) (q (q (w 0x2c080882d0052 0x2c441740298052 0x213c01484cb0006 0x2c601484cb0006) (w 0x342a07cc5911061 0x20b441f88410046 0xe2a014c0290162 0x1fec4ab899b08b6)) (q (w 0xb1418140b1824a 0x20407a81250162 0x110459540b18052 0x41404983168203) (w 0x1cd450382ef05d6 0x2c0419c8adb0202 0x4265f88804820b 0xb1410a80951941)))) (q (q (q (w 0x1fdc420806b0192 0x41204ac0b10052 0x41642a80b18262 0x21da085c003109e) (w 0x162c42f87190352 0x2540858581159a 0x4565f884188217 0x42c3ff858b006d)) (q (w 0x5a4152410b812a 0xb1418b8233038e 0x9cc040814b026e 0x312096c8430052) (w 0x4dc40688470046 0x2f0c12180239082 0x4dc1628ca1062e 0x2104422812d1082))) (q (q (w 0x1fdc09b80ca818b 0x1fdc062883e8197 0x162c08580950ae6 0xd2204ac10b108a) (w 0x2b403580df01b2 0x2592062c0950052 0x440e38125056a 0xf4a008c08103fa)) (q (w 0x1c467680a50b12 0x42e13386770d1e 0x106426c82bb0171 0x1cbc38585ed0216) (w 0x2c0408083d70e72 0x14dc42885311786 0x2154429879f02e6 0xeac0948adb1022))))) (q (q (q (q (w 0xdc42780950052 0x195406285730006 0x16040088028818b 0x5b4349814b0cea) (w 0x4604a80c5159a 0x40626c89891269 0x52085c58b0e31 0x139c166898b0696)) (q (w 0x2b340b6810b0832 0x440628581012a 0x212a008c0c50d26 0x4dc17240158196) (w 0x1a0c27481ce818b 0x63c38d40cb82b6 0xa4040876d01e6 0xba008c011012a))) (q (q (w 0x193c368824d0456 0x52c36d868f1486 0x217c0d9884e812b 0x1b412980ea8217) (w 0x1a542a2806b054a 0x1ae33b814b0102 0x3440b48127123d 0x158c2b0855702fe)) (q (w 0x53402a8b570b9a 0xd2c317863308be 0x120449a82bf05a2 0x195433484d90202) (w 0x9c01c885e80ab 0x49427b860519d6 0x15141038c6d0312 0xa40408d130526)))) (q (q (q (w 0x9e00883010cee 0x106416080c900a9 0x1a5400980950692 0xce433b814b0102) (w 0x214c42a80110216 0xa413980270006 0xc1427b8be88073 0x9e423e40558236)) (q (w 0x173c59486a70c5e 0xc32a87c11346 0x1b402a841880db 0x52c001803910a2) (w 0xe600880270216 0x1d7c02ac36b12ed 0x2b3404086950026 0x4401c85810b16))) (q (q (w 0x4400580270052 0x1ac02a8348804f 0x9cc04086950026 0x1dc2014c0290022) (w 0x81c6b784f71882 0x15636d830c8073 0x212c035c5cf0105 0x210c422801100aa)) (q (w 0x2c01388410052 0x136c04740118022 0x1d3a013c0d50186 0x168c01b4029806a) (w 0xabc02d40558fea 0x98c29a85050322 0x23e08780b080db 0x6440d54095891e)))))) (q (q (q (q (q (w 0x692068c0110187 0x240432587fd1b32 0x1124489806d0526 0x19cc06887f50ff6) (w 0x16a075c0110322 0x14d413181d71472 0x412080c1910ce6 0x2440808abd0006)) (q (w 0x3ae00880eb00aa 0xbc0fc80050371 0x6441428081053e 0x52c00880eb020b) (w 0x49e0c8829281d7 0x4be008812d8602 0xd4403140eb81d6 0x4fe5f8886480c7))) (q (q (w 0xb7208bc14b022d 0x536075801104ce 0x556224835106c5 0x644038800518bd) (w 0x4420c800584ce 0xca038c14d01d6 0x15423d8129157a 0x440a58071020a)) (q (w 0x534048814d01d6 0x15613382d48067 0xce075800b0065 0x1c6dc85ed0d89) (w 0x3443fb40078e76 0x52038c12f0066 0x52c23d80971546 0xc2c03880330022)))) (q (q (q (w 0x1fda00ac0331082 0xcc03880150016 0x440388004802b 0x1fdc0948046800b) (w 0x11ec08280551582 0x210403880110296 0xcc002884b002a 0xc1c53083d2800b)) (q (w 0x6340b8401583a6 0x1f2019c8e31672 0x33c0a340478306 0x39c4184055998a) (w 0x2dc08780b110be 0x2dc04740718672 0x5600a803280fb 0x14038807d0555))) (q (q (w 0xcc058884e8067 0x2c2019c0b7021e 0x13641638bd50b86 0x1c601980950832) (w 0xaac418804700a9 0x42c24e82c71bba 0x218442f8865048a 0x19540198071102a)) (q (w 0x116c4ab4033800a 0x1fe2023c3c31a8e 0x2dc02380558422 0x422023c0050066) (w 0xf0c10e80470066 0x4fa023c047022a 0x191c00a851b01da 0xc04085814b1a7a))))) (q (q (q (q (w 0xce01980470ff6 0x11e16289fd0009 0x148c06984fd0051 0x112419c853909b6) (w 0x5fc29781548053 0x1ff40ac894d066a 0x17b41e981e70052 0x19cc2ac85110c3a)) (q (w 0x46c3fd84490d1e 0x13f401a875280e3 0x185429180d30bfa 0x156435e802909b6) (w 0x46c3fd84490672 0x1c411c8241004e 0x142d280330296 0x1fd43fd848f021e))) (q (q (w 0xcc04680470236 0xa609d8704804f 0x72c3fd890901fd 0x6402383c30d7a) (w 0x52c013851b0a32 0xc040d040278066 0xf0c0588805006b 0x43c019802710ca)) (q (w 0xdfc1dc4027891e 0x9a019c43f00ba 0x2c402a402797e2 0xf4013884f10aa) (w 0x9e0138115000a 0x176133812919ad 0x9c038c005048a 0x112402c87f480fb)))) (q (q (q (w 0x14b40cd805309ee 0x136c09582990a4e 0x19d400582670ed6 0x1f4002800b0ff6) (w 0x1cc00c4053804e 0xe640e1818b17a2 0x14b43b484490fea 0x1fec26d812b0eb2)) (q (w 0x9c005807d00a6 0x2c03e87fb0786 0xf41384053804e 0x14029802700e2) (w 0x914023805c804f 0x1d5c0a1403d800a 0x31040148770808f 0x14e08d84f7004e))) (q (q (w 0x191c18080350029 0x13dc60b40159a7a 0xe44168449002a 0x14c42583010296) (w 0x1fdc0138841004e 0x1fda00ac027007a 0x1dc442580291102 0x5441f80050f4a)) (q (w 0x210462380271082 0xa60138015107e 0x8a01ac2d300ad 0x2be418a82c905de) (w 0x1fdc122883f0252 0x9c00a80290016 0xc044024005800a 0xcf41098046802b)))))))) (q (q (q (q (q (q (q (w 0x4c465082eb062e 0x9e0ac81028047 0x3d2014c89d1179 0x744054805101ae) (w 0xe633a80050036 0x1c0201ecc690009 0x6c02880f5024a 0xf427b8675000a)) (q (w 0xa425140398072 0xa6233808105f2 0x19d4002814b0072 0x11e166819e8073) (w 0x1e4139816f038d 0x11e09b804680a3 0x1ba029c0c903a9 0x1a3c27686db0092))) (q (q (w 0xd22024c14b08ce 0x49c0e8405781c2 0x176372803c80b3 0x64419083270749) (w 0x1be00284670072 0x14037830100b1 0x23ac1a440598756 0x119c0718c7080df)) (q (w 0x1c418d87fa80e3 0x1428d85190032 0x1ce01e805d00b2 0x194055825d0945) (w 0x33dc04e813b0282 0x47463884850eea 0x21940b0885d199a 0x119c33a830b0092)))) (q (q (q (w 0x146400c80710756 0x1642d480050a36 0x1ca02cc03d00ba 0x17402c87fb0252) (w 0x31c461e840680b3 0x2bc202ec467064a 0xcf418882ef0e2e 0x1960e282c716ea)) (q (w 0xe429384c900b9 0x146400c84f7000a 0x3201cc03d0a36 0x12441d808105f2) (w 0x146400c800508ce 0x17602c803d0a36 0x1ce01e84f71739 0x20ca01cc03900ba))) (q (q (w 0x1214064891d06da 0x20ec27682c518e2 0xc6c402405d8fea 0x64233805d18f6) (w 0x16401e851b0a32 0xe601c8073000a 0x88400a82f900dd 0x16441d830b0cea)) (q (w 0x146400c80390092 0x1cc002803d0a36 0x6400280710256 0x5601e851b0a32) (w 0x16441886750051 0xe60a58015000a 0x2194007816110b9 0x1402c883118f6))))) (q (q (q (q (w 0x5428d85190032 0x3dc01c85a5007a 0x1402c80151062 0xe626d884c802b) (w 0x112460880150a5a 0x129c21a857e807b 0x64448989010c96 0x20b2024c39f0cf2)) (q (w 0xf600a803d0b4e 0x71a02cc8470459 0x4ac01e405d82d2 0x2aec33c806c807b) (w 0x162037c0150be2 0xce41164059901a 0x61a039c10f00e3 0xd0203cc24102a6))) (q (q (w 0x2dac2fc837d0c5a 0x23e0f888d880fb 0xe7c1a48c490175 0xa2428283270aee) (w 0x98c33e85350322 0x25e28b88d8812b 0x1c4a04ec5f707d1 0x792054c2bf05a2)) (q (w 0x52c13a40ab8296 0x2de0a582a68163 0xf4a05dc14b0551 0x52c10f40d18296) (w 0x35e0a582ac81a7 0x21a073c14b13b1 0x52c45e40878296 0x3b60a5817c81d7)))) (q (q (q (w 0xa207bc14b0549 0x36c03a40298296 0x32c4214804481ff 0x19e4329808d097a) (w 0x592022cc990732 0x9cc02e41038cda 0x97c46e899680bb 0x133426e8456820b)) (q (w 0x12ba084c6810a02 0xbfc1268a6500a2 0xa1429a84fb0146 0x15da028c67b0322) (w 0x42e29a819104c6 0x276a08ac5d303ed 0x224411f861b099e 0x4762cd8247089e))) (q (q (w 0x16ca02bc0db00ad 0x71c01f819106e2 0x3840b38089037a 0x15a01fc25500f6) (w 0x1ee18f8293031e 0x186079806100ad 0xd62044c00f10dd 0x20ea06dc74f0472)) (q (w 0x7ac61040e18112 0x42e33d810a824f 0x2362097c71910ed 0x7cc13d40db81b6) (w 0x159a093c1270d6e 0x49a09fc3850306 0x2bfc46c41278bde 0x9a43db85f5013a)))))) (q (q (q (q (q (w 0x50632b81490e2e 0x67428b82610759 0x1a043338657144a 0xec04e87b68287) (w 0x172c23b814305ea 0x1a044de8a1d0362 0xcc34f8638813b 0x2a413b80cf028a)) (q (w 0x1eec0a0809d057e 0x1a044de86670cae 0x214a019c063029e 0x214a031c85f007a) (w 0x1fe204ec879002a 0x219a054c807002a 0x50642780cf802a 0x13741da83f70d4d))) (q (q (w 0x142417e41438886 0x98415e827e828b 0x5442841478cae 0x4d4087414990e2) (w 0x52e002820a826b 0x2e32067c0cf0bd1 0x20f20a6c5fb0302 0x21320a7c82f002a)) (q (w 0xf942954153800a 0xec212415589fe 0x232c6e689bd0f0e 0x1a0432b85ef0b16) (w 0x173c02980208077 0x1b40484021858e 0x217a029c85f0cf6 0x59c1a440c38186)))) (q (q (q (w 0x94c2dc81bd0746 0x34c325822f00ea 0x1244898293064e 0x12600a8191032e) (w 0x24442f80c30ff6 0x64402d405380a6 0x30e14280810cf6 0x204076415b8002)) (q (w 0x35fc3e8802e82bb 0x42c08380a30862 0x14d4131867b0322 0x3fc07a40a38202) (w 0xabc07940f181e2 0x13f4003849481ff 0x4c45e3852b0a5a 0x19ec0a483390cae))) (q (q (w 0x3fa003c4490322 0x4063c180ff80ae 0x1cc0a78abd000d 0x28a003c10f0186) (w 0x1c007867b00da 0x192003c55900a6 0x307c37981310672 0x14c05981310a06)) (q (w 0xc2c003802b0ab2 0xbc09280a0800f 0xa14040819101ea 0x343c3fa4007800e) (w 0xbe2ac8053000e 0x138408b812b1a21 0x1564029848f005e 0x26d4339805a805f))))) (q (q (q (q (w 0x3b41428081100e 0x1c017800f0102 0x220c08b8804805f 0x1c247802b005e) (w 0x216c04a8048805f 0x1c01780a9025a 0xba024c15b005f 0x20bc2ac80531826)) (q (w 0x4043fc402f8092 0x1b6609882e80cb 0x194017800901fd 0x572017c0070092) (w 0x124032802f001e 0x64c3fc4007800e 0x1420882e2805f 0x15640298501000e))) (q (q (w 0x4d4116869c8093 0x216c3aa886280cb 0x14c002884d100e 0x12404ac0070ab2) (w 0x2540038419005e 0xbc34c8064805f 0x15640298339012a 0x144076402f800e)) (q (w 0xc2a380810093 0x1c002884d10b6 0x122000c001005e 0x40408007000a) (w 0x99441f4001805e 0x142ac80530002 0x65c01e4001800e 0x156402980070002)))) (q (q (q (w 0x28dc31689ec8003 0x50c31186a51526 0x200419c82d309c2 0x195c00087ff0702) (w 0x15cc2ec87f50122 0x8c41a40078002 0x419c887300a6 0x5540494023858e)) (q (w 0x2dd469086ab12c2 0x162c19c85030262 0x1c011802b0166 0x4cc07e40078122) (w 0x4c411b8d210382 0x4d419c850310c6 0x201441d80910702 0x4003865f025e))) (q (q (w 0x57c06540078056 0x275c34488ed0d4e 0xa2c16985cf0a62 0x1ffc40088050b6e) (w 0xeac01584750002 0x1aa2011c007001e 0x195c05c84dd195e 0x14aa017c2c70672)) (q (w 0x2cc01784ff0882 0x494040802b186e 0x1c011809101e2 0x1260408060805f) (w 0x328407d81ed0245 0x55416280c5104e 0x4945e185310672 0x15cc32b80e9025e))))))) (q (q (q (q (q (q (w 0x3c4048802b0002 0x8c01781350112 0x242003c02b000e 0x4ec0664023988e) (w 0x1c01180f1005f 0x2f1c09140078056 0x14b4121823b0956 0x209c65080fb17ca)) (q (w 0xce42248137058a 0x1c3fc814f10aa 0x1ea011c007109e 0x33c1628ca105d2) (w 0x5242c0802110b2 0x1fe4011800f0092 0x86003885b0cee 0xdc454884f701a1))) (q (q (w 0x306c01f807f02de 0x1dcc0a485cd044a 0x341c035808309c2 0x1a5403a80130eba) (w 0x213c0a7844910b6 0x4003809d0042 0x46c092879c8047 0x53c01188590e0a)) (q (w 0x1c010884f10b6 0xea43c883c48047 0xfc2ad80c0807f 0xda46b680f10276) (w 0x1a543ae80750046 0x1c42d80210026 0x140436b40138002 0x8e42a80708043)))) (q (q (q (w 0x4c4178c13109d 0x34341dd403f800e 0x3c4288585109e 0x1af40038853007e) (w 0x21e2003c0010026 0x1c008884d0366 0x44c42240138002 0x1c000887300a6)) (q (w 0x145436b403f8026 0x210201fc03f0026 0xfc09782fb0042 0x4e00080070026) (w 0x440098aa110b5 0x2bc2010c001000e 0x1a1c02681850e1a 0x76c5e981450132))) (q (q (w 0x2c6c2f78c41084a 0x216c2b983391a1a 0x442988550022 0x1c0098021109e) (w 0x400988530b16 0x14243d98844800f 0x1dbc4cd87f68023 0x49433e80290a12)) (q (w 0x4e003808101ea 0x4c010c10300a5 0x152c0334013800e 0xc241ba813d049e) (w 0x16c136802d090a 0x55c0c789ef1a52 0x31a4612832118da 0x119c078801b03a2))))) (q (q (q (q (w 0x19f400a8001007a 0x2a843fd402d800e 0xb40108006807f 0x4941c340138026) (w 0x19f432b80f501e6 0xb141378075000e 0xba465081408043 0x2a41628021052e)) (q (w 0x1c33e848f0026 0x43b786928027 0x26a010c03f0026 0x3cc42688670192) (w 0x1bc0408029058a 0x123c00980210152 0x4e003867d002a 0x14244cd81031089))) (q (q (w 0x1c33e80290256 0x2400d40218002 0x8400dc03d0013 0x8600980070002) (w 0x3544010816500a5 0x860038001002a 0xb601c87590f01 0x4c33e80291ade)) (q (w 0x1c00a802110ce 0x401088670036 0x6e0098007002a 0x6240db825300b9) (w 0x4040805b159a 0x160400980070cfa 0xf407c40218036 0x4010800900c6)))) (q (q (q (w 0x6c0098007091e 0x35b406380ea8003 0x31a428f8d290982 0x309400a8b9500ae) (w 0x1ca003c46718da 0x19f40034009891e 0x324690808e800f 0x2c6c25484870256)) (q (w 0x419c851f1a52 0x53403e84f70cce 0x123c08780150ffe 0x119c63680010cce) (w 0x1fd463484f70cfa 0x121a003c009000e 0x6e02b80139a52 0x31a463680070f06))) (q (q (w 0x1e33e801508ce 0x1c00489f90fed 0x31b40094007807e 0x5433e846718d2) (w 0x213401c81f48013 0x5443382c50012 0x15c02083308013 0x43c00083390cae)) (q (w 0x4e16280c9091e 0x4c42680390401 0x4c400480c9058a 0x1c054801510ce) (w 0x32641134007891e 0x19f400080770692 0x1c2d280008013 0xbe4004800c800f)))))) (q (q (q (q (q (w 0x2600384670442 0x240b2801110bd 0x219a006c0151aa2 0x35bc00a800d005a) (w 0x540228009000e 0x6a004c0010b4a 0x119c634822118da 0x5401e800d8cfa)) (q (w 0x36a008c009000e 0x49c0a3835309ca 0x145c287813f01aa 0x217c1dd85ef16d2) (w 0x195c333810f0672 0x210400488310002 0x1472009c48f0282 0xdcc00c85550efa))) (q (q (w 0x25a00cc0090cae 0x18c408284d30d5e 0x8340a8828112d6 0xce432b83ed0116) (w 0x3540a381e70cce 0x19145718b668037 0x641cf828f0d72 0x1dd412b804f0036)) (q (w 0x217429a85c50bc6 0x34c17080d50c42 0x219400688410026 0x19f400480151062) (w 0x440a08667021e 0x4e000848f000e 0x20c4420803b0065 0x419c800d10ce)))) (q (q (q (w 0x43c0048007002a 0x16940088013091e 0xce401a40078002 0x3601180908013) (w 0x1afc384860d030d 0x1fcc3188713084a 0x564333866103e2 0x43408a40118002)) (q (w 0x224408e8247010a 0x4406486910ee6 0x2c6c284811f05ee 0x56432b88550672) (w 0x433388810ff2 0x3c0364011800e 0x4418c4013800e 0x1c04888590026))) (q (q (w 0x216c44080548023 0x216400080910022 0x52a008c007107e 0x4e00380911712) (w 0x21640a589f90121 0x46003801108ea 0x20ac428800f05cd 0x1c000884f09c2)) (q (w 0x20fa007c01105a6 0x44169800f1352 0x1dc1a4400f800e 0x4616f80f5197a) (w 0xf3c31a82611549 0x8d40ac80271596 0x4dc023882701c2 0xc19c80c5058a))))) (q (q (q (q (w 0xac00086570cd6 0xbc0084019801e 0x3c01588051076 0x4600380910032) (w 0x1a0c0d685030095 0x46431185d50c5a 0x20c48d8009164e 0x19ac00882d309c2)) (q (w 0x24401580010cae 0x242004c00f000e 0x140c00480071a16 0x260038091001e) (w 0x240028aa11099 0x1e2008c00f0006 0xae406d870d0392 0x137c267812b0706))) (q (q (w 0x211c19c8b191032 0x2134420850113c2 0xc000866b000a 0x6629c8009001e) (w 0x6544a680b70241 0x278438c829302fe 0x1442688410a02 0x4c141813b0002)) (q (w 0xc42580191086 0x240088037001e 0x210c0ac86cd000e 0xce442085010032) (w 0x213400086570cd6 0x240078003000a 0x1a9426a805e800f 0x14426868105a6)))) (q (q (q (w 0x3c33580030012 0x42d280070cae 0x5433e87288003 0x5ca003c00101c6) (w 0x400380310056 0x260008030800f 0x3ca007c00102e5 0xec41b8834900d2)) (q (w 0x5b40718287002e 0x400540118002 0x19f407187288027 0x287407740198002) (w 0xad405382950992 0x1a6423a84130542 0x44003847b0002 0x35c2bc40078002))) (q (q (w 0x460c781bf013e 0x6e000800b0151 0x2e000800b0ff1 0xa42010c0010399) (w 0x406c40238002 0xa600080dc804f 0x392016c00101bd 0x4133402f8002)) (q (w 0xce00082d68063 0xf5201ac0010161 0x405d403b8002 0xfe000848a807b) (w 0x130a020c0010e1d 0x402140458002 0x11e000853c8087 0x11ea024c00101c5))))))))) (q (q (q (q (q (q (w 0x4373404b8002 0x13e0008740809b 0x21a028c0010825 0x40b640538002) (w 0x15e00080be80ab 0x2f202dc00102d5 0x43b5405d8002 0x5e000801680bf)) (q (w 0xa82030c0010271 0x413540638002 0x19e00080a480cb 0x85a035c0010159) (w 0x1442d40018002 0x7e00f814080db 0x15402280170691 0x5a037c06b002f))) (q (q (w 0x15400185810022 0x46037800f00c2 0x5c03482230379 0x18401e818900aa) (w 0x162c5198110802f 0x20fc406884702a6 0x212c025884500de 0x5e0088007002e)) (q (w 0x1fdc01a818900a5 0x4400b8061000e 0x5e11688408023 0x4a418a82e90001) (w 0xd600882450cfa 0xc402280e7093d 0x8b40a940458cfa 0xce400382fb108e)))) (q (q (q (w 0x14e01a8091001e 0x15601a89cb001d 0x4402580b510f1 0x154002800702a6) (w 0xd4007800700a6 0xba42f38044806b 0x4c00080670ffe 0x3c33e80350096)) (q (w 0x1ffc2c98036801f 0x12c003848f0026 0x6a003c0350022 0x1c0078007006a) (w 0x3e00b87f6800f 0x46017805b0041 0x441a48029008d 0x4633e803100d6))) (q (q (w 0x3a00bc6bd0031 0x3e0878017101a 0x3c3fc8811059d 0x27e43fd400f821e) (w 0x9c0168348802f 0x66035808101e6 0x8c158805d0155 0x1941a480270082)) (q (w 0x234179804c8037 0x5ea010c67d00be 0xf4016803313ba 0x19f4000805f008e) (w 0x13c0044023800e 0x6400d8831007a 0x17c000885d00d6 0x2200cc0070cfa))))) (q (q (q (q (w 0xba400c81af0046 0x1cc094867d0002 0x3c00b800f0d7a 0x3c00687f8801f) (w 0x19c1a4400d8026 0x21a402b867b0642 0xb8c434400f800e 0x5e00385010cde)) (q (w 0x66006802b0011 0x1fda011c02b1009 0x3417d801900b2 0x140436b800e8033) (w 0x1edc2df81de801f 0x3c013c3390a02 0x1ff2007c019001a 0x3c0138007004a))) (q (q (w 0x5a007c019001a 0x5e00388430366 0xc3db82e31469 0x5c280866f0b2e) (w 0x1ff46b58842802f 0x268a012c0070a02 0x4a411e82ed0212 0xdc5128017108e)) (q (w 0x2b142cb8d570006 0x1a0400780250b9e 0x19bc24780190d32 0x4c003800d0a02) (w 0x3c00e800c801f 0x17c52b801a801b 0x4c035867d0002 0xec07b885a8003)))) (q (q (q (w 0x3401880110092 0x14000806c801f 0x6006830b001e 0x124028828d008d) (w 0xa007c00d08ea 0x3c0a980050f2a 0x1c2ac830b0002 0x3c0024001801a)) (q (w 0x248a007c00d10f2 0x34018800f0322 0x201a000c30b0002 0x34000800f8026) (w 0x12427080428023 0x1fe401180070ffa 0x4400a81530002 0x1fea00bc013001a))) (q (q (w 0x600980170002 0x4400084750009 0x3e006800e8003 0x91418b82b500c5) (w 0x340a980010252 0xac62380088023 0x54c00780150016 0x2e0068011003e)) (q (w 0x13dc057400f88ea 0x46000800b0042 0xe4004803d007d 0x2abc33e805f175e) (w 0x1b440381410022 0x2c438859f0006 0x1c000800d001e 0x9800f000a)))))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h56 h60 h64 h75 h76 h78 h91 h92 h108 h112 h120 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4073,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1107 85),(R u101 Z1934 101),Z2850⟩,⟨⟨(R u76 Z187 76),Z4161,(R u76 Z187 76),(R u76 Z187 76)⟩,(R (R Z1312 u28 28) u154 154),(R (R Z2143 u44 44) u170 170),(R u57 Z3106 57)⟩,⟨(R u14 Z677 14),(R u91 Z1586 91),Z2388,Z3495⟩,⟨Z943,Z1773,Z2647,Z3917⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),(R u37 Z1972 37),(R u57 Z2916 57)⟩,⟨Z353,(R u21 Z1449 21),(R (R Z2219 u75 75) u108 108),(R (R Z3179 u64 64) u190 190)⟩,⟨(R (R u15 Z745 15) u143 143),Z1641,Z2437,Z3609⟩,⟨(R (R Z1011 u28 28) u148 148),Z1809,Z2663,(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z88,(R Z4115 u112 112),Z88,Z88⟩,(R u56 Z1195 56),(R u56 Z2019 56),(R u121 Z2938 121)⟩,⟨(R u65 Z440 65),(R u14 Z1510 14),(R u101 Z2317 101),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),Z2560,Z3689⟩,⟨Z1038,Z1854,(R u37 (R u21 Z2719 21) 37),Z4021⟩⟩,⟨⟨⟨Z160,(R Z4135 u112 112),Z160,Z160⟩,(R u57 Z1242 57),(R u57 Z2074 57),(R u57 Z2955 57)⟩,⟨(R u76 Z500 76),Z1541,(R u14 Z2345 14),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩,⟨Z906,Z1749,(R Z2615 u179 179),Z3872⟩,⟨(R u85 Z1069 85),(R u101 Z1894 101),Z2796,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4079,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1111 85),(R u101 Z1938 101),(R u56 Z2860 56)⟩,⟨Z285,(R (R Z1336 u92 92) u122 122),(R (R Z2167 u108 108) u122 122),(R u57 Z3118 57)⟩,⟨(R u14 Z687 14),(R Z1603 u79 79),(R u15 Z2392 15),Z3501⟩,⟨(R u91 Z967 91),Z1784,Z2651,Z3984⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4101,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1167 85),(R u101 Z1986 101),(R u57 Z2921 57)⟩,⟨Z400,(R u21 Z1462 21),Z2276,(R Z3183 u190 190)⟩,⟨(R u15 (R u14 Z780 14) 15),Z1648,(R (R Z2459 u64 64) u176 176),Z3639⟩,⟨(R (R Z1015 u28 28) u148 148),Z1817,(R u60 Z2667 60),Z4003⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4119,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u56 Z1202 56),(R u56 Z2028 56),(R u121 Z2942 121)⟩,⟨Z459,(R u14 Z1514 14),Z2329,Z3245⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1704 65) 101),(R Z2567 u178 178),Z3773⟩,⟨(R u21 Z1044 21),(R Z1868 u108 108),(R u101 (R u85 Z2745 85) 101),(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4141,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u121 Z1268 121),(R u121 Z2096 121),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u15 Z530 15),Z1553,(R u14 Z2349 14),Z3321⟩,⟨Z922,Z1753,(R Z2620 u179 179),Z3903⟩,⟨(R u21 Z1077 21),(R u101 Z1901 101),(R Z2802 u120 120),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4083,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1130 21),Z1957,(R u56 Z2872 56)⟩,⟨(R (R Z298 u69 69) u78 78),(R (R Z1340 u92 92) u122 122),(R (R Z2191 u44 44) u171 171),(R u121 Z3137 121)⟩,⟨(R (R u14 Z695 14) u142 142),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2399,Z3519⟩,⟨(R u91 Z971 91),Z1791,(R u60 Z2655 60),Z3991⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4105 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1171 85),(R u101 Z1996 101),(R u57 Z2925 57)⟩,⟨Z404,(R u85 Z1487 85),(R u37 Z2287 37),Z3204⟩,⟨(R u15 Z787 15),(R Z1655 u92 92),(R u57 Z2490 57),Z3649⟩,⟨Z1021,Z1825,Z2689,Z4008⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4125,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1216,Z2033,(R u60 (R u57 Z2947 57) 60)⟩,⟨(R u14 Z476 14),Z1518,Z2335,Z3259⟩,⟨Z883,Z1726,(R Z2589 u122 122),Z3817⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1875 37),(R u56 Z2765 56),Z4029⟩⟩,⟨⟨⟨Z179,Z4147,Z179,Z179⟩,(R u121 Z1280 121),(R u121 Z2109 121),(R u57 Z3013 57)⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),Z1562,(R (R Z2378 u78 78) u112 112),Z3327⟩,⟨Z926,Z1758,Z2630,Z3907⟩,⟨(R u21 Z1082 21),(R u37 Z1907 37),(R u56 Z2812 56),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4087,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1141 21),(R u37 Z1961 37),(R (R u56 Z2882 56) u184 184)⟩,⟨Z333,(R (R u91 (R Z1391 u75 75) 91) u92 92),(R (R Z2195 u44 44) u171 171),Z3158⟩,⟨(R u15 Z734 15),Z1634,Z2420,Z3545⟩,⟨(R u91 Z982 91),Z1799,(R u56 Z2659 56),Z3995⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4109,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u56 Z1189 56),(R u101 Z2000 101),(R (R u57 Z2929 57) u185 185)⟩,⟨(R u1 Z414 1),(R u14 Z1503 14),(R u101 Z2310 101),(R Z3209 u122 122)⟩,⟨Z797,Z1659,Z2541,Z3665⟩,⟨Z1031,(R (R Z1843 u44 44) u164 164),(R (R Z2699 u120 120) u124 124),Z4016⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4131,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1225,(R (R Z2061 u112 112) u120 120),(R u57 Z2951 57)⟩,⟨(R u76 Z488 76),Z1530,Z2341,Z3263⟩,⟨Z898,Z1732,Z2594,Z3866⟩,⟨(R u85 Z1064 85),(R u101 Z1889 101),(R u56 Z2769 56),Z4036⟩⟩,⟨⟨⟨Z183,Z4153,Z183,Z183⟩,Z1305,Z2135,(R u121 Z3039 121)⟩,⟨(R u15 (R u14 Z619 14) 15),(R Z1575 u27 27),Z2383,Z3359⟩,⟨Z930,Z1765,Z2643,Z3911⟩,⟨(R u85 Z1103 85),(R u37 Z1912 37),Z2823,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4074,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1108 85),(R u101 Z1935 101),Z2852⟩,⟨⟨Z190,Z4167,Z190,Z190⟩,(R Z1313 u154 154),Z2148,(R u57 Z3111 57)⟩,⟨(R u14 Z678 14),Z1588,(R u15 Z2389 15),Z3496⟩,⟨Z946,Z1774,(R u56 Z2648 56),Z3981⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4094,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u85 Z1157 85),(R u37 Z1974 37),(R u57 Z2917 57)⟩,⟨Z359,(R u21 Z1452 21),(R (R Z2220 u75 75) u108 108),(R (R Z3180 u64 64) u190 190)⟩,⟨(R (R u15 Z748 15) u143 143),Z1642,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3613⟩,⟨(R Z1012 u148 148),Z1811,(R u60 (R u56 Z2664 56) 60),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4116,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u56 Z1197 56),Z2022,(R u121 Z2939 121)⟩,⟨(R u65 Z441 65),Z1511,(R u101 Z2320 101),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),(R Z2562 u178 178),Z3756⟩,⟨(R Z1039 u92 92),(R Z1865 u108 108),(R u37 (R u21 Z2720 21) 37),Z4022⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4136 u112 112),(R Z163 u12 12),(R Z163 u12 12)⟩,(R u57 Z1245 57),(R u57 Z2076 57),(R u57 Z2956 57)⟩,⟨(R u76 Z501 76),Z1544,Z2346,Z3317⟩,⟨Z908,Z1750,(R Z2616 u179 179),Z3899⟩,⟨(R u85 Z1073 85),(R u101 Z1895 101),Z2797,(R Z4041 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4080,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1112 85),(R u101 Z1939 101),(R u56 Z2862 56)⟩,⟨Z289,(R (R Z1337 u92 92) u122 122),(R Z2168 u122 122),(R u57 Z3124 57)⟩,⟨(R u14 Z689 14),Z1606,Z2394,Z3505⟩,⟨Z968,Z1785,(R u60 (R u56 Z2652 56) 60),Z3987⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4102,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1168 85),(R u101 Z1987 101),(R u57 Z2922 57)⟩,⟨Z401,(R u21 Z1464 21),(R u37 Z2278 37),(R (R Z3184 u64 64) u190 190)⟩,⟨(R u15 (R u14 Z781 14) 15),Z1652,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3641⟩,⟨Z1016,Z1818,Z2676,Z4004⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4122,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1203,Z2029,(R u121 Z2943 121)⟩,⟨(R u14 Z465 14),Z1515,Z2330,Z3247⟩,⟨(R u85 (R u65 Z868 65) 85),Z1712,Z2583,Z3774⟩,⟨(R u21 Z1046 21),(R Z1869 u108 108),(R u101 (R u85 Z2746 85) 101),Z4026⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4142,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u121 Z1271 121),(R u121 Z2100 121),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u76 Z602 76),(R u15 Z1556 15),Z2361,Z3322⟩,⟨Z923,Z1754,Z2626,Z3904⟩,⟨(R u21 Z1078 21),(R u101 (R Z1904 u69 69) 101),(R Z2803 u120 120),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1131 21),Z1958,(R u56 Z2875 56)⟩,⟨(R u15 Z308 15),(R (R u91 (R Z1388 u75 75) 91) u92 92),(R (R Z2192 u44 44) u171 171),(R u121 Z3138 121)⟩,⟨(R u15 Z727 15),(R (R Z1630 u64 64) u160 160),(R u15 Z2400 15),Z3521⟩,⟨Z972,Z1796,(R u60 Z2656 60),Z3992⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4106,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1182,(R u101 Z1997 101),(R u57 Z2926 57)⟩,⟨Z405,Z1496,(R u37 Z2290 37),(R Z3205 u122 122)⟩,⟨(R u14 Z791 14),Z1656,Z2511,Z3651⟩,⟨Z1022,Z1831,(R (R Z2694 u120 120) u124 124),Z4013⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4126,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1219,Z2044,(R u60 (R u57 Z2948 57) 60)⟩,⟨(R u14 Z477 14),(R u14 Z1519 14),(R u14 Z2336 14),Z3260⟩,⟨Z894,Z1727,(R Z2591 u122 122),Z3820⟩,⟨(R u85 Z1060 85),(R u37 Z1879 37),(R u56 Z2766 56),Z4032⟩⟩,⟨⟨⟨Z180,Z4148,Z180,Z180⟩,Z1288,Z2112,(R u121 Z3036 121)⟩,⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R u15 Z1563 15),(R (R Z2379 u78 78) u112 112),Z3328⟩,⟨Z927,Z1760,Z2639,Z3908⟩,⟨(R u21 Z1083 21),(R u37 Z1908 37),(R u56 Z2813 56),Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4088,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1142 21),(R u37 Z1969 37),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨Z336,(R (R u91 (R Z1392 u75 75) 91) u92 92),Z2207,Z3166⟩,⟨(R u15 Z735 15),Z1635,Z2425,Z3551⟩,⟨Z985,Z1800,(R u56 Z2660 56),Z3996⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4112,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u56 Z1191 56),Z2011,(R u121 Z2935 121)⟩,⟨(R u1 Z420 1),Z1504,(R u101 Z2311 101),(R Z3210 u122 122)⟩,⟨(R u76 Z820 76),(R u37 (R u1 Z1666 1) 37),Z2547,Z3666⟩,⟨Z1034,(R (R Z1844 u44 44) u164 164),Z2700,Z4017⟩⟩,⟨⟨⟨Z141,Z4132,Z141,Z141⟩,(R Z1230 u120 120),Z2064,(R u57 Z2952 57)⟩,⟨(R u76 Z489 76),Z1533,(R u14 Z2342 14),Z3294⟩,⟨Z899,Z1734,Z2606,Z3868⟩,⟨(R u85 Z1065 85),(R u101 Z1890 101),Z2770,Z4037⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4158,(R u76 Z184 76),(R u76 Z184 76)⟩,(R (R Z1309 u28 28) u154 154),(R (R Z2138 u44 44) u170 170),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u15 (R u14 Z621 14) 15),(R u91 Z1580 91),Z2385,Z3488⟩,⟨Z932,Z1770,Z2644,Z3912⟩,⟨(R u85 Z1104 85),(R u37 Z1913 37),Z2824,(R Z4070 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4077,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1109 85),(R u101 Z1936 101),(R Z2855 u120 120)⟩,⟨(R u14 Z261 14),(R (R Z1314 u28 28) u154 154),(R (R Z2164 u108 108) u122 122),(R u57 Z3112 57)⟩,⟨(R u14 Z683 14),(R u91 Z1592 91),Z2390,Z3498⟩,⟨(R Z957 u27 27),Z1775,(R u60 Z2649 60),Z3982⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4099,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1159 85),(R Z1983 u167 167),(R u57 Z2918 57)⟩,⟨(R Z377 u136 136),(R u21 Z1456 21),(R (R Z2221 u75 75) u108 108),(R (R Z3181 u64 64) u190 190)⟩,⟨Z777,Z1646,(R (R Z2457 u44 44) u176 176),Z3632⟩,⟨(R (R Z1013 u28 28) u148 148),Z1813,(R u60 (R u56 Z2665 56) 60),Z4001⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4117,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u56 Z1200 56),(R u56 Z2023 56),(R u121 Z2940 121)⟩,⟨(R u65 Z450 65),(R u14 Z1512 14),(R u101 Z2322 101),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),(R Z2563 u178 178),Z3765⟩,⟨(R Z1040 u92 92),(R Z1866 u108 108),(R u101 (R u85 Z2736 85) 101),Z4023⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4139 u112 112),(R u76 Z172 76),(R u76 Z172 76)⟩,(R Z1256 u27 27),(R u57 Z2080 57),Z2999⟩,⟨Z505,(R Z1547 u78 78),(R u14 Z2347 14),Z3318⟩,⟨Z920,Z1751,(R Z2618 u179 179),Z3900⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1896 101),Z2798,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4081,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1128,(R u101 Z1940 101),(R u56 Z2863 56)⟩,⟨(R (R Z294 u69 69) u78 78),(R (R Z1338 u92 92) u122 122),(R (R Z2169 u108 108) u122 122),Z3129⟩,⟨(R u14 Z690 14),(R (R Z1627 u28 28) u160 160),(R u15 Z2395 15),Z3506⟩,⟨Z969,Z1787,(R u56 Z2653 56),Z3988⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4103,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1169 85),(R u101 Z1988 101),(R u57 Z2923 57)⟩,⟨Z402,(R u85 Z1475 85),(R u37 Z2281 37),Z3198⟩,⟨(R u15 Z785 15),(R Z1653 u92 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3644⟩,⟨Z1018,Z1819,Z2677,Z4006⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4123,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1213,(R u56 Z2030 56),(R u121 Z2944 121)⟩,⟨(R u14 Z466 14),(R u14 Z1516 14),Z2332,Z3257⟩,⟨(R u85 (R u65 Z873 65) 85),Z1723,Z2586,Z3811⟩,⟨(R u21 Z1052 21),(R Z1870 u108 108),Z2753,Z4027⟩⟩,⟨⟨⟨Z177,Z4143,Z177,Z177⟩,(R u121 (R u91 Z1274 91) 121),(R u121 Z2102 121),(R u57 Z3010 57)⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),Z1557,Z2372,Z3323⟩,⟨Z924,Z1755,Z2627,Z3905⟩,⟨(R u21 Z1080 21),Z1905,Z2806,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4085 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1133 21),(R u37 Z1959 37),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u15 Z317 15),(R (R u91 Z1389 91) u92 92),(R (R Z2193 u44 44) u171 171),(R u121 Z3143 121)⟩,⟨(R u15 Z730 15),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u15 Z2401 15),Z3524⟩,⟨(R u91 Z980 91),Z1797,Z2657,Z3993⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4107,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1187,(R u101 Z1998 101),(R u57 Z2927 57)⟩,⟨Z406,Z1500,(R Z2299 u173 173),(R Z3206 u122 122)⟩,⟨(R u14 Z792 14),(R Z1657 u92 92),(R u121 Z2516 121),Z3661⟩,⟨Z1025,(R (R Z1839 u44 44) u164 164),(R (R Z2695 u120 120) u124 124),Z4014⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4127,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1220,Z2050,(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u14 Z478 14),(R u14 Z1520 14),(R u14 Z2339 14),Z3261⟩,⟨Z896,Z1728,(R Z2592 u122 122),Z3823⟩,⟨(R u85 Z1061 85),(R u37 Z1885 37),(R u56 Z2767 56),Z4033⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4149,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1293,Z2117,(R u121 Z3037 121)⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R u15 Z1569 15),(R (R Z2381 u78 78) u112 112),Z3351⟩,⟨Z928,Z1761,Z2641,(R Z3909 u112 112)⟩,⟨(R u21 Z1085 21),(R u37 Z1910 37),(R u56 Z2814 56),Z4067⟩⟩⟩,⟨⟨⟨⟨Z35,Z4089,Z35,Z35⟩,(R u21 Z1144 21),(R u37 Z1970 37),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨(R (R Z350 u69 69) u79 79),(R u91 (R Z1393 u75 75) 91),(R Z2217 u108 108),Z3167⟩,⟨(R u15 Z736 15),Z1636,(R (R Z2430 u79 79) u112 112),Z3559⟩,⟨Z989,Z1801,(R u60 Z2661 60),Z3997⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4113,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1193,Z2016,(R u121 Z2936 121)⟩,⟨(R Z429 u137 137),(R u14 Z1506 14),(R u101 Z2313 101),Z3211⟩,⟨(R (R (R Z827 u78 78) u79 79) u112 112),(R u37 (R u1 Z1672 1) 37),Z2548,Z3668⟩,⟨(R Z1036 u92 92),Z1847,(R u37 (R u21 Z2710 21) 37),Z4019⟩⟩,⟨⟨⟨Z151,(R Z4133 u112 112),Z151,Z151⟩,(R Z1231 u120 120),(R u57 Z2067 57),(R u57 Z2953 57)⟩,⟨Z495,Z1537,Z2343,(R (R (R Z3311 u112 112) u120 120) u124 124)⟩,⟨Z901,Z1735,Z2610,Z3870⟩,⟨(R u85 Z1066 85),(R u101 Z1891 101),Z2771,Z4038⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4159,(R u76 Z185 76),(R u76 Z185 76)⟩,(R (R Z1310 u28 28) u154 154),(R (R Z2140 u44 44) u170 170),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u15 (R u14 Z622 14) 15),Z1583,(R u15 Z2386 15),Z3489⟩,⟨Z934,Z1771,Z2645,Z3913⟩,⟨(R u85 Z1105 85),(R u101 Z1932 101),Z2832,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4078,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1110 85),(R u101 Z1937 101),(R Z2856 u120 120)⟩,⟨(R u14 Z264 14),Z1331,(R (R Z2166 u108 108) u122 122),(R u57 Z3117 57)⟩,⟨(R u14 Z684 14),(R u91 Z1597 91),(R u15 Z2391 15),Z3500⟩,⟨(R Z962 u27 27),Z1782,Z2650,Z3983⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4100,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1166 85),(R u101 Z1985 101),(R u57 Z2919 57)⟩,⟨Z399,(R u21 Z1458 21),(R Z2222 u75 75),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u15 (R u14 Z779 14) 15),Z1647,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3635⟩,⟨(R (R Z1014 u28 28) u148 148),Z1814,(R u56 Z2666 56),Z4002⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4118,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u56 Z1201 56),(R u56 Z2025 56),(R u121 Z2941 121)⟩,⟨(R Z455 u75 75),Z1513,Z2325,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),(R Z2565 u178 178),Z3769⟩,⟨(R Z1041 u92 92),Z1867,(R u101 (R u85 Z2742 85) 101),Z4024⟩⟩,⟨⟨⟨Z173,(R Z4140 u112 112),Z173,Z173⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2093 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u15 Z525 15),(R Z1550 u78 78),(R u14 Z2348 14),Z3319⟩,⟨Z921,Z1752,(R Z2619 u179 179),Z3901⟩,⟨Z1076,(R u101 Z1898 101),Z2799,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4082,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,(R u101 Z1941 101),(R u56 Z2869 56)⟩,⟨(R (R Z297 u69 69) u78 78),(R Z1339 u122 122),Z2170,(R u121 Z3132 121)⟩,⟨(R (R u14 Z692 14) u142 142),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u15 Z2398 15),Z3517⟩,⟨(R u91 Z970 91),Z1788,(R u56 Z2654 56),Z3990⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4104,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1170 85),(R u101 Z1995 101),(R u57 Z2924 57)⟩,⟨Z403,(R u85 Z1481 85),(R u37 Z2284 37),Z3200⟩,⟨(R u15 Z786 15),(R Z1654 u92 92),Z2488,Z3645⟩,⟨Z1019,Z1822,Z2683,Z4007⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4124 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1214,(R u56 Z2031 56),(R (R u121 Z2945 121) u122 122)⟩,⟨Z469,(R u14 Z1517 14),(R u14 Z2333 14),Z3258⟩,⟨(R u85 (R u65 Z875 65) 85),Z1724,(R Z2588 u122 122),Z3816⟩,⟨(R u21 Z1057 21),(R u37 Z1873 37),(R u56 Z2764 56),Z4028⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4146,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u121 (R u91 Z1277 91) 121),(R u121 Z2106 121),(R u57 Z3011 57)⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R u15 Z1561 15),(R (R Z2377 u78 78) u112 112),Z3325⟩,⟨Z925,Z1757,Z2629,Z3906⟩,⟨(R u21 Z1081 21),(R u37 Z1906 37),(R u56 Z2811 56),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4086 u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1140 21),(R u37 Z1960 37),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨Z332,(R (R u91 (R Z1390 u75 75) 91) u92 92),(R (R Z2194 u44 44) u171 171),(R u121 Z3144 121)⟩,⟨(R u15 Z731 15),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u15 Z2402 15),Z3525⟩,⟨Z981,Z1798,(R u60 (R u56 Z2658 56) 60),Z3994⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4108,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1188,(R u101 Z1999 101),(R u57 Z2928 57)⟩,⟨(R u1 Z408 1),Z1501,(R u101 Z2304 101),(R Z3207 u122 122)⟩,⟨(R u14 Z793 14),(R Z1658 u92 92),Z2537,Z3663⟩,⟨Z1027,(R (R Z1842 u44 44) u164 164),(R (R Z2698 u120 120) u124 124),Z4015⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4128,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1222,(R (R Z2058 u112 112) u120 120),(R u60 (R u57 Z2950 57) 60)⟩,⟨Z479,Z1527,Z2340,Z3262⟩,⟨Z897,Z1729,(R Z2593 u122 122),Z3854⟩,⟨(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),(R u56 Z2768 56),Z4035⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4152,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1294,Z2124,(R u121 (R u91 Z3038 91) 121)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u15 Z1573 15),Z2382,Z3352⟩,⟨Z929,Z1763,Z2642,Z3910⟩,⟨(R Z1102 u150 150),(R u37 Z1911 37),(R u56 Z2815 56),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4090,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1145 21),(R u37 Z1971 37),(R u57 Z2915 57)⟩,⟨(R (R Z352 u69 69) u79 79),Z1447,(R (R Z2218 u75 75) u108 108),Z3178⟩,⟨(R u15 Z743 15),Z1640,(R (R Z2432 u79 79) u112 112),Z3560⟩,⟨Z990,Z1808,(R u60 Z2662 60),Z3998⟩⟩,⟨⟨⟨Z87,Z4114,Z87,Z87⟩,Z1194,(R u56 Z2017 56),(R u121 Z2937 121)⟩,⟨(R u65 Z437 65),Z1507,(R u101 Z2316 101),(R (R Z3232 u64 64) u191 191)⟩,⟨Z830,(R u37 (R u1 Z1677 1) 37),Z2551,Z3670⟩,⟨(R Z1037 u92 92),Z1848,(R u37 (R u21 Z2716 21) 37),Z4020⟩⟩,⟨⟨⟨Z157,(R Z4134 u112 112),Z157,Z157⟩,Z1235,(R u57 Z2070 57),(R u57 Z2954 57)⟩,⟨(R u76 Z499 76),Z1539,(R u14 Z2344 14),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩,⟨Z903,Z1737,Z2613,Z3871⟩,⟨(R u85 Z1068 85),(R u101 Z1892 101),Z2778,Z4039⟩⟩,⟨⟨⟨Z186,Z4160,Z186,Z186⟩,(R (R Z1311 u28 28) u154 154),(R (R Z2141 u44 44) u170 170),Z3105⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R u91 Z1584 91),Z2387,Z3491⟩,⟨Z936,Z1772,Z2646,Z3916⟩,⟨(R u85 Z1106 85),(R u101 Z1933 101),Z2849,Z4072⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
