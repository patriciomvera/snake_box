import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12214362166) (lf 57349) (lf 57349)) (lf 819750800901554310) (lf 876635) (lf 1007667)) (node (node (lf 13490069641) (lf 14362173526) (lf 13490069641) (lf 13490069641)) (lf 4362477585) (lf 8265082710607389065360) (lf 1153061709118619838)) (node (lf 10537312389) (lf 106115557138589) (lf 69825498701911) (lf 3260721)) (node (lf 104463940632718) (lf 97926681115943859833552900) (lf 7047274569) (lf 126453501706256))) (node (node (node (lf 873787397950718084) (lf 117660629778496) (lf 873787397950718084) (lf 873787397950718084)) (lf 483373) (lf 630853) (lf 2056371)) (node (node (lf 96216999387271) (lf 15772467302) (lf 96216999387271) (lf 96216999387271)) (lf 3959840787) (lf 46734747664404) (lf 3227907)) (node (lf 14429642899) (lf 11732696719070832541742) (lf 140752589553824) (lf 3293511)) (node (lf 15101075617) (lf 56630151028807) (lf 893035) (lf 126454307012636))) (node (node (node (lf 13221666949) (lf 15301640259) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 6375989263) (lf 17114783927)) (node (lf 7674566190327676371080) (lf 9002857884217955877012) (lf 118211594469526) (lf 3326229)) (node (lf 1319063) (lf 1581121) (lf 8707908163813707907236) (lf 3318163)) (node (lf 1859747) (lf 127008023109831) (lf 1067481769849749676) (lf 14227767331))) (node (node (node (lf 11208417415) (lf 126457259802696) (lf 11208417415) (lf 11208417415)) (lf 7449600047) (lf 12396576851988690042896) (lf 17114816699)) (node (lf 1220629) (lf 2039991) (lf 745557) (lf 3195173)) (node (lf 1946378261) (lf 680003) (lf 131407277777063) (lf 3252619)) (node (lf 1026915284114751620) (lf 114912455614661) (lf 17248936173) (lf 17046986878)))) (node (node (node (node (lf 286727) (lf 117659958689846) (lf 286727) (lf 286727)) (lf 3288653861) (lf 1794253) (lf 67076786634802)) (node (node (lf 95117487743109) (lf 125359358771296) (lf 95117487743109) (lf 95117487743109)) (lf 11879702673) (lf 5839151123) (lf 17249067257)) (node (lf 14295408773) (lf 864795044787617948) (lf 12913153249393756520526) (lf 3211583)) (node (lf 53330676293649) (lf 125908377215173) (lf 8121032777) (lf 10469269532))) (node (node (node (lf 4630585349) (lf 12885778496) (lf 4630585349) (lf 4630585349)) (lf 10994736881380318609442) (lf 15906513101) (lf 9224480056518695862450)) (node (node (lf 13892706439) (lf 16644923512) (lf 13892706439) (lf 13892706439)) (lf 12148170899) (lf 1098995421161226388) (lf 3318163)) (node (lf 12282159239) (lf 140200686117047) (lf 15504023779) (lf 3244363)) (node (lf 106113677893777) (lf 56629748359175) (lf 1941739) (lf 139648446742556))) (node (node (node (lf 1543577607) (lf 876611) (lf 1543577607) (lf 1543577607)) (lf 12684992677) (lf 16040730831) (lf 2039929)) (node (lf 1204243) (lf 30239992635415) (lf 1108003719927611542) (lf 3293463)) (node (lf 87970997764232) (lf 35738289045536) (lf 1892455) (lf 3342691)) (node (lf 6778363941) (lf 7896134315035445444742) (lf 13503584176538450182190) (lf 15033172003))) (node (node (node (lf 1122313) (lf 139651399532616) (lf 1122313) (lf 1122313)) (lf 11745419407) (lf 114912858284177) (lf 999532)) (node (lf 46731190509573) (lf 2040001) (lf 6510256157) (lf 3211559)) (node (lf 720662262378037388) (lf 1728707) (lf 9076870068535266394310) (lf 9663963152)) (node (lf 3154436103) (lf 114912455598217) (lf 17248919761) (lf 13087703092)))) (node (node (node (node (lf 1106053) (lf 12214689846) (lf 1106053) (lf 1106053)) (lf 7046832165) (lf 1925327) (lf 2007251)) (node (node (lf 112711552868493) (lf 136354475212896) (lf 112711552868493) (lf 112711552868493)) (lf 12953460881) (lf 14295916691) (lf 141304358772929)) (node (lf 117110136348821) (lf 69823350956091) (lf 6510338081) (lf 3350935)) (node (lf 1319069) (lf 117111747289221) (lf 16712016103) (lf 105563585773596))) (node (node (node (lf 4630814725) (lf 13422362691) (lf 4630814725) (lf 4630814725)) (lf 1532079) (lf 1695823) (lf 16443547861)) (node (lf 44532435656713) (lf 1482805) (lf 52232641470487) (lf 3326217)) (node (lf 14429642899) (lf 12819325111) (lf 55531981545509) (lf 3178833)) (node (lf 1335331) (lf 98530627489893313900199942) (lf 1941613) (lf 12215148598))) (node (node (node (lf 4764917767) (lf 16643981379) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 16040714383) (lf 1153058410315284712)) (node (lf 1812127763) (lf 30239925518358) (lf 6376087635) (lf 3277083)) (node (lf 14698127515) (lf 17248559295) (lf 61029808136231) (lf 3309933)) (node (lf 55528894341157) (lf 40136939708425) (lf 16040911055) (lf 15435874339))) (node (node (node (lf 4899020805) (lf 126458065109076) (lf 4899020805) (lf 4899020805)) (lf 8781505959783715618958) (lf 123709085556937) (lf 69826438225983)) (node (lf 10182981046450943836164) (lf 549473243359494170) (lf 696397) (lf 3326247)) (node (lf 12819112087) (lf 55530505183301) (lf 9076870068535266164902) (lf 105562780467216)) (node (lf 6912532487) (lf 1044949476249747592) (lf 1153052362330144976) (lf 123157382692916)))) (node (node (node (node (lf 1335431) (lf 12885450816) (lf 1335431) (lf 1335431)) (lf 57177826181128) (lf 1679437) (lf 2023635)) (node (node (lf 918828891648401540) (lf 15772450916) (lf 918828891648401540) (lf 918828891648401540)) (lf 3959857203) (lf 8043744303020015894674) (lf 1157564758855778496)) (node (lf 1252030384766599174) (lf 69823216705591) (lf 15101198496) (lf 3293509)) (node (lf 1319057) (lf 8412634141899923931268) (lf 15638241481) (lf 116558702215196))) (node (node (node (lf 13221568645) (lf 14362001475) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430754) (lf 6375989319) (lf 16712130791)) (node (lf 114908697059469) (lf 29140413874196) (lf 51682885648406) (lf 3178773)) (node (lf 14429905047) (lf 140200551833775) (lf 468429893160960036) (lf 3277139)) (node (lf 811043) (lf 127007486189767) (lf 15906676941) (lf 1335363))) (node (node (node (lf 11208302727) (lf 116561655005256) (lf 11208302727) (lf 11208302727)) (lf 4228259887) (lf 53331750412305) (lf 1007675)) (node (lf 10403111059) (lf 105015642742935) (lf 137453652033690) (lf 3244321)) (node (lf 14698373275) (lf 9445602264933595480224) (lf 495453140528185382) (lf 3244399)) (node (lf 125906229502117) (lf 360328107062231048) (lf 140203773452495) (lf 1925283))) (node (node (node (lf 110510650499207) (lf 139652204838996) (lf 110510650499207) (lf 110510650499207)) (lf 35737416622097) (lf 15101206729) (lf 69826371108926)) (node (lf 14295408787) (lf 16845856923) (lf 12839366270349736509468) (lf 3260715)) (node (lf 87971266216078) (lf 55531042086981) (lf 57731273498697) (lf 116557896908816)) (node (lf 100617059360903) (lf 647235) (lf 1153052362061512880) (lf 15772057652))))) (node (node (node (node (node (lf 155653) (lf 13087719478) (lf 155653) (lf 155653)) (lf 1035927981531652258) (lf 12175328519692063703106) (lf 811091)) (node (node (lf 900799099506311300) (lf 15772336214) (lf 900799099506311300) (lf 900799099506311300)) (lf 11215908654132681342992) (lf 1728595) (lf 1153061709118554302)) (node (lf 12147990677) (lf 106115557073053) (lf 69825498701903) (lf 3227955)) (node (lf 1318945) (lf 117111747322053) (lf 66527500738633) (lf 15771762704))) (node (node (node (lf 1089541) (lf 123158187999296) (lf 1089541) (lf 1089541)) (lf 385059) (lf 7315497029) (lf 1859795)) (node (node (lf 11745239183) (lf 136354877866086) (lf 11745239183) (lf 11745239183)) (lf 92484965266054652776169490) (lf 134154714497220) (lf 3252619)) (node (lf 1237127) (lf 12953575611) (lf 1859683) (lf 3342663)) (node (lf 10805813393) (lf 43435608825863) (lf 909419) (lf 10469859356))) (node (node (node (lf 13221798021) (lf 15302418532) (lf 13221798021) (lf 13221798021)) (lf 11879686309) (lf 7449731087) (lf 16577781975)) (node (lf 7674638256168252850316) (lf 1499191) (lf 135254360342678) (lf 3211543)) (node (lf 1237129) (lf 35738356162593) (lf 9003056068993060733092) (lf 3162467)) (node (lf 1351717) (lf 118211393151111) (lf 1957999) (lf 14228414548))) (node (node (node (lf 13355901063) (lf 13422649416) (lf 13355901063) (lf 13355901063)) (lf 4058562945784431820814) (lf 12396644407632502292496) (lf 16846119099)) (node (lf 29139004465171) (lf 1581237) (lf 6107602973) (lf 3260709)) (node (lf 2214830101) (lf 811075) (lf 128108608413863) (lf 3187075)) (node (lf 1026919682161262724) (lf 110514274869385) (lf 16040960209) (lf 100067638165556)))) (node (node (node (node (lf 548871) (lf 123157516910646) (lf 548871) (lf 548871)) (lf 2617548809) (lf 1925325) (lf 2023669)) (node (node (lf 112709673787525) (lf 126458870415456) (lf 112709673787525) (lf 112709673787525)) (lf 106114751766673) (lf 102157552558725185994768402) (lf 141304358969569)) (node (lf 14295670933) (lf 851282596235411612) (lf 12913288357932669026382) (lf 3277119)) (node (lf 1297071879269613584) (lf 117111478853765) (lf 15638257893) (lf 10940022812))) (node (node (node (lf 1409392645) (lf 15772155968) (lf 1409392645) (lf 1409392645)) (lf 1433773) (lf 14027432077) (lf 16712114405)) (node (node (lf 13892968591) (lf 17046683755) (lf 13892968591) (lf 13892968591)) (lf 12550856883) (lf 1098995421161226388) (lf 3326211)) (node (lf 14429642887) (lf 12953575599) (lf 1876069) (lf 3260747)) (node (lf 123705863938193) (lf 56630687948871) (lf 1958123) (lf 12080021539))) (node (node (node (lf 2617319431) (lf 1925187) (lf 2617319431) (lf 2617319431)) (lf 11611185293) (lf 14027448463) (lf 16712130793)) (node (lf 1543675923) (lf 34638307581975) (lf 778331) (lf 3326231)) (node (lf 1270064574820999186) (lf 4362469408) (lf 61029808365639) (lf 3178861)) (node (lf 3557072901) (lf 8486430125394151096454) (lf 13503516619794991923246) (lf 15033720928))) (node (node (node (lf 1140924423) (lf 117661971955796) (lf 1140924423) (lf 1140924423)) (lf 16040452263) (lf 15101206735) (lf 2089087)) (node (lf 46732801187861) (lf 136352328237236) (lf 794701) (lf 3227943)) (node (lf 846764701413228692) (lf 1859779) (lf 9076870068535266394278) (lf 10939924496)) (node (lf 6912598055) (lf 1044949476249747652) (lf 17248886993) (lf 109963242962996)))) (node (node (node (node (lf 1335429) (lf 15772074038) (lf 1335429) (lf 1335429)) (lf 26390829498376) (lf 1794243) (lf 2007219)) (node (node (lf 95118293049477) (lf 139653010145376) (lf 95118293049477) (lf 95118293049477)) (lf 864788446912544912) (lf 14698602707) (lf 17249018081)) (node (lf 1237015) (lf 35738356211759) (lf 6510223393) (lf 3178821)) (node (lf 10805813393) (lf 125907840311429) (lf 15638257865) (lf 10469531676))) (node (node (node (lf 9463472261) (lf 13423370312) (lf 9463472261) (lf 9463472261)) (lf 1925295) (lf 5436465223) (lf 16443547829)) (node (lf 44533509398537) (lf 29140480991253) (lf 47834326425623) (lf 3178765)) (node (lf 118209782145171) (lf 140200551866551) (lf 59930162274341) (lf 3211601)) (node (lf 303139) (lf 98531217785703672605851654) (lf 7315693645) (lf 12885426211))) (node (node (node (lf 4765048839) (lf 16644595832) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 1071971074416623758) (lf 2056315)) (node (lf 3422740499) (lf 34088551759894) (lf 6376087579) (lf 3326235)) (node (lf 120407060603027) (lf 12953559217) (lf 495453140528414790) (lf 3342701)) (node (lf 55528894275589) (lf 44535120453641) (lf 16040911023) (lf 15436374118))) (node (node (node (lf 4899086345) (lf 14227955796) (lf 4899086345) (lf 4899086345)) (lf 1450033) (lf 14027432137) (lf 69827176546398)) (node (lf 10182981059645083369476) (lf 12819341499) (lf 5704884253) (lf 3162411)) (node (lf 12819062935) (lf 55531042054213) (lf 9076870067985174806694) (lf 9664225296)) (node (lf 56628540203047) (lf 1044949476249731208) (lf 1153052362330144944) (lf 125356405981236)))) (node (node (node (node (lf 1597575) (lf 13087801408) (lf 1597575) (lf 1597575)) (lf 57177826164744) (lf 5436448837) (lf 2023603)) (node (node (lf 918828892453707908) (lf 136354743648356) (lf 918828892453707908) (lf 918828892453707908)) (lf 3557187603) (lf 1744981) (lf 3162371)) (node (lf 1252047976952643590) (lf 69823216672815) (lf 17181712544) (lf 3342661)) (node (lf 1581217) (lf 8412670172895966150788) (lf 16712016073) (lf 117658213859356))) (node (node (node (lf 11074117765) (lf 14362894422) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 7449731143) (lf 16712130775)) (node (lf 97316511015049) (lf 3557064724) (lf 47834259308566) (lf 3227925)) (node (lf 118209782145159) (lf 17114325175) (lf 486445941139210276) (lf 3178845)) (node (lf 1351843) (lf 127008023060679) (lf 15906676909) (lf 1597603))) (node (node (node (lf 13355786375) (lf 117661166649416) (lf 13355786375) (lf 13355786375)) (lf 7449485359) (lf 53331750395977) (lf 8523833435)) (node (lf 12013756563) (lf 9076653868811560468630) (lf 6510305365) (lf 3293473)) (node (lf 981886983818403986) (lf 1597507) (lf 495452590436827174) (lf 3285391)) (node (lf 125905692565637) (lf 468414498119122952) (lf 140203773452463) (lf 16643981347))) (node (node (node (lf 13490004103) (lf 123159664394326) (lf 13490004103) (lf 13490004103)) (lf 4362477613) (lf 123709085524113) (lf 572024230268092478)) (node (lf 99516339626131) (lf 9224227824150620029082) (lf 53332690034775) (lf 3309867)) (node (lf 104464343318678) (lf 55531042021381) (lf 7047274597) (lf 117657408552976)) (node (lf 127005875364007) (lf 745551) (lf 1153051262549885104) (lf 136351522422836))))) (node (node (node (node (node (lf 286725) (lf 109963377180726) (lf 286725) (lf 286725)) (lf 1035923583015338118) (lf 1695949) (lf 811059)) (node (node (lf 9887797121271134789636) (lf 136353804124246) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 106114751783057) (lf 5839167571) (lf 1153061708850118846)) (node (lf 14295474325) (lf 103915996946589) (lf 69825364451415) (lf 3277107)) (node (lf 35736342732817) (lf 125907840344261) (lf 8121032805) (lf 136349106503696))) (node (node (node (lf 1409359877) (lf 125357211287616) (lf 1409359877) (lf 1409359877)) (lf 483375) (lf 893005) (lf 1859763)) (node (node (lf 13892722831) (lf 139653412798566) (lf 13892722831) (lf 13892722831)) (lf 12282405043) (lf 117112082825364) (lf 3260675)) (node (lf 1499287) (lf 140200686117051) (lf 6913040483) (lf 3162443)) (node (lf 12953329821) (lf 56630687899719) (lf 876643) (lf 15771861020))) (node (node (node (lf 7231862348606289805445) (lf 15435874371) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686285) (lf 4058707078566841466894) (lf 16577781943)) (node (lf 7674638256168252850312) (lf 34638307680295) (lf 1108003719927611542) (lf 3227927)) (node (lf 1220745) (lf 4362584112) (lf 9003074083391570215076) (lf 3228003)) (node (lf 3557138469) (lf 127007486173319) (lf 69826438291535) (lf 14362001443))) (node (node (node (lf 13356032135) (lf 15772221512) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 123709085573321) (lf 1144052309766652090)) (node (lf 46732801122323) (lf 16711688373) (lf 745501) (lf 3309861)) (node (lf 103914386186381) (lf 1614019) (lf 127008828350631) (lf 3219847)) (node (lf 1368103) (lf 114912455614601) (lf 16040927409) (lf 105565196386356)))) (node (node (node (node (lf 548883) (lf 125356540198966) (lf 548883) (lf 548883)) (lf 3288653833) (lf 1695939) (lf 2056437)) (node (node (lf 95118293082253) (lf 15033262176) (lf 95118293082253) (lf 95118293082253)) (lf 12953460909) (lf 14430150867) (lf 17249067233)) (node (lf 99516339626117) (lf 1564735) (lf 1843297) (lf 3309887)) (node (lf 1297089471455658000) (lf 125907571875973) (lf 136904835916005) (lf 98966515908636))) (node (node (node (lf 2483200005) (lf 136352327729216) (lf 2483200005) (lf 2483200005)) (lf 1417379) (lf 13758931085) (lf 16712114389)) (node (node (lf 927837190414786694) (lf 17047576702) (lf 927837190414786694) (lf 927837190414786694)) (lf 12282388627) (lf 134154714382484) (lf 3350935)) (node (lf 14429905047) (lf 140200686117039) (lf 59930162520133) (lf 3293515)) (node (lf 15100813457) (lf 56630151012359) (lf 1925347) (lf 12080930868))) (node (node (node (lf 4764803079) (lf 1597547) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 16040714439) (lf 17249018101)) (node (lf 3422724115) (lf 34088551858214) (lf 745555) (lf 3162395)) (node (lf 10537361555) (lf 12953575613) (lf 61029808365607) (lf 3195245)) (node (lf 6778429477) (lf 8486466157489704943750) (lf 13503584176538449985582) (lf 15301640227))) (node (node (node (lf 4899020807) (lf 123159530176596) (lf 4899020807) (lf 4899020807)) (lf 12819226767) (lf 123709085573265) (lf 69827243663423)) (node (lf 46732801122309) (lf 4228341811) (lf 6510190621) (lf 3260711)) (node (lf 846764701413179532) (lf 1613893) (lf 8781695141208057757862) (lf 98965710602256)) (node (lf 3691307015) (lf 936859236700815496) (lf 17248886961) (lf 116560312827956)))) (node (node (node (node (lf 1597573) (lf 136351656640566) (lf 1597573) (lf 1597573)) (lf 57177826181156) (lf 1925339) (lf 2056439)) (node (node (lf 112710479093893) (lf 126459138850916) (lf 112710479093893) (lf 112710479093893)) (lf 1466419) (lf 14430134419) (lf 17249018049)) (node (lf 47832446984211) (lf 69823350956087) (lf 53332622835744) (lf 3195205)) (node (lf 12953329821) (lf 125908377182341) (lf 136904835915977) (lf 13087506460))) (node (node (node (lf 10000343173) (lf 14227767363) (lf 10000343173) (lf 10000343173)) (lf 1532067) (lf 6376005711) (lf 16443416757)) (node (lf 2951623176328392572936) (lf 3557179428) (lf 52232641372183) (lf 3244301)) (node (lf 12282159239) (lf 17114325179) (lf 486445941139456068) (lf 3293521)) (node (lf 319523) (lf 98531217821735768159698950) (lf 7315693613) (lf 12886237248))) (node (node (node (lf 9597689991) (lf 17046683715) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 1712209) (lf 1040507)) (node (lf 10134659219) (lf 12282388647) (lf 14698569883) (lf 3178785)) (node (lf 12550627475) (lf 12953460897) (lf 495453140528414758) (lf 3162479)) (node (lf 88255274414894044026257412) (lf 44535120437257) (lf 17114718415) (lf 876579))) (node (node (node (lf 9740205138888510980100) (lf 15772319828) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4362477615) (lf 15101206733) (lf 69827176546366)) (node (lf 10537312403) (lf 12819325083) (lf 696349) (lf 3195179)) (node (lf 12819062927) (lf 46734143692805) (lf 1908841) (lf 13087408144)) (node (lf 56628540137479) (lf 647245) (lf 1071986469257216176) (lf 126455917625396)))) (node (node (node (node (lf 1335443) (lf 109964048269376) (lf 1335443) (lf 1335443)) (lf 385069) (lf 663629) (lf 2056419)) (node (node (lf 1215997189231337478) (lf 139653278580836) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 3959873587) (lf 5704933397) (lf 3187075)) (node (lf 1237139) (lf 11732417495893935570990) (lf 140752589553824) (lf 3211591)) (node (lf 1843361) (lf 1630279) (lf 1117020816129425608) (lf 123155772080156))) (node (node (node (lf 13221601413) (lf 15033172035) (lf 13221601413) (lf 13221601413)) (lf 3288703013) (lf 5302181903) (lf 17114783975)) (node (lf 114908697059465) (lf 12685058213) (lf 51682885550102) (lf 3277077)) (node (lf 10134659209) (lf 17114325167) (lf 9003074085041039229124) (lf 3211615)) (node (lf 1368227) (lf 118210990497927) (lf 15906480301) (lf 13422362659))) (node (node (node (lf 11208351879) (lf 123158724870216) (lf 11208351879) (lf 11208351879)) (lf 4228243495) (lf 44535388905489) (lf 8523833403)) (node (lf 14161240211) (lf 1499317) (lf 794715) (lf 3326241)) (node (lf 1286173) (lf 565315) (lf 135805726957799) (lf 3309935)) (node (lf 125906229436549) (lf 468418346611163144) (lf 131407143362735) (lf 16644333688))) (node (node (node (lf 9731907717) (lf 125358687682646) (lf 9731907717) (lf 9731907717)) (lf 3288702993) (lf 14027399313) (lf 1153061709118619886)) (node (lf 117108525670547) (lf 106115557187741) (lf 69825498701915) (lf 3326251)) (node (lf 104464343318670) (lf 97926090784102505085681668) (lf 66527500755017) (lf 123154966773776)) (node (lf 127005338427527) (lf 876623) (lf 1007715) (lf 139650057355316))))) (node (node (node (node (node (lf 155655) (lf 116560447045686) (lf 155655) (lf 155655)) (lf 8486322024707295297670) (lf 1679555) (lf 679987)) (node (node (lf 86321394720901) (lf 139652339056726) (lf 86321394720901) (lf 86321394720901)) (lf 12953460911) (lf 6107619411) (lf 1148555360443678910)) (node (lf 12147925125) (lf 864795044787683500) (lf 69825364418639) (lf 3162431)) (node (lf 53330676293661) (lf 112713432342661) (lf 7047258185) (lf 139647641436176))) (node (node (node (lf 2483101701) (lf 126456722931776) (lf 2483101701) (lf 2483101701)) (lf 876603) (lf 14027432133) (lf 1728691)) (node (node (lf 11745222791) (lf 16643981419) (lf 11745222791) (lf 11745222791)) (lf 12550840499) (lf 134154714497172) (lf 3293443)) (node (lf 1761431) (lf 12953575607) (lf 106993846205060452603936802) (lf 3195211)) (node (lf 15100813469) (lf 47833655336967) (lf 1007723) (lf 136349911810076))) (node (node (node (lf 1105927) (lf 15436636262) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 14027448519) (lf 16577650871)) (node (lf 7674638256168252833928) (lf 34638307680279) (lf 135254360244374) (lf 3277079)) (node (lf 1319049) (lf 4362584096) (lf 9003074085041038983332) (lf 3309923)) (node (lf 3020201989) (lf 127008023044231) (lf 69826438291503) (lf 14362632278))) (node (node (node (lf 7305658333200028598407) (lf 136352864600136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819226791) (lf 14027448521) (lf 1007725)) (node (lf 29139004465157) (lf 2039989) (lf 794709) (lf 3326245)) (node (lf 6936696433977169445004) (lf 1630403) (lf 131407143297191) (lf 85771570872336)) (node (lf 3691372583) (lf 128106595147913) (lf 17248936145) (lf 12080144436)))) (node (node (node (node (lf 9518817198302440767492) (lf 126456051843126) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3288637449) (lf 1794255) (lf 2007267)) (node (node (lf 112710479126669) (lf 15772418144) (lf 112710479126669) (lf 112710479126669)) (lf 11879686289) (lf 14698586323) (lf 17249067201)) (node (lf 117108525670533) (lf 35738356244535) (lf 6510338129) (lf 3326271)) (node (lf 1297089473536073756) (lf 125908377247941) (lf 128108608659657) (lf 100066027552796))) (node (node (node (lf 4630683653) (lf 139650862661696) (lf 4630683653) (lf 4630683653)) (lf 1925293) (lf 1062963875027648652) (lf 16712114357)) (node (node (lf 1187857) (lf 139654620758136) (lf 1187857) (lf 1187857)) (lf 6863008549520194945170) (lf 1761367) (lf 3178761)) (node (lf 12282159251) (lf 17114341567) (lf 59930162520101) (lf 3342667)) (node (lf 15101075617) (lf 56630687883271) (lf 2056427) (lf 12214255651))) (node (node (node (lf 2617434119) (lf 1925315) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 13893165199) (lf 17249018089)) (node (lf 5570207763) (lf 34088551858198) (lf 1007707) (lf 3195163)) (node (lf 12550643867) (lf 12953575601) (lf 56631493189671) (lf 3244397)) (node (lf 6778298373) (lf 1646665) (lf 17114718439) (lf 15302156388))) (node (node (node (lf 1140924421) (lf 125358553464916) (lf 1140924421) (lf 1140924421)) (lf 16040452239) (lf 14027448465) (lf 69827243532351)) (node (lf 10182836931262867980292) (lf 8254906427) (lf 794653) (lf 3309863)) (node (lf 12819112091) (lf 46734412161093) (lf 9076843046387410583718) (lf 100065222246416)) (node (lf 6912663591) (lf 1044945627757707400) (lf 15638077617) (lf 117659824472116)))) (node (node (node (node (lf 1204359) (lf 139650191573046) (lf 1204359) (lf 1204359)) (lf 57177155076104) (lf 1053962173398220994) (lf 2023651)) (node (node (lf 112711552966797) (lf 15301697636) (lf 112711552966797) (lf 112711552966797)) (lf 3691421747) (lf 14698569875) (lf 17248821441)) (node (lf 47832446984199) (lf 69823350956079) (lf 17181712592) (lf 3227973)) (node (lf 15100813469) (lf 7822338331541218279556) (lf 16712016101) (lf 109961632350236))) (node (node (node (lf 11074084997) (lf 14228676692) (lf 11074084997) (lf 11074084997)) (lf 1925307) (lf 7449747535) (lf 17114800375)) (node (lf 2951695242168969052172) (lf 3557179412) (lf 51682885648454) (lf 3211535)) (node (lf 14429642887) (lf 12819292335) (lf 486445941139456036) (lf 3227987)) (node (lf 417827) (lf 118211393167559) (lf 13429720636300764741676) (lf 548899))) (node (node (node (lf 10134560903) (lf 17047249022) (lf 10134560903) (lf 10134560903)) (lf 3288719399) (lf 53331750412361) (lf 1007707)) (node (lf 10403094675) (lf 12819292327) (lf 16846119067) (lf 3211553)) (node (lf 14698111123) (lf 17248559281) (lf 468430992672604198) (lf 3211631)) (node (lf 99517413499013) (lf 468418346611163204) (lf 17114718383) (lf 1335403))) (node (node (node (lf 9731907719) (lf 136353669906516) (lf 9731907719) (lf 9731907719)) (lf 3288719377) (lf 14027432081) (lf 69827176415294)) (node (lf 12147925139) (lf 12550824091) (lf 630813) (lf 3244331)) (node (lf 855771900466610318) (lf 55530236715013) (lf 66527500755045) (lf 109960827043856)) (node (lf 88859811120685952352403462) (lf 630851) (lf 1153052362329948336) (lf 12080472116)))) (node (node (node (node (lf 1597587) (lf 116561118134336) (lf 1597587) (lf 1597587)) (lf 368675) (lf 7315529805) (lf 2056403)) (node (node (lf 9731956871) (lf 15435915366) (lf 9731956871) (lf 9731956871)) (lf 3691405331) (lf 5704818709) (lf 3195139)) (node (lf 12282159251) (lf 11732696719620923932718) (lf 140752589553824) (lf 3227975)) (node (lf 15100813457) (lf 47834058006599) (lf 1925227) (lf 125354795368476))) (node (node (node (lf 11074183301) (lf 15033983072) (lf 11074183301) (lf 11074183301)) (lf 7315267629) (lf 7449862223) (lf 17114783959)) (node (lf 6493974569610265067656) (lf 12148056213) (lf 135254360342726) (lf 3293461)) (node (lf 1237141) (lf 9371810785588751548590) (lf 9003074085041039229092) (lf 3244383)) (node (lf 1466531) (lf 127007083520135) (lf 130307497500845) (lf 13423108168))) (node (node (node (lf 13355835527) (lf 125357748158536) (lf 13355835527) (lf 13355835527)) (lf 7449468967) (lf 53331750363153) (lf 17114816731)) (node (lf 7748434236364146507923) (lf 1581239) (lf 6510305309) (lf 3178789)) (node (lf 2214830107) (lf 581699) (lf 131407277777095) (lf 3342703)) (node (lf 810742502000967812) (lf 468418346611146760) (lf 9372022478413690945710) (lf 17046683683))) (node (node (node (lf 13490004101) (lf 126458199326806) (lf 13490004101) (lf 13490004101)) (lf 35737416605713) (lf 15101206673) (lf 9445881521099734106302)) (node (lf 117110136283283) (lf 103916399665309) (lf 53332690001999) (lf 3178801)) (node (lf 104464343285902) (lf 97926681079912863791333380) (lf 8121032807) (lf 125353990062096)) (node (lf 127005875298439) (lf 745539) (lf 1007699) (lf 105565330604086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19da458c3a5096d 0x121425c48b38caa 0xc941968238916b 0x22de2ff8676864b) (w 0x12fa45cc42d0131 0x181416848bb8c7e 0xe9425e48bd8aae 0x15043078546917f)) (q (w 0xc6c0f382cc8a83 0x1a8435186f70452 0x9bc0564547801e 0x186430f867c9183) (w 0x231630082ce9187 0x1292463c6070971 0x129a252c4ad0c22 0xa5c16744ad8c3e))) (q (q (w 0x232e31f84c29193 0x3ec0b348cd824e 0x48c01048cf829a 0x186426348d1823a) (w 0x131e1db84c18982 0x8e2376c75b0dd9 0x154a191c3230656 0x42c25348d38a4a)) (q (w 0x235e24284b691ab 0x194246cc7650e4d 0x1a4428d48db8c5a 0x237e0ce814891bb) (w 0x14e2470c33d0471 0xeec26248e38c06 0x239e2ff867291cb 0xe0c25148e9896e)))) (q (q (q (w 0x235631a88d491d7 0x19da476c3bd0981 0x1d9436748ef862a 0x23c636181188d9f) (w 0x1e62479c19102ed 0x46a47ac78d0216 0xe0c25248f78d86 0x23ee0c8817891f3)) (q (w 0xae247ec4790a41 0x42c43b48ff852e 0x1aa436449018ff6 0x1b260f282cc8d53) (w 0x240e3fe810b10f1 0x100c37d87410e59 0x110c47449058452 0x1ab437e4443887a))) (q (q (w 0x123425346fd8452 0x241e197817e91d3 0x522484c6050a71 0x1d84362490b8322) (w 0x40c08287ec921b 0x109c1f848f591ea 0x1d8439f490f87de 0x1ab436546c58d8a)) (q (w 0x8239fc1190d97 0x1312429c7dd10a6 0xccc11c4911877a 0x1fc40d787e48667) (w 0x69c0d288229227 0x245e24284a0922b 0x19da48cc1a70291 0x181c250491b8cb6))))) (q (q (q (q (w 0x1bee37d8228923b 0x241a48fc19d0a3d 0x20ec46849078342 0x2342490c1270f8e) (w 0xaea468c8370f86 0xa5c15b4923839a 0x249e0408148924b 0x130a09fc13f094d)) (q (w 0xb9c3f64929891a 0xb8417387e29257 0x24be1708806925b 0x150a498c3150599) (w 0x198c31449338712 0x24d623983f28cc7 0xc3416649378706 0x24ee28084b69273))) (q (q (w 0x24f620188d90ead 0x1a24328493f8b96 0x250e30088ee9283 0x14524a2c5011262) (w 0x1d8435049478312 0xf5a4a4c00f0dee 0x16c4334494b873a 0x253e0188216929b)) (q (w 0xad24a8c6210d0d 0x1d843944953852e 0x255e2fe853692ab 0xb324acc4851275) (w 0x73429c495b852e 0x5e417a833e92bb 0x1ab4355495f82fe 0x1ab615480de8d57)))) (q (q (q (w 0x18a24b0c06907b1 0x73410a49638556 0x259e26a862892cb 0xb324b4c31512b5) (w 0x161c29c496b8c02 0x16f420b496d839a 0xd9c2fc85f3088e 0x17e412385f092df)) (q (w 0x25c619d867e848f 0x25ce33f860d0ca1 0x25d62f882470b81 0x8e24bbc2650401) (w 0x111c2fc49798cc2 0x25f62c3821692f7 0x1a8635186a1001d 0x1702351c62b0a79))) (q (q (w 0x25fe2f985f90852 0xf6a4c0c14f02f5 0x44c169498386e6 0x198e2498662930b) (w 0x261e3f583730fe5 0x20124c4c6fd0ebd 0x8a24c5c80d06e6 0x1a243fe49499292)) (q (w 0x1bde37b8228931b 0x14d24c7c6050599 0x1ca420149918bfa 0xc1417f82388e53) (w 0x265641587911327 0x13624cbc6891159 0x266e32f899982a2 0x19da06dc0db055d)))))) (q (q (q (q (q (w 0x1a6c007499d8c02 0xcec343469b8d3a 0x26364a2898c8d3b 0x1a1a4bcc5af12f1) (w 0x6f44bb499f8cbe 0x268624284ba92ef 0x9842e583111311 0x21e24d1c6730cee)) (q (w 0xa5c16849a592d2 0x25f60e6897c934f 0x26a625d860705a1 0x150a4d5c5010979) (w 0x44c0bf49ad872a 0x26be16682d1061a 0x1b324d8c14d02d5 0x181c49d46cd8ec6))) (q (q (w 0x26d614780c29367 0x12924a3c45f128d 0x53406f49b7872a 0xab44ddc0fd1373) (w 0xcd434349bd8922 0x26364c687e4937f 0x18a24e0c07d0181 0xa5c4d749c38932)) (q (w 0x27160a8816a935f 0x271e0ad80dd0c51 0x2726100822b12fd 0x271a4e5c0eb056d) (w 0x135c4b349c78cca 0x36c0c88967938e 0x9a4133818102fe 0x6f410082310466)))) (q (q (q (w 0x18e417082b100ca 0x26aa06dc64d0aca 0x20824e3c113073a 0x7944e3880912d2) (w 0x271c246813e938f 0x36c32682e105d2 0x54433289c2827f 0x4740be82af12ce)) (q (w 0x8c41348267024e 0x6f417081410402 0xbdc31442318562 0x4fc11842af85f2) (w 0x159403283670c72 0x80209fc0db0c9a 0x36c09f8233024a 0xd2a06dc065037a))) (q (q (w 0x6643c3813f8502 0x7944d74231905e 0x8c217bc269102e 0xba410082f70306) (w 0x36c03281bd05c2 0x100c46c873c81b7 0xbde04389c08463 0x2b22b2c661137d)) (q (w 0x44c25d464d84d2 0x36e34480da91b3 0x1fb44b3c1271251 0x36c31c82e709ce) (w 0xba44c687ee935f 0x36c0f2892d05ce 0x6f410040db935e 0x25fa4d7c065131b))))) (q (q (q (q (w 0x8cc13286510c56 0x36c17089af0456 0x36e31c85630ace 0xb844bb862b1391) (w 0x25fe0de88ad0ca2 0x25cc13382e10401 0x25ce03281bd12fe 0x25ca4bfc1830a39)) (q (w 0x158e2b385630c72 0x14622b3c36d0949 0x1a4c4494973888e 0x12a24d7c56301b6) (w 0x1a244d749bf891a 0x181429b45638ac6 0x10a42f949af8572 0x180c2a944298bf2))) (q (q (w 0x28c06249c18976 0x271e23c83ec9387 0x18e42c685290add 0x2736046816c9393) (w 0x12fa4e7c5db0471 0x125426249d18926 0x1282099c6470266 0x17ea471c37311c6)) (q (w 0x8e22b0c5f70ac2 0x151217ec2fd0606 0x1d9438a49d386da 0x2756125816c8e2b) (w 0x275e2e285c71209 0x15aa4ecc6030aad 0x170c2ac49db8a52 0x277e235851e93bb)))) (q (q (q (w 0x129a4f0c39d0ae5 0x276425d49e38212 0xbee0a782fa93cb 0x5aa4f3c5c30ad1) (w 0x15fc43049e9829e 0x18410049eb8b12 0x12ea100c26705b2 0x16c2b749ed874a)) (q (w 0x27c608584a893df 0x19f24f9c61d0cfd 0x190c2b949f58b9e 0x18d424689f093ef) (w 0x1aae355800e93f3 0x15ba4fdc63d0ad5 0x27f6294858b0c86 0x15624ffc07307bd))) (q (q (w 0x28c0bf4a01874a 0xcce19c83329407 0x31a19cc5250aa9 0x14942ab4a0588fe) (w 0x19fa504c3a5140f 0x164c1f84a0b92f2 0xe744f34a0d88f2 0x283e294856893cf)) (q (w 0x2832508c6550ce9 0x175c4bc4a13877e 0x105a50ac6850d02 0x187432f8573108e) (w 0x1c5a50bc67d0b5e 0x25561bf840312aa 0x173c2b288e11429 0x18742a24a198c7a))))))) (q (q (q (q (q (q (w 0x1a0c30a86849437 0xec12581e08d07 0x1a1622888c083c3 0x193245cc03d1171) (w 0x6f4100464d80ba 0x7860dd81e08403 0x1992101c1bd0405 0x16ac2ef46658b5e)) (q (w 0xf361b383cc8bbf 0xf221e5c3670795 0xda424c43c986ce 0xe6e1b2839a8933) (w 0xe621cbc365072d 0x6f4103439986ca 0x8160de8204840f 0x77a2e0c5a90b81))) (q (q (w 0x6ec0f141df8376 0x230631d88da83c7 0x7da2dbc5a10b6d 0x6dc15141f7836a) (w 0x122e1b0848a8547 0xdfa1c0c35d0701 0xd7c1d8437f86ba 0xed61af83b48763)) (q (w 0x17321d9c35f0765 0xd741be45cd8b46 0x17262d185c886fb 0x149a2e5c5a30b95) (w 0x6cc0ea45278b4a 0x26563da899483ab 0xbda499c6311265 0x18c44d642f78346)))) (q (q (q (w 0x27c631a89f0935b 0x25ba504c5791411 0x141c221496f845e 0x275e2d189d68887) (w 0x3a2a3c1b30a8d 0x1a7c00746a78d4e 0x3e352800e8d3f 0x8a2352c6f30451)) (q (w 0x1be411446f38dea 0x1bd638182a28453 0x100a151c7050545 0x1c9c20146f98e4a) (w 0x1c1639584028e07 0x100a392c72d0805 0x1cdc24544038e5e 0x122e39c848a8e4f))) (q (q (w 0x149a395c7450a4d 0x1d1c293472d8e92 0x149e3a185268e5f 0x1d52383c7630e0d) (w 0x1d8c35247378ec6 0x1be63b186f88d4b 0x1b82293c7630a4d 0x1d943a646e18eca)) (q (w 0x1a7e3b2869e8e73 0x1c0a379c7650de5 0x1d8435d47038eca 0x1bae3b086ea8d77) (w 0x1c7a38bc7610e2d 0x1d8437a471f8ec2 0x1c9e3b087268deb 0x1b8a395c7610e55))))) (q (q (q (q (w 0x1d6c38046e38eb6 0x3e3ad800e8e03 0x1c12114c75b0451 0x1d0435f47058eb6) (w 0x1b6e3a086da8d7f 0x1c8238cc7410e31 0x1d0439a47218e82 0x1a9e3a086a68e6b)) (q (w 0x1c3a392c7410e49 0x1c44373470f8e22 0x1b4e38886d28dcf 0x1ac2378c7110de1) (w 0x1c4436046b18e22 0x1b7638886dc8d83 0x82388c84f0041 0xda4010440d881a))) (q (q (w 0xd961b2802086d3 0x823a0c84d0041 0xd9c010435b86b6 0xdae1b5802086cf) (w 0x82203c4070041 0x210c01044138826 0x1d1641980208e87 0x823a3c8370041)) (q (w 0x215c01047499036 0x1d5641d80208e9b 0x823adc8030041 0x20fc0104761908e) (w 0x1d963f480208ec7 0x823bac7750041 0x7c20b40218f2a 0x1e563dd8416803f)))) (q (q (q (w 0x105a00ac015082d 0x1f643ca401b8036 0x1c463ec8710882f 0xd6a3a0c7d70e81) (w 0x7041b5435b8f72 0x1cb60dc872c86d7 0x149a397c1b90e5d 0x6e439545278372)) (q (w 0x1d0e3e787428e57 0x1d1a3a2c7bf0e89 0x1ed43a447478f86 0x1d363f0874c8e93) (w 0x1d6a3aac7c70ea9 0x1f4c3b0475b8f62 0x1d8e3e587628ec3 0x1dd23b2c7ad0ec9))) (q (q (w 0x1e2c010476b8ed6 0x1dd60e689ae8043 0x1e2e094811f0e91 0x1e560e689090569) (w 0x217a3ddc07b1425 0x25223f4c5890b0a 0x72c401c29b0532 0xfca40dc2bb056e)) (q (w 0x20ce23c85990712 0x5400d801f10a5 0xe341f948379152 0xd9241dc59908f2) (w 0x214a41fc129023e 0x15ba421c129023e 0x11d42f848478c8a 0x3ac250484d8b72)))))) (q (q (q (q (q (w 0x1fac1d287f4909f 0x12241d386a090af 0x21a2484c4b9097a 0x145a4d7c89d06e6) (w 0x12441b24a1388d6 0x12aa50ec4a511aa 0x247415b4a1f86da 0x7ac0f889489443)) (q (w 0xa2c14282389447 0xa2e0f78554850b 0x52a48dc4fd1235 0x7bc19c40d181a2) (w 0x289e15382fa944b 0x28a60da81b30429 0xaa424a813101bd 0xb3a515c0fb029a))) (q (q (w 0x14b43044a2d853e 0x28c607084a0945f 0xc9e193832f102d 0x5fa519c607059d) (w 0x10b404d4a35813e 0x28e60f78556946f 0x4442534a3b8a4a 0x6c00f8748947b)) (q (w 0x7b41684a3f802a 0x5400d874c9483 0xcbc1ac4a43915a 0x291e04680be948b) (w 0x19a2476c13711d9 0xe62524c5a10b4e 0x5b4255842d007a 0x1822525c6350222)))) (q (q (q (w 0x18fc3434a4d853a 0x4c409b8852949f 0x96412d867494a3 0x191c09c84c494a7) (w 0x295e0e1821694ab 0x96412b896b14a5 0x29163478a4492d7 0x1bfe14186a50dfd)) (q (w 0x1cc252cc02f0a75 0x118623087318df2 0x12fa52dc3190599 0x296a52ec6430776) (w 0x1aac38d4a5b853a 0x297e1ae802f06fa 0x1bda530c5a50a6d 0x155a176c2ed0dea))) (q (q (w 0x96416646f58c0a 0x2996292860894c7 0x299e0da81b3042d 0x1822534c5930be9) (w 0x1442ab452f8a5e 0x96c12b833894d7 0x29be292853694db 0x29aa538c43f0aa5)) (q (w 0xbc29c4a6b809e 0x29d62e785f894e7 0x296253bc5250a69 0x109429d4a59839e) (w 0x4e416d4a798842 0x19ca53ec64714f7 0x19da53fc5a70b46 0x14d2540c3110cba))))) (q (q (q (q (w 0x173c3414a83884a 0x2a1e1dd8568950b 0x14ea544c5cf0b26 0x10dc3394a8b8b6a) (w 0x2982546c5030a2a 0x16d43344a618b42 0x2a461888346951f 0x19a2297c6670a5d)) (q (w 0x115c1ee49919322 0x2a5602183649527 0x255e2da8957151d 0x85a54bc49d0c11) (w 0x6c3a14a99805a 0x1a1a54dc015003e 0x12344724a9d8b9e 0x2a860ff82da953f))) (q (q (w 0x28fa54ac1bb1529 0xe742604a3f9056 0x16842d285349547 0x2a9e32e8674954b) (w 0x2aa6052846f0185 0xd9a555c14b05e1 0xa341ac4aad803e 0x1a3c1978195142a)) (q (w 0x1c943a885b6955f 0x2ace3af85ca9563 0xb6634382d90991 0x15aa55ac01b1319) (w 0x1bea55bc5930b9e 0xd2255cc27504f6 0x7ec2b54abb862e 0x6c3aa4abd8ba6)))) (q (q (q (w 0x2afe441801f002a 0xc82560c321068d 0x188c2b44ac38e16 0x164c1dd85cf0992) (w 0x2b1e1898348958b 0x1a1a564c30f068d 0x12342644acb8c3a 0x2b3e5408904959b)) (q (w 0x28524a1c943059d 0x282a568c68f064a 0x1a3c1468287064a 0x282e2928538864b) (w 0x155a569c75d0b95 0x14942bd8a250876 0x173c2144ad583de 0x173c19284298b26))) (q (q (w 0x123452e4ad78d1e 0x2b6618688b694bb 0x22ca56dc0ff094d 0xdb41ed4add862a) (w 0x2a2e0e48a8a95bf 0x15aa570c1e90431 0x1a242e7867d0c3a 0x18742b44ae38b22)) (q (w 0x2b8c2e780db0cfa 0x1c92571c6890b22 0x24c2572c50309fa 0x115c28a4ae78c02) (w 0x2bae14e82cc95d3 0x290e456801f1485 0x1a1a576c57b1475 0xa1c11c4aef889a)))))))) (q (q (q (q (q (q (q (w 0xef4556428d851a 0x5440b34aad876e 0x2bce1dd84c095e3 0x26324a1c3151285) (w 0x9ae2b7856904d6 0x2bd60da81b71261 0x2bde1f8803907d5 0x130257cc05707d9)) (q (w 0x12541b44afb930a 0xe6e1cd83ec95fb 0x2fa57fc6550ce5 0xcd433f4b018486) (w 0xa3c14489790472 0x18dc4a04b038bf2 0x7cc4c485cc9283 0x29c61d08a709313))) (q (q (w 0xec2582c3711505 0x7cc1664b0780a6 0x10cc2a94b098626 0x1d5c2e64b0b886e) (w 0xd741eb8830961b 0xcc0614b0f86be 0x9fc1a54b11818a 0xeb40fa85569627)) (q (w 0x173c2c98568875b 0x2a2631f8a88962b 0x15a42b1c5630ad5 0xf2a58bc6370cd6) (w 0x157e2af8b19889a 0x1a9458dc74b0b6d 0x314019809a963b 0x119428f40c38186)))) (q (q (q (w 0x5e413680ac963f 0x2c8e2078b2182f6 0xc92592c68d0a35 0xf2a192c63d0b9e) (w 0x49c2614b2780b6 0x27be02c89ee9653 0x17ea595c5b90a81 0xdc4d64b2d8b72)) (q (w 0x2cc60518176965f 0xdfa599c07b06d1 0x31a59ac69b0e26 0x123c2554b37811a) (w 0x27664ec88b09673 0x2cee2dd81d90a7d 0x36e2b480db0ad5 0x282259ec5290a7d))) (q (q (w 0x110c2224b3f83ca 0x11161c484a28887 0x2b325a0c4790bf5 0x6dc166413b8276) (w 0x19543044b43836a 0x2d1e31689e2968b 0x1e4a5a4c1ef05a1 0x11541ec4b4b82a2)) (q (w 0x2d36349851687b3 0x21125a7c0d706b5 0xd7c2ba85911472 0x278c41a4b5186c6) (w 0x55c3c9835b1396 0xb9c3f3829702a2 0x20d25a9c80109aa 0x2d5e3168b5589ce))))) (q (q (q (q (w 0x2d1c5a74b5396a6 0x2d6626a862d094e 0x20f45adc19d0a35 0x139c41e4b5396a6) (w 0x20d45a9869316bb 0x13d43c94b5396b2 0x2d7e2eb868296b3 0x9be341826f02fd)) (q (w 0x154a5a7c109169d 0x170c2e788450aee 0x182432a88550cfa 0x21041b1836106be) (w 0x2d8e34b851a96c3 0x12925b2c4790a2d 0x20c25b3c10f0716 0x2d3c2534b698712))) (q (q (w 0x11fc28e4b6b89aa 0x20ee03f883a96db 0x18c441a89cb1695 0xa5c30584d716c2) (w 0x195442a868d1002 0xd8c1b082970c12 0x2d4e5a988511002 0x18d441a84f51695)) (q (w 0x20d25a5cb530fce 0x1e4c5b58b5389ea 0x2d625a5cb4b02a2 0x13bc3c94b59834e) (w 0x2d2c41e815116d7 0x2a7631e8a9c9697 0xd7c2e6855b108a 0x1d7c42a836307f2)))) (q (q (q (w 0x28c3b94b6f8dfa 0x1ee411d827f0472 0x14441a58b6f1096 0x1e4c0a7819102fe) (w 0xb2c304865309de 0x12ec25b8113058e 0x21243db836106be 0xc54189830d06c6)) (q (w 0xee42b4427f861e 0x2dc631e85d916df 0x235c5b9c511068d 0x2dd613f835f106a) (w 0x27d25bbc5850a71 0xd7c49d49f58c7a 0x1f40a44b7986c2 0x1dcc0a6835b16f7))) (q (q (w 0x60c0c381890f26 0x11dc00a4b7d969e 0x21c05f80c7014a 0x212c140877300fa) (w 0x2dfe1ad819104e6 0x12ec0898b7d068d 0xd841af827f16ea 0x233213fc8191002)) (q (w 0x139c41a8b75891a 0x4045bd4b7d90aa 0x1dcc0a6835b16f7 0x60c0c381890f26) (w 0xc545be4b81824e 0x206441e8b81068e 0xa5c3044b7d9072 0x2e0e1b183611703)))))) (q (q (q (q (q (w 0x200441e827f16f9 0x129c3058b2884ff 0x2e162468b4f16fb 0xf625c3c46b0a31) (w 0x49c0a4851900d2 0x20c41ae835f033a 0x20d41ae83611462 0x11c400a43d9970a)) (q (w 0x2e1609384c70a32 0xd6a5c4c4650a31 0x2a1a5c2c84b170a 0x11c428c4a878c86) (w 0x2e245c2801f1717 0xf660ce83d91096 0x2e161b0835f0975 0x38408489171069))) (q (q (w 0x2e361ae807f0292 0x245c07089610291 0x5224b0c35d06be 0x2d3c5c7c4a50072) (w 0x146422a8961106a 0xf6a4b0cb8d1062 0xd7c0348b8d8b12 0x44c4b04b9186ba)) (q (w 0xf6441c819d170a 0xbaa13fcb4b04fe 0x5343c98b53143a 0x1ee413f835b01ae) (w 0x1754341427f8c92 0x7c00a835a87b3 0x247a5a9c46b12c3 0xa5c4e54b938d1a)))) (q (q (q (w 0x2e5e225817e972b 0x52403f8b911061 0x2e325ccc35b0336 0x13125c6c35d06be) (w 0x7345bb4b9b8c86 0x2e325bbc36306ba 0x14a41354b9d80e6 0x77a5cfc6430776)) (q (w 0xe242524ba1849a 0x12a45c68b689747 0x2e640a480dd00d2 0x210408986310336) (w 0xd841af8b770976 0x2da617187e7169e 0x21025d2c5531089 0x1234253863116ee))) (q (q (w 0x1f9c5a78b691072 0x12ec41c4b6985c6 0xd7c0898127174f 0x5343c94ba986c2) (w 0x12845cc8bab81d6 0x23925ccc35d06c2 0xd7c51c48e58c86 0x2ea45cc4bad86c6)) (q (w 0x2da441a82e30fce 0x2da441a8a3104fe 0x9fe13f835d06c2 0x12a25a9c47516a5) (w 0x11e457b4b698712 0x2d5441e4af78776 0x2ebe32986089733 0x2ec606b810f06b5))))) (q (q (q (q (w 0xd841af88d90291 0x2ece17387e691b3 0x4040b680330291 0x2ed618a83448067) (w 0x249a5dbc63b0985 0x166c4a04bb98332 0x2ece5c18bb29777 0xd1a5dec6390ca1)) (q (w 0x1a243404bbf862a 0x1f9c5c1865510aa 0x3740ad82f505ce 0x2d3c25386190c3e) (w 0xe446c4b4f8c5a 0x123441c8191094a 0x1f9a46cc35b1762 0x210441882e712da))) (q (q (w 0x236425483950716 0x2144316836306ba 0x23661ad8bb104fe 0x2d3a5d8cbad1089) (w 0x2d2c13f885111b2 0x20045a7814d1002 0x236613f88511696 0x2e625a7c5811759)) (q (w 0xa041a448d991b2 0x2f062e185529733 0x247c5a9c84b16a5 0xbe417a86809787) (w 0x2f0e3458bc285f3 0x2e0a5d9c6551765 0x2e1441c4bc58caa 0x2f0c5d98854978f)))) (q (q (q (w 0x9fc4288b4b1002 0x16345de427f91b2 0x12fc03184c291b3 0x2d465a888009697) (w 0x2ece31d848d1695 0x20f25a7cb4f1061 0xef45a74bbd8d26 0x20625e1c12b0982)) (q (w 0x2f0c4004bc985d2 0x1842604bc384fe 0x2f3609b84c89797 0x18ec5e7c6930ca1) (w 0x188c31d8b4a97a3 0x13143088bd097a7 0x18ec1e3856f00c2 0x13142468b5497ab))) (q (q (w 0x1845ea883d0c76 0x21141e38bd30ade 0x18ec13f8b511786 0x2f4e03084c49787) (w 0x146a5eac4750a41 0x5c0ad8bd7834e 0xbe631c868b05f2 0x135c340816f0a35)) (q (w 0x9fc345863905f2 0xbe631c8ae282df 0x2ef20b7c16f107a 0x1e4a345c85516f2) (w 0x256441e84f517ae 0x1644328862d106a 0xd7c0b788550d16 0x5be31c8bc31072))))))) (q (q (q (q (q (q (w 0x25b2345c5cf162d 0x2d6a4b6c36306ba 0x2c5e41e8ae38d26 0x20625abcb571281) (w 0x140432a82e911de 0x2d6c5ab885496b7 0xe2429e4b5b8b36 0x2ef60f7894496f3)) (q (w 0x20045e18b5b1071 0x21144008b4f162e 0x140456e416f82de 0x2d6e07082b6962f) (w 0x31412282f511c1 0x66404f80c102fe 0x115422f80690ee6 0x1ee41af8b0f07b6))) (q (q (w 0x1624418835d1096 0x42c49287e685eb 0x2da63188b6891c3 0xd741b08a310291) (w 0x2f0e1de890e9463 0x19545c188d50fcd 0x2dd442a4bd9891a 0x2f664008b5517b2)) (q (w 0x48c03d82f51061 0x52407088e085eb 0x4fc3b94bdb8246 0x60c0cd81991032) (w 0x215417a883517b6 0x139c1b0835f1276 0x214413f8bd91072 0x2d2a17ac80102de)))) (q (q (q (w 0x20d25ecc6150c3e 0x38448b88e191c2 0x2f6e476883906ba 0x1ec5ed81230291) (w 0x9fc17a883d033a 0x4ac5e34bdb9002 0x3844704bc78226 0x2f1c5c881491462)) (q (w 0x2f6c418819d11c3 0x5bc42882f5107a 0x21520b7c80104fe 0x6c5a9427f978a) (w 0xe5c07f8a1c85eb 0x14f447081dd152a 0x11d42f488310a7e 0x146c3dc851908f2))) (q (q (w 0x42c5d145e98c66 0x20040ce85e896a7 0x20d45ac85188bd3 0x11e42f4862311aa) (w 0x146422a8b0e96b3 0x20c42be8b91833a 0x17a4294884516b2 0x16645a788448bd3)) (q (w 0x20042f48b598b16 0x2f1e0ce85188bd3 0x3dc154849501bd 0x11e45e34bdb8242) (w 0x2f7e24884a697bb 0x2f7441885831721 0x25822f4c5e91082 0x6141a549618036))))) (q (q (q (q (w 0x11ac42582f49723 0x2586425896085eb 0x2da25f0c1130291 0x1a40a44be38922) (w 0xd741af83da97cb 0x112c05e8b2097cf 0x2ea40bc814900aa 0xadc070819d0a32)) (q (w 0x17a43f3829702de 0xd845a240bd9002 0x6bc28f45e986c6 0x2f45a6885097d3) (w 0x2fb618a82ce97d7 0x2d2a5f7c94104fd 0x15d45e74bf18926 0x2fce07c835a979f))) (q (q (w 0x2f44288bcf161d 0x2fac23c8beb08aa 0x211423c8b4e979f 0x2f442888010c72) (w 0x184426c40bd97d6 0xbd405e8bcf0c1a 0x2fac23a8beb02de 0xbd624a88e4817b)) (q (w 0x18ec1358bcb0add 0x2fca5a7c5950776 0x2fbc4004bcb8212 0x9fe344827e979f) (w 0x18445e288cd10a9 0x200417387e7179e 0x2c5c42a4bc58b36 0x166c05e883d16ae)))) (q (q (q (w 0x2f244008bc51072 0x18b408288e896af 0xb9c13f87e6978b 0x25b4420427f9002) (w 0xb9c3f386510c56 0x2d5c4188b5104fe 0x21545de884492db 0x20044b686370c72)) (q (w 0xba440c80bd107a 0x20e44608b5492db 0x20f45a8827f12da 0x23c063427f817a) (w 0x2d724b6c4771183 0x164c5d84b51817a 0xee41f84b558aea 0x2d760c3834696af))) (q (q (w 0xd6a5d8c07b0819 0xd6a5e4c12b0242 0x2f2426280df077a 0x7444c44bcf82de) (w 0x14e432c8a070aa6 0xd7c2bb85e90c12 0x21243db836107f2 0x9fc428836306ba)) (q (w 0x20624c4c801052e 0x1a3c1868beb96e6 0x2f441e8b610d0e 0x18f42958653052e) (w 0x21544c488450b9e 0x9fc4288b830caa 0x2dd441c4b619002 0xc341978bea97df)))))) (q (q (q (q (q (w 0xd6a5f5c0bd107a 0x2da41ca883111c2 0x42c13f88511002 0x27e40b78bdb091a) (w 0x2da603d814891c3 0x214404f8b9d0ee5 0x2d4c41a4b9d84fe 0x161427388311082)) (q (w 0x214405e883d0b12 0x26342b54bdb84fe 0x173c0518b9d17e7 0x44c42a81790c7a) (w 0x14a441c8b851276 0x2eb40cc884511c2 0x1dcc5ac816f06c2 0xd7440083d708be))) (q (q (w 0x20f45a9883106be 0x83c1a548e1817a 0x20c45878be70a26 0x15a25acc0bd107a) (w 0x188c248835b077e 0x129446a838b0c32 0x21142e98b5916aa 0xc044c98819175a)) (q (w 0x13bc14a87930582 0x14e429a81c30a5e 0xd741b0884b0f72 0x2f441e880106c6) (w 0x238442086350216 0x23865ed8b51106a 0x129c1c58613179d 0x24925a8c48d094a)))) (q (q (q (w 0x200447087e701c2 0x20e45b084b696ab 0x2624422863d16a2 0xd841af83891082) (w 0x129414b85e910aa 0x1f9c273883516aa 0x2f441e880111c2 0x44c5c28bee96b3)) (q (w 0x117c3b981990292 0x20c45f383d700d2 0x20d41ae835f16b2 0xa5c2f4885509ce) (w 0x23843f380bd107a 0x1a1a5aacb551002 0x15ac0f2895b061a 0x14a442a863d0b9e))) (q (q (w 0x211442086530caa 0x1f9c2be85831706 0x9fc428880111c2 0xd6a13fcb550aea) (w 0x42407c8bc91222 0x123413f883116a2 0x2f441e84e7106a 0xe244c488409223)) (q (w 0x182c32184a3108a 0x139c41a848d1222 0x2f441e88e10fce 0x2daa13fc27f1062) (w 0x44c5f5817b0322 0x195442a8b85096e 0x1f9c13f88391706 0x5bc1b0835f11c2))))) (q (q (q (q (w 0x2f640080bd107a 0x25840998bb107dd 0x2f442587b9155a 0x9fe24984c282df) (w 0x2f4096864702de 0x1254594416f926a 0x191c0b7807b06b6 0x191c13f416f817a)) (q (w 0x2582470c0bd1003 0xfbc22388e108e6 0x2f4096807f07e6 0x4b4400416f82de) (w 0x111c2604801817a 0x2f4096880112c2 0x1dcc17b87929003 0x1f9c5c68073109e))) (q (q (w 0x150c41a835b03ba 0x123424a83c3089e 0x130c26086110c46 0x2144096835d06c2) (w 0x20c405e864705c2 0x9fc4b0416f82de 0x191c096880102de 0x191c494416f817a)) (q (w 0x14f2400c12d0787 0x130c2dc86110c46 0x2f4323812d02de 0x150c5d0853c82df) (w 0x1282427c6110c46 0x37c1ae83611756 0xab45f18835109e 0x20c403f807b06b6)))) (q (q (q (w 0x1a40a28143171a 0xb8442882dd0fce 0x6443c948e1817a 0x38407581130292) (w 0xd841af84a10976 0x18c4251491186ba 0x1f9c4708911106a 0x5bc41c80bd05ba)) (q (w 0x2d4608484a49313 0x244441a8989109e 0x2f416e87e711c2 0x2f8a0b7c16f1072) (w 0x16640b748e181f2 0x44c0968ba69223 0x21124c4c36106be 0xc341a24b558b16))) (q (q (w 0x82c2ab8b5496b3 0x6640a480e10576 0x2e3403480730ee6 0xd8c1af89111062) (w 0xb743f3816f0aea 0x262405e82e110a2 0x1b1408c416f817a 0x3400583f90a16)) (q (w 0x3605e82c307fe 0x5b40b4814f060d 0xffe32382da87f3 0x12dc3048839052a) (w 0xd7c18686710cda 0x19b605e836306c2 0x20e425d800d096d 0x1b16320869c801b))))))))) (q (q (q (q (q (q (q (q (w 0xb843f38b7710a1 0x2104488c0bd05ba 0x67441e416f82de 0x2d561b0835f1276) (w 0x24ec5aa85191079 0x190432388551072 0x2d5605e836106be 0xd14422830d1541)) (q (w 0x82c10782950aae 0x3845e582bb056e 0xb743f3836306be 0xe244188589171a) (w 0x20640b789111082 0x2f4170885105be 0x11540348b550292 0x1cc3b98199161e))) (q (q (w 0xe244188589171a 0x21440b789111082 0x2f44c480bd05c2 0x26262f0853e8ee7) (w 0x1464249842712c1 0x5bc26088cb12e6 0x69c1af8855001a 0xd7425080eb0f26)) (q (w 0x1dcc41a8ba906c2 0x2f416e87e7107a 0x215637581f6801b 0xb6c33686451749) (w 0xa545d4836306be 0x19b618680bd0bd2 0x79402e8b7f0429 0x5fc0a8814d0cda)))) (q (q (q (w 0xb7c40c830d02f6 0x2ea40758793034e 0x20f425085e90566 0x2f416e87e706ba) (w 0xd861b08773106a 0xd1413a827b1639 0x195414c866906c2 0xfdc42487b70bd2)) (q (w 0x206416e87e71222 0x139c00680bd05be 0x77a006c773106a 0x7fc1ad43618496) (w 0x21141dd89fd0266 0x1624418838d0afe 0x214400685851082 0xfde0b780bd05c2))) (q (q (w 0x54e24b815301bd 0xf8c2b485d112c2 0x7fc1ad80f50292 0x19141c2857505aa) (w 0x20fc2bf88450a52 0x21042c48831071a 0xb84428800d0b0a 0xb560b787b9017a)) (q (w 0x20d42b783e31461 0x14a432285750ee6 0xe3441f857f108a 0x161442085891062) (w 0x2f41708851001a 0x64416a816f0f72 0x20e448b80eb0f26 0x1dcc41a835d07ee))))) (q (q (q (q (w 0x3605e82dd0fce 0x5be23187350ddd 0xb6a16ac5bb0a7d 0x25441fbc6410676) (w 0x154c0f285c3092f 0x231c16845e98aae 0x5400f87468cdb 0x289a39ac8750036)) (q (w 0x25e44c98773866a 0x1e4e14782890472 0x206607b81070e8d 0x130426183c715f9) (w 0x4043a348318c86 0x32c4a4484581ea 0xb3458482d1061e 0x244631e85689093))) (q (q (w 0x15ac2b686430791 0x109426584029293 0x25863218a9e92a3 0x15c24b1c64512c5) (w 0x2412513c5cf0c7a 0x77a518c3190636 0x3b43554a9f8086 0x3fc3564aa181ca)) (q (w 0x11c400d40ff8922 0xbcc11c46ad88ca 0xb4355895085e7 0x2bf615a82b70cd2) (w 0x2742401c803056d 0x48c4854b098c7e 0x2d5609684c0961f 0x109429782411639)))) (q (q (q (w 0x45c5204b1d8cd2 0x2d8637d86a71483 0x45c16880530975 0x2dde21983b296d7) (w 0x1eac0d981b70569 0x2dfe24286088f57 0x155a5c1c39d0979 0x2e360dc81b5074a)) (q (w 0x1d42e687370d5d 0x15542ab82810876 0x1cde5148217171a 0x276a5c6c4790be9) (w 0xeec4fe49db83f6 0x11fc0d680c4973b 0x239e47384b89743 0x1f325d2c5291511))) (q (q (w 0x16143de87d1173e 0x1f362ba85890afe 0x140da857f0e6d 0x88c0dc81b30012) (w 0x262e18682800b 0x1a1c111c61f0991 0x6e40db8b7e8e6f 0x1954280867296ff)) (q (w 0x12c45d78686973f 0x19a25d3c1b9036e 0x1d442ff8ba98b6e 0x137439284b70a72) (w 0x115c22d83d307aa 0xd0c2e78ba70a2a 0x145338a290fa2 0x87c0dc81b30b12)))))) (q (q (q (q (q (w 0x6dc16887d50f6e 0x2d0c1868af50fbe 0x1ebc17387db036a 0x120c46a421f85ba) (w 0x6e45bf86090f82 0xa0423043d3836e 0x12dc27584330696 0x195c2ff87d50f6e)) (q (w 0x156c3e843d387a6 0x12d45d385c30b9e 0xb440dc83d307ab 0x2bd43ef81b7036a) (w 0xb743d78b43061a 0xf5428a43d3843e 0x6d416881b907a6 0xc3457a87df036e))) (q (q (w 0xf4e16e87af1686 0x1e243b481031771 0x1ef41e981870312 0x6dc1688113043e) (w 0x87e16e87af036a 0x87c31e80050fa1 0xb9c3ed8af50fbe 0x1f4210fc2dd0f5e)) (q (w 0xc34002868d150a 0x1f6c57a8b430fbe 0x1f2416e87af05ce 0x15fc3ed4005843e) (w 0x1cda10fc7d105ce 0xc342e1839d0c7e 0x15542ab87df0226 0x87c57a82d11686)))) (q (q (q (w 0x6e40db81b50fa2 0x143e282dd0f5e 0x2dd427387c0836f 0x1ebc3e48af50fbe) (w 0x6e600287c505ba 0x5243e68069042d 0x130441883c7020e 0x6c40da819d024e)) (q (w 0xb7417387db0366 0x6e400287c5036e 0x6c624688d4800b 0x1600282e30f65) (w 0x6ce2b684471291 0x1eaa0dac93d0b99 0x11341e44005800a 0x187c25541b78ad6))) (q (q (w 0x87e07085668373 0x1a2a1e9c64513b5 0x48417a43d58b22 0x17ec22485de85eb) (w 0x10c1cb444d8be6 0x156e0d68b6c88c3 0x1caa2fdc3630e5d 0xd8c396468b86c6)) (q (w 0x149e1b185268e57 0x2eda396c62d11d1 0x42c40c472f891a 0x1e263468a128ed3) (w 0xce23d5c577140d 0x18e406d47af8aee 0x4ee323813a81b7 0x2b123d9c5a112a1))))) (q (q (q (q (w 0x18d456d47b78c7e 0x1f060858a1c8f7b 0x28923e2c63d15ad 0x8f44ab47c98af6) (w 0xb6632382d88f9b 0x15b62b686170ae1 0x1f122b8c4910f79 0x161444a47bd8816)) (q (w 0x73447f47c58afe 0x1f56292895c8fa3 0x29b410a47db8aee 0x20660e689528fbf) (w 0xb1c355872b0c11 0x22cc1d383a5022a 0xb0c05e84b70972 0x74c15c4951800a))) (q (q (w 0x25760028b3492af 0xf724edc68d16d9 0x7bc5044a0788aa 0x263e4c785549427) (w 0x154a50ec25b04b2 0x28a62928a25874a 0x12dc1eb8483143d 0x299e44c8a9a943f)) (q (w 0x142a536c59307dd 0x56a54dc7030e7a 0x2b160bf81810322 0x1aac56bc4e10805) (w 0xa7c1684adb800a 0x1ae40774af5822a 0xf7259ac0050d36 0x235e1cf88d7086a)))) (q (q (q (w 0x118a5a1c23d03a9 0x1b7c0ea4b6d84fa 0x2e9e28088be96ff 0x1d8a5d5c5db0d0d) (w 0x273a5d6c123023a 0x273e31e85730b56 0x6c00a801f0ed5 0x45c59a4baf8f06)) (q (w 0x18fc2644bb1822a 0x1346268848a8993 0x5ac136824f05e5 0x93e0bd88fb02d2) (w 0xb3c166804f0235 0x15c02d84c084db 0x190c1dd89d085e7 0x4403c839a976f))) (q (q (w 0xe6e462867480f3 0x24125e4c7230765 0x2f2e00285050a0e 0x12aa5e7c58307ad) (w 0x14525edc60f0c46 0x144d14be3883a 0x275e00289d69347 0x288a40dc0051035)) (q (w 0x1434d4a23800a 0x3e002800e8d37 0x1aaa34fc0050d3d 0x1435046ab800a) (w 0x1a9e00286a68d43 0x1bf237dc0050df5 0x1437b46fd800a 0x1a9600286a48def))))))) (q (q (q (q (q (q (w 0x8a2379c0050de5 0x144844229800a 0x2b3e0028ace9213 0xbb2482c0051209) (w 0x1455c42ed800a 0x1bfe00286fe9573 0x212252fc00514bd 0x145184849800a)) (q (w 0x200e00288029463 0x2c7257ec00515f9 0x145504b1d800a 0x160028b609543) (w 0x24ca5b0c4571209 0x1a9c37d4be78b32 0x2fbe1d4855697d7 0x172c3acc6a10eb1))) (q (q (w 0x24ec21d83a717eb 0x90c2fa4bf79162 0x1a6c3574243849a 0x18dc31c88a48d5f) (w 0x5400d876297f3 0x100a5fdc88f003e 0xc3c55c4bfd8d56 0x15525ffc3470696)) (q (w 0xae2600c2d10c0a 0x9440b64c03839a 0xbcc0a4425184a6 0x1cec27c42538256) (w 0xe7c25b42f38df2 0x1a7c47844f98a0e 0x23c61148ac28e77 0x1ca2561c0cb1669)))) (q (q (q (w 0x172a602c4ff09f6 0xccc3434c0784b6 0x302e1b78bfc9813 0xfb25a8c38b16a1) (w 0x30361c584a5006a 0x16a42d584790be1 0x14f4230853e981f 0x11862d685a90816)) (q (w 0x16a4318858f16f1 0x14044594b798b5a 0x304e02d83c89823 0x86a60ac5411131) (w 0x162c2b54c1780e6 0x306e0e6821a9833 0x30762b580650ad1 0xeca60fc5ad0b56))) (q (q (w 0x1e92610c7290e3e 0xf1c5e64c2389ea 0x308e6118874979b 0xb32612c10b0206) (w 0x7bc166454d8a9a 0x30a60f78218984f 0x2ff2613c297184d 0x14f2615c115022e)) (q (w 0x16b42d483890c62 0x14fc1728a9e985b 0x8bc31585970d46 0x1e92172c5ad0b52) (w 0x102c2088bfb09d2 0x274a617c875082a 0x5b461749d38386 0x118454f82bf181e))))) (q (q (q (q (w 0x16b42d4822f0a7e 0x7bc16f8812857f 0x2194039821908c3 0x22e415f8599185f) (w 0x10542088baf045e 0x305c43242bf8816 0x14f42a285990386 0x16b42d482bf182f)) (q (w 0x102c20a8411175e 0x16a41398c16857f 0x10441488baf0b5a 0x1c4260bc40b082a) (w 0x204c55f813b0266 0xf6c0f7839d074a 0x1054208840b0432 0xe241ca886500e6))) (q (q (w 0xd4c15f8c1706da 0x2ebc139835706aa 0x102c20a84110522 0x4ce17288a90afe) (w 0x166460784e717f5 0x30bc20a84110816 0x4cc318887506ae 0x2ebc17288a90afe)) (q (w 0x104420582730522 0x1a0a099c899082a 0xb8c3fc42bf8b56 0x9cc10a81cd05cb) (w 0xd5607c871086a7 0x85260bc1ef12c9 0x15ec13981cd08c2 0x19fa099c2e50266)))) (q (q (q (w 0x1aac5e442e58c7a 0x2ace37e8ab288c3 0x1fe25e4c041072d 0x1cc60d4c2f839a) (w 0x164c2c5886514ce 0x1054208840b0aea 0x2264305853e9863 0x7940e181cd0ad6)) (q (w 0x1cc619c2190436 0x2ebc2d482730b12 0x228417488a90522 0x104420a85ad0266) (w 0x30ca61ac5ab0816 0x30ce2d685a90b56 0x2a7e29f8a9f0a79 0x30de2d685a9045e))) (q (q (w 0x16ac1f083570be1 0x256443a4c398b52 0xd5c6078bfb0952 0x82c47f80e11872) (w 0x220c2058411082a 0x16b461a8865150e 0xe7409988a10b56 0x22b461b8a6706a6)) (q (w 0x1864322863d1026 0xac42b5856d0c16 0x104420a85ad1866 0x4cc45085ab0816) (w 0xb7c4c6435384e6 0x14fc3058357983e 0x8540e181cd1132 0x8cc139835303ca)))))) (q (q (q (q (q (w 0x16b409988a10b52 0x182c1ab856a86a7 0xd4c2c28899186e 0xba445482b10466) (w 0x16ac2d681331142 0xd5e072887486a7 0x2eba543c4890c11 0x102c13982911862)) (q (w 0x4cc45084150822 0x45425c413386a6 0x303e039821886a7 0x30c607b81070e21) (w 0x4ce17181330ff1 0x17c2619c0611319 0x36c447869308fe 0x30d62d685a90b56))) (q (q (w 0x30e623f81ad0a31 0x4cc119822f0526 0xd240c1895e9877 0x18c02f895e987b) (w 0xdb41b98c14987f 0xb743fc4c158b52 0x16ac2d7869c9883 0x6040c9815a8d3b)) (q (w 0x18402e817f0303 0x191419f898d002e 0x16ac2b4856d1222 0xa4c2d68415046e) (w 0x310e0998233045e 0x18c02f8181187d 0x8dc19f8415002e 0x35c1b341818466)))) (q (q (q (w 0x5ec5dc80d78082 0x2041f989ab0226 0x6044a4847d0332 0x1f642d5894503ca) (w 0x30ec44785ad0822 0xe74415822f0526 0xcfc40988ad1886 0x6060998233046e)) (q (w 0x220c32183c717e5 0x16b411985ab0302 0x18c45e441819886 0x73444c8c370a82) (w 0x6640a482dd0ff2 0x85403481c3025a 0xeec43285890432 0x22a413985a90816))) (q (q (w 0x8cc1178293186a 0x15ac0f28c430266 0x16ac2d681810c8a 0x35c16b817a928b) (w 0x4940cc83f31772 0xa4c23e87d90102 0xf241198133045e 0x19142b58c1f128a)) (q (w 0x16b420885ab0302 0x18f434e40d79886 0x40407a83668303 0x26324a2c1a30292) (w 0x18f42b58c1f0302 0x8cc2d685ab01ae 0x20ac139834a81af 0x156c44741818266))))) (q (q (q (q (w 0x17b41498181030e 0x20ac119822f01ae 0x306c3fc41818266 0x251403489ab85ba) (w 0x1f6409681810f4a 0x22642ba829304e6 0x4cc119822f0b16 0x31020c0c3c701ae)) (q (w 0x9cc5e4c215039a 0x6042b981e51132 0x162c32285ad0b56 0x22620c0c0d70aea) (w 0x1cec25d49ab9356 0xad4303829b17e7 0xb0c42582dd0ff2 0x26ac03882dd185e))) (q (q (w 0x10441ce83c9008e 0x220c44c886504e6 0x15cc0f28bc89357 0x16ac32281811356) (w 0x164c2ba82730b5a 0x60606b858b1132 0xb924d5c1cd0569 0x16bc5da88ad16b2)) (q (w 0x20ac2f682730b56 0x4cc06b81811026 0x6064ce82cc81af 0xc54456863d0d0d) (w 0x2f262d585af061a 0x22b21aac10906a9 0x19fa61ac3150d0e 0x12d41694c438d1a)))) (q (q (q (w 0x16bc1868c34988b 0x18fc4564c358b56 0x219261acc35062a 0x15dc2be8899185a) (w 0x16bc31f867c985b 0x22dc4584c478b56 0x312e349888e9893 0xfc260bc57b182d)) (q (w 0xb9c3fc4c4d8102 0x22841398899182e 0xb9c61b4c1781ae 0x288a60bcc170c56) (w 0x204a627c2990536 0x30ba60bcc1705c2 0x150443a889913f2 0xf6c0e1836d182a))) (q (q (w 0x226260ac5a90436 0x70c10585410f56 0xaec3fc4c2f8b52 0x8540f7881305ba) (w 0x314606b88a104e6 0xe5c629c6310a7d 0x30bc3d580411132 0x38462881c30416)) (q (w 0x102c60a80690292 0x15fc13985ad0b52 0x2a8c43280d71142 0x1064548127035a) (w 0x223a60ac1cb0569 0x1bd44984c2f9876 0x191c5944c3b83de 0x11f434c85f098a3)))))))) (q (q (q (q (q (q (q (w 0x16a4119822f0526 0x305c335850d0b56 0xd2a62ac133185e 0x4cc41582730306) (w 0x31661b987d498af 0xad462dc1cd1131 0x184c15287f9186e 0xd1418683ff052a)) (q (w 0x4cc4158273024e 0x317634f88f687ff 0x24c40368071053e 0x7bc18a8c2905a6) (w 0x212c25783ff1026 0x22842bf8c5510ca 0x20ac60b88a901ae 0x86a1ffc2730266))) (q (q (w 0xb7403887f90396 0x29ac409884b0e76 0x12f461d86030912 0x220c28083a51162) (w 0x30bc62a886507fe 0x9cc60b88a90afe 0x35c45081331056 0x1fe461b8c5a87ff)) (q (w 0x305e16d82dd0c26 0xb7414a82b50ff1 0xcec0928c1705b6 0xffc4568c2f8c82) (w 0x11fc34685f0986f 0x22622f8c5a90b56 0x18fc29f88831412 0x31562d685a90c16)))) (q (q (q (w 0x155c34f83a511ed 0xb4c1668605053e 0x35c450884b061a 0xe944ec48f79026) (w 0x315447b868693b3 0x8640e1806d00e2 0x30dc40981ef042a 0x15fc13985ab0b5e)) (q (w 0xffc45680d71142 0x1e940818926986f 0x60c0c387f90226 0x30d41a4895b05a6) (w 0x30d6099882b04e6 0x2792357c6af00e9 0x1abc4f2c3af022e 0x212c61a888315ea))) (q (q (w 0x219406b88a1015e 0x49460b4c35804e 0x30d440986410676 0x30dc13982150432) (w 0x223c06b88a10afe 0xa4c1ff88ad0be2 0x17c60998233045e 0x17c40f78c2f1025)) (q (w 0xffc45680d71142 0x16bc31b867c8be3 0x17c445486890b56 0x23da1ffc3ff115a) (w 0x7bc614806d00e2 0x2284139833b1026 0x7bc4ec45f181ae 0x15d42f882be91ef))))) (q (q (q (q (w 0x30d410a45f187fe 0x305e40981ef1852 0x8bc14982730c82 0x4cc06b88a10466) (w 0x19fc19d8c16985f 0x8bc14985f1185e 0x9cc11985ab0b5e 0x15d406b88a10266)) (q (w 0x17c61ff85ed07fe 0xffa60bc30d1885 0x9cc1a24c2f8bda 0x1a0a61ac1331056) (w 0xb3261bc5ab061a 0x31560f786f58dea 0x247a62dc607096d 0x30be61783ff0bde))) (q (q (w 0x13022f8c5f1111e 0x60c1a44c5f824e 0x2a8c61d4c61987e 0x22841ff8575024e) (w 0x22b4099882b01ae 0x2c9c0a44aa38be2 0xadc0708927098a 0xa5431382a50ff2)) (q (w 0xc3409c8c5705b6 0x8cc1178293186a 0x191c09980d70822 0x522551caa31026) (w 0x5fc3d280bb020a 0x4cc415888f030e 0xd1418685210306 0x20ac139834b0306)))) (q (q (q (w 0x39439d40bb8266 0x30bc273888e964f 0x49414980bb10ea 0x8cc11785ed0bde) (w 0x60205dc13307fe 0x7bc18a8c3b188a 0x15d405d88130bdf 0x20ac06b88a107fe)) (q (w 0x220c2f888ad0266 0x1a3462340bb9546 0x17c602c820487ff 0x81410180650275) (w 0x2a8e0328bd28277 0x2a8c10383cb05b1 0x104411985ab0b5e 0x123431f80d70176))) (q (q (w 0x1a1c49c8812840f 0x7942d585af0d3a 0x190410142d98176 0x8cc2ab860505b2) (w 0xe942be80bb03ca 0x81c44180d71142 0xb5c0bf420790ca 0x814101819f00ba)) (q (w 0x24ec089888f0526 0xe942ab860313da 0x2ec0f28233045e 0x15f40998207115a) (w 0x67e06b88a110ca 0x8cc0cf813b1105 0x310209dc0bb01ae 0xdb41c488990fb6)))))) (q (q (q (q (q (w 0x11f410185f107da 0x814032822f0526 0x4cc05d82330276 0x1d7a09dc0d71142) (w 0x1e4102419f8dfa 0x14ac3d5839d0526 0x2284099840b045e 0x8cc06b80bb03ca)) (q (w 0x81203cc4790276 0x22642cc83f100ca 0x2ec2f8847900f2 0x148203cc0d70466) (w 0x70c0d685410bda 0xe5c149821508fe 0x16a4205822f0022 0x2ec0f2813304e6))) (q (q (w 0x2264102813b0466 0x1e406b80bb0466 0xa4c2ce8040840f 0x81c2958a091106) (w 0x8cc117807910ca 0x2ec0f280d71142 0x22842bf81330c92 0x21d4273888f01ae)) (q (w 0xb8410140418276 0x22a406b80bb0466 0x195433440418082 0x16a42d585f280f3) (w 0x35e34a80bb8082 0x1fe40f78969132d 0x228417082e71026 0x2ec2d685ab01b6)))) (q (q (q (w 0x2ec62580d71056 0x35e26e89d68177 0x4ce0e783770a71 0xb9c3fc8c271025) (w 0xc342c888a105c2 0x193c32588ad0cfe 0x4ee2d585af0176 0x2282101c05f0795)) (q (w 0x4ec18a8591184e 0x1fe4174882b0176 0x2ee170881305ce 0xad209dc1c30a89) (w 0x171433942078532 0x141425b42938a06 0x1d2a16bc3a5090e 0x288c2ab42d98d4a))) (q (q (w 0x15462a8821687db 0x86a2f8c6a71571 0x118a2f9c1c904f6 0x10d4339464b8e62) (w 0x4bc4dd4695886e 0x14e2398c491055a 0x1eaa4cbc1cf06f6 0x2a9a4ddc1f1075e)) (q (w 0x2de444c4aa38622 0x30be23d851897a7 0x30d637b81ed0d41 0x2282620c33b1885) (w 0x19643344c4383de 0x16ac2d78c40988b 0xdb448b4c418c82 0x16ac2d78970988f))))) (q (q (q (q (w 0x1a724b8c8ad0c82 0x1a7628088ad0c82 0x312e425859f1535 0x228421c843f1381) (w 0x1bea5e4cbc91896 0x2192625c3170622 0x9c3504bd397a6 0x2bd410a8219022e)) (q (w 0x172c603825f05a6 0x167c39487030eae 0x15c43884c579096 0x52402a80ad00fa) (w 0x257c20882330216 0x2fd202ac19d0466 0xa7c0f381ed0046 0x48c16782d30e22))) (q (q (w 0x21d402a8113023a 0x212c2f78c5709e2 0x195433a843f0cd6 0x204c18a8add0a0a) (w 0x20c202ac82b05ba 0x2b4450814900fa 0xe7461f8c3b1862 0x49c0ce895f0982)) (q (w 0x19ac20882330fb2 0x220c41582dd1026 0x288a02ac2e300aa 0x86c10c81cb038a) (w 0x5b2056c84b0b3e 0x3e46114a238132 0x191416d4bf581ea 0x2b40f288a11847)))) (q (q (q (w 0xd1418683110432 0x30c623f8518815b 0x1a405682810f06 0x3241568bf50292) (w 0x1fe40ce81250e22 0x71440d40ad80aa 0x212c2cf8bf58576 0x1e9403b8a22987f)) (q (w 0x30fc07081630292 0x8bc1a58345062e 0x522511c0470816 0x206c3c180e100ee) (w 0x288c13d8a530502 0x212c2cf80ad008e 0x1fe40ce81250caa 0x4245c740ad80aa))) (q (q (w 0xcc3d284f510ea 0x20ac0ce8125015a 0x1541178237060e 0xa041a24033911e) (w 0x58c55082f2815b 0x10fc26587b3009e 0x24941678675068e 0xa5c18a896915ba)) (q (w 0x19a421280331026 0x212c2cf882b0caa 0xce44780550ff2 0x2c3a02ac10f136d) (w 0x6bc5b14a2380ee 0x30fe3218928971f 0xce4478b8f0065 0x1e0c346847f0ac1))))))) (q (q (q (q (q (q (w 0x16410c82050502 0x1042d4823300d2 0xe9462a456183ca 0x30dc33e863d1142) (w 0x1a3440985ab0b5e 0xf9c2b54c3790ca 0xa0461488a1139e 0x16ac11780810f06)) (q (w 0x1a42d682370fb2 0xa0461488a087cf 0x2041f387830c7a 0x20ac0348561186e) (w 0xb7461288df1026 0xf6c4e988988ac3 0x7bc1d28a09042e 0x219460985731142))) (q (q (w 0x16a420885ab07ce 0xf9e03484af0b5a 0x80416985731885 0x16ac2d78687061a) (w 0x2f22100c1130b5a 0x7bc16984f109c2 0xe74100863d1142 0xcc45688b51342)) (q (w 0x164c1e442018226 0x16ac2b9856b00c6 0xb4a031c5ad0822 0x18c45081ef182e) (w 0x44c25785ab0b5e 0x18c30c84a680c7 0x80443a86351866 0x20ac61282330ac2)))) (q (q (q (w 0xcc45682dd1026 0xafa031c2e3111e 0xbaa100c691065e 0x22b40318c410176) (w 0x223c100888f0066 0x220a031c033115a 0xcc456806307fe 0x16244544033911e)) (q (w 0x16ac5c640638176 0x15d444780410b52 0xcc03188650066 0x14540c487828067) (w 0x18e019845508fa 0x8c04f814d0e21 0x257c0bd87a50f06 0x60c0c381890d3e))) (q (q (w 0x315c2e58be30eae 0x246c0f3893b0876 0x4540c088b70cf2 0x250c18a8113022e) (w 0xb74409833f0bde 0x212c11b82330682 0x80601988ad0a02 0x80610082e31055)) (q (w 0x5b219fc3730f29 0x12040bf81050172 0xc343d2887500c6 0x22cc27784e70bee) (w 0x8bc09283070d32 0x16a420582370b56 0x1404208850d0082 0x2ec1008033115a))))) (q (q (q (q (w 0x4fc3c140b98682 0xbaa183c1830332 0x80405d83070172 0x17f42aa40b98682) (w 0x145bc8356860f 0xb40e681c51132 0x212c2cf8925056a 0x7bc57a4357852e)) (q (w 0xb40e288a1000a 0x167c49282b506ae 0x24221abc2971096 0x219400286f7022a) (w 0xad41ab802d038a 0x1404425859f124a 0xc6c18c82970066 0xffe03983dc86af))) (q (q (w 0x8043fc83571159 0x72c53c889886af 0x219462b8bf70b16 0xe7421d856d0b26) (w 0x79c49d88a1022a 0x246c61382cf03ca 0xd5c4ad88b70cf2 0x16ac16f8813052e)) (q (w 0xcc45685011096 0x2e441582010ff2 0x231c017873a8173 0x1f6c15a82bb0536) (w 0x228444c89bb039a 0x18c2fa85930b32 0x10442585a90b56 0x22a4019869d0586)))) (q (q (q (w 0xe9c39d42018176 0xddc14d8c5b118e 0x212c0e68795056a 0xd5e019869d0586) (w 0x181c2448c150e75 0x22c445f89d903e2 0xcc34e82c31096 0x15a460f83c88817)) (q (w 0x226420588a10b16 0x16b4100886506ae 0x16ac32082dd0ff2 0x20ac05c84af0822) (w 0x2e433589710d1e 0x16ac0318a688403 0x273a1abc0410b52 0x8bc0f282cb1706))) (q (q (w 0x102e2d682370fb2 0x72444c858b0a7d 0x70c01386a70df6 0x19b410a8219022e) (w 0x16a42cf840b15ea 0xc3c05c884b0b5a 0x102e10088130626 0x2bd410a80270d5d)) (q (w 0x7bc4f289d91852 0x21d431a840b1142 0x212c0c4834309ce 0x102e01982011026) (w 0x219425e808117c1 0x1e0c39284570866 0x14545f1828109ba 0x644205834b17fe)))))) (q (q (q (q (q (w 0x212c2cf84ef0f4a 0xcc61282011026 0x120628880328817 0x12045ff84eb0e49) (w 0x167c20584ff09f6 0xcc10088131096 0x12062f580c48817 0x15ac1f383c900be)) (q (w 0x1f642d5822f139e 0x1042d68411046e 0x18f41008813095e 0x174240422f8172) (w 0x8bc4c68059183e 0x104119863d06ae 0x2ee2117c2010172 0x276416988650226))) (q (q (w 0x18d411788a103de 0x60c61284e710ea 0xd141408783068e 0x80440980330816) (w 0x8ce5b98032845f 0x18f42b9829d0d91 0xe941cf88a1120a 0x13ac26e8a1f073a)) (q (w 0x18d422a806310ca 0x139c11788750bee 0xd1413d82750466 0x16a42cf85ab0816) (w 0x2e4020884b0b5a 0xcc61282011026 0x9e456340418ff2 0xb8c020882a80c7)))) (q (q (q (w 0x45c35040418ff2 0x8ce15882ea845f 0x10610080bb0082 0x2e4197868f057d) (w 0xd14104895a8173 0x10605c80408403 0x155205cc1f513c9 0x2f920fac25d04c2)) (q (w 0x7c45f7427981c2 0x256c10482b4857f 0x1b1a1abc297068a 0x26e2136c26d001e) (w 0x6245cc43e7855a 0xce27380328817 0x20044098c3b1055 0x22841ce80411106))) (q (q (w 0xf8c1e54481915a 0x104412984a90292 0x190c240819b0c16 0x123446584c10986) (w 0x104441803310ea 0x56c02f817884a7 0x94c08280f906aa 0x232c32184810336)) (q (w 0x21d424684c10986 0x220c20a82370066 0x10444181270082 0x56e07686a08083) (w 0x22842c2858917a5 0x22a40198875185a 0xce02085750176 0x22d425b80511585))))) (q (q (w 0x86a020c00d090a 0x12ea05dc025039e 0xebc25d42379842 0x86402489a084a7) (w 0x8121aac1f1075e 0xcec0bf805d04d2 0x2a0a208c19707ee 0xa8c304437986f2)) (q (w 0x1822113c5a7044e 0x10ec57f42a3899e 0x120628384b7082b 0x173c19d868d0d05) (w 0x141c6038aa68ac3 0x17f433a459f9896 0x1d7c2018c0706f2 0xb53))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,17614035677211269650723988750433665028),(4,140754602672239),(6,67),(7,1805979735667294212),(10,1053962173398220933),(13,1053962173398220935),(15,1053962173398220947),(16,702641815212294172),(25,235),(32,28412966877247168575610884),(42,125908376854661),(49,292764215503224849),(60,1040492),(86,4362584081),(92,468430991934283783),(93,468429889805131781),(94,1491011),(97,515044718053547161499015979150),(104,1270064574820999191),(107,314470321470447065917869735980),(109,9187550532977523703905),(127,959366236768223379),(153,468429893161000965),(157,9003074083391570214949),(159,4362338321),(169,8080475631340185878675),(173,119989023840511190087385094),(183,10884011393588319059984),(192,572008833883758630),(207,1652879341253935148),(216,14430150837),(217,589329584920792349826102902918),(218,311994441502525245713119985710),(219,4990047236500344315685013342699654),(220,1130537661184376980),(234,10773348927599370608644),(239,98967590576260),(240,15302172813),(241,125356406513796),(250,468430992672546863),(251,10847144912193109417990),(256,292768064330965029),(257,1035941177416278159),(258,126455515504774),(259,3959857188),(271,14294753301),(273,1130538760830238870),(275,120896530006092538398015506),(276,1806001728584532012),(279,119989097627488584571437060),(280,12950091770787864870978),(281,136352328237109),(283,144296673057056456867193687902728659058694),(289,1071984268623061157),(291,1153052362061512877),(295,70728137913197950993088660),(296,1067448230181314708),(297,463918595878076423),(309,74357498236005667501949062),(310,212945636320753039272520499204),(311,9445881488109619904662),(316,87970996723721),(319,135254628819094),(322,8633945523490613641361),(325,495453140528414775),(326,1053948428160475298),(329,572024229798355023),(337,53882177339442),(343,9076897086833086128283),(351,468430992672628743),(362,9003056068993060544676),(363,572013783632502857),(364,1643872141999194156),(370,9445881521099197178046),(374,262462330902642123870004674578),(377,262472305868963647901279993884),(378,127008023060627),(379,936835043887792261),(380,140204444541025),(381,9224227824150620029085),(382,8633945525139679756445),(387,554003234286264358),(401,1053948428495978658),(402,9408893446911222489250),(403,106115690905654),(409,9408893424920318804130),(412,495453140528439334),(415,468429892288585781),(425,423386199232012307),(426,3837386685927666352135),(427,35738289102901),(429,80273342496835),(432,98967120617604),(434,887298196832829572),(435,896305396087570564),(436,950348591616016516),(437,124804368744580),(444,468429893161099341),(446,11953868503918762827780),(447,11953940561512800755716),(448,11953940565911115702276),(459,954875284611965060),(460,1026932878649892996),(461,572017629976780822),(470,3837386691974577709063),(472,12027664488512367419398),(473,12027736546106405347334),(474,12027736550504854511622),(481,118211795673238),(484,963883583378350214),(485,1035941177416278150),(486,1035945575865442438),(489,8781695141208258961583),(490,140204444541154),(492,140754602811582),(499,7748456756011550802067),(502,17614380569794184447909868890382024708),(507,1148518522240155798),(508,58035080944075843199729804),(511,468418346611163153),(513,15053020595190753755202),(515,923326993851793540),(517,53330676531217),(518,932334193106534532),(520,77077507516117049700229270),(521,986377388634980484),(522,69825297244231),(523,119860593524899),(532,9445881510651621875888),(545,38387453479846891496267846),(546,1099004217455689929),(550,77380624464302782478155950),(560,252563344724350999821138575364),(576,69824827506767),(581,14757800630218742456338),(587,77078097870478052188012694),(588,981902380739747986),(594,14295793812),(598,138005085593748),(608,14430027926),(611,118211393167510),(612,1148536116573946006),(616,14757823148216879308818),(636,572004986935435337),(659,213861857525859),(663,490947890223923237),(672,1062977070777794724),(675,172881056005563541084852520398541734068228),(678,4095641109555126394930),(680,4095645615354380845064),(685,17181712529),(687,1076488417469587590),(688,140203236532407),(689,616568497283720817802066059390),(690,140204243271867),(691,14295400517),(694,1071984270166769830),(696,14295670931),(719,549957119701172210641203032638279221911596),(724,4549524901557023524931937723580002735831367729),(731,1639370194458083372),(736,130307430383788),(740,1648386740300070958),(741,1648378493358686254),(742,1648386740299874350),(751,1144045712428351662),(756,5172623572861232980824788564721734),(759,4685941425714160476215),(760,262463238002862224959869075460),(761,468429890946179080),(765,222108194734179),(805,262472305868950137102397882384),(806,113260906021007),(817,74357940935341591244529842),(818,139654822838458),(822,423386197419933718),(833,140754603065534),(834,131401304367238),(837,218259904036963),(842,69827176308815),(845,1751936540138848260),(847,1769950938648330244),(848,1787965337157812228),(849,9187541525778134745284),(850,1751958533056086060),(851,1823994134176776196),(852,3318039),(853,1842008532686258180),(854,8634089656273023344775),(855,21763099804354644795244548),(856,3350793),(861,3252501),(863,3318037),(864,3350805),(866,140204511707319),(869,3350807),(870,3186971),(871,3219739),(873,3350811),(877,3318049),(878,3350817),(880,3219749),(881,3285285),(883,3350821),(885,3252519),(886,3285287),(888,3350823),(889,1769972931565568044),(890,3837386676580274069542),(891,1783483730447679532),(892,14352044320389790793794),(893,1819512527466643500),(894,1842030525603495980),(895,32038895664264827462058000),(896,3285297),(897,14499618272979467206722),(898,14794766178158820032578),(899,3187007),(903,3350847),(906,3219781),(907,3252549),(908,3318085),(911,3252551),(912,3318087),(914,14942340130748496445506),(915,14647120165776485146642),(916,14610298737421724516418),(917,224307217989731),(918,136903627808916),(919,136903627808918),(920,117110270566547),(922,981901280825409620),(923,77078097870491797090189462),(924,3219821),(925,2435213424755130548228),(927,1842001935952134150),(928,80273342496875),(929,1026900988382969956),(930,900800198816596040),(931,954843394345042004),(932,864771401797632064),(934,1143994578694602878),(938,963850593599782998),(940,1652857348336697348),(941,819735405523927094),(944,1035908187637710950),(945,1008886589873487968),(946,810728206269186100),(948,99515802632276),(949,657604719426961424),(953,9408965480865357799581),(954,486445941139087380),(964,17114603727),(965,864791743903596608),(969,77077654891907956163715217),(970,57181383196725),(981,544992186539229222),(983,544996034964398118),(985,1837528577726857282),(987,1148544913002537110),(989,127008694149255),(990,9408879921819226218658),(992,959366237304963204),(994,126459139006569),(996,60480052568119),(998,57181383041069),(1000,55529028624404),(1002,468430992873914421),(1007,3837386693621697527844),(1012,125357748330601),(1024,14430150839),(1025,262463237560086321246666539012),(1036,6778445877),(1037,32038969428721474761555974),(1048,1040449722295435396),(1049,1031448024021803144),(1051,1117012568181407864),(1053,125909182521477),(1055,887309742778802308),(1057,1116993323036344440),(1058,954849442665644116),(1059,8560329705973257527462),(1060,144296838723723621971026709771024144056324),(1062,9445804950009323200717),(1063,8560320690527531335812),(1065,1116972980930379896),(1066,14647174191377277050886),(1067,8486403092793753395252),(1112,463922444504809545),(1113,8523595838),(1114,51682885672982),(1115,69825297276990),(1116,108313439240333),(1117,140202162667718),(1118,3837386676579804168214),(1119,463922444504735766),(1120,62871706577752443885592712),(1121,140754603065555),(1122,67624126308374),(1123,51682885394454),(1124,34088551882774),(1125,140202162667670),(1126,17114521810),(1127,6936791011218812985484),(1128,116558367064148),(1129,495453140528439366),(1130,14295908533),(1131,3837314627233714348040),(1132,1153058410180960485),(1133,1153058410315186389),(1134,140202833617056),(1135,123705125666952),(1136,125908377215123),(1137,3837377677628094578708),(1138,1040449725517078678),(1139,572017632124526614),(1140,134154848739476),(1141,1098995421161300169),(1142,14430052487),(1143,572024229194113079),(1144,38085074311363111413989420),(1145,855770251199168654),(1146,81919253839900),(1147,3837386689776091471927),(1148,117111747322004),(1149,86321998774414),(1150,140752589496480),(1151,30240126828564),(1152,1116974629257904180),(1153,1143996227424780340),(1154,262470492037476332793191841836),(1155,1148541612990840974),(1157,86321730322568),(1158,3252503),(1159,1044947826982305928),(1160,9408911461862038323398),(1161,810736450055700532),(1162,88521222914112),(1163,47834460618772),(1164,1013396237888684168),(1165,69825498669118),(1166,46733808001044),(1167,17181712592),(1168,10134519894),(1169,6778429460),(1170,3691421716),(1171,905311496099233937),(1172,135254360367254),(1173,136903425425460),(1174,16710549556),(1175,136903425425462),(1176,571992890495352870),(1177,8560320698775009566884),(1178,1044947826982289544),(1179,1044952225297277064),(1180,105007051849766),(1181,572010484829143110),(1182,13540387581146570522690),(1183,274854729019115366590001463342),(1184,140204444647656),(1186,60150036978055297937506438),(1187,436900845800923153),(1188,589329584920792348176835461254),(1189,896273505820680260),(1190,1941626),(1191,468412296947892229),(1192,2576168107259961646738215520362500),(1193,3691421732),(1194,2150183033198643116711202311913476),(1195,454892702778163205),(1196,572010484829167686),(1197,34088551882790),(1198,247610980104290664207699984388),(1199,76773873915004057493356686),(1200,1040449725718405270),(1201,75566866777478066511241399),(1202,468429890140897318),(1203,16510542037),(1204,571992890495377446),(1205,69822679752751),(1206,7563957791726800871560),(1207,77380034150470326601253037),(1209,123708951290016),(1210,77380034159485224383807692),(1211,100067437764742),(1212,1148555905367113890),(1213,9445804950007846592688),(1214,454903698095915016),(1215,140752589553697),(1216,855786744276295830),(1217,3837377677628094857224),(1218,83017289097254),(1219,8412616116498780954676),(1220,77682486997835764396212388),(1221,8412616117598292582454),(1222,100067236438150),(1223,4058752127206357917734),(1224,59380608049220),(1225,8633927506343123763357),(1226,7084401004151520624668),(1227,468429893161099269),(1228,137453652033693),(1229,140202431103133),(1230,69825297104947),(1231,1148553160883396798),(1232,47834460635158),(1233,314473646127153998484904353836),(1234,76774611343354311962173478),(1235,30240126844950),(1236,391851654179504150),(1237,6778429490),(1238,8560320698775009263749),(1239,9371972920119111884869),(1240,846764701413179539),(1241,572010484829044787),(1242,7674624745369370738828),(1243,125908376780933),(1244,7748434238013413949587),(1245,544992186539368455),(1246,959367336481177747),(1247,1098996520874180756),(1248,4058752127208035762198),(1249,7674638264415596716168),(1250,986391683225854100),(1251,1013420430366113928),(1252,1121523316177813670),(1253,46732801359901),(1254,6936754982421794029713),(1256,135254628819142),(1258,6936754985170774499476),(1259,314470321470415540720478142508),(1260,3837386689776091471910),(1261,140202833346705),(1262,1076417492458979366),(1263,140752589545632),(1264,9076870067985174544455),(1265,134154714497157),(1266,3837386685925653004295),(1267,9076843046387409870919),(1268,846779545021554836),(1269,126457259958377),(1270,463918595878494230),(1271,9076843046387410083975),(1272,117112082825397),(1273,9445881518900173889726),(1274,140754603163879),(1275,8781690634858913120422),(1276,118211795779765),(1277,9408911461862038323366),(1278,1040457422433992870),(1279,468418346611146769),(1280,4058752127208035786790),(1281,855780147206471825),(1282,8301827554674377588872),(1283,941309501624598536),(1284,463926292795432998),(1285,468430992873914404),(1286,1040455222471213192),(1287,9076870068535266418886),(1288,8523726910),(1289,463926292795433015),(1290,9445881518896952213666),(1291,5192928282312582656803161586843750),(1292,9445881512302633910434),(1293,9261364533069014925476),(1294,3837386668333064380454),(1295,4949435350481835827335046489514054),(1296,46733808017428),(1297,86321596080263),(1298,4058752127208774099017),(1299,1148545463832068262),(1300,4058752127208975425609),(1301,118209647976595),(1302,34088551628819),(1303,4501496501875354673202),(1304,2576128490155799620174094440783916),(1305,45633893752854),(1306,855771900198133895),(1307,887303695062114436),(1308,468430992672604215),(1309,468430992873930807),(1310,1098995421161103517),(1311,981897982156210240),(1312,47832447205383),(1313,1144034165945630846),(1314,1148524020469465248),(1315,53199119357155448965939336),(1316,107),(1317,564565040962561218607280554141),(1318,549493036112371767),(1319,1148555359906619582),(1320,1117010915222388856),(1321,69827176046639),(1322,118211594469559),(1323,90716688924680),(1324,486445941138825221),(1325,69822948237350),(1326,127008023158985),(1327,25390246441303524251942918),(1328,58830852235300),(1329,247725470584791078),(1330,549495786166698034),(1331,1026940575633997924),(1333,468430992672219143),(1334,1040442028130336904),(1335,486445941273698340),(1336,3837386691975651647561),(1337,3837377684772437008389),(1338,9445881511203122577584),(1339,486445941273698372),(1340,57181383270436),(1341,9076766462650871070886),(1342,968378385771675814),(1343,8523702366),(1344,69825297129531),(1346,140754603008190),(1347,549493036447842323),(1348,1148544913740849353),(1349,57181383196717),(1350,572024229395554336),(1351,8188108845),(1352,69823350923296),(1353,3837359659931050491912),(1354,108312969494662),(1355,549493036313624597),(1356,468395253376811013),(1357,311992929976338370547801489474),(1358,140204511649982),(1359,73753182904656193364852908),(1360,15089819494550180372486),(1361,69826370871355),(1362,58830852235332),(1363,69826370846779),(1364,932341890627543180),(1365,698235057715145910116499554322),(1366,579421832775745762476176982148),(1367,9408947469215694340253),(1368,269902968788186869195566759980),(1369,33551602663459632861003820),(1370,70730204155725629724410023),(1371,9408947490108965724326),(1372,1819512527936503857),(1373,571992890025566240),(1374,9076843046387410460847),(1375,981902380337037398),(1376,96114251531635459436691488),(1377,19949194611138482535448580),(1378,8043636202331213807758),(1380,35738087776288),(1381,1148553160883462334),(1382,1108003720128938134),(1383,21103644601263457654040081686669410348),(1384,9408947491756018335906),(1385,1819515279198765102),(1386,56631627472951),(1387,15053020592441974685762),(1388,105011884048467),(1389,262468980880201814504038776836),(1390,69825297129527),(1391,887266306096152584),(1392,468400752679780359),(1393,2040033),(1394,122408425186410819356295234),(1395,572024777003687974),(1396,436900846203641888),(1397,34088820334630),(1398,56631627399223),(1399,9408965512752537329854),(1400,8080520668986196787340),(1401,127008023060630),(1402,47832447107091),(1403,8560329705424642711685),(1404,7674750867053080666247),(1405,968382775697006630),(1406,2474716443648698497529500680732678),(1407,8523726942),(1408,52292129844532700460974216),(1409,5192928282312582782919344987062417),(1410,468429893161033801),(1411,12027664488512367419431),(1412,140202431144134),(1413,468430992672694351),(1414,1765480330611507246),(1415,86321596006535),(1416,7674638256168252850309),(1417,35737148063761),(1418,9408947490108965724358),(1419,572010484829003831),(1420,1076486768202145926),(1421,1747456585514975276),(1422,36876148577316874890887205),(1423,1153045213558153376),(1424,7600779218981177393286),(1425,8080394564897625735302),(1426,17114603680),(1427,210469755947025351500909035524),(1428,16510542034),(1429,1044961021390258340),(1430,9445777926760882086064),(1431,8560320698775009042565),(1432,7010550965915685666961),(1433,7785431311700773118084),(1434,19949194611137382822494212),(1435,62870636653085369849487496),(1436,1098998719897436308),(1437,9003056068993060610221),(1438,9003074085041173471396),(1439,752157769398411337),(1440,9445795942809799827632),(1441,10773348927599706152964),(1442,69825565704242),(1443,136903493566597),(1444,56628540227606),(1445,135254360342663),(1446,16711950544),(1447,9187519004480523280566),(1448,14295834757),(1449,125908377215157),(1450,14430027959),(1451,8560329696078257004680),(1452,12818325552),(1453,9999654962),(1454,53330676531229),(1455,140754602672303),(1456,17614238560735380151456110419145769004),(1457,15101075616),(1458,17181712585),(1459,117111478526085),(1460,905311496099233927),(1461,391858251249369095),(1462,101553310987325458780397613),(1463,74357719601440902302261449),(1464,9408884439714182586569),(1465,53332689821758),(1466,17114521813),(1467,12027736547755672788998),(1469,720662262109577349),(1470,118211795894420),(1471,14315123789751604518916),(1472,549493036112338997),(1474,5839020054),(1475,15101190304),(1476,123708951306400),(1477,123708817088672),(1479,1843393),(1480,35737349365777),(1481,17114603728),(1482,46732935602205),(1483,941366134325903510),(1485,1040449725517054102),(1486,1040457422434017446),(1487,69826371133527),(1488,1013406682913554568),(1489,125908377215124),(1490,1148544913942175945),(1491,4685936918815998287894),(1492,1639377341283663916),(1493,9408965512754147868847),(1494,123155436830816),(1495,981897982155816976),(1496,215421516141055859897210675204),(1497,136903627808903),(1498,69823350890544),(1499,127008291610825),(1500,110510986133649),(1501,140204444647625),(1502,4685936918815998222391),(1503,69823350890528),(1504,1076417492459208774),(1505,8560257636834548449415),(1506,136903627808925),(1507,1843408),(1509,2576128491667288936085707345477676),(1510,1108012516356276359),(1511,4464566973385440542788),(1512,1121530463204942039),(1514,140752589529248),(1515,17181712541),(1516,16846086279),(1517,124808865546388),(1518,1843401),(1519,134154713989267),(1521,53332622811168),(1522,87970997764105),(1523,1031448573777617060),(1524,140752589553857),(1525,262463237744553761983627837444),(1526,571992890495352854),(1528,135254628819079),(1529,215426352397799705313294729220),(1530,3911007010341976702982),(1532,136905774579814),(1533,1008926177124515936),(1534,262470492037476332790507159556),(1535,1819512527936479264),(1536,4058752127205888016406),(1537,55528894382100),(1538,119687567288493311217205314),(1539,1648378493358686257),(1540,631424986976139924153528844450),(1541,17614096571487847391846150224063021060),(1542,959381083329708165),(1543,468414496642482193),(1544,69825498636350),(1546,3557179397),(1548,9076870067985376362662),(1549,468429890140897288),(1550,9076870068535266394247),(1552,2150187984958800258232302042628102),(1553,8523251546600273920150),(1555,56629010030645),(1556,468430989786742792),(1557,2150158273491163044391432973639684),(1559,123708548317329),(1560,15100805265),(1562,2150098843603716468584701136879620),(1564,1843345),(1565,4685941425713019625527),(1566,5152207463315154808729455257174064),(1567,127008023158934),(1570,884795),(1571,108307734503444),(1572,4685936917166730846270),(1573,14905541226988472623148),(1574,1044949476249747601),(1575,262474420603564631530274086916),(1576,14430126263),(1577,8707908163813708046500),(1578,468430990793490487),(1580,3837386693624247951413),(1582,3173137230899041058820),(1583,1761478),(1584,5152224797498314609077598900699184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d5c30283790e05 0x2a9c32e85cb05e2 0x16a436986fd0296 0x168c5fe414b9536) (w 0xde60f787c915ea 0x54423d86ad0d09 0x241c0bd851d0d06 0x11ee01981a10d22)) (q (w 0x85c10d825703ed 0x16ae21c86f88b53 0xc7a2d6c053042d 0x19645d4431f8e12) (w 0x1be4482874b0b5f 0x8740fb469d89c2 0x16a45a181d50432 0x1b2606882f08d5b))) (q (q (w 0x1e4441782a50821 0x19d2152c7ff1046 0x1b943564411862a 0x1c4634f86a70dd2) (w 0x7b4201836f08c1 0x17bc1cd82d30b46 0x10e45c28505062a 0x8621cdc4850976)) (q (w 0x25723c1c2171686 0x24123d2c02907a2 0xd7c57f8a7f0876 0x2abc1818a148fb3) (w 0x141c27884028fb7 0x74415d47f98a0a 0x22cc13087d89027 0x1c8456947d995fe)))) (q (q (q (w 0xb743ff47218766 0x212e16e880a9057 0x1c7c0698a650765 0x10ec20187290d56) (w 0x21960288aff0caa 0x12dc210800d09c2 0x12841b9837b116a 0x11e41f54875890a)) (q (w 0x98419c48838b26 0x2ae41a2832103d6 0x34c30482a50cb2 0x100c392870f0d56) (w 0x44c2a485250756 0x220c45242a580a2 0x1c3e295836d135e 0x1e82447c2dd1009))) (q (q (w 0x1a3447e8883034e 0x1214152870f111e 0xe74210836d001a 0x285a44cc37306f6) (w 0x2f5432f833d156a 0x18f42e7867d0d06 0x2f743cb8861034e 0x1c3c450c0330d1a)) (q (w 0x1aac20184310756 0x3444c82c3022a 0x12dc028839d0842 0xdcc1bd88b5090a) (w 0x22660d38b248e1f 0x138438787fd0f1a 0xeac1bc82a48e1f 0x11cc1f542a580a2))))) (q (q (q (q (w 0x15a4311899b17f6 0x10c431e85930b9e 0x1e741528c211116 0x1c3c3f8885d1126) (w 0x3443a84e109ea 0x1441ce842106da 0xdcc1bd88b5096e 0x1bea152c4850942)) (q (w 0xcbc23d470f853a 0x244c46e87fc88f7 0x219417188758fe2 0x34152834109c2) (w 0xdec21084b7116a 0xa9624284a106e6 0x3c113837908c1 0x10042d2860901a6))) (q (q (w 0xdcc15285a707fa 0x1284210800d06f6 0x22d424284b700a2 0x1b7c37586ac844f) (w 0x1ab2152c6f90e52 0x25541e883a512a2 0x100c37886e70caa 0xc42a88c2086f3)) (q (w 0x10ec1bc83750052 0x1e0a1fec4e115fe 0x1ab2200c6090592 0x149c39586df0de2) (w 0x108400683fc8d5b 0x22d424284b700a2 0x182426782a487fb 0xa9638880d30d5a)))) (q (q (q (w 0x1cac37284cf0801 0x1ca448681188803 0x1ab63548118899f 0x2196452888310d1) (w 0x224c445858f144d 0x1f92454c88910ba 0x75410a482b9056 0xd14190821d04ba)) (q (w 0x1b9c30486591572 0x1c6c38c87070a4e 0xdfc1d580d30e26 0x144210895512ba) (w 0x1ce42d786f28a4f 0xeac2d486e90b5f 0x85c12b827b0d3a 0x108401480310436))) (q (q (w 0xf441d282a48e0f 0x20ac3838527073e 0x13840288421090a 0x7bc4a7895c854b) (w 0x2ff2293c7a5074a 0x219239cc375073e 0x85c0f288a91142 0x257461080310862)) (q (w 0x4543d285270e72 0x13d427082a50586 0x10841b6800d07fa 0x12dc028839d0942) (w 0xa9611388b5090a 0xb8c1fec2df0fc5 0x1aac353840090cb 0x1e9424283750e72)))))) (q (q (q (q (q (w 0x108402881150a4e 0xc42a883b28803 0x1ca41bc871f06ea 0x12dc0288aff0876) (w 0x1faa1bcc8b5090a 0x1fc43fe878d08f6 0x2194200847b85c6 0x1084089800d06f2)) (q (w 0x138445a8485096e 0x1e9408a886486f3 0x3415284f506f2 0x12dc02884a10842) (w 0x292411388b5090a 0xeac0f58904844f 0xde642a86f6854b 0x15ba113c4e7044d))) (q (q (w 0x13cc5fe440183fe 0x2a62279c0e909c6 0x1041658551804a 0xb743ff84f51166) (w 0x1cea3d2c227116a 0xb410d485581d2 0x10413d88a1804a 0x13d427884e10fb2)) (q (w 0x12dc11387a51502 0x1ab455c47a5890a 0x1cec02880cb1142 0x1a3428d88228d5b) (w 0x1f66411882f033a 0x22b61cf864b07bd 0x69c34688fd100a 0x204440b880b0f1e)))) (q (q (q (w 0xa0427884e105ba 0x3402080251142 0x215424284b7093e 0x12dc02880cb001a) (w 0x276a42ac8b5090a 0x1e743b38909833a 0x22b45dc88689287 0x22ac3c384f109c2)) (q (w 0x25c64ed877692a3 0x169e2d385a50c11 0x69c34688fd12e1 0x26be2c98a2692e3) (w 0x22b44b8888b10ba 0x250c27884e10b4e 0x79416481ef12a2 0xb445082170502))) (q (q (w 0x3840068041004a 0xe7445a8113093e 0x22b642a8485096e 0x89c3d287d909ea) (w 0x1cea3d2c2b105c6 0x19ea4a1c4b700a2 0x196e1fd865b0b96 0x3445a84851285)) (q (w 0x254613b86f69287 0x2c9a4b8c1c50575 0x274e00689cf81da 0x32c028800d0d59) (w 0xb0c17546ad9502 0x89c3fb87e50d5a 0x121425b87a50c92 0x8fc10d46ad916a))))) (q (q (q (q (w 0x289e006873a942f 0x1ce411283190cb5 0x1d7c4ae85270a8e 0x23fc35581cd038a) (w 0x12dc0288297022a 0x12142508421116a 0xbc1b987108a4f 0x7bc21d85ca8cb7)) (q (w 0xa7432e82cd0cf6 0x149a33dc2250632 0x1aba293c8ff0396 0x7142a340b7816e) (w 0xb7c4054547852e 0xb2c2a88ada8e23 0x2bfc278843b07fa 0x1fdc06586ad1166))) (q (q (w 0x1443d2800d044e 0xff645a8485096e 0x250c356c29b056d 0x344e782bb0396) (w 0x22d424284b700a2 0x250e04f80668f4b 0x1d7c33d85470569 0x45429380ed1542)) (q (w 0xff453f87a5052e 0x121445a84b700a2 0x24421fec4e7001a 0x149e2c585cf0a52) (w 0x7344ae84e10e71 0xaec210800d0396 0x121425b80510942 0x1c942fd467b916a)))) (q (q (q (w 0x273e1cf83a50f4b 0x19ea532c2df102d 0x19ee1138a490d5a 0x20ba356c64105b5) (w 0x13843944a6594ca 0x9f44a84a6989e2 0x204416f882884fb 0x95c357821692a3)) (q (w 0x3435086f704fa 0x1abe5d0876c84fb 0xf461d283d10cb5 0x86232dc8651055) (w 0x274c33d40b7816e 0x22d424284b700a2 0xa0420e816e93a7 0xb445083df0b52))) (q (q (w 0x1fdc2798041004a 0xe7c1d283d110aa 0x32c513416f801a 0x121425b805107a3) (w 0x2ee43b644f3916a 0x228414088550fd6 0x3841fe816f09e6 0x14433d80cb0226)) (q (w 0x274c45a8485096e 0x2de00680b682df 0xe9420186f103ed 0x274c32d41f7873e) (w 0x17ec151416f82de 0x12840e684210e72 0x121414b85a711fe 0x79c37b42a3874a))))))) (q (q (q (q (q (q (w 0x257233dc21509e7 0x2122378c4a10842 0x72c47f485583de 0xa8c37849d381da) (w 0x274c35384850fa2 0xa5c2d38a688547 0x274c350839f090a 0x1bda541c115022e)) (q (w 0x18241a282ef0626 0x21540c685fb0502 0x344a981c517fe 0xbbe36c82970b4e) (w 0x21432c84f3016d 0x17ec1fa843d0c12 0x1a9c2d3846116ee 0x1a8435a86ab0e46))) (q (q (w 0x1a84534443d801a 0x256c12c86f688c3 0x10f430482090cb2 0x71423083ab0bf6) (w 0x1a8424282970b4e 0xad4075800d0d4e 0x121414b82ef031e 0x3435086d90d4e)) (q (w 0xa8c54189ab01d6 0x454006829713a6 0xb8c41442a3822e 0x98c37b443d8fee) (w 0x118614e82c70592 0x102279c5cd0f91 0x12dc151822709ea 0x1060b788b5090a)))) (q (q (q (w 0x1ccc32c8b6d0df9 0x1a2c20187030c12 0xf7c20e8a6909c2 0xbc450800d073e) (w 0xb242d381ef03ce 0x1040168025042e 0x22d425b82a3044e 0x1ff242ac48502de)) (q (w 0x22b43b688a91212 0x121425b839d0502 0x11ee23d87d89153 0x3a408988551152) (w 0x85c0f781e51142 0x89c020802d004a 0xff445a84b70546 0x1b223ecc48502de))) (q (q (w 0x138456b89050da6 0x1fc2364c23f073e 0x22b43b687fd1212 0x17f4364847b0502) (w 0x1f644cb8a5914f2 0x79c16582c90b4e 0xb445080e9042e 0xa8c1138041004a)) (q (w 0x5bc45a8113096e 0x139c1fe800d090a 0x3a602e82048083 0x18842eb85cf0d5a) (w 0x5be32086810d06 0x89e0bf84510d0d 0x49419d816f02fd 0xa8e02685ac82df))))) (q (q (q (q (w 0x12ec0278049042d 0xec1b042a38546 0x1ecc14d86aa86c3 0x12843ba82b906f6) (w 0x10e45f943fd839a 0xff41bd829b08f7 0x3424284a10572 0x173c17242b9839a)) (q (w 0x25c434d8b1a87fb 0xadc14d82bb0396 0x1b455c8ae08b5b 0x1ab64aa8725120a) (w 0x8643a582750d49 0x12ec024804f0b6e 0x19a42d686ad0872 0x29240e586010532))) (q (q (w 0x16b64b882bb056e 0x25744a8873917e5 0xadc00684850536 0x128426584f10b5a) (w 0x118a2d6c485001a 0x7a41ee821904ee 0x24141d3806d0e66 0x2ea2356c9550e06)) (q (w 0xf741bf87190ea2 0x10e421a84bb0092 0x180414c8a490d5a 0xadc15181c5001a) (w 0x132c27884e70b5a 0xaea2d6c4850942 0x29a22d6c5ad0396 0x121415186a108f6)))) (q (q (q (w 0x11ee00680e501da 0x1ab62d682b31492 0x208c40e891511f9 0x173c60c46c98f22) (w 0x1a02369c63d0a52 0x203a39cc6410652 0xc9c39c86810c7a 0x127c2d646c98d92)) (q (w 0x46425d47758082 0x100c36387b38872 0x342428aa1001e 0xf6a3ecc0e501da) (w 0x1a7242ac3a700da 0x142a454c4f104ea 0x1cf445483451896 0x132c27387250e06))) (q (q (w 0x63456048a989e2 0x1bec11486db0e16 0x16dc345874e8e17 0x3114456c6090e9f) (w 0xa0413a870b0cb2 0x12402782190ab2 0x10e421f85070976 0x12142d3800d1152)) (q (w 0x2ea24a8c4f109ce 0x1d4439e850b0caa 0x169c00687250e06 0x13c426584e7090a) (w 0x18243a786688a17 0x208c34787388e7b 0x1a3436447399016 0x156439e86530e72)))))) (q (q (q (q (q (w 0x141c25d804f14ca 0x25442858439087e 0x11ec0e287d910aa 0x1dd427384cb09e2) (w 0x1042d686ad0b4e 0xae2285c48509ea 0x73453082a308f6 0xae602084850a16)) (q (w 0x2da23dc1ef0ab1 0x140f3895b04b2 0x1acc14b81c5010a 0x196415a800d0d36) (w 0x63c23d872b0c12 0x110421f83d705de 0x13c45348439086a 0x169c27a84e7093e))) (q (q (w 0x1b5435086a71542 0x2dac49280e50d36 0x274c0068485052e 0xa5c4d582b90082) (w 0x1bb42d442b98572 0x142e094876285df 0x16b63fb82dd1021 0x1b92356c2811721)) (q (w 0xf743c1837f0e32 0x10d425d8049009e 0x12ea359c0010872 0xe9c0368783009e) (w 0x1acc39289550dca 0xb7c3f246b38002 0x19be33786088d93 0x28b2376c58b0a79)))) (q (q (q (w 0xa7c3378739822a 0xecc16484ba8cdf 0xc41ba8029042e 0x17ec33786090d56) (w 0x85a1d9c507090a 0x2bd435580310052 0x1ff436987f48bf7 0x1343c1474f8fe6)) (q (w 0x1a7c08b81ed0976 0x192417546e18dc2 0x181449c86828eeb 0x7bc23d85570b86) (w 0x1df40cc81488fb3 0xb4c0f686aa90ab 0xe6e18a87390736 0x150a4a8c163068d))) (q (q (w 0x14a4376495d8b16 0x8e601982388ddb 0x264a191c0330645 0xcc17e49938066) (w 0x25d6019897485fb 0xcca50cc0331431 0xcc00a43338066 0xa160198284802b)) (q (w 0x7a00dc0330035 0xcc568401f8066 0xa36019828c945b 0xc9252cc0331605) (w 0xcc55643258066 0x1e4e019879294cb 0x3022127c033049d 0x154407740338066))))) (q (q (q (q (w 0x9040ea4a7995ea 0x142e08f850a9507 0x12ec02780490f05 0x1f8436987d29533) (w 0x2a62556c1bd0f9e 0x1af437c86e30872 0x407785ad0d72 0x2a6a54cc00d000e)) (q (w 0x10e461089cf168a 0xf4459a84bb019a 0x1aa43d94aaf801a 0x16a437486ef0e06) (w 0x2abc0018025005a 0x10f4354ca99001a 0x121427a84cb09e2 0x1ba627380410572))) (q (q (w 0x162c23f868d14b1 0x209c3b8863d0b9e 0x1bbe5568825105e 0x1fd419786911509) (w 0x215437782e30ffa 0x1bbe46b806900e6 0x2a6a3d9c6d31115 0x2156265800d09e2)) (q (w 0xb144508c070ce9 0x1d743378609166a 0x29e4392868b03da 0x13d42788a690d82) (w 0xae424287f90caa 0xb1602084cb001a 0x1ba4273804110aa 0x5241f2856e8cdf)))) (q (q (q (w 0x14a431e858f0a32 0x20bc413881d033a 0x1d3a1f2c8251046 0x15440f283e505c6) (w 0x3415c84f51762 0xf5c28384e701c2 0x12ec0898435093e 0x1ba4020866f0872)) (q (w 0x196452643e5890a 0xae421e83e48cdf 0xd543718b4287cb 0x3bc59a86bd0546) (w 0xd5600682b9090a 0x1b8e0e182730429 0x196a374c68d11f9 0x13d459a465b8572))) (q (q (w 0x279415c800d0aa2 0x196c1f281ef15ea 0x215615c882a87cb 0x13d43c881030ddd) (w 0x10fc23d82b90fca 0x2a6c21c84bb0226 0x139c27884cb1052 0x21542428041001a)) (q (w 0x1bbc5c5881c8ddf 0x44c1278151147e 0x2a6c21884390976 0x132c41487b5001a) (w 0x40c41184f10082 0x1e4448a82b90fca 0x1bbe24284e709ea 0x17ec38f81ef0765)))))))) (q (q (q (q (q (q (q (w 0x1fe453487250767 0x1acc37785070caa 0x215425084cb09e2 0xae402084851052) (w 0x1fc22fdc3e5001a 0xb8c2fd46ef9096 0x212e00a87648f6b 0xae427387b510e9)) (q (w 0x1acc1d947b58bf6 0x12143fc8a690e4a 0x141c282800d0572 0xece27886550082) (w 0x21941d982e30fed 0xf9415c84850942 0x2a6a1f2c7b50bf6 0x2b0c2fdc4bb0872))) (q (q (w 0x139c00682b9090a 0x1ed627880410996 0x16be08c85af0d85 0x9ec34e84390976) (w 0x1ed400188a104ea 0x121426584f11532 0xf9400682b90082 0x1ed615c85ad09ea)) (q (w 0xae42428bb10bf5 0x13d43da84e7001a 0x215627880410996 0x19640c686db1571) (w 0xb24165873d068e 0x1a7421c84bb10cb 0x9d413d828103de 0x13c442a88a10aa2)))) (q (q (q (w 0x34020848509ea 0x29243da84e707ca 0xa0458e82148f6b 0x284403a83170622) (w 0x18242a7854b0f06 0x2b0c06684bb13da 0x13c43548a9906aa 0x141427384f50caa)) (q (w 0x1ac437384850572 0x10400687b50ff2 0x9ec34e407587ca 0x3403a88a104ea) (w 0x1ed427880410a0e 0x1d615c85ad07ca 0x17bc33a85a30589 0x141c32a8075062a))) (q (q (w 0x1d61f280410f6a 0xb1613a82810e15 0x1c640c6807306fd 0x8640ea86e50db6) (w 0x9741bc41d5842a 0xb141a2834b03aa 0xd2a0eac73d0cb2 0xf74039820d031a)) (q (w 0x1d4436e871906fe 0x17f433485b70ea6 0x7560ea85530ab2 0x1b6c1bf83ff0319) (w 0xc84384870d0e2a 0x87413d83450696 0x1cec06981d50442 0x10e421a843f0976))))) (q (q (q (q (w 0xae400686b31536 0x139c02084cb0942 0x121403a84f109ea 0x9ec2d741d587ca) (w 0x1c1c10d84bb04ea 0x1acc00180310052 0x1d426584f10942 0x3402082b907ca)) (q (w 0x1cc0c64355890a 0x9041a5821b06f3 0x1b74454866904f6 0x141c32a87f912aa) (w 0x1284006835503aa 0x13d427380410996 0xf94242807509e2 0x1bea0eac2b90b5a))) (q (q (w 0x6345ff43558626 0x1a9c46b86d700e6 0x1acc27a86f10dc2 0x10e425d81150572) (w 0x132c25083b31536 0x3403a84f109ce 0x75424283e50082 0x9ec140886486ff)) (q (w 0xc4014821b042e 0x10fc25d847b06fe 0x12841d98a9b0872 0x13c427a84e70996) (w 0x1d41f281d5090a 0x1d6524800d0082 0x75610c80490975 0x1f7a1bfc91311f9)))) (q (q (q (w 0x3454d42a5854a 0x32c2fd43b38996 0x97c12e8a1087cb 0x195452982150a9f) (w 0x265c29285a88b5f 0x3bc0008025005a 0xa8415286fa8b53 0x14dc33385b50c12)) (q (w 0x199c51742a58a4a 0x10e40f481d48d3b 0x1afc37c86a51572 0x340778b350d72) (w 0x14dc2fe866883ab 0x205c374880483d3 0x1ff4346816e8d53 0xd2c0c186a905ba))) (q (q (w 0x14c43048659058a 0x34c34e81e90392 0xecc21c84bb0dde 0x13c402082b9090a) (w 0x1d41b9865b09ce 0x14cc62282c482df 0x12415185f30432 0x10e425d873b009e)) (q (w 0x12141bd816f1536 0x139c03a84f1001a 0x5be020865b0996 0x1494152852f0a69) (w 0xd1412e81f6858b 0x132c1f243b3842a 0x1aec37585a887cb 0x9417786c68a6b)))))) (q (q (q (q (q (w 0x341518b350232 0x634176834685df 0x8644c882810a5e 0x7540278049044a) (w 0xbbc01681c9166a 0x10e421f84bb11a6 0xf9429a86d914d2 0xae4242816f0942)) (q (w 0x139c03a84f1001a 0x5be020865b0996 0x1c39282a51841 0x34c34e8668854b) (w 0xa9632a82a50976 0xa8406989d7046d 0x14c462586090cea 0x12141b982a50392))) (q (q (w 0x13c428387250caa 0x3402084cb00ea 0x167c1d94237800e 0x14ec2d785b51796) (w 0x141c61087250eba 0x14bc4c842a18996 0x33425d82c50542 0x1c11b84a10196)) (q (w 0x13c42838725090a 0x340b784cb00ea 0x19a2066c65b0082 0xdec35082a30a66) (w 0x1ca406685350942 0x132c0b785070caa 0x3415c8041090a 0x16b427a807509e2)))) (q (q (q (w 0x28c454d40cd8572 0x30841b98a8b02df 0x1ce425d81ef0872 0x1214003811515ea) (w 0x1d406684f1001a 0x8de02084cb09ce 0x1a74337827d08c1 0x34350852d0b6a)) (q (w 0x110421f84bb03d2 0xa8c3508a690872 0x334020800d090a 0x1d41b9837b046e) (w 0xa9630086688543 0x63c05b8259059a 0x21421a844103ce 0x1ad436c8a690dee))) (q (q (w 0x13c4020800d0d42 0xdcc1bd823709ce 0x14c433785330392 0x121406680750542) (w 0xb4c21c816e810b 0x21408b81ed0976 0x3424282a10392 0x139c03a80cd09e2)) (q (w 0x52a042c0410996 0x13c4006804102de 0x2d205bc075019a 0x1bfc36d80b5831e) (w 0x2d4141414b8df6 0x1b4436687010daa 0xb2c0a582f101a2 0x10e421a84410976))))) (q (q (q (q (w 0x2ec2a881e7016e 0x149459a80250056 0xa8c33385b50c0a 0x3415c853b0a72) (w 0x8dc02084cb09ce 0x33424280850942 0x16ac35c402b80ea 0xb45d880ef0976)) (q (w 0x8dc04284a10056 0xae402084850996 0xae06684f1001a 0x16d4337827d0cf5) (w 0x21600686a10a5a 0xae421e84f50055 0x14cc15180848057 0x79c1898262810b))) (q (q (w 0x1bdc55c8441087e 0x2d635086a714d2 0x2d408b839b0bf5 0x7a40e485310cde) (w 0x12141bd8373010a 0x1d406684f1001a 0x10426584e70056 0x2aac3794085846e)) (q (w 0xd1c0c686d70d9e 0x2dc21c84bb0596 0x2ec2a882750502 0xa8c3028525166a) (w 0xac00682b90a72 0x13d402084cb09ce 0x121404284a1046e 0x1d42da8667019a)))) (q (q (q (w 0x14bc14e81d4816b 0xae42da80b5005a 0x104265802b09e2 0x214250823709ea) (w 0x264403a80cd090a 0x1462015c075010a 0x1e8c020c479034e 0x139c27a8863111a)) (q (w 0x1d40158aa506e6 0x5400f875a8057 0x7c00d876080eb 0xa5c5b54085802a) (w 0x10e421a83d6816b 0x7c00d884a816f 0x33602483dc8177 0x8e2068c33d16bd))) (q (q (w 0x21c022414b867a 0x63e30082b482df 0x1caa0eac5cf12e9 0xe9c25d42378dfa) (w 0x9be19e826e84c7 0x9f631e833d1755 0x1e72131c11704c5 0x1d9a141c191033a)) (q (w 0x1d8a150c1910332 0x1e4215cc0f50202 0x8e2162c1af034e 0x93a176c3370662) (w 0x6b43b342ef829a 0x6c03a4331834e 0xdee186817e80eb 0x302a177c11d05dd))))))) (q (q (q (q (q (q (w 0x74177437586ea 0xe6e13085ca85df 0xd121d9c2410569 0x8e21f2c675180e) (w 0xd1221ec2ed1302 0x3b45f5444194a6 0x10741eb44a181ca 0x14c627a87a68a5b)) (q (w 0x59a0dbc1b70add 0x48c42945338126 0x174c2b54535823a 0x16a603483da8b3f) (w 0x16ae11c89790ee5 0x1d6a2d6c1571645 0x4743b245af823a 0x196e2da8bca8bf7))) (q (q (w 0x150233dc4551295 0x2fb234ec5b9070a 0x141c56e46a9852e 0x110618b84408d63) (w 0xfbc1f984470799 0x1ace2e1856c879b 0x288235ac3a717f9 0x185c2a146cd8062)) (q (w 0x48c2d746cf8c16 0x48c08e874c8b5f 0x13c427089048da3 0xb6616c85b68db3) (w 0xb6a370c3351301 0x5440b446e5866e 0xebc1d58bfc8dcf 0x1ba630783d4875f)))) (q (q (q (w 0x312359c39d0d65 0xc3c1aa46eb814a 0xaac2cf823886ab 0x191417682db0c4a) (w 0x167e22f83dc8557 0x151a378c2e1101d 0x45c12945478396 0x18e42ca865084a7)) (q (w 0x194602f83c88b2b 0x2252380c45f13fd 0x1ffa383c5910b2e 0xb9c3f2470b85c2) (w 0xa141ac470d85d2 0xdd61ae8374850b 0xf6a38ac5d10ad9 0x29c11c473b873a))) (q (q (w 0x1cf603d8852814f 0x22723b9c0610add 0x16143f947a38b0a 0x1f7e2c08c588f6b) (w 0x7c00a801b0e89 0x1c561dc87148ff3 0x290a425c0230d3d 0x270a42ac5cf0ba2)) (q (w 0x25c41b48658512 0x21d60b5816d02a2 0x2dba39ec07f0e79 0x15ec53748a98ba2) (w 0x245618a8c2691af 0x1aca4a5c2c31259 0xa641f6499783ca 0x52a1f6c6050536))))) (q (q (q (q (w 0x161c19f414b866a 0x270e1418520866b 0x14824f2c58b1679 0xb844054521832e) (w 0x1b960fd86e493ff 0x10ba1e9c5db07a5 0x71415a408f811e 0x52401f85428bb7)) (q (w 0x1b921c6c07f071a 0x135424c46e58c8a 0x1b410c40dd81ba 0x135603b88528933) (w 0x211201ec03d146d 0x4942d74845820a 0x1a762cc869c8b5f 0x236238ac5930e29))) (q (q (w 0x15ec3ea48d98c56 0x28860d68c2e8fab 0x22a2517c6451579 0x15fc61448a98b26) (w 0xce3208032946f 0x16b22d5c9930b55 0x161410a45ad802e 0xd761ae8954949b)) (q (w 0x273a4aac35f1841 0xd7c1d7436386c6 0x93e0c8824e875f 0x1f6a4e7c1f31439) (w 0xc6455347db865e 0x7de1d381f6943b 0x28a21d3ca7f1345 0x16941b145798af2)))) (q (q (q (w 0xbbe07a82ee86c7 0x7da3edc68f0fb5 0x67458f41f786be 0x268e140821886bf) (w 0x188630a862105b5 0x10f2514c07b07e1 0x214a52cc2ed1406 0x5440bd4a6f808e)) (q (w 0x29fe13386d294f3 0x2a2e3f180eb0f1d 0x24ec0c089970cf1 0x109c1cb41818a02) (w 0x15dc3e9439787c2 0x173c4fd43e18f9e 0x19e60de81c10fc2 0x26e22fdc1230bf5))) (q (q (w 0x74c40149fb8922 0x1292409c8130576 0x9d455d4a99807e 0x2a9e052817e954b) (w 0x2aae294858f1265 0x239a557c299056d 0x3f44d84997932e 0x140445b81809363)) (q (w 0xb4402984bc8303 0xa0410d4053822e 0x6c00f8364956b 0x2aee1ca838f082e) (w 0xf7c1ee83710d69 0x160e280048d6b 0xd2c1a383111571 0x2f414b8004957b)))))) (q (q (q (q (q (w 0x121c25c40058586 0x1a6c35c80f09583 0xb415a4ac3801a 0x12241a94ac79586) (w 0xf4424484b886a7 0x79c4ad4ad19586 0x4243b14ad38636 0x27c0604ae181f2)) (q (w 0x109c224801a9607 0x1e5410f82ba8893 0xb7c411421f839a 0x2c7607386a69637) (w 0x297a58fc2e9105d 0x2d2252fc2bb0536 0x180c25b4b23852e 0x2cd62c088f6964f))) (q (q (w 0x2cf60e685870435 0x18a21ffc45f07fd 0x6fc0e08417091e 0x4ce2c381329687) (w 0x27025a2c32f07b1 0xf142b949c18012 0x12aa2eec5dd03fa 0x105c1b44b6b8c32)) (q (w 0x2dbe123833296db 0x1a9a5bbc3190df5 0xbc55c8b798546 0xaec30382990536) (w 0x73453089ab0f2a 0xb7c40e4b838b0a 0x8ac14480c2970b 0x2ad60398ab48187)))) (q (q (q (w 0x129c0a484911665 0x4741b24b8b96a2 0x2d445c584a50246 0x2e362d782da9717) (w 0xb6a144c2890471 0xc3418a880b0a16 0x7bc57a8ac28a17 0x24942a882971482)) (q (w 0xd4c5614b9983de 0x2ea604083f29743 0xaea5d5c1ef1801 0x297c3ca4bb182c6) (w 0x2f3a52fc1cd1356 0x28c0614bc986da 0x2f4e13d834a8187 0x22dc1cdc39b0ce5))) (q (q (w 0x1444aa48b78bfe 0x1c4a5eac4b70972 0x7fc0334be18d36 0x223e44787ea80cf) (w 0x24925f5c1631249 0x4541174ac7958e 0x1c0c12f8b0c845f 0xf5c0148380961b)) (q (w 0x1c5c6024bed87ba 0x18742b94bef97da 0x2fde2348b5697e7 0x2b1a234c4690dd5) (w 0x2cc1a546eb852e 0x9c014853a8167 0x1fd42be87ea8a77 0x2ff61f184a8958f))))) (q (q (q (q (w 0x22c445f8489144d 0x213e084884e97ff 0xb6a4cdc48f1335 0x28cc4f64c01826a) (w 0x15ac03283c89467 0x2045fb4c058ad2 0x30060ff8c0097ef 0xf6a604c0cb1585)) (q (w 0x6243b34c0b93c2 0xc6433b4c13830e 0x25bc11c4c178cba 0x197c3308a2f0ad2) (w 0x173c19282e50c3a 0x2982194c3290d1e 0x25024b7c897039a 0x4fa374c6e90b22))) (q (q (w 0x15fc2aa4a618312 0x283a60cc5a50b46 0x177c1214a0f8ba2 0x177e115840508e6) (w 0x30d260fc0270429 0x213c2514c2183ce 0x2e5c28c484f894a 0x2c2c21a8b26972f)) (q (w 0x7ce0f98338964f 0x201a19cc60b0985 0xedc25f4c2585be 0xd945328882985b) (w 0x6c00f8015010a 0x30be311857294cb 0x2fa2619c4750175 0x68447e4be988ea)))) (q (q (q (w 0x17641e08910986b 0x2bfc35984b69223 0x11f414780c68d67 0x14a42c68568986f) (w 0x2043f54c418c72 0x4743b54c438eda 0x1b4a62bc08100fe 0x2b4262cc52700ca)) (q (w 0x13742014ad19742 0xd9c1b484be9743 0x834503851898b7 0x57c1794a07868a) (w 0x2c5c282850705e2 0x318e01588b31796 0x170c2e786750e99 0x8d4116830898cb))) (q (q (w 0x31a609f876a98cf 0x2082635c4e70e8d 0x170c5cf4c6d8056 0x25342a04c6f81b6) (w 0xaec15b81c30c02 0x188c09d82ba98e3 0x16c45d1844501c2 0x4ee1c486310cd2)) (q (w 0xeec0de81c10add 0x852222c7c70c86 0x15be0e488d7047e 0x27de0e081bd13ed) (w 0x1d9417089690eb5 0x64009801d05ce 0x250430888cc98e7 0x31ca63bc59b18eb))))))))) (q (q (q (q (q (q (q (q (w 0x2d3c3ad876103de 0x64009801d05c2 0x1d2463b87e10382 0x2d3e00c8013003a) (w 0x187c33e855f0981 0x12bc3278921119a 0x31d400c80130c76 0xc54632455f969e)) (q (w 0x195400c8013003a 0xb843ad464f8fa6 0x64009801d0cfb 0x1f4c327856a919b) (w 0x1f8431d81c1037a 0xb9c3b288cd122a 0x64009801d0e92 0x1f4a327c55f0fc2))) (q (q (w 0x1eb25a7c9150b22 0x1d243278b4f05ce 0x1f8400c8013003a 0x1d922afc8cd0abe) (w 0x7400980191032 0x6417382e10eb6 0x193e3ee801d0026 0x17442f085950791)) (q (w 0x6431c89c90ad6 0x6ec2cb853f037a 0x1f82466c1c10c56 0xb844a0875b122a) (w 0x165c00c8013003a 0x1f3c46687610c56 0x1d942af87490c9e 0x4c00c87dd05ce)))) (q (q (q (w 0xc5433c455f803a 0x741868a7b0eb6 0x190c00c8013037e 0x284433c464f837a) (w 0x704321856b0b86 0x2ab2327c64f037a 0x193c3e948cd9422 0x6f400c81b68c9f)) (q (w 0x6cc28c41b78382 0x6042e187cb033a 0x640e081bd1422 0x19143f0875b062a) (w 0x193c3e381b70c7a 0x6400987d30e92 0xe642514181803a 0x4c30586190b16))) (q (q (w 0x25cc2b941b3880a 0x14043e5819d0366 0x1d1c0e081bd1166 0x4c00e85750056) (w 0x132c25b41b38032 0x108429641b7890e 0x1ee43928ab88a5b 0x18d450f464f8fae)) (q (w 0x144428987ad11ea 0x1a343e58b83030e 0x31142d88aad0bee 0xd141a382730c9e) (w 0x1ee4296802b0e8e 0x18f42b9839d036e 0x6f40e087d30e9a 0x4c00e80190aea))))) (q (q (q (q (w 0x1d6c09283f68a27 0x4c0df801d061e 0x2a6a4e4c1bd0032 0x2b1408984bd0a22) (w 0x1f5c3dc8235003a 0x193c1a58431081e 0x14b4289830d1392 0xe74223844f036e)) (q (w 0x6f43a6863d0ae6 0x7400c87d30382 0x144e21885750026 0xc543ad85af1845) (w 0x144c0d98b4f861a 0x1d143e981bd037e 0x4c00e87490302 0xa7463141b38032))) (q (q (w 0x25ac11f84250c9e 0x19a42838505068e 0x19544778315176a 0x18f432287e10eb6) (w 0x1f1c0d983c90ae6 0x1f5c3dc81c1037a 0x6400987d30e92 0x6ce0c08575003a)) (q (w 0x130a289c42505e5 0x1d1c24684af1242 0x193e00c801d0026 0x1d34343861f1651) (w 0xc3453d875b062a 0x190c3a481bd037e 0x6400981b30fa6 0x139c3274b83803a)))) (q (q (q (w 0x308e0d987d30c86 0x1f2c594868d1185 0x1f4c321874d1846 0x7400c80130366) (w 0x8c611885089847 0x1f5c3dc84f109c2 0x22cc21f84e7095e 0x190c3278c231422)) (q (w 0x6ce5c181b30fa6 0xc3418a8b8d0eb5 0x15742e787e11422 0x6fc0c081b30b86) (w 0x4c00e8749037a 0x196a0c0c7d30032 0xc4418b8669084a 0x19e4508865515fe))) (q (q (w 0xac3a38aab0e86 0x4c00e8593088a 0x1f5c3dc81bb0032 0x6fc00e8b4e8367) (w 0x14260de80190026 0x1f4c0d985851199 0x157428486788abb 0x743a481b30aea)) (q (w 0x6043e980190026 0x1d5449084c08367 0x193e00c801d0026 0x6ca222c5930889) (w 0xeec4fb41b38b86 0x301c2d9893c8cb7 0x2aac3a183450cd2 0x22cc3a385070a0a)))))) (q (q (q (q (q (w 0x1f5c3dc81bb0056 0x19543e985090aba 0x1426009801d0032 0x1f2c08980e111bd) (w 0xf8c4ac89a1122e 0x2aac36787c306da 0x15ac28485850f9e 0x7040de81bb0b26)) (q (w 0xe743e9865b0f8e 0x14262ba85088abb 0x6f4284855d0ad9 0x14263e9865b0f8e) (w 0x1d3431e85930ad5 0x1f4c0c081b30a12 0x743a481c1037a 0x1d0a0c0c0190026))) (q (q (w 0xaec300813b039a 0x3840858765056e 0x4ee00c8013003a 0x1e241d784dd0f95) (w 0x7bc5a1855715ea 0x23543ad86190c3e 0x7343d6863505ba 0xe0c2928539039e)) (q (w 0x2e8c252874306da 0x4c00e8669084a 0x6ce2ba87d70032 0x5241408069146d) (w 0x44c5dc81910ed6 0xc243ad81ef05a2 0x8b431a82c105ba 0x1d2411a81bb037e)))) (q (q (q (w 0x4c00e80190302 0x2e8c4d587428613 0x6cc30083090eca 0x15d401587470276) (w 0x64009801d0302 0xc244d587648367 0x7040dd89330e86 0xc2600c8013003a)) (q (w 0x1e243558ba10f95 0x26ec0e78ad5053e 0x186430f875b1686 0x1eb431a88d505ba) (w 0x14e42d98309039a 0x12941b6838314ee 0x24cc3a183e10a4a 0x1f5c3dc81c10376))) (q (q (w 0x4c00e81810a92 0xaa184c1b30032 0x14263e183af8afe 0x1d0a184c1810612) (w 0x1da449987651246 0xc2407083af0e8e 0x6040e081bb0366 0x6ce00c8013003a)) (q (w 0x1d6c184c2dd0f59 0x1d0c1b685ef0faa 0x1d1c09d8ba3094a 0x7400c85750056) (w 0x297c184413b8026 0x1d0c2f789bb0eb6 0x15241f08669084a 0x7400c849b0caa))))) (q (q (q (q (w 0x7040dd89330026 0x1f84284813b079e 0x640c087490366 0x314a09dc013003a) (w 0x281a0d9c1c10376 0x19c41a387cb0306 0x171c2e28acf0a02 0x1d0c2bc8a090b6a)) (q (w 0x6dc21285b10366 0x1f5c3dc86550cd2 0x15f40158747074a 0xc26009801d0032) (w 0x17d422a820d07b9 0xb2c45f450984e6 0x1c242e6832114e2 0x272437e86f30ebe))) (q (q (w 0x16c42da8509068a 0xc243a683a50fae 0x282412f85c30a4a 0x7400c857d0af2) (w 0x72448243218026 0x17fc32b84b7087e 0xc843348c450a6e 0x15e45048b0504be)) (q (w 0xe943eb87b90a4a 0x2c342ab43218afa 0x195c2968b0b144a 0xdb433483d70bfa) (w 0x18c40d985430b62 0x6ec18483210f9e 0xe943eb87b90382 0x642be802b0e8e)))) (q (q (q (w 0x6d20d9c013003a 0x155c25b825f087e 0x195432b852d144a 0x1ee433485fd0bfe) (w 0x6d62be83a50fae 0x19c42d783f70e99 0x1c43ad834517fe 0x6f40df81ef041a)) (q (w 0x15141b683db0096 0x7040dd81b50b62 0xac3a387cf0c62 0x1d240c0857d074a) (w 0x4c2af813b0e8a 0x1f2a184c01d0032 0x180c25b850f178e 0xdb41eb84550aa6))) (q (q (w 0x6ec0da85b10a8a 0x1d1c3e786310382 0x7400c857d0056 0x192a190c3a50026) (w 0x12dc03981b70a1e 0xc8418485570c06 0xf5c1ed841f164e 0x6d42d8854506da)) (q (w 0x7040dd87cf0c62 0x1d1c1d287d70f72 0x4ec3a2857d0056 0x4c00e855f0302) (w 0x14ac2ce41b58032 0x4ec3a281b3036a 0x64009801d0e92 0x157c0c085490c92))))))) (q (q (q (q (q (q (w 0x3c1d687048277 0x14bc26680cf0916 0x16cc29287d70f72 0x254c0e985671322) (w 0x4c2bb8747052e 0x313a067c019003a 0x26ac3e687ab005e 0x13141a2839d0faa)) (q (w 0x191c53d812d061a 0x6f40df80cf0eb6 0x1d1c24687d70f72 0x7400987550aee) (w 0x60449180e10032 0x6400e80130e92 0x15f449987be819f 0x6ce0e081bb0aea))) (q (q (w 0x123449280e1094d 0x6400e80130e8e 0x4c3a388010eb6 0x1f3c3188019003a) (w 0x743aa8747019e 0x1eb2067c0190026 0x1d543a380cf0362 0x33e00c8013003a)) (q (w 0x24120dac39d0c9d 0x13c413a827b053a 0x24c4508843f0996 0x1f8418a8add176a) (w 0x139c3e581a7164a 0x6fc16081ef18ce 0x6043eb87b90376 0x157c09d80cf0e92)))) (q (q (q (w 0x64009875b0f5a 0x13d40104309803a 0x64009801d019e 0x1eaa190c7ad0206) (w 0x18cc3a181ef036a 0x743ad83210612 0x1eb409d80190026 0x1eb416e855f0302)) (q (w 0x13842e28230836b 0x284445984e709e2 0x1f5c3dc83f70fc2 0x191c53d830d025a) (w 0x33c0c081bf037a 0x7400c80130eaa 0x6061588774819f 0x3b413640cf819e))) (q (q (w 0x24120dfc29701ca 0x4ec067426d8872 0x1cda067c1b50abe 0x5fc31f844f08a2) (w 0x56e072815a8277 0x103c562844f0981 0x6d61868235003a 0x5ec0a88b950041)) (q (w 0x4c00e81b5082e 0xc34067819b0032 0x15241e584c0836b 0x1d5449081b5080a) (w 0xc2600c801d0026 0xc2440c869d0f9d 0x743aa81bb036a 0x6d600989210032))))) (q (q (q (q (w 0x5e2184c2e90fb9 0x5e62608b21089e 0xf820dac1b5184d 0x2f9a0d9c5490366) (w 0x5fa0e0c1c10376 0x640e083cb089e 0x309c18684c10a92 0x1d0a0e0c0cf0336)) (q (w 0x4c0e083219032 0x6d43a38019003a 0x4c00e87551242 0xc643f041b58032) (w 0x273c1ac86fb0d22 0x176c51b830d04e6 0x1f2c0a48069184e 0x38c07386a709de))) (q (q (w 0x8b4010830b124a 0x8d400c8013003a 0x66c15887d70f72 0xa5c0d98b5b019e) (w 0x39c0ae8b9881cf 0x39e24d81b30172 0x39c3ee82e9019d 0x39c0898b2281cf)) (q (w 0xebc18440e7836a 0x33c0da80e70f86 0x6ce16f875a81cf 0x64009801d01ce) (w 0xb8c3d640e7819e 0x154a073c0cf01ce 0xfda0dac555160e 0x2340b341c18272)))) (q (q (q (w 0x151412489d4846b 0x6bc46e425184a2 0xc2e31a8b388613 0x1d521d6c3550691) (w 0x1d521f0c11f0252 0x247220fc07d00ee 0x1ff2228c9cb01d6 0xf04507448b85ce)) (q (w 0x122e24588ae899b 0x302284c0431531 0x2fa297c0a508de 0x254a05fc0c70896) (w 0x22bc17088170386 0xb7c417444b8916 0x38415d89028917 0x18c425385538386))) (q (q (w 0x9aa2aec879091a 0xf0425f455f8ee6 0x240c25345678c86 0x12340f182b10c6a) (w 0x12a22aec8790aba 0xfc021848d0672 0x10e43c81270aba 0xd2a19cc4270bed)) (q (w 0x14a4423455d847e 0x193e3ac85cc8b3b 0x20cc32dc07b0e99 0x31a33cc8e11076) (w 0xa043c381ad0102 0x19e40f0834b04e6 0x13bc44941e188f2 0x92c01e41e183c2)))))) (q (q (q (q (q (w 0x7dc4a987fc807b 0x1dc10b83db0f82 0xdb401e80c700d2 0x13dc2728509094a) (w 0x13bc44981ad08fe 0xa0413a87870aa6 0x21a42c4834b04e6 0x22ac3f0815d03c2)) (q (w 0x21e402188870386 0x18c40f1403d8896 0x1244021c7c1094e 0x1f840f0c0770e9a) (w 0x196a0f1c037020a 0x16243d1886911c2 0x154e03482810436 0x70c01b81e30f0e))) (q (q (w 0xbbe0c882ee83c7 0x41432dc6d10291 0x1ea40f181910a12 0xf62258879007a) (w 0x142408281830cb5 0x154c0f0878683c7 0x1f84082850903c6 0xf422588790386)) (q (w 0x124407c804283c3 0x1f8401b80770e9a 0x77c04f8b008087 0x3e4085874d06c2) (w 0x10c28486d10292 0x7843d481850f0e 0xf601e818310f2 0xb7c3fe8953102d)))) (q (q (q (w 0xf441781c305c6 0x10e20d8380807b 0x220a0f0c46b1699 0xe540b741e38776) (w 0x106e08284a482df 0x14a45fc85631881 0x14263468a748897 0x129a2a9c07b0ec9)) (q (w 0x158e24d84ef11ea 0x52232dc38f0949 0x4843b241018202 0x4c462d46798256) (w 0x30ca367c831026e 0x1cc51b473788d6 0x18dc4f980da8e93 0x37606e82ae8e9b))) (q (q (w 0x2bea3acc2e90ff5 0x284c3f74769873a 0x15ac03289768ee7 0x135c33240658ad2) (w 0x12da157c2af0c52 0x1fc226bcaff13ce 0x1c821bfc50106fe 0x22cc08b843b0636)) (q (w 0xdfc45a84b715fe 0xdfe3f584850682 0x2ec196865f0cfd 0x2dc421485cf131a) (w 0x1d3c31e832518b2 0xb7c3f1837f0ffa 0x15fc3f587f50a52 0x15d42c287b50b12))))) (q (q (q (q (w 0xcb63ac87ad0056 0xa443fa87490ed9 0x1d643d68273064a 0x10a62398b2c86ff) (w 0x1faa314cb910f19 0x35426146658b12 0x190c318848d094e 0x133632184cc8e43)) (q (w 0x1fd23a4c5b90dd9 0x19963328a5d0afe 0x12aa33ccb510cf1 0x150c2dd81df007e) (w 0x162c29486310dda 0xf2e5f883ca807f 0x18c41cc474f9612 0x1294253842707d2))) (q (q (w 0x109e24684be87d3 0x1dd62938c590791 0x1e8e31d812704fd 0x1f8a213c63b084d) (w 0x1bb23d5c7fd162e 0x1fc59947b98b76 0x25604a842e8f87 0x162c2664387870e)) (q (w 0xe6e1cd8676899b 0x115c339843b07ad 0x1dc58145038a06 0xf7c02683b48ce7) (w 0x17ac06347cd87ae 0x1f3e31f8a2c8bd7 0x24a21e3c3c71735 0x1234253860b0cf2)))) (q (q (q (w 0x1f5e47687ea8cf3 0x19e2314c2810c51 0x1f5c03f876501f2 0x1cec26246798fd6) (w 0x129c252860b06da 0x199433c8145091a 0x1cbc3fd414580d2 0xdea0a2c127028a)) (q (w 0x18143b282cd00be 0x5242ab810901f2 0xe743f2819b03de 0x61413986ae86f7) (w 0x13bc3f88347068a 0x1e3447a8b0e8aaf 0x129a02fc05f0aae 0x1d922abc60b01f2))) (q (q (w 0x126c02f855713c6 0x5141bd83150c16 0x19945ba87fd0fc6 0x130c32187f50982) (w 0x246202fc127091a 0x23d44854145820a 0x314402f437b8f1a 0x158c3f8405f891a)) (q (w 0x17c3fd862d15c6 0x3541b3405f891a 0x109e2138bb30e5e 0x1f6a09bc137078d) (w 0x1a3c54245578c7e 0x2d1c213872c8cf3 0x6ac28c4427891a 0x1cb618a840a8d5f)))))))) (q (q (q (q (q (q (w 0x19e03d83bf00cd 0x1d1a397c433164d 0x2ada3ebc129023e 0xdf23edc60f0c16) (w 0x2bbc1e4437d8052 0x19141df84008fbb 0x1f862c488688803 0x3002419c6331675)) (q (w 0x272c3cd48478c8a 0x1fba45ac86b0fde 0x23363f687fb0056 0x96c21f84cb127d) (w 0x29241a286770cea 0x237632a8669084a 0x237e07c81090819 0x60c0cc813f0f09))) (q (q (w 0x211c0ba84d89217 0x187431286230892 0x1004514856d07de 0x164c03d81ff077e) (w 0x424429406780ce 0xe243dc43bf81f2 0x1fc3b543ef8c62 0x4144de81491772)) (q (w 0x1d8c1b288828893 0x5240c4807f06ce 0x60c08289bd0892 0x840c2876a8893) (w 0x1e342c28c1a8ed7 0x1ee614081850f3e 0x86c1a189511245 0x310c3b38585039a)))) (q (q (q (w 0x1dac47087b90efe 0xf3c034807f0102 0x28345fd421b85ba 0xd9c2038413030e) (w 0x3e408488df0042 0x60c224821b0292 0xd9c1b28a6c8437 0x22a449b801e8687)) (q (w 0x55c253860f0b26 0x124407c82ad01be 0x19140928b510686 0x2e2a224c341019e) (w 0x23e400f88a90c1e 0x37c0ab8449028e 0x5c24880f9055a 0xd040678645024a))) (q (q (w 0x5c5a88c68802f 0x33c09280670436 0x20422440178682 0x5e0928067002e) (w 0x214c4de8b910f4d 0x5243c2807f0502 0x242c03383bf1772 0x5e1708125002e)) (q (w 0x12e026804b1351 0x24f2033c69311b1 0x195433483e5084a 0x2844459843f0996) (w 0x86e2c6844a828f 0xefe1bb853b07bd 0x2ab2131c60704c5 0x2d821f2c5830afa))))) (q (q (q (q (w 0x11265f1851509ba 0x194c2fe8bc10d0d 0x301c4b5819e8897 0x14ee29689d6833f) (w 0x183e1a2823f0cd1 0x12c414e854d0cdd 0x22cc51985050a76 0x15361d282c3017a)) (q (w 0x19c445884870a75 0x2f41d2854d0632 0xddc1eb454d8586 0x168c39284370b6e) (w 0x19c41fa8ab28ce3 0x168c37e87530df6 0x10dc1df8bec8ed7 0x1a9c3b5852d0e4a))) (q (q (w 0x22cc18d86fb0e32 0x168c08b84b10a76 0x122401582c3017a 0x10dc06686a0877f) (w 0x121c24489050ce2 0x1d4c57f84bd096e 0x1bec37e86f71796 0x22cc1308afe819b)) (q (w 0x14ee134898c8963 0xf82338c68f1689 0x152410d43e1825a 0x15e02b8c568437) (w 0x10a23b5c58b141d 0x160c4c144298b32 0xca632083288f73 0x1b3a0b7c10f02dd)))) (q (q (q (w 0x168c55946cf8c86 0x237e0c98a589107 0x2992485c57f08f5 0x15ec2b74417882e) (w 0x4d609a8a348adf 0x6fa427c631109d 0x11e428441bf801a 0x15d46238c709233)) (q (w 0x9240b6491d8056 0xfe2124c36107f2 0x1a5c61a43619172 0x146428682829267) (w 0x1d2249ec4f5126f 0x11e449e4951870a 0x541b38526927b 0x25ae521801f0036))) (q (q (w 0x27d24c1c0650be9 0x54a4c8c68d0cbe 0x13d43d44153855a 0x19041998a149353) (w 0xcbc0678332937b 0x25e4132856a8667 0x299a4e4c63d0c3a 0x11d43fc896b0b06)) (q (w 0x173c4c8824708d6 0x8b4346866b0aea 0xf943df422d93d6 0x1fa453f897887cb) (w 0xf942e789f50d06 0x114a1f2c68d0cd6 0xf944f547f988d6 0x8b649e802b045a)))))) (q (q (q (q (q (w 0xf962d387a50c11 0x67c2b6825518c1 0x183c2e185a31106 0xb0c2a483150822) (w 0x162440e45a78caa 0xf9414e85a68f4b 0x1acc24084f10a0a 0xac2ba84850caa)) (q (w 0x1e9416180bd0a92 0xb8c19645a78056 0xa5c2d3832d8d2e 0x15d4359850507ca) (w 0x13c42958549045a 0x3424284810caa 0xcb22d3c02b127a 0x16244318adb01da))) (q (q (w 0x121424084f1008e 0x1ace015893d001a 0x168c14e819f1879 0xc54208860f1262) (w 0x7f457a86b30f4a 0x169c0f2806100ba 0x120432a8549045a 0xac49e82c3090a)) (q (w 0x2ae4164821280bb 0x1c944d080310052 0x218c4aa8adb0f4a 0xa7414f8589065a) (w 0x245c27083e5052e 0x11c2a4800d00ba 0x120432a84f10a56 0xa6242802b127a)))) (q (q (q (w 0x247402ec589111d 0x2924201419f8056 0x2a843af839b0a0a 0xa402e819f001a) (w 0x121432a84f10902 0xac49e80470a92 0x8b449e802b0fc2 0xa649e802b0fd2)) (q (w 0x255435080d31341 0x14141cd419f8e52 0xaa196c75f0806 0xaa2d3c93d0fd2) (w 0x8ec21e46b38b12 0x16dc0928a2f0f4b 0xa0c5c08079100a 0x18143a5879701de))) (q (q (w 0x1be436084f5122e 0x13c4196835d07ca 0x21a427086550902 0x143435988630f7e) (w 0x8b40158575090a 0x14a42958549127a 0x4003800b0b4e 0x8c17787448017)) (q (w 0xf9427a819f0f2e 0x138432a848109e2 0x34359886310d2 0x24f411684850016) (w 0x169c29580290a92 0x2e015893d13d6 0xa610a823f00f1 0x9044a9419f838e))))) (q (q (q (q (w 0x29543ad41c780f2 0x222a116c36706d2 0x10ba11fc8890faa 0x2082196c0970b7a) (w 0xd76416881f0016 0x2f7a2d3ca630429 0xe5c4c146b381fa 0x14a4321856903ba)) (q (w 0x18cc2c586ed13ca 0x1be62cb8bd0872f 0x10523dfc3930dd9 0x10d457f44158872) (w 0x9842ac4435886e 0x10c1ed443784ba 0x64453c404387ba 0x40603f81008ab3))) (q (q (w 0xdd6282850706e9 0x15fc3f0c1ef1179 0x22f60468c36911f 0x1d32135c3c904d5) (w 0x1a023a6c6890b9e 0x12402549178cbe 0x24763478a748097 0x235249ec3bb1899)) (q (w 0x12544654955891e 0x15dc53b496b8242 0x1fec3168bba8aef 0x2e4a4c1c7ed0fd6) (w 0x1cc42a949a188f2 0x27565a8878d06f6 0x1fb43f1812509de 0x278e3f589a10fe2)))) (q (q (q (w 0x260c324834105d5 0x17ea4f3c9e30586 0x243e445fb96a2 0x1fc4277837a93e7) (w 0x27de3f685fb1342 0x7943ed8bfd135d 0x1a451b82190fea 0x2b540e7864e8fb7)) (q (w 0x7bc10b89bb0f92 0x1fd42c9891c940f 0xa0413b87e5140e 0x17c3f787e704e6) (w 0xfa44f187db0cd6 0x3e447087f30f6a 0x310c3b280c90922 0x1fac034807f00f6))) (w 0x1e2064c7ed1306 0x3e98b6a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2150150837085366486082543669100548),(4,140754602672239),(5,123703179010133),(6,67),(7,1805979735667294212),(10,119860593524869),(11,1040448625401323585),(13,119860593524871),(15,119860593524883),(16,702641815212294172),(20,572014330300907556),(21,66527433515093),(25,9408965508352879984802),(30,139649050722388),(31,8523427203480563515572),(32,15101141149),(33,802216581217963555740656402436),(37,47832446869511),(41,423386197420032007),(42,125908376854661),(43,110511053152272),(46,900786452974452788),(47,118211795648564),(49,292764215503224849),(50,74357719601440902302056625),(51,136904701681889),(58,981897982156128310),(60,1040492),(66,1035947774888738918),(71,8707800064226497896593),(74,8707800064226497896581),(83,837764099563708551),(86,4362584081),(89,364827306092535817),(90,391858251249393671),(91,468426593351049284),(92,468430991934283783),(93,981897982156111924),(94,1491011),(95,7637744768020833730696),(97,7674764365205163180177),(100,9408650200846982250548),(102,1416245700833052628831042351110314079472173100),(103,1573027),(104,17181958319),(107,314470321470447065917869735980),(109,9187550532977523703905),(110,74357940935338842264133787),(115,1335399),(116,126455515504783),(127,959366236768223379),(128,905311496569012357),(153,55531914469381),(154,855784545252941959),(155,127008023134343),(157,9408807865323961450646),(159,4362338321),(162,1013427024684040328),(163,4685950432362250117182),(165,140200551743650),(169,8080498149338322731155),(173,14647097636781151133702),(183,69218862224589580804358277),(188,7932820612307949322374),(192,105565331071029),(199,8254824484),(207,572014330300907525),(216,14430150837),(217,869275001425002550),(218,807170154911494033511581073480),(219,6107619398),(220,1130537661184376980),(223,25995041347460474903633926),(224,1148536114761842854),(227,69822679785517),(234,77380661339775981498007756),(239,98967590576260),(240,16711950543),(241,1040455223410761924),(244,59380608049188),(249,4058752127208975163439),(250,468430992672546863),(251,2150158273491089243907087965470759),(256,292768064330965029),(257,1035941177416278159),(258,126455515504774),(259,3959857188),(269,1121527164602982526),(271,117104968507445),(273,1130538760830238870),(275,77078245480468785201938582),(276,1806001728584532012),(278,7932829615108083712054),(279,14647106643980540108804),(280,262472306053458114634320543810),(281,136352328237109),(282,56825896815999337094086801),(283,32040297805993102333558828),(284,102266259734690),(287,8486529217773179535413),(289,1071984268623061157),(291,1153052362061512877),(292,7084360462957842505876),(295,729669461632794772),(296,604183958513249633633201004692),(297,463918595878346759),(305,391853303447052295),(309,4990047236500344315688311944822918),(310,2150170653798176453410861072367660),(311,1153061704084750486),(316,87970996723721),(318,140204511649967),(319,135254628819094),(321,10805313564),(322,633883637795520633611060773009),(324,837766849014022289),(325,495453140528414775),(326,106115355779234),(329,572024229798355023),(336,10804756496),(337,468422195505561607),(338,884787),(341,70126220757663846895992982),(343,76775866442615785679896731),(348,1008892638194090080),(351,468430992672628743),(354,123705863176220),(362,9003056068993060544676),(363,572013783632502857),(364,32947139744644019507281964),(370,9445881521099197178046),(374,105015642783906),(375,1286291),(377,262472305868963647901279993884),(378,127008023060627),(379,936835043887792261),(380,140204444541025),(381,9224227824150620029085),(382,869298643609600157),(387,554003234286264358),(388,17114603713),(389,986405429537317012),(399,14462814842529937571886),(400,8412372896833289510965),(401,106115691282594),(402,1148544911525945506),(403,106115690905654),(404,9408884439711967797410),(406,936861435589664925),(408,123705862881296),(409,140200551833772),(410,55531042054197),(412,9445804952206735614128),(415,468429892288585781),(417,69822882403525879189782660),(425,51682885427219),(426,14905446628856175190060),(427,35738289102901),(429,80273342496835),(430,9150598488138068787264),(431,140752589545673),(432,487806410559383904153454674064),(433,30226798351064124178899015),(434,887298196832829572),(435,896305396087570564),(436,950348591616016516),(437,124804368744580),(442,2576128491667288976621953020477446),(444,10625756972155318534153),(445,6641503481251972415516),(446,11953868503918762827785),(447,77076142254390306379587636),(448,11953940565911115702276),(451,8707800064226833440901),(454,604184865318429932429323190405),(459,589330793846625478553500041397),(460,1026932878649892996),(461,13503588686185123004494),(467,38387896237737305700835372),(470,122105418783585388640698400),(471,66527366406229),(472,12027664488512367419398),(473,59926940893229),(474,12027736550504854511622),(479,11602018592501205718415983938117358131144284274711),(481,118211795673238),(483,1040449725516660871),(484,963883583378350214),(485,74357424394980130358362311),(486,70126184003803232857030790),(488,243207025671061508),(489,9408884439714383716527),(490,140204444541154),(492,140754602811582),(496,100615448461398),(498,2474706541639984282934696663859250),(499,7748456756011550802067),(500,8523653165),(502,2150192940647671120549324127567876),(503,1040457422299799725),(507,1148518522240155798),(508,58035080944075843199729804),(510,1153061709118496958),(511,468427692459999249),(512,8560329705973458854023),(513,15053020595190753755202),(515,923326993851793540),(517,53330676531217),(518,932334193106534532),(520,572024230267854903),(521,986377388634980484),(522,8523472967),(523,68010121102126211715899494),(525,14295793821),(527,963850594338021462),(531,136903627808930),(532,1153047412447191216),(538,8523489359),(539,468430990793498671),(542,55314776489015142755049622),(544,69827176177711),(545,38387453479846891496267846),(546,127007083225174),(548,2150175606767148711559750597574688),(549,77078097654268431132581958),(550,77380624464302782478155950),(552,46733808017437),(560,8032106581893267862889342724923406),(564,7637857366808617689224),(573,495453140528185399),(576,69824827506767),(581,139650258681920),(587,77078097870478052188012694),(588,468414496642482183),(592,2150145887743171664255145149112326),(594,14295793812),(598,138005085593748),(600,8523595823),(608,14430027926),(611,118211393167510),(612,1148536116573946006),(614,127008962699471),(615,2150158270771006118239627001348102),(616,14757823148216879308818),(618,9150242665829321703544),(619,609136625549358389137397964882),(633,110621361538171436483928110),(636,572004986935435337),(641,38387896246746154290192452),(644,9408884439714115485872),(645,4990027413439234661082624713826367),(649,269902968640612919904559448092),(656,140752589553821),(659,140203236565190),(662,57179772624966),(663,932333093527847048),(664,136349911810133),(665,56825896815999337094086789),(666,136349576364152),(669,100066766479494),(672,1062977070777794724),(675,2576128482901506738140630264987654),(678,314470321507367581710836752428),(679,8523210791),(680,57177154953221),(681,7416401845837710262324),(683,1148536115432800413),(684,120409275211926),(685,17181712529),(686,59927746158624),(687,74357498236005667501949079),(688,140203236532407),(689,1098995421160415284),(690,140204243271867),(691,127008023134415),(694,1071984270166769830),(695,56631627194406),(696,14295670931),(699,544994935452770372),(700,495452590638293065),(714,1153058410180960457),(718,8560329707622524969126),(719,3837359656632313847816),(723,3837170492802037235748),(724,617050328453922884),(725,9408654724793481052317),(726,986376289391894672),(727,10134519862),(731,1639370194458083372),(736,130307430383788),(740,1648386740300070958),(741,1648378493358686254),(742,1648386740299874350),(749,3557179437),(750,9076838540037728886919),(751,76775349870719781553152165),(756,5172623572861232980824788564721734),(757,77682080885699778205286536),(759,4685941425714160476215),(760,262463238002862224959869075460),(761,468429890946179080),(765,959377233629339700),(775,67074571878445),(784,1130507972356915350),(788,810733699196157969),(805,262472305868950137102397882384),(806,113260906021007),(807,311994440469399473598249353220),(808,963883583378350223),(813,125908377247892),(817,74357940935341591244529842),(818,7933059317379904643124),(822,423386197419933718),(823,53881573171255),(824,17114456257),(825,936836693155217543),(828,140203236270270),(829,941361730507317316),(830,1121476580557750326),(833,140754603065534),(834,131401304367238),(837,218259904036963),(842,69827176308815),(845,1751936540138848260),(846,125907840344228),(847,1769950938648330244),(848,1787965337157812228),(849,9187541525778134745284),(850,1751958533056086060),(851,1823994134176776196),(852,571992890495377430),(853,1842008532686258180),(854,4362313745),(855,123709018054801),(856,572004986733994039),(857,134154714062995),(858,1182081069770091215976833608105109136569597956),(861,3252501),(863,3318037),(864,3350805),(866,140204511707319),(868,100617394061364),(869,3350807),(870,382835107867820037),(871,127008022741124),(872,139648111247486),(873,140203236565158),(876,32039670517597262464794668),(877,3318049),(878,3350817),(880,1148520720055378070),(881,97317852872742),(882,1040432131183337622),(883,986376289861664908),(884,17114800359),(885,3099300731501647380486),(886,1099008066954502340),(887,123151745204276),(888,136904633532470),(889,1769972931565568044),(890,3837386676580274069542),(891,1783483730447679532),(892,1121530463003615447),(893,1819512527466643500),(894,1842030525603495980),(895,32038895664264827462058000),(896,468427692459982865),(897,14499618272979467206722),(898,14794766178158820032578),(899,136904834859108),(901,136902083084342),(902,16710631476),(903,14905446623357811671084),(904,123158255108150),(906,127007486189734),(907,3252549),(908,3318085),(911,3252551),(912,1040457422434115731),(914,14942340130748496445506),(915,14647120165776485146642),(916,14610298737421724516418),(917,224307217989731),(918,572010483352526865),(919,468430991934496847),(920,117110270566547),(922,981901280825409620),(923,1013429776953016372),(924,47832917008403),(925,896273505350877192),(926,1117003218305491064),(927,1842001935952134150),(928,80273342496875),(929,1026900988382969956),(930,900800198816596040),(931,954843394345042004),(932,1099005318041018564),(934,9408961001457939103841),(935,77078097834465200235462856),(938,963850593599782998),(940,106114952658996),(941,819735405523927094),(944,1035908187637710950),(945,1008886589873487968),(946,810728206269186100),(948,968312956708642854),(949,1108012517295775942),(953,64684172641175488141123636),(954,9408879935014238273736),(961,88255422205023813929861124),(964,17114603727),(965,864791743903596608),(969,9408654726442077364369),(970,57181383196725),(977,16711901399),(978,55314776443978046768332845),(981,76773504971073047950270516),(983,544996034964398118),(985,9408870925062982385760),(986,1026919679208005684),(987,1148544913002537110),(988,4464566976134219612168),(989,127008694149255),(990,9408879921819226218658),(991,9003074084491283243141),(992,959366237304963204),(993,950370033166598281),(994,126459139006569),(996,60480052568119),(998,807168341448901064183173947460),(999,1148536115432882338),(1000,55529028624404),(1002,56631627382837),(1003,954863736451006548),(1004,9445881440825787334711),(1006,631424986976031819071848169606),(1007,463926292661215285),(1008,468430990793433110),(1012,125357748330601),(1020,1071980420265459854),(1024,14430150839),(1025,262463237560086321246666539012),(1033,32040260759357278010900486),(1036,6778445877),(1037,32038969428721474761555974),(1045,105557411676212),(1048,1040449722295435396),(1049,1044961022799421613),(1051,1117012568181407864),(1053,125909182521477),(1055,887309742778802308),(1057,1116993323036344440),(1058,86321663098964),(1059,1040435979809603719),(1060,144296838723723621971026709771024144056324),(1061,1769987775509184518),(1062,9445804950009323200717),(1063,1044961021927129268),(1065,1116972980930379896),(1066,1076487319165960318),(1067,8486403092793753395252),(1074,936844940499099784),(1082,614080526102013752174257012856),(1089,4095636594410358423596),(1095,544992184458731542),(1100,17114603677),(1104,57177826041861),(1108,1108012517094449353),(1110,302090316577803481804960055340),(1112,463922444504809545),(1113,8523595838),(1114,7896161325635206823986),(1115,13503588675189469765710),(1116,108313439240333),(1117,140202162667718),(1118,7416370328338242347144),(1119,463922444504735766),(1120,62871706577752443885592712),(1121,140754603065555),(1122,67624126308374),(1123,51682885394454),(1124,34088551882774),(1125,140202162667670),(1126,9150548947440507879476),(1127,6936791011218812985484),(1128,116558367064148),(1129,495453140528439366),(1130,14295908533),(1131,59380540940324),(1132,140754200355045),(1133,1153058410315186389),(1134,572013232198787134),(1135,6752283039184582787217),(1137,3837377677628094578708),(1138,1040449725517078678),(1139,572017632124526614),(1140,134154848739476),(1141,1098995421161300169),(1142,14430052487),(1143,572024229194113079),(1144,38085074311363111413989420),(1145,855770251199168654),(1146,81919253839900),(1147,3837386689776091471927),(1148,117111747322004),(1149,86321998774414),(1150,140752589496480),(1151,30240126828564),(1152,1116974629257904180),(1153,1143996227424780340),(1154,262470492037476332793191841836),(1155,1148541612990840974),(1156,17114603665),(1157,544996034964144183),(1158,3252503),(1159,1044947826982305928),(1160,9408884439714182652111),(1161,810736450055700532),(1162,572013781887410229),(1163,1153061708849963198),(1164,9408884439714115428528),(1165,69825498669118),(1167,17181712592),(1168,10134519894),(1169,6778429460),(1170,3691421716),(1171,905311496099233937),(1172,135254360367254),(1173,136903425425460),(1174,16710549556),(1175,136903425425462),(1176,571992890495352870),(1177,15101141185),(1178,1044947826982289544),(1179,15101198364),(1180,105007051849766),(1181,572010484829143110),(1182,8560329699926614810769),(1183,274854729019115366590001463342),(1184,140204444647656),(1185,7305658333200229924999),(1186,60150036978055297937506438),(1187,436900845800923153),(1188,589329584920792348176835461254),(1189,16711606324),(1190,1941626),(1191,468412296947892229),(1192,1099005318041018569),(1193,3691421732),(1194,14698586293),(1195,454892702778163205),(1196,572010484829167686),(1197,34088551882790),(1198,9003051565393433362596),(1199,76773873915004057493356686),(1200,1040449725718405270),(1201,75566866777478066511241399),(1202,468429890140897318),(1203,16510542037),(1204,571992890495377446),(1205,17114521747),(1206,7563957791726800871560),(1207,125351507066933),(1208,3557138452),(1209,123708951290016),(1210,9445804950009255952588),(1211,100067437764742),(1212,1148555905367113890),(1213,9445804950007846592688),(1214,454903698095915016),(1215,140752589553697),(1216,855786744276295830),(1217,9408650191501133414452),(1218,83017289097254),(1219,8412616116498780954676),(1220,77682486997835764396212388),(1221,8412616117598292582454),(1222,100067236438150),(1223,4058752127206357917734),(1224,140203236532443),(1225,851279847053607069),(1226,7084401004151520624668),(1227,574473998380395573308752715798),(1228,137453652033693),(1229,140202431127709),(1230,69825297104947),(1231,1148553160883396798),(1232,17114603721),(1233,468410097924710408),(1234,76774611343354311962173478),(1235,30240126844950),(1236,139648446742613),(1237,6778429490),(1238,8560320698775009263749),(1239,1148544912062988454),(1240,959370085461631123),(1241,572010484829044787),(1242,7674624745369370738828),(1243,125908376780933),(1244,7748434238013413949587),(1245,544992186539368455),(1246,1153061704621719714),(1247,1098996520874180756),(1248,633902376145346312359803142166),(1249,1153045213624401948),(1250,986391683225854100),(1251,1013420430366113928),(1252,631425288912419899384035377314),(1253,46732801359901),(1254,6936754982421794029713),(1255,468430989786751023),(1256,135254628819142),(1257,46732935602181),(1258,527423212010326693602688139292),(1259,314470321470415540720478142508),(1260,3837386689776091471910),(1261,140202833346705),(1262,1076417492458979366),(1263,140752589545632),(1264,9076870067985174544455),(1266,1099008066954502308),(1267,9408650171709118750772),(1268,846779545021554836),(1269,126457259958377),(1270,463918595878494230),(1271,9076843046387410083975),(1272,117112082825397),(1273,9445881488104787583031),(1274,140754603163879),(1275,9408744800082146787380),(1276,118211795779765),(1277,7859114702455671259283),(1278,1040457422433992870),(1279,136904230830134),(1280,4058752127208035786790),(1281,855780147206471825),(1282,8301827554674377588872),(1284,463926292795432998),(1285,468430992873914404),(1288,8523726910),(1289,463926292795433015),(1290,9445881518896952213666),(1291,490949537008222216),(1292,1153061707842945186),(1293,9261364533069014925476),(1294,69826370822199),(1295,4949435350481835827335046489514054),(1296,15101141137),(1297,86321596080263),(1298,4058752127208774099017),(1299,243207025469734916),(1300,1044949476249747591),(1301,118209647976595),(1304,2576128490155799620174094440783916),(1306,855771900198133895),(1307,544992183452041224),(1308,468430992672604215),(1309,468430992873930807),(1310,1098995421161103517),(1311,981897982156210240),(1312,47832447205383),(1314,1148524020469465248),(1315,53199119357155448965939336),(1316,107),(1317,564565040962561218607280554141),(1318,544991083470569508),(1319,1148555359906619582),(1320,1117010915222388856),(1321,69827176046639),(1323,90716688924680),(1325,69822948237350),(1327,31435797930627402845036550),(1328,6510092305),(1331,1026940575633997924),(1332,1783483732259881026),(1333,468430992672219143),(1335,1116972980796063751),(1337,3837377684772437008389),(1340,986392782737481878),(1342,968378385771675814),(1344,69825297129531),(1345,10773389486384832880644),(1347,549493036447842323),(1348,1148544913740849353),(1349,6715425576530815139861),(1350,572024229395554336),(1351,8188108845),(1352,69823350923296),(1353,3837359659931050491912),(1354,108312969494662),(1355,549493036313624597),(1357,311992929976338370547801489474),(1358,140204511649982),(1359,73753182904656193364852908),(1360,15089819494550180372486),(1361,69826370871355),(1362,69823350824992),(1363,932349587208978577),(1364,932341890627543180),(1366,89618654216292),(1367,3959857172),(1368,269902968788186869195566759980),(1370,468414497783316497),(1372,1819512527936503857),(1373,1031444175731146949),(1374,1819524075560116256),(1375,981902380337037398),(1376,51683154124822),(1377,3099179116718851145732),(1379,8486403092796035375156),(1380,35738087776288),(1381,1148553160883462334),(1382,1108003720128938134),(1384,28412966872730374338822148),(1385,69822679785519),(1386,56631627472951),(1387,15053020592441974685762),(1388,105011884048467),(1390,69825297129527),(1391,887266306096152584),(1392,1008923424519667808),(1393,2040033),(1394,122408425186410819356295234),(1395,572024777003687974),(1396,436900846203641888),(1397,34088820334630),(1398,56631627399223),(1400,8080520668986196787340),(1401,127008023060630),(1402,47832447107091),(1403,8560329705424642711685),(1404,7674750867053080666247),(1406,2474716443648698497529500680732678),(1407,8523726942),(1413,468430992672694351),(1416,7674638256168252850309),(1417,35737148063761),(1418,9408947490108965724358),(1419,572010484829003831),(1420,1076486768202145926),(1421,123157584019520),(1422,122406174444905658178486278),(1423,139654687866944),(1424,7600779218981177393286),(1425,56628540252182),(1426,17114603680),(1428,16510542034),(1429,1044961021390258340),(1431,8560320698775009042565),(1432,7010550965915685666961),(1434,463922444504735799),(1435,62870636653085369849487496),(1438,454903698095996936),(1439,752157769398411337),(1440,9445795942809799827632),(1444,56628540227606),(1445,135254360342663),(1448,14295834757),(1449,125908377215157),(1450,14430027959),(1451,8560329696078257004680),(1452,12818325552),(1454,53330676531229),(1455,140754602672303),(1457,15101075616),(1458,17181712585),(1459,117111478526085),(1460,905311496099233927),(1461,1112523262674894996),(1462,65894242622850078675615876),(1463,633902377916810261919564226722),(1464,9408884439714182586569),(1465,53332689821758),(1466,17114521813),(1467,122106193731488467680346156),(1468,1002762867102570803308039127044),(1469,720662262109577349),(1470,118211795894420),(1471,14315123789751604518916),(1472,549493036112338997),(1474,109963444289600),(1475,15101190304),(1476,123708951306400),(1477,9002970485202682642580),(1479,1843393),(1480,35737349365777),(1481,17114603728),(1482,46732935602205),(1483,1013423728363831446),(1486,1040457422434017446),(1487,69826371133527),(1488,15053020599039044452418),(1490,1148544913942175945),(1491,4685936918815998287894),(1492,1044949476249731217),(1493,495453140528062486),(1494,123155436830816),(1495,981897982155816976),(1496,29139474325533),(1499,127008291610825),(1500,110510986133649),(1501,140204444647625),(1502,4685936918815998222391),(1503,69823350890528),(1505,8560257636834548449415),(1506,136903627808925),(1507,1843408),(1508,7268562156127181676614),(1509,2576128491667288936085707345477676),(1510,1108012516356276359),(1511,4464566973385440542788),(1513,4362444832),(1514,2150187986168168849249794175631432),(1515,17181712541),(1516,16846086279),(1517,124808865546388),(1518,1843401),(1519,134154713989267),(1520,1463706163987136516),(1522,87970997764105),(1524,140752589529281),(1525,30240126803997),(1526,802216581217963559589350285382),(1527,1182081069604079713180101155827970467391127618),(1529,9261373541367915528358),(1530,3911007010341976702982),(1531,1044962121036144785),(1533,1008926177124515936),(1537,55528894382100),(1538,609138438975003871660595593416),(1540,3099179117818564100100),(1541,4990062091780815524022745003753480),(1542,959381083329708165),(1543,468414496642482193),(1544,69825498636350),(1545,702640713217089569),(1546,3557179397),(1547,69825297080375),(1548,66527634972710),(1550,9076870068535266394247),(1551,468400752075808773),(1552,262463237744594294381683556356),(1554,116561185243190),(1555,56629010030645),(1556,468430989786742792),(1557,2150158273491163044391432973639684),(1558,1108003719927685321),(1559,9076870067984168173734),(1560,15100805265),(1564,1843345),(1565,4685941425713019625527),(1567,127008023158934),(1570,884795),(1572,4685936917166730846270),(1573,14905541226988472623148),(1574,1044949476249747601),(1575,262474420603564631530274086916),(1576,14430126263),(1578,468430990793490487),(1580,140203236565127),(1582,3173137230899041058820),(1583,1761478),(1589,954843394345042017),(1590,7896071221203576725568),(1591,75264192600716634617552983)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19e23edc5010961 0x13bc47a48e1865e 0xb2c08c491d943e 0x1b1c3ae85cd1892) (w 0x1cbc22d87050e4a 0x29ac512825f123a 0x276430184870912 0x1f9c3fb88b1097a)) (q (w 0x133a08cc3a50fda 0x15f429685c511de 0x122424385ff074a 0x133e0ce87f088b7) (w 0x1b1e273805f0fd9 0x170c2e785790fe9 0xdc420e83de8af3 0x1c161cf8a92883b))) (q (q (w 0xa223aec3910949 0x18ac37c4289851e 0x247609384c48df3 0x1b1e57186c70fe1) (w 0x25161de80811289 0x1fb24f1c9410f55 0x260c3d54a0789ce 0x1f9457187f105c2)) (q (w 0x1b1c3f786490eb2 0x278a3d5c49b079e 0x139c3f8498385c2 0x1fb4506cae313c7) (w 0x165c4a047ab8f56 0x260c3f24a0f8c56 0x1b1c3f786490eb2 0x1fb43168ae30fe2)))) (q (q (q (w 0x1b1c3b94759941a 0x1fd449687ab0fd6 0x1d642cb85910fe6 0x1d6627f8ae88d8f) (w 0x26d23b9c63113c9 0x144c03c47ab811a 0x260e1e08b548a27 0x314441886110f7d)) (q (w 0x2ec3d685b9025a 0x1914096827f1306 0x1544f787648f7f 0x14a43c6837b05de) (w 0x30c43b640558fda 0x6742c580550d5a 0x1fec0058645024a 0x1efc3f786c90d8e))) (q (q (w 0x106c31440558fe2 0x52403e80390eda 0x11d428c46298212 0x4d23dfc4a50732) (w 0x1d940a3876d061a 0x1efc47a80f90d5a 0xb7c3f280170c52 0x1fdc24d8125033a)) (q (w 0x1fc402a85490fce 0x10d432541358ffa 0x1ee45e784e100e6 0xeec20c87eb130e) (w 0x9fc26080bb073a 0x1fb4466812d1306 0x1543f987b5026a 0x1ff432287e70fee))))) (q (q (q (q (w 0x281c02ac6c70ff6 0x10540668078826b 0x1fdc547888307ea 0x1f6c5cf86550fce) (w 0x1fec2c485011502 0x9244f243f58d8e 0x1fcc31880790b62 0x5c0c887eb07ea)) (q (w 0x1f94277878d11ea 0x126c02f87ef05be 0x1ff42a48055026a 0x161400b88cc80ab) (w 0x1a1a09ac6c70ff6 0x133c59242498c3e 0xdea267c7f107eb 0x1cc43b2812500fa))) (q (q (w 0xa0460746298f1a 0x7940ff86290eda 0x1fac09284ef092e 0x1fbc0158645026a) (w 0x161446685cf099e 0x1b2402a86c70ff6 0x1a3442680ba826b 0x258a24bc5cf1322)) (q (w 0x18c41f7823912f2 0x281c2c783d30a52 0x173c24b87f10492 0x19143d6858f16e2) (w 0x4d43f9852900aa 0x16ec121853e8493 0x7ec3ee844712f2 0x31642c585270eea)))) (q (q (q (w 0x1eb429486450da6 0x174466863100aa 0x1b1c16187fb0492 0x1542e781350fe6) (w 0x17430f88ca80bb 0x15432285cf0d0e 0x15419d805d0272 0x67439b851880ab)) (q (w 0x191c09289e304fe 0x15fc363849b119a 0x1543fa86c70ff6 0xf74039876c80bb) (w 0x67428c845508fe 0x1fec3f58ac710ae 0x1fb402f87ef0d8e 0x4d65ee805500ba))) (q (q (w 0x6441bd81010aa5 0x13c22d42438f1a 0x215c45f89d91276 0x1cc412187eb158e) (w 0x1fdc3f380550fea 0x1fbc28084ef0f1a 0x1fec02e87ed00be 0x1fbc2808aff0d8e)) (q (w 0x92602e87ed00be 0x49412481350fe1 0xdee4ea87ec826b 0x18c41fb8b3f0fe5) (w 0xfbe02a87f50c26 0x4641b6850f07ad 0x2b1c42b83ef0956 0x13bc47a837b0fd6)))))) (q (q (q (q (q (w 0x4d43fe80550fea 0x1743f6805f0fde 0x46609286c70ff6 0x1fc21f7c72f0805) (w 0x19042f441198232 0x1ff428683f488b7 0x46608c8135826a 0xfdc36281e513b9)) (q (w 0x27b408982490ffa 0x1543fa857d074a 0x1fbc24186270c3e 0x1743f68119091a) (w 0x1b1c3fd81350fe2 0x13bc089837a80ab 0x1fac3f784830972 0x1fb408c848d00aa))) (q (q (w 0x92609a87f100ba 0x92428089e70ff9 0x1fb408c848d0fde 0x15409a87f100ba) (w 0x278c3f640558d92 0x46618986a480bb 0x4d602a86c705d5 0x12c038835317c1)) (q (w 0xe7c38284ff17da 0x215c2e1890a8493 0xcbc3ba86830fea 0x1fec02a87e30ce2) (w 0xdee34787ef0d8e 0xdea1fac6710ee9 0x1fcc02f87fd079e 0x1fac06489f686f7)))) (q (q (q (w 0x3263fe837b0936 0x18f43de89170175 0xcbc338868f0f5a 0xdec4f987f486f7) (w 0x1a3c02a87e3065e 0x16c419c84aa86f7 0x126c277866911ea 0x183430f86530d1e)) (q (w 0xcbc48b82e50176 0xdfc347805d0ce2 0x1543f187f10fd6 0x15e450987f50c7a) (w 0x1fbc064837b0fd6 0x1543f1805d00be 0x15436382eb0ffa 0x24fc0f7856e8177))) (q (q (w 0x184c4dc40c99462 0x158c3c688f50486 0x12042fd848309de 0x126c3f387f70192) (w 0x13ac4598b9f0fb6 0x1f8c02f87ef0a02 0xfc3fa40c980aa 0x195424082930906)) (q (w 0x1aaa121c05f0fde 0x100c0f780b9033e 0x1f9c1218a31127e 0x22cc1a98b9f0fb6) (w 0x1fcc1c4850109d6 0x17c3f784dd0192 0x3263fb80550fc6 0x12f41df83e90491))))) (q (q (q (q (w 0x24fc27c839f08ae 0x13ac06487eb11ee 0x1f6c5cf84dd182e 0x2ec02f87ef0a02) (w 0x1fc43f187e70fee 0x126c02a86c70ff6 0x197c54e405580ba 0x186424184d680bf)) (q (w 0x1fbc05d803f0a02 0x1fd43f583890a52 0x15fc2c487b50cca 0x1fc402e80550aea) (w 0x17d201fc6c70ff6 0x1da461d40558b72 0x17618a81ef0afe 0x4d41a0891316c5))) (q (q (w 0x80a01fc03f0a1a 0x79c2d340bb889e 0x4d6171803e8193 0x67e34e86e30851) (w 0xc540f78ae70ce9 0x14a42c588328407 0xa7418c82f08487 0x98c52042498cba)) (q (w 0x14e0298ad084c7 0xbf2171c62d094d 0x5960c981651662 0xfa175c32b05f9) (w 0x12045ea42dd85ba 0x16ec22643398a02 0xcae1a783230656 0x71c45984eb1461)))) (q (q (q (w 0xdee5f98686869f 0x2a1a1bfc10b11f1 0x2c43c43bf8536 0x2c3cc4429910e) (w 0x16645a0444d8f36 0x2afc005873488af 0x12e611585c0892f 0x133e43f800b10e1)) (q (w 0x2860fc80a104e1 0x27a20fcc7090639 0x654143828d05fa 0x139c277879884e3) (w 0x35e27580d6850f 0x205a0fcc6f303f1 0x36c2e18689173e 0x23642c685291016))) (q (q (w 0xc7646c86931012 0x1a4c2f080db1015 0x14fc26bc58d0a52 0x14a42c688d90c56) (w 0x76c26b8a9e89f3 0x14a431584f903ba 0xc7436788d90b1a 0x10c403a431d8f62)) (q (w 0xc76170831c89af 0xada27cc3930029 0x161c10f42a5854a 0xfc54589228aa7) (w 0xc7440685950c5e 0x164434988db100e 0x187417245798c72 0x5b2172c3d50b9e))))))) (q (q (q (q (q (q (w 0x14842bc43d59326 0x27fc170869308f2 0x15e419a88048af3 0x203440382e7007e) (w 0x27fc34988db05c2 0x15e62c8831d0c72 0x20322cac80709ce 0x24b42ca831d0aa6)) (q (w 0xd1c18b8812863b 0x169e277878e8b2b 0x11cc03a45e981fa 0x188c2af45fb88ce) (w 0x20241dd84c1097e 0xc7440285910c72 0x1d41c188068abf 0xfc41ce83b912b2))) (q (q (w 0x16429d43f187e6 0x1d42e8871508a6 0xfac27388070706 0xbe440b85fb07e2) (w 0x15e418e88050abe 0x12443e140758b22 0xd9a1f5c7b10952 0x18b41f580350bd2)) (q (w 0x16c1f18959100e 0x16441f88075073a 0x157c17c88170f62 0xc7440285fb0af2) (w 0x1d62738806806b 0x169c247810505c5 0xd62bc803500ea 0x25dc4c684b90be9)))) (q (q (q (w 0xbe610385f085c7 0x33201ac2e10069 0xd218ec3a7073e 0x70c4c443e39032) (w 0xd414b88d9056a 0x86c2c685290c56 0xfa10dc3e3113a 0x86e10d83eb85ce)) (q (w 0x5245bd807706d1 0x12e627d8ac087e3 0x6fa29dc75d0029 0xa5c16782cd009e) (w 0xc545718822837f 0x1a0a2afc0350436 0xc3417245798bb2 0x157c34482e90abe))) (q (q (w 0xd5c01f42e585d2 0xd4172855f85ce 0x17a617488230b1b 0xbc2250c1ed0941) (w 0x10fc441893f09a6 0x176c10384a089a7 0x2f4569895b1806 0x207c0e682970586)) (q (w 0x1a4c37488db0436 0x20a417286390b22 0xba42f4858d006a 0xb94033882485cb) (w 0x1c3417485e90b1a 0x254c01f40678b1a 0x16e429f81c305ce 0x164401a862b0a52))))) (q (q (q (q (w 0xb941f1882485cb 0x26ac41242e58e1a 0x86c14b8c6f0a52 0x19c01a86e90e1a) (w 0xb8a173c8210b22 0xb8e1dc87151452 0xf041f1c7a3147d 0xb9431c8623097e)) (q (w 0x17441f144a185ce 0xb9417384a101b6 0x30ba06dc0670b22 0xba406d42e580b2) (w 0xb9e24784a681b7 0xd5a1f1c1990ce5 0x1d3410d44a1862a 0x19c01a830d062a))) (q (q (w 0x36c2af859101b6 0xcf40be4035806a 0x264c11a40678146 0x3ec0a680670b56) (w 0x59c04685aa81b7 0x545b640fb80ce 0x304122809a82cf 0x10fc118409b818a)) (q (w 0x5f622e84028183 0x9aa0b3c01b02cd 0x146a10dc5290022 0x65457842358342) (w 0x9ae1d98668848b 0xa5c5df8163056d 0x4661878118867b 0xf321d9c63b13a1)))) (q (q (q (w 0xa2458843cd8716 0xc06180803e88bb 0x23022afc10511f1 0x6e20d4c1a90522) (w 0xedc62f41b98c1a 0x1b9c18180988523 0xc0e2048195138a 0x213a204c18f0cd1)) (q (w 0x164c48c43898712 0x6c60d8803e8b1b 0xfa2c8c111007d 0x103c3a741038206) (w 0xaa6154803e8bd3 0xf52135c60704d5 0x183450d41118222 0x19a411e818e87ab))) (q (q (w 0xfa0c7c55d0696 0x75c01f423d860a 0x42e085803e83af 0xfa160c2c1007d) (w 0x43401f4305919e 0x3de07b803e821b 0xfa083c107007d 0x18cc01f455d8c6a)) (q (w 0xa9e153803e8bf7 0xfa17fc2ff007d 0x77401f41d983b2 0x77e15881de83bb) (w 0xfa15ec2bd007d 0x265401f461391aa 0x18be4c9803e8c53 0xfa319c9f1007d)))))) (q (q (q (q (q (w 0x28ac01f463593f2 0x19763e0803e8c73 0xfa332ca4b007d 0x2d4c01f45718ae2) (w 0x3fe07f803e8ce7 0xfa362c793007d 0xac41fc45ab8b56 0xc2e185803e87f3)) (q (w 0xfa1b0c2b106c1 0xac445a46c79066 0x1b8e4aa803e8d93 0xfa1cbc397007d) (w 0x90c01f437f86fe 0x36e06d803e8487 0xfa07dc0fb007d 0xac41c446e9947a))) (q (q (w 0xfe088803e8563 0x44643b803510e1 0x195433a80c11165 0x1b424f88028183) (w 0x16241ee83d700e2 0x220434b88fd10b6 0x105443581a11072 0x4d40e386d9086a)) (q (w 0x20e4440831b0632 0x13c4060886b1012 0x20e4440850d09c2 0x11d4290438990d6) (w 0x10d420a83dc8a43 0x1cac24e866e8e13 0x20640f686ab1842 0x249407680e50bb6)))) (q (q (q (w 0x4d414b895b184e 0x21ac40488391102 0x7bc192887e893b 0x198417d466f8f8e) (w 0x19bc1688295051a 0x13d4226830106b2 0x21ac40481a10f8e 0xc341c484290d22)) (q (w 0x1cac54b428d893a 0x7b40f786591542 0x176c40c82d11842 0xa5c49280ed01ca) (w 0x202441c8881051a 0xbf4142428d90d6 0x1a0c13786e10d0a 0x1a443e38047120e))) (q (q (w 0x394492426f8226 0xa164358809026a 0x9bc14289d318b9 0xa3416381350d92) (w 0xe24214849d061a 0x68443588391012 0x3b436682ba84df 0x8c6265823081db)) (q (w 0x151a137c2df04dd 0xbfc16042858632 0x19c317428d854e 0x1264353406781f6) (w 0x4244db40fb9842 0x2d745e98c4a858f 0x209a17dc1870e4a 0x229434b8183177e))))) (q (q (q (q (w 0x11e44d08b650a32 0xbf64008bb7101e 0x129c06a88ed0ec1 0x30b41db8c0d0c16) (w 0x123426384650ace 0x209c0d0851881ab 0x44c49442ff8d52 0x11c4400880f05fe)) (q (w 0x23ac30583830c66 0x268445242ff891a 0xbf420b42ff85fe 0x78c17f80d581aa) (w 0x2b3206ac0d50706 0xd9a17ec3bd15f2 0xbfe5a880f901ce 0x2d4407c80e7080d))) (q (q (w 0x1234475860b05fa 0x35447c84710706 0x2b3409e89c685fb 0x12345a582ff06ca) (w 0x35407380f916a2 0x128c4768364827b 0x3e4073813d0c16 0x4f606a848d16a2)) (q (w 0xe2c06a80e706c9 0x129c3058b4b094a 0x136206ac48d027a 0x35400f827f01b2) (w 0x129c305860d185a 0x35624682fd027a 0x36633689970979 0x15fc42c83a50de9)))) (q (q (q (w 0x28c4508413d83de 0xa60e2802885fb 0x285a17fc44d0f4d 0x166429e4383838a) (w 0x5221c4c3850b72 0x20221dbc07b0256 0x10942db43bd85c2 0x1122232c669082f)) (q (w 0x24541de447195ca 0xd443f8941110e 0xef224cc2e91042 0xef6442887d1032) (w 0x12620dfc315037d 0x22141de862b0b2e 0x256a1dec88507d6 0x27ea12fc25f04c2))) (q (q (w 0x1f40b744998552 0xa7c08d416f83ba 0x315449882d300a2 0x220c48681ef0afe) (w 0x105a24ec3150dee 0x8841038c45039a 0x128e40c887c882f 0x32c62e80510fb1)) (q (w 0x1a3c41c89250aa2 0x21fc2bf81ef134e 0x131e1de813511c2 0x208426382df1011) (w 0x19cc2cc82b0898f 0x124424781668563 0x245c2f0868682cf 0x136630b8aca891f)))))))) (q (q (q (q (q (q (q (w 0xf622b3c50111cd 0x195418e43d98d1a 0x7660ec82c08b6f 0x178636280871551) (w 0x2da12fc25f0ce9 0xf2c1d9466186da 0x10fc55143b38c76 0xc1a1e5cab105b2)) (q (w 0xeca12bca5304ae 0x2842183c035081e 0x312c37d83b38b8e 0x256c02788c8881f) (w 0x1d5c2e681b4809f 0xe743dc41b58e3a 0x19be1ce8c5e8cdb 0x10ce1ef84330f71))) (q (q (w 0x1c7c1da800701dd 0x2ca003ca690d76 0x41da40b18162 0x118c05887b9000e) (w 0x1c0c38f87330f9a 0x212003c4e114d2 0x1bea042c837006a 0xc3c16180bd01f6)) (q (w 0xe943ec40b18626 0x3be18d825e8167 0x1ca4325871717d9 0x1714283844281f7) (w 0x127c557425f886a 0x110e18a88dc876b 0x118e18d81c716ed 0x202c403800b1011)))) (q (q (q (w 0x5427c8b2a8ce7 0x1a4616e88088d0b 0x315235dc4c7110d 0x27f44f546c98afa) (w 0x39c3e946cd8fd2 0xd0e22283428deb 0x21943628b370b55 0x1d1c2c2802a888b)) (q (w 0x10d450f470d8e86 0xb8443b471d8a0e 0x1cae2808b348e3f 0x1cce40682b11009) (w 0x222239ac8190f3d 0x1d3640587379032 0xd0e25782f50685 0x224c3a7c5b100f1))) (q (q (w 0xe94445852713ca 0x73444481c3073a 0x1a3c3ec888a8ebb 0xa1441188930cf2) (w 0x83c4ad80b1061a 0x1a6c38980430416 0x18c43ae84bb022a 0x2f40e581cd1112)) (q (w 0x1624436888d0586 0x19e614b85db1482 0x173c3ba832512f5 0x224c2c5868f0a4e) (w 0x256c05882851046 0x10c445820b041e 0x1a6c3ae87131472 0x222430184890c62))))) (q (q (q (q (w 0x254c0e581cd0cf2 0xac4368a410bb6 0x223416180bd095e 0x16241e782970f96) (w 0x7a60e681e88417 0x1044192c43f1105 0x1c4e0168c088cf3 0x1d96464875d809e)) (q (w 0x8441f841b0fad 0x1de2010c11f0252 0x1da63bd87850016 0x861f0800b0041) (w 0x15de2d984210aed 0x1c720bbc09f02ed 0xd9c62f471d873e 0x1e361ce8c548edb))) (q (q (w 0x33a3c9c58b0de9 0x16da3d1c365171e 0x33654080cd074a 0xb7c3ad88190269) (w 0x16de3a18365019e 0x1e8e3d18c6b0ec5 0x1bd4556874f0ee5 0x1e8c54a852b01ce)) (q (w 0x2dea073c3650b6e 0x1a344ef43658346 0x4be09783e68b6f 0x1ba2087c10f0a75) (w 0x18fc2f443e78aba 0x6a623b81a88a77 0x11722f4c68d1379 0x168416c445d8026)))) (q (q (q (w 0x123e32f848e85b3 0x158a0f9c5c703e5 0x168c49f45638aba 0x1d3e2d08ab08dd3) (w 0x36a0b2c2eb02c9 0x96c12b40db803a 0x96e32a844084af 0x19a1f8c1a307e1)) (q (w 0x4c2f040678326 0x10ce2c184328883 0x1212fc3ab04bd 0x15f42a640058396) (w 0x10762c1841c8a9b 0x134a2f0c00d18b9 0xa7424e44d38b46 0xe0e1c180788f47))) (q (q (w 0x150c126c24d03bd 0x14f2315c62b0d46 0x207a126c543049a 0x14f6412881d0562) (w 0x2c52351ca090ea9 0x2b941cd47ad8c7a 0x1db43c9824c8f63 0x39c2a987430c62)) (q (w 0xc822a9c75506d6 0x6cc2a987450562 0x1d0c15887448367 0x1db22a9c5850b12) (w 0x6ce3aa81b3019e 0xadc4b881cb07d9 0xe9425480e10576 0x162c37a876106d2)))))) (q (q (q (q (q (w 0xac43188745049a 0xdac073874106b6 0x87a0d9c1b30aa6 0x6ce0d987430aa6) (w 0x17c21adc2671319 0xda425443ed80da 0x42c2ae8135019e 0x1d8a0d9c0e70366)) (q (w 0x1db424b84a989ce 0x33c2038413081a 0x101e0d98747026a 0x147a206c1b318d5) (w 0x1a5c2a089490bc6 0x2e742c584cd035e 0x6ec0de86f5019e 0x1d8c00587550eda))) (q (q (w 0xdac0738743081a 0x1d12067c1b30e8e 0x39c37a81e3067e 0x1d5420385850e8e) (w 0x6cc067852b0e1a 0x14ac38687550eda 0x1d1c25481b3019e 0x18ac19040cf8366)) (q (w 0x39c17083eb0eb6 0x39e067885306d6 0xd9c1b4863b1239 0x33c42980350dea) (w 0x1d0c2cd87450d46 0x1d840f780e70b2e 0x6be0678853006a 0x214c0d7894b0eb5)))) (q (q (q (w 0x206433e41af819e 0x6bc07385970e86 0x1512067c0cf10a6 0x181c15140e78c62) (w 0x28120d7c2b514be 0x157416041ab8356 0x18744c685728367 0x14ca0ddc9f50b9e)) (q (w 0x5c40a58173047a 0xba4413410d821a 0xfb44b24171806a 0xf320b9c58712fa) (w 0x5406741bd8022 0x150200ac01f0036 0x77a00dc5b9071e 0x1514217824b0076))) (q (q (w 0x23e44cd8bfa803f 0x47406741e3820a 0x161410f411d8246 0xc8624a812e8583) (w 0x293a035c06b0319 0x28e42e186051272 0x26fa1b3c1ef08f6 0x2ec0bf4369872a)) (q (w 0x177c0ef40bb8982 0xe142cc893486d7 0xfb61ca8634879b 0x41e0a48233020d) (w 0x33a203c4251795 0x5fc0a6814f014e 0x24c441140a782f6 0x7bc1f5829705d2))))) (q (q (q (q (w 0xd444582e11016 0x10345078892881b 0xb841f5880b0e6e 0x104e20b82dc881b) (w 0x2a3c07d8b9105e5 0x1d44209840f1572 0xe9416b852d0e4a 0x20f412f802b0caa)) (q (w 0x103e2f7880b111a 0xac444482c105b9 0x17bc405840f10ba 0x1034448802b10da) (w 0x2172209cb1b081f 0xac4353821700e2 0x2bd44448463050a 0x7bc40c80b9184e))) (q (q (w 0x208c09a84131016 0x20f4015886d081e 0x15fc2068891111a 0xb62142c40d1122) (w 0x1bb2207c52b0476 0x10f2209c631072a 0x21b427a879d0506 0xc443e5840f0826)) (q (w 0x19a421285b104b6 0x237409286e50caa 0x222c41e82df1046 0xa0c3d2440f850a) (w 0x1f2c27a82d90f3a 0x109412d88dd0622 0x208c09286550cd2 0x104e142883d05be)))) (q (q (q (w 0xabe24882af01bd 0x104c436863115c2 0x14ac294840f019e 0xc3442386450cd6) (w 0x208c09286e511ba 0xa14445883d05be 0x2f2c06681ae881f 0x16140e68a8f0056)) (q (w 0x33632a8669084a 0x103c14a85db05b1 0x96c21280cd1112 0x208c46e86690622) (w 0x223441e82dd05be 0xa1420688910caa 0xc6439c8afc819b 0x103e14b8655182e))) (q (q (w 0x2244066820b1015 0x21b4158885d081a 0x10f618a81468827 0x20f420981351046) (w 0x3344058285111a 0xa7412d86fc8827 0x183c28283e50806 0x4d4411831511de)) (q (w 0xa14295888d107a 0x1214240865509e2 0xf96066880b0826 0x2d45c0840f046d) (w 0x12041f281c701de 0x20f42958413090a 0x202c1428655111a 0x2f2c1cd40b5819a))))))) (q (q (q (q (q (q (w 0x1bf43af86550b66 0x2d4444888d00f2 0x20f432a80ef038e 0x8de066880b050a) (w 0x16144ab81d314e5 0x105430184bd045e 0x1bdc11b84810a0e 0x71c05a8889111a)) (q (w 0x20f432a80ef052e 0x103444880cd1016 0x1ce40278afc81df 0x3bc60b83190a0e) (w 0x1954446883d052e 0x1ba2077c0cd1016 0x10441128c450b66 0x96c44141c78caa))) (q (q (w 0xc5432a860f0822 0x23bc2828507038e 0x222407781351046 0xa14066880b016a) (w 0xd1205ac83d0caa 0xb74405831304ea 0x3be27a879c819b 0x71e085810310da)) (q (w 0x2fea0e9c31306ad 0x173c34e8b71133e 0x896445885d0a52 0x15fc2c481c31112) (w 0x86410985750b0a 0x15fc2c482248427 0x14fc2478aba844b 0x222a11bc6310a86)))) (q (q (q (w 0x8dc29185290aaa 0x2174039877d154e 0x894015886d0562 0x2d4449840d1122) (w 0x1a6c36e806a844b 0x94232874b0ea6 0xaec5d886010536 0x222411281c3056a)) (q (w 0x84c1a58183107a 0x224c4118345061a 0x1ae2068891016a 0x222a109c58512c9) (w 0xac442e8a010b16 0x1ac2ba802b10da 0x98409282131112 0x190413a834504ba))) (q (q (w 0x208c06681d31016 0x2d4449840d1122 0x2384449406b843a 0x74e03580cd816a) (w 0x103444887af1111 0x15f4500421d9116 0x103444882b110ba 0x21b210ec21d1116)) (q (w 0x2244445821d075e 0x2384130825d081a 0x87603580b51126 0x222c0f5895b0e21) (w 0x874035813503a6 0xc401788fe80d7 0x74e379831e8063 0x2224158820b10b9))))) (q (q (q (q (w 0x21b416f880b1032 0x222c09a857f0056 0x3362068891019a 0x82e2f285ed0cfd) (w 0x7945fd8621044d 0x1e7410c81251336 0x1ab403982810506 0xfda10ec5890c82)) (q (w 0x28c04f8625040a 0x2a9c0bf82370eea 0xac432081250332 0x208c257821d0efa) (w 0x217405a8893019a 0x6c20688910562 0x2d419d88928037 0x39c3308a9a8147))) (q (q (w 0x19a429185b1084a 0x44c265844b08b6 0x222c1d289ed1162 0x223441e801b0b16) (w 0x162405a88930c82 0x103444882b110ba 0x22845d88ac28037 0x109416c827b031e)) (q (w 0xad420482070536 0x28c00d81c30546 0x14ac158885d0b12 0x21b4448882300d6) (w 0x6e20680cd0466 0x21b420682c11121 0x28c00d88888147 0x2c2c1d58bec8037)))) (q (q (q (w 0x1c6442e888b13d6 0x1d4415887730e4a 0x70c44485b1084a 0x176c4d5866908ca) (w 0x17fc3018487056a 0x20f4436801b0c0e 0x6e2068891111a 0x28e0e282b31159)) (q (w 0x7ec11d89790065 0x254c103880b05b2 0x222c3e586670146 0x1447883448147) (w 0x102462281c50422 0x173c36984f10146 0x16142bf88891116 0x6c015848501ca))) (q (q (w 0x1ac05a8893111a 0x103444880cd1046 0x2fec133899e8037 0x31641c4898d1152) (w 0x173c36982dd0a52 0x222c42e85fb0c7a 0x16142bf85891112 0x103444880b51126)) (q (w 0x3cc00786bc8147 0x2bd42a88263001f 0xb740f2880b01cf 0x2d4449883d0da6) (w 0xac43682b110ba 0x1034448801b0146 0x1bbc0f780e6831f 0xac442e818f1116)))))) (q (q (q (q (q (w 0x28c015886d107a 0x39e00d840d1122 0x2b5457a85510c9d 0x26ec37781ef0f92) (w 0x224403580b5107a 0x222400d80a3081a 0x17cc1aa418f81ce 0x1a6c08b804b05a6)) (q (w 0x2bd407986b90d7e 0xc3426c89e08097 0x122408a87390976 0x12c0f281ed001e) (w 0xf6c42e400f8c7a 0x15cc2b5839d0b26 0x940f285390a46 0x960e78551005e))) (q (q (w 0x173c012800f0ddd 0x22240c7888b0c7a 0x6c051802b01ce 0x2d4449888d107a) (w 0x103444880cd1046 0x14e41b68632801f 0x2a3c1878c21039e 0x180c24482d1059e)) (q (w 0x20f430385ff0906 0x21b40668823111a 0x6e20688910056 0x18141aa81330d4d) (w 0x98c57a82d105a6 0x15cc547885d03ca 0x20f430e86530f5a 0x18f40668823111a)))) (q (q (q (w 0x12e05a88930b9e 0x30844d7813310b9 0x181414e81e5151e 0x1ce416782d3118a) (w 0xe740258a9d061a 0x223441e801b0976 0x1bbc05180b51126 0x1df4356879c8037)) (q (w 0x1c545dc81e30097 0x302a073c86d10ba 0x4cc1bb80710a46 0x39e2e7863d01ce) (w 0x1c43be8bb910b9 0x79452682170502 0x862073c1cf01ce 0x1ab4140828317ca))) (q (q (w 0x3ce42e8bb90efa 0x72405884610599 0xd5457540b1842a 0x272099c27b1572) (w 0x4cc10c80b100e6 0x1a9c089888d01e6 0x20f434f86b70d42 0x19640af82f0813b)) (q (w 0xd141408ab9031a 0x27416582c9068e 0x1a9c3af86d50b92 0x45c07386ab0d36) (w 0x222c00d8113022a 0x2d4449888d107a 0x33441181c700d6 0x103444880a30056))))) (q (q (q (q (w 0x212c3ab401b8dde 0x2bd407985cd175a 0x7bc50987c915aa 0x2d441e801b1376) (w 0x33441181c700d6 0x1bbc20688910146 0xe7c05b84b68037 0x63427b87290702)) (q (w 0x19a41a585ff0cae 0x1e0c10a80731506 0x1c6c36a86df0266 0x1aac34d86a70d42) (w 0x2174131888d107a 0xac43688890562 0x208c206889115ea 0x149c445409d819a))) (q (q (w 0x150a058c39d074a 0x14a42c581e514ae 0x253c04e40b78da6 0xdb405b888b03de) (w 0x2c4377855d07b6 0xac43682b110ba 0x222420688910146 0x2c605a88930036)) (q (w 0x3360f281ef0f65 0x21740588071013a 0x1bbc00d88890562 0x2244051802b10da) (w 0x6e05a8893081a 0x2abc0e6842505b1 0x6c15d8971054a 0xeca007c06b001e)))) (q (q (q (w 0x7d4136401b862e 0x275c33a88d315fe 0x14da035c6550a4a 0x222a04ec5b503a2) (w 0x28e449882311c2 0x21b2058c7cb0aad 0x2c43ce8b9516ea 0x263a058c711026a)) (q (w 0xa0451b40e783de 0x23b406740f380e6 0x162c426415f9076 0x63e12389c8831b) (w 0xf520e3c5cf0a12 0x7262df81db0726 0x746340865f0029 0x230c26441db87b2))) (q (q (w 0xb4c1ce85c30226 0x78e0f787d901ce 0x13220f6c46b0029 0x18f40dd857300c2) (w 0x27d430e85cf1186 0x11d42de85f680c3 0x18603083c1002a 0x740098019019d)) (q (w 0x66636881e8027 0x202200ec00f10f5 0x12fa0ddc8070056 0x1a0c30f8bd91632) (w 0x52108c63f0d02 0x29e400a421d92da 0x1a340ed413b8276 0x197c249899883b7))))))))) (q (q (q (q (q (q (q (q (w 0x8942db8014844b 0x89634681970a42 0x12fa11bc5c3149d 0x13d43c7426d8c3e) (w 0x2abc16c82a48507 0x15645538014850b 0x13d417f42a58332 0x52164c6490567)) (q (w 0x71c48882f188ea 0x264434689f50c3a 0x1d9408c86b885ff 0x1a0218fc02d01e2) (w 0xc34089839d0446 0x18fc6138b230fb2 0x187c1ce83668447 0xd5e31f84c30982))) (q (q (w 0x56c40143678226 0x2eac186823682b7 0x22ea11bc1ef05a6 0x223c11b839d0c3e) (w 0x7621c9c3570226 0x198a0ecc5fb047a 0xd9c11b423d854e 0xe7413642378afe)) (q (w 0x15fc31f87d9046e 0x9b62bf8392846f 0xa5c5208ac31249 0xd9e0a88066854f) (w 0xb4c168829d03a5 0xe7e60f82188727 0xeae4688a35019d 0x1a1c0e085d701d1)))) (q (q (q (w 0x314431f861f0c4e 0x21745d2888881d3 0x16242c2888b0383 0x72406743af8afe) (w 0x31642c583d312f2 0x7944b241c9953a 0x2a740e486211112 0x5ec09d814d01d2)) (q (w 0x4c1a5818302fe 0x4e427a879d061a 0x217209dc4e71016 0x15fc2c4888b0f6e) (w 0x139c40581390276 0x5209cc4e7003a 0x139c377413b8712 0x209a09cc1390393))) (q (q (w 0x4d43ff43b385be 0xf5609a882487a7 0x15fc01580b110f5 0x139c41188e11116) (w 0x4645bf41398272 0xa7c06582d087cb 0x170c145888a8807 0x194c2fe8687153a)) (q (w 0x19a427882d88517 0x4643a584648813 0xde4219440d911a 0x1364544885d06e6) (w 0x13d456a888b0b9e 0xb0c05e834b0db2 0x46436a8313061e 0x18fc145840d111a))))) (q (q (q (q (w 0x21ec09c830d09ce 0x139c43d83af09ce 0x8521bcc4e7001e 0x19a44448241019a) (w 0x21ec31f828b151e 0x2e9400e40cd8056 0x222c120c85d1112 0xebe2bf85890b0a)) (q (w 0x2c441180cd06f1 0x139c1d7802b10f6 0xd2a066c30d0272 0x5409cc47512fe) (w 0x1a3431f86810cbe 0x334186834b87b2 0xc3409c81da86f3 0x202432080cd0d1a))) (q (q (w 0x4e6066800b06f2 0xff42c68593031d 0x63e23c868d0b9e 0xde600a8475123d) (w 0xf641fec6810cbe 0x131c186868d0c7e 0x33409c840d8016 0x212449283e48273)) (q (w 0x8540268605004e 0x7bc3ec85550f92 0x170c2e784cf146e 0xc341a588810d06) (w 0x9e16180bd0d1a 0x2c263863f07f9 0x9c026c3d90d1a 0xc34066800b0272)))) (q (q (q (w 0x187432f813a804f 0x1a043e289eb0c1a 0x1a34009863f05fe 0x216a09cc57507b2) (w 0x162409c84cf031e 0x285209cc0130afe 0x17a209dc68d0c7e 0x2c09c80270476)) (q (w 0x63e009830d019a 0x8540e285ab0591 0x34450c84cf03de 0x8ec09d818f0ce6) (w 0x2c3468139004e 0x4c18680cd0a1a 0x33603e80ce804f 0x208a068c0270689))) (q (q (w 0x63e068813b89ce 0x63e0c784e70161 0x208a10ac077019d 0xcec3ff434b8162) (w 0xff6335832707cb 0xd6e3698c5906b5 0x131a207c32f104d 0xac013818f068a)) (q (w 0x104e14b85da831f 0x1e42225c63f03b5 0x2fa4346844b0a42 0x112e346844b09ea) (w 0x63c01580d1098e 0xc9c06883e508b7 0x146a1f2c45b0cd6 0x230c31f84c30282)))))) (q (q (q (q (q (w 0x103c0a0c5cf0d1a 0x9c1f281e3009a 0x1a3401580d1098e 0xd6c406404d831e) (w 0xcbc33881d081a3 0x74627383ae831f 0xcec40743af809a 0x13400581390afe)) (q (w 0x11e45b743e5875e 0x173c17f80d110b6 0x16242ba801307ca 0x2c09c868d0b0a) (w 0x57a068c3af009a 0xd2420743e592d6 0x9c4f588fd0306 0x2c09c868d0afe))) (q (q (w 0x21f2013c3af009a 0xb0c01382ff06b6 0xebc005813901a2 0x4c02685750b0a) (w 0x136273880a804f 0x11f409689451899 0x3a40bf40d18b32 0xf6a074c12d0346)) (q (w 0x10943a7820f0742 0x9ec62283b5040e 0xafa09cc4e1001a 0x1bdc204815b0bfa) (w 0x3413d82750272 0x13c4142413981da 0x4e4068885c82b7 0x139c445877d0f3a)))) (q (q (q (w 0x134140852b09ea 0x7240138a490026 0x134273834a809b 0x34624f82ba809b) (w 0xb74444823f039a 0x13602684e71016 0xac02684e710f5 0x15fc273888a809b)) (q (w 0xa2c204404d809a 0x9ec31f830d061e 0xa7436c41c99046 0x39c62a82cd0876) (w 0x223416180bd0392 0x208c13d89cf03de 0x2b54270872481cf 0x208c09980e709e2))) (q (q (w 0x222c43d80b103de 0x9c01584e7111a 0x74402682c3017a 0x83c03682f8809b) (w 0x56c072849f07b6 0xb740e0839d01da 0x223441e852b0a4e 0x19ac051827b04ea)) (q (w 0x3443ca40e58a92 0x222416e80d1839a 0x21ec026802701ca 0x802072c02b09ce) (w 0x2c44a988190392 0x19ac051802704ea 0xac43d804d0a92 0x2c627380e51016))))) (q (q (q (q (w 0xe5c2dc805f0029 0x17e2e784cd06b6 0x83c09984330e49 0xb42073c3730412) (w 0x83403684030bc2 0x181401280070866 0xdcc073853911c6 0x223441e802b0a92)) (q (w 0x1e27a84e109e2 0x962c9847d1279 0x173c31e800710ba 0x28c01382810efa) (w 0x222440585490cd6 0x21ec07280b100be 0x1e273804d0056 0x16242c284e70481))) (q (q (w 0x182003c04d000e 0x8ac34685cf1322 0x1c1128796809b 0x4e411287a080bf) (w 0x13d4003802700be 0x1862dd845680bf 0x1c52489a100bd 0x28e484876e80bf)) (q (w 0xa0402f80b185ba 0x2c202fc007004e 0x1c013828101a2 0x1584051405f80be) (w 0x17c00380270502 0x225403085e880bf 0x161417f880f10c2 0x17c2ba857f0b12)))) (q (q (q (w 0x1a3401382730026 0x8dc3c0405f800e 0x9c140868d1212 0x1472051c00700be) (w 0x5423a84f50662 0x25e413385730782 0x27d402686830c3a 0x4c05185cf1322)) (q (w 0x9c140868d04e6 0x17c16180070c7e 0x17e346851c809b 0xa0432489db0ed1) (w 0x6b40268007004e 0x9c14086490ed2 0x112a026c04d000e 0x2c02684c707fa))) (q (q (w 0x103c10840a3800e 0x134263868d046e 0x28c1e780070016 0x218420681e28163) (w 0x2c02684c70d1a 0x2c605880a3000e 0x9b447e81a1104d 0x131c34680a30162)) (q (w 0x28e003800b009a 0x2c0268141098d 0x1843e740b1800e 0x15fc3e289eb104e) (w 0x13426380b10146 0x9cc003800b0d1a 0x1de2003c013004e 0x1c1438a6101d2))))))) (q (q (q (q (q (q (w 0x1c403886d0676 0x9c0938356804f 0x31a013c00710e2 0xa2404f814d019a) (w 0x237c0bd809708ee 0x49415286e102fe 0x29843bc804d8326 0x1c43682870026)) (q (w 0x18600388070676 0x2492051c1250549 0x2c64a98413063e 0x1de4140806f146d) (w 0x23440bd814d0756 0xeb2011c0230322 0x11f459b406f8266 0x6443bc82730102))) (q (q (w 0x52c09e840b0692 0x1bc3538023061a 0x20d4439801317a6 0x1c05c81ef15ea) (w 0x110403e821c8047 0x5d403b8a4680df 0x1bc1d580cf0296 0x36c081806706ce)) (q (w 0x60c0c487790d8a 0xa1c0ae80b10046 0x7bc57a88730026 0x21ac436806110e2) (w 0x6ba011c007004e 0x194c2324027839a 0xc3408c8a9d0e96 0x254c20981cd0402)))) (q (q (q (w 0x184011800710e6 0x18651180ce8047 0xd9c36280db00de 0x1de40c881030026) (w 0x21b4011828714c2 0x24243bc4023800e 0x14843cc86ad00cf 0x1904346833b03b6)) (q (w 0x1c40380070046 0x1a3433787d88163 0x216205cc0b10046 0x2e443583a51342) (w 0x8c34680070fb2 0x2b403340b18162 0x173c3468683061a 0x8c00380b110e2))) (q (q (w 0x4c19d804c8047 0x29843bc8287009b 0x11cc02a4067800e 0x2634132899f002a) (w 0x18f42ba806706b6 0xee462c86d30b9e 0x21642c2886f0a4e 0x8c2bf88710b12)) (q (w 0x63400a4055800e 0x19e2e7868d1322 0xee4033805510d9 0x21c442c886f0a4e) (w 0x8c2bf85890b0a 0xb7c40f4023800e 0x77a02ac0070046 0x88c09a40ad870e))))) (q (q (q (q (w 0x8c40f857f0d1e 0xb5411c40b1800e 0x185c4a981590386 0x245c5af817b0c16) (w 0x1664338819b002a 0xc344378113033e 0x4d461388191646 0x8c40f868f0026)) (q (w 0x21640f7857f000e 0x201c058886b0166 0x1a3c438857f00aa 0x1560038023103e) (w 0x1c01188e1103d 0x1c645f6400780aa 0x1565ba80068047 0x2c6110874f1889))) (q (q (w 0x1c6a059c63106d1 0x42406740b98d82 0x36e0d1896c819b 0x1dc2072c46f0029) (w 0x8ec0ef40e785be 0x3b616f879081d3 0x119208cc3410465 0xc5c37e87531246)) (q (w 0x139c439805510f2 0x2dcc4ce413392e2 0xadc30082990266 0x4ce02a84e710f2) (w 0x4e62ed89ab05b1 0xa42a8817305b1 0xa5414d8a7d03ca 0x19a418683110272)))) (q (q (q (w 0x2dcc459413d8caa 0x4cc275825b027a 0x21e442c8873001a 0x207a099c05509ce) (w 0xe04281413d984a 0x1d440e5874f0e32 0x311420b82071356 0x13ac32a82210532)) (q (w 0x4cc09e414189ba 0x2df2099c4e7100e 0x259a09ec48d020a 0x4f43d341598c86) (w 0x15ec10f415b90ee 0x636507886e82eb 0x1e82056c32d0159 0x4143cf4193820a))) (q (q (w 0x6be0098426833f 0x21e40c6c8190319 0x44438f8075122a 0x139c277815b035e) (w 0xe14056869c8223 0x6be08080ce815b 0xc1a0e0c1a3124d 0x2f5a0e4c69316ca)) (q (w 0x283c3a641d18d26 0x202c0f789691126 0x44401a888b05c2 0x109c43641d183a2) (w 0x7241bc41db8026 0x76e0ed81e10d26 0x5423a84f51385 0x3bc0f086930392)))))) (q (q (q (q (q (w 0x72608881d103b6 0x124c13f86151331 0x14644b982f103a3 0x22440d38c5f024e) (w 0x1e120edc1c90222 0x60c0c2851908fe 0x22444008815177e 0x1e9c27a88770222)) (q (w 0x14ea0c1c1c903b6 0x11e423a80151322 0x60c4578b930f12 0x44608881c91122) (w 0x21c20c1c13b103d 0x139c43c418589ce 0x16e423b808e8393 0x26c40b28168811f))) (q (q (w 0x4c0ca80fd029a 0x139c277815a81fb 0x2e3c416415b9122 0x1e420adc15b0222) (w 0x444411816589de 0x60a0b4c15b05d2 0x56c1748169178a 0x206438541698222)) (q (w 0x5a417486f9104a 0x20da088c11102b6 0x9fc00a415b9552 0x60e009823882d3) (w 0x25e20cac0130645 0x4c31741db8026 0x786009883e83bf 0x20c20f1c0130f79)))) (q (q (q (w 0x4c36242018026 0x836009824e8413 0xbb2019c0130065 0x4c155420f8026) (w 0x87600988de8423 0xca2110c0131715 0x4c36742238026 0x52e009814a844b)) (q (w 0x8b2115c0130f85 0x4c4e4422d8026 0x8e60098288846f 0x9c211fc0130655) (w 0x4c1f842418026 0x99600982ea849f 0x197201fc013007d 0x4c010426d8026))) (q (q (w 0x9c600984448043 0x71a053c013014d 0x4c08641c78026 0x2ce08480b28027) (w 0x226a086c3c118bd 0x1fc1b542739032 0xa1e2cc83cd0d3a 0x309c144c30d0175)) (q (w 0x130c24a824e8517 0xa9609380ba8533 0x95e0f582570431 0x2412019c1db0065) (w 0x128440742ab8846 0xb460a78182857f 0x10ba16ac60d0959 0xb4204bc0970b7e))))) (q (q (q (q (w 0x210c429817b0142 0x11bc05287ab1622 0x113c32840a18ba2 0x29404d42d182fe) (w 0xbae15882728137 0x228c16f8b231029 0xbe61a689cc85db 0x140417fc8e1115d)) (q (w 0x10ec2ed8882860f 0xc6c18c8567097a 0x276218fc2971166 0xc1c17643238b02) (w 0xbfa194c111110a 0xbb440a8549063e 0xca4088888505be 0x2cd445142ed905a))) (q (q (w 0x12cc1b1860885ff 0x206432a829707ba 0xc7e22f84dd00e6 0x19dc18d86e9173d) (w 0x221428088510862 0x86a194c6550222 0x86e318839516d6 0x86c12683031575)) (q (w 0x226c19485290c62 0x13ac18f85750b0e 0x1e9c08284dd015e 0x228c273887709de) (w 0x219c4578501166a 0x44444282df102a 0x27c0a888f2815f 0x86c12680cf1576)))) (q (q (q (w 0x18c408281130652 0x44445784e710ee 0x228c2c58529102a 0x93617c81948437) (w 0x93440a821b04e5 0x13bc3d3810501fa 0x66c08984dd09d6 0x2bc3c284e710ee)) (q (w 0x205443388af0e56 0x2be088888505be 0x228c2e1858108f5 0x1a3c18384b50d06) (w 0x86e0888885065e 0xbfc08883f504e5 0xb7c40a80af0436 0xbb4088888510ce))) (q (q (w 0xbac43b40af905a 0x2bc16f881509ce 0x1415a40af905a 0x1614b8115182e) (w 0x69408282411489 0x22bc58b80ae834b 0x33210dc111110a 0x1d6417d40cd81f2)) (q (w 0x9360c384ed09be 0x9320ffc1ff1285 0x219c45788a710a2 0x9360578111110a) (w 0xe741688ad9096d 0xbae03e84d484e7 0x2864b680a1106d 0xc34050828f07f1)))))))) (q (q (q (q (q (q (w 0x33c04386e71166 0x41439882eb03fe 0x49413987850f4e 0x251c150821b102a) (w 0xd04280824d10ce 0x44444288af015e 0x7fe27388768143 0xfe4147896d02b5)) (q (w 0x7fa0adc1050dce 0xcdc50140a18142 0x2bc1a0815a84e7 0x27c0a788f282b7) (w 0x234429820f0306 0xbac139815b010e 0xe944ac88770e62 0xa8409280a11146))) (q (q (w 0x22bc28089470f0a 0x2214433821b102a 0x9343d380af0222 0x42453785948143) (w 0x1e145dc80e101f2 0x21dc158889b14c2 0x229c428818709ea 0x49405780a1115e)) (q (w 0x52207cc21b102a 0x21dc39881050e7a 0x1e9c2738191024a 0x28410d881501f2) (w 0x24604880c68143 0x1e1207cc119015d 0x2bc0508a61009a 0x28607c84ef0f4e)))) (q (q (q (w 0x29a057c4ef0f4d 0x2c9204ac095012e 0x5441064097833a 0x2845c78890814f) (w 0x20da084c23301f3 0x160461440a7814e 0x3e4356882c82b7 0x224461c87850f4e)) (q (w 0x24243c240f98142 0xe3c5c380a6830f 0x41459e889b024a 0x219c03981a70836) (w 0x3e416f882d0502 0x29e08480a11122 0x11d42dc8adf0129 0xe940d38559106e))) (q (q (w 0x44444288670b02 0x42409280a11122 0x1cc0d38b9701f2 0xcfc5ac81251136) (w 0x3e416f882d0502 0x21dc05088910212 0x228c4338581014e 0x23414781aa812b)) (q (w 0x494177821d05d6 0x1e14053c10901f2 0x2560508891012a 0x224407c81a7170d) (w 0x19342ce41ab8142 0xd14186817f0ca2 0x2cf444d858b0356 0xa044338073012a))))) (q (q (q (q (w 0x4440d38785024a 0x224407c82df105a 0x224405381090142 0x11e449b40958142) (w 0x2840208890814f 0x209204ac0f9012a 0xac444a40a185d2 0x21a4158889c81f3)) (q (w 0x6ae12d881a8213 0xf642ea82470665 0x86e1708816841b 0xba41708b350ffd) (w 0x25458f850102e2 0xef2119c111077a 0x289a123c111174e 0x7c4191424d982a))) (q (q (w 0x140449d8489049a 0x4441de83a5177a 0xafa123c9b3048e 0x254119803505c2) (w 0x9341d28246849b 0x91e08883bd0466 0x104c5fa8b1d06a9 0x9360f7895b0626)) (q (w 0x1baa139c50f17dd 0x45408b824d849a 0x3415fc2971692 0x25401a88a51156) (w 0x8cc1238111077a 0x86e04a82470436 0x8ce08a81170dd5 0x283c3ff8a130141)))) (q (q (q (w 0xef40b882e905c2 0x28604a821b0222 0x1c1a0b8cbdf019d 0xb8446d880f1032) (w 0x18dc344803510e2 0xafa123c0950436 0xef4006880d112e 0x91c50782e10222)) (q (w 0x86e10d80950142 0x91c10d8581043d 0x21cc006824c8437 0x2845a48117022a) (w 0x86c4978247052e 0x28608883bd012a 0x25417488190a79 0xd425088a4822f))) (q (q (w 0x2064084421b812a 0x45e08b821b122a 0x1cca10dc0350de1 0x45c10d817505c2) (w 0x201208bc0a1012a 0x2eec42f82e11032 0x2543168117141e 0x7bc4d240a18142)) (q (w 0x25401a8871125e 0x28440f892f031a 0x252050c09505d2 0x28404ac01d15c6) (w 0x44404a84e70222 0x2861d289c0812b 0x7e445983251421 0x45e034866c8223)))))) (q (q (q (q (q (w 0x5d6452805510fd 0x1c43c84e71125 0x15440b418d812a 0x13f417e421b9012) (w 0x13ac546839b0b96 0xfec45b42478caa 0x862126c72709a2 0xafe32a8a530a9e)) (q (w 0xb862d18b9f1119 0xba641780551041 0xbae43d80551125 0x1ec20f6c47503d9) (w 0x167c1ef841506e2 0xc72176c45f0caa 0x195416c8bcb0b06 0x81c3ae82ce85f3))) (q (q (w 0x1c4a17dc2970632 0x24944a9804f037e 0x6fe18a86a9067a 0xbf204ec5250139) (w 0xe94296825f0a9a 0xbf604a857d05ae 0xe9445f852d04e5 0xbfe04a857d0056)) (q (w 0x9ae32a826b1275 0x1b435c82bf0d49 0xa6c0178ac301e2 0x81c15a82bb0f2a) (w 0xafe04a8589039a 0x91c0c5807305d9 0x1bcc37d86d70eae 0x81c277800d15a6)))) (q (q (q (w 0xbb604a8589039a 0x254529854f0425 0x16240a042138caa 0x1cc0c54141812a) (w 0x220c37987050dae 0x14045cf81410892 0xac00687db09de 0xf5a183c0950b12)) (q (w 0x1d3c1b68415086a 0x16c421284e50dda 0x109417c431d80f2 0x51c03c825b0622) (w 0x15e4106835a863f 0x1a343ba858b08d6 0x1f6c0a086fa841b 0xc8e04a85890056))) (q (q (w 0x2c403982571209 0x2542c4852d01f6 0x734103806a84af 0x14b4392832304ae) (w 0x162401582d704be 0xfba035c3a5012a 0x2540158bed036e 0x95e37e871b074a)) (q (w 0x2542c4800d09d6 0x1c4c0f889d88647 0x81c27584ef04e6 0x1624015800d155e) (w 0x28020f8c3a5012a 0x1cbc01140098012 0x6dc20b874f0ea2 0x16240158c450a5a))))) (q (q (q (q (w 0x3ea011c3a5012a 0x2741c1826b00e6 0xb5c12f852d00d6 0xe9404a85890056) (w 0x9d421b834480d7 0x8c2968256813b 0x8e1d280950b12 0x28244d58377189d)) (q (w 0x21f2011c0230faa 0x136207dc89d00aa 0x29f20dbcb710bb2 0x139c42c4257841e) (w 0x216c02a886884e7 0x1ea402a879a864b 0xcae00388788653 0x6de0db899b0029))) (q (q (w 0x52196c4eb1741 0x2e2416a81671332 0x20820cbc19711f2 0x246c155426f84de) (w 0x7e414987d511ae 0x84c1f482070222 0xa12088c655039a 0x65c3cf41f992e2)) (q (w 0x7a421280268427 0x5e2013c0950b0a 0x342098c14d0262 0x27d2068c0950b0a) (w 0x10d45e74179838e 0x11ac0bc41c7882a 0xada033c68d00ce 0x14a0bcc2b50e26)))) (q (q (w 0xa5c15b82b5005a 0x49c1488168805b 0x10c05c80f080a7 0x606580010092) (w 0x141c2828beb05e5 0x22cc1a385a1084a 0x10e18a800d00f2 0x2004024c1810129)) (q (w 0xedc190822c8173 0x4b416181910202 0x3c609f87788197 0x145439284590ecd) (w 0x2b9407884e909b6 0x2ee40658c13157a 0x1064524812d001a 0x78c64700a6))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2109618212177766551954836844355591),(2,314468809981086106762611114007),(3,17114497145),(4,633902376145346312359803166758),(5,123703179010133),(6,67),(7,15033172055),(9,9408699751442496397364),(10,14631420108),(11,1040448625401323585),(12,7896161332229927927872),(13,69825901109295),(14,15034138720),(15,604186074244249550909808869429),(16,8301859074923094286364),(17,262474421378417962865563910188),(18,127008023060625),(19,454911396757962805),(20,572014330837835814),(21,66527433515093),(22,3468379745208156725276),(24,37936842579973),(25,1148548759145529516),(26,2040039),(30,139649050722388),(31,7859096689706898915380),(32,15101141149),(33,38386936939485979962957877),(36,12886392885),(37,1008892088102420545),(38,140200014749841),(39,34088551882759),(41,135254360293577),(42,17114521721),(43,110511053152272),(46,7932671975375149473847),(47,140202833739936),(48,707146515156705412),(49,292764215503224849),(50,74357719601440902302056625),(51,1148545463832322273),(53,38387305946426697996320821),(55,631415312986687513696110944308),(58,116560447152182),(60,1040492),(66,981897982155620454),(71,1031437027764314257),(72,62871706577759590912499848),(74,983093),(75,2089185),(77,515045625780875495203341926532),(78,468430990793515055),(80,633902376145346312359803166742),(81,918838789870428305),(83,15101141020),(86,71335072902910316207382581),(87,136349911810145),(88,3689754181594427965499),(89,125908511531141),(90,123153825923159),(91,77078024051998001306861576),(92,118211795746869),(93,8486470657790193172630),(94,1491011),(95,7637744768020833730696),(96,314468810054886610900305330238),(97,7674764365205163180177),(100,468404601172123684),(101,968384433085456532),(102,14295408774),(103,9798992004),(104,6778691637),(106,123709488275657),(107,38387490413872932180148268),(108,70126220505419381507285014),(109,923334691171475592),(110,74357940935338842264133787),(114,119860794851473),(115,100614978142224),(116,90718568095789),(118,100615783448604),(119,123155772080213),(120,532378297377568451288315469889),(121,4464575976735867592721),(123,10000425012),(124,1035945025773289572),(125,1026889992394014806),(126,7859182256450081808529),(127,959351393092788276),(128,905311496569012357),(129,10537312308),(131,74960485185574416478699653),(132,1144031411797000264),(133,14295408692),(134,15503909071),(135,981901830580838533),(136,314468810239385565838870757429),(139,7342421201012583473225),(140,136351656190005),(142,1237124),(151,945856537599049875),(152,7932820613957015437446),(153,532378297340395715772729966645),(154,1581108),(155,127008023134343),(156,4021732513529756794926),(157,123158187909184),(158,14430150813),(160,38386973819457281253138485),(162,1013427024684040328),(163,4685950432362250117182),(165,17114325164),(169,8080498149338322731155),(172,15503909077),(173,463910897484955656),(175,1031448024156020882),(178,105563586043968),(179,117112150016204),(183,8449568138800999211060),(184,1098995416999968900),(185,17614319648279299544715391237986861060),(186,1035897191648772182),(187,7010483408622471749767),(188,3099291722653125238790),(190,1010191111911868859714204352529),(193,12483674284),(194,126458065109089),(195,1148554259521798160),(198,123159530422325),(199,1153061708849840321),(201,1035945022283628572),(202,12953575596),(203,1013427027636887700),(207,1026937823028871196),(210,1148535015921385629),(212,923344037020311688),(213,314468808947969358342958252038),(215,7416311779893349335174),(216,14430150708),(217,7859159749997756579892),(218,7951016556957226502676187510800430),(219,631419546256436729628805546141),(220,138003005079700),(221,7896161326732369788982),(222,70126184003809830262341765),(223,572004436038574133),(224,905309846831792273),(227,4686017985807777341508),(228,139652204839009),(232,120410952933526),(233,38085074315869460088864812),(234,77380661339775981498007756),(235,95118829854772),(236,8449410521610939695156),(237,140204578291884),(238,125905155432500),(239,103915527053364),(240,108314177495172),(241,1148544912331448513),(244,59380608049205),(246,15101280465),(248,2150190463861894403844370592079895),(249,4685941425715099918383),(250,468430992672546863),(251,2150158273491089243907087965470759),(252,450401747736051732),(255,136353669906529),(256,127008022642820),(257,572017632728326199),(258,126455515504774),(259,3959857188),(260,1148515222295814196),(261,9408965512754282086577),(262,9408879935014976536776),(263,12819292332),(264,8560329682332012560534),(265,68917073712244263737917468),(266,80274080735364),(269,819724409534857270),(270,824253300346110097),(271,117104968507445),(272,1098995420556951700),(273,1148545463832027319),(274,15503908996),(275,77078245480468785201938582),(276,1806001728584532012),(277,116011966808201),(278,968354193227153462),(279,14647106643980540108804),(280,32040076422539074198929474),(281,3210111801434287865879),(282,17181712577),(283,77078282337941882249027756),(284,12483698833),(286,74357940935341591244529716),(287,77380624446287284390076607),(288,106114751635604),(289,127008962355252),(290,8080543202377496428684),(291,60814756935653684463359423746025029664),(292,69822948237338),(294,8113946876473259188664908760375314),(295,7785233146720233341073),(296,604183958513249633633201004692),(297,463918595878346759),(299,968374537145385126),(301,8523358255),(303,69825901289551),(305,47833655205895),(306,106115691421853),(309,4685909891719534911533),(310,117106982027316),(311,8301998720045908934720),(312,77076695566629534834950196),(313,116561655111752),(316,87970996723721),(318,140204511649967),(319,135254628819094),(321,100066027806774),(323,9371981943266587779125),(324,8486470657788179824703),(325,569517405213497500666222272565),(326,9002853371271070253108),(328,14430101705),(332,9076766444506714374289),(336,10804756496),(337,468422195505561607),(338,1035946125218529440),(339,26297235877349686197239812),(340,12013690932),(343,5152341179579666578956135802503315),(344,15369674953),(345,9150598488138068492373),(348,1008892638194090080),(350,12684927028),(351,314468810239327022891267358748),(352,117106109358133),(354,123705863176220),(355,15369674885),(356,8301998720048258031701),(360,7896107292887321149590),(362,16846069908),(363,572013783632502857),(364,4021840609816753848364),(366,1499188),(368,123153826013271),(369,4827787959671204712251981032923318),(370,74357719596926305678991495),(371,134155117174932),(372,864760405808562240),(373,1008875593884500054),(374,21103644621073823529572869217184030764),(375,1286291),(376,123709689569486),(378,127008023060627),(379,936835043887792261),(380,11602018589779279333436335587578429974671150923820),(381,38386494091511477643214869),(382,2576128494085140561804166611509292),(383,2150190463861894403844371061841942),(384,106115556941876),(385,8080543185334462185604),(386,6936696433976699617332),(387,2576128493783278104836227186729004),(388,17114603713),(389,986405429537046580),(398,40546139675073302884284144964621139997),(399,2576165633193566953299840564994092),(401,17614360279956638956293083340562874412),(402,900789202827526216),(403,106115690905654),(404,702630819223224348),(405,116556689252436),(406,1837526928593633346),(408,123705862881296),(410,55531042054197),(412,2576128493783278118354723858382920),(417,8523364146483743998084),(423,2576128492272010163367046256451637),(425,51682885427219),(429,1148544913941979318),(430,9150598488138068787264),(431,140752589545673),(432,487806410264181954128701947957),(434,86321730297989),(442,2576128491667288976621953020477446),(445,77078097870500593183211686),(446,11953868503918762827785),(447,117111747321908),(448,11953940565911115702276),(449,572014330837835784),(452,1099004218328064201),(454,604184865318429932429323190405),(457,311992928795566581653757542422),(459,589330793846625478553500041268),(460,1026932878649892996),(463,57177826181125),(467,38387896237737305700835372),(472,12027664488512367419398),(473,126456118952000),(475,968384431541878919),(478,14362280022),(479,549493036447866899),(481,118211795673238),(483,1040449725516660871),(484,963883583378350214),(485,172881555277462343628405728030493577166892),(488,243207025671061508),(489,100059853537332),(490,125351036977204),(496,100615448461398),(497,114358941220999),(498,1148543814162112713),(499,117112082505780),(500,8523653165),(501,2039860),(502,1031442526463107124),(506,9408879935014238224577),(507,1148518522240155798),(508,58034785742125818446970933),(511,468427692459999249),(512,8560329705973458854023),(515,2576135922632365849752362224566316),(516,4501455960681004515372),(517,53330676531217),(520,572024230267854903),(521,3691421741),(522,8523472967),(525,14295793821),(526,544991085417013256),(527,963850594338021462),(532,9371959417022582866041),(539,468430990793498671),(542,4685950432362250117175),(545,572013232198787127),(550,8301998720048258031644),(552,46733808017437),(558,7674683292164526555269),(564,7637857366808617689224),(568,551278538056528997677131735270465764425760),(576,69824827506767),(581,139650258681920),(587,68010121097625910757654649),(588,7859020123015071555636),(590,172883549220882921580418994889439752601644),(592,69823350890549),(593,1026938368556458037),(594,14295793812),(598,138005085593748),(600,8523595823),(604,53332421566486),(608,14430027926),(614,127008962699471),(615,8486515701484524347494),(617,20272978535754455203835910203963195436),(619,981896881167261750),(633,110621361538171436483928110),(636,1031444175261311109),(645,4990027413439234661082624713826367),(649,314468810054886609800927920156),(659,140203236565190),(662,57179772624966),(663,932333093527847048),(664,136349911810133),(666,136349576364152),(670,864746109674258496),(675,2576128482901506738140630264987654),(680,57177154953221),(684,120409275211926),(685,17181712529),(686,16443416628),(687,117111747322013),(689,117112082014260),(690,140204243271867),(694,1071984270166769830),(695,56631627194406),(696,14295392308),(699,66527366520909),(712,117108525670452),(719,3837359656632313847816),(723,100066027905078),(724,617050328453922884),(726,986376289391894672),(727,10134519862),(736,130307430383788),(742,1648386740299874350),(749,3557179437),(750,9076838540037728886919),(757,77682080885699778205286536),(759,4685941425714160476215),(765,16443547700),(775,67074571878445),(777,14295908404),(784,1130507972356915350),(788,7084401000295847854108),(794,118211795779636),(796,118208037281844),(805,262472305868950137102397882384),(813,125908377247892),(818,564565040962561218605871243316),(823,1761351),(824,17114456257),(825,7896161326732369723446),(828,2576168107864461350941290377101356),(829,941361730507317316),(833,140754603065534),(834,8560320694376492990597),(837,218259904036963),(840,117653515976756),(842,69827176308815),(845,1751936540138848260),(847,1769950938648330244),(848,1787965337157812228),(851,1823994134176776196),(853,1842008532686258180),(854,4362313745),(855,123709018054801),(856,572004986733994039),(857,134154714062995),(858,1182081069770091215976833608105109136569597956),(861,117656200593472),(867,1044961022799355956),(868,4464575976736203194423),(869,3350807),(870,7933000780483373506665),(872,139648111247486),(873,140203236565158),(876,32039670517597262464794668),(877,3318049),(881,14698586164),(883,986376289861664908),(884,33551455035463848864268334),(889,1769972931565568044),(891,1783483730447679532),(892,136904567431383),(893,1819512527466643500),(894,1842030525603495980),(895,32038895664264827462058000),(896,468427692459982865),(897,14499618272979467206722),(898,3837359664329499680776),(900,572014332582895624),(903,14905446623357811671084),(906,127007486189734),(907,3252549),(910,604179119931968313305472819273),(912,1040457422434115731),(914,14942340130748496445506),(916,14610298737421724516418),(918,572010483352526865),(920,117110270566547),(921,959366782899519542),(922,1026906480638861340),(923,1026943866785685557),(925,896273505350877192),(927,1842001935952134150),(929,1026900988382969956),(932,1099005318041018564),(934,1026943872557383733),(940,436896997912944672),(948,9150598488138068394000),(949,1108012517295775942),(953,1062976521022120100),(954,9408879935014238273736),(965,864791743903596608),(966,896273507364094007),(970,57181383196725),(977,172883549220882921580418994887790216724524),(981,7674624745370176069774),(988,4464566976134219612168),(989,127008694149255),(994,126459139006569),(996,60480052568119),(1000,55529028624404),(1003,954863736451006548),(1005,69825498636335),(1006,631424986976031819071848169606),(1007,463926292661215285),(1008,468430990793433110),(1012,125357748330601),(1020,1071980420265459854),(1024,14430150839),(1036,6778445877),(1045,105557411676212),(1053,125909182521477),(1058,86321663098964),(1066,1076487319165960318),(1074,936844940499099784),(1082,614080526102013752174257012856),(1089,4095636594410358423596),(1100,17114603677),(1104,57177826041861),(1108,1108012517094449353),(1113,8523595838),(1116,108313439240333),(1118,7416370328338242347144),(1123,51682885394454),(1124,34088551882774),(1125,140202162667670),(1138,1040449725517078678),(1140,134154848739476),(1142,14430052487),(1148,117111747322004),(1149,86321998774414),(1152,1116974629257904180),(1153,1143996227424780340),(1154,262470492037476332793191841836),(1156,17114603665),(1159,1044947826982305928),(1168,10134519894),(1169,6778429460),(1170,3691421716),(1171,905311496099233937),(1173,136903425425460),(1176,571992890495352870),(1177,15101141185),(1181,572010484829143110),(1187,436900845800923153),(1190,1941626),(1192,1099005318041018569),(1193,3691421732),(1197,34088551882790),(1198,9003051565393433362596),(1199,76773873915004057493356686),(1200,1040449725718405270),(1207,125351507066933),(1208,3557138452),(1209,123708951290016),(1210,9445804950009255952588),(1214,454903698095915016),(1216,855786744276295830),(1218,83017289097254),(1221,8412616117598292582454),(1222,100067236438150),(1228,137453652033693),(1229,140202431127709),(1231,1148553160883396798),(1232,17114603721),(1233,468410097924710408),(1235,30240126844950),(1236,139648446742613),(1237,6778429490),(1238,8560320698775009263749),(1243,125908376780933),(1244,7748434238013413949587),(1245,544992186539368455),(1247,1098996520874180756),(1253,46732801359901),(1266,1099008066954502308),(1269,126457259958377),(1271,9076843046387410083975),(1274,140754603163879),(1280,4058752127208035786790),(1281,855780147206471825),(1285,468430992873914404),(1288,8523726910),(1289,463926292795433015),(1294,69826370822199),(1296,15101141137),(1297,86321596080263),(1298,4058752127208774099017),(1300,1044949476249747591),(1309,468430992873930807),(1312,47832447205383),(1316,107),(1318,544991083470569508),(1320,1117010915222388856),(1321,69827176046639),(1325,69822948237350),(1328,6510092305),(1331,1026940575633997924),(1333,468430992672219143),(1344,69825297129531),(1351,8188108845),(1352,69823350923296),(1362,69823350824992),(1363,932349587208978577),(1367,3959857172),(1370,468414497783316497),(1373,1031444175731146949),(1375,981902380337037398),(1377,3099179116718851145732),(1380,35738087776288),(1385,69822679785519),(1387,15053020592441974685762),(1390,69825297129527),(1392,1008923424519667808),(1398,56631627399223),(1401,127008023060630),(1402,47832447107091),(1403,8560329705424642711685),(1407,8523726942),(1417,35737148063761),(1419,572010484829003831),(1424,7600779218981177393286),(1425,56628540252182),(1428,16510542034),(1431,8560320698775009042565),(1434,463922444504735799),(1438,454903698095996936),(1448,14295834757),(1451,8560329696078257004680),(1457,15101075616),(1459,117111478526085),(1460,905311496099233927),(1466,17114521813),(1468,1002762867102570803308039127044),(1474,109963444289600),(1475,15101190304),(1479,1843393),(1487,69826371133527),(1492,1044949476249731217),(1495,981897982155816976),(1500,110510986133649),(1505,8560257636834548449415),(1507,1843408),(1508,7268562156127181676614),(1509,2576128491667288936085707345477676),(1510,1108012516356276359),(1513,4362444832),(1517,124808865546388),(1518,1843401),(1530,3911007010341976702982),(1531,1044962121036144785),(1537,55528894382100),(1538,609138438975003871660595593416),(1544,69825498636350),(1547,69825297080375),(1548,66527634972710),(1550,9076870068535266394247),(1557,2150158273491163044391432973639684),(1560,15100805265),(1564,1843345),(1565,4685941425713019625527),(1567,127008023158934),(1570,884795),(1576,14430126263),(1578,468430990793490487),(1580,140203236565127),(1583,1761478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21ba09fc0470355 0x1542738923050e 0x14c07880e1012a 0x2bcc05c80490c8e) (w 0x207a078c049025a 0x2e4078816989ce 0x254161813281e3 0x2e602480b901e2)) (q (w 0x4b45dc80cb0095 0x3409f82b88097 0x32e07089711492 0x2004436804b01de) (w 0x12e05c88230092 0xa04313850b0689 0x16c02c877d098a 0x52432380111446))) (q (q (w 0x95a077c12d0322 0x8642a281e50b76 0x22241408039006e 0x189c311877d0106) (w 0x130c14c87df0c22 0x1a442e86471116 0x3c609681910292 0xdc19a895d1111)) (q (w 0x188c24a822d0072 0x3bc0788c510c22 0x6440a483c310da 0x208c024812d0586) (w 0x3be05c804b10ba 0x1b41d1869507b9 0x138c12d8bf5120a 0x2abc4b8836f0c02)))) (q (q (q (w 0x21b407584511396 0x34077879d1002 0x217441180491492 0x21b2025c0b90096) (w 0x2fd40238ae109ea 0x384065879d04b6 0x3405c88230096 0xf0c0c640479492)) (q (w 0x11e0248047025a 0x25cc025c2f10a31 0x124323827f18be 0x11e023819d024e) (w 0x16c03d80590d99 0x3e44f540b9812a 0x15fc2c2848d078e 0x33a065c12b012a))) (q (q (w 0xd0a03fc07f05ea 0x2f0a075c07f15ee 0x1f1205cc5750172 0x243a077c095050e) (w 0x2e4077807f0776 0x15d404a805500a6 0x13e43a4407f8c8e 0x5459482010c22)) (q (w 0x27ac3f484cd04fe 0x191c04a804700fe 0xe22023c049025a 0x49c02988e50c22) (w 0x3aa03fc5290c86 0x2ee418140b98f76 0x157c5b38105002a 0x3ac277873481d7))))) (q (q (q (q (w 0xa4409380470562 0x21bc274879e81df 0xd4411f40f19032 0x23b4067815702f6) (w 0x543058617071a 0x154143859900a6 0x11c0cd8127012a 0x300c43740f98522)) (q (w 0x33a095c29709ce 0xedc5dc81010262 0x3c409380470336 0x3e4077812b01c2) (w 0x3bc088880c81df 0x25bc0238341001a 0x3be07c874d01f2 0x86c40c80f901f5))) (q (q (w 0x3be04a84af01de 0x1f4444484e710dd 0x66c0a480e112c2 0x8ac487858f008e) (w 0xeec17a812711ca 0x202a070c64300a6 0x3bc4b080e100ea 0x3860238933024e)) (q (w 0x3be04a80f90f89 0x2394029822b121d 0x3bc32182f50776 0x382029c1270aea) (w 0x14e023805305be 0x11c0cd81270516 0xdb4380818a81c3 0x1b6c3ab89bf048e)))) (q (q (q (w 0x130c37d86f30c16 0x218444f81930282 0xd0400684ef01c2 0x49c569841300a6) (w 0x3be246849b008e 0x3c60708b8f1115 0x612077c04701de 0x11c07780f101c2)) (q (w 0x3bc07088a481df 0x202a070c09500aa 0x3be0238075171e 0x26fc1b6873b18bd) (w 0x52426180690c16 0x2014277878f020a 0x66c093805301c2 0x202a078c48d008e))) (q (q (w 0x66c07080f116c6 0x38607080ef008e 0x43c06780fd0105 0x3be0ac80e08107) (w 0xc38084210701 0x1824123824d0316 0x1c5c34586db0eae 0x1bdc37d86f30452)) (q (w 0x12bc006814105da 0x9cc14b80e10a92 0xd04273887315a6 0x13bc32a8413008e) (w 0x15402980ef0392 0x2e3c4364003812a 0x284421f823081e3 0x1df207cc00d1166)))))) (q (q (q (q (q (w 0x3ee03480730352 0xc6407d87090db1 0x12bc006841901f2 0x21744468413008e) (w 0x2b4c27a879d00a6 0x3e604a80551126 0xae4590808d0489 0x15645e6819504ca)) (q (w 0x190c00a849302a2 0x1cda07dc19b024e 0x1e7407c80fb099a 0x3bc00180f109ea) (w 0x66c5b1804701c2 0x2e3c0234003808e 0x20c0a440ef9016 0x9fc0868137020a))) (q (q (w 0x1d4277848d0f1e 0xc070864300a6 0x3bc023819b024e 0xe02382df0006) (w 0x2cc041c721019d 0xc4f587e90196 0x2172059c053012a 0x21640238b8f09ce)) (q (w 0xc2c480530166 0x2e3c00e4003812a 0x14439f832c808f 0xa6c463893b0902) (w 0x13ac18881390c0e 0x1f6c608850100f2 0xa8c5614051801a 0xaec303829b06ee)))) (q (q (q (w 0x14e0e689ab0f2a 0x2ce00687090659 0x1cc0c584eb08e1 0x1bec37e86db0166) (w 0x2ce277800d0282 0x128a065c2fb155d 0x2ca070c0030562 0x38442d8ad30826)) (q (w 0x2ce00188810936 0xa5c464804f02f1 0xc05986ba809f 0x10541a740b38682) (w 0x154416584b9097a 0xd4c37b89250d42 0x304428082e10196 0x104c0068ad309de))) (q (q (w 0x38614b8a410a1a 0xfd443082331645 0x3be24d80030562 0x19c44cd855f0029) (w 0x424077879f10be 0x126c05980e11032 0x13ac05840ef89de 0xb425c81d309fe)) (q (w 0x104c0068233009e 0x1d64196404f81c2 0x1b5410c80730316 0x72c355869b04b2) (w 0x79c0648af512b6 0xa5c520800d009e 0x2cc077881909de 0x227a027c49b0682))))) (q (q (q (q (w 0xac44318a2507ea 0x168c2d288ab12de 0xc05980e1009e 0x1bfa023c0470936) (w 0x228438483df02fa 0xa9c243803100e2 0x1a2c1df8609124a 0xa5c06586f70dfa)) (q (w 0x104c17e865515a6 0x67c1094031801a 0x11c024404f8562 0x13740fb40478006) (w 0x1ac183826b0052 0x1cca058c7db001a 0x7427580b10222 0x20440248341001a))) (q (q (w 0x2e3c00180471012 0x18142ed40b38092 0x7c42e18323144a 0x24050868303d6) (w 0xac41fa880f064e 0x2024408880d0e66 0x12405988170d1e 0x260018047003a)) (q (w 0x11c404849b004d 0x14a050c0090006 0x7400480a109de 0x11c00188090936) (w 0x2cc40b868f046a 0x21aa004c0470092 0x2400e804789ce 0x38443c40498006)))) (q (q (q (w 0x1c00e80490056 0x25400180090376 0x6ec0df826e8093 0x2400380490852) (w 0x2162050c003012a 0x58412440b39266 0x24944a980e30a8e 0x290400680b30062)) (q (w 0x10c1ae8873052e 0x10a40dd80a10056 0xc024850d000e 0xc604a86490012) (w 0xc2021c0710e11 0xc00481bb1032 0xb7c4104009812a 0x5245b383e08063))) (q (q (w 0x1260d181050102 0xa6c450806d1585 0xb6409c827b0706 0x1e40a084eb03f2) (w 0x23a036c00d04b6 0x2a9c4cd80a31576 0x14ac03688870676 0x49442d81a30936)) (q (w 0x1e6c530877b0092 0x221a036c0090006 0x5cc15f81e507ee 0xddc14a829b0b6a) (w 0x1e544d581e9040e 0x494036887d039a 0x29843bd804910b6 0x2204004800d0936))))))) (q (q (q (q (q (q (w 0xc02380030f36 0xc00e80090062 0x129c5c381668093 0x4140d386310cb6) (w 0x1c6160809480db 0x1e6c038806d10f9 0xe0a036c0030092 0x69c20481f904f2)) (q (w 0x49432a80d10f36 0x13c412d80c10622 0x2204006886b09c2 0x2428682df1042) (w 0x1b400380490852 0x13bc024c003012a 0x1ab461c877a80db 0xc036801d0092))) (q (q (w 0xc01880088093 0x26040c140318092 0x29423787ab041e 0x83c0bb80ce8093) (w 0x544373808d010e 0x2f6c128406d8e62 0x65a038cabb043a 0xb9c55d408d820a)) (q (w 0x11b4357408f8c62 0xac4013877e8143 0xc4530802b079e 0x10ac1fc40a3812a) (w 0x2f6c12885b9003e 0x18c40828abb175e 0x113c2938204803f 0x5fc31080a90156)))) (q (q (q (w 0x494320801f044e 0x1dfc150833b1336 0x1e1c051877700a6 0x144530802b0ece) (w 0x241618003003a 0x25401883411492 0x1b43188070803f 0x219417b821480db)) (q (w 0x1b42378049014a 0x68c08281250e62 0x228400083d08093 0x13ac01181f904f6) (w 0xb0c1d282ff013a 0xc4006802b0012 0x1eac0194001812a 0x149c23781fb089e))) (q (q (w 0xce2e787750da6 0x1b600f80490011 0x47c0948b670e85 0x9c42f80810292) (w 0x254018802b0012 0x2272038c1a3020a 0x1b40388053009a 0xc00e80510056)) (q (w 0xc452480090586 0x1dd2026c01f012a 0x1e84092833b154e 0xac43cb80010542) (w 0x1ea400f8a610a56 0xc00e8051009a 0xc452480090586 0xac02980268003))))) (q (q (q (q (w 0x1e7a00fc0950062 0x600f804d0002 0x1ddc011876b0f01 0xc341a2828104ea) (w 0x16c02c823b05b6 0x1864313814506c2 0x129c01080cf0142 0x1acc17383951576)) (q (w 0x3408281a70836 0xc41a08a490012 0x18c41588001012a 0x8c18f87a8803f) (w 0x8640e2825d012e 0xa0455a8073068a 0x2540188a49001a 0xac400f87970002))) (q (q (w 0x8461c87668043 0xc7a00fc001003e 0x217c04b889d00d6 0x341b0823b009e) (w 0x69c0cf83411492 0xb0400f879f0836 0x30c400080950062 0xb0400f879f034e)) (q (w 0x22000c0950002 0x2c200fc2b1170a 0xc400482c309d6 0x8e24580088043) (w 0xf7405b83a50765 0x1c0422f807306da 0x8c07380310012 0xb8401040238012)))) (q (q (q (w 0x4018801f0046 0x124001801d0c62 0x1ec067401f8012 0x49439881010292) (w 0xb7c0c88105103a 0x9dc0fb40218012 0x137459e897d0b3e 0x2094380807306e2)) (q (w 0x25bc00482c30ee2 0xb7c00440238062 0x40108023004f 0x5245b3878a8043) (w 0x68c082881d0102 0x2092011c00905be 0x254018802b00a6 0x7c01080230093))) (q (q (w 0x9c0008003003a 0x7e000800901da 0xb7c08281971039 0x86000801f0012) (w 0x4141628b87011d 0x124000801f0836 0x400482df0042 0x7c5c787908043)) (q (w 0x13bc000c0210002 0xb6200fc003003a 0x7e40b18bd31522 0x8603c825b09ee) (w 0x14f401080970211 0x7c10f802b05be 0x2404a80310002 0x1ab461c87868047)))))) (q (q (q (q (q (w 0x400f821f0042 0x1dca013c01f012e 0x2e3c413831d01d2 0x1e403585b1058e) (w 0x7c10f8023001a 0x9c01880011492 0x9c004848b0c62 0x45c788248003)) (q (w 0x6013801f043e 0x1cc1ee84550a2d 0x7c4138771074a 0x209410680310046) (w 0x434689090612 0x8c1e78003004e 0x72000c01f043e 0x24161800300a2))) (q (q (w 0x4439800710f2 0x7e04a80310056 0xc401580a710b1 0x8e00f8001012a) (w 0x8ec01481e50421 0x1ac267831f0b16 0x3429580210046 0x21e409288730006)) (q (w 0x400f8009000e 0x7e04a80310056 0xbc303829b16f1 0x26ac15d82070df6) (w 0x340e683e90f2a 0x1c43c825b10e6 0x254018802b0002 0x8400f886e8043)))) (q (q (q (w 0x254018802b0002 0x2416f8018803f 0x254000801f0006 0x216c158887c8003) (w 0x42c285890006 0xb44024009812a 0x2427785010936 0x25400085890562)) (q (w 0x4941688568803f 0xc340c8801f0c8a 0x13bc45985c30f2e 0x15d40018501173e) (w 0x27ac29485890012 0x7e00080950562 0xcc4028233134d 0x29843cb87770346))) (q (q (w 0x1b4c29e81e509de 0x27ac00f810907ea 0x2424d80030562 0x25400085850b12) (w 0x220c21880ea803f 0x104c06581130a7a 0x15d400680d90886 0x1fa43e2849b0afe)) (q (w 0x1e7c3ed8b9f0a02 0x7c2c4800909de 0x2604a80010b0a 0x1ccc16f80170a79) (w 0x16142c4849b0012 0x25400f87c50fd2 0x192408c40098002 0x78c0c74021812a))))) (q (q (q (q (w 0x126c010853d0d1e 0x24084863d0fd2 0x7c3e285890b0a 0x522010c001012a) (w 0x2ea40d1838b03c2 0x67c3bf808108fa 0x14f42778a610f3e 0x2408480210446)) (q (w 0x15d400f87e90f8a 0x42c285890936 0x2e3c29e4009812a 0x27ac10681090942) (w 0x16142c4849b0562 0x2400e80950002 0x1a340ea401f8006 0x1284499853c8043))) (q (q (w 0x33447c80210212 0x1fa43e287bb08f2 0x162424d8575003e 0x7404a80010b0a) (w 0xaba00fc0030012 0x27bc59780cf055a 0x83431885750292 0xac44f586450a52)) (q (w 0x67400f8733024a 0x25400085850b12 0x860018009003a 0x307428c85e70a35) (w 0x19140ce8021019a 0x15d415889eb0a52 0x1ccc0048003003a 0x42c28589003e)))) (q (q (q (w 0x5c3e24009812a 0xb7c29e80090fd2 0x162424d801f0e66 0x2604a80010b0a) (w 0x24000857f0309 0x240234017812a 0x11cc056401f8006 0x1406c40218b72)) (q (w 0xb8403a8ad30a02 0x2428680010aea 0x1c0e4801f002e 0x2ca002c0950012) (w 0x1284137835d0016 0x1400e86730852 0x42c480030c92 0x1604a8009000e))) (q (q (w 0x138427883390039 0x218c43484850016 0x15fc2c4885b10b2 0x25400480070002) (w 0x2a0409c40178006 0x181c16f853d0cd2 0x170c2b4839d1276 0x2e7c294864509d6)) (q (w 0x21c432a85010fb6 0x16142c4857510f2 0x1c00280010afe 0x139c00f80950012) (w 0x18444a88abe803f 0x22a407a812f02a6 0x20ec06783e10c8a 0x5c00285290802)))))))) (q (q (q (q (q (q (q (w 0x2400f801d099e 0x42ba80950afe 0x7443582c90006 0x2540048003003e) (w 0x54c01084968047 0x1f5c32288a9108a 0x8c005883b019e 0x5c00285290802)) (q (w 0x2400f801d099e 0x15d404a857f0006 0x1ab43b440218002 0xb7c1ae8021089a) (w 0x2404a8649000a 0x2884001801f003a 0x5c001801f003a 0x2c273801c800b))) (q (q (w 0x24002886f10fa 0x25400180010b0a 0x294061895e8003 0x1600083ea8007) (w 0x1b0c13d839f0d3d 0xa74069811b093a 0x171c49882d30752 0x80c2e281ef1876)) (q (w 0x2618a8589001a 0x205200bc00105b9 0x411e401f85ba 0xc0412083588043) (w 0x12342b140238002 0x240a340278002 0x216c18a82c3017a 0x9c1de88810053)))) (q (q (q (w 0xc343c640278562 0x2ec2608827005b 0x49c3b88199044a 0x18d41f6836d0e02) (w 0x20b429e88210b12 0xac424d852b004e 0x4dc04140278002 0xbe00083ed091a)) (q (w 0xb32018c0010361 0x22040f785c70f46 0x195430784311422 0x5421e83bd062a) (w 0xc444086e30cb6 0x408582c3017a 0x67401680ba8067 0xbc41381270982))) (q (q (w 0x14f441088230b12 0x14ac0138033105a 0x1262013c2b10936 0x19ec2b6402d8002) (w 0x137438e86e88067 0x2bfc59a831b09d6 0x20b429e85891822 0x17ec2958501162e)) (q (w 0x42c16180bd0936 0x17bc0a340498002 0xb0c05e8a110b46 0x11ac5e3404d862a) (w 0x42c32d86e3002a 0x12405a804f8002 0x16440114027804e 0x9a011c0010d2e))))) (q (q (q (q (w 0x1e1a013c001026a 0x1541f6863900c2 0x392024c0010216 0x107c028c27101b6) (w 0x8240378921005a 0x124443877b1336 0x298400081910216 0x4d417484ef0652)) (q (w 0x17c44340498002 0x14e00083310362 0x221c3c381270005 0x14c0ae819d012e) (w 0x5423581350586 0x221a001c0010dc6 0x3cc0ba802f012e 0x124175865b0006))) (q (q (w 0xc9409a82e90216 0x142001c0010562 0x47401680cf00ee 0x644085820900de) (w 0x1dda017c0011336 0x1e5c024c02f14c2 0x4d4158881d09de 0x9c29581090002)) (q (w 0x1d5c275870280a3 0x315418980538b9a 0x306450084ff09f6 0x2f40f78b35074a) (w 0x1e0202cc5890586 0x1e844528a61005e 0x17e40fe803280bf 0xdb401685d3019e)))) (q (q (q (w 0x150c08e82390306 0x1a643c389ad051a 0x42c24d85fb007a 0x162c1218529026a) (w 0x25342fa40338002 0x111c3ee8653046e 0x31641ad863d0b9e 0x162c12187750a4e)) (q (w 0x1ea2035c00100c3 0x17c530806b0066 0xac416184ef00b2 0x1624001850d095e) (w 0x315421b80528067 0xe9450084ff09f6 0xb0c05e81ef166a 0x18441340538b12))) (q (q (w 0xcc414882f00a6 0x12bc15881350586 0x9c02880010006 0xcc027800e8067) (w 0x232a001c0270006 0xef424683ed14a2 0xa040ad40338002 0xbc057404f80e6)) (q (w 0x20b4457804f0f0a 0x1f72028c001026a 0x31641ad863d095a 0x17ec02888a30a4e) (w 0x22bc433810b0586 0x415884af003a 0xc4578033012e 0x79c3874003804e)))))) (q (q (q (q (q (w 0x2b72013c2d3059e 0x19545528a910cf2 0x14e4d187848067 0x184a013c23b004d) (w 0x434840618002 0xc037c03100db 0x27c501895e80e3 0x20e0008191026a)) (q (w 0x33a047c00102dd 0xb43b7808f0106 0x3044280830d128e 0x13bc3c7810b0cd6) (w 0x1ccc1e984af003a 0x400180710a56 0x23e2c483fe8107 0x203c3b783a507fd))) (q (q (w 0x20c40b806b005e 0x74277878f0b12 0x14ac39982b1095e 0x472035c00300e2) (w 0x203a035c06b058e 0xf6c01f83a50bba 0x52412780691172 0x188c30c836d0216)) (q (w 0x189c0ec81230002 0x1acc1ca861304da 0x542fd81a70836 0x4371810b0cb6) (w 0x1dc03e826c807f 0x26dc2d740778002 0x1dbc0d680770292 0x1ac01f878f0d5a)))) (q (q (q (w 0x1ccc1e9810b0b12 0x403880030a56 0x13bc3cb403f802e 0xfc001801e80d7) (w 0x1f82001c0050002 0x174438401f874a 0xc2738879100e 0xfe00181ff00fe)) (q (w 0x21cc42c800910e1 0x1c600184e710f2 0x2b7430785110065 0x7242a48655062a) (w 0xc03a800300e2 0xce001803f03fe 0xec408d86cb0e45 0x17142a5829f14d6))) (q (q (w 0x2461d893105a6 0x292418a81ef0406 0xcc00381fe8013 0xc02340338006) (w 0x4d40b440338066 0x208201fc0010006 0xfa023c001026a 0x2c5c03a40338066)) (q (w 0xc00381c90006 0x18940ec40338066 0x7fa038c0010d8e 0xce01f80330006) (w 0xfe00080031255 0x21aa019c0050065 0xcac2bf85ef00ba 0x40018135103e))))) (q (q (q (q (w 0x263413487f880ef 0x17443dd83b90e2a 0xcac03b843c80ff 0x4d440f803f10ee) (w 0x405e800310e6 0x1de00081d6807f 0x1642041c0010609 0x407b40958002)) (q (w 0x28600082a8813b 0x17ea051c0010ab9 0x40ee40ad8002 0x2c600082bc815f) (w 0x24aa059c0011201 0x431440b58002 0x2ee00081de816f 0x1992061c0010c71))) (q (q (w 0x42b840c98002 0x33600080fe8197 0x240a068c0011055 0x418540d38002) (w 0x36e000839681b3 0x90a070c00106fd 0x41f340e38002 0x39e00086e281cb)) (q (w 0x42a074c0010205 0x418040eb8002 0x3be000828c81db 0x6ca078c0010269) (w 0x400940f58002 0x3de00083d48027 0x2242000c00107a5 0x1444882eb00ba)))) (q (q (q (w 0x7400780f11046 0x67449340f98066 0x30c3d486ad0f0e 0x276090809d00ba) (w 0x27406184f50f21 0x30c298409d81e2 0x141f2815f013a 0x5241b28214813b)) (q (w 0x49c06180fb81d2 0x3cc3c381ad1352 0x3ce257805d064a 0xe74364819d0511) (w 0x3cc40e8c5f024e 0x3ce0788549000e 0x52407d806900a5 0x69c07481270186))) (q (q (w 0x14c40788005105a 0x3cc433858103de 0x14e002809d0006 0x1714498860f0f45) (w 0x195418a82030b8e 0x3064005842906ba 0x2760f78649000e 0x20c47d80ab0175)) (q (w 0x188c1c48099002a 0x2842d6814d01be 0x1c45b48bb9019e 0x166405681a701d2) (w 0xacc038c83b023a 0x16a2041c003000a 0x44c08a814906ea 0xe9400f84b704a6))))))) (q (q (q (q (q (q (w 0x1445388670b02 0xacc07481a7090a 0xef40018083000a 0x144d088ae803f) (w 0x156c02787688107 0x1443388af0d1a 0x27400f80830006 0x3e4029800301e2)) (q (w 0x141ae401f807e 0x3c407c8053003e 0x30ea00fc03f0006 0xf2a027c581074a) (w 0x60a029c07909c2 0x54441802104aa 0x36c2d885b9188a 0x2b7430785c3087e))) (q (q (w 0xbac18a86551422 0x133432188911046 0xd429480e301e2 0x2b4445801d001e) (w 0x7600f80330006 0x8618a889f028d 0x9fc11280af0d09 0x190c266858b024e)) (q (w 0x7c05e8021006b 0x8401a81748043 0x7401f800b003e 0x8401a88268043) (w 0x10f2010c0f1003e 0xd740038429017a 0x2204324800301e2 0x7401f800b0042)))) (q (q (q (w 0xd44514021803e 0x26e406740838df2 0x186c30c80e90a6a 0x2a41e287f88133) (w 0x2c40b6409d8ba2 0x16e43a4842d13ca 0x1445180ad010a 0x18644cc80e9034e)) (q (w 0x25344f240858c2a 0x21404e8099015e 0x19c4578655015a 0x21600288a30b16) (w 0x60c05d80dd02d5 0xc0568c050ba6 0x2662c580e30a52 0x2634133898502fd))) (q (q (w 0x2742b5844f03ca 0x21404c85d10ed6 0x14a40d380e900e2 0x162c03388af062a) (w 0xacc04180051146 0x7c01f80830006 0x20b4010801d000a 0x760788021000a)) (q (w 0x7401980411015 0x7400188070506 0x183c2788052803f 0xa92010c6551166) (w 0x69c00d8021061a 0x7c40880bd0a56 0xcc4058003100e 0x201c1418549003a))))) (q (q (q (q (w 0x203a00dc01d0006 0x400e801b006a 0x1440a401b803a 0xc00d8673003f) (w 0x7a00dc033003a 0x7400d8817000e 0xcac43b40038006 0x7617588908037)) (q (w 0x7e4428007110d 0x20b2010c00f0039 0x5c001403385d2 0x161400481468007) (w 0xc54439886f017a 0xc60188003100e 0x228c1ce857b18a9 0xc540938c3f0982))) (q (q (w 0xc440a88771136 0xe2c08e40318006 0x164c23e8bb907e6 0xa401ac0eb0102) (w 0x2443f872d0ef6 0xef4440887d0b0a 0xc4404886b0006 0x161451d88268053)) (q (w 0x49c2608c3f073a 0x440f882d1042 0xa60018029104a 0xe742c28c3b1115) (w 0x222409384c1187e 0x224443d88230006 0x5c014880b10da 0x2600484428053)))) (q (q (q (w 0x126c03a4031817a 0x1dfa018c0290062 0x1fa43e2872d004a 0x9600180310b0a) (w 0xc401285851019 0x13c406040258006 0x223418a803189c2 0xa405e80251016)) (q (w 0x22442738028804b 0x4ec0144025804a 0x22012c017004a 0x208443e88390b0a) (w 0x1b40018025110a 0xc6c4414009804a 0x22012c8b315fe 0x35a004c00501e2))) (q (q (w 0x2bfc18c802987d2 0x2f400485011166 0xc44014403f8586 0xa628088b315fe) (w 0x2052020c1c301e9 0x135c1d34053802e 0xa454782e70abe 0x28c32a8501101a)) (q (w 0xc04a8b17001a 0x2a3c17c85a7100a 0x5c40680790052 0xb843ed8a8109d6) (w 0x19540048501162e 0x14a014c003001a 0x240148067962e 0x88438e881c8053)))))) (q (q (q (q (q (w 0x28c01f86e90322 0x1374275879101d6 0x140457f88b304c2 0x20b4412858509de) (w 0xc004800d0052 0x6ea014c02901a2 0x2c5c00b880d0b0a 0x19c0018009095e)) (q (w 0x161400c403f8012 0x660018825105a 0x242578029007e 0x92c07a4029800a) (w 0xa60788028807f 0x26014800f0011 0x2032007c0051135 0x17444d4029802e))) (q (q (w 0xc07b887d000a 0x1b62c980b880cf 0x3dc18a8067028d 0xa400188971082) (w 0x15fc2f740678006 0x38403f8a6680e3 0x13203ac00301ce 0x1c444a80750fd2)) (q (w 0x2c43780f70586 0xa400180670012 0x3e001800f0006 0x7bc0f987a31261) (w 0x22cc508843f0b46 0x19542c28a8f062a 0x28442d18147001e 0x1bc014c00d062a)))) (q (q (q (w 0xc5402e814680cf 0xc202eca49001a 0xc652480090a1a 0x2b5a037cbdd0011) (w 0x20144c584f1038e 0xc5c18886fd00de 0x195454788070062 0x17400b80031492)) (q (w 0xc60078067001a 0xa402ec0170ce5 0x19c004850d0062 0x228c086804a8053) (w 0x67400281d115da 0xc662f839d024e 0x21dc05980a311d1 0x1401887a709ea))) (q (q (w 0x14a018c00f0012 0xa41de8031000a 0x41c03487b88053 0x1b4112881f103a) (w 0xe7451d882702b2 0x16140ce812718be 0x11c00786490586 0x34401480f10012)) (q (w 0x20b2018c02901e2 0xc4023c0f1000a 0x189c01f40298052 0x8c0b680c9032a) (w 0xc0d0809501da 0x143416b85128047 0xc601480090016 0xa400785850099))))) (q (q (q (q (w 0x3ac0518220807f 0xc7a025c009033a 0x2a3c0ae871d0062 0x3ac051800f0caa) (w 0x192c5e440318052 0x13941d2825f094a 0x1e3c356831f09ee 0x204402588050062)) (q (w 0x2428680eb007e 0xa42c28655151e 0xc60068017001e 0x17401480710879) (w 0x1434006803110e6 0xa4004800b095e 0x234011881c8063 0x85c1be8a0a807f))) (q (q (w 0x1bec38d86a7039e 0x2bd452d804b8dfa 0x15dc0f783e91832 0x2c50989bb03e6) (w 0xa400785850012 0x9420380788017 0x14b4374404d8052 0x28741678505096a)) (q (w 0x13418c829d182e 0x104526404d8052 0x9540f38a53016e 0x1c740308627009a) (w 0x23404a803f0046 0x28c32a800902ba 0x2c014800f0b0a 0x3c43c84023801a)))) (q (q (q (w 0x23e403f8014807f 0x3ac073881d104e 0x10c353404181e2 0x1bec5e58353004a) (w 0x96014800f0b0a 0xa7460b84d31439 0x13dc32a80250632 0x14140e78c2a804b)) (q (w 0x12c41698a4d0a0e 0x9418d81e714a6 0x13dc005865504c6 0x8c01f800f0052) (w 0x3c44144023801a 0x1041f48022804b 0x3c00480010016 0x5c0188025001a))) (q (q (w 0x2c07880188017 0x2e0188029095e 0x39c0ce81ed0a31 0x219a00cc009001f) (w 0x8e004800b014e 0x24c43a809d019d 0x5ac0b6814f0306 0x2ec074819d05de)) (q (w 0x104428286e904aa 0x1e9c18a80090cee 0x228c32a84f10d62 0x3c44168023009e) (w 0xa440a801910ee 0x21dc27a800b10a2 0x1400b800b0032 0x2e078882c8013))))))))) (q (q (q (q (q (q (w 0x6637980090369 0x2412011c5c10bed 0x1a1a014c4dd1626 0x25407282d50c32) (w 0x2b2403180288063 0x106078882e8053 0x20411c88bd0045 0x170c53087870346)) (q (w 0x13bc3d4855f0f92 0x21a4078882f113a 0x25d2011c0090006 0x8c452859310aa) (w 0x3bc173801508ce 0x1a6427787a90abe 0x28c00b8005102e 0x21e401e80d301e2))) (q (q (w 0x24001889310d2 0x2405a801a8047 0x1e7c0c882208037 0x28c42f80eb09de) (w 0xc3c00c40438006 0x7043bd40198626 0x64169840b0226 0x220429281ef0ade)) (q (w 0xb8a00cc58510b6 0x175400c81750b26 0x157c00a843108ce 0xcc442885b05ce) (w 0xc09e80950146 0x7d41c940198012 0xce00481ef05a6 0xcc089802d035d)))) (q (q (q (w 0x540c884530152 0x157c04a80a305ce 0x1ec01680ce8067 0xa8404a81010292) (w 0x15dc025402d82ba 0x44c1698313061e 0x119c0198a61005a 0x28c173855f002a)) (q (w 0x15bc60c8525012a 0x170c4dd81ef15ea 0x15ec51d839d0f92 0x12e01787768067) (w 0xce01980491039 0x2f4c379875709e5 0x229c1a48ac90626 0x1260c480090502))) (q (q (w 0x10c4024802f0f09 0x219c173855f002a 0x28c00680330016 0x6c0218019012a) (w 0x263413381b68017 0x164c38a83b91452 0x542338a61104e 0x25405182e70abe)) (q (w 0x64530881c8033 0x15c2c98b568033 0x119c0ae802d00be 0x25405182e7002a) (w 0x2fda016c0090abe 0xb441387710b26 0x28c173855f002a 0x2c00c804b012a))))) (q (q (q (q (w 0x2d4408e400b8036 0x13bc53087671772 0x9c0a5401981d6 0x640b24027861a) (w 0x2400d802100d6 0x2401080230016 0x6607681a48017 0x1dba005c0f10015)) (q (w 0xb63c78a61005e 0x84005800109de 0x1400480230036 0x17b40de400b802e) (w 0x20401a86d108d2 0x6743c38bb906be 0x540cb87a90d5a 0x38407380d5105e))) (q (q (w 0x2c43480d301e2 0x25c00540238012 0x43a005c01b0046 0x5c40a18087017e) (w 0x32c1738a2301f6 0x1e1c07782390146 0x13bc53087a90542 0x34c00488930146)) (q (w 0x240208009007a 0x13ac21c80288047 0x1dec04789470312 0x2204277879b005e) (w 0x2402a800d0436 0x4740098030801b 0x129c02d82e48027 0x1292014c0a302e2)))) (q (q (q (w 0x4c0a480290072 0x173c31e8191012a 0x192401084ef00be 0x82c03240138012) (w 0x10b406281b917b6 0x18f407583e3013e 0x31a018c4770b9e 0x5542558239085a)) (q (w 0xc40678491019a 0x11dc075811d0146 0x173c31e899f002a 0xa3c23b80908063) (w 0xe6406c80148067 0x3ac018814b0066 0x11bc04d40318006 0x3ac0148031080a))) (q (q (w 0x112014c5cf0c7a 0x15b2018c3910116 0x8e44c680890bd6 0x159413e89f50296) (w 0xf2400a865f133e 0x5600885cf0c7a 0x11bc052856508b9 0xa403e8031002a)) (q (w 0xc62e7863d01d6 0x26340ed820b0ad9 0x5423b8865018e 0x442e7863d0792) (w 0xec03b852f0296 0x460188029006e 0x1e8453087670542 0xf3c02a80590026)))))) (q (q (q (q (w 0x1924010800d09de 0xb4004800b0046 0x8c324802109de 0x2984010400d8012) (w 0x2401780050f0a 0x1e140cc80108027 0x20540288a611146 0xf3c0028b750042)) (q (w 0x2c00680130012 0xdea006c0170046 0x8bc0138af503ca 0xe7439487250d6a) (w 0x107438284dd06ee 0x1cc22f8701011e 0xbc31e85cf0ee2 0x284c2c38019104e))) (q (q (w 0x4600180f7004a 0x1aec00884ef007d 0x2f432480550042 0x2c02380090002) (w 0x342000c00d0046 0x3400082c301e2 0x3c43c40018036 0x404b80090002)) (q (w 0x2005c49b0003 0xac00e800d89ce 0x4457889d0b0a 0x28ea007c0030012) (w 0x227403688a50cde 0x7c19280030012 0x22bc2c2802b0436 0x40018009113a)))) (q (q (w 0x45c0a440118016 0x3a40d3812718be 0xc0048001113a 0x4c27a83288027) (w 0x444e85850056 0x7c00880030012 0x22bc44e85850056 0xc00580010012)) (q (w 0x2242000c00f002e 0x2c0008007001a 0x2600088990007 0x243d386ad030d) (w 0x40018007105a 0x7880050016 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h30 h44 h46 h58 h59 h62 h64 h76 h79 h92 h108 h111 h120 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4051,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z983 u84 84),(R u37 Z1885 37),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z185 76),Z4127,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u20 Z1199 20),Z2059,(R Z3260 u111 111)⟩,⟨(R u76 Z496 76),Z1538,Z2388,Z3548⟩,⟨(R (R u79 Z776 79) u111 111),Z1737,(R u20 Z2657 20),Z3911⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4069,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1046 21),(R u46 (R u37 Z1910 37) 46),(R u121 Z2941 121)⟩,⟨⟨Z332,Z4149,Z332,Z332⟩,(R u57 Z1254 57),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3321⟩,⟨(R u76 Z542 76),(R Z1579 u15 15),(R (R Z2487 u108 108) u110 110),Z3649⟩,⟨(R u79 Z813 79),Z1771,(R u37 (R u21 Z2710 21) 37),Z3954⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4087,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),(R u37 Z1973 37),(R u121 Z3038 121)⟩,⟨Z401,Z1339,(R (R Z2218 u108 108) u111 111),Z3420⟩,⟨(R u92 (R u76 Z597 76) 92),Z1606,Z2590,Z3756⟩,⟨(R u85 (R u65 Z875 65) 85),Z1808,(R Z2804 u126 126),Z3995⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4107,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1144 21),(R Z2034 u56 56),(R u121 Z3144 121)⟩,⟨Z459,(R u92 (R u76 Z1430 76) 92),(R u62 (R u46 Z2335 46) 62),Z3489⟩,⟨(R u46 Z678 46),(R u37 (R u1 Z1677 1) 37),Z2627,Z3854⟩,⟨(R Z932 u84 84),Z1845,(R u120 Z2887 120),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4055,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u20 Z990 20),(R u101 Z1891 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z285,Z4133,Z285,Z285⟩,(R u120 Z1218 120),(R u57 Z2080 57),(R u120 Z3295 120)⟩,⟨(R u76 Z500 76),(R Z1550 u126 126),(R Z2404 u15 15),Z3608⟩,⟨Z797,Z1752,(R u20 Z2667 20),Z3941⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4073,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R u121 Z2945 121)⟩,⟨⟨(R u79 Z344 79),Z4157,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u121 Z1271 121),(R Z2167 u108 108),Z3326⟩,⟨(R u76 Z546 76),Z1586,(R u121 Z2516 121),Z3665⟩,⟨Z817,Z1775,(R u101 (R u85 Z2736 85) 101),Z3960⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4091,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1107 85),(R u101 Z1987 101),Z3052⟩,⟨Z406,Z1355,(R Z2222 u111 111),Z3428⟩,⟨(R (R u76 Z613 76) u108 108),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2594,Z3774⟩,⟨(R u20 Z896 20),Z1813,(R Z2828 u56 56),Z3999⟩⟩,⟨⟨⟨Z141,Z4113,Z141,Z141⟩,(R u85 Z1167 85),Z2044,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z477,(R u92 (R u76 Z1439 76) 92),(R u46 Z2342 46),Z3500⟩,⟨(R Z719 u110 110),(R u101 (R u65 Z1703 65) 101),Z2641,Z3898⟩,⟨(R u20 Z942 20),Z1857,(R u120 Z2899 120),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4059,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u20 Z1002 20),(R u101 Z1896 101),(R u121 Z2933 121)⟩,⟨⟨Z289,Z4138,Z289,Z289⟩,(R u120 Z1228 120),(R u121 Z2100 121),Z3300⟩,⟨Z504,Z1557,(R u46 Z2439 46),Z3613⟩,⟨(R u79 (R u76 Z804 76) 79),Z1756,(R u120 Z2678 120),Z3946⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4079,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1066 85),Z1958,(R u121 Z2980 121)⟩,⟨Z371,Z1288,Z2183,Z3359⟩,⟨(R u79 Z551 79),(R u79 Z1591 79),Z2551,Z3689⟩,⟨Z830,Z1787,Z2753,Z3986⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4097,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1111 85),(R u101 Z2000 101),(R Z3099 u108 108)⟩,⟨(R u1 Z417 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2287 37),Z3446⟩,⟨(R u79 Z648 79),(R u92 Z1639 92),Z2613,Z3816⟩,⟨Z901,Z1822,(R u120 Z2838 120),Z4003⟩⟩,⟨⟨⟨(R u20 Z157 20),Z4117,(R u20 Z157 20),(R u20 Z157 20)⟩,Z1180,Z2048,Z3231⟩,⟨(R Z481 u12 12),(R (R Z1470 u30 30) u157 157),(R u62 (R u46 Z2346 46) 62),Z3506⟩,⟨(R u79 Z756 79),Z1724,Z2645,Z3903⟩,⟨(R u20 Z946 20),(R Z1869 u108 108),(R u120 Z2906 120),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R u20 Z1014 20) u28 28) u148 148),Z1905,(R u121 Z2937 121)⟩,⟨⟨(R Z296 u69 69),Z4143,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 Z1242 57),Z2112,(R Z3313 u126 126)⟩,⟨(R (R Z533 u12 12) u15 15),Z1566,(R (R (R Z2483 u108 108) u110 110) u111 111),Z3639⟩,⟨(R u79 (R u76 Z808 76) 79),Z1761,(R u120 Z2685 120),Z3950⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4083,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1969 37),(R u121 Z3027 121)⟩,⟨Z383,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3412⟩,⟨(R u79 Z557 79),Z1597,(R (R Z2565 u58 58) u178 178),Z3703⟩,⟨(R u21 (R u1 Z849 1) 21),Z1797,(R u120 Z2791 120),Z3991⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4103,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1131 21),Z2020,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u65 Z443 65),Z1384,(R (R Z2325 u110 110) u111 111),Z3471⟩,⟨(R u79 Z660 79),Z1656,(R (R Z2619 u59 59) u179 179),Z3821⟩,⟨Z927,(R (R Z1840 u44 44) u164 164),Z2849,Z4008⟩⟩,⟨⟨⟨Z174,Z4123,Z174,Z174⟩,Z1190,(R u120 Z2054 120),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z489 76),(R u85 Z1493 85),(R u46 Z2351 46),Z3522⟩,⟨(R (R u79 Z772 79) u111 111),Z1729,Z2650,Z3907⟩,⟨Z979,(R u37 Z1878 37),(R u120 Z2910 120),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4052,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z984 u84 84),(R u37 (R Z1888 u5 5) 37),(R u57 Z2926 57)⟩,⟨⟨(R Z190 u84 84),Z4128,(R Z190 u84 84),(R Z190 u84 84)⟩,(R Z1206 u56 56),Z2064,(R Z3261 u111 111)⟩,⟨(R u76 Z497 76),Z1540,Z2390,Z3557⟩,⟨Z777,Z1749,Z2661,Z3913⟩⟩,⟨⟨⟨Z35,Z4070,Z35,Z35⟩,(R u21 Z1049 21),(R u37 Z1911 37),(R u121 Z2942 121)⟩,⟨⟨(R u79 Z334 79),Z4151,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1256,(R (R Z2164 u108 108) u110 110),Z3322⟩,⟨(R u79 (R u76 Z543 76) 79),(R u79 Z1582 79),Z2488,Z3651⟩,⟨(R u76 Z814 76),Z1772,(R u37 (R u21 Z2716 21) 37),Z3955⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4088,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1103 85),(R u37 Z1974 37),(R u121 Z3039 121)⟩,⟨Z403,Z1341,(R (R Z2219 u108 108) u111 111),Z3424⟩,⟨(R u92 (R u76 Z599 76) 92),Z1614,Z2591,Z3765⟩,⟨Z883,Z1809,Z2806,Z3996⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4108,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1154 u151 151),(R Z2035 u56 56),(R u121 Z3150 121)⟩,⟨Z465,(R u92 (R u76 Z1432 76) 92),(R u46 Z2336 46),Z3493⟩,⟨(R u46 Z684 46),(R u37 (R u1 Z1678 1) 37),Z2630,Z3866⟩,⟨(R Z933 u84 84),Z1848,(R u120 Z2888 120),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4056,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u20 Z992 20),(R u101 Z1892 101),(R u121 Z2930 121)⟩,⟨⟨Z286,Z4134,Z286,Z286⟩,Z1222,Z2086,Z3296⟩,⟨(R u76 Z501 76),(R Z1551 u126 126),(R Z2406 u15 15),Z3610⟩,⟨(R (R Z798 u12 12) u15 15),Z1753,(R u120 Z2674 120),Z3942⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4074,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1060 85),(R u101 Z1935 101),(R u121 Z2974 121)⟩,⟨⟨(R u79 Z346 79),Z4160,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u121 Z1274 121),(R Z2168 u110 110),Z3327⟩,⟨(R u76 Z547 76),(R u79 Z1587 79),Z2541,Z3666⟩,⟨Z818,Z1782,(R u101 (R u85 Z2742 85) 101),Z3983⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4092,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1108 85),(R u101 Z1988 101),(R u92 Z3087 92)⟩,⟨(R u1 Z408 1),Z1358,(R u46 (R u37 Z2278 37) 46),Z3430⟩,⟨(R (R Z640 u5 5) u15 15),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2606,Z3810⟩,⟨(R u20 Z897 20),Z1814,(R Z2829 u56 56),Z4000⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4114,(R u20 Z147 20),(R u20 Z147 20)⟩,(R u85 Z1168 85),(R u120 Z2045 120),Z3211⟩,⟨Z478,(R u92 (R Z1442 u84 84) 92),(R u62 (R u46 Z2343 46) 62),Z3501⟩,⟨(R Z720 u110 110),(R u101 (R u65 Z1704 65) 101),Z2642,Z3899⟩,⟨(R u20 Z943 20),(R Z1865 u108 108),(R u120 Z2902 120),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4060,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R (R u20 Z1010 20) u28 28) u148 148),(R u101 Z1898 101),(R u121 Z2934 121)⟩,⟨⟨Z290,Z4140,Z290,Z290⟩,(R Z1229 u84 84),(R u121 Z2102 121),(R u120 Z3307 120)⟩,⟨Z512,Z1558,(R u46 Z2450 46),Z3632⟩,⟨(R u79 Z805 79),Z1757,(R u120 Z2679 120),Z3947⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4080,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1068 85),(R u37 Z1959 37),(R u121 Z2981 121)⟩,⟨Z372,Z1296,Z2185,Z3372⟩,⟨Z554,Z1592,Z2560,Z3690⟩,⟨(R u21 (R u1 Z836 1) 21),Z1788,(R u62 Z2770 62),Z3987⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4098,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),(R Z2009 u111 111),Z3105⟩,⟨(R u1 Z420 1),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2291 37),Z3449⟩,⟨Z651,(R u92 Z1643 92),(R (R Z2615 u59 59) u179 179),Z3817⟩,⟨Z903,Z1825,(R u120 Z2839 120),Z4004⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4118,(R u20 Z160 20),(R u20 Z160 20)⟩,Z1182,(R u120 Z2049 120),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z483 u12 12),(R u85 Z1475 85),(R u46 Z2347 46),Z3517⟩,⟨(R u79 Z762 79),Z1726,Z2646,Z3904⟩,⟨Z954,(R Z1870 u108 108),(R u120 Z2907 120),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4066,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R (R u20 Z1015 20) u28 28) u148 148),(R u37 Z1906 37),(R u121 Z2938 121)⟩,⟨⟨(R Z298 u69 69),Z4145,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1245 57),Z2117,Z3317⟩,⟨(R (R Z534 u12 12) u15 15),Z1571,(R (R (R Z2484 u108 108) u110 110) u111 111),Z3641⟩,⟨(R u79 (R u76 Z809 76) 79),Z1763,(R u120 Z2690 120),Z3951⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4084,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R u37 Z1970 37),(R u121 Z3028 121)⟩,⟨Z385,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3415⟩,⟨Z558,(R u79 Z1598 79),(R (R Z2567 u58 58) u178 178),Z3742⟩,⟨(R u85 (R u65 Z862 65) 85),Z1799,(R u120 Z2792 120),Z3992⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4104,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1133 21),Z2022,(R u57 Z3117 57)⟩,⟨(R u65 Z449 65),Z1393,(R u46 Z2330 46),Z3473⟩,⟨(R Z669 u69 69),Z1659,(R (R Z2620 u59 59) u179 179),Z3823⟩,⟨Z928,(R (R Z1842 u44 44) u164 164),Z2850,Z4011⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4124,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u20 Z1193 20),Z2055,(R (R Z3237 u59 59) u191 191)⟩,⟨Z491,Z1496,Z2383,Z3524⟩,⟨(R (R u79 Z773 79) u111 111),Z1732,(R u20 Z2651 20),Z3908⟩,⟨Z980,(R u37 Z1879 37),(R u120 Z2911 120),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4053,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z985 u84 84),(R u101 Z1889 101),(R u57 Z2927 57)⟩,⟨⟨(R Z272 u5 5),Z4130,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1216,(R u57 Z2067 57),(R Z3262 u111 111)⟩,⟨(R u76 Z498 76),Z1543,Z2394,Z3559⟩,⟨Z791,Z1750,(R u20 Z2662 20),Z3915⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4071,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1050 21),(R u46 (R u37 Z1913 37) 46),(R u121 Z2943 121)⟩,⟨⟨(R u79 Z335 79),Z4153,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u121 Z1265 121),(R (R Z2165 u108 108) u110 110),Z3323⟩,⟨(R u79 (R u76 Z544 76) 79),Z1583,(R u57 Z2490 57),Z3661⟩,⟨(R u76 Z815 76),Z1773,(R u37 (R u21 Z2719 21) 37),Z3956⟩⟩,⟨⟨⟨Z87,Z4089,Z87,Z87⟩,(R u85 Z1105 85),(R Z1983 u167 167),(R u121 Z3040 121)⟩,⟨Z404,Z1352,(R Z2220 u108 108),Z3425⟩,⟨(R u92 (R u76 Z605 76) 92),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2592,Z3769⟩,⟨(R u20 Z894 20),Z1810,Z2823,Z3997⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4109,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),Z2042,(R Z3155 u126 126)⟩,⟨Z469,(R u92 Z1433 92),(R u62 (R u46 Z2339 46) 62),Z3495⟩,⟨Z705,(R u101 (R u65 Z1692 65) 101),Z2636,Z3868⟩,⟨Z936,Z1851,(R u120 Z2892 120),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4057,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u20 Z995 20),(R u101 Z1894 101),(R u121 Z2931 121)⟩,⟨⟨Z287,Z4135,Z287,Z287⟩,(R u120 Z1223 120),(R u121 Z2093 121),(R u120 Z3298 120)⟩,⟨Z502,Z1553,Z2435,Z3611⟩,⟨(R (R Z799 u12 12) u15 15),Z1754,Z2675,Z3944⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4076,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1061 85),(R u101 Z1938 101),(R u121 Z2975 121)⟩,⟨⟨(R Z349 u69 69),Z4161,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1277 121),(R (R Z2169 u108 108) u110 110),Z3328⟩,⟨(R u76 Z548 76),Z1588,Z2547,Z3668⟩,⟨(R u76 Z821 76),Z1784,(R u101 (R u85 Z2745 85) 101),Z3984⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4093,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),(R u101 Z1996 101),(R u92 Z3091 92)⟩,⟨(R u1 Z414 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u46 (R u37 Z2281 37) 46),Z3441⟩,⟨(R u79 Z645 79),(R u92 Z1633 92),Z2607,Z3811⟩,⟨(R u20 Z898 20),Z1817,(R Z2830 u56 56),Z4001⟩⟩,⟨⟨⟨(R u20 Z151 20),Z4115,(R u20 Z151 20),(R u20 Z151 20)⟩,(R u85 Z1169 85),Z2046,Z3226⟩,⟨Z479,(R u21 Z1458 21),(R u46 Z2344 46),Z3503⟩,⟨(R Z723 u110 110),Z1712,Z2643,Z3901⟩,⟨(R u20 Z944 20),(R Z1866 u108 108),(R u120 Z2903 120),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4062,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R u20 Z1011 20) u28 28) u148 148),(R u101 Z1901 101),(R u121 Z2935 121)⟩,⟨⟨Z291,Z4141,Z291,Z291⟩,Z1235,(R u121 Z2106 121),(R u120 Z3308 120)⟩,⟨Z528,Z1560,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3633⟩,⟨(R u79 Z806 79),Z1758,Z2681,Z3948⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4081,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1069 85),(R u37 Z1960 37),(R u121 Z2982 121)⟩,⟨(R Z375 u136 136),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2188,Z3375⟩,⟨(R u79 Z555 79),(R u79 Z1595 79),(R (R Z2562 u58 58) u178 178),Z3694⟩,⟨(R u21 (R u1 Z842 1) 21),Z1791,(R u62 Z2771 62),Z3988⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4101,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1129,Z2011,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u65 Z434 65),(R u92 Z1369 92),(R u101 Z2320 101),Z3469⟩,⟨(R u79 Z656 79),(R u92 Z1649 92),(R (R Z2616 u59 59) u179 179),Z3818⟩,⟨Z908,Z1831,(R u120 Z2840 120),Z4005⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4119,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u20 Z1187 20),(R u120 Z2051 120),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z486 76),(R u85 Z1487 85),(R u62 (R u46 Z2348 46) 62),Z3519⟩,⟨(R u79 Z764 79),Z1727,Z2647,Z3905⟩,⟨Z956,(R u37 Z1873 37),(R u120 Z2908 120),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4067,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1044 21),(R u46 (R u37 Z1907 37) 46),(R u121 Z2939 121)⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z4147,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,(R u57 Z1248 57),(R u46 Z2124 46),Z3318⟩,⟨(R u79 (R u76 Z539 76) 79),(R Z1574 u15 15),(R (R Z2485 u110 110) u111 111),Z3644⟩,⟨(R u79 (R u76 Z810 76) 79),Z1765,(R Z2697 u84 84),Z3952⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4085,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1077 21),(R u37 Z1971 37),(R u121 Z3036 121)⟩,⟨Z386,(R u92 Z1325 92),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3417⟩,⟨(R u76 Z593 76),(R u79 Z1599 79),Z2588,Z3752⟩,⟨(R u85 (R u65 Z868 65) 85),Z1800,(R u120 Z2795 120),Z3993⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4105,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1140 21),Z2024,(R u57 Z3118 57)⟩,⟨(R u65 Z450 65),(R u92 (R u76 Z1423 76) 92),(R u62 (R u46 Z2332 46) 62),Z3475⟩,⟨Z671,(R u37 (R u1 Z1666 1) 37),Z2625,Z3824⟩,⟨Z929,(R (R Z1843 u44 44) u164 164),Z2851,Z4012⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4125,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u20 Z1194 20),(R u120 Z2056 120),(R Z3258 u111 111)⟩,⟨Z492,Z1529,Z2385,Z3525⟩,⟨(R (R u79 Z774 79) u111 111),Z1734,Z2655,Z3909⟩,⟨Z981,(R u37 Z1880 37),(R u57 Z2923 57),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4054,(R u1 Z9 1),(R u1 Z9 1)⟩,Z988,(R u101 Z1890 101),(R u57 Z2928 57)⟩,⟨⟨Z284,Z4132,Z284,Z284⟩,(R u120 Z1217 120),(R u57 Z2076 57),(R Z3263 u111 111)⟩,⟨(R u76 Z499 76),(R Z1548 u126 126),Z2399,Z3606⟩,⟨Z793,Z1751,(R u20 Z2663 20),Z3917⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4072,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1057 21),(R u101 Z1932 101),(R u121 Z2944 121)⟩,⟨⟨(R u79 Z343 79),Z4156,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1268 121),(R (R Z2166 u108 108) u110 110),Z3325⟩,⟨(R u79 (R u76 Z545 76) 79),(R u79 Z1585 79),Z2511,Z3663⟩,⟨(R u76 Z816 76),Z1774,(R u37 (R u21 Z2720 21) 37),Z3958⟩⟩,⟨⟨⟨Z88,Z4090,Z88,Z88⟩,(R u85 Z1106 85),(R u101 Z1985 101),(R u121 Z3041 121)⟩,⟨Z405,Z1353,(R (R Z2221 u108 108) u111 111),Z3427⟩,⟨(R u92 (R u76 Z608 76) 92),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2593,Z3773⟩,⟨(R u20 Z895 20),Z1811,Z2824,Z3998⟩⟩,⟨⟨⟨Z139,Z4111,Z139,Z139⟩,(R u85 Z1166 85),(R u120 Z2043 120),(R u62 (R u46 Z3166 46) 62)⟩,⟨Z476,(R u92 (R u76 Z1436 76) 92),(R u62 (R u46 Z2341 46) 62),Z3496⟩,⟨Z718,(R u101 (R u65 Z1698 65) 101),Z2639,Z3896⟩,⟨(R u20 Z941 20),Z1854,(R u120 Z2893 120),Z4036⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4058,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u20 Z1001 20),(R u101 Z1895 101),(R u121 Z2932 121)⟩,⟨⟨Z288,Z4136,Z288,Z288⟩,(R u120 Z1224 120),(R u121 Z2096 121),(R u120 Z3299 120)⟩,⟨Z503,Z1554,(R u46 Z2437 46),Z3612⟩,⟨(R (R Z800 u12 12) u15 15),Z1755,Z2676,Z3945⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4078,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1064 85),(R Z1957 u110 110),(R u121 Z2976 121)⟩,⟨⟨Z353,Z4166,Z353,Z353⟩,Z1282,Z2170,Z3351⟩,⟨(R u79 Z550 79),(R u79 Z1589 79),Z2548,Z3670⟩,⟨(R u76 Z822 76),Z1785,(R u101 (R u85 Z2746 85) 101),Z3985⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4094,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1110 85),(R u101 Z1997 101),(R u92 Z3096 92)⟩,⟨(R u1 Z415 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u46 (R u37 Z2284 37) 46),Z3443⟩,⟨(R u79 Z647 79),(R u92 Z1637 92),Z2610,Z3813⟩,⟨(R u20 Z899 20),Z1818,(R u120 Z2837 120),Z4002⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4116,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u85 Z1171 85),(R u120 Z2047 120),Z3227⟩,⟨(R Z480 u12 12),(R u21 Z1462 21),(R u62 (R u46 Z2345 46) 62),Z3505⟩,⟨(R u79 Z753 79),Z1723,Z2644,Z3902⟩,⟨(R u20 Z945 20),(R Z1868 u108 108),(R u120 Z2904 120),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4064,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R u20 Z1013 20) u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121)⟩,⟨⟨Z293,Z4142,Z293,Z293⟩,(R u57 Z1239 57),(R u121 Z2109 121),(R u120 Z3310 120)⟩,⟨Z532,Z1562,(R (R (R Z2482 u108 108) u110 110) u111 111),Z3635⟩,⟨(R u79 Z807 79),Z1760,(R u120 Z2684 120),Z3949⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4082,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1073 85),(R u37 Z1961 37),(R u121 Z3026 121)⟩,⟨(R Z377 u136 136),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3384⟩,⟨(R u79 Z556 79),(R u79 Z1596 79),(R (R Z2563 u58 58) u178 178),Z3701⟩,⟨(R u21 (R u1 Z847 1) 21),Z1796,(R Z2776 u56 56),Z3989⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4102,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1130 21),Z2016,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u65 Z437 65),(R u92 Z1372 92),(R u101 Z2322 101),Z3470⟩,⟨(R u79 Z657 79),(R u92 Z1650 92),(R (R Z2618 u59 59) u179 179),Z3820⟩,⟨Z926,(R (R Z1839 u44 44) u164 164),(R u120 Z2841 120),Z4007⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4121,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u20 Z1188 20),(R u120 Z2053 120),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u76 Z488 76),(R u85 Z1490 85),(R u62 (R u46 Z2349 46) 62),Z3521⟩,⟨(R u79 Z771 79),Z1728,Z2649,Z3906⟩,⟨Z962,(R u37 Z1874 37),(R u120 Z2909 120),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4068,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1045 21),(R u37 Z1908 37),(R u121 Z2940 121)⟩,⟨⟨(R u79 Z331 79),Z4148,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u57 Z1251 57),(R u46 Z2135 46),Z3319⟩,⟨(R u76 Z541 76),(R Z1577 u15 15),(R (R Z2486 u108 108) u111 111),Z3645⟩,⟨(R u79 Z812 79),Z1770,Z2700,Z3953⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4086,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1080 21),(R u37 Z1972 37),(R u121 Z3037 121)⟩,⟨Z400,(R u92 Z1328 92),(R (R Z2217 u108 108) u111 111),Z3418⟩,⟨(R u92 (R u76 Z594 76) 92),Z1601,Z2589,Z3753⟩,⟨(R u85 (R u65 Z873 65) 85),Z1801,Z2798,Z3994⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4106,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1142 21),Z2029,(R u121 Z3143 121)⟩,⟨Z455,(R u92 (R u76 Z1426 76) 92),(R u46 Z2333 46),Z3488⟩,⟨(R u46 Z675 46),(R u37 (R u1 Z1672 1) 37),Z2626,Z3825⟩,⟨(R Z930 u84 84),(R (R Z1844 u44 44) u164 164),Z2858,Z4015⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4126,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1196,(R u120 Z2057 120),Z3259⟩,⟨Z495,Z1532,Z2387,Z3545⟩,⟨(R (R u79 Z775 79) u111 111),Z1735,(R u20 Z2656 20),Z3910⟩,⟨Z982,(R u37 Z1882 37),(R u57 Z2924 57),Z4050⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
