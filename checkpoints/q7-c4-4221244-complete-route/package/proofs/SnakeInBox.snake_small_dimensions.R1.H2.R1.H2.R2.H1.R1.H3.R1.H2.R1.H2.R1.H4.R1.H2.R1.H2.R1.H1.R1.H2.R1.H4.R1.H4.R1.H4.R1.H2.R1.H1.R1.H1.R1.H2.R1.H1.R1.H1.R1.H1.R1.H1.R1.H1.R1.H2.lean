import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1969221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342685) (lf 57349) (lf 57349)) (lf 29140078370853) (lf 106115691372719) (lf 486445941139456036)) (node (node (lf 110512261243017) (lf 10469670940) (lf 110512261243017) (lf 110512261243017)) (lf 385069) (lf 56630687883271) (lf 110016382146554406048989228)) (node (node (lf 810733704834072708) (lf 126455917625396) (lf 810733704834072708) (lf 810733704834072708)) (lf 62125695639569) (lf 14832738501) (lf 8389615675)) (node (node (lf 121506840682645) (lf 123159664394326) (lf 121506840682645) (lf 121506840682645)) (lf 864792845495992488) (lf 8255152219) (lf 3227927))) (node (node (node (lf 2483200005) (lf 3162491) (lf 2483200005) (lf 2483200005)) (lf 99517413499013) (lf 35738356260897) (lf 61029808136231)) (node (node (lf 87420906365063) (lf 109961766567966) (lf 87420906365063) (lf 87420906365063)) (lf 7315234853) (lf 44535120453701) (lf 16040911023)) (node (node (lf 2214797333) (lf 12214730806) (lf 2214797333) (lf 2214797333)) (lf 3959873587) (lf 16040730831) (lf 68726792364093)) (node (node (lf 104464343359642) (lf 138553766936676) (lf 104464343359642) (lf 104464343359642)) (lf 16845856923) (lf 53332555767837) (lf 3326245))) (node (node (node (lf 4764803079) (lf 9664364560) (lf 4764803079) (lf 4764803079)) (lf 88859811120682653817520134) (lf 869299194305118384) (lf 57731273498665)) (node (node (lf 1204243) (lf 688163) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 8560262142083443769480) (lf 2007267)) (node (node (lf 50029859676187) (lf 688195) (lf 50029859676187) (lf 50029859676187)) (lf 32988905898004) (lf 123709085556881) (lf 1024113)) (node (lf 87045020344130017658339344) (lf 95507501207548606221221916) (lf 53332690001999) (lf 3309875))) (node (node (node (lf 40134926082057) (lf 123155503644696) (lf 40134926082057) (lf 40134926082057)) (lf 22542605918217) (lf 46734143692805) (lf 128108474212521)) (node (node (lf 46732801155093) (lf 123156577386536) (lf 46732801155093) (lf 46732801155093)) (lf 11745419407) (lf 1925327) (lf 16443547829)) (node (node (lf 33537051025429) (lf 16913031292) (lf 33537051025429) (lf 33537051025429)) (lf 855785096552530086) (lf 64877494984774) (lf 3318163)) (node (lf 106113677893785) (lf 139100905971885) (lf 1013430876934635680) (lf 3342663)))) (node (node (node (node (lf 9518817198302440767492) (lf 3162467) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528088969221) (lf 12953575599) (lf 130307766132901)) (node (node (lf 24740957921293) (lf 126454307012636) (lf 24740957921293) (lf 24740957921293)) (lf 876603) (lf 127007486189767) (lf 139104127590573)) (node (node (lf 3691241497) (lf 138550545711156) (lf 3691241497) (lf 3691241497)) (lf 106114751766697) (lf 14832738445) (lf 16980599003)) (node (node (lf 8117414157133615890572) (lf 14362214486) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1531963) (lf 8255135771) (lf 3162395))) (node (node (node (lf 10000343173) (lf 3309947) (lf 10000343173) (lf 10000343173)) (lf 1026919682631073957) (lf 4362575905) (lf 4353927054535982366758)) (node (node (lf 927837190414786694) (lf 125354929586206) (lf 927837190414786694) (lf 927837190414786694)) (lf 11879686309) (lf 360328107062231048) (lf 7584211025)) (node (node (lf 119307817394325) (lf 109964048269376) (lf 119307817394325) (lf 119307817394325)) (lf 12148170899) (lf 16040714383) (lf 1139548161054703804)) (node (node (lf 18144022470673) (lf 138553901154406) (lf 18144022470673) (lf 18144022470673)) (lf 35738222026781) (lf 105181121531399715726917660) (lf 3260711))) (node (node (node (lf 11208302727) (lf 85772107743256) (lf 11208302727) (lf 11208302727)) (lf 127005338443943) (lf 869298094524989600) (lf 7584161893)) (node (node (lf 417811) (lf 15435874339) (lf 417811) (lf 417811)) (lf 4228243495) (lf 876621) (lf 2023651)) (node (node (lf 87421711769747) (lf 15033172035) (lf 87421711769747) (lf 87421711769747)) (lf 6936804533563976614036) (lf 1008921229187940496) (lf 8389533761)) (node (lf 87046201075363972785569808) (lf 106115557187741) (lf 12913153249393756454942) (lf 3326269))) (node (node (node (lf 92919001325703) (lf 15771828248) (lf 92919001325703) (lf 92919001325703)) (lf 468400752277372936) (lf 125907840344261) (lf 128108407095464)) (node (node (lf 46732801122309) (lf 15771959336) (lf 46732801122309) (lf 46732801122309)) (lf 16040452239) (lf 1679437) (lf 974903)) (node (node (lf 51129505521685) (lf 125357748158536) (lf 51129505521685) (lf 51129505521685)) (lf 1107989974287311014) (lf 1108004270019068102) (lf 3211529)) (node (lf 123708011454621) (lf 9298023808194401632412) (lf 1013430876934635680) (lf 3260747)))) (node (node (node (node (lf 1204359) (lf 3178861) (lf 1204359) (lf 1204359)) (lf 88255274378863047984037892) (lf 12819325087) (lf 9003074085041039229092)) (node (node (lf 95117487743109) (lf 138548935098396) (lf 95117487743109) (lf 95117487743109)) (lf 1532079) (lf 127008023109831) (lf 1067481769849749676)) (node (node (lf 5838921753) (lf 109963377180726) (lf 5838921753) (lf 5838921753)) (lf 797232803100295312) (lf 5436465223) (lf 16846119099)) (node (node (lf 2080595983) (lf 15033262176) (lf 2080595983) (lf 2080595983)) (lf 8254906427) (lf 16846119067) (lf 3178785))) (node (node (node (lf 13221601413) (lf 85771570872336) (lf 13221601413) (lf 13221601413)) (lf 56628003282983) (lf 106115691421857) (lf 9076870068535266394310)) (node (node (lf 44533509398537) (lf 10604118046) (lf 44533509398537) (lf 44533509398537)) (lf 12684992677) (lf 114912455614661) (lf 7583965233)) (node (node (lf 828750302635262088) (lf 125357211287616) (lf 828750302635262088) (lf 828750302635262088)) (lf 837769598330101906) (lf 62128917192777) (lf 1139544861982818492)) (node (node (lf 53328528793617) (lf 16913358972) (lf 53328528793617) (lf 53328528793617)) (lf 35738221977645) (lf 139103322218701) (lf 3195179))) (node (node (node (lf 891803995215036551) (lf 98966247473176) (lf 891803995215036551) (lf 891803995215036551)) (lf 127005875364007) (lf 811075) (lf 57731139051561)) (node (node (lf 1220629) (lf 98967321215016) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 876635) (lf 2056403)) (node (node (lf 120407194820755) (lf 15435874371) (lf 120407194820755) (lf 120407194820755)) (lf 9002857884217955877012) (lf 981902380672499858) (lf 1729450434148171840)) (node (lf 123705863954589) (lf 139100906021021) (lf 53332690051105) (lf 3350935))) (node (node (node (lf 92918464454789) (lf 10469269532) (lf 92918464454789) (lf 92918464454789)) (lf 101716705222793) (lf 918844288368394372) (lf 1007723)) (node (node (lf 99516339626131) (lf 105565196386356) (lf 99516339626131) (lf 99516339626131)) (lf 26941189333009) (lf 6241755205) (lf 2023655)) (node (node (lf 51131384569877) (lf 14362001492) (lf 51131384569877) (lf 51131384569877)) (lf 101717107974297) (lf 123709622509721) (lf 3211535)) (node (lf 123708011454609) (lf 35738356244511) (lf 15504023779) (lf 3211601)))) (node (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 12819226783) (lf 9003074085041038983332)) (node (node (lf 918828891648401540) (lf 100066161770526) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094042157) (lf 7896134315035445444742) (lf 13503521126143666995278)) (node (node (lf 5838921759) (lf 125356540198966) (lf 5838921759) (lf 5838921759)) (lf 1466419) (lf 5302181903) (lf 68727731888189)) (node (node (lf 3468267126628559306766) (lf 126459138850916) (lf 3468267126628559306766) (lf 3468267126628559306766)) (lf 12819341499) (lf 68725718605909) (lf 3178789))) (node (node (node (lf 7231862348606289805445) (lf 100065222246416) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540203047) (lf 106115557171361) (lf 1908841)) (node (node (lf 6493974569610265067656) (lf 12214255651) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906349229) (lf 8560262142083443769540) (lf 811059)) (node (node (lf 972878685320454280) (lf 12885819456) (lf 972878685320454280) (lf 972878685320454280)) (lf 33538661720085) (lf 123709085573321) (lf 16779231422)) (node (lf 53328528777233) (lf 33538661785629) (lf 1135030266232520908) (lf 3211569))) (node (node (node (lf 40133852209157) (lf 13087473688) (lf 40133852209157) (lf 40133852209157)) (lf 1035923583082487942) (lf 1859779) (lf 7047028777)) (node (node (lf 46732801122323) (lf 13087604776) (lf 46732801122323) (lf 46732801122323)) (lf 12819243183) (lf 1794253) (lf 1728691)) (node (node (lf 981886983952629915) (lf 1925315) (lf 981886983952629915) (lf 981886983952629915)) (lf 3691405351) (lf 5704810516) (lf 3227907)) (node (lf 106113677910161) (lf 106115557073053) (lf 123709890961569) (lf 3293509))) (node (node (node (lf 110512261111941) (lf 105563585773596) (lf 110512261111941) (lf 110512261111941)) (lf 8560081976655523119240) (lf 47834058006599) (lf 1941613)) (node (node (lf 99516339626117) (lf 12080283700) (lf 99516339626117) (lf 99516339626117)) (lf 26941055115281) (lf 14027432133) (lf 16577781943)) (node (node (lf 103914654638235) (lf 876628) (lf 103914654638235) (lf 103914654638235)) (lf 106115288703145) (lf 123159866687640) (lf 3227925)) (node (lf 319523) (lf 11732412989545260630046) (lf 55531981545509) (lf 3195229))))) (node (node (node (node (node (lf 155653) (lf 3211615) (lf 155653) (lf 155653)) (lf 55528357437477) (lf 106115691372703) (lf 468429893160960036)) (node (node (lf 7379382255801213173892) (lf 117658213859356) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 483373) (lf 98531217785703672605851654) (lf 110016824881924623630434348)) (node (node (lf 810733705035423876) (lf 12080472116) (lf 810733705035423876) (lf 810733705035423876)) (lf 91882494649641645491191824) (lf 15906480325) (lf 8255135803)) (node (node (lf 8117288054694580748428) (lf 125358687682646) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 833265998702641304) (lf 6241869851) (lf 3277079))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (lf 125906229502117) (lf 4362592317) (lf 4353927054535982596166)) (node (node (lf 96217938927759) (lf 10603888670) (lf 96217938927759) (lf 96217938927759)) (lf 4094009357) (lf 40136939708425) (lf 16040714415)) (node (node (lf 1677893641) (lf 138550679928886) (lf 1677893641) (lf 1677893641)) (lf 92484965266054652776169490) (lf 14027448463) (lf 563017030879117372)) (node (node (lf 104464343359630) (lf 15435915366) (lf 104464343359630) (lf 104464343359630)) (lf 9224227824150620029082) (lf 68725718556749) (lf 3162407))) (node (node (node (lf 319495) (lf 123154966773776) (lf 319495) (lf 319495)) (lf 88859811120685952352403462) (lf 869299194305118368) (lf 7584161895)) (node (node (lf 172051) (lf 14362001443) (lf 172051) (lf 172051)) (lf 4228259887) (lf 8560262142083443753096) (lf 2007251)) (node (node (lf 10404368998033204142098) (lf 1597524) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103916265447589) (lf 123709085524113) (lf 1024097)) (node (lf 87046201075363972919820312) (lf 95509714830349899919622172) (lf 53332690001951) (lf 3178813))) (node (node (node (lf 79791760533807327459983364) (lf 125354526933016) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 26940786647049) (lf 55531042086981) (lf 128108541542600)) (node (node (lf 29139004465157) (lf 125355600674856) (lf 29139004465157) (lf 29139004465157)) (lf 16040452263) (lf 1794243) (lf 138554908639412)) (node (node (lf 51129237069845) (lf 13422461000) (lf 51129237069845) (lf 51129237069845)) (lf 9076653869361651925158) (lf 1108004270019068102) (lf 3326211)) (node (lf 123705863938201) (lf 139100905971869) (lf 123709823844512) (lf 3162443)))) (node (node (node (node (lf 1106053) (lf 3228003) (lf 1106053) (lf 1106053)) (lf 55528894341157) (lf 12953575583) (lf 134705812644037)) (node (node (lf 9887797121270329483268) (lf 10469859356) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10994736881380318609442) (lf 127008023060679) (lf 130307497500845)) (node (node (lf 5838725145) (lf 105565330604086) (lf 5838725145) (lf 5838725145)) (lf 97318390276241) (lf 15906480269) (lf 16980598971)) (node (node (lf 1302559) (lf 138552827412566) (lf 1302559) (lf 1302559)) (lf 4228358203) (lf 549490837760466970) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3342715) (lf 11074084997) (lf 11074084997)) (lf 1026915284316102788) (lf 4362477601) (lf 131407277777095)) (node (node (lf 927837191354318991) (lf 126454441230366) (lf 927837191354318991) (lf 927837191354318991)) (lf 12685025453) (lf 468414498119122952) (lf 7584210993)) (node (node (lf 119307817394313) (lf 12885590080) (lf 119307817394313) (lf 119307817394313)) (lf 12550856883) (lf 1712209) (lf 1139548161054572732)) (node (node (lf 35736342749213) (lf 917611) (lf 35736342749213) (lf 35736342749213)) (lf 33539064504349) (lf 139103322218715) (lf 3309863))) (node (node (node (lf 13355786375) (lf 86871619387416) (lf 13355786375) (lf 13355786375)) (lf 100616656707719) (lf 1597507) (lf 62129454227497)) (node (node (lf 10403094675) (lf 1925155) (lf 10403094675) (lf 10403094675)) (lf 3154436111) (lf 745551) (lf 2023635)) (node (node (lf 102815008792731) (lf 15033983072) (lf 102815008792731) (lf 102815008792731)) (lf 9002857885867424759972) (lf 14698602707) (lf 925793)) (node (lf 88521357631641) (lf 139101174472891) (lf 1843297) (lf 3162431))) (node (node (node (lf 110511187370119) (lf 10201464856) (lf 110511187370119) (lf 110511187370119)) (lf 468400752277356552) (lf 112713432342661) (lf 893035)) (node (node (lf 83417800140907063963435012) (lf 11275206696) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8781505959783715618958) (lf 5436448837) (lf 7986798679)) (node (node (lf 51131384602653) (lf 126457259802696) (lf 51131384602653) (lf 51131384602653)) (lf 1107989974220161190) (lf 135254427492550) (lf 3326217)) (node (lf 106113677861009) (lf 9298010295745849426076) (lf 1859683) (lf 3293515)))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1597575) (lf 1597575)) (lf 88255274414894044026257412) (lf 105015642808479) (lf 8707908163813707907236)) (node (node (lf 112710479126669) (lf 10603487262) (lf 112710479126669) (lf 112710479126669)) (lf 128655344124076) (lf 118211393151111) (lf 1135037413930401964)) (node (node (lf 5838725139) (lf 12214501430) (lf 5838725139) (lf 5838725139)) (lf 864788446912544912) (lf 6376005711) (lf 2072701)) (node (node (lf 4228112411) (lf 15772418144) (lf 4228112411) (lf 4228112411)) (lf 3959840795) (lf 1126020867820241050) (lf 3211553))) (node (node (node (lf 11074183301) (lf 86871082516496) (lf 11074183301) (lf 11074183301)) (lf 30239321546759) (lf 106115691389105) (lf 9076870068535266394278)) (node (node (lf 2951623176328392572936) (lf 138549069316126) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11611185293) (lf 128107132035271) (lf 4169459615997977296944)) (node (node (lf 972865490711117960) (lf 126456722931776) (lf 972865490711117960) (lf 972865490711117960)) (lf 1482805) (lf 62127843385361) (lf 16846282943)) (node (node (lf 18143888220177) (lf 16912449648) (lf 18143888220177) (lf 18143888220177)) (lf 35738221977629) (lf 123709890863261) (lf 3244331))) (node (node (node (lf 1122313) (lf 100065759117336) (lf 1122313) (lf 1122313)) (lf 127005338427527) (lf 1614019) (lf 7584161865)) (node (node (lf 46730922074131) (lf 100066832859176) (lf 46730922074131) (lf 46730922074131)) (lf 7449468943) (lf 12175328519692063703106) (lf 2056371)) (node (node (lf 120409073901723) (lf 15436636262) (lf 120409073901723) (lf 120409073901723)) (lf 9002857885867424645268) (lf 51132995510293) (lf 3162371)) (node (lf 88521357598865) (lf 106115557138605) (lf 6510321697) (lf 3178821))) (node (node (node (lf 110510650499205) (lf 92369446043676) (lf 110510650499205) (lf 110510650499205)) (lf 128105521225897) (lf 1026930679425286276) (lf 1941739)) (node (node (lf 86321931657349) (lf 12080144436) (lf 86321931657349) (lf 86321931657349)) (lf 62125695688745) (lf 7315497029) (lf 2023639)) (node (node (lf 2213753419977885646860) (lf 15033172052) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 106115288719529) (lf 119311441666201) (lf 3244303)) (node (lf 7084274890716363292816) (lf 35738356211759) (lf 1876069) (lf 3293521)))) (node (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 7084410014100092207262) (lf 1892455)) (node (node (lf 25840603766799) (lf 105563719991326) (lf 25840603766799) (lf 25840603766799)) (lf 7315267629) (lf 8486430125394151096454) (lf 13503521126143666798638)) (node (node (lf 5838921735) (lf 126456051843126) (lf 5838921735) (lf 5838921735)) (lf 3691421747) (lf 7449862223) (lf 8389501021)) (node (node (lf 105014032031887) (lf 15301697636) (lf 105014032031887) (lf 105014032031887)) (lf 12685107355) (lf 51133398294557) (lf 3195173))) (node (node (node (lf 1105927) (lf 105562780467216) (lf 1105927) (lf 1105927)) (lf 56628540137479) (lf 106115557105825) (lf 62129454243941)) (node (node (lf 7674566190327676371080) (lf 12885426211) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 15906218125) (lf 7969930299079227113608) (lf 67078128943154)) (node (node (lf 7969822190145161560200) (lf 138551351017536) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 32988906012708) (lf 123709085573265) (lf 16779165886)) (node (lf 35736342700049) (lf 68723570810925) (lf 1008927827197264028) (lf 3244337))) (node (node (node (lf 22541666230281) (lf 109961363914776) (lf 22541666230281) (lf 22541666230281)) (lf 1035927981531652230) (lf 1613893) (lf 128108608659657)) (node (node (lf 29139004497941) (lf 109962437656616) (lf 29139004497941) (lf 29139004497941)) (lf 11879702671) (lf 1925325) (lf 9224480056518695862450)) (node (node (lf 981886983818403986) (lf 917571) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228309031) (lf 50583239688212) (lf 3252619)) (node (lf 123705863954577) (lf 139101174472877) (lf 123709890896033) (lf 3342661))) (node (node (node (lf 92919001391241) (lf 10469531676) (lf 92919001391241) (lf 92919001391241)) (lf 8560118005452542083208) (lf 56630687899719) (lf 68727060930661)) (node (node (lf 702645114753925252) (lf 117659824472116) (lf 702645114753925252) (lf 702645114753925252)) (lf 62125695672361) (lf 14832771277) (lf 16577650871)) (node (node (lf 86322065875085) (lf 1925204) (lf 86322065875085) (lf 86322065875085)) (lf 106115288703129) (lf 119311374549144) (lf 3277077)) (node (lf 417827) (lf 106115691405495) (lf 57731139018789) (lf 3244381))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 548869) (lf 548869)) (lf 29139809902597) (lf 12953575607) (lf 486445941139210276)) (node (node (lf 7379454313395251101828) (lf 123155772080156) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 876589) (lf 98531217821735768159698950) (lf 110016824868412175078228012)) (node (node (lf 3691192339) (lf 15772057652) (lf 3691192339) (lf 3691192339)) (lf 106114751783081) (lf 13758931085) (lf 13946297033705294348346)) (node (node (lf 8117414157133615939732) (lf 126458199326806) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 864792845495894168) (lf 8255168603) (lf 3293463))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (lf 125906229436549) (lf 35738221944865) (lf 4353927054535982596134)) (node (node (lf 113810124972175) (lf 117658348077086) (lf 113810124972175) (lf 113810124972175)) (lf 7315365933) (lf 44535120453641) (lf 1076488969238724782)) (node (node (lf 17593863929864) (lf 12885450816) (lf 17593863929864) (lf 17593863929864)) (lf 12282405043) (lf 16040714439) (lf 139104127525053)) (node (node (lf 1318945) (lf 15772467302) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 51132995575837) (lf 3211559))) (node (node (node (lf 581639) (lf 9664593936) (lf 581639) (lf 581639)) (lf 100617059377319) (lf 869299194305052832) (lf 7047274569)) (node (node (lf 3422724115) (lf 15033172003) (lf 3422724115) (lf 3422724115)) (lf 3288719375) (lf 647245) (lf 2007219)) (node (node (lf 10404369013426366930962) (lf 14362001475) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 101716973625493) (lf 941365585509941392) (lf 1024065)) (node (lf 87046201075363972919820304) (lf 95509714830349899516968988) (lf 52232909938719) (lf 3244349))) (node (node (node (lf 84122371432583) (lf 126454038577176) (lf 84122371432583) (lf 84122371432583)) (lf 468400752277372964) (lf 55531042021381) (lf 128108541542568)) (node (node (lf 46731190509573) (lf 126455112319016) (lf 46731190509573) (lf 46731190509573)) (lf 12819226767) (lf 1925339) (lf 974951)) (node (node (lf 51131384569883) (lf 117661166649416) (lf 51131384569883) (lf 51131384569883)) (lf 1107989974287311026) (lf 118761685926086) (lf 3350935)) (node (lf 106113677893777) (lf 139100905906333) (lf 123709823778976) (lf 3195211)))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 105015911309471) (lf 128108474179749)) (node (node (lf 9887797121271134789636) (lf 15771861020) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 1433773) (lf 118210990497927) (lf 139104127393965)) (node (node (lf 3691192327) (lf 12214362166) (lf 3691192327) (lf 3691192327)) (lf 106114751766673) (lf 8707854109071898083468) (lf 2056411)) (node (node (lf 2214846491) (lf 125359358771296) (lf 2214846491) (lf 2214846491)) (lf 4094124083) (lf 14832853147) (lf 3277083))) (node (node (node (lf 13221568645) (lf 3342721) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 292768064666468384) (lf 131407277777063)) (node (node (lf 927837191354310790) (lf 10604077086) (lf 927837191354310790) (lf 927837191354310790)) (lf 11879686285) (lf 468418346611163144) (lf 7584194609)) (node (node (lf 119309428072601) (lf 117660629778496) (lf 119309428072601) (lf 119309428072601)) (lf 12282388627) (lf 62127843434569) (lf 1139548160517701820)) (node (node (lf 53328528793629) (lf 1925232) (lf 53328528793629) (lf 53328528793629)) (lf 68723570860085) (lf 123709890977949) (lf 3326247))) (node (node (node (lf 11208351879) (lf 10200834072) (lf 11208351879) (lf 11208351879)) (lf 127005875314855) (lf 565315) (lf 7047258185)) (node (node (lf 12013756563) (lf 917539) (lf 12013756563) (lf 12013756563)) (lf 7449468967) (lf 876623) (lf 2023603)) (node (node (lf 120407194837147) (lf 15301640259) (lf 120407194837147) (lf 120407194837147)) (lf 9002857885867424759956) (lf 14430134419) (lf 925761)) (node (lf 88521357631633) (lf 103916399665309) (lf 53332690051153) (lf 3211583))) (node (node (node (lf 110512261111943) (lf 138548666662936) (lf 110512261111943) (lf 110512261111943)) (lf 101716168335525) (lf 125907571875973) (lf 909419)) (node (node (lf 86321931657363) (lf 138549740404776) (lf 86321931657363) (lf 86321931657363)) (lf 1450033) (lf 6241787981) (lf 7986798647)) (node (node (lf 33537050976269) (lf 13422690376) (lf 33537050976269) (lf 33537050976269)) (lf 106115288719541) (lf 135254360342726) (lf 3178765)) (node (lf 123705863905425) (lf 1564735) (lf 6913040483) (lf 3342667)))) (node (node (node (node (lf 1597587) (lf 3309933) (lf 1597587) (lf 1597587)) (lf 99517413531813) (lf 12819292335) (lf 9003056068993060733092)) (node (node (lf 95118293049477) (lf 92369580261406) (lf 95118293049477) (lf 95118293049477)) (lf 1417261) (lf 127007486173319) (lf 1957999)) (node (node (lf 5838921747) (lf 117659958689846) (lf 5838921747) (lf 5838921747)) (lf 864788446912512144) (lf 6375989319) (lf 8389615709)) (node (node (lf 4228112399) (lf 15033303136) (lf 4228112399) (lf 4228112399)) (lf 8254873627) (lf 1810525) (lf 3244321))) (node (node (node (lf 13221666949) (lf 92368640737296) (lf 13221666949) (lf 13221666949)) (lf 56628540153895) (lf 106115691323553) (lf 9076843046387410583718)) (node (node (lf 2951695233922430500872) (lf 11274616867) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 15906218149) (lf 114912455614601) (lf 1007715)) (node (node (lf 972878685320454292) (lf 12885778496) (lf 972878685320454292) (lf 972878685320454292)) (lf 33538661834773) (lf 101553901283135817486237712) (lf 16779231470)) (node (lf 35736342732825) (lf 68723839311925) (lf 139103322218653) (lf 3309867))) (node (node (node (lf 40134925950983) (lf 105563317338136) (lf 40134925950983) (lf 40134925950983)) (lf 127005875298439) (lf 1630403) (lf 7584161833)) (node (node (lf 29139004465171) (lf 105564391079976) (lf 29139004465171) (lf 29139004465171)) (lf 4058562945784431820814) (lf 1695949) (lf 1859795)) (node (node (lf 837756402579759250) (lf 1925187) (lf 837756402579759250) (lf 837756402579759250)) (lf 1499191) (lf 6174711876) (lf 3187075)) (node (lf 106113677910169) (lf 106115557138589) (lf 436900847076114464) (lf 3227973))) (node (node (node (lf 92919001325701) (lf 98966515908636) (lf 92919001325701) (lf 92919001325701)) (lf 6789194545579406164104) (lf 1026932878448541828) (lf 1958123)) (node (node (lf 99516339658901) (lf 13087703092) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622097) (lf 5167947789) (lf 2023607)) (node (node (lf 3394471143134332141580) (lf 15301640276) (lf 3394471143134332141580) (lf 3394471143134332141580)) (lf 106115288719513) (lf 123709622395033) (lf 3326223)) (node (lf 8264866511433774596240) (lf 35738356146207) (lf 59930162520133) (lf 3342673)))) (node (node (node (node (lf 4630585349) (lf 3342703) (lf 4630585349) (lf 4630585349)) (lf 125906229469349) (lf 1581121) (lf 61029808365639)) (node (node (lf 9961593105863934074886) (lf 10603749406) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4094009381) (lf 8486466157489704943750) (lf 13503516619794991923246)) (node (node (lf 10256632915856673882118) (lf 12214689846) (lf 10256632915856673882118) (lf 10256632915856673882118)) (lf 3959857203) (lf 6375989263) (lf 8389500989)) (node (node (lf 855771900802187406) (lf 15772450916) (lf 855771900802187406) (lf 855771900802187406)) (lf 12819325083) (lf 53332555767885) (lf 3260709))) (node (node (node (lf 73735) (lf 9664225296) (lf 73735) (lf 73735)) (lf 88858040197222780681601030) (lf 106115288670369) (lf 7047274597)) (node (node (lf 7674638256168252850312) (lf 1597475) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8707709976289488437388) (lf 8560226109437932765320) (lf 2023669)) (node (node (lf 1269787) (lf 13422362691) (lf 1269787) (lf 1269787)) (lf 32988906012692) (lf 123709085556937) (lf 16510730430)) (node (lf 53328528744465) (lf 68723570810909) (lf 1135028616763637916) (lf 3162419))) (node (node (node (lf 40133852274697) (lf 10201235480) (lf 40133852274697) (lf 40133852274697)) (lf 1384489) (lf 46734412161093) (lf 128108608659625)) (node (node (lf 46731190542357) (lf 11274977320) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 1695939) (lf 16980549861)) (node (node (lf 981886983952621714) (lf 1597552) (lf 981886983952621714) (lf 981886983952621714)) (lf 531458844581576742) (lf 1761367) (lf 3260675)) (node (lf 123708011454623) (lf 139101174472861) (lf 123709622460577) (lf 3162439))) (node (node (node (lf 110511187435657) (lf 13087506460) (lf 110511187435657) (lf 110511187435657)) (lf 8560118009301034123400) (lf 47833655336967) (lf 62129722662957)) (node (node (lf 810733705035423890) (lf 123157382692916) (lf 810733705035423890) (lf 810733705035423890)) (lf 35737416572945) (lf 15906513101) (lf 2056315)) (node (node (lf 103914386186389) (lf 917588) (lf 103914386186389) (lf 103914386186389)) (lf 101716973658265) (lf 1794139) (lf 3293461)) (node (lf 811043) (lf 106115691405471) (lf 59930162274341) (lf 3277149))))) (node (node (node (node (node (lf 155655) (lf 3342687) (lf 155655) (lf 155655)) (lf 55528894308389) (lf 106115691307167) (lf 130307497681061)) (node (node (lf 7379454317793297612932) (lf 125354795368476) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 483375) (lf 118211393167559) (lf 139104127590605)) (node (node (lf 5838675987) (lf 12080513076) (lf 5838675987) (lf 5838675987)) (lf 106114751783057) (lf 15906611405) (lf 2072827)) (node (node (lf 8117414155484147122316) (lf 15772336214) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 864792845361676440) (lf 6376087579) (lf 3326231))) (node (node (node (lf 9463472261) (lf 3277179) (lf 9463472261) (lf 9463472261)) (lf 810742502202318980) (lf 4362575921) (lf 4353900032388126785574)) (node (node (lf 96217938911367) (lf 123155906297886) (lf 96217938911367) (lf 96217938911367)) (lf 3984766962290204639244) (lf 468418346611163204) (lf 7584211053)) (node (node (lf 88520954912905) (lf 13087801408) (lf 88520954912905) (lf 88520954912905)) (lf 12550840499) (lf 13893165199) (lf 1139548161054703836)) (node (node (lf 18144022470681) (lf 15435956326) (lf 18144022470681) (lf 18144022470681)) (lf 35738222026805) (lf 68725718556701) (lf 3227943))) (node (node (node (lf 4765048839) (lf 138548129792016) (lf 4765048839) (lf 4765048839)) (lf 96218610196615) (lf 869299194036617376) (lf 7047274537)) (node (node (lf 221203) (lf 15301640227) (lf 221203) (lf 221203)) (lf 7449485359) (lf 745549) (lf 2056439)) (node (node (lf 10404369013426501148690) (lf 14362894422) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 103915996881045) (lf 1008921229322158224) (lf 8389533793)) (node (lf 87046201075363972919787536) (lf 106115557187765) (lf 52232641437727) (lf 3309885))) (node (node (node (lf 110510650499207) (lf 10201423896) (lf 110510650499207) (lf 110510650499207)) (lf 468396903785332744) (lf 97926681079912863791333380) (lf 128108541313192)) (node (node (lf 46732801187861) (lf 11275165736) (lf 46732801187861) (lf 46732801187861)) (lf 16040583343) (lf 1053962173398220994) (lf 974935)) (node (node (lf 33537319477269) (lf 123158724870216) (lf 33537319477269) (lf 33537319477269)) (lf 1107986675685277862) (lf 135254427492562) (lf 3178761)) (node (lf 123705863938193) (lf 7084401006900703232156) (lf 123709555343520) (lf 3244363)))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 1597573) (lf 1597573)) (lf 88253503491431971867082756) (lf 12819325111) (lf 9003074085041039229124)) (node (node (lf 86321394720901) (lf 10469900316) (lf 86321394720901) (lf 86321394720901)) (lf 1532077) (lf 127007083520135) (lf 1135037413930598572)) (node (node (lf 5838675975) (lf 13087719478) (lf 5838675975) (lf 5838675975)) (lf 106114751733905) (lf 1695823) (lf 2056379)) (node (node (lf 6375612447) (lf 126458870415456) (lf 6375612447) (lf 6375612447)) (lf 8254890043) (lf 14698569883) (lf 3326235))) (node (node (node (lf 11074117765) (lf 83572547584016) (lf 11074117765) (lf 11074117765)) (lf 30239724216359) (lf 106115691421873) (lf 131407143297191)) (node (node (lf 1187857) (lf 15771877406) (lf 1187857) (lf 1187857)) (lf 15906250925) (lf 468418346611146760) (lf 62129722499121)) (node (node (lf 119309428007049) (lf 123158187999296) (lf 119309428007049) (lf 119309428007049)) (lf 12550824083) (lf 62127843418185) (lf 9335178535360133824700)) (node (node (lf 35736342749201) (lf 16912449643) (lf 35736342749201) (lf 35736342749201)) (lf 68723570860061) (lf 139103053766813) (lf 3162411))) (node (node (node (lf 13356032135) (lf 92369177608216) (lf 13356032135) (lf 13356032135)) (lf 127004935774343) (lf 581699) (lf 7047258153)) (node (node (lf 14161240211) (lf 16912449571) (lf 14161240211) (lf 14161240211)) (lf 4228243471) (lf 745539) (lf 2056419)) (node (node (lf 120407060603027) (lf 15302418532) (lf 120407060603027) (lf 120407060603027)) (lf 9002839869819446395028) (lf 14698569875) (lf 794689)) (node (lf 106113677910173) (lf 139100906021045) (lf 6510338141) (lf 3244351))) (node (node (node (lf 84122371432581) (lf 86871887822876) (lf 84122371432581) (lf 84122371432581)) (lf 128105521160359) (lf 125907840311429) (lf 876643)) (node (node (lf 99516071190675) (lf 100067638165556) (lf 99516071190675) (lf 99516071190675)) (lf 35737416622121) (lf 7315529805) (lf 7986667575)) (node (node (lf 51129237020685) (lf 138551887888456) (lf 51129237020685) (lf 51129237020685)) (lf 101717107974313) (lf 123709622509769) (lf 3244301)) (node (lf 123708011454617) (lf 35738356244535) (lf 106993846205060452603936802) (lf 3178833)))) (node (node (node (node (lf 106662426886276) (lf 3342701) (lf 106662426886276) (lf 106662426886276)) (lf 95119098552453) (lf 12819292319) (lf 9003074083391570215076)) (node (node (lf 774704907479523460) (lf 98966650126366) (lf 774704907479523460) (lf 774704907479523460)) (lf 3288703013) (lf 127008023044231) (lf 62129856897071)) (node (node (lf 5838725127) (lf 123157516910646) (lf 5838725127) (lf 5838725127)) (lf 864788446778294416) (lf 7449731143) (lf 8389615677)) (node (node (lf 6375596047) (lf 138553498501216) (lf 6375596047) (lf 6375596047)) (lf 4501284810151336230938) (lf 53332555817045) (lf 3326241))) (node (node (node (lf 13221798021) (lf 98965710602256) (lf 13221798021) (lf 13221798021)) (lf 56627600613383) (lf 106115557171377) (lf 9076870067985174806694)) (node (node (lf 2951695242168969052172) (lf 12080021539) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 12684992653) (lf 128107668971721) (lf 1007667)) (node (node (lf 972878684850651272) (lf 15772155968) (lf 972878684850651272) (lf 972878684850651272)) (lf 29140480991253) (lf 101553901350691461298487312) (lf 137455464202430)) (node (lf 35736342732817) (lf 35738221912093) (lf 139103053652125) (lf 3326251))) (node (node (node (lf 22541666164741) (lf 10201096216) (lf 22541666164741) (lf 22541666164741)) (lf 819750800968704134) (lf 1728707) (lf 62129453998121)) (node (node (lf 46731190509587) (lf 11274838056) (lf 46731190509587) (lf 46731190509587)) (lf 11879702695) (lf 1679555) (lf 1859763)) (node (node (lf 981871590655615122) (lf 1597547) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228309043) (lf 6174711828) (lf 3195139)) (node (lf 123705863954585) (lf 139101174472885) (lf 123709890961617) (lf 3260741))) (node (node (node (lf 110511187370117) (lf 100066027552796) (lf 110511187370117) (lf 110511187370117)) (lf 8560118009301034123428) (lf 1630279) (lf 2056427)) (node (node (lf 99516071190661) (lf 109963242962996) (lf 99516071190661) (lf 99516071190661)) (lf 35737416605737) (lf 7315628109) (lf 16577781975)) (node (node (lf 88521223397525) (lf 15435874388) (lf 88521223397525) (lf 88521223397525)) (lf 101717107875993) (lf 123159866687688) (lf 3178773)) (node (lf 303139) (lf 11732417495893935570990) (lf 59930162520101) (lf 3178845)))) (node (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (lf 125905424130181) (lf 35738356260913) (lf 56631493189671)) (node (node (lf 9961593105864873598982) (lf 13087522846) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3020201997) (lf 1646665) (lf 16040911055)) (node (node (lf 1253401) (lf 15772074038) (lf 1253401) (lf 1253401)) (lf 3557187603) (lf 14027448519) (lf 8389369917)) (node (node (lf 87971601793166) (lf 15301738596) (lf 87971601793166) (lf 87971601793166)) (lf 12550824091) (lf 68725987057749) (lf 3309861))) (node (node (node (lf 2617319431) (lf 109960827043856) (lf 2617319431) (lf 2617319431)) (lf 88859811084653856798556166) (lf 7121298999747529801888) (lf 57731273498697)) (node (node (lf 7674638256168252833928) (lf 13422362659) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 8560262138234951729288) (lf 2056437)) (node (node (lf 32437673631771) (lf 13423370312) (lf 32437673631771) (lf 32437673631771)) (lf 29140413874196) (lf 114912724066449) (lf 137455464202430)) (node (lf 53330676293657) (lf 68723570745373) (lf 53332690034775) (lf 3277107))) (node (node (node (lf 40134926016521) (lf 117657945423896) (lf 40134926016521) (lf 40134926016521)) (lf 26940786663461) (lf 55531042054213) (lf 128108608430249)) (node (node (lf 46730922074117) (lf 117659019165736) (lf 46730922074117) (lf 46730922074117)) (lf 12819226791) (lf 1794255) (lf 16980549813)) (node (node (lf 1286173) (lf 16912449603) (lf 1286173) (lf 1286173)) (lf 105015777091763) (lf 6376054855) (lf 3293443)) (node (lf 88521223381137) (lf 103915996946589) (lf 123709823844560) (lf 3227975))) (node (node (node (lf 110512261177481) (lf 109961632350236) (lf 110512261177481) (lf 110512261177481)) (lf 8560118009301034107016) (lf 56630687948871) (lf 68726792429613)) (node (node (lf 810731505810817156) (lf 125356405981236) (lf 810731505810817156) (lf 810731505810817156)) (lf 62126769446953) (lf 14027432077) (lf 8389615707)) (node (node (lf 103914654638229) (lf 16912449620) (lf 103914654638229) (lf 103914654638229)) (lf 106115288604825) (lf 6376104027) (lf 3211543)) (node (lf 1351717) (lf 12953575611) (lf 486445941139456068) (lf 3293533))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1582382c6710e09 0x17042b049b588f6 0x190c49049b788fe 0x1b341b449b99236) (w 0x1b141a9436186c2 0xc941b243498692 0xffc204829286d3 0x1cc435f872c9377)) (q (w 0xc6c070833c8e5b 0xf541bd834c8e63 0x26fe3798562937b 0x105439b82e306d5) (w 0x1cb41e883e50526 0x184c36086189383 0x186617480a88c27 0x270e36686d70c65))) (q (q (w 0x1cd439d86f50835 0x1b2c3688734938b 0x5dc0658154938f 0x272637985668197) (w 0x15962b286cb0ad5 0x22ca2b5c81b0f51 0x1ea64cb893b03ba 0x23524e5c1d70271)) (q (w 0xa4a4e6c37d06f6 0x4e2203c3fd080e 0x17b431149cf83aa 0x274e383872a93a3) (w 0x27560f781d5114d 0x274a4ebc3d713a5 0x276e1eb89d98dbe 0x277638383e10e55)))) (q (q (q (w 0x277e4b9857512c5 0x27864b385731301 0x27842b8857512c9 0x278e205873893c3) (w 0xd924f2c41706c1 0x24c24f3c6f5082e 0x27a646a89290cc2 0x27ae46a83771215)) (q (w 0x27ac1ba837f11a5 0x213c1b9885493d7 0x51a4f6c9eb10a6 0x51a2c4c589072a) (w 0x279c48549ef850e 0x27ce245856893e3 0x2734427837910a9 0x24a42ba892e93eb))) (q (q (w 0x22842ba88a693ef 0x27ee383872893f3 0x21ba4fec48d0ac9 0x1dfc08e49ff83c2) (w 0x2806366834c8eff 0x26ea501c3090525 0xb2c1ae4a0592f6 0x72c0cf42cf859e)) (q (w 0x21fc2ba8884940f 0x282e18d833e9413 0x23423b0c7610f09 0x1e164e688f106fe) (w 0x134c3da88050fd5 0xf5c3954a0d8516 0x111a508c6df141f 0x1eda509c1d50816))))) (q (q (q (q (w 0xd923dbc28b0eca 0x92c1b04a158dea 0x286620581a2942f 0xf5c10a89bb0881) (w 0x287620284429437 0x1caa50fc6b90c05 0xa4a510c3e30dbe 0x207c3c04a238e16)) (q (w 0x23441bb88ee8f03 0xdf41b888d2944b 0xddc43b4a25944a 0x13e42604a2790e6) (w 0x1d943c34a29897e 0x28ae15482928f0f 0x28b62b486c30e55 0x28be435864910c5))) (q (q (w 0x5a518c7071441 0xf8c1a64a33865a 0x28de1228360946b 0x23c2207c40f0525) (w 0x24b251cc8fd03de 0x24ba51dc98103de 0x229a51ec1e303c2 0x1cb251fc1e30396)) (q (w 0x1b641b34a418cf2 0x1c242c94a438d96 0x291e37a8366948b 0x179a3dac7b50515) (w 0x16342f14a4983ae 0x197c127827c9497 0x293e2da8a20949b 0xd9a189c2a90625)))) (q (q (q (w 0x93437c848f1466 0x9ec20a83129467 0x1c9a189c36104fa 0x27064e08a518d8a) (w 0x294e2a7814f0b25 0x9fa52ac74d10d5 0x286252bc309042a 0x227c00b4a1983ba)) (q (w 0x296637d8366913f 0x28d619286df1469 0x296e0f083dd0891 0x4ea52ec07d0265) (w 0x1c1c39a4a5f81e6 0x20be02f882e94c3 0x1ecc531c81f0eb1 0xad43494a658012))) (q (q (w 0xa4a533c60f0c2a 0x1f9a534c3cf07c2 0x298e269800914c6 0xcea535c6d30e7d) (w 0x207c3f34a6d8636 0x29c6343860e94df 0xd72539c6870c21 0xf941494a758636)) (q (w 0x1d943b14a7787a2 0x1d9619586da8ec7 0x192c53cc20704c9 0x29ee19582928c97) (w 0x155a53ec7090db5 0x2a062d08a7f81ce 0x2a0e10386510c05 0x24a2542c3fb0885)))))) (q (q (q (q (q (w 0x1582543c93108be 0x1c3c14946ef8dde 0x111c1ec84069513 0x1552545c1cf0892) (w 0x37443a4a8d88be 0x2a460e78442951f 0x1d663ad87590011 0x1d6e16f82d70881)) (q (w 0x2a4e47b845f11fd 0x2a5648c845f1221 0x2a5e1288a7b06c9 0xd2a239c03708e5) (w 0x9241494a99864a 0x2a760708a0a9537 0x2a62532ca650515 0x116c30a4a9f8446))) (q (q (w 0x14c42534aa183fe 0x1ece3d9828a8a63 0x134a551c6b906b9 0xf1c14947e78fce) (w 0xf7c1e68292954b 0x2a9e49b8879079b 0x2aa6386814d0b25 0x21fa555c2ff0c95)) (q (w 0xac41a64aad81ba 0x2ac6070833e955f 0xcc2547c0e1151d 0x17441a4331819a) (w 0x1a243084ab380c2 0x2ade22d8558956b 0x1d4e3aa87530011 0x1cda3aac1490341)))) (q (q (q (w 0x19dc5444ab9880a 0x7dc0fd8ab09513 0x81c30a89309577 0x1c1c39b4abd83fe) (w 0x2b060858898957f 0x23523c4c8230f11 0xcf2561c90b049a 0x2b1e1de8ac581ce)) (q (w 0x1552564c0d10aad 0xe7c36d4acb950e 0x14c09843a18742 0x2b3e17080a8959b) (w 0x21e2568c0810275 0xf4c5524ad3877a 0xfa615883e8954b 0x2b5619f86b90c01))) (q (q (w 0x195e030865704d1 0x111c22183071549 0x110c34489ba95af 0x2b6638383d70e52) (w 0x110c224830d1375 0x2b7636b861695b7 0x1ca436982a90695 0x169c2ab4adf855e)) (q (w 0x4fc0a08a0c95c3 0x2b96350829295c7 0x110c16e82ab0621 0xf241494ae7888e) (w 0x2ba622384430556 0x1562575c54b0ac5 0xaa41a44aed88be 0x101439c4aef8892))))) (q (q (q (q (w 0x20fa579c6fb15e3 0x2a9257ac06100b6 0xa4a57bc3d71362 0x156257cc3c907b2) (w 0x27c444d4afb950e 0x8ac1a549f18216 0xd9a57ec28f064e 0x17c43194aff809e)) (q (w 0x2c0e16f82589603 0x2c0a582c0490271 0x15a41b3836515fe 0x11242008af88ad3) (w 0x1a9c3914b03888e 0x16c429e85e8960f 0x127c54985589613 0x297e03b8a5e9617))) (q (q (w 0x4d2586c40b112d 0xfa2587c1390052 0xfa61a7834d0732 0x12ba588c0f50691) (w 0xb5c2234b138a66 0xf4c5528407162b 0x11241868406962f 0x28c1754b198886)) (q (w 0x2a9458b8407060e 0xd32175cb1907a6 0x3443958b178da6 0x2c6e2aa85590b2a) (w 0x176434882af0891 0x2c76394872b0a0e 0x2c7e37a840506c5 0xda2590c14b0309)))) (q (q (q (w 0xb645154b238dea 0xd341a983271457 0xf4c4dd43538892 0x2c9e0168614964b) (w 0x1bc431b86cf0e6d 0x1b0436b834a9653 0x2cb637886349657 0x2cbe36086d7069d)) (q (w 0x111c598c2dd0e6d 0x13f42f44b339376 0x1d8e3b18008966b 0x110a59bc2af0c2d) (w 0xd8a59cc3a507da 0x267a58ac401162a 0xd9a59dc6550c9e 0x4644584b3d84aa))) (q (q (w 0x28c0d14b3f9242 0x103e20a840e9683 0x1cdc5a1c2e306c5 0x2d1637a8707082a) (w 0xc941b482df06cd 0x2d1e2f6862485bf 0xd3a5a4c6f906d1 0xbf44224aaf955e)) (q (w 0x11ec4994b4b85fe 0x2d3e16b8360969b 0x189a5a8c40f06d1 0x2d5623d8b538bda) (w 0x2d425abc5a70aa9 0x1bac5aa4b518dea 0x2c8e2028b2296ab 0x2d661928b4514d1))))))) (q (q (q (q (q (q (w 0x2d6e42383011365 0x2d76420830112f9 0x2d7e0ee8407088d 0x2d86008800b01f5) (w 0x2a225b1c6f5157d 0xf2c1494b6585ba 0x39c5704b6787b6 0xa3414883ea96d3)) (q (w 0x2d9c16e8abe87d7 0x10045a7844696d7 0x2db62018360969f 0x1f525b7c2af0c21) (w 0x29be23384d314de 0x1d145b8c74d1365 0x196432a896c96e7 0x2dde19289e696eb))) (q (q (w 0x2de645981191245 0x2dee39386cf0c2d 0x2a2414984110e71 0x1b4c339872896fb) (w 0xf5c221834d06a6 0x1cec363873c86a7 0x22ac08c891a8e77 0x223c57089b28e7b)) (q (w 0x25bc22f89a096ff 0xbc159822a9703 0x186629486189707 0x1272567c04d159d) (w 0x19d4352449d88aa 0x126e22a849a8d4b 0x154224cc4550931 0x114c23a455188ae)))) (q (q (q (w 0x11c6229847088eb 0x1a4a348c6730d21 0x19cc34746938ce6 0x11ce22984728d1f) (w 0x2c8a198c39f0661 0xdc45bb439f86da 0x26f607a89bc970b 0x1a0a342c66b0d09)) (q (w 0x19ac34046838cd6 0x9060fc82408d03 0x90a11ec1f90479 0x7e411f424383f2) (w 0xc8e0fd8322847f 0x1212233c44d08cd 0x113c2414485889e 0x83e0fb820e8907))) (q (q (w 0x1a7234dc66d0d35 0x19b434c469d8cda 0x17be33785ee8d33 0x84a108c1f70421) (w 0x1b7c4ee421383ee 0x2e1e2b789fc93bb 0x295a526c06d1499 0x1b745394a5786f2)) (q (w 0x2ad636e8ab494e7 0x26d25aac63f16a9 0x1bac4db49b58dd6 0x2dee36e8b7a936f) (w 0x2a5a56fc3e115bd 0x4444f84a978df2 0x2c660ec8b1893e3 0x18a2519c4551465))))) (q (q (q (q (w 0x7641754b898dd6 0x2b6636e8ad885d7 0x2c6a4e0c7071381 0x1d7c0044b1b8dbe) (w 0x1d5e3ab80088ebf 0xa2a004c75d0011 0x1ec4145475d8f5e 0x1ebe3df83228517)) (q (w 0xc8a3d8c7c10645 0x1f8c26943238f7a 0x1efe3f284d28f7b 0x134a3e0c7e909a5) (w 0x1fb426947e38fd6 0x1f9640585ee89a7 0x17ba3f4c80f0bdd 0x20242f747eb901a))) (q (q (w 0x1fb641387048bdf 0x1c12404c82b0e09 0x2084382480b9052 0x1f2e41187ca8e0b) (w 0x1f723d1c8230f45 0x208c3ae47dd9046 0xc8e41183228ebb 0x17ba3dec8230f79)) (q (w 0x208c38245ef9046 0x1e6e412879a8e0b 0x1d5a3fcc8250ff1 0x20941454757904a) (w 0x1efe41287be8517 0x1e9a3bcc81f0ef1 0x207c3ea47a7903e 0x1f7e40f87de8fab)))) (q (q (q (w 0x1e723f2c81f0fc9 0x206c3eb479d9036 0x2640d80088faf 0x1df23e0c81b0f81) (w 0x20143ec477d900a 0x1fce40287f28fb3 0x1d7a3ffc8050ffd 0x20143f1475f900a)) (q (w 0x1dd63e887748fc7 0x1e3a3d0c7d10f41 0x1f443d6478f8fa2 0x1dae3e8876a8f5b) (w 0x1e5a3e4c7d10f91 0x256400b47978fa2 0x137626e80168fa3 0x5a22bc457002d))) (q (q (w 0x22f400b445388a6 0x20364ab8016900b 0x5a225c44b002d 0x116400b445588aa) (w 0x135e26b801688b3 0x5a271c4e3002d 0x253c00b480f91b2 0x207e49f80169037)) (q (w 0x5a410c943002d 0x258400b4823924e 0x209e4ae8016904b 0x5a414c947002d) (w 0x254c00b482b921e 0x216642c8016917b 0x5a46cc94b002d 0x21f400b48f591ea)))))) (q (q (q (q (q (w 0x5600a84e6802f 0x139a007c00f09cd 0x7f43f440138026 0x1fa60fe87ea89cf) (w 0x1f922f7c1fd0bdd 0x1b7c56f47e583fa 0x21f654b83608fd7 0x286a487c42f16d5)) (q (w 0x1bec2b4492786f2 0x24fe37a89c08ad3 0x18124a1c20715a9 0x287c19d4947840e) (w 0xed4448494b840e 0xc74532494f8766 0x1be431a4953863e 0xae43954957849a))) (q (q (w 0xc6c19e49598d22 0x874194834e92bb 0x27062078a1492c3 0x240250dc0e70ab1) (w 0x106a50fc8f708f6 0x1c1c530873905ce 0x2a5e08c89208837 0x2b56483864911fd)) (q (w 0x2b7e48c86491241 0x25a6324865312d1 0x2dae4d086491365 0x2e2e31e8649134d) (w 0x9aa4acc9590e4d 0xaac5b24b8d80b6 0x111c22187390e76 0x111a155c6f30816)))) (q (q (q (w 0x2d9c4878b658812 0xcc1a5490f8886 0xa4c57e8327171f 0x112422187eb05b2) (w 0x2e0c0c44afd86a6 0x3742ad4b918692 0x141c15a86909727 0x1ca4395834b172b)) (q (w 0x288a5cbc6c70d9a 0x288e396872b055e 0x2e66118823714c9 0x2bf25cdc7070e71) (w 0x8aa57ec3d70dbe 0xd2c1a68033056a 0x2e76396872b0da6 0xc1e18683070525))) (q (q (w 0x2d1a063c0c70285 0x7dc1324143846a 0x247c1834b9f83f2 0x3742ab4ba19072) (w 0xdb420183649747 0x3442ac4ba5864a 0x2ea61218264974f 0x29025d5c6f31735)) (q (w 0x17e435d4a418b2a 0x10142058898975b 0x2ec61b68a98975f 0x1aea5d9c5070d21) (w 0x7fc1a84bb58bea 0x1c2c3954bb781a2 0x2eee31684bc9773 0x21e25dec40b1755))))) (q (q (q (q (w 0x189a0e6c83b039a 0x141c3954bbf846a 0x4c00a88229783 0x117c2574bc3801e) (w 0x1cc05f4bc580c2 0x16542ab4bc7811e 0x2f2e20584449793 0xd925e6c36d087d)) (q (w 0x100c5e64bcf86da 0x7940e78832979b 0x257c33d85fe83cb 0x2f462268451129a) (w 0xe21e0c7c30781 0xc8435d4bd38442 0x2f5e226855497ab 0xd241a883250709))) (q (q (w 0x2f660e78bca870b 0x1a0a5edcbbd1141 0x13bc5eec7bd1022 0x2f72277c66b0536) (w 0x8c3024bdd8cd6 0x1fbe3de87ee97bf 0xd325f0c29b0d05 0x2e6a5f1c32506da)) (q (w 0x19bc3004be5882e 0xdb45e5889897cf 0x2fa65d783d5087e 0x99a5f5c5ed0d75) (w 0x15525f6c1f903ee 0x1143134bef88c6 0xb1c1608b4697e3 0x2fd61eb835097e7)))) (q (q (q (w 0x2fde02b80df0249 0x134a5fcc5ed0c01 0x2bdc1a44bfb97de 0x2ffe28d862297fb) (w 0x30061eb83d51121 0x300e36f83d717c5 0x2fc2602c39f1241 0x1d0c4bf4bf18086)) (q (w 0x30261f6835c980f 0x302e5d5840b1161 0x662606c5ed0bfd 0x8245ef4c0f828a) (w 0x1b7c534835097bf 0x1b7c1eb8a989823 0x8b41334c1386da 0x13c427b8604982b))) (q (q (w 0xd44369872a982f 0x205a60cc6df07ae 0x306e3358be10f6e 0x30764d789db1269) (w 0x307e1b68c010691 0x2492610c4f70bfd 0x5ca611c95f13b6 0x1b945a94c258752)) (q (w 0x309e03084ac96a7 0x2f3a5f3c66b17cd 0xdc2294bcf864a 0x30ae1f189d29853) (w 0x206a616c02104cd 0x206e00780150026 0x2f3a617c6e5168d 0x1d2c4be4c318df6)))))))) (q (q (q (q (q (q (q (w 0x21e4518893a9867 0x5760e7815c986b 0x2f0a61bc08b02e9 0x1d0c49d4bc3926e) (w 0x278c4594c398e9e 0x19ac33785fe9877 0x30fe28389fa987b 0x31063a5874f1271)) (q (w 0xcc11582b513f5 0x1b7c1eb8c131806 0xce12e89211366 0xcc0848c0b1365) (w 0xce3a58c410e86 0xdaa115c74b1271 0x5422a4c0b845a 0xbbc17b87b49883))) (q (q (w 0x311637481429887 0x5400780131051 0x1d2c4c44829930e 0x5842c540338066) (w 0x180435a8722988f 0x312614d82970532 0x189a625c23504cd 0x17b432081430a2e)) (q (w 0x207a0a1c2350dda 0x31360078013002a 0x2a92627c0131851 0x2c641758ad705ce) (w 0x19dc39a42eb83b2 0x1b4c1a74b198cea 0x26ec350873a98a3 0x315623b856c98a7)))) (q (q (q (w 0x315e2b686d50c69 0x3106243848d1881 0x209a62cc6ed177d 0x316e4d680150026) (w 0x14fe29f846b0985 0x11d65148475097d 0x18d431882e304ad 0x28a61768bc684af)) (q (w 0x12e229fc0730a7d 0xd325e3c4c1005a 0xb9c3524b8f971e 0x317e5d58a6118bb) (w 0xd42630c54d08ad 0x3745704c638652 0x319e5eb894098cb 0x1bb41f9823906b9))) (q (q (w 0x1134253893c98d3 0x9141b14c6b889e 0x83e150820e98db 0x31be23280df0ab5) (w 0x31c600487830239 0x179a639c0f50699 0xb940544c758a72 0x4ea63bc1a1033e)) (q (w 0x2bba63cc07701ee 0xd4a577c9bb07a6 0x1bd448743538dbe 0x1be459e490f880a) (w 0x31ee5708872967b 0x2ba62028b4f15d1 0x12aa63ec3d510e5 0x15c42b34c7f88be))))) (q (q (q (q (w 0x320e007880e9903 0x32161b38049026d 0x321e471864911d5 0x13c171862f04b1) (w 0x322e31586a49913 0x2cce1ec8b3315f1 0x32361928aaf16a1 0x119a647c2dd0621)) (q (w 0x1cfa648c7530fa6 0x10141b24c938c32 0x324e3698c92992b 0x23aa64bc3d9087d) (w 0x106439c4c998ca6 0x2d0e1738b429937 0x2e6a64ec0f1101d 0x328637a8c9f880a))) (q (q (w 0x2c7a5c9c45f1725 0x29ae12886a114d6 0x1d8a651c0e10aad 0x32962698107021e) (w 0x110c39d82dd15f1 0x329e54581cf0816 0x2c4a654c9db11d9 0xf7c54f4b1380ba)) (q (w 0x32ae22f855a953f 0x32b62f6863b0c01 0x155a64ec0f91939 0x7ec1ae4caf8afe) (w 0x19245e84cb183f2 0x3842ac4cb3929a 0x28aa65bc44d196b 0xe762248443073a)))) (q (q (q (w 0x30a265cc59f17ad 0x30a61a4834d0652 0x37465dc5a10ab5 0x46464d889c997b) (w 0x1cec17481a29937 0x21ec5408940997f 0x257c2c689d307ba 0x330450788f29983)) (q (w 0x283e4af858d0b22 0x1cb2660c44d0ab1 0x62422580950d22 0x21ec0f0814f07ba) (w 0x23cc66080d101ce 0x283c36e86df1282 0x283e2c684d912be 0x283c660ccb91281))) (q (q (w 0x330e329895a941f 0x24f4226844f094e 0x17942f1852b0aea 0x25240f7858d198b) (w 0x2b741a84a0f941e 0xbc01886e10d26 0x112c0c48cb3012a 0x53c1ea81e9149e)) (q (w 0x156406880dd10f6 0x164426c844d12b6 0x250204ac9410b1a 0x23cc0a7c44d196a) (w 0x2565078857012a 0x113422786530a61 0x1646084889c8a63 0x2b7637987390816)))))) (q (q (q (q (q (w 0x283c0a7c14f10ad 0x33044ed895e941f 0x25242c68a0f11e6 0x1d344ad4095812a) (w 0x25604a858d924a 0x2522507c64518d5 0x8941a84cc79982 0x1a7c24486309993)) (q (w 0x193c3014ccb8de2 0xdf410e8348999b 0x33463a78924999f 0x334e0f181d702ad) (w 0x159a66ac59518cd 0x1bcc2f38cd3019e 0x292444e8119128a 0x39c1d9833c99af))) (q (q (w 0x336e2ca8bd699b3 0x56a4b0c6e112c1 0x55a66ec39b07aa 0x12aa0abc1e103aa) (w 0x11342278cdf8cb2 0x11341038ccc99c3 0x17c412b4ce388a2 0x25444a686f70916)) (q (w 0x1964323864f127a 0x15da672c8d70c72 0xf743964ce78bca 0x2524298895a99d3) (w 0x7ac67385318ae2 0x12ac295805f107a 0x113c24f8659094e 0x1af4395483d889a)))) (q (q (q (w 0x1c1c2058b9b07ba 0x4644af887b113a 0x25244a28cb90b42 0x20f449e85750ae6) (w 0x227241ec94118ce 0x168408c887b194e 0x15d42b98949128a 0x14ac2f24ce792aa)) (q (w 0x4c402984a919d7 0x1134227857703de 0x339c49e8531127a 0x2504633855901a2) (w 0x20f446b837f089a 0x14c604081368953 0x252443d85a118cd 0x20f64a081ef03c2))) (q (q (w 0x2efa4f9c6f713e5 0x1caa5dfc451089e 0x257c43d86dd07ba 0x178c4a48cb91502) (w 0x338c35d894d0dfa 0xdfc47988d70636 0x1ba4228813506f6 0x335441e89410952)) (q (w 0x25045d3858d121a 0xe741a44ba7889a 0x5641828b5e873b 0xe6c1ea83d3154a) (w 0xd220acc955073a 0x33825afc21d06f2 0x196c4a84ce380c2 0x33942368bbf0c2a))))) (q (q (q (q (w 0x4446718945127a 0x339e46b890d0dd2 0x252467381110065 0x235c0ad844b149e) (w 0x1b4c36b83270652 0x215c1a4835106f2 0x1b7c4868095174e 0x333446b4ce787ae)) (q (w 0x1134225821b19db 0x33b2677c1ff08a2 0x33bc066834d06f2 0x1b7c228844d129a) (w 0x95a676c1ff07ae 0x25144a886f70922 0x5432a8111177e 0x1a1c304860712b6))) (q (q (w 0x235c48686e912aa 0x2d7c112844b13f6 0x1b7c1eb8ce719da 0x181e04a8ba710ae) (w 0x1bdc1d08c530525 0x33945df89510be2 0x235c48686e912aa 0x182608889448743)) (q (w 0x87422580cf0742 0x215c37082250446 0x33325dfc90d174e 0x1642629c451089a) (w 0x32e44a4815903ba 0x314c46b83791282 0x215c0ff8bbf129a 0x257c4868095174e)))) (q (q (q (w 0x2f444ad41598c0e 0xde446b864f177f 0x2f464a68cdd0692 0x314e4a6863d177d) (w 0x25444f9856f198d 0x2efa629c95f18a6 0x18225dfc94d0c9a 0x33c5df893d18a6)) (q (w 0x33741a84bbf97a2 0x2b725e8c6d90a9a 0x1b8466e83510da6 0x2543038159177e) (w 0x2b765d38857121a 0xd441bc83d30741 0x2f4456e80cd069e 0x181c0ac8bbf0dc2))) (q (q (w 0x2e9c42b890d012a 0x24345d388570c12 0x3442ac8940812b 0x2562268095019b) (w 0x2544798ba7029d 0x1c1c1ed8728812b 0x24920a7c6890dba 0x2564af80950e8a)) (q (w 0x15620acc707149d 0x11344a083a181ba 0x113465e89408c0f 0x16d44e94add90ae) (w 0x1654615887a977f 0x1b7c2ac8c6701ba 0x25042268cb711e6 0x2545d38bd190ae))))))) (q (q (q (q (q (q (w 0x6240138132812b 0x14ec2f3402781e6 0x30ae0f78442974f 0x68a52ec1d314b9) (w 0x1ec0984c538832 0x7a42f24cbd83a6 0x4c2498564998f 0x7442f14ccd8b62)) (q (w 0x1cd462e873899bb 0x3306660895e99cb 0x10fa673c31b0d75 0x12c5164407880e) (w 0x12a443d813307ba 0x20f42ca85a101a2 0x257c3838bd70ab2 0x2504379844d1972))) (q (q (w 0x20f6486809519a2 0xf744798a8110f5 0x28b63a7892507ae 0x326c0c482bb0525) (w 0x227443d81cb0296 0x2f5c08c86bd0b42 0x156406887070e56 0x11344aa8a2d0e5a)) (q (w 0x32e44af4a2d99aa 0x20f44a08945145a 0x2b7443d483d921a 0x33545104a2d907a) (w 0x28b44a08cb711e6 0x330441e88570e0e 0x29c0eb8c52907b 0x25541cd8a6902aa)))) (q (q (q (w 0x250407388f30022 0x23cc36f89d310f6 0x44442b8cdb01ce 0x15644a4894110f6) (w 0x243404a844d1282 0x33144a44a2d907a 0x252451681e30b6a 0x93c5964a2d907a)) (q (w 0x215a56ec48f0be2 0x28b64868a2d0222 0x2722303c60710f5 0x181c42b4c538b1e) (w 0x32e659a872c9937 0x25546698ccd0bc5 0x178a660c5710022 0x314c6604cc583de))) (q (q (w 0x28b44a28bd10ae2 0x28b641e8949012a 0x25425e8c74512bd 0x178424b852b141e) (w 0x2f424a8c93d0aca 0x338446b4a0f945a 0x4ca5e8c05300d2 0x12a2066c44d019a)) (q (w 0x2f440f780cd19aa 0x335c29c8012819b 0x255452585e30b66 0x33449e857503de) (w 0x4cc1bd81008953 0x1ac2ba84a90272 0x440f780cd127a 0x27f430440cd8016))))) (q (q (q (q (w 0x283c49280cd10ae 0x243404a883d1292 0x251466a89508953 0x77406688570222) (w 0x33442b84a90b22 0x20f44a48a0f124a 0x2d7a254c90d012a 0x32cc47980d107aa)) (q (w 0x25044ad8cb70ab2 0x24f42268ce311ae 0x15bc304459190ae 0x12a464d88570b22) (w 0x28b45078925019a 0x243404a883d1292 0x7a41ea8184812b 0x1d14518895e819b))) (q (q (w 0x33544a08cb711e6 0x33443d44a98c0e 0x165406880dd11e6 0x11346338559196e) (w 0x12a449280951282 0x14ac0eb85e4812b 0x251408c8c6b113a 0x215c66a85750ae2)) (q (w 0x24f4661890d012a 0x25604a88570aea 0x374066c05b0249 0x164606881328953) (w 0x308a303c2bb0d25 0x33544ad874d0e82 0x20f62f886148c13 0x178a486c5b30bd1)))) (q (q (q (w 0x39c43d893d83c6 0x215c63385590b2a 0x2504479844d196e 0x164a04ac0950c12) (w 0x148439d46098e1a 0x25461da833a928b 0x4d2507c54d13e5 0x1d2c4ad4a2d81ea)) (q (w 0x78407a81849497 0x254525894897a3 0x292e2a58566812b 0x2722611c22d04d1) (w 0x93413d4c538a9a 0x257c0f7890e98cf 0x25543a68741124a 0x1ac09c4955812a))) (q (q (w 0x1d2c4aa894898d7 0x163404a837512b6 0x279c36987388b1b 0x10141b04955882e) (w 0x32ce12683669937 0xb60168035026d 0xd3a660c3190679 0x4e2661c3250dc2)) (q (w 0x33462ba8ccd8102 0xdaa669c2b3044d 0xd3266ac6f5082e 0x8746614cd786de) (w 0xf5443d4cdb86de 0x34406e834d10f7 0xdb4192858d10ae 0x544104ce1812a)))))) (q (q (q (q (q (w 0x338e4bd8013001e 0x15942b3849718c1 0x30c5324c618dee 0x31a61ae8c6907de) (w 0x33b610e83270695 0xd8a501c3051405 0x1bc43184cef8df2 0x13dc2bf84d28c63)) (q (w 0x1d9637c876499e3 0x21e201bc037044d 0x17c44ab4cf387c6 0x2f2e0ee8bca99eb) (w 0x33de06c80e90ec5 0x3c009801510b1 0x152c5224cf990d2 0x1b2c39c4a458b56))) (q (q (w 0x14f40094cfb8da2 0x194c4d34cfd8a72 0x103c5b14cff8c8a 0x34061cc829296c7) (w 0x340e39587270572 0x316e4d6800f18b5 0xcf2682c9ad16c5 0x1bcc575495392a6)) (q (w 0x4d403e85769a0f 0x946384d098262 0xcf41a0831b063e 0x15c42b24c718aa6) (w 0x33d632e8cf49a17 0x34363da811b0ebd 0x343e17485290d49 0x2be459986d31629)))) (q (q (q (w 0x1bd41ba84050886 0x344628884829667 0x189a689c40118d9 0x7f40fc86eb08f6) (w 0x180c22f88c09a2b 0x233268bc1fd03ee 0x2e7a68ccb9f05fe 0x117c3014d1b85fe)) (q (w 0x347e3a088cc9a3b 0x348607780f71009 0x233a691c39f1175 0xb6413b4d1f9a3e) (w 0x2c061288b009a4b 0x3464693c6551199 0x349c45a4d199176 0x34ae3a588cc9a53))) (q (q (w 0x2332402c00f1009 0x348e6918d2d8e9a 0x2e6c630852518b9 0x2c379856514c2) (w 0x14942a6880498bb 0x16ac46585651392 0x2e6c1738d030b62 0x232c379870714c2)) (q (w 0x346e32a8d1a900b 0x201662e86df1009 0x1ba465883ed1755 0x345e68b88c698bb) (w 0x345c32e8d151191 0x345e40288c30c72 0x224a697c6d9069d 0x46445d8053139e))))) (q (q (q (q (w 0x230c45a8d1b17da 0x273e69188b9100a 0x346e08c89cb1125 0x273c68b88bf0102) (w 0x22e440288c3119a 0x2fb24e7c6391a46 0x230c45a8d1b00a6 0x2fb669188b9100a)) (q (w 0x1a40eb8d210269 0x22e408c8d1b1126 0x20144618bed1a46 0x16c43488728900b) (w 0x29a46908c289127 0x201432488cc97db 0x9241278bec9853 0x2042f8827b0c2a))) (q (q (w 0x194c32188bf1192 0x30a4463821d119a 0x20144e786df1196 0x22d2402c8051a52) (w 0x20141be837b1a32 0x231e3788738900b 0x1bf468a83ed1192 0x7f40fd86bb1962)) (q (w 0x194c46648c98dd2 0x22fc69188b91192 0x20142b888c30aea 0x317408888c2900b) (w 0x348c45c8805109a 0x22fe1118ab4900b 0x2afa464c1d50885 0xfb465849cf8de2)))) (q (q (q (w 0x30a669588c497db 0xb744e14805900a 0x317634a873a9387 0x15b268ac50308e1) (w 0x1aea68bc73f0da2 0x347a0fec1fd03f6 0x1bc412b4805900a 0x101e0ea840684af)) (q (w 0xde437083c719d9 0x346e0d981249a33 0x1aea68fc57313f9 0x149424c4d218dfe) (w 0x1a409844998c66 0x126624c89569a47 0x7ec0fe87170675 0x7f640288b703ee))) (q (q (w 0x22da694cabb1099 0x22e255dc8051576 0x7841ba844517da 0x39c45d887114b6) (w 0xcfc17683a5084e 0x7dc6938b9f0676 0x22dc0fd81fd119e 0x2e7e55d884d100a)) (q (w 0x22ec45c842314e9 0x22dc0fc837f06ee 0x7842214bed900a 0xe941f684231176) (w 0x2a165428a028847 0x349e4658a5b03c2 0x22e46938d2d1175 0x21c45f684231962))))))))) (q (q (q (q (q (q (q (q (w 0xcec19f83a501ce 0x7f446781f703f6 0x2e7c45a8805116e 0x1a420fecabb109a) (w 0x2b42211c50b0576 0x2042bb4abb8aea 0xcfa568c1350262 0x201445b81f703f6)) (q (w 0x21c42da872a973f 0xcfc19d80e7074a 0x201445b81f703f6 0x349e1bf88c897db) (w 0x4ca698c1d70bc5 0x104c0d14d338102 0x2c0637c8b009a6b 0x1a420fec1fd1181))) (q (q (w 0x1b9c0fe4d37855e 0x7f42b388c283fb 0x290269cc6c30d7a 0x1b442b34a41874a) (w 0x230c4608bed0d8e 0x1ba453a4bed83fa 0x34ac5f688c49a77 0x15c461448c59a72)) (q (w 0x7f60fe88c3118a 0x107c45d81e10889 0x107e1f683a505da 0x22dc5cf80e11181) (w 0x7f60fe884d100a 0x27ca426c2ed14b5 0x16c465c48c38ae6 0x7f60fe88ce918b)))) (q (q (q (w 0x2a1220fc41f1961 0x232c5a78b0315f2 0x32c459c833a9197 0x7ec46588b90dd2) (w 0x232e40288b703ee 0xcec17683a50891 0x7ec0fc865504ca 0x233440288b703ee)) (q (w 0x22e41ba8a1c919f 0x232c45a49f38dd2 0x992465c1e1119e 0x22d445c8655083e) (w 0x27cc465837f06ea 0x7e40f0833b074a 0x2334563887103ee 0x22ec0fd8805116e))) (q (q (w 0x22dc69481fd1a5a 0x215a0fbc8c1100a 0x11443f441f98b1a 0x7f622887e483f7) (w 0x17ba20fc45109cd 0x142c30344e788a2 0x17be65b81f88b1b 0x2d4a303c573141d)) (q (w 0x18f461747e58c7a 0x20163708a9e8fd3 0x33c242bc3d517a1 0x1b8467648718cd6) (w 0x22de1bb8d22916b 0x13ba31ec63d17f1 0x1af45cb44ef8d5e 0x22ee3288bc49173))))) (q (q (q (q (w 0x2e72460c6f318bd 0x1be453548cb8dbe 0x233e0f08b32919b 0x2ba24f9c6f30ad9) (w 0xa3418b4a0f83d2 0x13542a34315862a 0x3408143178a92 0x190462240fd81fa)) (q (w 0x151e2d18bee8207 0x11d22a4c4151199 0x20d223ac4bf006a 0x134a033cc9d00ce) (w 0x180a466c5970b3a 0x313a50ec5ed040e 0x20bc42d4a6b802a 0x29044a3482f95ea))) (q (q (w 0x2a16326894b151a 0x1cb454fc4230311 0x30c5f88a6495d3 0xcfc19d82c30716) (w 0x1bb418d8a7504ca 0xcea532c1f7046a 0xc6c53282650532 0x6c19f4a65846a)) (q (w 0xd5404a831b14ca 0x190413381030cda 0xcfa532c5ed046a 0x7dc648420d841a) (w 0x2c0e2da887895eb 0xd72599c6f517c9 0x18921c5c38b071a 0x11ec3114aa39546)))) (q (q (q (w 0x1c1c4634b398bda 0x206e4ce881a918f 0x267638386f50db5 0xf745a7c5b515d1) (w 0x24c451e89a1131a 0x2d4e3a687410e96 0x21b44918b851165 0x1ae419f4b979212)) (q (w 0x2e7e1be8c72973b 0x2f16034824b04f5 0x2f46008800b0201 0x1584083847f14c5) (w 0x200c2e44a6383ee 0x152c2b64be58f7e 0x16642aa4bed8de6 0x2bd45fcc4d317e3))) (q (q (w 0x1a72614c1f70ec6 0x1ddc0754c2f859a 0x2b42622c1f70ea6 0x144c2564c4f86fa) (w 0x84a377c4790dde 0xbe429b4c5f852e 0x3bc09a4c7385f6 0x267c326896c9923)) (q (w 0x1a8439f496992d2 0x1d0c3a589b29963 0x18dc33a8ae4996f 0xddc6594cb98de2) (w 0x3112676c6c50d7a 0x33c608881150236 0x348e201837306c1 0x2c7a694c5390bc9)))))) (q (q (q (q (q (w 0x250a695c373049a 0xc9466b4d2d81c2 0xb9415b8d0099af 0x6845038183030a) (w 0x281e0258564856f 0x2bae37b848b15d5 0x120a680c1db033d 0x2f242f04d398fc2)) (q (w 0x34fe34487269a7b 0x7dc5714d4192b2 0x2e660fb8b9895c7 0x223a9c1f70ea5) (w 0x7dc3ab400983ee 0x1d8e0fb87628eaf 0x1d7a3acc1f70eb1 0x7dc3da475f83ee))) (q (q (w 0x1ede0fb87b68f6b 0x1d723d9c1f70f65 0x7dc145475d83ee 0x28360fb8a0c8517) (w 0x306a621c1f71885 0x7dc6524c1b83ee 0x31a60fb8c68994b 0x254a638c1f718e1)) (q (w 0x7dc67b495383ee 0x7de0fb8d0c99ef 0x343643683771245 0x18ca6a1c09d0331) (w 0x35162f8824d0cba 0x1a0a6a3ccf709a5 0x17b450e860109e6 0xb4c6074d49840e)))) (q (q (q (w 0x1d7c3ac87b50f16 0x1d9e3a98766981f 0x352e108875f0f3d 0x23626a6c7ed0d75) (w 0x264c00a800f0026 0x35463b184d29a9f 0x21846a9c74b10d5 0x4644254d558b56)) (q (w 0x155a6acc1dd1aaf 0xbb411a8265176e 0x3564221844513ea 0x1b7c20e8d5310c2) (w 0x190c366859507ae 0x1bd4429885d10d6 0x2e6c4ed86f310be 0x214a5dbc8c710ca))) (q (q (w 0x102c42584050232 0xd426adcbb71ab3 0x298436f86cd1592 0xad44ed859510ba) (w 0x26ec1eb86df13f6 0x29826aec869176e 0x1d2c4304d5f8de6 0xd2c36c89c9163a)) (q (w 0xad46ad885f0e0e 0x21ac1eb86df13f6 0x21a45db89bb029e 0x2c760818864856b) (w 0x27d46aa8cf90d3e 0x218c6ae8695056a 0x10144dd8853029e 0x276c4fd8507176e))))) (q (q (q (q (w 0x107443486df07ae 0x2ede6ab8852856b 0x35562a686fb0acd 0x29426abc207067d) (w 0x36c4404a518da6 0x197c3194d5b81c2 0x6226aec6d70d9a 0x4ca6b0c2bb0572)) (q (w 0x846a54d63940e 0x2e26b2c33b067a 0x359e03783070122 0x35a615c82af0889) (w 0x107a6b5c37b18f1 0x35b623d847d19ee 0x2a623bfc7570efd 0x16d44ca4a9986de))) (q (q (w 0x31126b7c74f0e56 0x16fc3f34d718186 0x91453d4d738b82 0x1cfa53dc3611382) (w 0x141c59a4d75881e 0x1d343a0893a966b 0x35e622e8d509aef 0x2b842aa80e501ae)) (q (w 0x32ca6bdc47d08f2 0x101448f4cb38df2 0x156e073855a9afb 0x344070813510d1) (w 0x36063788b189aff 0x22ba6a2c6f91a89 0x247c6c1c1190816 0xef44464d85880a)))) (q (q (q (w 0x36166c289869b0f 0x9aa6c4c6bd1631 0x1f7c2414d8b80be 0x125c2b647df8fce) (w 0x19dc36f87289b1b 0x155c4bd4d8f8ce6 0x2234068897b0b4e 0x2c6436689bd069a)) (q (w 0x10bc6c789b10866 0x8d41344d899b12 0xc6c11a835c9b1f 0x35f46c9c6e51b23) (w 0x1a409c4d9587da 0x10d42198d9511d2 0x36244828d81134a 0x25ec6bf855691d3))) (q (q (w 0x2696339872d0b2a 0x3440768d870679 0xc6c4d289b1026a 0x10bc21a84331afa) (w 0x23a43e88d89120a 0x10cc21a8b0e885f 0x15c46c2442f885e 0x10bc4d6874b1326)) (q (w 0x1014084891e885f 0x10bc67c840b115e 0x10be26d84e109ca 0x10bc219c6750e75) (w 0x136e3788736885f 0x183a270c7631a71 0xd3a01bc611006e 0x139619286df06e2))))))) (q (q (q (q (q (q (w 0x26b23e8c7451361 0x157c3f248e98e9a 0xa741528600934b 0x19dc37987349363) (w 0x23a449b4d398cea 0x9aa217c42f11d3 0x1d9c0314d7d840a 0x16462c885568ecf)) (q (w 0x9926bfc06104d5 0x16d43934d819732 0x3182339c6730cee 0x2ae26c2c1d7161e) (w 0x19de33a86770dea 0x83e301820f0bfd 0x2bb255cc31d0675 0x117c5f84d8781c2))) (q (q (w 0x80c17b826a97e3 0x1fbe3f785369b13 0x365610484650c05 0x8dc6cbc4810fc9) (w 0x366603084ae846f 0x366e083810f0ec5 0x1cda4c3cd39130d 0x1bd458c4d398de6)) (q (w 0x2c64088891e9633 0x15ea434c98710d2 0x36762f285e30a86 0xdaa6cfc3a50691) (w 0x16d46744da18df2 0x284c08c88ae99d3 0x10bc1bd8677123e 0x19ca217c8e910d2)))) (q (q (q (w 0x3364530888d0d7a 0x19d458c891f0636 0x24dc3e8893712f6 0x10be4c9842f120a) (w 0x19dc48f8d830865 0x16d42f1442f885e 0x10be21789868867 0x12b2339c6b50c49)) (q (w 0x3d4627467580be 0x14c2bb81328cef 0x99418c8c0a8fa3 0x97c19d48698676) (w 0x15cc298488d94ea 0x23a60ff8274915f 0x10be217874b1359 0x81c22f8b9d1505))) (q (q (w 0x247e2b98ccc920b 0x120c020804704d1 0x25ee0228d70926f 0x261e0fc86e70ac2) (w 0x82600d820904d5 0x524388840d0745 0x203c1e68293002a 0xc9405080a3014a)) (q (w 0xe944e940a3885e 0x1c4636f8bbe881b 0x15524c9caf50aa9 0x1f6c26984670afe) (w 0x1341708258935b 0x74466a84170346 0x2c661c9858a9507 0x302e2318c210aa9))))) (q (q (q (q (w 0x308643b8cd510dd 0x19c414487af0d75 0x223c0ac8b729b07 0x145c34d4da3932a) (w 0x18f412f8b470fca 0x2fcc40b881d17c2 0x1f6c2338bf89b4b 0x369e2c086ba97f3)) (q (w 0x19b45f38261168d 0x298c23f8bfe9b53 0x36ae1928a8297ff 0x1d646c18bff0fcd) (w 0x1ff42d44bff8012 0x20042d44dad8f82 0x11342b08d9b195e 0x36be2ab855909e2))) (q (q (w 0x24dc6d8c4cb0b51 0x368e3a68da2926f 0x24de3f08801126d 0x24846d9cb331161) (w 0x36de3a68b731b6b 0x1d144764db98216 0x36f659988909b77 0x120a6dfc66f1b05)) (q (w 0x37063f084d317e2 0x19b46a84dc38ec6 0x36e26e2c103022a 0xbb46114dc78222) (w 0x30045e6840306c2 0x248c49d88b306da 0x30041b688ca9847 0x17cc518887710f2)))) (q (q (q (w 0x4940d28c231b93 0x150c33284bc9b97 0x37244cb88471702 0x116c6e5805300b6) (w 0x16542cb859b0b32 0x371c2f985570ab2 0x158430d84770216 0xf5c679405b8dce)) (q (w 0x1adc58c87b099e7 0x21dc1cf88789633 0x372e60a8cd49b93 0x226c1c2832503fe) (w 0x1d2c4904dcd9216 0x1c446e68c03122e 0x34436f8cf31b92 0x22440e78c228e23))) (q (q (w 0x1aea611c93b1166 0x308c2cc86ff1632 0x16c06e81230e22 0x3654605875f17fe) (w 0xccc08f86e70bda 0x42c08781071b8e 0x16545188dc880b7 0x242c599889a8e23)) (q (w 0x275e36f89d71b9f 0x275a5d2c6f91749 0x155c2ca810b1b8e 0x374e2a185e49ba3) (w 0x68c12a82510152 0x24bc0e8841719aa 0x24ec49983250b3e 0x2a1c43c890b1136)))))) (q (q (q (q (q (w 0x18626eac5950be6 0x1cec0a6854319fa 0x77450c81a10bca 0x2e944594619885e) (w 0x2e964d489231276 0x22644888619122d 0x37546e48baf073e 0x37445d28ae10b3e)) (q (w 0x117c23284e10a1e 0x371c2ab85590b2a 0x43c08386e70ac2 0x90a6e8c05b0216) (w 0x3756133826b0582 0x1c445468d110ba9 0x1b4c43b8a4f122e 0x33cc1a883851826))) (q (q (w 0x15846e3811f0dbe 0x1f8409080dd01a2 0x37540ff86e71b36 0x41c06f87570f4a) (w 0x43c02d8dd10246 0x2aa40498bc28e23 0x16cc5e14dd78312 0x16542ea892f0b5a)) (q (w 0xf341c286c31bae 0xc940e68cd504a2 0x242c44d89331076 0x24826ebc42f1b92) (w 0x2cc6eb839f0e82 0x23428785110a32 0x1c445d285471b86 0x36fc6ea81ff0406)))) (q (q (q (w 0x1d4c00487a50eda 0x37c09081230eae 0x16c6e880d101ba 0x1584083810f0216) (w 0x371c199811f0dce 0x20e46e9891680b7 0x41c5ff47119222 0x16c19986e7195e)) (q (w 0x17b46058d95046e 0x21dc0ac89169b87 0x33cc6e78be31ba3 0x35dc49c4dd78dbe) (w 0x30043d484429bb3 0x37761b68b1e9bb7 0x2d1c34d8b071bb5 0x2c1e1b68ddd045a))) (q (q (w 0x17f41768b8d1741 0xf540f48723088a 0x2c1c43b8923122e 0xa1c6eb8dd9175e) (w 0xc643d8838d0712 0x161440c85550d76 0x132c2df810b0afe 0x34c5ff87570ebe)) (q (w 0x302c6e180d101ba 0x1b9c2f682371b2a 0x206602d8dc70666 0x36bc3fb85150f79) (w 0x15642788caf0b52 0x366c4664b078aae 0x373a5c6c5570b82 0x32bc49a8ca50b8e))))) (q (q (q (q (w 0x370e2ab855909e2 0x2f9c48e81ff1825 0x37762e389d69bb7 0x32bc6e18ddb194a) (w 0x11942ab84f10b2a 0x1cc5e94dc38ab2 0x208c149808f01f2 0xb8456781490296)) (q (w 0x68c0d0836b009a 0x21e444d841703a2 0x1be4497850f0b8e 0x2e34652832515c2) (w 0x2bec485893b1266 0x13c422d8caf126a 0x23e21785570ab2 0x245c57086191b91))) (q (q (w 0xe7c5d288991222 0x155c2ca85c7175e 0x203412a8b1e85c3 0xf541a480f901e2) (w 0xc941b68ae11116 0x24744d789a303fe 0xb8465240f197ce 0x370c04780f1171a)) (q (w 0x32bc278845f08ca 0x23e2f985570ab2 0x3c62df810b1bad 0x1d5c3d281231ba9) (w 0xb8606980df021e 0xe1636f8cf30709 0x1aec1c683230781 0x15542fe85f90e46)))) (q (q (q (w 0x3292191c57f0b0a 0xc8c2a3893501be 0x37406982e10406 0xf063738333011e) (w 0x9a42a18a291045 0x8b412a8acf0292 0x105c1b581a30342 0x226c091892903a2)) (q (w 0x145428985c7184e 0x21e449783c10a1e 0x1be4192808f01ba 0x24ec61c890b1266) (w 0x374068811f070a 0x371c04782e103fe 0x1ce21c2c05b1032 0x293c48b85c3175e))) (q (q (w 0x21dc1a886cd0da6 0xf0636f8c0319e6 0x26aa406cc1f1245 0x2cc5d04a298e82) (w 0x684046814b088a 0x22641ea876d03d2 0xe7c6e48753122e 0x2ebc08781210246)) (q (w 0x3294289851d0b8e 0xc8c2a380df1452 0x3440ff83c1101a 0x37406982e10406) (w 0x1d0c3738333011e 0x7fc1c283c1101a 0x23c06880dd05c2 0x16e6e3805b1032)))))))) (q (q (q (q (q (q (q (w 0x3740ff887b0691 0xdb42ac860301a2 0x2542268451124a 0x23c088805a811f) (w 0x2844476405b9b8e 0x11945ff859905c3 0xccc2ab85590b2a 0x1b1c087810711ae)) (q (w 0x2f3c37c88e50bda 0x234c08588950806 0x37463e8be28647 0x17b4605832301a2) (w 0x2f3c35e86f911ca 0x1b9c08588950806 0x16c4698dc711aa 0xc8e1eb88ca80b7))) (q (q (w 0x231a1c2c1e9169d 0x1d0447543c18816 0x44402d445191da 0x84c14187b080b7) (w 0x16046ea86bb101b 0x11e465287a50f3e 0x1d5c3af841f00c2 0x41c0888d9b15ea)) (q (w 0x13c42b0844f021e 0x21ee11686349033 0x9449482670cb6 0x17c440c8461003a) (w 0x158423b89330df2 0x44448589351262 0x740128dca918f 0xc94463847b15ea)))) (q (q (q (w 0x444199890b1136 0x113c085810f020e 0x156427886e70ac2 0x36fc40c48c78aae) (w 0x43c08381110012 0x335240cc561089e 0x248c4598b4f864a 0x2fdc215826a9743)) (q (w 0x2bd45e7c01d004a 0x2f4e278844f08f6 0x231c5e98bcf1031 0x158419985570ab2) (w 0x231e08781070dce 0x24c43708cf31b99 0x1754541892e979f 0x30a42d1855509d6))) (q (q (w 0x113c30d847b08fe 0x90a5e9c6e70ac2 0x317c10982690502 0x2f4c49d4bff9baa) (w 0x226c43c8bcf064a 0x2ffc0048dbf1216 0x1d5c3d2875f0f3e 0xccc3738561089e)) (q (w 0xa741fc842c979f 0x317c10982830502 0x33542da88a687f3 0xc9461083e313b2) (w 0x1d145d049d99242 0xfe4133822d13b2 0x1e7c5e7874f0e9a 0x48c3ab875f0f9a))))) (q (q (q (q (w 0x34406e80df0242 0x16c199811f118e 0x42c08781070222 0x231e3738561089e) (w 0x27661eb836d0891 0x155c5d0c59513b5 0x206423d8af4979f 0x1584227810f020e)) (q (w 0x2fa46e4481989e2 0xdb45b64bd3883a 0x37525b6c9231166 0x2b845e94be98f5a) (w 0x69411682ed16da 0x945fb826704d6 0x15645e78819003a 0x42c08883330aae))) (q (q (w 0x17546eb4bcf8dce 0x2e842aa8af509d6 0x1e7c5ff847b083a 0x113c3ab87a50ebe) (w 0x2e8637385610666 0xdb431086b31241 0x7fc62f834904d2 0x7942224c1f8666)) (q (w 0xb04176809f0166 0xf5460f826704d6 0x13cc27a8dc9175e 0x30a42d1855509d6) (w 0x11ec23f8ba11846 0x1e943cf8dbf17fe 0x1d5c3af80090ee2 0x37406f81210246)))) (q (q (q (w 0x231c20e8bcf01a2 0x41c087810b089e 0xccc37385610222 0x144c26948c780b6) (w 0x2457a8dbf184e 0x41c088844d1b36 0x36ac43c4ba18abe 0x2f3e485889b125e)) (q (w 0x24ea60fc0c7072d 0x2d3c44d4c219b9e 0x4442158b4f9216 0x99c1168bf70216) (w 0x2e8400e802504d6 0x32bc087855709e2 0x1b9c199805b118e 0x6945e94c298ab2))) (q (q (w 0x1c4263ec26b05da 0x2b840d98b6d13b2 0x8b41768c2918fa 0x99c13581a50ba2) (w 0x118400e802517ee 0x1b9c088810b1742 0x231c657805b0666 0x15642788595021e)) (q (w 0x1d145a747118aae 0x16a428d8629045a 0x42c06e8d73135a 0x1d4c3fb87590ec6) (w 0x2ffc37380091b7e 0x1d5c3d2875f0f3e 0x44408780df01a6 0x154c255857f0666)))))) (q (q (q (q (q (w 0x17224ecc55f0246 0x15fc4ec84c50b3a 0x1d5c401810b118e 0x43c38880df01a6) (w 0xbfc29b49d980b6 0x2f3c1fc826b05fa 0x35cc57a84cb184e 0x1d642af810b1742)) (q (w 0x246df87f10f9a 0x1d7c3cf8bff0c36 0x44408787570f4a 0x42c2e447cd8666) (w 0x2db608787571006 0x2db43a78dcf1871 0x15543e684c5098e 0x231c02d86e713b2))) (q (q (w 0x44406980df01ba 0x1c4409181210216 0x73c0f488a68243 0x1acc1b689208f9b) (w 0x7fc10982a10692 0x1f345e982ed04d6 0x144c28d8dc907aa 0x1074199857f09a6)) (q (w 0xa8414e872293b3 0x2f4c176826b0426 0x3c46e48c230f9a 0x27642aa8ba10b0a) (w 0x43c08883331ae6 0x1722078c41d0216 0x24824ecc4c7098a 0x1d0c3a58c231806)))) (q (q (q (w 0x48420e80f113b2 0x1d64401879f1b7e 0x1d5c3af80090ec6 0x231c02d83330dce) (w 0x34c06f80dd01a2 0x48c085810f0222 0xbfc13440f18e22 0x249466a822d12b6)) (q (w 0x227419286e119c2 0x48c0788095129a 0x3c6388805b0216 0x2ffa090c80b0d75) (w 0x1d5c3af87a50f3e 0x363c62f82668e23 0x1d7c270879f046a 0x26341c289a0913b))) (q (q (w 0x276c49148c7910e 0x2db62f08990929b 0x2e861338c5f04d1 0x2840cf817b0175) (w 0x19e41a8c9d00ce 0x24c14980a31a69 0x6140c482230296 0x332440740a386a2)) (q (w 0x9440a48c9d079a 0x335454181a104aa 0x1b8443981d1082e 0x42c44a805b11c6) (w 0x238408888d3064a 0x2bd205dc42f01e2 0x2ea0bdc01d0946 0x5ec09281bf036a))))) (q (q (q (q (w 0x1b9c2b08107021e 0x156427888d700b6 0x320a05dc0f10aae 0x9542a0814d0292) (w 0x335454188350342 0x12b469e805d082e 0x127c28785130af6 0x15746cd8af509a6)) (q (w 0x239c46b805b023e 0x32bc2ab855909e2 0x41c085889503a2 0xc9405d855f021e) (w 0x10bc078811111a6 0xc9437080a2833f 0x104c5a040a3885e 0x150c03380a3079a))) (q (q (w 0x236c09281bb106a 0x67c00c8461003a 0x16c471811111a6 0x7442ab85950ab2) (w 0x10bc078810b112a 0x174400e812480cf 0x28e2ac8557171a 0x21cc5708b3311d9)) (q (w 0x234c05188e100ce 0x42c44a80bb0222 0x19e07888e711ae 0x134149814b0339) (w 0xd844028c9d05ae 0xdb45f18403179a 0x44408588d3112a 0x73c21783d50dc2)))) (q (q (q (w 0xb8205dc10b112a 0x21cc1b48ae10d8e 0x225405d836d0806 0x2354088810b11a6) (w 0x238c2ab859500ce 0x36ea033c0f100b6 0x235444a88d31666 0x238c088810b0176)) (q (w 0x19c06e887300b6 0x323c222405b81e2 0x26c41e140678e76 0x23c41038341063a) (w 0xd041d88d488177 0x279c44b40f1840e 0xec45cc8aaa833b 0x81c1a0831d01e2))) (q (q (w 0x3c40ce88ee81e3 0x17b435d83190176 0x132c268858109c2 0x1d7c3e386e70b52) (w 0x1c841a040bb889e 0x23c2078cd2d040e 0x2ec078819f8e8a 0x42c087811108be)) (q (w 0x20042ab855909e2 0x15842278d9b102e 0x6fe0af81070dce 0x1aec18c8db713e1) (w 0x200408585a90b02 0x1d7c0fd815f1b36 0x43c0838af508f6 0x4442788561089e))))))) (q (q (q (q (q (q (w 0x94637385590aae 0x166465287451269 0x6fc57a847904a2 0x1584227810f020e) (w 0x155c2ac84f10dce 0x13846d484d2837f 0x2ccc4844251889e 0xd02170c8ef112e)) (q (w 0xb8410384138766 0x42c08880bb1842 0x2004087855709e2 0x15842278d9b102e) (w 0x156422f81070dce 0x2b8407888748177 0x2ee0df85570176 0x174643b8dbd10dd))) (q (q (w 0x166c0da89351949 0x20d62b08479089e 0x222c2e8859909a5 0x2bd40928479106a) (w 0x366c0df80bb02f6 0x42c08781070222 0x13c43738561089e 0x226a05dc5570ab2)) (q (w 0x241a0dfc90b13ca 0x6fc17f84250682 0x2fdc133826b045a 0x156405d801d004a) (w 0xb8205dc10b0222 0x38447881bf8e8a 0x42c08883870176 0x23d205dc11f00b6)))) (q (q (q (w 0x44417045d1802a 0x335445948358216 0x235e116872d1246 0x1a0c3da82f314f2) (w 0xa9418c831d074a 0x2ac41a0866b0cf2 0x44441a8d2d040e 0x1d7c6cd88170216)) (q (w 0x1b9c2b0844f020e 0x15642788595021e 0xb2c05a4a838aae 0xc743da82f104d2) (w 0x71426885810d76 0x26ba555c5a9011a 0x3294456891d1666 0x37541008aab0b36))) (q (q (w 0x11ec250847903f6 0x20640bd8af5024a 0x107408581111506 0x1e4c6cd88010ebe) (w 0x1d4c3b687570f4a 0x1b9c2b0844f020e 0x155c2ac84f1021e 0x2a0e20186189033)) (q (w 0x23f45498aab90ea 0x17cc07888ef112e 0x178c4c84b8d8b2a 0x11e465281a50af6) (w 0x5ec57a8125093e 0x20645708599171a 0x155c2ac859509e2 0x41c088811f0aba))))) (q (q (q (q (w 0x1584227810b021e 0x186447b48198dce 0x16542cc84d308f2 0x23d25c6c903089e) (w 0x16b40a48013001e 0x68439d85290b66 0x15545498a190c32 0x100c2f98547171a)) (q (w 0x2e36217889711de 0x1bd44f186d319a9 0xb845c68ba1045a 0x23bc44b88fd0f9a) (w 0x20640708a8f0246 0x4446cd875f0f3e 0x113c085810f020e 0x20da40cc6e70ac2))) (q (q (w 0xf7443a81b31ba6 0x23dc4848403088a 0x694477889711fa 0x2f3626885a8971b) (w 0x1f0c3e3875d0ffe 0xc740b582990786 0x10745c68ab10682 0x23da5e7c2ed0b2a)) (q (w 0x23bc44b88fd1556 0x1bd41b54aab8b2a 0x2ebc21f838317a7 0x2ac41a08319074a) (w 0xb045e78ae11556 0x99c135822d05da 0x6942788461004a 0x15c5fb85570ab2)))) (q (q (q (w 0x42c05d881901be 0x2ee08f805b0222 0xc6458383b313e1 0x81c55883410cd6) (w 0x156422686e71a5a 0x24d42694819906a 0x309c0928513036a 0x366c57a8daf00c2)) (q (w 0x32bc08781070abe 0x155c2ac84f1089a 0x2eea40cc6e71032 0x23d412c854300e6) (w 0xb8c0268acf1912 0x1b4c196873f0346 0x67437a841713ca 0x240c6cd84d30a1e))) (q (q (w 0x42c44b81d1112e 0x23f4549887511de 0x32bc2f980f10222 0x1564278844d08b6) (w 0xe1c40c8ae10aae 0x13608f805b0176 0x144c0d28b6d09a5 0x309c2bd81250a56)) (q (w 0x366c57a849f00c2 0x47c2ae81070abe 0x1654657844d021e 0x1ce2ab855909e2) (w 0x192a0cec10b05c1 0x42c34182f311ae 0x366c3af87b5102e 0xc7c18e83a51362)))))) (q (q (q (q (q (w 0x17d455883410632 0x34b4103866b0cf2 0x11342ca810f106a 0x4442ab855909e2) (w 0x2a0c44b425980e6 0x23f454988ef0216 0x96457080f110ea 0x1cc2f98111009a)) (q (w 0x16c2ab85590b2a 0x3840ce404d8176 0x1d7c3d840738222 0x1ce3a2807281e3) (w 0x241a12cc3dd0709 0x206648483858e82 0x17cc03988f104b2 0x38447e8a8f01a2))) (q (q (w 0x20d63a6890680e7 0x16c07088f101c2 0x3c04c48d7809a 0x1c242bd85390a86) (w 0x6242f182bb0d0e 0xf7436e872b0bca 0x10bc0f485b519d2 0x3c00985d08133)) (q (w 0x23fc04c88188ba3 0x1cc2ae80d1151e 0x38447e88d7023e 0x2792026c05b009a) (w 0x21d2039c11f070e 0x2e342018ae10c32 0x23bc44b88f700e6 0x2fdc0c7811111fa)))) (q (q (q (w 0x11842ab85950176 0x99c13582ed045a 0x16c06f8559004a 0x27c2039c04d00ae) (w 0x375246bc11f070e 0xa2c28d87a50c46 0x99c13582c1141a 0x100c6d089a29507)) (q (w 0x19b448e88ad0c46 0x109414c88d71506 0xd0418c86b9063a 0x9ac11680731562) (w 0x13c4012855f04ce 0x15646578111031e 0x37c02b8bf70aae 0x2ec02680050002))) (q (q (w 0x274a002c05b0dce 0x15e36e804d87ba 0xf0a039c74b120d 0x1f1c18e89b10e9e) (w 0x1d7c2fa8ab10682 0x41c2328d2d040e 0x1b9c2b0844f021e 0x155c2cf85591502)) (q (w 0x174c09240bb81c2 0x15642ce80bb02f6 0x113c03980e10aae 0x1b9c2b08107021e) (w 0x110c59983828177 0x1f1e20581cf07ba 0x23c43e387431211 0x225c0518a8f0e9e))))) (q (q (q (w 0x2ec2e188f31206 0x235e002805b023e 0x247418c838713cd 0x22b408886bb0f8e) (w 0x19c433789af1116 0x3842ab80a30b3e 0x170c46b8a810bde 0x16c37380050176)) (q (w 0x82c1a04005823e 0xed419e40a38762 0x2ccc4f388ed0632 0x234407088d5070e) (w 0x42c44a811111a6 0x2ee002811f00b6 0x2ccc30c8c7b11d9 0x16542ac845f11b6))) (w 0x100c46880e10aae 0x44446988e10176 0x1402d810b112a 0xf8f)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6198574430962116272153),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(19,66498889919009148548358277),(22,972885833756647557),(25,8412530502476195242009),(27,604186074354943536044875022504),(38,1139544860908855453),(43,1139536614571647133),(45,6678478016600699740185),(51,58337681405925166530429072),(57,12080390196),(71,54707730715239597847609369),(74,1491011),(76,626466879183574066222173716628),(81,454899300049461268),(93,7084306386222309875737),(99,1270064574955225115),(101,837758051981418645),(102,184665178586120209),(120,163425616602537183589726994436),(126,98966516727957),(129,495452590638030889),(144,122106083105086464753877042),(161,463926292258414633),(167,139103590424749),(171,8043649699386536173714),(172,139103321890973),(174,65893578449967793822720146),(189,247610980067397176060280905734),(206,6641386360721612636185),(207,105565196886068),(223,810683670678896670),(230,7084274891259944075280),(242,869283249304879120),(251,2150150839503328814783444000325636),(252,548888),(253,222108194734179),(254,218259904036963),(260,3837377657284981858309),(262,454892702778163205),(263,722988418740655753939327975428),(264,10773348923201055662084),(265,10773348927599370608644),(277,12885696576),(283,463926292795170823),(286,10846928735012546469894),(287,10847144907794660253702),(288,10847144912192706764806),(289,10847144912193109417990),(296,305312625766227850765324330207876149994511250921406468),(299,70126220951332925597876358),(300,9335079445720085012628),(325,1769972931565568044),(341,968380035106078879),(346,1139516820744765464),(347,579422435209311035507206201492),(359,531454995955310607),(367,1107986675685302447),(368,810716106271916062),(373,8633945522391370424465),(387,1053948428160475281),(393,574462213456984020530377130120),(394,105564995911824),(395,123159329702032),(401,76472970796820940098805928),(408,100067639189659),(420,846777897163456660),(425,9334921797192333394068),(432,104465954168998),(436,1107989974287311029),(450,12080619572),(453,531458295094239270),(462,579414275993158908073238290580),(463,12953510069),(464,46733807820825),(480,139103724642463),(486,1053946228801650845),(500,5111771392894879038909064716451988),(501,1135011022027219100),(508,52842735543662327129817483431800717316),(515,579414275993158905325264560281),(518,139104597278781),(519,128655679742124),(521,292763115253374996),(525,9335160492370966266014),(527,224307217989731),(529,15906668685),(535,235),(537,1139534415279685789),(549,80273342496835),(552,16912810024),(553,108311694327940),(554,109411205955716),(555,116008275722372),(556,124804368744580),(563,11953940561512800755716),(568,112163609419908),(569,125357748953253),(570,70126110225834137407889544),(577,12027736546106405347334),(578,12027736550504854511622),(588,40878466961410820634091620507504132230),(589,1035941177416278150),(590,1035945575865442438),(596,3136131157709478371345),(617,15053020595190753755202),(619,112709740839044),(621,137454927274174),(622,113809252466820),(624,252563344724350999821138575364),(625,120406322233476),(626,9334876759545651339412),(627,213861857525859),(631,37480722203630075017445425),(664,7969898764534040174740),(671,8560262140434175893637),(675,68726255427661),(676,1040437629144195247),(680,119861130453138),(685,414377899526103069),(690,14497276102),(692,569517707998579925213238411432),(693,3285287),(708,1270082716897075218),(710,16913375373),(712,7969714099904672661589),(744,8634058124478226268212),(759,5704802357),(771,1040449724912705683),(772,120960977617050),(777,1062977070777794724),(780,68010194826044964005470365),(792,1071984270166999238),(798,59380540940324),(805,4169419053361002782758),(811,4169292949822187552793),(825,4538430527368699109414),(826,3837283095438648746001),(827,67707741920127233496948889),(832,13429734148748914294828),(833,13429788193594314162220),(834,13429788191944442740780),(839,138554371768492),(840,130307430383788),(841,138554371571884),(844,1648379043718676558),(845,1648379043718479918),(846,1648378493358686254),(850,131407076245678),(887,3837314623934776664072),(898,1751968433023172666),(904,141574414324461043250913283661286479020036),(918,139104060407996),(920,382838957366747161),(925,1949886),(926,1035927980457377879),(937,1751936540138848260),(938,855771900802211987),(939,1769950938648330244),(940,1787965337157812228),(941,869298094524981415),(942,1751958533056086060),(943,1823994134176776196),(944,3318039),(945,1842008532686258180),(946,75566866777478066511241399),(947,178283313818643190094904737796),(949,3350793),(954,3350799),(956,3252501),(958,3318037),(959,19949268407122526182883332),(960,3252503),(962,833250047998459944),(963,3350807),(964,3186971),(967,3350811),(971,3350817),(973,3219749),(974,3285285),(976,3350821),(977,3186983),(979,3252519),(980,9297884160865784561694),(982,3350823),(983,14757656497436332810258),(984,14905230450026009223186),(985,1783483730447679532),(986,1819512527466643500),(987,1842030525603495980),(990,14352044320389790793794),(991,14499618272979467206722),(992,14794766178158820032578),(995,50778721801498101686116377),(996,3350845),(997,3187007),(998,869283249305419806),(1000,67707742005690678144827401),(1002,3252549),(1003,3285317),(1004,3318085),(1006,3187015),(1007,2150187984958800258232302042628102),(1009,14942340130748496445506),(1010,56631627399206),(1011,14610298737421724516418),(1012,60480052568102),(1013,1139511872942645421),(1014,1801508028924248122),(1015,2271892347914856037619194541916176),(1017,3318097),(1020,3219805),(1023,3318109),(1026,8449437548707872874653),(1028,1837536825943212090),(1029,1819522427433730106),(1030,8194816467083355486296141260275716),(1031,756685010740740136),(1036,16912908340),(1037,1026940575633997924),(1039,900800198816596040),(1040,80273342496852),(1041,864771401797632064),(1042,1134987379439861884),(1043,80273342496880),(1044,981902380337037398),(1045,819735405523927094),(1047,900803498021822473),(1050,12080128052),(1054,9003056070092773687460),(1062,9334921797190722723889),(1067,8117436686676624883865),(1068,684627416702812184),(1076,4989943235025432809177219735035940),(1080,15053034108739421585474),(1085,9076843046387410583591),(1086,8634116662475946909868),(1094,292172589835410787593466814505),(1097,626473226745166385817568379052),(1102,9500875786090858470990399611101419866932400668676),(1103,711649014467035166),(1111,7933005276386621071508),(1114,8449455565305607004329),(1115,6752269527285920596103),(1116,9335165015761937170613),(1117,3726625152843020312601),(1118,1035908187637710950),(1119,9335097462319832539309),(1120,139103657713870),(1121,1040449725517078681),(1122,9335065929974206136480),(1123,564558995521572183847755055132),(1124,7121298999747529662617),(1125,76472970796818191319736488),(1126,123314344747336099095494722),(1127,1053948427958984857),(1132,1008886589873487968),(1140,6789194545579405934629),(1146,810728206269186100),(1154,3726625148993387438100),(1158,8302007725051778171037),(1159,9335106449725059424416),(1167,7933005276386621128857),(1171,76473192036146037067686053),(1179,4549520817836272895047241051886736629379178524),(1182,1013430876934217881),(1183,9335115479466718453917),(1185,3984965149811403989012),(1186,14027448510),(1187,3984965149812410720297),(1189,3837377668281373466665),(1190,8117436687227991064630),(1191,1134992872366907445),(1192,562985691106394148),(1193,2150098844208105591415719610859524),(1194,135252279746719),(1195,8560329705973257527465),(1196,9335178535359596953804),(1198,32989040254996),(1200,8449437547607555735699),(1204,15302459497),(1213,21460868502579972908687364),(1219,28412966728615186464415748),(1225,2028468767024873448570838644211716),(1230,9335151503865019818162),(1234,463926293332418598),(1238,67792777968065419576748815993490915332),(1240,468429893160902701),(1242,56631157776457),(1243,56631359103055),(1244,126456051867702),(1245,128655814025388),(1246,9002880402216092672153),(1247,118761685926086),(1248,1053943480156831916),(1249,8560329680133324923046),(1250,9224443999131689926814),(1251,1949907),(1252,14497276114),(1253,8302007711854551572616),(1254,833265447134036008),(1255,139104194715838),(1256,4353927054535982620742),(1257,139104597278908),(1258,869283249036984350),(1259,9335043392725152350238),(1260,1576312652513779742),(1261,139102986444981),(1262,139102986346669),(1263,977365238222061640),(1264,977365238222078024),(1265,137455463833759),(1266,101167352037535),(1267,101167352135839),(1268,8597047484457519939624),(1269,833250047998476328),(1270,833201119059836952),(1271,10404369007379187195922),(1272,7084378484498277859353),(1273,14430126278),(1274,833265441161150488),(1275,8006751703237483102272),(1276,8006598580850152505374),(1277,139104597409980),(1278,118761685852295),(1279,7121168378863580069916),(1280,9113790554088039424148),(1281,1053948428160475305),(1282,106115691282516),(1283,118761685328007),(1284,8006589573650897764380),(1285,30240126828564),(1286,262470492037476332793191841836),(1287,8634089642527450128541),(1288,1139548159443738805),(1289,869295894964723865),(1290,104465954169010),(1291,855785096552456327),(1292,123708011438222),(1293,46733808017437),(1294,3837386693623106936873),(1295,8486403092793753395252),(1296,1139548159443640477),(1297,76473561155696537263022254),(1298,833250047327371304),(1299,6825997952930667626524),(1300,1024107),(1301,1053947328648847525),(1302,7969822201690503487641),(1303,125354526973976),(1304,139102986346653),(1305,69822882570179959277822084),(1306,9334881264245931221140),(1307,855785096552505513),(1308,6641553030194527731764),(1309,7895931627206777421888),(1310,725165861937872960),(1311,725165861937872926),(1312,139095536541757),(1313,116010826260646),(1314,1139534415481462938),(1315,101167352135846),(1316,1013428677374107801),(1317,135254628827351),(1318,8523301086745796616327),(1319,1139548159779184797),(1320,139104060407987),(1321,1126020867819806867),(1322,10201079832),(1323,8560158544446727987336),(1324,968375087236792486),(1325,9334921797191997825177),(1326,7969898750789071044753),(1327,65289410679057909577621637),(1328,16980558062),(1329,160630891546948053997577512417430362701828),(1330,3800484172986658922532),(1331,623995532908949338447685451972),(1332,1139539361270243502),(1333,8634058124478226407589),(1334,32989040255012),(1335,2150183033198643116711202311913476),(1336,76473561146694288360972484),(1337,9335097462319832735908),(1338,531458844581601318),(1339,1139539361270186141),(1340,3837377660034230853670),(1341,8633932011592622637225),(1342,76473634987712128990462130),(1343,50583239565341),(1344,53332018634781),(1346,76468284715774289694335017),(1347,8412616123095850721344),(1348,16845750444),(1349,8633945522391034880157),(1350,55531511914569),(1351,810733700538114069),(1352,7121298999747529662621),(1353,8412616116498780954676),(1354,8412616117598292582454),(1355,100063075033119),(1356,9002857885317668872356),(1357,8634116660276118233255),(1358,382836208453320729),(1359,71637267518359673010102420),(1360,9003056068993059692581),(1361,35667370430758767011749926),(1362,1053948428361834670),(1363,7084401004151520624668),(1364,990912328638914717),(1366,7379400237759766667285),(1367,9002839869819446468756),(1368,382835108740366361),(1369,756683907134595081),(1370,9335097462319832473764),(1371,13221142548),(1372,32989308690468),(1373,68009493773195773224362132),(1374,4949482415780776796520441406890021),(1375,139104731644094),(1376,819741999438938137),(1377,8523260544995784310824),(1378,382838957232504861),(1379,562996686222671901),(1380,9999974485),(1381,8412616123096320614464),(1382,828750302635261961),(1384,67707741933638032379027604),(1385,7084252354570109820981),(1386,125356406022196),(1387,70729281746453355025399953),(1388,76473192198282221259759776),(1389,8633945524590595014801),(1390,8560329707622726180999),(1391,125356540239926),(1392,68725181227028),(1393,2150128559605231334346751075393563),(1394,1076488969305669804),(1395,72240439020971640621367440),(1396,76472970796818189708927124),(1397,1040451924943102153),(1398,55531042054164),(1399,70729281750956954652770452),(1400,137455463833783),(1401,137453383458999),(1402,247610980104290664207699984388),(1403,869298644079460476),(1404,1053948428361777309),(1405,8412616123095850680340),(1406,626468390451434468412533047456),(1407,9076694401758298259591),(1408,8781695141208258961583),(1409,9335065932722111774748),(1410,7969822193993922060423),(1411,1382806833200303608436959859097664609058979844),(1412,9335065929974206242976),(1413,8412525992278625779732),(1414,869299743522979870),(1415,972878685320454277),(1416,6936804533563037032601),(1417,4169432575156343218193),(1418,74356059178275094828277920),(1419,9261364506677715837076),(1420,1000283964893958972723050209298),(1421,9334899279194195927108),(1422,69518842933491073288577048),(1423,869295895434641574),(1424,66497856896837421320347796),(1425,106115221610677),(1426,1053948428496117941),(1427,73753035317191151377784965),(1428,1071983718196297894),(1429,1022420481855627428),(1430,1044962122311188646),(1431,1022418282630906004),(1432,1126035159524974767),(1433,16980041887),(1434,1067476821242126496),(1435,73752924623199418436657316),(1436,35667370430758769629257801),(1437,15301681193),(1438,1040432681274720391),(1439,100066162245719),(1440,855780147206545553),(1441,9076874545743393079471),(1442,1139511873076871343),(1443,4353927054535982620710),(1444,1040435979876753589),(1445,79169199677481),(1446,8486367012868504215616),(1447,7084364967100782395422),(1448,1053943480156856492),(1449,8412422446875625267300),(1450,463926292795432998),(1451,68725181546525),(1452,9335106447526036168885),(1453,1134986279256465449),(1454,79170474745897),(1455,8449478083853298245780),(1456,85772108734599),(1457,1139541563313414316),(1458,869295894964854944),(1459,1139539361538744494),(1460,68725181423645),(1461,138553766936681),(1463,73753035317191152250495140),(1464,16912449601),(1465,2064449),(1466,13422633001),(1467,101167352160415),(1468,1135007172259709015),(1469,9335115476717939490980),(1470,1108014162871943327),(1471,1134992875521220628),(1472,9298185943824139460677),(1473,125355601207437),(1474,100617461948569),(1475,123709488177287),(1476,4058752127208035762214),(1477,15435898981),(1479,9002857885867424759941),(1480,4624934140076169162931527503552660),(1481,3726656680789190877209),(1482,130307430523045),(1483,9297717489193711812632),(1484,2150190453584585897409895756611588),(1485,16980558014),(1486,54429382639636),(1487,73751411787513494880100505),(1488,722988418703555085364703068164),(1489,50583239368729),(1490,76169004915578754046541854),(1491,1013428677307007121),(1492,5963285945831363328468749115490310),(1493,16980304062),(1494,4501537034271128436773),(1495,106115690315806),(1496,9002880406064719110308),(1497,130307430523052),(1498,4501537038671322587186),(1499,819742003801284632),(1500,1139544860908814523),(1502,139102650900639),(1503,1139544861244358813),(1504,9335178535360200810684),(1505,981897982156210240),(1506,70124486763719268796407943),(1507,8560262142083443769477),(1508,14831755284),(1509,1013416031648350367),(1510,105181121580940961096761372),(1512,98966516703367),(1513,104465887019174),(1514,549504032302391351),(1515,6174711875),(1516,869298093987979421),(1517,9335020885181033152542),(1518,307042983687519092713074475052),(1519,3984965149810598518789),(1520,13429788193594314162225),(1521,9002880406064719110292),(1522,262472306053458110236139733022),(1523,58830852235300),(1524,1012666387970130053185056866310),(1525,549504032638279730),(1526,14698602694),(1527,55531511914573),(1528,563005484866117705),(1529,4353900032388327940143),(1530,76473560971027511392895124),(1532,67793163348704680587185952576523223044),(1533,1010191112317746775529590734914),(1534,58337460013472183867310204),(1535,400220582430492951235215441899464352120836),(1536,869298644079050780),(1537,1139516820879220884),(1538,106115019702326),(1539,16912228436),(1540,860252403705200678),(1541,468429893161099341),(1542,486445941273698372),(1543,83069744549394728829604359559300392495053092516052996),(1544,76473191982101192137539732),(1545,1139516820879220900),(1546,752158315127275528),(1547,468429892825489444),(1548,9335043399330074755220),(1549,307042983687456031321362907180),(1550,990891432146198592),(1551,5719941592802475300182913255194652),(1554,19647221428669554555518988),(1555,3837283095438648746009),(1557,8301904132363603345561),(1558,3837107435808439205893),(1559,1648378493358686247),(1560,968380035508920501),(1561,794708),(1562,8117432183074782183452),(1563,44531004028663239178086170507977293828),(1564,16913006689),(1565,9298285048309339881502),(1566,58830852235332),(1567,1139544860976062652),(1568,70730204196258027646017668),(1569,14905446628855839596585),(1570,163423802254450952530827460612),(1571,36875705900513244815269909),(1572,4612154448320146055213),(1573,3837386668332527419400),(1574,8634058124478226432072),(1575,67707741920127233496916116),(1576,9261364504478491115668),(1577,14497276051),(1578,135254360342599),(1579,9076843046386672386214),(1580,3837386691973973729321),(1581,119860593524848),(1582,1556591),(1583,10773348927599706152964),(1584,127008090284164),(1585,9002857884217016221843),(1586,68725181227033),(1587,70126220762173494038659208),(1588,1315888263552030488972578404796024352996900868),(1589,7969898764533436194951),(1590,74355948497810652570968233),(1591,454914145603756037),(1592,1886474563802689492889026859040774),(1593,831924723608170158329017245737),(1594,1013428677307343008),(1595,7600779221730224898182),(1596,65289410679069454651039877),(1599,3837377677628094857224),(1600,1108009217821393049),(1602,609131788111892360949530787975),(1603,125355600715816),(1605,1076488417872240814),(1606,9003065051450418045076),(1608,7969822201690503454867),(1609,9076653866610255323270),(1610,1107991623554752690),(1611,58337681387912967379746973),(1612,92366023761960),(1613,106115221610662),(1615,139104731275447),(1616,16980123831),(1617,50583239565337),(1618,262470492369526738817313349636),(1619,1053948428026110109),(1620,8117436686677362835496),(1621,454914145604149268),(1622,508966138433806372),(1623,52232909922324),(1624,1126035162276544687),(1625,1040432681274720425),(1626,46733808017433),(1627,2064481),(1628,8523413684433733386406),(1629,436895897662758932),(1630,6789163014883583885457),(1631,104465350000799),(1632,98410317651988),(1633,8449437548707872800916),(1634,1013430876934512793),(1635,1013430876397641885),(1637,1044962122311262409),(1638,7969898764534040232089),(1639,8449455562006065258644),(1640,8301940157860812161177),(1641,810740302977540228),(1642,100617260679327),(1643,9002857885317668872340),(1644,382841706011574301),(1645,1031424932129874068),(1646,1013430876934234269),(1647,328801260268757000),(1649,119860593524820),(1650,137455464136910),(1651,549504032302358581),(1652,1139540463197888669),(1653,123709823385681),(1654,1103508914581086361),(1655,8523251547150365376678),(1656,26296571794562482897592324),(1657,1139514621720789020),(1658,1040457421293019305),(1659,15089819494550180372486),(1660,981897982155882520),(1661,1728702),(1662,8634089656273023344775),(1663,15435898953),(1664,1013397337668722830),(1665,76473782561669116780339374),(1666,1139541559890772080),(1667,120411020517574),(1668,67707741933633084106899601),(1669,123709488152729),(1670,9297992271997732044824),(1671,16040902799),(1672,12027736547755672788998),(1673,74356059178275094828277929),(1674,130305551278212),(1675,1108016364646875326),(1676,1031430430090764457),(1677,130618134431408136),(1678,3837377684775725768740),(1679,118210990121095),(1680,563014831184764978),(1681,869295344739205279),(1682,70124745022643199228035236),(1683,7121298999746523029657),(1684,1013430876330598560),(1685,1040437629077045417),(1687,9002961468658854166676),(1688,1013430876934234265),(1689,7969898756287098986644),(1691,130307430383793),(1692,137454927143102),(1693,34088551882790),(1695,9335178535359664062637),(1696,9335178535359059951789),(1697,44863351597381040143491275976083636230),(1698,1071983720276615337),(1699,2150158272886700134584118252052486),(1700,7383104138712711144528213442920489),(1701,247607956756593339174915981316),(1702,120897157285471835579170866),(1703,1008926177124515936),(1704,262470492037476332790507159556),(1705,10201341976),(1706,118761685704851),(1707,454892702778335252),(1708,869299741644218392),(1709,85765463941141),(1710,8781690621112601616550),(1711,16980492503),(1712,8744747577974843482260),(1713,7969961801733610045575),(1714,2028404386586195586886435954900998),(1715,4746561748331088942179590742327429),(1716,1067459227310989472),(1717,65289410719601851297374341),(1718,2028486098790218399601680219283477),(1719,76473782561643823784394817),(1720,19949194611139032291262468),(1721,119687567288493311217205314),(1722,9224480053220697628844),(1723,16913006705),(1724,17614096571487847391846150224063021060),(1725,20771337597365468860754538394114605085),(1726,3837161484502867968005),(1727,3837251556495415607321),(1728,144297005627674727207321776929832091926532),(1729,120896935875003352747507730),(1730,69823768090473733498855577),(1731,454910296507981849),(1732,3837377666631099293704),(1733,3837251556495415607313),(1734,1108012516356276359),(1735,3837386668332997222408),(1736,4353895506245625225257),(1737,463904850171043881),(1738,3837377684775725506565),(1739,463926292795146247),(1740,3837283095438514528281),(1741,1842020080779730948),(1742,8302025742745802571921),(1743,828761848245551165),(1745,99512245297180),(1746,67793143096009265356912377650185904169),(1747,531478638341349426),(1750,2515281263158786803703400460992540),(1752,105181121531399714988720156),(1753,139100502753310),(1754,139095737548830),(1755,4362518558),(1756,47833118326809),(1759,14757926742551167402002),(1760,555361594152593699966346006912925086269446),(1762,140213118500505720982149428001397092171780),(1764,815237298756435996),(1767,1139516263136411678),(1768,9334872255941459755036),(1770,727940178934492589958258294790),(1772,16913006656),(1774,626464157476630468185081511990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1969221,get4 s1969221 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1969221 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x299a46bc57b0bc5 0x1b3c2bd853d096e 0x1ce42f185e50d7e 0x77420186f51666) (w 0x44408588d3112a 0x238405d87c711c6 0x156422d85950aba 0x1446880e10aae)) (q (w 0x16e217811f00b6 0x16c05dc74b11d5 0x10341a0405b800a 0x2e0c6318822896f) (w 0x9c099818900d6 0x78c07a86df19e6 0x24a443c893b13ee 0x31ac4114027925e))) (q (q (w 0x226c1b881d718f2 0x30408a81131216 0x21240ac886c8f8f 0x9a0acc85110c2) (w 0x5642f985951b46 0x21d42ba893c804f 0x9c47e88f39526 0x16c2cd859902b2)) (q (w 0x9e22f85f30b2a 0x24f64298b331095 0x2eda541c1150226 0x1a8455f8b630832) (w 0x134c23f88650de2 0x274c5348a830ec6 0x1140fc86df13ba 0x2aae21786e70ac2)))) (q (q (q (w 0x2154555874510d9 0x13c42ca805b10a2 0x155c2ac802708ca 0x244459988a0959f) (w 0x245c5c288a696db 0x2e366db8dce9707 0x1d8c08a8113172e 0x155c27881f909a6)) (q (w 0x2ede2ac8465008a 0x242c1b889dd16a1 0x2d425ddc42f1276 0x24845e7c42f06e2) (w 0x28b25fbc74d13ba 0x2f3c43b4a2d86e2 0x165438389dd149e 0x594621842c979f))) (q (q (w 0x16a40d58199027e 0x1d7c3a983ed0fee 0x1bc41b8811306d2 0x2fdc4d48923172e) (w 0x165402d81f91776 0x1b9c2b0804509e2 0x226a1b4c02708ca 0x2922610c9f71a62)) (q (w 0x15d459f895909fa 0x1d344b687070e4e 0x117c2f986df1842 0x2de42ba8d309847) (w 0xd5408c8c231702 0x14642f9859506d2 0x9c5678bb708fe 0x158402d85570ab2))))) (q (q (q (q (w 0x1d344ca43698dce 0xda4614c92f176f 0xda441a88f086d3 0x318e38a86ba86d3) (w 0x21e448581e31459 0xf7c5c84a2d93ee 0x117c3a28a2c98f7 0x31f63898d76945b)) (q (w 0x17840a6853d18b5 0x75c07a8575056e 0x31f459f888f12da 0x4543b184d30a1e) (w 0x16c0fc8a2d06aa 0x158402284f10b2a 0x10bc22f84650dce 0x9c2f9859511e6))) (q (q (w 0x9c63e8994804f 0x155c567836915c2 0xad443640278ab2 0x1ac412436990a2) (w 0x35ac09a813901de 0x7bc1918b810aea 0x276c4cb48f386f6 0x2b3e2f988f3145b)) (q (w 0x2a4c641c5751989 0x16c1b48acf11fa 0x102c30c4acf8be6 0x214c08c884b1913) (w 0x21444308849073e 0xf545c84c8f90b6 0x32761bd8b9181ea 0x7bc64e8a090bc5)))) (q (q (q (w 0x221451e8b909993 0x2e4620e837b1992 0x28e4664c5750bc5 0x323c5c888fd1526) (w 0x9c20e8acf15c2 0x17cc2ab859500b6 0x1382013c55908be 0x3240048d831b8a)) (q (w 0x1334268866f0d76 0x119422f80270ce2 0x1564278805b03f2 0x1b9c2b080450aae) (w 0x338630e86ba804f 0x1f9c3cc87a717fd 0xbfc1354d2d8f7a 0x5ec555886b004a))) (q (q (w 0x21b40ac8a830b36 0x114278859503f2 0x2a0e42886e70ac2 0x1eb43b1811517fd) (w 0x2a0a698c4d30f42 0x2a0e2ab85590e8a 0x102c0ee861911ad 0x2b84425884911af)) (q (w 0x276c429886d0232 0x21845418855073e 0x155c2ca855d10a2 0x24a44fb87c69507) (w 0xdc451a47c795ea 0xd645d04d3581ea 0x107c3cf8d3d8d76 0x242c08a87630ebe)))))) (q (q (q (q (q (w 0x16042cd88791a6a 0x128c23d8d3111e2 0x23c449d87c708f2 0x2ffa3e3c04509e2) (w 0x139c20f87990f5a 0x1f1e3e3892e9a63 0x21dc43783711395 0x274c5d083e300a6)) (q (w 0x16042cd86bb0c3e 0x1e842ca847f14de 0x1b7c27884670fb6 0x2ea26c1cb6d0aea) (w 0x6dc38283f9050e 0x18c35d8bcf05fa 0x120c5ff81fb0996 0xb843ec80c91b06))) (q (q (w 0x2bd408a8113172e 0x1e8c3e581f9008a 0x1dac3d087d30fba 0x2e0c27884670fb6) (w 0x2bd408a811305c2 0xfe602284f103f2 0x34c435d85811a59 0x34f2382c7110192)) (q (w 0x1dae20f879f0b02 0x4543b1875f09a6 0x11e4251847b0e0a 0x13c40fc87c707f2) (w 0x4645dd43f9808a 0x1f1e478892f1842 0x24843e5c371148d 0x291e2c086bb0632)))) (q (q (q (w 0x6ac57183f10331 0x1dd42d4811d013a 0x134c50687f70f02 0x2760fc87bd0fce) (w 0x99c30f8be9083d 0xfc409f81988eeb 0x1d842d4811d0356 0x1e943d587f90516)) (q (w 0x27428c847f1baa 0xb040228775148e 0xbdc17e8267045a 0x292204ec26b05fe) (w 0x2d2c59f85750a86 0xd544ca82ff12da 0x1f1c17f8907013a 0x118400e802504d6))) (q (q (w 0x13c42ca83f90006 0x323204ec6e70ac2 0x242c37080f506e2 0x10bc47889311b92) (w 0x2bd401282668517 0xfe60bd847b046a 0x1e0623084791aa1 0x37623e3c57514b9)) (q (w 0x156404e87130e8a 0x16c0138a830aae 0x1d8c3af876a813b 0xfe40bd84610f02) (w 0x1dae2788045022a 0x326a3fcc39f1299 0x1fe44778a4786ea 0x2e5c4eb82e08ff3))))) (q (q (q (q (w 0x317c3cc87530226 0x7e41348267004a 0x276c17049d7808a 0x275c0bd8113172e) (w 0x16540fc87f9045a 0x275e20e804509e2 0x22ca5d4c3d70891 0xdec0f78ba91426)) (q (w 0x23da5f4ca2d179f 0xbb45f488fd1906 0x5ec57a802504d6 0x275c08c81150ed6) (w 0x114278859503f2 0xe724ebc6e70ac2 0x28f407a885707aa 0x10bc20e837b1b92))) (q (q (w 0x21d41ba8a0e97ff 0x10bc5ff88fd11de 0x11245928446941f 0x2c96217837b03de) (w 0x2ffe32d85f11659 0x2e445928967131e 0x2e46373856108ee 0x21d444b8c8911ed)) (q (w 0x8b4641cb9111fa 0x94135826705da 0x4543b583f915ea 0x16540fc8a0f0232) (w 0x1b9c2b0804509e2 0x4545074d2d80b6 0x275c5708d2d02f6 0x16c0fc8a83013a)))) (q (q (q (w 0x155c2ac84f10b2a 0x9c3738561008a 0x275e3a689aa813b 0xd2c221870b1455) (w 0x26bc1eb8a111752 0xdec4de888b15c2 0xc644eb893503de 0x240c4cd86bb0dc2)) (q (w 0x19c433788671322 0x165402d8027013a 0x9e21786e70aae 0x24ec43c8d351215) (w 0x11fc1188a0c813b 0x34b61c786ba9507 0x167c2ca874f1869 0x1d3c4784d318b42))) (q (q (w 0xc08e4d319a62 0x1e1e4668a6f0f0e 0x11e4251876b0e09 0x11427889b508c2) (w 0x13c40fc87868e0b 0x2ffc4d3476b8b2e 0x32723c3c99f12da 0x232c4488bff83c2)) (q (w 0x325264ecc0106f6 0x32744834c9586ea 0x16c2f983690e96 0x34c42d0859f0b2a) (w 0x253419289bc9a7b 0x20c26c1c41d1b92 0x112405981e103d6 0x146413582ed0ba6))))))) (q (q (q (q (q (q (w 0x1f7c012801f0a22 0x4541fc817b15ea 0xdec64e86e11b06 0x165402d81f91802) (w 0x1b9c2b0804509e2 0x2ce2d0859f0b2e 0x242447f805710e9 0x34f438283690166)) (q (w 0x158402d81f91a62 0x16842cf85950dce 0x2f9c0bd82668167 0x24741a8835903fe) (w 0x3d41f183190192 0x222c35d86df1a6a 0x19bc4338903135e 0x167c2d080b30ce2))) (q (q (w 0x15842788045004e 0x7e437385570ab2 0x27442a402780b6 0x27464e8368813b) (w 0xfe61cf89228167 0x3542382c2550c69 0x1f7e072859b0b4a 0x9aa616c01b1859)) (q (w 0x248a64ec01b0042 0x3052698c86d06e2 0x261c3e5801b0042 0x2eec48585a7064a) (w 0x33ca60ac8550b2a 0x30844e984790fbe 0x24bc49a85950dbe 0x14ac25789f69a7b)))) (q (q (q (w 0x6c49785e50bc6 0x34f449d85a7130e 0x305408c889b03ae 0x16540fc892f10aa) (w 0x158402280c30aa6 0xc943e54c158dce 0x34f26c1c9231a7b 0x1fbc2574da1845a)) (q (w 0x368449047ef88f2 0x327413382ff10d6 0x36864c3801b0042 0x310c13480b700c5) (w 0x6641fa83f10486 0x144428c847908fe 0x1da43d28dbf0fbe 0x1dfc3ab875f0012))) (q (q (w 0x3940b4816f02c6 0x11406181f91b42 0x223a031c6e70ac2 0x19bc35d47699462) (w 0x1f1c4b64da18ce2 0x1fbc4ca8845167e 0x26cc2d185991b42 0xbfc1ac876910d6)) (q (w 0x8464e826705fa 0x3440fc89870036 0x1b9c2b085530b2a 0x2aaa3f7c06306aa) (w 0x7b44194aab90ce 0x10645a04da983ae 0x36a44228b3f14d2 0x1b7c4e982fd05fe))))) (q (q (q (q (w 0x107a5a0c42f0b2a 0x1f7c3d9820308fe 0x202c6d082650d76 0xfbc1f9835706b6) (w 0x166c0b88169085a 0x1d7c3ac87630b4e 0x5c602280c301ca 0x16545558b41176d)) (q (w 0x16942cd811906aa 0x7e42b0817101ca 0x5c417f89b30dce 0x305403187ef0b4e) (w 0x1584013805b03f2 0x17c465c40638dce 0x6146b089310296 0x24cc33c81cb17be))) (q (q (w 0x46411a872f1136 0x21e438386df19e6 0x34442a893b013a 0x8b4373856108ee) (w 0x2aae2ba896e830b 0x14c25189f70b21 0x2d0637385610aaa 0x32e61bd81ef06a5)) (q (w 0x36ae6018853122e 0x2ea2178c2f10f65 0x23626d7c37b03de 0x4c4110857700d6) (w 0x229c0ea8407026a 0xd3419483491b5e 0x10bc36f83d706f6 0x8041d88340880f)))) (q (q (q (w 0x80414c83409b77 0x252c15283c29b7b 0x117c3884dc38c0a 0x213464e4dc78046) (w 0x15543ef898710ea 0x23dc23c847b1b8e 0x4d4098857500a6 0x1140fc88ef06ea)) (q (w 0x240c42886e70ac2 0x1742426c0c301a2 0x15d45848c750b56 0x1c4c2f98a93159e) (w 0x23f420e88511472 0x1a0a2e8c42f00b6 0x250c1a08dcb854a 0x15d454a4dcd840e))) (q (q (w 0x7bc098813306ea 0x251c520894a9ba7 0x11ec6ea4a418aaa 0x1d9a6edc4a31baf) (w 0xa8c1358ddf816e 0x4e2151c1f90532 0x9a402984a31556 0x10fc1b082ed045a)) (q (w 0x22cc3d483750806 0x100e20e886d1246 0x25ba6f0c59b0785 0x4c42ba80531bae) (w 0x248c0f78375026a 0x23c26ebc99710da 0x1e9c6ea409d813a 0x2a0e13387b31506)))))) (q (q (q (q (q (w 0x378e4db89b514dd 0x1b744478a7713a5 0x379e2178de5933e 0xbcc13482cd0d65) (w 0x1d446f38b729bd3 0xc743da82bf1bd2 0x166c2cc86bb0d0a 0x1e0425081fb0b02)) (q (w 0x8040bd8af508f6 0x13c42ca86e7040e 0x1d8c41688170ebe 0x5ac0b281989bd7) (w 0x1ed41e182cb0592 0x26c43a686ad0c96 0x1c7c57a89431b9a 0xd046ed86b9063a))) (q (q (w 0x1f143d28deb067e 0x1d643ab875f102e 0x13c40fc877f0ec6 0x158402285570ab2) (w 0x2ccc45441658dce 0x1b744e9416b9232 0x24ea6f5c16b0c97 0x265c2018ded96e6)) (q (w 0x81c1d2871f1bd6 0xc7c089833f067a 0x1f0c6f044038b2a 0xb04213875d1506) (w 0x9ac18e871f1b7a 0x7419f834104ce 0x13c40fc8165040a 0x1b9c2b08403008a)))) (q (q (q (w 0x24d20b2c5570ab2 0xc6464a840393ae 0x219c48e8da10dea 0x119a0b2c6e702ca) (w 0x1ff43de87d708f2 0x1f5e27885a90fee 0x11e423d87e303f5 0x1f4c23f84e69bc3)) (q (w 0x1aec6f0846714de 0x1f5e27887d70e32 0x11e46f087e30241 0x16c0b280268243) (w 0x1d9c0d7842c82cb 0x310c3d9826907ea 0x37ae0fc875f0eb2 0x187c6f583f1072d))) (q (q (w 0x160c35d8d6d03f6 0x7e406c875f0b02 0xcdc100820701d2 0x2b944d3461f8672) (w 0x1b746a089211a0a 0x2dcc217874d133e 0x1aec37e88090712 0x1d14373847b1ada)) (q (w 0x7e45cc8dea8713 0x150c2ba85e895cb 0x21144b6886b132a 0x10b40d281af1a0b) (w 0x34126f5c62504be 0x2d2c435899503da 0xe5c0c6842d05fa 0x1a6c0c6cdeb0d6a))))) (q (q (q (q (w 0x1384572828707e2 0x16a426284e90712 0x80419b83390c3e 0x1dfc07386e7040e) (w 0x207440080d901d2 0x16540fc804519ee 0x37921c4c74d0e8a 0xafc5b9842f0e9a)) (q (w 0xc7462182650486 0xe9c2c088088c3f 0x35b430f833b0d76 0x33dc07386e708f6) (w 0x3a43ab87a50ebe 0x187e3a2859501b2 0x1d3449086f510d1 0x1d9c0d7842d07da))) (q (q (w 0xc7419a8c4304d6 0x24da5a5c1f90ebe 0x9945cc84e1098a 0xcec21383b1074e) (w 0x3a4073861f1696 0x1d140fc8cf701b2 0x18146e5894a8c3f 0x1dfc1c4861f182e)) (q (w 0x33dc40b80d901d2 0x1d142a981f9008a 0x13245e643898e9a 0x200407387450712) (w 0xe260fc804519ee 0x12bc34e82630d65 0x202427b84ed050e 0x1c542c087510b52)))) (q (q (q (w 0x11e423d8d6d0d76 0x20b440e880101ce 0x7ea30fc3370aa6 0x1c545fc86bb08fe) (w 0x2d4c44347158b46 0xf74485493790c6 0x1bd439c4b4b90ee 0x1b74383872b1696)) (q (w 0x2f361ba813496a7 0xdd46e5c5750269 0x21b46bb896f03de 0x1aca6f2c9971246) (w 0x37ae12f86218c42 0x103a5b1c42f16c5 0xae45a98def885e 0x1c1c39587271696))) (q (q (w 0x1d4449b8de50dba 0x1b9c19b861f0e2a 0x3643af80e701a2 0x7e467b882d01d2) (w 0xbcc3d94b538b2a 0x13dc3424df185f6 0x30bc14086b309ef 0x1d446f882650486)) (q (w 0x168c2cc87e69be7 0x37de696833a9beb 0x12946fa8df3063a 0x11e423d8d6d1baa) (w 0x20b440e88170eb2 0x3a43ab87a519ee 0x37bc5e944a581b2 0x8b45a582b91be7)))))))) (q (q (q (q (q (q (q (w 0x1c1c132872b0e4e 0x24dc6f28df10dba 0x8b43c34df98ea2 0xbe41784dfb84ca) (w 0x37543b38dfb05e3 0x168c3a08bf908fe 0x39c18c831d1bf2 0x33dc416875908ee)) (q (w 0x36407487570f4a 0x7e45a984a50b2a 0x37925fcc0d10dce 0xe943a889370c96) (w 0x12945fc833b0e2a 0x39c06886e716a6 0x20b407480d90ebe 0x12962ca81f919ee))) (q (q (w 0x247444588cf1269 0x35da5a9c42f10ce 0xe9439687511bae 0x18144a586790e42) (w 0xe245a984a5040e 0x39c06885950aa6 0x1d5c3d28cf7105a 0x7e406c80e9008a)) (q (w 0x26342da88868713 0x223c53b8d6e894b 0x1d346f384a50dba 0x1ecc15f8b73085e) (w 0x1f9c35d86fd0e06 0x1b9c23c8d6d08ba 0x2fe619b820101ce 0x21fa0c6c3f10319)))) (q (q (q (w 0x223a6b7c9670b6a 0x6346f3c9950b6a 0x2b94143869b16e6 0x2fe457a84c509c2) (w 0x1b9c10083370672 0x3643ac877f01ce 0x11467b881d01d2 0x1d341c4855503f2)) (q (w 0x310c1538ae4831b 0x7e43af831d066a 0xec41d38d8095cb 0x1384572833b084e) (w 0x2bd426284f309ea 0x1e943bf818d1bb6 0x36407480450eae 0x26ac1c4855503f2))) (q (q (w 0x64c2c5418d8e9a 0x6bc23f842d04a2 0x99414087670486 0x1804621868304d6) (w 0x1adc35c831d066a 0x1e9440b875f0efe 0x2f9c0fc80450eae 0xb2c05b41af840e)) (q (w 0x2343d987671a22 0xe9c13582651a92 0xcec21384290762 0x117c2318be7035e) (w 0x1d143a6818d040e 0x33dc40b87e101ce 0x36402287590ede 0xe242aa81f901d2))))) (q (q (q (q (w 0x1eca0c6c6e70ac2 0x1c0c3a886851bd2 0x11743f386bb0dfe 0x11e425184a11ada) (w 0x4c20d7c3370402 0x21ac490893906ea 0x303c13481a500a6 0x2e6431282d1058e)) (q (w 0x1c8c38086b50f66 0x2d4c3ac877f0ea2 0x131427084f3098e 0x7e4022855515ea) (w 0x1aca128c6e70ac2 0xb1e6f887b30d2e 0x1cac6a08b631695 0x2c0c49744298e0e))) (q (q (w 0x245c2da887695cb 0x2b940a78b631607 0x2e6a214c6dd0852 0x2d2c5b1c6f51bde) (w 0x2fe638386dd0e56 0x1a245fc8b631605 0x1a5431285eb0c2e 0x37946f586dd0852)) (q (w 0x13841288741126e 0x131427484eb09e6 0x80419c81af15ea 0x3643ac80d103fe) (w 0x33dc416881701d2 0x155422d81f9008a 0x2d4c37385610712 0x24c2581c0e7031a)))) (q (q (q (w 0x24644318887119e 0xeb45cc4b63885e 0x13142708b5304a2 0x7e4022855515ea) (w 0x2fe63a886e70ac2 0x9945fc83bb054d 0x376c57a84f509e6 0x158402287570f4a)) (q (w 0x1d442aa81f90dce 0x99c1788766854f 0x1d641288bf9075a 0x1d5c3d28ddb16a6) (w 0x1584022855503f2 0x94615387510dce 0x5141fb81c91a85 0x944141828105f2))) (q (q (w 0x1dcc3e7877f054e 0x13143ac87950f16 0x1e946ed8af5098e 0x1b9c2b080450eae) (w 0x37da0e4c1f90aaa 0x37c43b3831d0eea 0x10a434a86b30602 0x2d8c0e487411bca)) (q (w 0x2bd427484eb09e6 0x1d640688b031bb6 0x1d5c3d28cf7105a 0x7e406c80e9008a) (w 0x1b9c2b083890aaa 0x726073818d16a6 0xd9c2028b41070d 0x242a128c6f517a6)))))) (q (q (q (q (q (w 0xa9e42989171ba6 0x94442a8a3d10f1 0xcec4348319080a 0x8b4135833300b6) (w 0x2152128c6f504ca 0xdd443542f99682 0x69417c84050886 0x2343d982cb016e)) (q (w 0x18f468883bb0ede 0x9441d2871d075a 0x9940298767054e 0x3a406c875904d6) (w 0x17cc0738b530fc2 0x72422f8463040e 0x1d4406883890aaa 0x11467b882d031a))) (q (q (w 0x16c0fc86e70ac2 0x1d9c133442982ca 0x1d643d982f10582 0xeb455c471d83f2) (w 0x1d442148c490e3a 0x33dc41680d901d2 0x6345a981f9008a 0x72422f820701ce)) (q (w 0x1b9c2b083890aaa 0x90a214c05b02ca 0x1dd6143838f17d6 0xa041528cad0485) (w 0x94419a87750786 0x9ac1328053054e 0x1e943ac87c501ce 0x1b9c2b080450eae)))) (q (q (q (w 0x17cc0fc80d901d2 0x5940688555040e 0x1d9c6ea425180b6 0x1ab41808cad054f) (w 0x117c214874104a2 0x15540c681c9040e 0x1143ab87a50712 0x1b9c07480d90ac2)) (q (w 0x6360b2805b03f2 0x5d2031c063120d 0xa7c0c9c42d0326 0x6ac1098c5f076e) (w 0xedc1d48b988393 0x1d9c05b8195085a 0x6ac0fc826b04ca 0x310c09f8174832b))) (q (q (w 0x13d42708195084e 0x376c57a84c509d6 0x1e943cf8dbf0392 0x1d5c3af80090356) (w 0x15540118d710efe 0x63402d81f900c6 0x594061874d083a 0x6563738561008a)) (q (w 0x7261f883f50f65 0x26c165876704d1 0xea40b087b30332 0x1d640e481ab085a) (w 0x4fc61b409b83f2 0x26c2138c4305fa 0x18c2aa8a8d08c6 0x240d5876f1b7e))))) (q (q (q (q (w 0x35c43bf87590ebe 0x16c0fc80210406 0x30c3a6841d031a 0x1b9c2b0804502ca) (w 0x634031413f832a 0x64a128c74d083a 0x26c3b383b70112 0x6ac06181f904d6)) (q (w 0xbf46d282a68137 0x1d8c3ab87a50136 0x8c2318d710efe 0x2f9c1288555151a) (w 0x15840228195027e 0x1b9c3a2874d0186 0x6340b2805b03f2 0x1f7c28c81988137))) (q (q (w 0x214209fc16902c6 0x37bc1cf836106ea 0x189411689391242 0x2bd426284e10d36) (w 0x1c8c35a86ff1af6 0x20b440e86e70ea2 0x58e2aa81f90ec6 0x64e23d84a31b8d)) (q (w 0x13844048ce10d65 0x2bd426284c709d6 0x15540b187410326 0xa843d883f7027e) (w 0xa541418281053a 0x1e7c6df821318be 0x1d643af80090f9e 0x846b8877f0ec6)))) (q (q (q (w 0x158402280c303f2 0x37d43a8413f8dce 0x1ac43d687a7105a 0x11e423d84af1baa) (w 0x2743fc8158832b 0xcd660a88f084a3 0x32740ca8a0f191d 0x7e44c38b530036)) (q (w 0x4fc3738561008a 0x65619a85530b2a 0x36ac47e8a391099 0xda43d28dd70713) (w 0x65407285a70eae 0x30c06881f9066a 0x4fc3738561008a 0xfc63108264832b))) (q (q (w 0x23c44858d3d10a9 0xfdc1c4836887ef 0xc043b38ba1045a 0x4fc3a88de507e2) (w 0x1e7c3b1882d01a2 0x138427984eb0ebe 0x64c0118af5098a 0x7e402281950aaa)) (q (w 0xfc606186e70ac2 0x5d41df83af0f65 0x8c40d480b70322 0x1d6413582650ece) (w 0xebc391419183f2 0xefc0b143af8e02 0x7e43ac87b3052a 0x1c720b1c3af0e82))))))) (q (q (q (q (q (q (w 0x6441d781630502 0x13cc27a84e107e2 0x2bd46df84c509d6 0x64c6b8877f0012) (w 0x4fc0ca85550046 0x158402280c303f2 0xe246f2413f8dce 0x20b43a8836908f2)) (q (w 0x35c43b185a70fbe 0x11406180d103f2 0x30f419a86e70ac2 0x9420b1c13f0aa6) (w 0x2f7c133871b045a 0x58c072801b0042 0x17420b1c13f0b2a 0x594068805b1b56))) (q (q (w 0x6565ac834c8323 0x1b7c128c371064a 0x644478890b10aa 0x63409f81630aaa) (w 0x16c0b280d10136 0x37943a84191885e 0x24e460289068713 0x20b40c883890e82)) (q (w 0x155454680230ec6 0x1584022813f02c6 0x16c0fc86e70186 0x26c0c6816501a2) (w 0x4fe2628db08137 0x58e16482cb0331 0x99416282c30331 0x377c134416382c6)))) (q (q (q (w 0x2e6438e826482cb 0x1c8409f418d83f2 0x251c50e894b09c2 0x200407480e70aa6) (w 0x7e40b2419199ee 0xb4c0d4819882cb 0x9a45a3876705a2 0x132c0a084e11732)) (q (w 0x6a60fc87590f66 0x90a162c7030d75 0x11e423d84d30f5a 0x1e040fd8da68593) (w 0x155c2ac820709e2 0x1b9c18d8da11416 0x98425742cb88f6 0x16a41f784ed14ea))) (q (q (w 0x35b435d85811012 0x154c400831b040e 0x99411787b285a7 0x109c1d883a70713) (w 0xb521f8c31b0676 0x310c1f9822f059e 0x11743c0870303ee 0xb4c6b685550d76)) (q (w 0x11e423d86990596 0x20743af86e71b42 0x81c18d8cd90ec6 0x13c457a42cf8402) (w 0x31a2169c5570ab2 0x4fc4c943f3846a 0x10a627083f7898a 0x80416782d307e6))))) (q (q (q (q (w 0x1d3466c83f1040e 0x1b9c18d8da10e8a 0xb3e3b188010eb2 0x20221f8c2070c3d) (w 0x18862c0861f871e 0x26a41c586f110f5 0x17cc5428dc30cd2 0x188435d85eb1ada)) (q (w 0x154c6fa83f10676 0x368423b805b03f2 0x127c3e286e70636 0xfc6073847b08f2) (w 0x8bc14c838f0f65 0x99c135833b0d76 0x2a3425181af03f6 0x11ec16583f10aaa))) (q (q (w 0x1d64373831b1b42 0x1d8c41688170ebe 0x6be02d81f9059e 0xfc6505820705a5) (w 0x19a64978c2110a9 0x192a34cc1ef0bc9 0x10bc43686b196ce 0x1a6435889968eeb)) (q (w 0xafc295842f0eea 0x1ac60fc81f7058e 0xe0c0f483dd0885 0x1a6634c886d1092) (w 0x1a644cb80571109 0x1aec30e86b30a56 0xccc1aa86b10722 0xfb4100831b1b42)))) (q (q (q (w 0x25ba30ec6e71b22 0x11142ba8a0907ba 0x212a34cc1ef0266 0x10bc42483831516) (w 0x111c09785e28d63 0x11123bac1ef0d32 0x265c44281d507ba 0x1f3e3ba87ad914e)) (q (w 0x13dc30e82ed0d62 0x13846c883ed0cd2 0x1c543a8813f126e 0x368419983550b2a) (w 0x1d7c3ac86e70636 0x1d8c41688171002 0xfc407380d1059e 0x81c02d81f9035e))) (q (q (w 0x16d4334461d8402 0x1c5649788791276 0x1fe636e87250c2d 0x2de44b78a5d16b5) (w 0x111c09787cf0ff2 0x1eb40f78699088a 0x17ac17687150d62 0xe4404f86bb02ca)) (q (w 0x1d4449b82c7050e 0x1d8c41686e71b42 0x1d643ca81c30ee6 0x7da097c3ed03f2) (w 0x1ad4380862505a2 0x8d46c8812f0e46 0x13ac27984f509c2 0x155422d8af5098a)))))) (q (q (q (q (q (w 0x81c10083390c3a 0xccc08c835503fe 0xb3c373831b1b42 0x6bc1f880e701a2) (w 0x16c0fc81150236 0xe2c6f88264825f 0xb1c11a8428858f 0x20b440087590ea2)) (q (w 0x6340fd42c78ec6 0x1c5c1d683bb0d76 0x1d7c18d8da1058e 0x2ba4437418d83f2) (w 0x111420582c79166 0x22cc2da886e8853 0x229a30ec40b0bd7 0x1114214861d0816))) (q (q (w 0x1acc17686b113aa 0xf0c1c786bb0bea 0x17cc1d287510e2a 0x187638e83888853) (w 0x14641518429075a 0x15542708d110a2e 0xcec0c6819114ca 0x34407381c3025e)) (q (w 0x1f1416781af07e2 0x1d643f0882d0f2a 0xd5402d81f90ec6 0xccc08d8119022a) (w 0x4be373831b1b42 0x63607482051415 0xec41d38c430711 0xfda0c8c31b0676)))) (q (q (q (w 0x1c720d7c7631002 0x4ba167c2990716 0x14ec62d412f831a 0x26cc5bd88450d0e) (w 0xe264ca899f0bca 0x316c5be86a314c1 0x2cfc4d385b10de2 0xe244ca842f1366)) (q (w 0x1d442be842d034a 0x9a435984d306b6 0x128c250845d016a 0x1a743ef855508b6) (w 0xa74150829f013e 0x317c14a8281050a 0x4641aa81ff0426 0x1dcc3b1882d103a))) (q (q (w 0x1d7c23c879f0eb2 0xe2623d811b022a 0xd642aa8da10fbd 0xe2e13582650946) (w 0xd640ba85890d75 0x128c22e82670116 0xbf421580630aaa 0x46420e874d084e)) (q (w 0x7ec3ac878b0ede 0xe241c5847b0ebe 0x4bc013898708f2 0x26c08a811b0ac2) (w 0xe9e373805b03f2 0x26444818bcf1269 0x1c0c26943f190ce 0x1554190845d0d76))))) (q (q (q (q (w 0xbcc1f887df0f66 0x1d6408c83a70ea2 0x1d7c0fd8763105a 0xe241c582ed08f6) (w 0x4bc013898708f2 0x26c08a811b0ac2 0xbce373805b03f2 0xbcc17b82fb0ea1)) (q (w 0x9c4c383890716 0x46c3b1882d025e 0x11e408a805b03f2 0xbce373809b0ac2) (w 0x368435d86ff1af5 0x15542518ba106b2 0x261c0fd82f30b4e 0x1d7c3cf812f004e))) (q (q (w 0x46c02d81f9022a 0x1b9c04d856108f6 0x2a3461e87de85e7 0x7e423c82f308be) (w 0x16c4c3811b022a 0x1b9c2b0812f004e 0x5c43a842f38136 0x2bd434285550d66)) (q (w 0x138468884c50a2e 0x1f841098265046a 0x1e7c3b1882d102e 0xbee08d81150ebe) (w 0x51c3b381b702e9 0x2bd426284c7113a 0x46437381710aaa 0x46c08a87590f16)))) (q (q (q (w 0x15d450f414783f2 0x4c42c8837b11fa 0x5940d282f906d2 0x14c2aa8af509d6) (w 0x27c3ef861b046a 0x158408c84e1113a 0x1dcc4c380d10dce 0x7e408d81150eb2)) (q (w 0x144428b86b28713 0xa7c0a387510712 0x1d8c416829d0542 0xa0414181150236) (w 0x15844c382fb050a 0x1aea0a3c6e703f2 0x13840fd84cb1012 0x51c132823506b2))) (q (q (w 0x1b9c2b082fb0506 0x4543af8763130e 0x1d420a3c11b03f2 0x18a142c2fd0602) (w 0x1584097841d0e9a 0x278a150c09b0dce 0x225c48082fb8de2 0xcd41b48be90713)) (q (w 0x155437e85950542 0x13140fd8af50d76 0x2e8444e823506b2 0x51c17682850ece) (w 0x158409780270232 0x1e7c3b1882d0dce 0x16c0fc81150ebe 0x51e179809b0236))))))))) (q (q (q (q (q (q (q (w 0xa04391869b0ce5 0xbc41328213053a 0x22741d782350ece 0x131426484f309c2) (w 0x1d042d3855515ea 0x4bc0138987028e 0x20743ac86e70ac2 0x4543af879f0ec6)) (q (w 0x26c08d805b03f2 0x584216414785e6 0x6dc35b83570b16 0xc84162416187e6) (w 0x5843a886970f66 0x1d9c10187df09a6 0x363c132866d1816 0x138411a81030bda))) (q (q (w 0x7e43b1882d0eb2 0xd6416a87b282c3 0x211a140c32106ae 0x2de44b7886d0f8e) (w 0x16ac2d88c5a8543 0xa84162c50f1a0a 0x10b40d281b7132a 0xd544048391071e)) (q (w 0x4540fc811b0ec6 0xea421643578996 0x8bc1ad81b70f66 0x17e413582650ece) (w 0x34414083570d76 0x146428b84cd0eb2 0x46c179814702c2 0x5c42aa874d022a)))) (q (q (q (w 0x15840978027130e 0x26c373805b03f2 0xd6c0db842c82e3 0xedc6c482650ece) (w 0x4540fc81710406 0x9c02d89870236 0x26c3738561025e 0x278a0b8c14705e6)) (q (w 0x284439388970d7a 0x28b447e41b78542 0x165419a86fd036e 0x17f42fb85550d76) (w 0x7e4373876704d6 0x2da0dbc67901a2 0x24220b4c16f02d2 0xda4098837b0ba2))) (q (q (w 0x9c068805b05f2 0x15543738561025e 0x19a20b7c0530136 0x4bc08c805b159e) (w 0xbe604d86e70ac2 0x16ac2d884bb1899 0xd5e21785db0bb2 0xd5c43089d5125d)) (q (w 0x14c0b787a905f2 0x155422d85fd04d6 0x19f414081b702d2 0x14640b887510d66) (w 0x143c26685110a2e 0x11dc08c835502c2 0x15840978027130e 0x1d8c41687590dce))))) (q (q (q (q (w 0x45402d81f90236 0x5860a382f30136 0x2074270869b0205 0x36a443541698ec6) (w 0x5a44ca82a1058a 0x4641aa874d05de 0x1584097802701a2 0xa140a382f30dce)) (q (w 0x46c3b1882d02c2 0x26c08a805b03f2 0xd741c886ba82df 0x33e420385d082e3) (w 0xa842d585b11786 0x4641aa805b0aba 0x1584097802701a2 0x265a0dbc09b0dce))) (q (q (w 0x218449788fd080e 0xa040db82f88503 0x1584097802701a2 0x16c04d81190dce) (w 0xf0448041b78aba 0x7fc60c8897058b 0x15543028595066a 0x143c14082a1036e)) (q (w 0x1aac356810309c2 0xbb4142816f0ea2 0x4641aa855d02c2 0x1584097802701a2) (w 0x46c3b1882d0dce 0x26c08a805b03f2 0x1c8a0b0c14705e6 0x99437f85fd188e)))) (q (q (q (w 0x158427082351b8a 0xebc3d9416f8dce 0x9a410185fd045e 0xdec09841b784d6) (w 0x14c43589d5120e 0x13340dbc939036e 0x1d64068811902de 0x151c0fc811b022a)) (q (w 0x5be4c385a70aaa 0xa162708bf302d1 0x1122150cbcb1095 0xbbe4ea890706f6) (w 0xa8617782a110c1 0x22c18189ef02e9 0x1c045da408b838e 0x22c1788321075e))) (q (q (w 0x133449c82a1074a 0xbb462482850996 0x169c2a3855502de 0x51c0b087450e82) (w 0x9c4c3811905e6 0x1dbc3738561025e 0x1d643dd87950f16 0x7e404d811b022a)) (q (w 0x3074481408b80b6 0x107417f8062828f 0x22c0118555193a 0x1b9c2b0812f004e) (w 0x27542f240638136 0x56403183350502 0x34408c805b0aba 0x165464e82ed01ca)))))) (q (q (q (q (q (w 0x9c04580230aaa 0x26c3738561025e 0x1c0463987b680c7 0x134c3df86bb0fe2) (w 0x18c6fa859903fa 0x11e4257852b09da 0x155464e805b03f2 0x368411a822f0046)) (q (w 0x8400d826706b2 0x158409780270116 0x241a031c6e70136 0x323a0b0c2ff0fde) (w 0x18c0b083351906 0xbb4072811900b6 0x99c11a822d193a 0x15542ca80210036))) (q (q (w 0x4bc013808b0046 0x18e04d86e70ac2 0xe5c29b82fd0789 0x20542c187c90fe6) (w 0x1a0c60d84ef102e 0x307a0b7c6af0536 0x37043908a0d0f1e 0x11e4257816f17e2)) (q (w 0x1dd20b7c29b0aaa 0xa045f488970816 0x15740ac81610e2a 0xa062ca82ed01a2) (w 0xcd46478b91120d 0x5bc140867b02c2 0x36545ef8c170d6a 0xd642ca8da100c6)))) (q (q (q (w 0x8b4117835b046a 0x394133855505da 0x6c0118021193a 0x158409780270116) (w 0x1b9c04d81190236 0x482031c05b03f2 0x1e04164831f050e 0x1bc464a408b88ba)) (q (w 0x24d44d1891d0632 0x7e404588671b42 0x4546d087808117 0x1140fc808b0636) (w 0x2f34435408b88ba 0x8bc04dc9391242 0x1d6435d87030f66 0x35b419b874b034a))) (q (q (w 0x155c2ea80d10186 0x80404584d10b2e 0x128c250826904d6 0x158402281f908c2) (w 0x127c2bb89b50dce 0x22e3a7855d0b96 0x24d44cd8057135d 0x33dc46680579116)) (q (w 0x22c2aa85590b2a 0x11454081f90e9e 0x22e373856108f2 0xc7c0908d2d0679) (w 0x2472090cde10f02 0xc6418d86f1192a 0x219c6d089351346 0x33dc0908558825f))))) (q (q (q (q (w 0x11e42cb859d119a 0x694068809a8243 0x70438182f08137 0x26c18d81190d76) (w 0x1d642ea87930e96 0x128422e87810eae 0x155406180e91ada 0x1d3c09781210aae)) (q (w 0x11454081f90116 0x15dc4da86e70ac2 0x1d0c2ae85cb093e 0x2bd40bd8d7c8117) (w 0x1aec6f181fa8137 0x1f241e1838f1b42 0xcfc3ed87d90402 0xc18f8467067a))) (q (q (w 0x24742028bd28243 0x8b41608a83126a 0xcfc1338319063a 0x26c102818d1b7a) (w 0x1d3c0908af502f6 0x11454081f90aa6 0x165c04586e70ac2 0x58c121409b8b3a)) (q (w 0xc7419b814504ca 0xe541c881988243 0x48609086bb1012 0x90c19b82871a99) (w 0x6c43b3826904d6 0x1e2c004877f0242 0x30c3ab87a50eb2 0x1acc3c3412183f2)))) (q (q (q (w 0xa0c53a84f7045a 0xc6c35d88090722 0x145c28c81fb0242 0x1d7c23b89b70a22) (w 0x158402280c3102e 0xa9a090c1f90dce 0x1d6418e833705e2 0x4be0fc87570f4a)) (q (w 0xe541c885d30331 0x1dfc09786bb1012 0x7e4061875f03f6 0x18841c8888c825f) (w 0x4bc18d86bb1012 0x26dc28c812103f6 0x1d7c3a78057119a 0x156406180e919ee))) (q (q (w 0x7e42ca85970136 0x1b9c2b080451502 0xdd448740578116 0x24e443589210137) (w 0xdd46844121885e 0x30e45bc886d108e 0x6c409085cb0aba 0x1140fc877f0316)) (q (w 0x1d3c07480c301a2 0x19a090c1a50e96 0x24e40a7888f07ba 0xfb405789b3133e) (w 0x48408c8d910382 0x13843ac87951502 0x6943a5874f098a 0x3a457a84eb0baa))))))) (q (q (q (q (q (q (w 0x22c3738561008a 0x15540fc85570186 0x15e02d806300ae 0xcec18c8df31241) (w 0x18c3a1805680cf 0x22e3a7806280af 0x112458d81e11121 0x614600836906f6)) (q (w 0x9ac1768267120e 0x1d2c4c3801b0042 0x15c013855300b6 0x16842cf85950116) (w 0x13ac2ea408b80c6 0x64c3bf8af5035a 0x11401180c303f2 0x241c5088938815f))) (q (q (w 0x4d41bd89068243 0x694068893906d2 0x127c25085770baa 0x15843a785cb0aba) (w 0x9c04585550dce 0x4be02d806300ae 0x22742ea81b90ecd 0x7e457a84c509d6)) (q (w 0x1d2c3a1812e828b 0x1144c380af028a 0x30c2aa85610046 0x9c031805b0dce) (w 0x21d202bc08b00ae 0x8c4bd408b9b92 0x7e437385550ac2 0x37343a683c2815f)))) (q (q (q (w 0x1d8c3ac88170f8a 0x1194152831f063a 0xcfc1a0859d0b3e 0x7e42ab85591286) (w 0x1a0a097c2071502 0x251c4a582a50e96 0x33dc40b859d0aa6 0x1584022812f03f2)) (q (w 0x36946ea41458dce 0x8b4033416184d6 0x352453c8295054a 0x175468880b10c7a) (w 0x1dfc0b087670362 0x1e9440b87e1040e 0x19e0fc80450eae 0x2ba42d785b718b5))) (q (q (w 0x17540d289b3111e 0x138468883a50a1e 0x19c18d8a650676 0x1f840688a810be6) (w 0x3a406c81f919ee 0x1b9c2b08045025e 0x15542318a8d040e 0x15c02d8063028a)) (q (w 0x18c3a180630e96 0xe5c3a783c480cf 0x90c08c835b018e 0x205c3c487a30f92) (w 0x1145f08c1b1022 0x17b43a5829b0582 0x2f7c13386b90d6a 0x6c01082091b2a))))) (q (q (q (q (w 0x165c2ce85a1130e 0x9c02b806300b6 0x2c6373856100ce 0x6a404489b102e9) (w 0x2c640a086bb0e06 0x134c29a85ed1b4a 0x6b42ea85111a22 0x243af877f1b7e)) (q (w 0x1143b187f50fc2 0x304449d408983f2 0xd22063c42f11e2 0x241c1eb812f86f6) (w 0x24e41b481419366 0xdec223414583fe 0x10bc0a082291376 0xc0c49c829506d2))) (q (q (w 0x9ac13382ed0582 0x6940dc8767028a 0x3442f98d110baa 0x1d643dd87630fc2) (w 0x261c3a781f9008a 0x2c4546855508ca 0x19c01380c30ac2 0x1b9c02d806300ae)) (q (w 0x225c205873a8283 0x5861bd8bfc828b 0xc640638369028a 0x99415f835d03fe) (w 0x8d40b4869505a2 0x5044db8da50206 0x2a3406880890232 0x261c23180630e9e)))) (q (q (q (w 0x2c42aa84650ec6 0x1b9c2b0804500ae 0x9c061805b03f2 0x1d0c031874b00ce) (w 0x104c2d4402780c6 0x1f043b187fd040a 0x171c089811709a6 0x2e6a02bc99b02d6)) (q (w 0x248434486f5081e 0x10bc36e87070e4e 0x26cc2ca805700c7 0x155c2788caf03f2) (w 0x18c0b540578ab2 0x1dac33a884680cf 0x22cc4d7803b0142 0x127c3e884ac8077))) (q (q (w 0x209400c80f308ce 0x6840d181490076 0x1f9c20b81cb0faa 0x21b449188b31122) (w 0x15742af8067135e 0x172c278859503f2 0x2a042e685c10b86 0x15642ab8caf00ae)) (q (w 0x15e031899e8077 0x22622e847d0f01 0x39c4cf8de700c5 0x68c294873e8163) (w 0x16dc20b81cb18b6 0x223c45886f50b5e 0x170c033886b1242 0x19e07387070162)))))) (q (q (q (q (q (w 0x134c058c11719ed 0x1714081c45d018f 0x19c4d941418b8e 0xee02d80270076) (w 0x20542e087ff027d 0x305c3418bdd0766 0x250c6578dbb0682 0x229a033c2070aae)) (q (w 0x21ba0a2c9171666 0x1714063416383ae 0x118c6da80c78b8e 0x81c5f381f91482) (w 0x5be01e826682d3 0x19c0b4c1691365 0x19e02d81f9004e 0xea0b7c04302dd))) (q (q (w 0x15c4d9403b80ce 0x223a02bc5570b2a 0x21ac49c8921119e 0x15c0738067885e) (w 0x212404c886280af 0x37343ac8812830b 0xcfc60b8465063e 0x5a410385570ab2)) (q (w 0xec02b820702de 0xee02d81f9004e 0xbe30b802f19a5 0x24c202bc74d0075) (w 0x1d8a0b4c9191942 0x81418f8193822e 0x6662698341067a 0x1c1c0b486dd0e55)))) (q (q (q (w 0x10141ba8c2a8353 0x24ec4368923132e 0x171c0cc83a50352 0x666278859503f2) (w 0xc7c18e8b990c49 0x246c10282010d72 0x1bc434a8341067a 0x2e6c39d83a50dea)) (q (w 0x7e46e78baf0352 0x278c3698c94835b 0x21b449188b30dea 0x16540cc81ad1276) (w 0x24740f7809a8333 0x219c4c88935135e 0x32bc0cc409b885e 0x66604d85570ab2))) (q (q (w 0x2d2c43b85b50351 0x5145d78b9b0dea 0x2b946a041ad9b9e 0x1bd45cd84051bde) (w 0x16d448b41b18e0e 0x6c45a588770352 0x50453781a989d2 0x1b740d685c70b8a)) (q (w 0x6c607480e703f2 0x21b449188cf1121 0x36b20e0c42f1276 0x171c2e285550352) (w 0x2d8c36e81ad0362 0x26c0cc80e70382 0x16c373874b03f2 0xee02b803b004e))))) (q (q (q (q (w 0x218202bc0550959 0xc7c3b14185830a 0xcfc23288710333 0x81c2ab85591286) (w 0xc7c2e3877e8353 0x156419f81a908ca 0x1dfa0d4c20703f2 0x3a45f38463018e)) (q (w 0x5bc0fc81a901b2 0x35cc2d440c7840e 0x31c2aa8c170afe 0x36467b87591002) (w 0x5bc0d480e701d2 0x7e401d820717ce 0x1d4a01dc02700b6 0x13c42d487f7022a))) (q (q (w 0x146c31481fa818f 0xb2c269822f0d76 0xb4c3b181f70fda 0xeac08a80090ebe) (w 0x46c3738da1031a 0x13c418d833d195e 0x282c10085570ab2 0x6b608a87588353)) (q (w 0x13c40d480c71ae6 0x6342ab8559195e 0xc6c08d86e71b42 0x18a4168869a818f) (w 0x35b40fd82351b22 0x131c2c289ad0d76 0x207418d8da10996 0x1aec1c888088353)))) (q (q (q (w 0xc6c53a8629083e 0xcec30f86ba8363 0x6c411a8261083e 0x144c28d81af095a) (w 0x201c18d85c90a2a 0x18a41f68c5c835f 0x35b40fd82351b22 0x131c2c289ad0d76)) (q (w 0x33dc07381af0996 0x368408c80d90ebe 0x31c37381f90636 0xec08d818d004e) (w 0x269a0d7c05b03f2 0x26cc49c8b3f0782 0xcec53a825f0d66 0xa1c1c783910d3a))) (q (q (w 0xd5420f86bb1012 0x1a6a0d8c81d0636 0x364431482d10e96 0x1d3c2af81b1046a) (w 0x23342aa84eb09e6 0x6bc2e085bf1ae6 0x36467b8759103a 0x9c02d81f9018e)) (w 0x46c3738da1031a 0x63c03b0636 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,6198574430962116272153),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(19,6198574434810541547561),(22,972885833756647557),(23,604186074244249544311061151885),(25,8412530502476195242009),(27,604186074354943536044875022504),(29,415985333737610453102558093353),(38,1139544860908855453),(43,3837283095438648745991),(45,756661917842055193),(49,1139536614570983478),(51,504438346261692440),(57,12080390196),(68,2150158273491421285300415744196626),(69,702596729866190876),(71,54707730715239597847609369),(74,1491011),(76,626466879183574066222173716628),(77,4575274468220950986776),(78,58033014422292546810249240),(81,454899300049461268),(87,232760535889618931535023636501),(88,123615875171906914342920213),(89,37887460458167979426064033898517725208),(93,11275083816),(99,415985333737669000999305912361),(101,837758051981418645),(102,184665178586120209),(120,163425616602537183589726994436),(126,98966516727957),(129,144294679154210597713161860815333819146261),(144,9335178522157671514164),(151,7121289988698641997972),(159,12839492374438441771036),(160,17614197988489741427524116663320698901),(161,463926292258414633),(162,1139533857469939742),(163,990860094923604020),(167,139103590424749),(171,8043649699386536173714),(172,5608368697541545656344),(174,65893578449967793822720146),(176,58337349301477045922070652),(177,8301759998481479745564),(178,9500652770468108066127486679072313332726499426308),(180,1139536056761712694),(181,1139536056761630750),(183,57177356402695),(184,4353872986598220906534),(189,247610980067397176060280905734),(194,5131979526396966033208303658696728),(198,382836208453361669),(200,8195073960426760307771630248337444),(201,15089828501747958693892),(202,626471412987303900923582365844),(204,15089733919010300411908),(206,6641386360721612636185),(207,105565196886068),(212,20490936665404479881775149849556090121324722252721567073214468),(214,14647106643980539969540),(219,1334578249970365927176683410895290590923965237008060799239816663506968),(223,810683670678896670),(224,9297717494691404152856),(228,14610298723676822274079),(230,7084274891259944075280),(242,869283249304879120),(251,2150150839503328814783444000325636),(252,548888),(253,222108194734179),(254,218259904036963),(262,454892702778163205),(263,722988418740655753939327975428),(264,10773348923201055662084),(265,10773348927599370608644),(277,12885696576),(283,463926292795170823),(286,10846928735012546469894),(287,10847144907794660253702),(288,10847144912192706764806),(296,76473561155676195827949716),(299,70126220951332925597876358),(300,9335079445720085012628),(325,58034084495583906242134044),(337,9500652770470268142757704431429170540243304103940),(341,968380035106078879),(346,1139516820744765464),(347,579422435209311035507206201492),(354,9334921794991833268276),(355,4624934140075283615622200482316316),(359,88307766529067909719771677621439616853048395097489412),(361,247613700187371261035693522948),(367,1107986675685302447),(368,810716106271916062),(373,8633945522391370424465),(376,14610298719827592028177),(381,137454457200799),(387,1053948428160475281),(393,574462213456984020530377130120),(394,105564995911824),(395,123159329702032),(401,76472970796820940098805928),(408,100067639189659),(420,846777897163456660),(425,9334921797192333394068),(432,104465954168998),(436,869278299288141848),(450,12080619572),(452,9224241330545750343710),(462,579414275993158908073238290580),(463,12953510069),(464,46733807820825),(471,563009333223710749),(486,1053946228801650845),(500,5111771392894879038909064716451988),(501,1135011022027219100),(508,1135013221117165622),(513,1572971),(518,139104597278781),(525,9335160492370966266014),(527,224307217989731),(529,15906668685),(532,5828592162645810128109147749662874279233365244074302070830970671625879813178102349848),(535,235),(537,1139534415279685789),(549,80273342496835),(552,16912810024),(553,108311694327940),(554,109411205955716),(555,116008275722372),(556,124804368744580),(563,11953940561512800755716),(568,112163609419908),(569,125357748953253),(570,70126110225834137407889544),(577,12027736546106405347334),(578,12027736550504854511622),(588,40878466961410820634091620507504132230),(589,1035941177416278150),(590,1035945575865442438),(594,9335079443514820132892),(596,3136131157709478371345),(603,9335151500555947638804),(617,15053020595190753755202),(619,112709740839044),(621,137454927274174),(622,113809252466820),(625,120406322233476),(626,9334876759545651339412),(627,213861857525859),(664,7969898764534040174740),(671,8560262140434175893637),(675,68726255427661),(676,1040437629144195247),(680,119861130453138),(685,414377899526103069),(690,14497276102),(692,569517707998579925213238411432),(693,3285287),(708,1270082716897075218),(710,16913375373),(757,8302030215556687446044),(759,5704802357),(771,1040449724912705683),(772,120960977617050),(777,1062977070777794724),(780,68010194826044964005470365),(782,36173347605004798216156109762231513391728762601476),(784,1837536825943236669),(792,1071984270166999238),(798,59380540940324),(805,139103590645948),(811,4169292949822187552793),(820,66498004060914060018040856),(827,67707741920127233496948889),(832,13429734148748914294828),(839,138554371768492),(840,130307430383788),(841,138554371571884),(845,1648379043718479918),(850,131407076245678),(887,3837314623934776664072),(898,74357498236005667501957255),(904,141574414324461043250913283661286479020036),(906,475406455328093235577469763608),(918,139104060407996),(920,382838957366747161),(925,1949886),(926,1035927980457377879),(937,1751936540138848260),(938,855771900802211987),(939,1769950938648330244),(940,1787965337157812228),(941,869298094524981415),(942,1751958533056086060),(943,1823994134176776196),(944,3318039),(945,1842008532686258180),(946,75566866777478066511241399),(947,178283313818643190094904737796),(948,1139531664151412764),(956,3252501),(958,3318037),(959,19949268407122526182883332),(960,144294679154210597108698960016868626284550),(962,833250047998459944),(971,3350817),(973,3219749),(974,3285285),(976,3350821),(977,3186983),(979,3252519),(980,9297884160865784561694),(983,14757656497436332810258),(984,14905230450026009223186),(985,1783483730447679532),(986,1819512527466643500),(990,14352044320389790793794),(991,14499618272979467206722),(992,14794766178158820032578),(996,3350845),(997,824258249557852313),(998,869283249305419806),(1003,88307766484499091747556802999163037519403029820047364),(1004,3318085),(1006,3187015),(1007,2150165700526935801809428260470790),(1009,14942340130748496445506),(1010,56631627399206),(1011,14610298737421724516418),(1012,60480052568102),(1013,1139511872942645421),(1020,76473007717346079250292900),(1026,8449437548707872874653),(1028,1837536825943212090),(1029,1819522427433730106),(1030,8194816467083355486296141260275716),(1031,756685010740740136),(1036,16912908340),(1037,1026940575633997924),(1039,900800198816596040),(1040,80273342496852),(1041,864771401797632064),(1042,1134987379439861884),(1043,80273342496880),(1044,981902380337037398),(1045,819735405523927094),(1047,900803498021822473),(1050,12080128052),(1054,9003056070092773687460),(1067,8117436686676624883865),(1068,684627416702812184),(1086,8634116662475946909868),(1097,626473226745166385817568379052),(1103,711649014467035166),(1111,7933005276386621071508),(1114,8449455565305607004329),(1115,6752269527285920596103),(1116,9335165015761937170613),(1117,3726625152843020312601),(1118,1035908187637710950),(1119,9335097462319832539309),(1120,139103657713870),(1121,1040449725517078681),(1122,9335065929974206136480),(1123,564558995521572183847755055132),(1124,7121298999747529662617),(1125,76472970796818191319736488),(1126,123314344747336099095494722),(1127,1053948427958984857),(1131,68010194884591757080895640),(1132,1008886589873487968),(1140,6789194545579405934629),(1145,37887561966782878638445659704041054277),(1146,810728206269186100),(1154,3726625148993387438100),(1158,8302007725051778171037),(1159,9335106449725059424416),(1167,7933005276386621128857),(1171,76473192036146037067686053),(1182,1139494272232570904),(1183,9335115479466718453917),(1185,3984965149811403989012),(1186,14027448510),(1187,3984965149812410720297),(1190,8117436687227991064630),(1191,1134992872366907445),(1192,562985691106394148),(1193,2150098844208105591415719610859524),(1194,135252279746719),(1195,8560329705973257527465),(1196,9335178535359596953804),(1198,32989040254996),(1200,8449437547607555735699),(1204,15302459497),(1230,9335151503865019818162),(1234,463926293332418598),(1238,67792777968065419576748815993490915332),(1244,126456051867702),(1245,128655814025388),(1246,9002880402216092672153),(1247,118761685926086),(1248,1053943480156831916),(1249,8560329680133324923046),(1250,9224443999131689926814),(1251,1949907),(1252,14497276114),(1253,8302007711854551572616),(1254,833265447134036008),(1255,139104194715838),(1256,4353927054535982620742),(1257,139104597278908),(1258,869283249036984350),(1259,876609),(1260,1576312652513779742),(1261,139102986444981),(1262,139102986346669),(1263,977365238222061640),(1264,977365238222078024),(1265,137455463833759),(1266,101167352037535),(1267,101167352135839),(1268,8597047484457519939624),(1269,833250047998476328),(1270,833201119059836952),(1272,7084378484498277859353),(1273,14430126278),(1274,833265441161150488),(1275,8006751703237483102272),(1276,8006598580850152505374),(1277,139104597409980),(1278,118761685852295),(1279,7121168378863580069916),(1280,9113790554088039424148),(1281,1053948428160475305),(1282,106115691282516),(1283,118761685328007),(1284,8006589573650897764380),(1285,30240126828564),(1286,262470492037476332793191841836),(1287,66498041211120579665887260),(1288,1139548159443738805),(1289,869295894964723865),(1290,104465954169010),(1291,855785096552456327),(1292,123708011438222),(1293,46733808017437),(1295,8486403092793753395252),(1296,1139548159443640477),(1297,76473561155696537263022254),(1298,833250047327371304),(1299,6825997952930667626524),(1300,1024107),(1301,1053947328648847525),(1303,125354526973976),(1304,139102986346653),(1305,69822882570179959277822084),(1306,9334881264245931221140),(1307,855785096552505513),(1308,6641553030194527731764),(1309,7895931627206777421888),(1310,725165861937872960),(1311,725165861937872926),(1313,116010826260646),(1314,1139534415481462938),(1315,106115154362521),(1316,1013428677374107801),(1317,135254628827351),(1318,8523301086745796616327),(1319,1139548159779184797),(1320,139104060407987),(1321,1126020867819806867),(1322,10201079832),(1323,8560158544446727987336),(1324,968375087236792486),(1325,9334921797191997825177),(1327,65289410679057909577621637),(1328,16980558062),(1329,160630891546948053997577512417430362701828),(1330,3800484172986658922532),(1331,623995532908949338447685451972),(1332,1139539361270243502),(1333,8634058124478226407589),(1334,32989040255012),(1335,2150183033198643116711202311913476),(1336,76473561146694288360972484),(1337,9335097462319832735908),(1338,531458844581601318),(1339,1139539361270186141),(1340,3837377660034230853670),(1341,8633932011592622637225),(1342,76473634987712128990462130),(1343,50583239565341),(1344,53332018634781),(1346,76468284715774289694335017),(1347,8412616123095850721344),(1348,16845750444),(1350,55531511914569),(1351,810733700538114069),(1352,7121298999747529662621),(1353,8412616116498780954676),(1354,8412616117598292582454),(1355,100063075033119),(1356,9002857885317668872356),(1357,8634116660276118233255),(1358,382836208453320729),(1359,71637267518359673010102420),(1360,9003056068993059692581),(1361,35667370430758767011749926),(1362,1053948428361834670),(1363,7084401004151520624668),(1364,990912328638914717),(1365,9298172442373052661832),(1366,7379400237759766667285),(1367,9002839869819446468756),(1368,382835108740366361),(1369,756683907134595081),(1370,9335097462319832473764),(1371,13221142548),(1373,68009493773195773224362132),(1374,4949482415780776796520441406890021),(1375,139104731644094),(1376,819741999438938137),(1377,8523260544995784310824),(1378,382838957232504861),(1379,562996686222671901),(1380,9999974485),(1381,8412616123096320614464),(1382,828750302635261961),(1384,67707741933638032379027604),(1385,7084252354570109820981),(1386,125356406022196),(1387,70729281746453355025399953),(1388,76473192198282221259759776),(1389,8633945524590595014801),(1390,8560329707622726180999),(1391,125356540239926),(1392,68725181227028),(1393,2150128559605231334346751075393563),(1394,9335047902374241239068),(1395,72240439020971640621367440),(1396,76472970796818189708927124),(1397,1040451924943102153),(1398,55531042054164),(1399,70729281750956954652770452),(1400,137455463833783),(1401,137453383458999),(1402,247610980104290664207699984388),(1403,869298644079460476),(1404,1053948428361777309),(1405,8412616123095850680340),(1406,626468390451434468412533047456),(1407,9076694401758298259591),(1408,8781695141208258961583),(1410,7969822193993922060423),(1411,1382806833200303608436959859097664609058979844),(1412,9335065929974206242976),(1413,8412525992278625779732),(1414,869299743522979870),(1415,972878685320454277),(1416,6936804533563037032601),(1417,4169432575156343218193),(1418,74356059178275094828277920),(1419,9261364506677715837076),(1422,69518842933491073288577048),(1423,869295895434641574),(1424,66497856896837421320347796),(1425,106115221610677),(1426,1013416031178588313),(1427,73753035317191151377784965),(1428,1071983718196297894),(1429,1022420481855627428),(1430,1044962122311188646),(1431,1022418282630906004),(1432,1126035159524974767),(1433,16980041887),(1434,1067476821242126496),(1435,73752924623199418436657316),(1436,35667370430758769629257801),(1437,15301681193),(1438,1040432681274720391),(1439,100066162245719),(1441,9076874545743393079471),(1442,1139511873076871343),(1444,1040435979876753589),(1445,9334903781686459678748),(1446,8486367012868504215616),(1447,7084364967100782395422),(1448,1053943480156856492),(1449,481920348124839960),(1450,463926292795432998),(1451,68725181546525),(1452,9335106447526036168885),(1453,1134986279256465449),(1454,79170474745897),(1455,8449478083853298245780),(1456,85772108734599),(1457,8412165692762288783384),(1458,869295894964854944),(1459,1139539361538744494),(1460,68725181423645),(1461,138553766936681),(1462,1139520661719793694),(1463,73753035317191152250495140),(1464,16912449601),(1465,2064449),(1466,13422633001),(1467,101167352160415),(1468,1135007172259709015),(1470,1108014162871943327),(1471,1134992875521220628),(1472,9298185943824139460677),(1473,8264956580673515601950),(1474,100617461948569),(1475,123709488177287),(1476,4058752127208035762214),(1477,15435898981),(1478,139101106257950),(1479,9002857885867424759941),(1481,3726656680789190877209),(1482,130307430523045),(1483,9297717489193711812632),(1485,16980558014),(1486,54429382639636),(1487,73751411787513494880100505),(1488,722988418703555085364703068164),(1489,50583239368729),(1490,76169004915578754046541854),(1491,1013428677307007121),(1492,9334921797192333525152),(1493,16980304062),(1494,4501537034271128436773),(1495,106115690315806),(1496,9002880406064719110308),(1497,130307430523052),(1499,15033172033),(1500,1139544860908814523),(1501,66498004443764562592268342),(1502,139102650900639),(1503,1139544861244358813),(1504,9335178535360200810684),(1505,981897982156210240),(1506,70124486763719268796407943),(1507,8560262142083443769477),(1508,14831755284),(1511,68009198611783642810122270),(1512,98966516703367),(1513,104465887019174),(1514,549504032302391351),(1515,6174711875),(1516,869298093987979421),(1517,9335020885181033152542),(1521,9002880406064719110292),(1522,262472306053458110236139733022),(1523,58830852235300),(1524,544751954634877799151530934302),(1526,14698602694),(1527,55531511914573),(1530,76473560971027511392895124),(1531,9335043392731125129270),(1533,1010191112317746775529590734914),(1535,68916889154720540321357977),(1536,869298644079050780),(1537,1139516820879220884),(1539,16912228436),(1540,860252403705200678),(1541,468429893161099341),(1542,486445941273698372),(1545,1139516820879220900),(1547,468429892825489444),(1553,23112503773610125143370603418315843872148777639966),(1554,19647221428669554555518988),(1555,3837283095438648746009),(1556,15033958496),(1558,468396903785209861),(1559,1648378493358686247),(1560,968380035508920501),(1561,794708),(1562,8117432183074782183452),(1564,16913006689),(1565,9298285048309339881502),(1567,1139544860976062652),(1568,70730204196258027646017668),(1569,14905446628855839596585),(1570,163423802254450952530827460612),(1573,3837386668332527419400),(1575,67707741920127233496916116),(1576,9261364504478491115668),(1577,14497276051),(1578,135254360342599),(1579,9076843046386672386214),(1580,3837386691973973729321),(1581,119860593524848),(1582,1556591),(1584,127008090284164),(1585,563014831184781362),(1586,68725181227033),(1587,70126220762173494038659208),(1589,7969898764533436194951),(1590,74355948497810652570968233),(1591,454914145603756037),(1592,1886474563802689492889026859040774),(1594,1013428677307343008),(1595,7600779221730224898182),(1596,65289410679069454651039877),(1597,4624934138867132626823659052572820),(1598,12885926001),(1599,3837377677628094857224),(1600,1108009217821393049),(1602,609131788111892360949530787975),(1603,125355600715816),(1604,8302025735601191641245),(1605,1076488417872240814),(1606,9003065051450418045076),(1608,7969822201690503454867),(1609,9076653866610255323270),(1610,1107991623487602841),(1611,58337681387912967379746973),(1612,92366023761960),(1613,106115221610662),(1614,468400752277233669),(1615,139104731275447),(1616,16980123831),(1617,50583239565337),(1618,262470492369526738817313349636),(1619,1053948428026110109),(1620,8117436686677362835496),(1621,454914145604149268),(1623,52232909922324),(1624,1126035162276544687),(1625,1040432681274720425),(1626,46733808017433),(1627,2064481),(1628,9335065917328211517588),(1629,436895897662758932),(1630,6789163014883583885457),(1631,104465350000799),(1632,98410317651988),(1633,8449437548707872800916),(1634,1013430876934512793),(1635,1013430876397641885),(1636,1013430875927609497),(1637,1044962122311262409),(1638,7969898764534040232089),(1639,8449455562006065258644),(1640,8301940157860812161177),(1642,100617260679327),(1643,9002857885317668872340),(1644,382841706011574301),(1645,1031424932129874068),(1646,1013430876934234269),(1647,328801260268757000),(1649,119860593524820),(1650,137455464136910),(1651,549504032302358581),(1652,1139540463197888669),(1653,123709823385681),(1654,1103508914581086361),(1655,8523251547150365376678),(1656,26296571794562482897592324),(1657,1139514621720789020),(1658,1040457421293019305),(1659,15089819494550180372486),(1660,981897982155882520),(1661,1728702),(1662,8634089656273023344775),(1663,15435898953),(1664,1013397337668722830),(1665,76473782561669116780339374),(1667,120411020517574),(1669,123709488152729),(1670,9297992271997732044824),(1671,16040902799),(1673,74356059178275094828277929),(1674,130305551278212),(1675,1108016364646875326),(1676,1031430430090764457),(1677,130618134431408136),(1678,3837377684775725768740),(1679,118210990121095),(1680,563014831184764978),(1681,869295344739205279),(1682,70124745022643199228035236),(1683,7121298999746523029657),(1684,1013430876330598560),(1685,1040437629077045417),(1687,9002961468658854166676),(1688,9297992278594801811480),(1689,7969898756287098986644),(1690,1139511323186667673),(1691,130307430383793),(1692,137454927143102),(1693,34088551882790),(1694,100617462005913),(1695,9335178535359664062637),(1696,9335178535359059951789),(1698,1071983720276615337),(1699,2150158272886700134584118252052486),(1701,247607956756593339174915981316),(1703,1008926177124515936),(1704,262470492037476332790507159556),(1705,10201341976),(1706,118761685704851),(1707,454892702778335252),(1708,869299741644218392),(1709,85765463941141),(1710,8781690621112601616550),(1711,16980492503),(1712,8744747577974843482260),(1713,7969961801733610045575),(1714,2028404386586195586886435954900998),(1715,4746561748331088942179590742327429),(1716,1067459227310989472),(1717,65289410719601851297374341),(1718,2028486098790218399601680219283477),(1719,9335047906772287815708),(1720,19949194611139032291262468),(1721,119687567288493311217205314),(1722,9224480053220697628844),(1723,16913006705),(1724,17614096571487847391846150224063021060),(1727,3837251556495415607321),(1729,9297974255951901851702),(1730,69823768090473733498855577),(1731,454910296507981849),(1733,3837251556495415607313),(1734,1108012516356276359),(1737,463904850171043881),(1738,3837377684775725506565),(1739,463926292795146247),(1740,3837283095438514528281),(1741,1842020080779730948),(1742,8302025742745802571921),(1743,828761848245551165),(1744,7919722546),(1745,99512245297180),(1749,76471679349070650044497944),(1750,2515281263158786803703400460992540),(1751,9335065917328211706009),(1753,139100502753310),(1755,4362518558),(1756,47833118326809),(1762,140213118500505720982149428001397092171780),(1765,8301940157860208124052),(1767,1139516263136411678),(1768,9334872255941459755036),(1770,727940178934492589958258294790),(1772,16913006656),(1774,626464157476630468185081511990),(1782,16913006716),(1783,12819292332),(1784,14610330271413866733609),(1785,100617260728486),(1786,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1969221 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70c3e182a30851 0x6be0fc87530f22 0x229c2f589d5058d 0x263a0d8c40b1ab2) (w 0x1bc439588890b6a 0x81638387390d7a 0x2e045bc85751491 0x6c4102886d132e)) (q (w 0x30bc04f81af0a56 0x17cc1aa8333045e 0xe9418d820714ca 0x117c38a87570ee2) (w 0xb3c53c41b183f2 0x20740d84209840e 0x368422f8209105a 0x146c0d741b18636))) (q (q (w 0x4640d885130a3a 0xc6c1aa833308be 0x20b407380d1040e 0x6be0fc80d919ee) (w 0x6c660b857f0b51 0x81c0d881af0aa9 0x7e467b880101ce 0x35cc4668bee835f)) (q (w 0x1d640c881af0b82 0xcec06c8cf70ebe 0x46c06382071416 0xec18d818d1b42) (w 0x9c02d81f90dce 0x200c08985c88077 0x31e26987bf0ec6 0x119c31482610959)))) (q (q (q (w 0x2bc20c8c7db083e 0x1d0403341af8dea 0xec5b4874500cf 0x171c08e41b180b6) (w 0x33dc00484d30f06 0x82606c80e903f2 0x8a623e80550955 0x144c28d87630321)) (q (w 0x1f5c35d80c7022a 0xcf42cf85a30e32 0x155c2ac8a0b195e 0x1b9c6d0818d16d2) (w 0x18a2063c31b0236 0xb0c0b24191846a 0x2340fb822f14ea 0x7e43a9876d0402))) (q (q (w 0x23438c833a811b 0x64420f86bb0e02 0x171c25387450386 0x1454289851d0a36) (w 0x167c2a985a31bea 0x33dc3738da116d2 0x3643a987910eb2 0x7e418d811b018e)) (q (w 0x1d040d4408d831a 0x33dc0c680d90ebe 0x6a6373811b018e 0x70e40387430b91) (w 0x1d0439c86f1134d 0x9840fb82d507da 0x7e419d820104c6 0x7de28d851d0636))))) (q (q (q (q (w 0x8bc53a82c304c9 0x7dc19c83bb0f6a 0x107c35d86fd0e02 0x146c23384ad0322) (w 0x70c26285150a26 0x2342aa81190352 0x36467b875f0fb6 0x9c02d81f9018e)) (q (w 0x1b9c6d0818d0076 0x2360d8831b0236 0x8bc53c82c314e9 0xeb41dd875f0f6a) (w 0x81c505833b01b2 0x6346d0811b011a 0x1b9c01d81b10636 0x1d8a01dc05b03f2))) (q (q (w 0x6ac2e4408d8192 0x242c3e58854818f 0xdd458f418d91e2 0x6a44a688ee8353) (w 0x31c0c6c18d06d2 0x200c2ca85a902e6 0x7e43e087fd0f7e 0xe342e78267045a)) (q (w 0x7400f87b10726 0x134c0468003004a 0x32bc18c81f90fc6 0x2362ab855909e2) (w 0x9400e856b1ba9 0x32408e877f0f06 0x145428d85c70c46 0x1ae40fc86e7011a)))) (q (q (q (w 0x1e7c406408d8ab2 0x14542898056818f 0x31c3ec87e308ce 0x234003800102de) (w 0x155c2ac8caf09e2 0x276c47e405783f2 0x265a046c997125e 0x16c02b4145828a)) (q (w 0x26a02bc03b004e 0x155c2d089ab0e9a 0x26bc48e8d351116 0xec02d890310ce) (w 0x2b8c612405780ae 0x9ac11882f71886 0x7400f8dd504ce 0x6ac0898763004a))) (q (q (w 0x36b43d588030b92 0x13c43f187bf09a6 0x5ac3a680628137 0x7e404d85c7172e) (w 0x368401d805b0b2a 0x9c65786e700ae 0x1e7a04dc5570ab2 0x12b45d084670fb2)) (q (w 0x1454289803d0086 0x10c5d041a98002 0x1f8c537879f00aa 0x23c20d5c0010352) (w 0x242a0d8c8ef193e 0x1b340d883251422 0xc9449141b18da6 0x8b40c681b11212)))))) (q (q (q (q (q (w 0x1d8c012801d04ce 0x200c0fc85c90226 0x26c2ca87bf09a6 0x32bc2ab84f10356) (w 0xec02b8da10ab2 0x1b9c02d81f9004e 0xb846ee8b96831b 0x6ac04d818d0b8e)) (q (w 0x1564657859509e2 0x7e43738da10aae 0x15c01d802700b6 0x26e2e7855680af) (w 0x323202bc02700ae 0x26844918d310dc2 0x35420c6c42f1212 0x6c62e285c70356))) (q (q (w 0x6520e1c0230186 0x1b7c192886b06e2 0x3440c68921085e 0x1dfa0cac8350e9a) (w 0x21820fbc02303f2 0x328447842019706 0x94442a423191de 0x8c436f8dab1216)) (q (w 0x10bc068818d032a 0x7de06181f6832b 0x29bc0fc845d0356 0x5ba121c02303f2) (w 0x3140788cc303fe 0x219c6d0899b06e2 0x94606881f90512 0x65212fc0d70fbd)))) (q (q (q (w 0x65602b803b00b6 0x170c4778b33112d 0x21545c2889a84c3 0x2322140cc0304c7) (w 0x242c1bd8baf07ae 0x1d3c14088531132 0x2e5c2e180d104c2 0x16c02b81950b86)) (q (w 0x6c202bc03b004e 0x1a540c841958226 0x1bc439d8901143e 0x98638389e30816) (w 0x23dc2308195112e 0x20d44788cc50aea 0x1b9c47e88511206 0x1564278859503f2))) (q (q (w 0x1a8453041958aae 0xa1653482818de2 0x1b7c383872b134e 0x644144c74d085e) (w 0xa8628a829b8a36 0x1b9c15089d717c9 0x274c14289328547 0xa1621786df13b6)) (q (w 0x2f9428a851b0322 0x99a152c1f9028e 0x4543b18025003a 0x65415182a4854f) (w 0x13c42ca8caf0dce 0x7e408c85570ab2 0x110c16d8af6832b 0x2fa41bd840b1432))))) (q (q (q (q (w 0x22cc0eb8b731276 0x242443682a3932e 0x165408c8195054b 0x2bbc22141958aae) (w 0xb06217837b03de 0xb1e11980411741 0x89a164c11b0ead 0xec41a42cb8d12)) (q (w 0x1f7411a8482859f 0x1e843e982c7054e 0x131c26889ad08ce 0x1ae4604873a858f) (w 0x8d40c886270d2a 0x184c2f8866685df 0xd44392899f0c2e 0x310c3a6826503fe))) (q (q (w 0x1aec18c832106b2 0x344177841f0512 0x1d7c3b1845b0dbe 0x46c01181f90186) (w 0x2bd424f805b0dce 0x16142af80c30236 0x16c0fc84d1098e 0xb22144c023004e)) (q (w 0xa242e48803022a 0x8c013805b03f2 0x16ac3a68c5a8513 0x74c09942f38b62) (w 0x218445385771086 0x14c02f82f303a7 0x30c57a849f0dde 0x143c26281a90542)))) (q (q (q (w 0x1b9c2ae80230512 0x4640ca80d103f2 0x16c013803b00ae 0x3943b44289859e) (w 0x17243a688030592 0x1554061857f0b2a 0xa6c0ca81f90232 0xa242aa85950abe)) (q (w 0x9c01d80570dce 0xa265b882cf00b6 0x1bc4530869f18b5 0x219465c89328537) (w 0x33cc48042a18536 0x8165cd82050de2 0x4842d882a1120d 0xa740ba41218e0e))) (q (q (w 0x37c41328213053e 0x17c0e981c70242 0xc841ac8ba100a6 0x161c57a86bb093e) (w 0x1344263857d0b0a 0x200c20f87990b92 0x1d8c3ac87530f26 0x30c08d8cf10592)) (q (w 0x7e42ae855f05de 0x48606880230aa6 0x71e44b826111e1 0x16c45e18cb919f1) (w 0x74c0e382850b56 0x127c377805300be 0x6a417780c315ea 0x48428784c50a2a))))))) (q (q (q (q (q (q (w 0x8c06881f90aba 0x74e21789ba8243 0x24fa130c42f0525 0x10bc4934293885e) (w 0xb3e217887c8543 0xf32179c42f14ed 0x10bc53342f7885e 0xbf62178aa485f3)) (q (w 0x2b6219ac42f15f1 0x10bc5154337885e 0xd5e2178b668673 0x2df21adc42f14d1) (w 0x10bc5ac438b885e 0xe462178b50871b 0x27021c9c42f15ad 0x10bc0074395885e))) (q (q (w 0xe5e2178afc801f 0x288a1d3c42f15b5 0x10bc18343a9885e 0x4e2178012860f) (w 0x2bba00ac42f0029 0x10bc17543ad885e 0xede217890e85d7 0xe721e0c42f1881)) (q (w 0x10bc653439d885e 0xf3621788ce878b 0x280a1f8c42f1a05 0x10bc67e43f3885e) (w 0xade21782b687ef 0x35d2203c42f14d5 0x10bc6b3440f885e 0x109e2178a9a8827)))) (q (q (q (w 0x2c32214c42f14f5 0x6c257871513b6 0x200c10281150592 0x2f942e485a509da) (w 0x16540a3857f03f2 0x65408c81210aaa 0x15c3738005004e 0x97401d87130512)) (q (w 0x19a44ed8388840b 0x81428a8513094e 0x4842aa85950e0e 0xec0ca81190512) (w 0x15c3738005004e 0xbba090c25d0e26 0x15c37381210abe 0x48612e80270e26))) (q (q (w 0x9940ff8bf51271 0x81636f831906b2 0x1aea0b8c32102e1 0x5c440482f1040a) (w 0x1d8c3898ba10ece 0x7e43a987990eb2 0x1d9c181826a840b 0xe3c10981750372)) (q (w 0x1aec40485890506 0x1c4c102822f06b2 0x1e64004878d0ec6 0x13d43a581f90ea6) (w 0x1d8c20f84d308ba 0x16fc2e085c3188a 0x154c06880270242 0x15c01182c90f72))))) (q (q (q (q (w 0x140fc803b0e26 0x15c08d86e704ba 0xcda004c25d0e26 0x22b449a837b03aa) (w 0x1400488671336 0x97401381210b86 0x225c16288f08013 0x5d408a800882eb)) (q (w 0x170c38980570076 0x2612e80270242 0x1a6c35c82d106b9 0x157c11a81910c4e) (w 0x9c09085c10e96 0x1b9c08d82a7103a 0x15c11a800503f2 0x26004825d0e26))) (q (q (w 0x81638989db1869 0x84e08a8c2d01d5 0xa0e11a820502e9 0x51c3de87770426) (w 0x15542ca85a10b3a 0x140fc803b0012 0x17042e1871300ae 0x97401381210b7e)) (q (w 0x233414182a68013 0x16842ce81470356 0x242ab85590b2a 0x15c00281f90076) (w 0x16fc2e085c30e26 0x1d3c12e80270242 0x196c17c40098242 0x116c274845d12de)))) (q (q (q (w 0x1d8a090c5f10dc2 0x6ac0a3c023022a 0x84e2df85c109a6 0x24244d081211351) (w 0x974004803b0e86 0xa0e3a189ae8243 0xec01381210425 0xa0c12e800503f2)) (q (w 0x1d0c02b41218012 0x1552090c25d0242 0x97401381210b9e 0x1a041d787ae8243) (w 0x1df440b86bb01d6 0x1e843ce829709ce 0x2e8413487990f3e 0x5bc00380550086))) (q (q (w 0x139c06386ba80ab 0x15423387d30fb2 0x1560b780070046 0x15433885850485) (w 0x1437381a90e82 0x97402b803b004e 0x140fb40558aa6 0x1dfa02ac05504ba)) (q (w 0x2472063c1f90186 0x2e820fbc90304a2 0x31c109c043007a 0x131c2e488030f36) (w 0x9c0028055098a 0x156011825d0076 0x90e1b6837b10a5 0xebc3b382f1016d)))))) (q (q (q (q (q (w 0x65c6b887110eb2 0x45c0fc80c3031e 0x13ac22e84f309ea 0x8c0fb80550386) (w 0x9c0fc86e70aa6 0x1401d812100ae 0x1e74109405584ba 0x1c00080eb0ef6)) (q (w 0x1eac3b0811c800f 0xc00d80211baa 0x2152001c007018e 0x31463140c38516) (w 0x375208ec1f9188a 0x7f408e801b0042 0x171c5a98df50f4e 0x15542d380070006))) (q (q (w 0xec373805700aa 0x974013800503f2 0xdec4ea81308007 0x1d04483893910d6) (w 0xd645d0800780a6 0x1aec12e803b000a 0x107c26987990b0a 0x9c08d87630ea6)) (q (w 0x1b9c12e800503f2 0x2bd400386ee80ab 0xec06b80550352 0x974013800503f2) (w 0x8c001812101a2 0x140fc803b19e2 0x1e011800304ba 0x24d439183a50581)))) (q (q (q (w 0x19c443389031322 0xec00280070cd6 0x154c09080d104ba 0x110c3508af6800f) (w 0xdec02ac40b0e76 0x24ec4d488b30f52 0x1c484886d023b 0x2412e80050076)) (q (w 0x84c0a340078242 0x172440188070f36 0x1c26284c70046 0x140fc803b004e) (w 0x1e001812104ba 0xb0422382dd05f9 0x1a0a3c37b03de 0x2422003c0030232))) (q (q (w 0x16942d18159023a 0x142bf81f917ca 0x2412e803b004e 0x47600385550242) (w 0x178409984b50c69 0x75c2f886f10cb6 0x226c499892913ee 0x56642a8931125e)) (q (w 0x241c4358b251329 0xbb411681590e82 0x169c6788c9d185a 0x34400281f90076) (w 0x129c2aa85950242 0x47428a8513000e 0xa94001825d004e 0x48400480050076))))) (q (q (q (q (w 0x97400385550b2a 0x4863a08938823b 0x4720acc70117a9 0x222a001c0030232) (w 0xc6437085a7137a 0x36844cd89af126a 0x155400188671206 0xec00286e7000e)) (q (w 0x992001c00904ba 0xd2421f81ff05da 0x6e418080b6800f 0x13d404f87671366) (w 0xafc5d084eb08ba 0x1dc43cc855509a6 0x1d4c3ef876315ee 0x30b400382c9188a))) (q (q (w 0x75420581150236 0x24ec459823506f6 0x15c4d7890910da 0x170c2e085bf0e86) (w 0x140fc803b004e 0xc068800904ba 0x27e131890a800f 0x275443081dd1095)) (q (w 0x1cec68781a2816f 0x1b841f48a14823b 0x2154498832506e2 0x2c8c490418f9216) (w 0x241c0c781978486 0x974002803b0e82 0x63e0af80d10012 0x22120d4c3d517c5)))) (q (q (q (w 0x22120dcc1e103de 0x1cea0e1c9170352 0x7f61d681f7828e 0x6a442442138372) (w 0x90c0e1821310a6 0x30e5b180c30dc2 0x10140d786d306c9 0x23bc47883750dea)) (q (w 0x140c780c310a2 0x1c068825d0076 0x11ec16385c88187 0x200c00382ef0a2a) (w 0x169c2aa80270592 0x140fc8c2d188a 0x45408d825d0076 0x1b9c0618003046a))) (q (q (w 0x2e82061c0c30232 0x46c3a98799159a 0x8d41bd8115185a 0x21b449d81190f52) (w 0x1c06180571212 0x7e401d80d10006 0xe004825d000a 0x4d402984ad13ed)) (q (w 0x246ec40078262 0x63e2cf85568187 0xe520d4c20111f9 0x214c4248325100a) (w 0x70e5b18243141e 0x214447783cd10e9 0x155c57085950386 0x30c12e803b000a)))))))) (q (q (q (q (q (q (q (w 0x10fa0e1c003031e 0xf54205826b05da 0xb4c50489f9004a 0x4c409a8053095a) (w 0x84e0dc837b0ab2 0x110c05383d30621 0x102c50c8a1305d6 0x3bc442886f002e)) (q (w 0x45410980f501ee 0x6ac5f285150a26 0x156400281f90076 0x6e42d18027195e) (w 0xdec12e8557031e 0xc0e18ae10186 0x222c1e288ac8357 0x2b84061837b0356))) (q (q (w 0x6ae0e181190006 0x6ac109c74110d5 0x23d20d5c25d000a 0x5340a48251801e) (w 0x28640d085410142 0x1bbc205805f106e 0x7e45f288970a1e 0x240c47e8027000a)) (q (w 0x6c2050c25d0076 0x23dc23080a1022a 0x21d42f285e30aea 0x23f442889031472) (w 0x2b842ca85a30356 0x70c2ab8559195e 0x140fc803b031e 0x30c001825d004e)))) (q (q (q (w 0x15c04d81948143 0x1401d80270142 0x26f2001c00304ba 0x1d1400140578dc2) (w 0x26c61c82888137 0x9740048003083a 0x2608b87588007 0x110a04dc7e717ca)) (q (w 0x27c5d780b70486 0x7e41d2809b0b8a 0x1bf40d789208137 0x5bc2fe87231272) (w 0x151c0fc87e70eb2 0x97400280030aaa 0x17140cb809e8143 0x39406b809b0142))) (q (q (w 0x1d0c3a089070a8e 0x1401d80270006 0xbb4223409b84ba 0x2ebc05b824304d2) (w 0x27c0638043007a 0x1d04483809b0b8e 0xec00280e50e86 0x14033825d004e)) (q (w 0x3752021c55704ba 0x6c0108d950bda 0x19a04dc0eb0002 0x97400280430b4e) (w 0x19e1ea84428087 0xf541a481ff17cd 0x28a402140a181ea 0x30e5a1840e8087))))) (q (q (q (q (w 0xd2435f83df05ee 0xc941b880f5069e 0x23f448b88850dea 0x1e9c04d40eb90c2) (w 0x1d14021409b8ef2 0x15542328cf08087 0x140fc803b0aae 0x63e001804304ba)) (q (w 0x24e44358bff111d 0x17cc2ca8741120e 0x63c12e80050076 0x56430e418f8006) (w 0x7e43ac85f50cfe 0x7e43ac861c832b 0x1ad41df8722832f 0x6541d78601032e))) (q (q (w 0x24e20cac6e702de 0x21ac483834906f6 0x1c8c3a083a5032f 0x34401d87e70b0a) (w 0x9c2a385fd03fe 0x3940ca81f90eb2 0x2a342aa8ae101ae 0x974002818f0b4e)) (q (w 0x6da0d5c0430006 0x1d0435b835d0586 0x6c611785a70e46 0x5b40b28df1032d) (w 0x171c0d883a502ce 0x8bc0d585130a3a 0xec3ac8d730f66 0x3442a3802703f2)))) (q (q (q (w 0x17e40ac820303fe 0x3940ca85fd0dce 0x145468ae101ae 0x63c2d3855504ba) (w 0x10c08d80030086 0x1c8c0688d9e8087 0x28444585a715c2 0x24d45f3837b03fe)) (q (w 0x19ac33888671206 0x97401d80050086 0x22e2021c7450006 0x2e5c5cd823119e6) (w 0x8c41bd809d175e 0x2742e18b9706d2 0x7046d582308143 0x34406b80a1013a))) (q (q (w 0x9c002803b0aae 0xc02185f304ba 0x7fc1eb83488143 0x8c40b7809f0486) (w 0x170c6b98b970eb2 0x36ac6e7409f83f2 0x26a20accb9705c2 0x34c40b089230a92)) (q (w 0x8c448441619b56 0x5861b4816102cb 0x215449d84e51215 0x8dc0ff816111e2) (w 0x17143f3875902de 0x27c0fc81590b8e 0x119423180a1013f 0x974002803b004e)))))) (q (q (q (q (q (w 0x155c06880430006 0x46c3ac40a18aaa 0x5866b9811502b3 0x26920b3c1751211) (w 0x1544d4416d846a 0xdec1cb816f9166 0x59e0b38369016e 0x16c40eb8c751785)) (q (w 0x24bc44d89f70b56 0x215449d8669150e 0x17cc12e816d02ce 0x171c2e287e682cf) (w 0x56423181f902ce 0x7e42328161022a 0xc546855508c6 0x9c01d80430142))) (q (q (w 0x8c2050c25d000a 0x170c2d08b970166 0x23cc1b441598b2a 0xdc41c688ca82c3) (w 0x59e42a893b1216 0x34406b80e5013d 0x2cc0b085a50ab2 0x1654046816502ce)) (q (w 0x17cc02180a102b2 0x14013803b0006 0x173c050409f84ba 0x1562059c25d004e) (w 0x464151415984be 0x27c2f9837b0646 0x2cc00283690006 0xec02180a10b2a)))) (q (q (q (w 0xf74574416184ba 0x171c068825f10ea 0x71c54982291616 0x2424662857511ee) (w 0x1b9c1b481ef02c2 0x17cc013800503f2 0x2cc0468003013e 0xec02180a10b2a)) (q (w 0x36546e240b384ba 0x17b40a182371816 0xc12e800503f2 0x23c4142893a8287) (w 0x1654021803b0166 0x2842bf809f0286 0x1d3c04fc25d004e 0x78c52f88248143))) (q (q (w 0x34c404d88910182 0x26e43685751212 0x321404d80d70325 0x1bd42ba87e709a6) (w 0x25bc2e385c5064a 0x2e5c49189971a62 0xec013890910da 0x284021800503f2)) (q (w 0x11942ab80d1151a 0xc12e855508c6 0x1c9c29e86908137 0x1b7c38389dd0bbe) (w 0x3c00a882a8167 0x292463a83f70183 0x5862ba889903ae 0xdc40b3c38d0699))))) (q (q (q (q (w 0x16c40b08175864a 0x24f42ba80b30b56 0x58636f81a916da 0x5d636f8175122d) (w 0x2846e880d70011 0x171c3f384650aae 0x1714001855508c6 0x97400281f9004e)) (q (w 0xdc455783948013 0x155c0688009064a 0xec0b08a550dbe 0x2a3405085f3000a) (w 0x97404f855701a2 0xec41a809b0006 0x1ce2004c25d013e 0x277404dc6f51bde))) (q (q (w 0x214443688530e0e 0x5865b9809e81af 0xe520c7c74d1241 0xdc40c9c32513ba) (w 0x27c5fb8160832b 0x10c004859501ae 0x20d412e80050076 0x2612e809f0076)) (q (w 0x20920cbc11917c9 0x295404f41a9802a 0x2c720d5c25d000a 0x2e6c39d86f10d2a) (w 0x2845db809e8363 0x70e34f8a60836f 0x1d3444741c78de2 0x8a62ba84328407)))) (q (q (q (w 0x308a117c57512d9 0x15540048355083a 0x58404f80a10006 0x22f2118c1b70356) (w 0xa6c00780150026 0x8c411bc5ab0b62 0x240a181b702c2 0x118c5f2874d0a1e)) (q (w 0x7e405080030aaa 0x97404f8027000a 0x97404f803b106a 0x13f414d896a8463) (w 0x1c9c2f185e50aea 0xa6c4d342438e0e 0x75c3a682430b62 0x16c43a6829a8487))) (q (q (w 0x27e445088ab0166 0x1b7c2f9816d0486 0x23dc0eb8dca82db 0x15f40b68381112e) (w 0x1074013803b0462 0x58400483550142 0x6ac00180d1151a 0x97404f8557036e)) (q (w 0x220b6c0090232 0x10641c541ab8232 0x212c4ee86f10362 0x25620d8c85110ca) (w 0x75c2f281b789fa 0x8c638386df0e4e 0x8c445586f10835 0x8c636f89d3079e))))))) (q (q (q (q (q (q (w 0x2edc0d88355083a 0x50c0d585f30142 0x5840b685950afe 0x9c001809f0012) (w 0x20d412e80050076 0x2612e809f0076 0x7bc45685c31321 0x100c1bd839703aa)) (q (w 0x219c00185f3004e 0x97401d8903000a 0xe0218009135e 0x16001805b109d) (w 0x2642a839f10a5 0x2f5c013c4631949 0x223a01dcc6f0aaa 0x34aa021c939039e))) (q (q (w 0x73c418405b864a 0x155204fc1cd03b2 0x17040478c6f004e 0x21b2004c0090b7e) (w 0x2600481110e86 0x2c54013c2fd0885 0x2dc20583250dea 0x27b442a884b10a6)) (q (w 0x145428d89d0811f 0x15545eb846317ca 0x102c03340a18dce 0x2d3a0a1c1d106f2) (w 0x1f3403341619586 0x269c0b08379175e 0xc5d2808b0e82 0x2482033c0dd0666)))) (q (q (q (w 0x105c677405b80b6 0x1ea40b74161864a 0x284033855682db 0x1eac143823c80cf) (w 0x1894240875f01e2 0x3c2050c5ed13a2 0x1a6c14382cd1b2e 0x3146cd881d0142)) (q (w 0x1b9c35d8c6f0aae 0x1aea078c5ed0006 0x3c2050c5ed0142 0x2ebc39d40f18666) (w 0x31405086951aee 0x1b9c35d8c6f0aae 0x2bda050c5ed0006 0x3c2062c443060a))) (q (q (w 0x582050c3330142 0x226c4858ac306de 0x5b202dc9a700b6 0x16c3a0893b06f2) (w 0x132c26785850142 0xc047800300ce 0xfca02dc009000a 0x111c2218067878e)) (q (w 0x215442580b70816 0x16c088808f93ea 0x2600280030012 0x8541e986bf1761) (w 0x16e1928395035e 0x16a050c21310d9 0x42c05040f186f2 0x38448340098012))))) (q (q (q (q (w 0x5b608d8d4682c3 0x155c0b7c0e11031 0x2152004c0090142 0xcd20d5c8f11946) (w 0x10142238443060a 0x7360f481b186e6 0x7da0ecc1fd11c1 0x7de4ca88b10816)) (q (w 0x265c5e7840b0189 0x7640fb87411166 0x349a062c11f016e 0x22c42058a1300ce) (w 0x32dc56480c480cf 0x3160048003139a 0x22c407383c5111d 0x3143a581d9920e))) (q (q (w 0x23b42a3816c83ef 0x7dc1bf878513da 0x2408f81f90006 0x5b62ab85bf0b82) (w 0x234407383c510e5 0x2aec4b741f7912a 0x7645468741132e 0x2dc062800303ee)) (q (w 0x344004811f02da 0xc1bf8450818b 0x5b4062855682db 0x144c25340c58012) (w 0x3146ec416d8a2a 0x7de08d8cf6818b 0x8f63a081ef1329 0x1d0411e81fd1329)))) (q (q (q (w 0x8f60688003139a 0x265c0fec1ef03f9 0xc4e680d1047a 0x90e1e981d2847b) (w 0x110a131c4470892 0xc1418482fd03a6 0x8f42ab426384c6 0xf3408d88d2847b)) (q (w 0x2da4269887319ee 0x23b446885470aae 0x99608f81f90006 0x170c51c8b690371) (w 0xa263a089948507 0x2aec3a08a8d12d9 0xa0c2ab828901a2 0x2a344b742838b86))) (q (q (w 0x155c4cb80d11576 0x994141899703de 0x170c2e385c5047a 0x9941bf8009018a) (w 0x171c2e18009047a 0x266ec80c50b8a 0x2d7c06e83d5111d 0x316068899f10d6)) (q (w 0x21b45af80dd1801 0x774437423d9342 0x312132c7cd110a 0x34411e80050e82) (w 0x3162ab80050012 0x8f600a801304a1 0x110c224830903a5 0x3140b780a084a3)))))) (q (q (q (q (q (w 0xc22840c58aae 0xa0e0e9873882df 0xd3c1e986cd0da6 0x267c10e86e116be) (w 0x1d044cb428b86fe 0xdfc06881fd0e96 0x15520fec0d10516 0x76455d896d0282)) (q (w 0x223c0f08cb7132a 0x47c0fc890701ce 0x6e20ecc0d106fe 0xa5e51c828b81ce) (w 0x3140b781fd03b1 0xa6e3a581d98012 0x2242151c7411211 0xdfc3a088b3078a))) (q (q (w 0x25bc0818554854b 0x17143a089971576 0x47c0fc82a50b8e 0xa5c15180e706fe) (w 0x240fe81d90536 0x155c062816f01a2 0x1bd44aa40099bb2 0x32f464981a2818b)) (q (w 0x1bd445b841713ce 0x22645a58a908207 0xda20b7c877175e 0x2fea01dc7130076) (w 0x214c0ecc11b19ee 0x6bc04a803b01c2 0x17042df85570e0e 0xf1444b403b8012)))) (q (q (q (w 0x3441328353151e 0x96454741fd81ba 0x7f2132c0d111fa 0xda413283790216) (w 0x7f62f980050e26 0x39c43082591091 0x17cc06881fd01c2 0xee004803b0aae)) (q (w 0x2d7c45483c5110d 0x384039837907ae 0x140688d5301ba 0x2401d85570b86) (w 0x614073836883fb 0x2a3a0c2c0d10e26 0x34447f88fd0132 0x2d7c463409981c2))) (q (q (w 0x61406e809907ae 0x7f42ab871301a2 0xec00280090aba 0x23443c283528077) (w 0x118c24084d319ee 0x1a542aa88e513a2 0x102c5cd873b0de2 0xc373889503aa)) (q (w 0x17042e1811f03f2 0xfca04cc0d10b7e 0xd241a682a1064e 0xfca0c2c6df07ae) (w 0x75450982510796 0x9661bf889703fb 0x96407381d902dd 0x34404c837f030a))))) (q (q (q (q (w 0x6bc01d811f03f2 0x17042e180090e0e 0x203a04cc5570b7e 0xfdc0b7c00f002a) (w 0x179c2d5853903b3 0x236c2ba8cc51612 0xc47081ef151a 0x74c1f9844684cb)) (q (w 0x9441ed83cb0537 0x3440c282970543 0x18b413a429786fe 0xc2410a8a570d4a) (w 0x22e43488735051a 0x7bc09385bb09be 0x27ec07a82510a0e 0x1b7c1eb89db030a))) (q (q (w 0xa82152c37f0e0e 0xa82153c37f1472 0xa5c2ab42c383de 0xec04c8265052f) (w 0xc05d40998012 0xdfc564818484cb 0xa840ea89fe858b 0x96454082c786fe)) (q (w 0xec2e18265058a 0xf745df42598012 0x51c46880e710e6 0x74c39d855701a2) (w 0x238c47086dd029e 0x74c22041478006 0xa9468c814f07e6 0x51a152c37f07ae)))) (q (q (q (w 0x2404c8259052e 0x1c2c449403b8076 0x1fac1f983a91a32 0x1b7c1eb8ba9060a) (w 0x110c1fd83f28133 0x118c6b941478892 0x24c408d87590aaa 0x28d41a4890b043a)) (q (w 0x37c069887919e6 0x235449280d101ba 0x9660d588550006 0x9641b781111215) (w 0x215400188d50aae 0x2e8c43c42598356 0x9644978a4f052f 0xec38388550356))) (q (q (w 0xec11542598012 0x1b7c1c68cd6858b 0x1b34193841a8593 0xb4608c889a859b) (w 0xb24485892f03ae 0x2eca175c00311aa 0xd244fd872b042a 0xbbe36f8707199e)) (q (w 0xb44178c419197d 0x242c17582ef06b6 0x34400188d50592 0x1cac36e8ae885a3) (w 0x13f439342eb8e0e 0x251455486bd1786 0x1c1c20c8cfb1736 0x226c08c890a8607))))))))) (q (q (q (q (q (q (q (q (w 0xbcc181809b0623 0x28f42f282eb07ca 0x23c4073887915ca 0x24bc38380d105a2) (w 0x148465986a48137 0x26c2ab42d18bca 0xec162800904b2 0xbcc18183108137)) (q (w 0x2b9451e85e505d6 0x155c06880e710f2 0x24bc04d878506ee 0xec46a8259058a) (w 0x2802004c0030012 0x384429403b8d7a 0x72c081409b91de 0xdc41b7800484b3))) (q (q (w 0xc0e3a78008858b 0x2aec02986ef12dd 0x171c45981d70262 0x20f2188c00311da) (w 0x4c0d443218cba 0x2dcc00441a9801e 0xcde2ba8d328647 0xd4e43080e111f9)) (q (w 0x1a7c1f885b119f1 0x1bc45308b9b0d42 0x295400443598e0e 0xe063a78da286e3) (w 0x241b8855701ba 0xe260fc8cf086e3 0x75c5248c7503b1 0x17140cb41d98aea)))) (q (q (q (w 0x76444a838f8b8e 0x15d405985ab0b62 0xc47088d311b6 0xdc408f81f90646) (w 0x15d429840b38606 0xdf40ba8a95072f 0xea60eb8aba82eb 0x3c00a881f113e)) (q (w 0x8c42d585b10026 0x171c4e88bb706fa 0x1b9c28785150a36 0x8c62f9845f083a) (w 0xea643783a910fd 0xdf40eb8abb12d9 0x17143a689951162 0x3440ba8231032e))) (q (q (w 0x47c0fc83230012 0x117c23180b30606 0x2ce2ab83710be6 0x15520cbc5ed0c05) (w 0x10645cd40b38166 0xd3c1ad86cd059a 0x8c610e86df199e 0x98437884110239)) (q (w 0x1a24394411d8716 0x75c178835b023a 0x8c21d7c7070dbe 0x1d34475899f06fa) (w 0xc059855701a2 0xdc41918009083a 0x1c1c37a80c28167 0x3440b340c386b6))))) (q (q (q (q (w 0xb1419286df0aae 0x2ce19180b302cf 0x21420b0c16110d5 0xdc6547884901ce) (w 0xefe2ab874d02c1 0x221e2c0090166 0x78c11443cb831e 0xfa647e8a930453)) (q (w 0x8a6470822911b5 0x8fa208c3371329 0x5c428a851b13a2 0x16144058be5050e) (w 0xbaa0b8c7ab0d76 0xe943a684111ade 0x8a40b885f90676 0x1c4c00186e7151a))) (q (q (w 0x27640af80d10646 0x46c3af81f7100e 0x36404a85550046 0xc6c08c8a3f0aae) (w 0xf1418180090796 0xbac17882f28047 0x8c25288a902e3 0x57c1f48119147e)) (q (w 0x2cc2ab855501a2 0xf2c1818323078a 0x225c0eb83368047 0x2a4c47f8463071e) (w 0x80a143c8d111fa 0xc011828701ce 0x155c2aa80d1012a 0xc0c1e280090166)))) (q (q (q (w 0xbc408e40238796 0x240598834823b 0x28fc0b18884850f 0xe3e3a688ea82c7) (w 0x2aa462d43e98006 0x98420c8cfb128a 0x22c41e883e50d0e 0x16d417585e50e4e)) (q (w 0x265444786dd0e0e 0x39c08c81630e9a 0xc0c1e58023050e 0x242ab80d10646) (w 0x78c4474023878a 0xc0e0738995050f 0x25b41e2c3771575 0x22c40a083cb91d6))) (q (q (w 0x15540688303132a 0xc59989070aae 0x1d3c1df811f03f2 0x2419180b30046) (w 0xbaa004c0090e9a 0x8a4439402385e6 0x5062e780088167 0x242a114cb771165)) (q (w 0x21dc44c89170286 0x14001808f0222 0x7a413141438e8a 0x42c42942eb86f2) (w 0x50e0a183038232 0xc8e491811110d9 0x169c19141438286 0x2e320a1c0090286)))))) (q (q (q (q (q (w 0x242ca814313b6 0x44452a808e8287 0x50400280030286 0xc8e52a88548287) (w 0x12b20a1c3030285 0x244428a8513159a 0x3d42d18abb17ca 0x15fc6e88877172e)) (q (w 0x289446980950012 0x80444c81d70006 0x8060a08143023e 0x169c491894d1719) (w 0x80600485950402 0x265c4b7837d1575 0xea4442430391da 0xc0c0598a3106fa))) (q (q (w 0x3441c4801b095e 0x168c27684f10ab2 0x15fc2ca800317ca 0x80408f80950012) (w 0x6e0a1814102c6 0x3d442b83d50739 0x165407a80070167 0x1e001878502c6)) (q (w 0x1c439826310f1 0x1e0b180030f0a 0x203a1c4cc4f11c1 0x52463b439d80ee) (w 0x1a4377881f1142 0x4c4029807500f6 0xe241f4837d1576 0x58c001855d01ea)))) (q (q (q (w 0x145428980070a1e 0x144c28a80070406 0x50c0a080090036 0x2edc04640078402) (w 0x1ee3a688b08037 0x2360f781d71136 0xd6a1c4cca911a9 0x1cac44d83bf85e2)) (q (w 0xf4638386df13b6 0xe241e882631275 0x4721c4c0030f0a 0xf46476889513ba) (w 0x1bbc1ad82f11141 0x4c436f805313a6 0xf441be8abb0622 0x1b2c30443118006))) (q (q (w 0x227c0aa841b0026 0x13f41e7835b05e2 0x1b7c393872b0bca 0x3bc07b8b710e0e) (w 0x2341c4841d0622 0x16945f2850f0036 0x804003815f0b4e 0x504004857f0b2a)) (q (w 0x245a003c143012a 0x6e00381410232 0x78c0598c7d1241 0x2ce67584ae811b) (w 0xc512808d10ed 0x1b8410e8320811b 0xc4622d8a870403 0x16542d381190119))))) (q (q (q (q (w 0x240a180070036 0x4c16c8944811b 0x182412384fd04ea 0x32c41585df0713) (w 0x3dc0938129068e 0x7fc0cb412781de 0x8c41a7891902ea 0x246c166800311a6)) (q (w 0x274c1e7841b0de2 0x62c00485950dbe 0x1794034838882eb 0xd1c093882b02aa) (w 0x1b2c0ba80ef01ee 0x1c9c1e7835b0836 0x1b7c6e889d302be 0x2894491894d0e0e))) (q (q (w 0x242ca800311a6 0x1c0c581430282 0x1c08c808d0036 0x9345c4898e800f) (w 0x145428d8363045a 0x1bd44538be5082e 0x168c085801b9292 0xb1419280090afe)) (q (w 0x218400188e1000e 0x169400d408d8282 0x265c51888850216 0x15fc2ca8861011a) (w 0x1c16283250012 0x6e0a0800311c2 0x30a046c2150721 0x265c36f8a9907c2)))) (q (q (q (w 0x47c04680eb0b4e 0x2400188e10036 0xb1419283550282 0x201463d401b800e) (w 0x21cc07a81e3072a 0xb141928003000a 0x30e6f78428811b 0xf7c5538def18d9)) (q (w 0xe42075c6f5064a 0x49e0c483490566 0x1c04680f10241 0x242ca801b0b4e) (w 0x3ac093408d8e8a 0x3c612587ca81d7 0xc47681950009 0x42c4f388b2824f))) (q (q (w 0xc941aa80d70326 0x2d544b740d7858a 0x8b412689a9072e 0xd540c682c51a7a) (w 0x3c44124143823e 0xc940a180ef01ee 0x23406b8195024e 0x1c00485950036)) (q (w 0x9345aa89a8800f 0x444428401b845a 0xf6414d408d800e 0x67c06bc2510792) (w 0x21d40f1800311a2 0x167c47e808d0b4e 0x1e12078c0070012 0x23400180f10e8a))))))) (q (q (q (q (q (q (w 0x242e788fc81e3 0xa9c4784127800e 0xc46885cb106a 0x49c04680f11212) (w 0x1b74585408d800e 0x93468740f181a2 0x50e0038384824f 0x2a4c10c8b3704e9)) (q (w 0x37bc36286d70aea 0x1a41b083670272 0x156447a845b0496 0x1bd406880ed01e6) (w 0x29820bac1e306ee 0x10541f886c505a2 0xddc37a87070e72 0x50c41a8164832b))) (q (q (w 0xa22003c007011a 0x2362046c0090b3e 0x6b20a1c0ed01e6 0x7dc19f8559004a) (w 0x5120d6c11b0636 0x50443081110216 0x40c4594145811a 0x47c4768d0d11da)) (q (w 0x224416388788463 0xcb407988248537 0x105c4f38231142e 0x23b44598d0d0396) (w 0xddc12c4231823e 0x245c6508c2884b3 0xace0468141132e 0x13c44038cf70ab1)))) (q (q (q (w 0xb362bf8be50b92 0x4fc40081ad0ff5 0xa820d6c11b059a 0x4640d642d186fe) (w 0xe2608f81f9035b 0x27543ac85c70fcd 0x941bf82a1022a 0x33645058559125e)) (q (w 0xc6c1c480e70b4a 0x23844cb82b30236 0x51408f81f90282 0x242bf8003011a) (w 0x235c485408d800e 0x226a0a0c89910ee 0x4820a2c1d103d2 0x1404681450362))) (q (q (w 0x279c36981ae8243 0x484437887906e6 0x142ca855d0282 0x842090c08d0012) (w 0x1d1409041418f32 0x2d414c83c28243 0x1f243cb81c5063a 0x2004092833f0682)) (q (w 0x4fc00e8025003e 0xb342ac85130a3a 0x1b9c0708b070002 0x2342e580070012) (w 0x2d649e886c803f 0x1e8c3ae824105a9 0x188c21284210762 0x147428d87f7063a))))) (q (q (q (q (w 0xcfc5ce83410a2a 0x46d685a9024a 0x2c1c278801d004a 0x3842f78559003e) (w 0xc3738121016a 0x172c00380090afe 0x73442a4001811a 0x295400fc84910a6)) (q (w 0x1404680010216 0x2d60ee88988003 0x2e6c39d86f11a1d 0x248c485840b1432) (w 0x49c39d41219132 0x24ec20b8d231432 0x32846e741279166 0x36dc090c121024e))) (q (q (w 0x42d38005011a 0x328442a41278012 0x42c52a885310da 0x2400085a7024e) (w 0x21dc06b890a8003 0xf3446a412791a6 0x3cc411413f90e6 0x105c12c8a1701da)) (q (w 0x21ba120c1b11136 0x49c09f8241018a 0x3164f585cb02c6 0x172c43b8a3d024d) (w 0x78c43c424193d6 0x7e4058425983de 0x33d449940b1823e 0x24a214cca8708f6)))) (q (q (q (w 0xa62159c9f7199a 0x172c23b82b3093e 0xacc23087588533 0x2c42ac8113022e) (w 0x47c0fc85cb0362 0x90409f80c513d6 0x2a22058c2590006 0x6bc22383eb0612)) (q (w 0x21e40a3c405028e 0x168c3f384d30162 0xccc004857f0e26 0x27ac08f81f9000e) (w 0x90409f80c50b8e 0x23400082590006 0x2c40ca81c08163 0xc120813f04b2))) (q (q (w 0x47c04680090b2a 0x78c10140b18002 0xb563a280b0818b 0x12bc25380410599) (w 0x63c058416d82da 0xcf42308198859b 0x134c08b82090ab2 0x22520ccc1f90b8e)) (q (w 0x8261188b33032a 0x23b45cd84150045 0x6545b942318dea 0x13c42ac80d10462) (w 0xb5410485c71b5a 0x15fc2ca8003059a 0x31408f81f90b96 0x2404680010162)))))) (q (q (q (q (q (w 0x279c0688cc08413 0xc2c2a241038206 0x7fc444824d04ea 0x12bc60b8b3900a6) (w 0x1b7427484f1110e 0x14ac2e383f11b5a 0x10546f785751412 0x179443786950a42)) (q (w 0x2ccc5308b9b0bc6 0x1bd43a288910e0e 0x82443b8873144e 0xc37380b1018a) (w 0x172c004857f0b2a 0x408f81f9011a 0x14e467686a48163 0x172c4fb89290bbe))) (q (q (w 0x127c57d420983de 0x10541f886dd0412 0x1c1c37a87350e72 0xc49d88d51216) (w 0x169c00380e70b2a 0x2340f780090162 0x75c03d42098002 0x8c617a884480f7)) (q (w 0x28c50683f5085a 0x171c0cc874d14de 0xd0418e802500f6 0x8241d98a1b19b2) (w 0x2342bf81a503da 0x39c000811f03f2 0x2405885a5000e 0x242c150892280f7)))) (q (q (q (w 0x234c65088d48413 0x51c49d42cd91da 0xfc436e8afa828f 0x2e6c2f184150aea) (w 0x1bd40a387071942 0xc4f582cd0412 0x404683330b2a 0x169c00380e702be)) (q (w 0x51e03d80090162 0x146c3118cb31155 0x178a166cbe50a2a 0xb340cc874d045e) (w 0xfa40c783770206 0xecc66c83190d72 0x2c42d2807b028e 0x1b9c000811f03f2))) (q (q (w 0x1c004857f0b2a 0x3592000c08d0b96 0x1c7c19e407b81b2 0x236c08c816d0aa6) (w 0x178c2f285750a56 0xc6c2e585950006 0x254088821304b2 0x24003800106aa)) (q (w 0xdfc06b40b1811a 0x5020a3c9290207 0x31c450587530776 0x5b42a9845f08c2) (w 0xd5404a8be50a26 0x21fa0a0c5a30afe 0x33240a08147828e 0x172c2ca8003022a))))) (q (q (q (q (w 0x44410982590236 0x23400480070002 0x408c87450162 0x2342e58009035a) (w 0x1c0008355012a 0x1aec2fc8210811b 0x1d8c3a988090f32 0x941d583b9022a)) (q (w 0x169c505833d0ab2 0xc6c04a808d01ce 0x1c00083550236 0x242bf80030dce) (w 0x1b8410e8a988003 0x261148922800f 0x1b7c0c28cd71215 0x2360048cf31592))) (q (q (w 0x232058c36910a9 0x1d0c05880051746 0x242a046c74302ca 0x6aa0a0c2c506f2) (w 0x140a088ef06e6 0x5b4085808c82db 0x2363a787430162 0x27c2004c10b0011)) (q (w 0x814004416d873e 0x5942d0859f0b2a 0x26046859f0162 0x504477837311e1) (w 0x1d3c0028009011b 0x110418484288013 0xf6c2144141880a 0x214c43684050282)))) (q (q (q (w 0x6ac3a18ca313da 0x59619980050006 0x21b442483dd0281 0x22c20ccc85310aa) (w 0x10e085874b0086 0x10a41f98c971121 0x2ebc50a832b0542 0x24cc0128a628357)) (q (w 0x279418c824d1562 0x8240d5889b13e2 0x43c2f785590086 0x1b9c0cc80e10216) (w 0x16842cf8597000a 0x400481650b3a 0x22c45ec88768087 0x24e41b98439087a))) (q (q (w 0x6664f6810b0e96 0x9cc138847515d1 0xf744e984450dba 0xdcc43b89231222) (w 0x298c49941ab975e 0x24a44f4865f08ca 0x4940de883a835b 0x6b425f805300fe)) (q (w 0x11dc0cc81ab1252 0x15642b0845b0112 0x42c08781070bde 0x167402189ed01c2) (w 0x16542cb859f0b42 0x400186e702ca 0x172c2ae8579000a 0x354a004c74f0012)))))))) (q (q (q (q (q (w 0x2352004c0090222 0xc46888d3073e 0x32dc0c289068087 0xb2447841658e96) (w 0x3440b2893b1216 0x1d0c021800313da 0x7840454165823e 0x24220c2c11f013a)) (q (w 0x5942ab419987f2 0x614150819882cb 0x5942cf85a1013a 0x47c00189ed0086) (w 0x7841508cb6813b 0x1cd20b2c74b111e 0x15da0c2c49d0a4a 0x4c409a8049073a))) (q (q (w 0x2a04068887303c2 0x32541b0832d0aae 0x234c46a86f5080a 0xc4f685cb0aba) (w 0x2a040b24049823e 0x27b4024874b1272 0xeda024c11f0006 0x2354476887303c2)) (q (w 0x66608f89ed11a6 0x66408f89ed02c9 0x167c2d0822b0006 0x241a024c09d0092) (w 0x32dc03382c71502 0x19e1bf874b0232 0x1d8c2fc86210d75 0x1240338264813b)))) (q (q (q (w 0x272004c22b0012 0x156419f833d041a 0x91c05380508093 0x54009801680cf) (w 0x1d3c004409d801e 0x242c0f481268013 0x2182053c15f122e 0x7344784127803e)) (q (w 0x5b6192816c82cb 0x49c0b6816511f9 0x2d20b2c15f014e 0x23bc13180b58216) (w 0x6ae48b88531216 0xdc406e839f10a9 0xe7c0b68854835b 0x6ac0d6855682db))) (q (q (w 0x2400181650116 0x21420d6c005011a 0x5b42d3819d833a 0x6b40b281ab0116) (w 0x140048003011a 0x214408c808e8117 0xc002808b0222 0x7bc131408b8012)) (q (w 0x245c48588ef011b 0x336c1cb8aca811f 0x24bc1cf855701a2 0x1e14021808f073e) (w 0xc2406141658006 0x28e44788405088e 0xc3c28043011e 0x28f407a80ea82db))))) (q (q (q (w 0x169c5dd40eb82be 0x23c1cf80eb10f2 0x10c0b681650b2a 0x9a021c0030f0a) (w 0x46444a840b05e2 0x238446a88d103de 0x98a013c0030f0a 0xc445a6408f93aa)) (q (w 0x127c37385550ac2 0x24bc44d81d70566 0x2212047c119011e 0x265c2d381b90cee) (w 0x16542ae89db011a 0x1a40a48822811b 0x33c409882b70032 0x15642d380d110f2))) (q (q (w 0x24cc14283111276 0x7e4373856108f6 0x226c0eb8595023e 0xada00cc49f0232) (w 0xd6c39540eb8292 0x6415941658dbe 0x24bc08c889b03ae 0xc3c2808f011a)) (q (w 0x240458043004e 0xa9c40c40198002 0x10c013801911e2 0x21b200cc0090116) (w 0xb24013c8b30216 0x2b24490832513ce 0x6400287450e9a 0x87)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,477438741481971797),(1,57180443811881),(2,756688307261988949),(3,1031427681043259561),(4,477438741616189525),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(12,3911178165822132060212),(13,623977094391830694062000365641),(15,68008313037402136262180888),(17,9335043388883304947860),(19,1134993977717522519),(22,972885833756647557),(23,604186074244249544311061151885),(25,8412530502476195242009),(27,604186074354943536044875022504),(29,1112492474403037332),(33,30575915395557138343446834413159497780),(36,168799662154476957895193805736968791932934),(38,1139544860908855453),(42,69822587354719134703411324),(43,8449478080004806123673),(45,869295895434666153),(49,1139536614570983478),(51,7305698876043176247431),(57,12080390196),(61,16617074115553979831828115480689942534),(68,2150158273491421285300415744196626),(74,1491011),(76,76472859994754359898742944),(77,6715425574331791884309),(78,981897982155915292),(79,725166955476254736),(80,16912678936),(81,454899300049461268),(83,55617303024233694663983144),(87,232760535889618931535023636501),(88,684615317376630808),(89,68010194641348443163361288),(90,68009198616278991670525977),(91,869283245211238424),(93,11275083816),(96,8043708269823003770934),(97,101167352086697),(98,1013398437112586268),(99,1992383481145001558020),(101,837758051981418645),(102,184665178586120209),(107,869295894494970013),(117,66496823753066854348914835),(120,76473597805951265228267572),(126,98966516727957),(129,869287647553757337),(142,11544035487),(144,8301796009680340172830),(147,51082724121297242558791704),(151,7121289988698641997972),(159,6752265019832028954652),(160,869298094525046953),(161,8264848494286016135264),(162,1013398437381013534),(163,60452526700888430414921756),(167,139103590424749),(171,8043649699386536173714),(172,262471398990104469096309694470),(174,65893578449967793822720146),(176,810731503327289365),(177,725163659088871452),(178,1139548159443640494),(179,76471310414164986329489493),(180,1139536056761712694),(181,1139536056761630750),(183,8043708269822064246824),(184,9335043381186656444564),(186,4563995301283901883873235445653556),(189,247610980067397176060280905734),(194,9224480048821309071494),(198,76167787430468789033402392),(199,12214345782),(200,35667370430758767548620841),(201,1139531664353321141),(202,76472860116350999276552345),(203,468430992873914404),(204,50780529685982522250690588),(206,6641512481854358732852),(207,105565196886068),(212,1135026966690889852),(215,16778797239),(216,869295344739156125),(219,76473782561670766584889553),(220,869283249036984348),(223,810683670678896670),(224,9297717494691404152856),(225,139104731586767),(227,16980435151),(228,14610298723676822274079),(230,1013416031312748701),(233,12953575596),(236,557138911662767018962874212392),(242,869283249304879120),(251,123615875171906914477318165),(252,548888),(253,222108194734179),(254,9334921797191528079513),(256,1040457421158785193),(257,10469515292),(260,55617303078312078591131702),(263,722988418740655753939327975428),(264,10773348923201055662084),(280,648579923354984495),(283,9335065932723051692134),(286,981897982156111924),(287,10847144907794660253702),(288,68008792657251652337991708),(289,106115691421877),(296,869298094524932256),(299,70126220951332925597876358),(300,1013398437112578076),(303,262471398990104467994314973190),(304,12483674284),(305,869295895300350112),(320,16980435119),(321,137455463833772),(322,1139531664151330880),(323,1013398437112971292),(324,15033409632),(325,58336611337101117405700117),(329,1139540462862262429),(331,7084252336429577273369),(332,2509095202268446386645337466185257540448198720),(333,51082871951987997015261212),(336,1139516820946231456),(337,138550545621044),(338,1139516820744904857),(341,968380035106078879),(345,475424591909008455476590477376),(346,1139516820744765464),(352,8301904131263621701780),(353,9335065917328412975257),(354,6826119565517125247061),(356,9334881264245931319444),(357,76473302878739515617616004),(359,1040435979876753580),(360,1139516819939524761),(361,247613700187371261035693522948),(367,1107986675685302447),(368,810716106271916062),(373,1013416031178530973),(375,76471494895158858672709780),(376,11745362079),(377,139100905914525),(379,103915996954781),(380,76171329691790631067287748),(381,137454457200799),(382,106115557138606),(385,5111615402777120409366863932882984),(387,106115355779217),(393,574462213456984020530377130120),(394,105564995911824),(395,123159329702032),(400,9003051565391419875492),(401,12886147096),(408,100067639189659),(410,106115557081245),(411,8301940149613870915732),(412,105015844151461),(420,846777897163456660),(425,8264952076524132671509),(427,139101174472878),(428,76473561142188489173041176),(429,139100905971886),(432,104465954168998),(436,869278299288141848),(440,810733705034899477),(448,12147236892),(450,12080619572),(453,135251608567967),(454,1139514621923090613),(455,11274821672),(456,101167352160428),(457,7121298997548305088657),(458,101167352135852),(459,8301940157860812103828),(463,12953510069),(464,46733807820825),(467,869298094524858513),(468,4563997773838954817330486108733468),(470,7121303501147932459156),(471,9335083949318907093145),(475,1139516820946346144),(479,1139514621721575583),(480,8043748802220925706372),(482,68009493768692173596991636),(485,557128331938315728690770149416),(486,106115154288793),(488,66497598556851994116816926),(500,756661917842055233),(504,9335178535359059845294),(505,106115355779241),(507,1013429776953188487),(513,1572971),(515,981897982156251301),(518,139104597278781),(519,1126035162746249388),(521,477901076598062975933941399685),(527,224307217989731),(529,15906668685),(531,1040433780048076967),(549,80273342496835),(553,108311694327940),(554,109411205955716),(555,116008275722372),(556,124804368744580),(568,112163609419908),(569,125357748953253),(578,12027736550504854511622),(588,40878466961410820634091620507504132230),(589,1035941177416278150),(590,1035945575865442438),(596,3136131157709478371345),(603,9335151500555947638804),(617,15053020595190753755202),(619,112709740839044),(621,137454927274174),(622,113809252466820),(625,120406322233476),(671,8560262140434175893637),(680,119861130453138),(685,414377899526103069),(690,14497276102),(692,569517707998579925213238411432),(710,16913375373),(759,5704802357),(771,1040449724912705683),(777,1062977070777794724),(780,68010194826044964005470365),(792,1071984270166999238),(798,59380540940324),(805,139103590645948),(811,4169292949822187552793),(839,138554371768492),(840,130307430383788),(841,138554371571884),(850,131407076245678),(898,74357498236005667501957255),(918,139104060407996),(920,382838957366747161),(925,1949886),(926,1035927980457377879),(937,1751936540138848260),(938,855771900802211987),(939,1769950938648330244),(940,1787965337157812228),(941,869298094524981415),(943,1823994134176776196),(945,1842008532686258180),(946,75566866777478066511241399),(960,144294679154210597108698960016868626284550),(980,9297884160865784561694),(986,1819512527466643500),(1003,88307766484499091747556802999163037519403029820047364),(1010,56631627399206),(1011,14610298737421724516418),(1012,60480052568102),(1013,1139511872942645421),(1020,76473007717346079250292900),(1031,756685010740740136),(1036,16912908340),(1037,1026940575633997924),(1039,900800198816596040),(1040,80273342496852),(1041,864771401797632064),(1042,1134987379439861884),(1043,80273342496880),(1044,981902380337037398),(1045,819735405523927094),(1047,900803498021822473),(1068,684627416702812184),(1103,711649014467035166),(1111,7933005276386621071508),(1114,8449455565305607004329),(1115,6752269527285920596103),(1117,3726625152843020312601),(1118,1035908187637710950),(1119,9335097462319832539309),(1120,139103657713870),(1121,1040449725517078681),(1122,9335065929974206136480),(1132,1008886589873487968),(1140,6789194545579405934629),(1146,810728206269186100),(1154,3726625148993387438100),(1158,8302007725051778171037),(1167,7933005276386621128857),(1185,3984965149811403989012),(1186,14027448510),(1187,3984965149812410720297),(1191,1134992872366907445),(1192,562985691106394148),(1193,2150098844208105591415719610859524),(1195,8560329705973257527465),(1196,9335178535359596953804),(1198,32989040254996),(1200,8449437547607555735699),(1204,15302459497),(1230,9335151503865019818162),(1244,126456051867702),(1247,118761685926086),(1249,8560329680133324923046),(1250,9224443999131689926814),(1251,1949907),(1252,14497276114),(1253,8302007711854551572616),(1255,139104194715838),(1256,4353927054535982620742),(1257,139104597278908),(1258,869283249036984350),(1259,876609),(1261,139102986444981),(1262,139102986346669),(1263,977365238222061640),(1264,977365238222078024),(1265,137455463833759),(1266,101167352037535),(1267,101167352135839),(1269,833250047998476328),(1270,833201119059836952),(1272,7084378484498277859353),(1273,14430126278),(1277,139104597409980),(1278,118761685852295),(1282,106115691282516),(1283,118761685328007),(1285,30240126828564),(1288,1139548159443738805),(1290,104465954169010),(1291,855785096552456327),(1292,123708011438222),(1293,46733808017437),(1295,8486403092793753395252),(1296,1139548159443640477),(1298,833250047327371304),(1300,1024107),(1303,125354526973976),(1305,69822882570179959277822084),(1307,855785096552505513),(1308,6641553030194527731764),(1309,7895931627206777421888),(1313,116010826260646),(1314,1139534415481462938),(1315,106115154362521),(1317,135254628827351),(1318,8523301086745796616327),(1319,1139548159779184797),(1320,139104060407987),(1321,1126020867819806867),(1322,10201079832),(1323,8560158544446727987336),(1324,968375087236792486),(1325,9334921797191997825177),(1328,16980558062),(1329,160630891546948053997577512417430362701828),(1334,32989040255012),(1336,76473561146694288360972484),(1337,9335097462319832735908),(1338,531458844581601318),(1340,3837377660034230853670),(1342,76473634987712128990462130),(1343,50583239565341),(1344,53332018634781),(1346,76468284715774289694335017),(1347,8412616123095850721344),(1348,16845750444),(1350,55531511914569),(1353,8412616116498780954676),(1354,8412616117598292582454),(1355,100063075033119),(1358,382836208453320729),(1359,71637267518359673010102420),(1360,9003056068993059692581),(1361,35667370430758767011749926),(1365,9298172442373052661832),(1366,7379400237759766667285),(1367,9002839869819446468756),(1368,382835108740366361),(1369,756683907134595081),(1370,9335097462319832473764),(1371,13221142548),(1373,68009493773195773224362132),(1374,4949482415780776796520441406890021),(1375,139104731644094),(1376,819741999438938137),(1377,8523260544995784310824),(1378,382838957232504861),(1379,562996686222671901),(1380,9999974485),(1384,67707741933638032379027604),(1385,7084252354570109820981),(1386,125356406022196),(1390,8560329707622726180999),(1391,125356540239926),(1392,68725181227028),(1394,9335047902374241239068),(1395,72240439020971640621367440),(1396,76472970796818189708927124),(1397,1040451924943102153),(1398,55531042054164),(1401,137453383458999),(1405,8412616123095850680340),(1407,9076694401758298259591),(1408,8781695141208258961583),(1410,7969822193993922060423),(1415,972878685320454277),(1416,6936804533563037032601),(1417,4169432575156343218193),(1419,9261364506677715837076),(1423,869295895434641574),(1424,66497856896837421320347796),(1427,73753035317191151377784965),(1428,1071983718196297894),(1429,1022420481855627428),(1430,1044962122311188646),(1431,1022418282630906004),(1432,1126035159524974767),(1433,16980041887),(1434,1067476821242126496),(1435,73752924623199418436657316),(1436,35667370430758769629257801),(1437,15301681193),(1438,1040432681274720391),(1439,100066162245719),(1441,9076874545743393079471),(1442,1139511873076871343),(1444,1040435979876753589),(1450,463926292795432998),(1451,68725181546525),(1453,1134986279256465449),(1454,79170474745897),(1455,8449478083853298245780),(1456,85772108734599),(1457,8412165692762288783384),(1458,869295894964854944),(1460,68725181423645),(1461,138553766936681),(1463,73753035317191152250495140),(1465,2064449),(1466,13422633001),(1468,1135007172259709015),(1471,1134992875521220628),(1472,9298185943824139460677),(1475,123709488177287),(1477,15435898981),(1479,9002857885867424759941),(1481,3726656680789190877209),(1482,130307430523045),(1485,16980558014),(1487,73751411787513494880100505),(1488,722988418703555085364703068164),(1489,50583239368729),(1491,1013428677307007121),(1493,16980304062),(1494,4501537034271128436773),(1495,106115690315806),(1496,9002880406064719110308),(1499,15033172033),(1500,1139544860908814523),(1502,139102650900639),(1504,9335178535360200810684),(1505,981897982156210240),(1506,70124486763719268796407943),(1507,8560262142083443769477),(1508,14831755284),(1512,98966516703367),(1513,104465887019174),(1516,869298093987979421),(1517,9335020885181033152542),(1526,14698602694),(1536,869298644079050780),(1539,16912228436),(1542,486445941273698372),(1545,1139516820879220900),(1555,3837283095438648746009),(1560,968380035508920501),(1561,794708),(1565,9298285048309339881502),(1567,1139544860976062652),(1573,3837386668332527419400),(1576,9261364504478491115668),(1577,14497276051),(1578,135254360342599),(1579,9076843046386672386214),(1580,3837386691973973729321),(1581,119860593524848),(1582,1556591),(1584,127008090284164),(1586,68725181227033),(1587,70126220762173494038659208),(1589,7969898764533436194951),(1592,1886474563802689492889026859040774),(1594,1013428677307343008),(1596,65289410679069454651039877),(1599,3837377677628094857224),(1600,1108009217821393049),(1603,125355600715816),(1604,8302025735601191641245),(1605,1076488417872240814),(1608,7969822201690503454867),(1612,92366023761960),(1613,106115221610662),(1615,139104731275447),(1616,16980123831),(1617,50583239565337),(1621,454914145604149268),(1624,1126035162276544687),(1625,1040432681274720425),(1626,46733808017433),(1627,2064481),(1629,436895897662758932),(1634,1013430876934512793),(1635,1013430876397641885),(1636,1013430875927609497),(1637,1044962122311262409),(1638,7969898764534040232089),(1640,8301940157860812161177),(1642,100617260679327),(1644,382841706011574301),(1645,1031424932129874068),(1646,1013430876934234269),(1647,328801260268757000),(1649,119860593524820),(1650,137455464136910),(1651,549504032302358581),(1652,1139540463197888669),(1655,8523251547150365376678),(1658,1040457421293019305),(1660,981897982155882520),(1661,1728702),(1663,15435898953),(1664,1013397337668722830),(1667,120411020517574),(1669,123709488152729),(1670,9297992271997732044824),(1671,16040902799),(1673,74356059178275094828277929),(1674,130305551278212),(1675,1108016364646875326),(1676,1031430430090764457),(1677,130618134431408136),(1678,3837377684775725768740),(1679,118210990121095),(1680,563014831184764978),(1681,869295344739205279),(1682,70124745022643199228035236),(1684,1013430876330598560),(1685,1040437629077045417),(1687,9002961468658854166676),(1691,130307430383793),(1692,137454927143102),(1693,34088551882790),(1695,9335178535359664062637),(1696,9335178535359059951789),(1698,1071983720276615337),(1701,247607956756593339174915981316),(1703,1008926177124515936),(1706,118761685704851),(1707,454892702778335252),(1708,869299741644218392),(1709,85765463941141),(1710,8781690621112601616550),(1711,16980492503),(1712,8744747577974843482260),(1713,7969961801733610045575),(1716,1067459227310989472),(1717,65289410719601851297374341),(1718,2028486098790218399601680219283477),(1723,16913006705),(1724,17614096571487847391846150224063021060),(1727,3837251556495415607321),(1729,9297974255951901851702),(1730,69823768090473733498855577),(1731,454910296507981849),(1733,3837251556495415607313),(1734,1108012516356276359),(1737,463904850171043881),(1740,3837283095438514528281),(1742,8302025742745802571921),(1744,7919722546),(1750,2515281263158786803703400460992540),(1751,9335065917328211706009),(1753,139100502753310),(1756,47833118326809),(1768,9334872255941459755036),(1782,16913006716),(1783,12819292332),(1785,100617260728486),(1786,119688268305299409180672066)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1969221 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x741408a631235 0x1cac2ac812506b6 0x16942cd80dd036a 0x248c3838dd10dbe) (w 0x114227859510a6 0x9a00ec6e70ac2 0xc9406189e713ba 0x10c2ca8745003a)) (q (w 0x1400c80090002 0x214408581be804f 0x9e00c80270087 0x248c00e8ba31ba1) (w 0x10c162874510a6 0x640048001004e 0x44452a8018803b 0x1b425e401d803a))) (q (q (w 0x1a4c0a484fd09ae 0x184c2c68d610306 0x3ac45040278cc2 0x14c1cb80b3103e) (w 0x10e098806900ea 0x14c02180b30751 0xcb447a40438262 0x4c450f80751966)) (q (w 0x23bc0ba88b7072e 0x22e0f188d1144a 0x23b2046c5751395 0x23e00188d302ce) (w 0x2cbc059c65d0c29 0x11ec10e891b01d7 0x2de44888a950dbe 0x1b7c5c0414988b6)))) (q (q (q (w 0xc941c88cdb155e 0x114063818b0292 0x2bc07285550ac2 0x47c1cb85570dce) (w 0x23c5648003144a 0x2a341d788e2811f 0x16ac2d881d911b6 0x23b444a81d707a2)) (q (w 0x228454688a8815f 0x2cbc05989a8818f 0x25bc370821d08f6 0xbba059c45b1702) (w 0x3961be81d7077e 0x11ec10e80eb0e79 0x1b7c07288a1018e 0x2bc1be83970166))) (q (q (w 0x15542b080d108b6 0x23c1aa81190aae 0x1d1400186e7176e 0x40048019003a) (w 0x17c450f8560811f 0x86436e86890c2e 0x1b9c2aa845b1526 0x2be484800311a2)) (q (w 0x31e00188d10186 0x23bc0638ac9072d 0x23f400188d1144a 0x1bc4057838a818f) (w 0x3441788337143e 0x225c2ab856103ae 0x234447e80c70232 0x1d1400186e7011e))))) (q (q (q (q (w 0x40048019003a 0x234c0c988ec811f 0x92c41240af8006 0x360c00d896e818f) (w 0x6e08f8923031a 0x158423c814902b1 0x24440728899022e 0xe5c00d82c91ba2)) (q (w 0x2bc08f81f90dce 0x1d140478bb70b2a 0x289400080090032 0x360a00dc003003a) (w 0x1582063c923018e 0x9d416d805108ee 0xd6c4158069048e 0x1b7c4e9838d068e))) (q (q (w 0x6c07780f7018e 0xc3738a25015e 0x743a2808f0b2a 0x47200dc0010032) (w 0x23b444a89dd03ae 0x11e412f8042815f 0xe5c05983030ab2 0x2bc1be811f03f2)) (q (w 0x2de40eb80030b2a 0x1e0455589ca8087 0x2094278859b00d2 0x3bc07b85591122) (w 0x2de402180d101ea 0x2bc1be811f03f2 0x562021c0030b2a 0x16942cd84790f02)))) (q (q (q (w 0x39443788a10167 0xdf408f81f9072e 0x19a063c707149e 0x209c59f835b00d2) (w 0x31c07780f70e9a 0x2bc02186df13a6 0x45408d856108ee 0x2edc00d83550232)) (q (w 0x743a280030dce 0x165400080090032 0x1a944e2401b811e 0x12fc25d865f0a72) (w 0x15d4068855908b6 0x2cc47b8081072e 0x158423b808b10ea 0x47c0fc841d0dce))) (q (q (w 0x23bc061828f051a 0x44c0018a2511a2 0x23bc1708b33022e 0x6c47e89090e0e) (w 0x6400e8745011e 0xfc2021c0010012 0x21d439c802301e2 0x23dc50f80b30de2)) (q (w 0x178c17885610aea 0x45408d889703ae 0x242438380430232 0x23c2ca801b11fa) (w 0x7408f81f90e8a 0x2400086e70032 0x1d646fa87a88033 0xe9401289d3087e)))))) (q (q (q (q (q (w 0x263c19e833f08fe 0x93418483190d8a 0xdcc69180c313ce 0xc4708949125e) (w 0x105c2ac8ca30b2a 0x94169401b914e 0xcfc024847b003b 0x279c1268319131e)) (q (w 0x15644a486e713ca 0x263418c80488087 0x2524137866117a6 0x4940dd884280cf) (w 0x19c25f805300fe 0x2632033c55908b6 0x11ec22f898f19ea 0x1d14021806712ce))) (q (q (w 0x229c23b84170036 0x43c08385590ac2 0x328c08889170216 0x15742bc886106a6) (w 0x6419980010dce 0x6e004800311c2 0x6e4442814315a1 0xf6c220404386fe)) (q (w 0xc240218b69132e 0x157420280c3142e 0xc470892f06fe 0x1aec2fc87d68087) (w 0x158401287190b32 0xcf45b485570ab2 0x265c06880679416 0x4644ea82a115a2)))) (q (q (q (w 0xdfc02189170636 0x2524373855d125e 0x72021c00311c2 0x15642ab833f0092) (w 0x6c5db804280ff 0x6e00080190012 0x10e1d8820b0675 0x7e07080e7003d)) (q (w 0x2eb2045c0a710ed 0x23e19e833f0e32 0x42c4f88baf1429 0x23c01287d6814f) (w 0x113c373833d067e 0x22e053808a811f 0x21dc44c8baf0c31 0x343c39d40af9216))) (q (q (w 0x105c66a81a31586 0xdcc43c889b028a 0xdcc48840af815e 0xc6404580af1252) (w 0x42c0838089011e 0xc5b48599024e 0x155c2ca844f0012 0x6c002801f0ab2)) (q (w 0x42c090408b8032 0x822057c127011f 0x2d6429890b016a 0x29c059831900fd) (w 0x11422786e7020e 0xf6c0a040a78aae 0x30c053885510da 0x27b200fc01f016a))))) (q (q (q (q (w 0x22c057801f011e 0x6c00280090006 0x437385610032 0x52c1f98444803f) (w 0x2cc2ab408b866a 0x21241b88b6900fe 0x15840d082f10116 0x45442580b71ab2)) (q (w 0x46c04a88550232 0x7c1aa81110636 0xccc00480010dce 0x2952002c0050032) (w 0x7e00c800501c2 0x1241d2864b10c5 0x155c2ca85ef067a 0x2954002407f90da))) (q (q (w 0x2e0467a89a88117 0x146dc808a811f 0x29e2da81708117 0x7c19e83b500fd) (w 0x22c088831b022a 0x1b9c0028561008a 0x24a2002c0190002 0x222200fc87f0362)) (q (w 0x2d8c67a8933079a 0x11f43ac8df5151a 0x7e423b847b08f2 0x2aec00f8561023e) (w 0x1b9c4f58241027e 0x36406880010006 0x64073825901d2 0x4a00fc01b000a)))) (q (q (q (w 0xab405481890b66 0x5342228261060e 0x1cec29483350296 0x102c50c82f10342) (w 0x1fe46a889510e6 0x3482045c259028d 0x155454680891ada 0xcdc04584791bea)) (q (w 0x1d6408c856100fe 0x1b9c00f831b0236 0x47c0fc80010006 0x96407480d901a2) (w 0x6c002801901ce 0xedc5728194803f 0x6644f582410382 0x8a054c259023e))) (q (q (w 0x24cc57280238502 0xa6c12c81031276 0x158419b808b08f6 0x7c054811900fe) (w 0x1b9c06880e704b2 0x6400480010006 0x158200fc0050036 0x6c437385590532)) (q (w 0x964120813f13d6 0x1014184844680ff 0x22c03f88788117 0x964120813f0186) (w 0x45b4800313d6 0x7c002801b0032 0x1fc18d806680ff 0x6400480010dce))))))) (q (q (q (q (q (q (w 0x7c002811f03f2 0x23b40f783b680cf 0x1fe4f588d511a6 0x197c29c86a514c1) (w 0x17fa057c4bf0976 0x2ce2f687e90d4e 0xa3437a8ab7015d 0x2be2ba80810186)) (q (w 0x614561865f0625 0x2041cb8bd1015e 0x7b400189eb0aba 0x1c1c0f7890b0dea) (w 0x165436e8d3e815f 0x2bc05ac55715f6 0x242c49d87070186 0xc03f89eb03de))) (q (q (w 0x1c1c24f80b4815f 0x30c045893b0566 0x57c03f80af0412 0x1fe00189eb0152) (w 0x9414e80491a95 0x282c19e85570ab2 0x1fc18d811b022a 0xc373801f00ce)) (q (w 0x6c00c83330012 0x7e002811f03f2 0x274c31a824905e5 0x16d436e865d0be2) (w 0x358414940678de2 0x32cc444407f8b6a 0x21fc00b847b065a 0x4c403a8b7300fe)))) (q (q (q (w 0x63c1bb88b70186 0xc1c780c5066e 0x21ca00bc0e701a2 0x1fe4768895014e) (w 0x22e2da81711141 0x2ba2011c5b50045 0xfbc53a40a985e6 0x2a2057c23f0f6a)) (q (w 0x22a402180af057e 0xc6c05388ab00ce 0x2dcc045847b0b6a 0x1d5c3d2875f08ee) (w 0x47c0fc804501d2 0x1d1403f833701b2 0x4640b180d10006 0x6c3738561002e))) (q (q (w 0x640738001003e 0x39c10180050012 0x8c200bc019003e 0x1ed40e4842d0e9a) (w 0x1d7c3ac82d30146 0xd046388089004a 0xecc2cd831f063a 0x6940f680c519b2)) (q (w 0x155c022811f03f2 0x4c0b740438ab2 0x28e1f4801e80ff 0x47c6868cd112dd) (w 0x2a600980c0814f 0x29c66481951221 0x248a053c5570b2a 0xe94325408f811e))))) (q (q (q (q (w 0x16540fc8c7102d6 0x2a54033891a815f 0xfc436e899880cf 0xddc1b28b451966) (w 0x21da05ac7070dea 0x1aec18c80b500ce 0x2bc089875f03f6 0x11846d68581011e)) (q (w 0x127c23d847908be 0x11dc08f81f9014e 0x155c2788595008a 0x32cc4b540678ab2) (w 0x1f9c488847f06ee 0x22401287591992 0x166c18c831f0682 0x28c0338cd90766))) (q (q (w 0x11408f81f90086 0x437385610e8a 0x1654004801b000a 0x5c2ac855709e2) (w 0x352a004c019003e 0xcf402480250762 0x2418d81151416 0x1d1400b85570ab2)) (q (w 0x7e400f8561008a 0x1b9c00c8005023e 0x982000c0010006 0xc94659400587f6) (w 0xbcc59082608013 0x32cc36b8956802f 0x197c4ab40198cbe 0x934677401b917a)))) (q (q (q (w 0xf5c58b8a10803f 0xfcc13f40438dbe 0x12610e8d190cc2 0x9d2002c4010009) (w 0x35e2033c24700d2 0x37c3b1408988c2 0x6c40f408f81a6 0x204046401b88b2)) (q (w 0x665198018811b 0x268a051c29d0421 0x19b4116824d0c4a 0x16c20140a78cde) (w 0xb1400188e7123a 0x16e0008903123a 0x2057ca290001 0x44443340b593ae))) (q (q (w 0x26bc05a8935054a 0x240c00188e7015e 0x368202dc05b0002 0x29c58f40af8636) (w 0x1b4c057891d126a 0x239c05a8935035e 0x16c057891d0006 0x24d2053c0010dce)) (q (w 0x24740538373016a 0x4473805b015e 0xe2000c6e70006 0x37442540038b1a) (w 0x86455a403990de 0x29e27e85e480b7 0x982057c3e31621 0x16c434840b5956a)))))) (q (q (q (q (q (w 0x22d459580b4816f 0x9ec13f82d706b6 0x2d610e80810cc2 0x1d603a80691049) (w 0xd22060cd150c21 0x3452062c0f505ee 0xd630a8611006a 0xd24193821504c1)) (q (w 0x16cc00a40c7869a 0xb9c17940d98b5a 0x2d7c595803481cb 0x3a638d85fe806b) (w 0x3ae2d585b10479 0x3440b082870795 0x87c236861281e3 0x2dbc13c41038cc2))) (q (q (w 0xc08141078432 0x1852001c21f08da 0x1562081c6bd0d92 0xdcc64d41138bf2) (w 0x35e0f480d6822f 0x1122090c33504a1 0x482093c1e1066a 0xc14223412183c2)) (q (w 0x4860f081210812 0xcfc16980250ab1 0x4fe3308adc804b 0xc6c0a1c1150049) (w 0x51e32f8c66828b 0x1bc43508419157d 0x16d417989d28293 0x56634489fa8297)))) (q (q (q (w 0x762ac801d0681 0xdc20a0c3730281 0xfc20afc3530296 0x2e6c1ac82810b56) (w 0x81c30041678e0e 0x53c0e9416d8bda 0x2220b8c73902df 0x5641c54089889a)) (q (w 0x5665cd841906b6 0x27ec22182af03a5 0x5d61ee81e114b6 0x22520c2c2e30d49) (w 0xac4113418d83ba 0x183c1658614831f 0x74c5cd41938dba 0x19244318195829e))) (q (q (w 0x443286f110d6 0x68659d8c868333 0x223a0d1cb7511b5 0x9f20d5c8730caa) (w 0x1bc40ca41ad87e6 0x273a0ddc1a10363 0x2a0444741bd8d42 0x19245408886837f)) (q (w 0x19244c641bf837e 0x7bc0df81c1932a 0x6c41bf81210542 0x7263508632837f) (w 0x269a0dfc1bf0375 0x2a044c741d78caa 0x484150888903de 0x6fc0eb88e506fe))))) (q (q (q (q (w 0x21aa0ccc0010332 0x23420dfc84f0caa 0x23920ecc9070caa 0x6ee0dd81d783ae) (w 0x7b615281b115a9 0x240405a8b8b1331 0x6ec0f6837f12d6 0x438981990162)) (q (w 0x33fc0d889688163 0x2c600080b1093e 0x666236821f0641 0xdfc04084270359) (w 0x7ee16e86a483db 0x7f438381af167d 0x190c43588eb06fe 0x2c605880010c8e))) (q (q (w 0x6f20fec31b1589 0x6f61ab83db03a6 0x9740eb81b1133d 0x432386550c9e) (w 0x3c009881e8407 0x4444904205802a 0x1cc2103c8eb0282 0x2b7a051ca9d0146)) (q (w 0x4440a089b90362 0x410386430376 0x17ec2ac41418406 0x50405841b19416) (w 0xdcc0028a368283 0x24043218906840f 0x439881bd0413 0x23aa105c3a507ae)))) (q (q (q (w 0x26e20ddc1bb0c86 0x82c0dd8207037a 0xf6c101800106ae 0x2662058c0b10282) (w 0xd20a0c99f0c86 0x24e201ac379043a 0x6c400041bb8caa 0x16ac2d88bc28363)) (q (w 0x81e32989388407 0x1bc413084270391 0x82e2348a708393 0xcbc36d854f1786) (w 0x208c02d8ccb0392 0x4fc37885f10332 0x190c49889330dba 0x24a438389390c92))) (q (q (w 0x18e40dd88d5040e 0x1842058c0b10002 0x1cba01bc0370552 0x1c9a09fc7090b5e) (w 0xf9a0ccc6870b6e 0x1c1c4e98d410732 0x6de0db87268377 0xbcc130868d0e59)) (q (w 0x8363508b00840f 0xe8c067858f0aa1 0x2baa067c32b0eca 0xdbc00442118ade) (w 0x84e1bb8bc48013 0x2ce20ccc6dd0331 0x1bd4207421f8dd6 0x8a637b8c56844f)))))))) (q (q (q (q (q (q (q (w 0x6420bdc44f02f5 0xde402441918dda 0x8ae1bc82628093 0x2d204cc3790131) (w 0xdfc09040b586fa 0xe03c80028243 0xd20f6c65f03d9 0x190453c40358dc2)) (q (w 0x1560ee8054845f 0x59a0b6c64102d9 0xc01341678de2 0x87e31f821e804f) (w 0x104a020c04102f5 0x15c46c2417b83d6 0x2ce32480b28463 0x49211ec45f1509))) (q (q (w 0x34dc224423f80ba 0x140439342418e52 0x1b1c369836a848f 0x9665e089fa8497) (w 0x85436b83270391 0x1b7c1f180af173e 0x9843508226815f 0x33e6f785f1019e)) (q (w 0x23da113caad10b5 0x222212fc87f01ce 0x31a131c90101ce 0xa440e4426586b6) (w 0x190c32388ea84df 0x8341ad80ce84e3 0x17c445f86df0e0e 0x18e40d0827103ae)))) (q (q (q (w 0x238432a899484e7 0x22c432a889484ff 0x2dd464c81a28503 0x12c427c84708347) (w 0x183c09f8406850f 0xbcc0678689156a 0x83438385f10dba 0x316c2d58062819f)) (q (w 0x16ac0dd8b9a80c7 0x9fc031865500fe 0x332c06781ab1502 0x82c058841d0aba) (w 0x1b7431c81a30be2 0x75c37c83550342 0x33e00081d904e2 0xecc2ac8aa10681))) (q (q (w 0x4fe000863901ce 0x24820ddc74f0161 0xa02105c8d30caa 0x52a0acc1590232) (w 0x4640d582810292 0x17c436e80b1027e 0x413881d70342 0x33c10581bb04fe)) (q (w 0x82a067c00103b2 0x157413986f102b2 0x68436e827103ae 0x30a067c0cf0002) (w 0x1b7c13240c386ee 0xd6c5dc82608293 0x2e2c0a041598dbe 0x192408588b08283))))) (q (q (q (q (w 0x42c0b541bb8002 0x28bc1aa8b330376 0x44456f416b8002 0x5ae0008a2f02d6) (w 0x37bc19f831919dd 0x9f415481ff15aa 0x25a4040863918ce 0x5ac1bb8141049a)) (q (w 0x33c00480cf0002 0x5120ddc0010282 0x46c0a141458236 0x2b5418d849f0362) (w 0x5ac08f81f912d2 0x50e00081bb15be 0x6c64438649111d 0x18e405785570b42))) (q (q (w 0x5ac0a1837d0282 0x22c2057c001019e 0x46404688a90c92 0x2bc0e0808d92d2) (w 0x6ec56f814306fa 0x2be067800102d6 0x50e36b832b0391 0x6ee1268def19de)) (q (w 0xddc13d827d0552 0x2040a08639049a 0x7020fcc00112d2 0x405881c18e9e) (w 0x4640b1833684cb 0x2b7c13282738b96 0x33c56a80e703f2 0x3440b5800112d2)))) (q (q (q (w 0x70400041f9815e 0x35746778adf011a 0x9ec13e833905ba 0xdf40a482910492) (w 0x20405780d103f2 0x2c44b4814102d6 0x23606780010c72 0x2be3a6874f1329)) (q (w 0x16c00086390375 0x23400086390be2 0x2c20a4c0cf06ee 0x7fc25b416b815e) (w 0x155c22d85950642 0x23406786dd0ab2 0x6ec07081668377 0x2340a4816b0dba))) (q (q (w 0xd543898149033a 0x59e0858db28293 0x130c29c853d00c5 0x59c43585750102) (w 0x234067863912da 0x116c67f835502d6 0x18e00081490ab2 0x190c0858b331155)) (q (w 0x78c5e841678002 0x14e424e839719a2 0x15d404084c3097e 0x25ac0b3886506ee) (w 0x156422d80630c86 0x5ac06786390aba 0x18e000814919fe 0x98c43281e30789)))))) (q (q (q (q (q (w 0x39c078864312d6 0x82403180d101c2 0x974000814919fe 0x5a031c16b019e) (w 0x22c42da81e304de 0x5ac54b888f02c2 0x431c80cf00b6 0x17c436e8063027e)) (q (w 0x6ec06880b1011a 0x3c6137815e802f 0x21dc0e482910295 0x58c045825e8293) (w 0x3c40a4811904e6 0x6ec06880170ca6 0x5ac2e586dd027e 0x17c402d80b100c6))) (q (q (w 0x431c808d019e 0xa441c58896802f 0x23bc37881c90232 0x18e42f8805b002e) (w 0x18c04680cf0002 0x25ac1398864802f 0x16d42ba8cdc8117 0x223c0b0896d1162)) (q (w 0x344070808b0c86 0xc6c66c8119028a 0x5c67f82091372 0x2342f980cf0002) (w 0x2c4031809502d6 0x9146928362802f 0x184c081872502b2 0xf841b78325043a)))) (q (q (q (w 0x2044b64007800e 0x2adc003406390d6 0x5c04680cf0c72 0x190c4b540078002) (w 0xdf4435408b92da 0x7241d083cf116a 0x17c4100805b08b6 0x23406780010c72)) (q (w 0x2c43a680170702 0x4fe08889b881e3 0x2d443580dd000e 0xe040788cff12da) (w 0x33c04680170e9a 0x2562003c0010162 0x6f44e940178e12 0x2c63278942811b))) (q (q (w 0x2d62d585b119c5 0x33e12686f90931 0x3c61d583b90f69 0x5266f7832b06d5) (w 0x1420a5c1111581 0x57e24a86370a52 0x1d7a0b1c005059d 0x35607880d501c6)) (q (w 0x38e1bc82150695 0x3c6383841907e1 0x8ba0b3c05d1071 0x5ae11a816d0d5a) (w 0x1cea0b6c23516a9 0x36c4ae419d8812 0x676351819c8377 0xd2a045ccff0115))))) (q (q (q (q (w 0xde4508821d0da6 0x14e42ef41c187ae 0x8be352873a83f3 0x61a122c65d0391) (w 0x1a54530415d82ba 0x1c6194187843e 0x228a12fc00712e6 0x25dc37889e30232)) (q (w 0x1c1c003816d04c7 0x996650891282db 0x25f43a6892b02da 0x1c4ba896311ba) (w 0x274c05b89fa82db 0x9e413d84370612 0x12b431e805303fe 0x2d5435486a7045a))) (q (q (w 0x19340c386bd043e 0x25d44be874d1256 0x186c331847b000e 0x1c12f896302da) (w 0x1c1c3a6892b04c6 0x24ac132800712fa 0x2de003897d0e9a 0x7bc08c811d1145)) (q (w 0x53c132811110ba 0x2de003825f016e 0x24ac0a7c74d12f9 0x2de00380b702db) (w 0x33120c3c37f0585 0x2d42e5849f13be 0x98e088885c843f 0x277c0f78c75043d)))) (q (q (q (w 0x2dc13185cb093e 0x1c132800704be 0x1a4205bc00702da 0x194c488421f9ad2) (w 0x190c435425f9242 0x190c447426390ca 0x194c447426f9112 0x63446a427390fe)) (q (w 0x3c60788cfa831b 0xb8c31785250d49 0x1cec368824b0ada 0x158a13cc6f50e72) (w 0x1bec57986d10ade 0x2a3432880e884f7 0x1b2417c40e988be 0x1d344c4427f8d7a))) (q (q (w 0x40c11284e28503 0x159425884b31496 0xa044964103970e 0x2dc0db81030523) (w 0x54c1f381510bbe 0xae42f181dd03a2 0x1c242d5872b0e4e 0x76c26c84df0a8a)) (q (w 0x40e2d585df0bc6 0x1c2408180f10b25 0x159c14841038b56 0x2dc08186bd0d86) (w 0x40e2d585e303ba 0x256435e8a4b0501 0x76e384800709b2 0x1cac0bc8a450501))))))) (q (q (q (q (q (q (w 0x1c38481db0dba 0x10742ef854303e6 0x76e08185ab0bc6 0x32c1f38343026d) (w 0x6dc6a0839b0c2a 0x12c425984b50e56 0x159c2b286bd0d92 0x1c2426c854b148a)) (q (w 0x178c0f185df0206 0x76c14080cb8b56 0x28ea0dbc007083a 0x178c2e58cc50196) (w 0x42448a40cb8b56 0x1c2445281af03b7 0x1c081892d10be 0x7cc10888c083e7))) (q (q (w 0x1c26f81b70196 0x1594008849a8197 0x159a0dbc39b02aa 0x6de0db872b0d7a) (w 0x1a420f9c0070521 0x1bdc52542818dba 0x7cc2a58a45036e 0x32c2a281f103ce)) (q (w 0x177c38484d909be 0x32e08185ab0bc6 0x25c20dbc0b712e1 0x7ce451885d0216) (w 0x25744b88d551225 0x217447c80db0216 0x5540b68a11198a 0x164c1cd81791102)))) (q (q (q (w 0x32c08188a30bc6 0x1c242d5872b074a 0x40c2a581b68207 0x292c0db41038196) (w 0x32e06581030d7a 0x137c2a2856f036d 0x12b2081c0cb09b2 0x7a40b6410b98aa)) (q (w 0x40e2d581030bca 0x8e0be80231181 0x2c01480ad0171 0xa3415782bb01fe) (w 0x1cb436e869115d2 0x367452280230e56 0x136426f810303ce 0x1c242d58a2114a6))) (q (q (w 0x164c36180f08047 0x1c242d58023029a 0x3c61b98a368047 0x278c48981091145) (w 0x40e39586bd15e6 0x254c1a0829f02e5 0x36c092803d00b2 0x40c1d28357057e)) (q (w 0x53c4958a1111f2 0xf64a0897912c6 0x24ac02cc6f313c5 0xf40d381b51146) (w 0x291409e885d1102 0x1c2401181b70ade 0x6da011c0cb0b56 0x8e06580230ae2))))) (q (q (q (q (w 0x1cb200ec31f0039 0x1c47d403d87b6 0x1c410410391f2 0x5362438562827b) (w 0x260a0a7c45f1819 0x15bc0a641739726 0x35545e38456829b 0x14e4243814d13fa)) (q (w 0x236a0a6c6fb0ade 0x5e60928ab3105e 0x338a0bec56f18e9 0x357a0dac829000e) (w 0x148435242938a42 0x179c5d58d5f0812 0x158a14cc57103de 0x54007845508ae))) (q (q (w 0x16ac2d885710026 0xa640e382990dee 0xa662b881ef0bc6 0xa6e2b881ef0bcd) (w 0xa7634f84910c61 0x25fa0ddc3bd0375 0x25ca14fc747016e 0xbf406342a1800e)) (q (w 0x441042a586f2 0x149c2948d16854f 0x194c15342ad8de6 0xade07089048567) (w 0x18e432186351179 0x206a15cc45508b2 0xaee31c864905f2 0x192415d86e11035)))) (q (q (q (w 0x115c22a89f2857f 0x20a432a82a68587 0x138c26b84dd0586 0x16e41368026858b) (w 0x3442ba81cb15a2 0x4640128cf9113e 0x46c04e81150222 0x6c415831b158e)) (q (w 0x9fc00086430572 0x1154229844b1036 0x2084162880f040a 0xb0c0da88251052) (w 0x9626e84d709c6 0x116400086e30575 0x6d4410882908a6 0x137426b84e30586))) (q (q (w 0x9619980250be6 0x20a401286390001 0x135c26e84e30586 0x44442c40259042) (w 0x12fc00d80811056 0x114c00086390c86 0x814161882908aa 0x203c26b84dd09c6)) (q (w 0x6e0128821058a 0x116409e82bf054d 0x138c161882908a6 0x6c47a84d709ba) (w 0x961548b368037 0xb0c41482b30035 0x6e27184dd09ae 0x9e1a689c3018d)))))) (q (q (q (q (q (w 0x7a04ec5250ac9 0xdcc12681ad0656 0xf04243800e803f 0x45617480ac818f) (w 0x303209ecae70e6d 0x7ec22041cb8c76 0x2d9409341fb8e6e 0x14a408a420583c2)) (q (w 0x23dc3298906822b 0x23ec00088f884db 0x40e149810284ff 0x3ac039c07311f9) (w 0x26fa075c8190206 0x40e290851f138e 0x5c20cac6f30329 0x3ac2f141718de6))) (q (q (w 0x1c3467240eb8bce 0xfc41738a608527 0x16a153c7070e72 0x11c202dc5f10cba) (w 0x1432018c0310a0a 0x1ccc36d402f805e 0x6c41342b386d6 0xae60308cde8037)) (q (w 0xaee37c84970e09 0x25ba15fc54b14f9 0x11bc30b42c38e82 0x2592162c6e1044a) (w 0x446f885f1afe 0x446f892d05fe 0xb1e32e865b0c72 0x1417e82231761)))) (q (q (q (w 0x2dcc49c42c98dc2 0x1a841f842cb9aee 0x71c6af82031756 0x1c1c3a6874b125e) (w 0x71c11b82a68407 0x186c1018939015e 0x88c0b142cd8522 0x2dc166836d1826)) (q (w 0xb220b1c6e10df2 0xdb437c8b4905be 0xb340b182ca859b 0x2174003885e82c7) (w 0x14040c787f8859b 0x1c1c36e82a70e52 0xdac6f7805b0d0e 0x9540b185f10df2))) (q (q (w 0x185c28083f0859f 0x37bc02d8729031e 0x1b740b185f1082a 0x2afa169c6870e0e) (w 0x1b742f886110c56 0xac412242d58d0e 0xb4c16a89fb031e 0x1b740b185f10df2)) (q (w 0x91c30b42458d0e 0x91467a89fb031e 0x58c2f882cf0656 0x4c34387070dba) (w 0x253c569893a848b 0x67c48442478676 0xd8418c8405048e 0x4b612a812d167a))))) (q (q (q (q (w 0x1b641ba89f30af5 0x67e202836b06c2 0x26244c587491259 0x9140cf82ca848f) (w 0x17c437c86350cb6 0x262a0cfc01b04aa 0x52413042b18e82 0xc8410682190293)) (q (w 0x15ea169c6f90cba 0x223a16ac497091e 0xb5e4be89b316d2 0xb5600d82d5033d) (w 0x7fc2f281e30259 0x183c30882870a02 0xd843628def0d16 0x123c2bb816315fe))) (q (q (w 0x1be42f88255092e 0x91c000816c825b 0x4c096837502db 0xb540d18497048a) (w 0x4b600d819f091e 0x5b2123c24b0e6d 0x91c20282878346 0x95437c812d0c56)) (q (w 0x67c2478497048a 0x864109412d8036 0x4b4061c65d0186 0xa1a096c01b05aa) (w 0x6c061848f092e 0x64c280872e833f 0x63c0cf86dd0e0e 0x291c06181630be2)))) (q (q (q (w 0x6c009868b04aa 0x64c539816c8327 0x30c0d184970026 0x6c12a8a47091e) (w 0x1be410681490be2 0x91a0a4c01b04aa 0x6c12a86f91bde 0x91a0c9c1490c56)) (q (w 0x52431582550df2 0xc5415e419f8036 0x4dc08081df02fe 0x5fe00d804b0272) (w 0x5fc1af899d02d9 0x183430585050aa2 0x68c24b81630be2 0x954523848f0186))) (q (q (w 0xa1a0bfc68b0036 0x123c0618497059e 0x83600d8255148e 0x78c0c08317005d) (w 0x4e409b810103be 0x5fc10686c506be 0x5240c9868b033e 0x4c0b185f10186)) (q (w 0x6c025848f025a 0x25c416389888187 0x183c30b80b703fe 0x1b146f7868b050e) (w 0x17c437c8aff06c2 0xe1c247849704aa 0x58c1c3410182c6 0x68c528816c825b))))))))) (q (q (q (q (q (q (q (q (w 0x140c280812d15fe 0x125c00986f90202 0x406061801b091e 0x142c28284ff005d) (w 0x18ac26d402f8a12 0xac201bc5f1006e 0x4b60f982d70002 0xb5c0c587410f51)) (q (w 0x11140ae8cb7025a 0x136c3158611031e 0xcac20e80ff0be2 0x125c24781a304fe) (w 0x2340b1824b006e 0x954202836b0d8a 0x1b14017801b0df2 0x98434585f102c6))) (q (q (w 0xdac195824b1962 0x6c37c8255080a 0x183c3158736805f 0x1a2c01785f10a02) (w 0x1b141958cb104c2 0x404202824b06d6 0x6c00982550df2 0x8640e4402f8186)) (q (w 0xacc281832b0c22 0x19742f886f905a6 0xdc45bf40379a8a 0x1b7416540c392fa) (w 0xbc08b8551006e 0x6c0098255092e 0xde0f88ba6805f 0xf206dc0db1a35)))) (q (q (q (w 0x1c3c0e4403d8d1a 0xdcc68941018d9e 0x1014695822e825b 0xa9a096c6fb025a) (w 0x75a0a4c5b50dba 0x1004078415d84e2 0x5b6147817a81e3 0x7e2071c3d301c5)) (q (w 0x1004164417b8ade 0x6062db820682ff 0x31fa0c5c6df0381 0x47c0bc418f8c9a) (w 0xf4c213826282f3 0x93408b41939a32 0xdfc09c411784be 0x67e0f785750102))) (q (q (w 0x7060f785750271 0x75e47686551365 0x4d40768b690355 0x1dc035801b03ae) (w 0x7640f785750382 0x4d60008007033e 0x36409984b50bd1 0x1224247801b01da)) (q (w 0x6ac0ae81ef0aea 0x76400381d716d2 0x95a06cc19f0002 0x3b62f886390022) (w 0x706000815d0342 0x13041fb85ad1989 0x3640e0801b00d6 0x2da40d585750c72))))) (q (q (q (q (w 0x1c0eb813506ea 0x1ae0cf800103b2 0x1ac03b80f30265 0x7640eb8b690356) (w 0x15d40008007033e 0x324400d406b83de 0x40ae8575091e 0x5740b180ec80ef)) (q (w 0x2cb206cc0010342 0x1dc06c801b160a 0x18e40d0815d0be2 0x35ac66685750002) (w 0x15d40f7806b06f6 0x1ac06b80fa80d7 0xec360863480ef 0x6b41e38077004e))) (q (q (w 0x504247824f149a 0x18e400d806d0092 0x6c2013c3790002 0x28bc5b582eb18ca) (w 0x4fa036c001000e 0x9dc07881930492 0x38c1a583f304c2 0x1b4370821d1a32)) (q (w 0x431c80270652 0x1b2013c37900d6 0x1ac01380790092 0x1ac06b80fc804f) (w 0x17cc0a2406d804e 0x4517885113da 0x3f4644814a80ef 0x3442ab859500d6)))) (q (q (q (w 0x1b41b9809500ee 0x1ac12e802701a2 0x241a036c49f083a 0x1d0438f892112ba) (w 0x1dc088892280ef 0x1dc43680070aae 0x9c0358557000e 0x212c37e82fa80ef)) (q (w 0x7dc20f811919ce 0x1924373826310a2 0x44400081610c86 0x21b4070890881af) (w 0x1dc06b809a81b3 0x1de013806b012a 0x9bc3218b691351 0x410481cd0186))) (q (q (w 0xdcc00c409b800e 0x1ac01380770136 0x7c10b80048033 0x1e40018141028e) (w 0x1c03b83730032 0xe03680010c72 0x1ac0df81110415 0x72002c0010006)) (q (w 0x155c38f833d021e 0x75c24f874112b6 0x76407085f3000e 0x5740d0800502c6) (w 0x1ac0008003037e 0x155a001c0070596 0x1639880e10e3e 0x16542d98a7f04e5)))))) (q (q (q (q (q (w 0x25a4045820104da 0x2c01740198346 0x17c467a80cf0022 0x25ba00ec4d909aa) (w 0x9cc16b8b690ca6 0x25bc32989b2803f 0x25441418938804f 0x183c0ff82190d7e)) (q (w 0x1d1449c402f8c26 0xbc34581010506 0xc6c01386f10be2 0x9b431c801d04be) (w 0x68c4b4808b0402 0x157400080070006 0x78c00c80a6805f 0xbc329811110b6))) (q (q (w 0x18e400e825f003e 0x25a4045820104da 0x400380030346 0x48449440198aba) (w 0x6430981ff12a2 0xbc329811110b6 0x804136831b003e 0x7412f8007004e)) (q (w 0x18e40d189690116 0x6600080030aba 0x1c013874112d9 0x1ea00fc0010006) (w 0xa541ef826d0636 0x6241d2839b0392 0x2dd40d186390306 0x22c4b485f10be6)))) (q (q (q (w 0xbe068825f012a 0x46c01781d1167d 0x194c001825f0ab2 0x9ca00fc001003e) (w 0xc4280801f16ae 0x1c013801908b6 0x68c4b4808b003a 0x157400086390006)) (q (w 0x228432988b08033 0x1c344f18b3e803b 0x1d04165808b0de2 0x40038003004e) (w 0x46400e401f86aa 0x316c34f873b0816 0xb2c00c808b003e 0x400380270e82))) (q (q (w 0x1c16581170006 0xc000808b0346 0x76007801a8033 0x1b84100821d0181) (w 0xf8c0c4401f8be2 0x4404340278b6a 0x3dc097400d801a 0x23ac6c989a6805f)) (q (w 0x4143a9406b9242 0x84107806d8f32 0x9da010c5ed032e 0xde410e8d1907e6) (w 0x1e60f78dec80ef 0x6403dccb7132d 0x3dc0778824810f 0x30638687388137))))) (q (q (q (q (w 0x33e53680d51415 0x19603780651049 0x3564c5808712fd 0x34ba06bc6bf18a1) (w 0x27244c540ed8d86 0xdf4076897f010e 0x3c62b8807a81db 0x25fc043898b01da)) (q (w 0x265c2b889c881db 0x86c412854d196e 0x25fc043898b01da 0x1a4078813681db) (w 0x25fc043898b01da 0x1e44cb40ed86fa 0x3c409c4079996e 0x3bc03a837d00f2))) (q (q (w 0x25fc043898b01da 0x3b62b98c6a80eb 0x15c444885a1132d 0x262c098813901ea) (w 0x2962078c97f010e 0x324441240f3864a 0x15cc1bd8d6b01da 0x3ee4bf80871316)) (q (w 0xb2a07ec57118a5 0x27439a40fb81f6 0x1bcc2b889c90da2 0x25fc043898b00f6) (w 0x63c16289a08203 0x358c0298065010a 0x25bc07e80750266 0x11dc4e486d501f6)))) (q (q (q (w 0x4040d48b350aca 0x262c2b886f31496 0x19603d897f010e 0x116c07883450c2d) (w 0x15642ab804b1342 0x194068809b15da 0x1b0c2b280fb12de 0x6a459a89c90daa)) (q (w 0x15c43798a4b0202 0x1ec4bf80871316 0x6447c406580f2 0x1d34478407591f6) (w 0x1ee22d82b880f3 0x1212042c659184d 0x12ac25787e10a22 0xa8a04dc123011e))) (q (q (w 0x241c3a688f11942 0x1b4c243812c81e3 0x27ca07dcaf304f6 0x42444b40fd88ee) (w 0x1d603a80728203 0x2142087c4df0525 0x3ac03941018202 0x24245de807881d7)) (q (w 0x21440848897070a 0x3c447780eb0ae2 0x1d60398075120e 0x23c451c81dd0201) (w 0x1cc2e580f111de 0x1ce48380750e9a 0x1d644780dd10d5 0x1e60658c750369))))))) (q (q (q (q (q (q (w 0x16542da8ba31105 0x1032075c9711a52 0x186c087833d0d7a 0x42445240f18b56) (w 0x3c44c286f113c6 0x276c039831b01c2 0x217c07588290b56 0x245438380790aea)) (q (w 0x179203cc9711942 0x260403c85b10a7a 0x6d42d885e280f3 0x5ca075c57b0196) (w 0x16d44a2888302de 0x15ec2f185e70b2a 0x259442f80eb12e2 0x5bc546898281d7))) (q (q (w 0xdec53f807281e3 0x6741ab80f10886 0x16d42d888831052 0x7f2078c5950b56) (w 0x1344e98883074a 0x1cc0b589830dba 0x328448a80f113b6 0x2594075818711be)) (q (w 0x1d044c5829100f2 0x25c44c4874b1302 0x260c22f8946809b 0x5bc03980eb8cf2) (w 0x16ac5cd82850e5a 0x26140de89710de2 0x1cc36e80ea81e3 0x16c44ed808d0e5a)))) (q (q (q (w 0x71c46f80f1036a 0x3ae4c281bd12e2 0x15ec06588c50369 0x6f40e380eb05a2) (w 0x2594329804d130a 0x1d344c0898b00f2 0x2624148874b0e82 0x1e617e8072809b)) (q (w 0x2292075c0e71955 0x774650885f03b6 0x26243a589811476 0x1ca026c41d009a) (w 0x1d044c440f19a32 0xa44080c04d1316 0x4661eb8072822f 0x111208dc0b7180d))) (q (q (w 0x302090c3d3061a 0x80c6bb41238de2 0x4ce63a8c5a825b 0x316a09ac5b30b5a) (w 0x15bc065817d118a 0x4fe003897c826f 0x2ef40a2c1091161 0x178a0a3c13f1312)) (q (w 0x15bc0f48135826a 0x52c0dd888e8297 0x51c4d98cb7132a 0x576001897c8297) (w 0x52c4c48cb7132a 0x15920a3c96d028e 0x25f20a5c48b0ade 0x5ce4c4816f8032))))) (q (q (q (q (w 0x292a0bec0c70ac9 0x23a406741838de6 0x8ec1bf80630612 0x29d4035888f0472) (w 0xffc204818104b6 0x256c4d583ed03a6 0x60c0be86e906aa 0x12340a3886b0ae6)) (q (w 0x26244b6848b134e 0x2742035ccb7027e 0x33e4d3899f0282 0x27ec44783a51589) (w 0x33c36e86870332 0x122c0358abf0d2a 0x1bcc18d86e908ee 0x60c0be897d0e0e))) (q (q (w 0x26240a3886b0ae6 0x15944b68cb7027e 0x25b40a3886b0ae6 0x1ae65b813f1312) (w 0x1bcc29e810f18b5 0x122c24389950536 0x5760ae8988819f 0x2622067c995019e)) (q (w 0x15d44be80031a0e 0x14f4099417d90d6 0x7bc00189890536 0x21ac067817d0aea) (w 0x51c035897d132a 0x3b400d400392da 0x574035cc791922 0x1cc1bd81ef0aea)))) (q (q (q (w 0x4ce1eb8136819f 0x25f4447807515c1 0x1cc09989b3026a 0x25b40018173019e) (w 0x4cc0ee81448267 0x25b400180cf10d6 0x33c2b78172819f 0x32dc4ca40cf92da)) (q (w 0x262409f80cf0267 0x26545de8cb6826b 0x1aa09bc135019e 0x32da035c37b0ae6) (w 0x5c4019413f8dbe 0x32dc115870711d6 0x25b4035886b0aba 0x33c4ca800300e6))) (q (q (w 0x2a241d1406b826a 0x22ba0a3c26103a6 0xb8c69c415d81de 0x35c13a82fd0862) (w 0x6c07b821b025e 0x5f61bc815d1a3e 0x22c40be810910d5 0x424031417d80e6)) (q (w 0x4d4001896d02fa 0x18e03581371162 0x5f6193813f0695 0x5740c0cd1f0035) (w 0x5dc0a3415d86f2 0x5740fa813f054a 0xc3c193817d0436 0x10ec18283f30612)))))) (q (q (q (q (q (w 0x1cc4b6837900c6 0x4d406789950006 0x32da031c06b026e 0x1574019806b832a) (w 0x3bc0c0403391d6 0x265209bc07301ee 0x2e541a4406b80d6 0x27ec4ed8137027f)) (q (w 0x265465b86df07ae 0x276a09bc07306f6 0x4fe1eb89fb027e 0xcc435806b026d) (w 0x33c4ca813500c6 0xe4b6800300e6 0x30c2019c0810091 0x3284490404982fe))) (q (q (w 0x1ae099800300c7 0xcb4303854d0ad1 0x3b448f8b0f0036 0x7a448640818ae6) (w 0x30c067c53d0ade 0x12608f8ca10092 0x12452580c704f5 0x3ca024c6fb0ade)) (q (w 0x36c44740c386da 0x8b40618073019e 0x211423b80530fca 0x11ac29f84b90986) (w 0x5345258c5b0a7a 0x15bc12e89a70cca 0x126024899f0df6 0x126024848b04f5)))) (q (q (q (w 0x6a061c56f18a5 0x262402480c3170e 0x5ca024c92102de 0x248402488eb01f6) (w 0xdd404081728093 0x124435408183de 0xc490806b0102 0x16f40bd400392da)) (q (w 0xba024c4d509be 0x2dc026402f8442 0x2061508980809b 0x3a061c5951945) (w 0x90c1c9400f88de 0x4c00e40c7874e 0x16bc2db8013802a 0x7629e8012802b))) (q (q (w 0x21ba067c5090579 0x42402e81e5013e 0x17620e81a5024a 0x43a04fc56f0bc5) (w 0xa0439540db8de6 0xf5403940f38e5a 0x5e26c801681f7 0x4ce0e7840b0ea9)) (q (w 0x1ca09ac1150171 0x6446e4137971e 0x1d04476414d91be 0x5be084884e82bb) (w 0x23840a68bab02b9 0xa6c0b7414d8176 0x234c46e801911be 0x5342058405112a))))) (q (q (q (q (w 0x5720a6c0bb11c2 0x13ec081807f0b56 0x6446f814d0bae 0x9e20aec0bb11c2) (w 0x424469816f880a 0x1504559810a82e7 0x251406086d100fe 0x5cc44a840b00b2)) (q (w 0x15c446d81a3109e 0x1bcc0ae85e3013e 0x2ec470801911be 0x16646e814d0a56) (w 0x63400c817311bd 0x1640f7884f083a 0x23ac46e80bb11c2 0x1ae40898ab080b3))) (q (q (w 0x16446a407f81c2 0x3d40394059871e 0x2ee1948072813f 0xd207ac37b00e5) (w 0x40c14d40358cba 0x44e1ef80728217 0x1ca0a6c22100e5 0xd2c039415d842a)) (q (w 0x5de1a7807282e7 0x1ca0bdc34d00e5 0xf4c039417d878e 0x6061a8807282ff) (w 0x3fa0c3c34900e5 0x3e403940ff8666 0x3be077807281f3 0x1ca07bc0f700e5)))) (q (q (q (w 0x1b8403941898dbe 0x64e1bc8072831b 0x1ca0ccc21b00e5 0x874039419f864e) (w 0x6a611180728343 0xe1a0d5c22500e5 0xccc1c141ad8666 0x6d652b80728363)) (q (w 0x1ca0ddc3330661 0x1fac03941bf873e 0x7261ad80728383 0x1ca0e6cb2f00e5) (w 0x30c403941cf92c2 0x75e4ed807283a3 0x1ca0eccc0100e5 0x284403941db875a))) (q (q (w 0x78e648807283bf 0x1ca0f2c2b500e5 0xb0403941f39b5e 0x7de199835283eb) (w 0xdc202bc05700e5 0x2403941f98666 0x80610080728013 0x58202ac05500e5)) (q (w 0x8ac03941618666 0x26604c80728407 0x1ca021c04300e5 0x314039403b8076) (w 0x62e0c58072818b 0x1ca0acc15900e5 0x59403940e381c6 0x4be097807282cb)))))))) (q (q (q (q (q (q (w 0x3620b1c16300e5 0x7c03940d98666 0x9e0138072803f 0x1ca03bc07700e5) (w 0x35c039406580ca 0x486090807281af 0x1ca017c02f00e5 0x4fc03940338066)) (q (w 0x31e0638072827f 0x27ca01ac03500e5 0x1ce248829d0daa 0x357c2b7809d1181) (w 0x7629c801c813b 0x36a103cb430d49 0x8262f3801d0422 0x24e20e6c1cd0c29))) (q (q (w 0x1ae462c420b8006 0x1d044be420d86ba 0x1bcc3868734841f 0x21e00380868423) (w 0x2bec59e8cf50359 0x15b436c854d08ae 0x52c49442138dee 0x11404d8aec8297)) (q (w 0x24944988a870572 0x127c495861b0aba 0x11649c814b0ca6 0x3c1ca868b0c1d) (w 0x1b0c36c800f9786 0x127c4f98bed0426 0x24ac07085f10296 0x47c0228163035a)))) (q (q (q (w 0x1ec55e409b84ba 0x1ee18c86c51562 0x18bc109cd5f1aed 0x1bdc04d807b06ce) (w 0x6b4495814b1272 0x17c412e811f02c6 0x3c22b407b808a 0x2fb436186d90a9a)) (q (w 0xaec03d847713e6 0x1140b181ad0be2 0x1cd2007c25d023e 0x27cc3688a430c5a) (w 0x1140b181ad0dee 0x84a022c25d023e 0x11649c80450c56 0x3e0228073001d))) (q (q (w 0x115410c8b27020d 0x17c4362832d0286 0x37cc02d8d76808b 0x8a424b8afb008a) (w 0x24ac00480e1093e 0x11432e8afa808b 0x2354561800901c2 0xd540a5849f001e)) (q (w 0x28a004c9391256 0x116c230820100da 0x43449288d50ab2 0x1e540e2400f8be6) (w 0x155c04487590b36 0x14cc084810508c2 0x21409284ab0a5a 0x43457d800f00c2))))) (q (q (q (q (w 0x24a43298935124a 0x2a1c0c6812c801f 0x116070848b1272 0x24ec5e18093004d) (w 0x15542698df50afa 0x20ec296852f03ce 0x1d640228b13094e 0x124449a8925011e)) (q (w 0x38406889290ca6 0x37443c80d301be 0x122c49c85cb001e 0x434495890b08ee) (w 0x1b340bb400f9216 0x1bb410640278d7a 0x31740c84045846a 0x31a02dc04507da))) (q (q (w 0x13ec662406d81ea 0x7fc68e40738536 0x35c013813c80f7 0x44c0a68180810b) (w 0x7600e85de8113 0x357c5d580e50e59 0x32c00e408f8b6a 0x184488401d8ade)) (q (w 0x24e0d381250212 0x26e0bc81b3107d 0x2742d8869f0025 0x15bc065801d1abe) (w 0x1e0038100803b 0x16204ec01d0099 0xa6402640a386fe 0x2bb467481f8818f)))) (q (q (q (w 0x218c22f81cb0cf2 0x71c0ca886510d6 0xb3442e809d10b6 0x7e457640d3818e) (w 0x2ef4088810081bf 0x1bdc0e140e581a6 0x42407288a28203 0x65400340e581a6)) (q (w 0x2bb4454410781ca 0x34c0838bbd01c2 0x34c08480e5000e 0x1c0848bda81cb) (w 0x34c04e80e512c6 0x1b742d8808c81a7 0x29140dd82be811b 0x394046801281cb))) (q (q (w 0x22c36e85f10dee 0x34c04e835512d2 0x74c5d5408d809a 0x8e0118ce281cb) (w 0x22a422f807f0bfd 0x1c4271407f9142 0x66c2b680b90096 0xc1c2a58423043e)) (q (w 0x2122083c15102a6 0x4361d283dd03fa 0x7a454f80d115d9 0x1a1c06fc86301be) (w 0x43442d85b10e5a 0x37a088c09d10ba 0x1c2439680f30d12 0x43408880130b56)))))) (q (q (q (q (q (w 0x274069885b10ba 0x43601e80e481bf 0x6c2088ccb501bd 0x17942248545020e) (w 0x1af408488a903ba 0x3cc3958689055e 0x16ac52287090e5a 0xe9406983550026)) (q (w 0x3ce04e80df0e62 0x3ce07985b10219 0x29e2d880a70e59 0x179435e81070a89) (w 0x16ac52280170e5a 0x5e0ee80a70026 0x1fe2f9810900fd 0x5c03f85fd0221))) (q (q (w 0x3cc2f98d5700b2 0x38454e8731074a 0x23404e80d30636 0x434011401781be) (w 0x5e0698017016a 0x31c00b81b7000e 0x110c0e08a04802f 0x7bc00380f503e6)) (q (w 0x8e00b81190532 0x6dc0848bbd1145 0x20ca03fc02310ba 0x23608488a1047e) (w 0xe2053c01703ad 0x79409280398212 0x40c2f381a5105e 0x1fc011809d00b2)))) (q (q (q (w 0x4c01b85b5002e 0x2ef405385b10196 0xda401c808c816b 0x2ef405a8099034a) (w 0x16d42d88013006e 0x5c38980cb014e 0xde04e802300fe 0x216c431845f0c09)) (q (w 0x1d6c13e8639011a 0xfcc0ac808303fe 0x19e4071813702e6 0x3445b086d30e16) (w 0x10c0ef872d0316 0x7a40f881dd0bb2 0x46404c8193034a 0x8c03f80170312))) (q (q (w 0x340201cc037013a 0xc1c05e800d02b6 0x221a006c3fd014a 0x10e54688631746) (w 0x216c113809b10fd 0x16ac2ca800d0086 0x16d401b85d70bb2 0x27403f80390046)) (q (w 0x2284049887e801b 0x34021885b044e 0x16d42ca805906aa 0x27403f80390046) (w 0x16ac00981951756 0x1c00b81d70b62 0x11c0c7400780fe 0x18fc0a7400d807e))))) (q (q (q (w 0x3c42138076802f 0x156c44740378cba 0x3e007892e8073 0xfe26a84df0b75) (w 0x192021c189027d 0x2a344c640478512 0x10c0d5812e80ef 0x3dc07a80470232)) (q (w 0x9c0ed873880ff 0x15c409d802b01ae 0x3d407b807f03de 0x78c00d4027822e) (w 0xae2b880f503de 0x1fe0c4811902f5 0x236407780bb008e 0x45c013802b01ea))) (q (q (w 0xae37980c0804f 0x24e08c8c3f03ad 0x51c1828d8b00b1 0x5cc0ff82ed0552) (w 0x7ec07a86bf0da6 0x263c32280f50882 0x11e08c80468133 0x112049c1890125)) (q (w 0x57413a40458c8a 0x74c21a804500b2 0x263c023809907da 0x125c025804f12ce) (w 0x159423b848d0926 0x1bcc0c1891702ae 0x9c00880f5037e 0x12e0f58843022e))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,12952928328),(2,562996686356914201),(3,139103321989175),(4,69823768085957489419878425),(6,454910296507867143),(7,571993285255318905848393629721),(9,14631420108),(10,139103053660317),(11,486445391383535689),(12,15100207189),(13,9798992004),(14,139103322169545),(15,70126220964844823118905396),(16,141574580498247881356094397442237313228806),(17,1139534413736124471),(18,9003042556542897758381),(19,7121132336868596826164),(21,14698602686),(22,972885833756647557),(23,7121289984299857125428),(24,13423386765),(25,8449514115398290841652),(26,69823915592356634777952308),(27,8523427192482896879668),(28,5755888604738885287989),(29,1112492474402766900),(30,1139531665762689197),(31,123160135065756),(32,3689691127350883926025),(33,9335079428127294914612),(34,3800358080444033851433),(35,8265010643664078897204),(36,9298172441277165543580),(37,554662426715277929241218039860),(38,16980295873),(42,69823767986873897961095220),(43,8449478078354129362996),(44,1376296),(45,468430990793433129),(46,58336610976790603402256404),(49,139101173841974),(50,138548733771828),(51,55617081744409742328144007),(53,123158255239240),(54,869282699281571892),(57,8302007728900069138585),(58,702645112270397461),(59,8412724156710819373129),(60,106115557081140),(61,6087893974217313132617),(63,9334921797192131969076),(64,139103255052384),(66,3914975526336487383286299363508276),(67,8322211925),(68,73751042816591677388529716),(69,15436677225),(70,60452120800407336012423188),(71,1139540463198068893),(73,139101979811892),(74,1491011),(79,86321931657268),(80,16912678936),(81,106115288473640),(84,981897982156128310),(87,1835073),(88,486444288650321940),(89,508963389520248870),(91,2072663),(97,121501739556889),(98,6789185535630768283700),(102,184665178586120209),(103,71334777741484990446018724),(106,16913186940),(108,9297843628468399939605),(109,15436832983),(114,139102650900652),(116,4612140935871526936617),(117,3726656680789191073821),(118,7933005276386017091719),(119,84122639949876),(122,106115288473652),(123,84122639835188),(124,86321663090740),(125,106115556941876),(126,14430126151),(127,684629066775560245),(128,139103724822735),(133,8302007728900203356313),(135,16510664923),(138,131402243891334),(139,1753174),(140,139101174472756),(141,6510272596),(142,11544035487),(144,7121298991499581726772),(145,15503941822),(147,7121271971552024567961),(151,7121289979352054923316),(153,106113543676051),(154,591788537418144567137638875270),(160,15436906601),(162,86868935237657),(164,1139545961024725149),(174,95119098552372),(175,74357461319989074437668999),(176,684608721716158485),(178,1139548159443583028),(179,6715263401312416636937),(180,1139536056761712694),(181,4169428086949006450729),(182,7121222419309793493125),(183,14429986999),(184,1139548160047898817),(185,9002857885867223318580),(186,9335151485721332916377),(187,9002839868169239298100),(189,9002857885867223187508),(190,106115557187636),(191,106115557072948),(194,131407076245671),(195,846777896022474804),(196,16980549684),(198,16443547700),(201,106115288604724),(202,139103590604993),(203,468430992873914404),(204,92919806599220),(206,13893116079),(207,12550823988),(208,125905424130100),(209,13423149161),(212,125905692565556),(215,16778797239),(216,833265997897203765),(218,8560158540048412770356),(220,869283249036984348),(222,139103724642493),(223,12953509940),(228,139100905914420),(230,604184865318294815094921658420),(231,8449437541009076674612),(232,968380035508920372),(233,12953575596),(235,139102986444852),(236,869298640253255708),(242,1139516818797789208),(246,69822882543159460287029401),(250,8301904131261742612532),(251,8264825944947502260245),(253,619044377067026558689062912184),(257,106114214789172),(258,869295894964707481),(259,74357756485908103752507570),(260,1013428677844213920),(261,7516782656),(263,1024084),(264,15973703895),(280,8523409190179820527769),(283,9335065932723051692134),(286,9334507411593541099561),(288,5132068673496402938026534823723168),(296,869298094524932256),(300,1139548161054449852),(304,12483674284),(306,139101173612598),(317,8302003217603390611639),(325,58336611337101117405700117),(331,7084252336429577273369),(333,1013428127618572441),(335,62128917241940),(339,139104731693276),(341,968380035106078879),(342,118211393077391),(347,3726625148993387438105),(353,138551887798344),(357,2064576),(401,12886147096),(427,139101174472878),(529,15906668685),(569,125357748953253),(596,3136131157709478371345),(811,4169292949822187552793),(839,138554371768492),(850,131407076245678),(918,139104060407996),(920,382838957366747161),(925,1949886),(943,1823994134176776196),(980,9297884160865784561694),(1117,3726625152843020312601),(1120,139103657713870),(1121,1040449725517078681),(1196,9335178535359596953804),(1204,15302459497),(1252,14497276114),(1257,139104597278908),(1264,977365238222078024),(1273,14430126278),(1277,139104597409980),(1282,106115691282516),(1283,118761685328007),(1285,30240126828564),(1292,123708011438222),(1293,46733808017437),(1314,1139534415481462938),(1317,135254628827351),(1321,1126020867819806867),(1328,16980558062),(1347,8412616123095850721344),(1361,35667370430758767011749926),(1373,68009493773195773224362132),(1392,68725181227028),(1396,76472970796818189708927124),(1398,55531042054164),(1401,137453383458999),(1423,869295895434641574),(1428,1071983718196297894),(1432,1126035159524974767),(1453,1134986279256465449),(1454,79170474745897),(1456,85772108734599),(1472,9298185943824139460677),(1485,16980558014),(1488,722988418703555085364703068164),(1493,16980304062),(1495,106115690315806),(1502,139102650900639),(1508,14831755284),(1516,869298093987979421),(1526,14698602694),(1565,9298285048309339881502),(1573,3837386668332527419400),(1584,127008090284164),(1586,68725181227033),(1600,1108009217821393049),(1605,1076488417872240814),(1615,139104731275447),(1616,16980123831),(1626,46733808017433),(1627,2064481),(1629,436895897662758932),(1635,1013430876397641885),(1650,137455464136910),(1669,123709488152729),(1671,16040902799),(1677,130618134431408136),(1693,34088551882790),(1703,1008926177124515936),(1709,85765463941141),(1711,16980492503),(1731,454910296507981849),(1734,1108012516356276359),(1737,463904850171043881),(1740,3837283095438514528281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1969221 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x10c40c3815d03a5 0x17c625404f81ea 0x210c027809980b2 0x10c40c381ff03d6) (w 0x1b540af404f81ea 0x144172856d0156 0x17c133409b892e 0x276116824f00b2)) (q (w 0x754027898f0136 0x7fc01d81eb1086 0x13e07a8431030e 0x263c02c80351319) (w 0xd632286590c9a 0x13c04dc1bf122d 0x15cc0138431006a 0x4ac09489e1022e))) (q (q (w 0x117c0cb404f8096 0x3d40c381ff0c8a 0x26340d08098814b 0x3d40c381ff014a) (w 0xc044ca40998c8a 0x191402f823504d2 0x19c0d08076814b 0x1942d380a500b2)) (q (w 0x26408c80790876 0x210c0dc80f5131e 0x1de0e8891703d6 0x94c02882e91651) (w 0x1b5c0bd409980f2 0xba405540a58d82 0x274028815f0c6e 0x2640c381ff014a)))) (q (q (q (w 0x7ac42181d501ea 0x144329899480a3 0x13c03b86f7092e 0x12c4f081290256) (w 0x12e08b802712e6 0x11e07a80470885 0x102027c0f504a1 0x2bb42ac82670b4a)) (q (w 0x5cc06881ff0aae 0x3a44c6404182f6 0x1040c4818d00ca 0x31403d898c8083) (w 0x1ae4020888500ae 0x1141ae80c90632 0x259c0278059046a 0x1ba41f680f501da))) (q (q (w 0x9ac17684488083 0x11607a813100a6 0x2bb44c681a903a5 0x259c0ff804501a2) (w 0x15b2022c0f501da 0x1bdc0c681730db2 0x2bb44c6404f892e 0x11409780d1009e)) (q (w 0x259c01a8041131e 0x25cc02380f501da 0xd41288058806b 0x68402c403581ea) (w 0xd416c84488083 0x12c04d80f5008e 0x74a01ac117004e 0x12c023803502fe))))) (q (q (q (q (w 0x15c45038138806b 0x3d4013803503de 0xd63a18027822e 0x3182017c17f005d) (w 0x10c120802f0252 0x43c5d5817103a6 0x24c0ba803f0026 0x46437981d70e0e)) (q (w 0x3d401a80650312 0x9e01385cb022e 0x5ea017c74300c9 0x265201ac6bf0da6) (w 0x2652022c7410e86 0x1940fa8741005e 0x1102017c0f500fe 0x11e0e982611662))) (q (q (w 0x11a025c74312e5 0x67c07a80350076 0x114032402f805e 0x3d401781a90086) (w 0x212017c12f03ea 0x2d7413581ff140a 0xd602c80190caa 0x1f4029817f004e)) (q (w 0x107424f820b0276 0x3d40f78abb005e 0x7bc036403b8aea 0x17c01a897c8087) (w 0x5fc07a884112c6 0x16401d81ef005e 0x10c0138019004e 0x6a01ac1ef0406)))) (q (q (q (w 0x73c0e6802d00ce 0x18e44b4818d0342 0x1e401380f50002 0x15dc01782030876) (w 0xb6013855d006a 0x9c01681a30001 0x7b40a08000805b 0x5f40bf80270066)) (q (w 0x10e32a80008077 0x1074105803b00b2 0xbc0168027093e 0x4640258064805b) (w 0xb60168035005e 0x244c011820f00c9 0x8e0138019037e 0x8c013811b12e5))) (q (q (w 0xe24f8002805f 0xc01386430001 0xd414f8972806b 0xe01180270006) (w 0x186c013808b0001 0x25a2001c02f0006 0x196402c808b003e 0x18e401680f7093e)) (q (w 0xdc5708886803f 0x21c016809f01a2 0x10c02c8069036a 0xcc4cc4023804e) (w 0x192402c80230116 0x3dc00d806b0086 0x18e4001802d01de 0x400f80270032)))))) (q (q (q (q (q (w 0x2b2000c02f004e 0xc340b680bf0a46 0xe03781eb051a 0x42a00fc1f712e5) (w 0x1c1c12c40238ae2 0xb600081e4804f 0x822017c28b0001 0x15c403940338ade)) (q (w 0xe0058002806b 0x162015c1d30055 0x57402c40378612 0x10e18280588077) (w 0x162022c37300b1 0x1c402c40478326 0x13e0cc80588097 0x162028c24d00b1))) (q (q (w 0x9dc02c40578432 0x19613a805880bf 0x6c202cc27d00b1 0x28c102406784ba) (w 0x2f64012811c80d3 0x2e8411a89a90be2 0x11840c6875f0f3e 0x127c4af8b811176)) (q (w 0x4140ec889100c2 0x366422d81091166 0x964bf89b30caa 0x222035c0dd1a35) (w 0x1b636986bf01f2 0x2c7a037c0470881 0x1792028c051008a 0xa038c5cb0f52)))) (q (q (q (w 0x2fb404040038122 0x1de4f9808080e7 0x229c08488c310c1 0x353c01386c3177a) (w 0x204080848b00e6 0x30c396407b837a 0x218400f80b10cf2 0x1ec48b88c300a2)) (q (w 0x24c01386c30d8a 0x122c4b980731a9e 0x6544c681bd0202 0x26543a089970102) (w 0x2ba200fc0af125e 0x39c0178885002a 0x2634576801581a2 0x6540de810112e6))) (q (q (w 0xbc0848860805f 0x245c0408bbd114e 0x424016402f9942 0x259c6508917005e) (w 0x24bc5de88a7003e 0x1d044cb8081015e 0x42448b401f932a 0x229c016802f9942)) (q (w 0x5d2016c081177a 0xfc08488610146 0x5ac03b86c313a6 0x263448b83db0a4a) (w 0x65465081d314c2 0x2ef445386f31736 0x7c4c78081005a 0x24bc4ca8741132e))))) (q (q (q (q (w 0xdc067403f815e 0x7ec0e9803d0d1a 0x5ac50580a303fe 0x1b744b9898d002a) (w 0xb43798707004e 0x353c057892f131e 0x20400f80db007e 0x564ca8741132e)) (q (w 0xcf444280e712e5 0xc6c00a83a507ba 0x26543a08997005a 0x245a00ac0af125e) (w 0x2bc4978015193e 0x1d044cb80810de6 0xbc4304015932a 0x2045de88a7002a))) (q (q (w 0x2bc3a0892f132e 0x39c65d4015932a 0x5fc01d8172803f 0x22c40848062804f) (w 0x24e465b804d177a 0x21ac00a874b0e9e 0x162016c0150e96 0x292c2248c8b0256)) (q (w 0x8f4051803717da 0xfb44908d3b045a 0x2eac650802b0d42 0x1bcc06d8211037a) (w 0xe2017c99f0002 0xf401b81270b2a 0xe60518001051a 0x110c0f0801f111d)))) (q (q (q (w 0x8f4051803903a6 0x3aa00fc45f0002 0x7c1ee888f0b42 0x44cf802f0026) (w 0x32dc026820b032a 0x1d2c3a78939005a 0x1b0c4ac401f802a 0x149403485bb0ada)) (q (w 0x29844908d93006e 0x32844d383ed03a6 0x137c0808b9b032a 0xb4000801f09aa) (w 0x24e402686f30e0e 0x543a58cb70e9e 0x5600a874b12fa 0x52468580751791))) (q (q (w 0x16c46af80130a4a 0x1bcc36e82a70b56 0x1d3400a80b7022e 0x6240e489fa803f) (w 0x19e4047888f1436 0x2eac6af82e7002e 0x5405b81170e9a 0x3204191402d88be)) (q (w 0x59422f841d196a 0x1c1c5d58d5f05ce 0x40411b82a70d86 0x1d34379802d134e) (w 0x25b400a80b7022e 0x743a6801f133e 0x2dc08b874d12fa 0x8d4551401f802a))))))) (q (q (q (q (q (q (w 0x16c42d58012805b 0x24c40038168805f 0x101400388528073 0x15b201dc0150646) (w 0x45c37982a70d86 0x1494685403f816e 0x2dc08b8d5f1182 0x65414b404d802a)) (q (w 0x2dc08b8bab0076 0x1c650891080b3 0xe42aa8a8708be 0xfc2da859500b2) (w 0x357c4608525003e 0x5405b8117009a 0x24ac0038264809b 0xa9c3618c8080b3))) (q (q (w 0x18e3798101005e 0x172c004800f007d 0x18c01d8101005e 0x2eac00f8059009a) (w 0xfe00a80b7022e 0x7c448881670249 0x69401f80071942 0x18c01d80e10bca)) (q (w 0x134080802f02ca 0x357c173801f00b2 0x5405b81171756 0x3c2b6403f8e0e) (w 0x4d2004c5cb0012 0x2ba2005c00b0096 0x2e2007ca5301fe 0x44092811500a6)))) (q (q (q (w 0x3c43b8155034e 0x108c15781f10016 0x1cb42a282b7148a 0x2ebc01e89110152) (w 0x32845de83ff06ae 0xfc004800701ca 0xe4031803b01c2 0xa9c0b286c30dba)) (q (w 0x1640268101005e 0xb9c3798707003e 0x2dc08b8bab1abe 0x2dc08b801d002a) (w 0x25c2864007802a 0xb2a004c473009e 0x4243d4400b800e 0xc6c19e83a5088a))) (q (q (w 0x25fc436892301b2 0x107400380150b96 0x174222400f8016 0xc6c19e83a5077a) (w 0x25f4490886b02c2 0x3e005800f0e82 0x7c40148b610105 0x111c0bb806501f6)) (q (w 0x3c023804100de 0x1ccc352804305c6 0x1b4c35f800b002a 0x10c428085e48023) (w 0x185c01884f9057a 0x74c01b868b00ae 0x82a00ec00b002a 0x2c20e80070586))))) (q (q (q (q (w 0x36c01a8012803f 0x35400c820e8053 0x660038015022e 0x7c00e80110e75) (w 0x36c009800b0052 0x1bcc67286cf0d7e 0x22008c0150032 0x17c2ec85dd03e2)) (q (w 0x1bc02380fb088e 0x10c171868f001e 0x7c39986a5051a 0x2c01480db0026) (w 0x1bcc67286d11392 0x198c00a80070032 0x361c4d040098022 0x267a007c97f10da))) (q (q (w 0x1d044be886b1b0e 0x9a007c007001e 0x1cec0e9800f008e 0xa400f80110012) (w 0x339436986bf0016 0x2600a80190de6 0x11458f81850e75 0x1b4c0058009080a)) (q (w 0x2600c86f319ca 0x248c0848a191165 0x54005800710da 0x248407e805a8023) (w 0x343c0088741134e 0x9e08488b2803b 0x21aa017c86d1246 0xbc3a08921028a)))) (q (q (q (w 0x74017c73b0816 0x5bc00380190016 0x1bcc67286d10012 0x5400580190052) (w 0x42403840098116 0x107406c85570b2a 0x1c43680150016 0x1b4c0848c3a803b)) (q (w 0x10403c818d02e6 0x21b4491801d008e 0x1bcc005800712fe 0x169c663888e803b) (w 0x61c06885570b2a 0x14023804100f2 0x1d044be892110d6 0x640118521003a))) (q (q (w 0xbc0058015033a 0x6400a80070046 0x84576401d8016 0x2e0400780b3001a) (w 0x25fc43689231342 0x7404a89b31352 0x2c00c80150046 0x1c00f808b0012)) (q (w 0x155438d8016801b 0x25f44d3899f08be 0x7c00e800d0e82 0x2c00c816f0012) (w 0x441f682ac801b 0x8d413486ab005a 0x21b449186e500c2 0x1c01189b31352)))))) (q (q (q (q (q (w 0x3e00a800b0032 0x223c0848bd91161 0xbb40028c6500f2 0x21ac11a806104d2) (w 0x1d044be89a71242 0x67400c8023001e 0x340b780150016 0x7c005808b0012)) (q (w 0xc01540058032 0x8c463080130a8a 0x8c2b8829b006a 0x7c404640098146) (w 0x2c00a81a503ba 0x1a8401b8260801b 0x1ce439d84450e1e 0x462058026801f))) (q (q (w 0x1cc41d2800d001e 0x25fc43686f301b2 0x1c00c80050012 0x9a00bc0150016) (w 0x248c00b804700aa 0x64002800910da 0x5e00a800b000e 0x3c00ec40b0289)) (q (w 0x1bcc006833d074a 0x24435897d01c2 0x540058019000a 0x5c3a089210636) (w 0x1e401b8440801f 0x1cec38786a104c2 0x2c00e80470e72 0x2484435800f0e82)))) (q (q (q (w 0x2437980170e82 0x540058019000a 0x6bc36980508013 0x26002800b0012) (w 0x48c015840b0005 0xd463080130a8a 0xe01185710536 0x9a007c0070141)) (q (w 0x248c06c800d0556 0x24033800f12fe 0x1c00c80050006 0x512009c0150016) (w 0x2484070800d0556 0x19c009874112fa 0x14001800f0012 0x3600a800b0032))) (q (q (w 0x92009c1f10241 0x42429982330f52 0x2d6c423865700d6 0x1c3c35082610026) (w 0x10742e587390e76 0x26cc03080150016 0x25fc4918011000e 0x1c00c86f30016)) (q (w 0x1b46c6801a8023 0x42444788b10266 0x984009884500d6 0x1cec368870f0d42) (w 0x1bcc00a800b0e72 0x1d044be8921003a 0x3c030800d0022 0x2c00c80050006))))) (q (q (q (w 0x5bc004801f002a 0x62001c00b0032 0x1600a80030066 0x1cec24586d3040d) (w 0x101413d804515e6 0x42449140098de6 0x1d0402488b30012 0x1c1058019001e)) (q (w 0x7a4001849f083a 0x2c00281ef03ba 0x3344234009802a 0x82c00787411ab6) (w 0xc24f841d000e 0x7c40f781e9034a 0x54004800b000a 0x22442548846800b))) (q (w 0x25fc0d281e903e2 0x6400787410066 0xc24f841d0416 0x1c00580050002) (w 0x150012 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h11 h28 h41 h44 h58 h60 h64 h81 h106 h111 h120 h127 h188
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s1969221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3749,(R u1 Z3 1),(R u1 Z3 1)⟩,Z894,Z1584,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨Z187,(R Z3950 u106 106),Z187,Z187⟩,(R u21 Z1044 21),Z1785,Z2776⟩,⟨⟨(R Z510 u106 106),Z4043,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1201,(R u101 Z1936 101),(R u57 Z3112 57)⟩,⟨⟨Z710,Z4124,Z710,Z710⟩,(R Z1442 u124 124),(R u37 Z2284 37),Z3425⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3865,(R u1 Z43 1),(R u1 Z43 1)⟩,Z926,Z1609,Z2613⟩,⟨⟨Z331,Z3969,Z331,Z331⟩,(R u21 Z1083 21),Z1819,(R u127 Z2850 127)⟩,⟨⟨(R u11 Z566 11),(R Z4061 u120 120),(R u11 Z566 11),(R u11 Z566 11)⟩,(R u57 Z1248 57),(R u101 Z1987 101),Z3178⟩,⟨⟨(R (R Z773 u75 75) u111 111),Z4146,(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,(R u85 Z1493 85),Z2342,Z3496⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3907 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,Z960,(R Z1654 u128 128),Z2651⟩,⟨⟨Z406,(R Z3995 u106 106),Z406,Z406⟩,(R u21 Z1130 21),Z1869,(R u121 Z2932 121)⟩,⟨⟨Z622,(R Z4081 u106 106),Z622,Z622⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2052,(R u64 (R u60 Z3275 60) 64)⟩,⟨Z798,Z1521,Z2387,Z3560⟩⟩,⟨⟨⟨Z161,Z3931,Z161,Z161⟩,Z992,Z1727,Z2689⟩,⟨⟨Z475,Z4025,Z475,Z475⟩,(R u85 Z1167 85),(R u101 Z1896 101),(R u121 Z2981 121)⟩,⟨⟨Z677,Z4100,Z677,Z677⟩,(R Z1388 u75 75),(R (R (R Z2191 u41 41) u44 44) u171 171),Z3326⟩,⟨Z815,Z1544,(R Z2483 u111 111),Z3651⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3765,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z899,(R u127 Z1588 127),Z2580⟩,⟨⟨Z261,Z3954,Z261,Z261⟩,(R u21 Z1057 21),Z1797,Z2797⟩,⟨⟨(R u11 Z518 11),Z4048,(R u11 Z518 11),(R u11 Z518 11)⟩,Z1219,(R u101 Z1940 101),(R u121 Z3137 121)⟩,⟨⟨Z723,(R Z4129 u120 120),Z723,Z723⟩,Z1447,(R u37 Z2296 37),Z3441⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3871,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z931 u81 81),(R u64 Z1622 64),(R Z2619 u179 179)⟩,⟨⟨(R Z349 u69 69),Z3973,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1103 85),(R (R Z1840 u44 44) u164 164),(R u64 Z2867 64)⟩,⟨⟨Z604,Z4067,Z604,Z604⟩,(R u121 Z1271 121),(R u101 Z2000 101),(R Z3206 u128 128)⟩,⟨⟨Z779,Z4152,Z779,Z779⟩,Z1503,Z2353,Z3503⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3918,(R u65 Z117 65),(R u65 Z117 65)⟩,Z969,(R Z1658 u128 128),(R u60 Z2658 60)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z4003,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,(R u21 Z1140 21),(R u37 Z1876 37),(R u121 Z2936 121)⟩,⟨⟨Z645,Z4085,Z645,Z645⟩,Z1335,(R Z2063 u120 120),(R u64 Z3279 64)⟩,⟨Z803,Z1529,(R Z2406 u63 63),Z3604⟩⟩,⟨⟨⟨Z175,Z3935,Z175,Z175⟩,(R (R Z1014 u28 28) u148 148),Z1750,(R (R Z2699 u120 120) u124 124)⟩,⟨⟨Z479,Z4029,Z479,Z479⟩,(R u85 Z1171 85),Z1905,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z684,Z4106,Z684,Z684⟩,(R Z1392 u75 75),(R Z2220 u75 75),Z3352⟩,⟨Z819,Z1550,(R Z2487 u128 128),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3810,(R u65 Z25 65),(R u65 Z25 65)⟩,Z906,(R u127 Z1595 127),Z2589⟩,⟨⟨Z285,Z3959,Z285,Z285⟩,(R u85 Z1066 85),Z1808,(R Z2802 u120 120)⟩,⟨⟨(R u11 Z522 11),Z4053,(R u11 Z522 11),(R u11 Z522 11)⟩,(R Z1231 u120 120),(R u37 Z1959 37),(R u121 Z3150 121)⟩,⟨⟨(R u11 Z735 11),Z4135,(R u11 Z735 11),(R u11 Z735 11)⟩,(R u21 Z1462 21),(R u101 Z2322 101),Z3469⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3896,(R u65 Z68 65),(R u65 Z68 65)⟩,Z943,Z1635,Z2641⟩,⟨⟨Z372,(R Z3977 u120 120),Z372,Z372⟩,(R u85 Z1107 85),Z1845,(R u64 Z2879 64)⟩,⟨⟨(R Z612 u75 75),Z4071,(R Z612 u75 75),(R Z612 u75 75)⟩,(R Z1282 u81 81),Z2028,(R Z3210 u128 128)⟩,⟨⟨Z786,Z4159,Z786,Z786⟩,Z1511,Z2369,Z3519⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3923,(R Z139 u75 75),(R Z139 u75 75)⟩,Z980,(R u37 (R u1 Z1678 1) 37),Z2663⟩,⟨⟨Z459,Z4017,Z459,Z459⟩,(R u21 Z1144 21),(R u37 Z1885 37),(R u121 Z2940 121)⟩,⟨⟨Z657,Z4089,Z657,Z657⟩,Z1339,(R Z2112 u106 106),(R u64 (R Z3288 u63 63) 64)⟩,⟨Z807,Z1536,Z2439,Z3613⟩⟩,⟨⟨⟨Z179,Z3941,Z179,Z179⟩,Z1032,(R Z1760 u106 106),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z491,Z4035,Z491,Z491⟩,Z1188,(R u37 Z1910 37),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨Z690,(R Z4114 u106 106),Z690,Z690⟩,Z1423,Z2256,Z3384⟩,⟨Z823,Z1556,(R u121 Z2516 121),Z3690⟩⟩⟩,⟨⟨⟨⟨Z35,Z3820,Z35,Z35⟩,Z922,(R u127 Z1599 127),Z2593⟩,⟨⟨(R Z296 u69 69),Z3965,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1078 21),Z1813,(R Z2827 u63 63)⟩,⟨⟨(R u11 Z531 11),Z4057,(R u11 Z531 11),(R u11 Z531 11)⟩,Z1235,(R u37 Z1971 37),Z3168⟩,⟨⟨(R Z748 u143 143),Z4141,(R Z748 u143 143),(R Z748 u143 143)⟩,(R u85 Z1475 85),Z2335,Z3488⟩⟩,⟨⟨⟨Z87,Z3902,Z87,Z87⟩,Z954,Z1644,Z2647⟩,⟨⟨Z400,Z3985,Z400,Z400⟩,(R u85 Z1111 85),Z1865,(R u57 Z2927 57)⟩,⟨⟨(R Z616 u75 75),(R Z4075 u120 120),(R Z616 u75 75),(R Z616 u75 75)⟩,Z1305,Z2042,(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩,⟨Z792,Z1517,(R Z2376 u106 106),Z3546⟩⟩,⟨⟨⟨Z156,Z3927,Z156,Z156⟩,(R Z985 u81 81),(R u101 (R u65 Z1704 65) 101),(R u60 Z2667 60)⟩,⟨⟨Z469,Z4021,Z469,Z469⟩,(R u85 Z1157 85),(R u101 Z1891 101),(R u121 Z2944 121)⟩,⟨⟨(R Z668 u69 69),Z4094,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u11 Z1355 11),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3321⟩,⟨Z811,Z1540,Z2474,Z3639⟩⟩,⟨⟨⟨Z183,Z3946,Z183,Z183⟩,Z1038,Z1770,Z2753⟩,⟨⟨Z502,(R Z4039 u106 106),Z502,Z502⟩,Z1194,(R u101 Z1932 101),(R u121 Z3040 121)⟩,⟨⟨Z700,(R Z4118 u106 106),Z700,Z700⟩,Z1431,(R (R Z2272 u106 106) u124 124),Z3415⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1579 u63 63),Z2551,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3752,(R u1 Z5 1),(R u1 Z5 1)⟩,Z896,Z1585,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨Z189,Z3951,Z189,Z189⟩,(R u21 Z1046 21),Z1788,Z2777⟩,⟨⟨(R Z511 u106 106),Z4044,(R Z511 u106 106),(R Z511 u106 106)⟩,Z1206,(R u101 Z1937 101),(R u57 Z3124 57)⟩,⟨⟨Z719,Z4125,Z719,Z719⟩,(R Z1444 u124 124),(R u37 Z2285 37),Z3427⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,Z927,(R u64 Z1610 64),(R Z2615 u179 179)⟩,⟨⟨Z334,(R Z3970 u106 106),Z334,Z334⟩,(R u21 Z1084 21),Z1822,(R u127 Z2852 127)⟩,⟨⟨(R u11 Z567 11),Z4063,(R u11 Z567 11),(R u11 Z567 11)⟩,Z1256,(R u101 Z1988 101),(R (R Z3183 u58 58) u190 190)⟩,⟨⟨(R (R Z775 u75 75) u111 111),Z4148,(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,Z1496,Z2346,Z3498⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3909,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z962,(R Z1655 u128 128),(R u60 Z2652 60)⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3997,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R u21 Z1131 21),Z1870,(R u121 Z2933 121)⟩,⟨⟨(R Z640 u5 5),(R Z4082 u106 106),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1325,Z2055,(R u64 (R u60 Z3276 60) 64)⟩,⟨Z800,Z1524,Z2389,Z3598⟩⟩,⟨⟨⟨Z163,Z3932,Z163,Z163⟩,Z1001,Z1729,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z476,Z4026,Z476,Z476⟩,(R u85 Z1168 85),(R u101 Z1898 101),(R (R Z2998 u106 106) u124 124)⟩,⟨⟨Z678,(R Z4103 u106 106),Z678,Z678⟩,Z1389,(R Z2217 u111 111),Z3327⟩,⟨Z816,Z1545,(R (R Z2484 u111 111) u128 128),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3769,(R u65 Z19 65),(R u65 Z19 65)⟩,Z901,(R u127 Z1589 127),Z2581⟩,⟨⟨(R Z270 u5 5),Z3955,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 (R Z1059 u5 5) 21),Z1799,Z2798⟩,⟨⟨(R u11 Z519 11),Z4050,(R u11 Z519 11),(R u11 Z519 11)⟩,Z1220,(R u101 Z1941 101),(R u121 Z3138 121)⟩,⟨⟨Z724,Z4131,Z724,Z724⟩,(R u21 Z1449 21),(R (R Z2299 u41 41) u173 173),Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3872,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z932 u81 81),(R u64 Z1626 64),Z2626⟩,⟨⟨(R Z350 u69 69),Z3974,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1104 85),(R (R Z1842 u44 44) u164 164),(R u64 Z2868 64)⟩,⟨⟨Z609,(R Z4068 u106 106),Z609,Z609⟩,(R u121 Z1274 121),Z2011,(R Z3207 u128 128)⟩,⟨⟨Z780,(R Z4154 u120 120),Z780,Z780⟩,Z1506,Z2358,Z3505⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3919,(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,Z1659,Z2660⟩,⟨⟨(R u65 Z437 65),Z4006,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1141 21),(R u37 Z1879 37),(R u121 Z2937 121)⟩,⟨⟨Z647,Z4086,Z647,Z647⟩,Z1336,(R u121 Z2102 121),(R u64 (R u60 Z3281 60) 64)⟩,⟨Z804,Z1530,Z2435,Z3606⟩⟩,⟨⟨⟨Z176,(R Z3936 u120 120),Z176,Z176⟩,(R (R Z1015 u28 28) u148 148),Z1751,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z480,(R Z4030 u120 120),Z480,Z480⟩,Z1180,(R u37 Z1906 37),(R u57 Z3013 57)⟩,⟨⟨Z687,Z4107,Z687,Z687⟩,(R Z1393 u75 75),(R (R Z2221 u75 75) u111 111),Z3359⟩,⟨Z820,Z1551,Z2488,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R u65 Z27 65),(R u65 Z27 65)⟩,Z908,Z1596,Z2590⟩,⟨⟨Z288,Z3961,Z288,Z288⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1809,(R Z2803 u120 120)⟩,⟨⟨(R u11 Z525 11),(R Z4054 u106 106),(R u11 Z525 11),(R u11 Z525 11)⟩,(R Z1232 u120 120),(R u37 Z1960 37),Z3158⟩,⟨⟨(R u11 Z736 11),Z4136,(R u11 Z736 11),(R u11 Z736 11)⟩,(R u21 Z1464 21),(R Z2325 u111 111),Z3470⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3897,(R u65 Z69 65),(R u65 Z69 65)⟩,Z944,Z1637,Z2642⟩,⟨⟨(R Z375 u136 136),Z3979,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u85 Z1108 85),Z1850,(R Z2882 u184 184)⟩,⟨⟨(R Z613 u75 75),Z4072,(R Z613 u75 75),(R Z613 u75 75)⟩,Z1288,Z2030,(R u127 Z3252 127)⟩,⟨⟨Z788,(R Z4163 u120 120),Z788,Z788⟩,Z1512,Z2370,Z3521⟩⟩,⟨⟨⟨Z141,Z3924,Z141,Z141⟩,Z981,(R u101 (R u65 Z1692 65) 101),(R u60 Z2664 60)⟩,⟨⟨Z463,Z4018,Z463,Z463⟩,(R u21 Z1145 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121)⟩,⟨⟨Z660,Z4090,Z660,Z660⟩,Z1340,Z2135,Z3317⟩,⟨Z808,Z1537,(R u64 Z2451 64),Z3632⟩⟩,⟨⟨⟨Z180,Z3943,Z180,Z180⟩,Z1033,(R Z1762 u106 106),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z496,Z4036,Z496,Z496⟩,Z1189,(R u37 Z1911 37),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨(R Z692 u142 142),(R Z4115 u106 106),(R Z692 u142 142),(R Z692 u142 142)⟩,Z1425,Z2258,Z3385⟩,⟨Z824,Z1558,Z2541,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,Z923,Z1600,Z2594⟩,⟨⟨Z308,Z3966,Z308,Z308⟩,(R u21 Z1080 21),Z1814,(R Z2830 u63 63)⟩,⟨⟨(R u11 Z532 11),Z4058,(R u11 Z532 11),(R u11 Z532 11)⟩,(R u57 Z1239 57),(R u37 Z1972 37),(R u64 Z3172 64)⟩,⟨⟨Z764,Z4142,Z764,Z764⟩,(R u85 Z1481 85),Z2336,Z3489⟩⟩,⟨⟨⟨Z88,Z3903,Z88,Z88⟩,Z956,Z1646,Z2648⟩,⟨⟨Z401,Z3987,Z401,Z401⟩,(R u85 Z1112 85),Z1866,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u185 185)⟩,⟨⟨Z617,Z4077,Z617,Z617⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2046,(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩,⟨Z794,Z1518,(R Z2377 u106 106),Z3547⟩⟩,⟨⟨⟨Z158,Z3928,Z158,Z158⟩,(R Z988 u81 81),Z1712,Z2676⟩,⟨⟨Z471,Z4022,Z471,Z471⟩,(R u85 Z1158 85),(R u101 Z1892 101),(R u121 Z2945 121)⟩,⟨⟨(R Z669 u69 69),(R Z4095 u120 120),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u11 Z1358 11),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3322⟩,⟨Z812,Z1541,Z2476,Z3641⟩⟩,⟨⟨⟨Z184,Z3947,Z184,Z184⟩,Z1039,Z1773,Z2764⟩,⟨⟨(R Z507 u106 106),Z4040,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1195,(R u101 Z1933 101),(R u121 Z3041 121)⟩,⟨⟨Z702,(R Z4119 u106 106),Z702,Z702⟩,Z1432,(R (R Z2273 u106 106) u124 124),Z3417⟩,⟨(R u21 (R u1 Z847 1) 21),Z1580,Z2557,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R u1 Z7 1),(R u1 Z7 1)⟩,Z897,(R u127 Z1586 127),(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z190,Z3952,Z190,Z190⟩,(R u21 Z1048 21),Z1791,Z2778⟩,⟨⟨(R u11 Z515 11),Z4045,(R u11 Z515 11),(R u11 Z515 11)⟩,Z1213,(R u101 Z1938 101),(R Z3129 u63 63)⟩,⟨⟨Z720,Z4126,Z720,Z720⟩,(R Z1445 u124 124),(R u37 Z2290 37),Z3428⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,Z929,Z1620,(R Z2616 u179 179)⟩,⟨⟨Z335,Z3971,Z335,Z335⟩,(R u21 Z1085 21),Z1825,(R Z2855 u120 120)⟩,⟨⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z4065,(R (R (R Z591 u28 28) u44 44) u140 140),(R (R (R Z591 u28 28) u44 44) u140 140)⟩,(R u121 Z1265 121),(R u101 Z1996 101),Z3204⟩,⟨⟨Z777,Z4149,Z777,Z777⟩,Z1500,Z2347,Z3500⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),(R Z3914 u120 120),(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,Z967,(R Z1656 u128 128),(R u60 Z2655 60)⟩,⟨⟨(R u1 Z414 1),Z3999,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1132 21),(R u37 Z1873 37),(R u121 Z2934 121)⟩,⟨⟨(R Z643 u5 5),Z4083,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1328,(R Z2060 u120 120),(R u64 (R u60 Z3277 60) 64)⟩,⟨Z801,Z1526,Z2395,Z3601⟩⟩,⟨⟨⟨Z172,Z3933,Z172,Z172⟩,(R (R Z1011 u28 28) u148 148),Z1732,(R (R Z2695 u120 120) u124 124)⟩,⟨⟨Z477,Z4027,Z477,Z477⟩,(R u85 Z1169 85),(R u101 Z1901 101),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z681,Z4104,Z681,Z681⟩,(R Z1390 u75 75),(R (R Z2218 u75 75) u111 111),Z3328⟩,⟨Z817,Z1546,(R (R Z2485 u111 111) u128 128),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,(R u65 Z21 65),(R u65 Z21 65)⟩,Z903,Z1591,Z2583⟩,⟨⟨(R Z272 u5 5),Z3956,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u85 Z1060 85),Z1800,Z2799⟩,⟨⟨(R u11 Z520 11),Z4051,(R u11 Z520 11),(R u11 Z520 11)⟩,Z1222,Z1957,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u11 Z725 11),Z4133,(R u11 Z725 11),(R u11 Z725 11)⟩,(R u21 Z1452 21),(R u101 Z2311 101),Z3446⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3892,(R u65 Z65 65),(R u65 Z65 65)⟩,Z936,(R (R Z1627 u28 28) u160 160),Z2627⟩,⟨⟨(R Z352 u69 69),Z3975,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1105 85),(R (R Z1843 u44 44) u164 164),(R u64 Z2874 64)⟩,⟨⟨Z610,Z4069,Z610,Z610⟩,(R u121 Z1277 121),Z2017,(R Z3208 u128 128)⟩,⟨⟨Z781,(R Z4155 u120 120),Z781,Z781⟩,Z1507,Z2359,Z3506⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3920,(R u65 Z126 65),(R u65 Z126 65)⟩,Z971,(R u37 (R u1 Z1666 1) 37),(R u60 Z2661 60)⟩,⟨⟨(R u65 Z449 65),(R Z4009 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u21 Z1142 21),(R u37 Z1880 37),(R u121 Z2938 121)⟩,⟨⟨Z648,Z4087,Z648,Z648⟩,Z1337,(R u121 Z2106 121),(R u64 (R u60 Z3282 60) 64)⟩,⟨Z805,Z1532,Z2437,Z3608⟩⟩,⟨⟨⟨Z177,Z3938,Z177,Z177⟩,Z1017,Z1754,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z486,Z4032,Z486,Z486⟩,Z1182,(R u37 Z1907 37),(R u57 Z3014 57)⟩,⟨⟨Z688,(R Z4110 u120 120),Z688,Z688⟩,Z1421,(R (R Z2222 u75 75) u111 111),Z3372⟩,⟨Z821,Z1553,(R u57 Z2490 57),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3816,(R u65 Z32 65),(R u65 Z32 65)⟩,Z920,(R u127 Z1597 127),Z2591⟩,⟨⟨Z290,Z3963,Z290,Z290⟩,Z1076,Z1810,Z2806⟩,⟨⟨(R u11 Z528 11),Z4055,(R u11 Z528 11),(R u11 Z528 11)⟩,(R Z1233 u120 120),(R u37 Z1969 37),(R u64 Z3161 64)⟩,⟨⟨(R u11 Z741 11),(R Z4137 u120 120),(R u11 Z741 11),(R u11 Z741 11)⟩,(R u21 Z1467 21),Z2329,Z3471⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3900,(R u65 Z70 65),(R u65 Z70 65)⟩,Z945,Z1640,Z2644⟩,⟨⟨(R Z376 u136 136),Z3981,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1109 85),Z1851,(R u57 Z2923 57)⟩,⟨⟨(R Z614 u75 75),Z4073,(R Z614 u75 75),(R Z614 u75 75)⟩,Z1294,Z2034,(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩,⟨Z789,Z1513,Z2371,Z3524⟩⟩,⟨⟨⟨Z151,Z3925,Z151,Z151⟩,Z982,(R u101 (R u65 Z1698 65) 101),(R u60 Z2665 60)⟩,⟨⟨Z465,Z4019,Z465,Z465⟩,(R Z1154 u151 151),(R u101 Z1889 101),(R u121 Z2942 121)⟩,⟨⟨(R Z665 u69 69),Z4092,(R Z665 u69 69),(R Z665 u69 69)⟩,Z1341,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3318⟩,⟨Z809,Z1538,(R (R Z2457 u44 44) u176 176),Z3635⟩⟩,⟨⟨⟨Z181,Z3944,Z181,Z181⟩,Z1036,(R Z1763 u106 106),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z497,Z4037,Z497,Z497⟩,Z1190,(R u37 Z1912 37),(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨(R Z695 u142 142),(R Z4116 u106 106),(R Z695 u142 142),(R Z695 u142 142)⟩,Z1426,Z2267,Z3390⟩,⟨Z825,Z1561,Z2547,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3825,(R u1 Z39 1),(R u1 Z39 1)⟩,Z924,Z1606,Z2606⟩,⟨⟨(R Z323 u5 5),Z3967,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1081 21),Z1817,(R Z2832 u63 63)⟩,⟨⟨(R u11 Z533 11),Z4059,(R u11 Z533 11),(R u11 Z533 11)⟩,(R u57 Z1242 57),(R u37 Z1973 37),(R u64 Z3173 64)⟩,⟨⟨(R Z771 u75 75),Z4143,(R Z771 u75 75),(R Z771 u75 75)⟩,(R u85 Z1487 85),Z2340,Z3493⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3904,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,Z957,Z1649,(R u60 Z2649 60)⟩,⟨⟨Z404,Z3990,Z404,Z404⟩,Z1128,Z1867,(R u121 Z2930 121)⟩,⟨⟨Z618,Z4079,Z618,Z618⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2048,(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩,⟨Z795,Z1519,(R Z2380 u106 106),Z3553⟩⟩,⟨⟨⟨Z159,(R Z3929 u106 106),Z159,Z159⟩,Z989,Z1723,Z2677⟩,⟨⟨Z472,(R Z4023 u106 106),Z472,Z472⟩,(R u85 Z1159 85),(R u101 Z1894 101),(R u121 Z2977 121)⟩,⟨⟨(R Z670 u69 69),(R Z4096 u120 120),(R Z670 u69 69),(R Z670 u69 69)⟩,(R (R Z1363 u28 28) u155 155),Z2170,Z3323⟩,⟨Z813,Z1542,Z2479,Z3642⟩⟩,⟨⟨⟨Z185,Z3948,Z185,Z185⟩,Z1040,Z1774,Z2766⟩,⟨⟨(R Z508 u106 106),Z4041,(R Z508 u106 106),(R Z508 u106 106)⟩,Z1199,(R u101 Z1934 101),Z3105⟩,⟨⟨Z703,(R (R Z4120 u106 106) u120 120),Z703,Z703⟩,Z1434,Z2276,Z3418⟩,⟨(R u21 (R u1 Z849 1) 21),Z1582,Z2560,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3757,(R u1 Z9 1),(R u1 Z9 1)⟩,Z898,Z1587,Z2574⟩,⟨⟨Z191,Z3953,Z191,Z191⟩,(R u21 Z1050 21),Z1796,Z2796⟩,⟨⟨(R u11 Z516 11),(R Z4046 u120 120),(R u11 Z516 11),(R u11 Z516 11)⟩,Z1216,(R u101 Z1939 101),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z722,Z4128,Z722,Z722⟩,(R Z1446 u124 124),(R u37 Z2291 37),Z3430⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3870,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z930 u81 81),(R u64 Z1621 64),(R Z2618 u179 179)⟩,⟨⟨Z343,Z3972,Z343,Z343⟩,(R Z1102 u150 150),(R (R Z1839 u44 44) u164 164),(R u64 Z2861 64)⟩,⟨⟨Z602,Z4066,Z602,Z602⟩,(R u121 Z1268 121),(R u101 Z1997 101),(R Z3205 u128 128)⟩,⟨⟨Z778,(R Z4150 u120 120),Z778,Z778⟩,Z1501,Z2348,Z3501⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3916,(R u1 Z104 1),(R u1 Z104 1)⟩,Z968,(R Z1657 u128 128),(R u60 Z2656 60)⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z4001,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,(R u21 Z1133 21),(R u37 Z1875 37),(R u121 Z2935 121)⟩,⟨⟨(R Z644 u5 5),Z4084,(R Z644 u5 5),(R Z644 u5 5)⟩,Z1331,(R Z2062 u120 120),(R u64 Z3278 64)⟩,⟨Z802,Z1527,Z2400,Z3603⟩⟩,⟨⟨⟨Z174,Z3934,Z174,Z174⟩,(R (R Z1013 u28 28) u148 148),Z1735,(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z478,Z4028,Z478,Z478⟩,(R u85 Z1170 85),(R u101 (R Z1904 u69 69) 101),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z683,Z4105,Z683,Z683⟩,(R Z1391 u75 75),(R (R Z2219 u75 75) u111 111),Z3351⟩,⟨Z818,Z1547,(R (R Z2486 u111 111) u128 128),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R u65 Z23 65),(R u65 Z23 65)⟩,Z904,(R u127 Z1592 127),Z2588⟩,⟨⟨Z284,(R Z3957 u120 120),Z284,Z284⟩,(R u85 Z1062 85),Z1801,(R Z2801 u120 120)⟩,⟨⟨(R u11 Z521 11),Z4052,(R u11 Z521 11),(R u11 Z521 11)⟩,Z1225,Z1958,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u11 Z731 11),Z4134,(R u11 Z731 11),(R u11 Z731 11)⟩,(R u21 Z1456 21),(R u101 Z2320 101),Z3449⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3895,(R u65 Z67 65),(R u65 Z67 65)⟩,Z941,Z1634,Z2639⟩,⟨⟨Z353,Z3976,Z353,Z353⟩,(R u85 Z1106 85),(R (R Z1844 u44 44) u164 164),Z2875⟩,⟨⟨Z611,Z4070,Z611,Z611⟩,(R u121 Z1280 121),Z2023,Z3209⟩,⟨⟨Z785,Z4158,Z785,Z785⟩,Z1510,Z2365,Z3517⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3922,(R u65 Z130 65),(R u65 Z130 65)⟩,Z972,(R u37 (R u1 Z1672 1) 37),(R u60 Z2662 60)⟩,⟨⟨(R u65 Z450 65),Z4013,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u21 Z1143 21),(R u37 Z1882 37),(R u121 Z2939 121)⟩,⟨⟨Z651,Z4088,Z651,Z651⟩,Z1338,(R u121 Z2109 121),(R u64 (R u60 Z3283 60) 64)⟩,⟨Z806,Z1533,(R u64 Z2438 64),Z3609⟩⟩,⟨⟨⟨Z178,Z3940,Z178,Z178⟩,Z1024,Z1757,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z488,Z4034,Z488,Z488⟩,Z1187,(R u37 Z1908 37),(R u57 Z3015 57)⟩,⟨⟨Z689,Z4112,Z689,Z689⟩,Z1422,Z2254,Z3375⟩,⟨Z822,Z1554,Z2511,Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3817,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z921,(R u127 Z1598 127),Z2592⟩,⟨⟨(R Z294 u69 69),Z3964,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1077 21),Z1811,Z2813⟩,⟨⟨(R u11 Z530 11),Z4056,(R u11 Z530 11),(R u11 Z530 11)⟩,(R Z1234 u120 120),(R u37 Z1970 37),(R u64 Z3162 64)⟩,⟨⟨(R u11 Z742 11),Z4139,(R u11 Z742 11),(R u11 Z742 11)⟩,(R Z1470 u157 157),Z2330,Z3475⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3901,(R u65 Z71 65),(R u65 Z71 65)⟩,Z946,Z1643,Z2646⟩,⟨⟨(R Z377 u136 136),Z3983,(R Z377 u136 136),(R Z377 u136 136)⟩,(R u85 Z1110 85),Z1861,(R u57 Z2925 57)⟩,⟨⟨(R Z615 u75 75),Z4074,(R Z615 u75 75),(R Z615 u75 75)⟩,Z1296,Z2035,(R (R u127 Z3259 127) u128 128)⟩,⟨Z791,Z1514,Z2375,Z3525⟩⟩,⟨⟨⟨Z155,Z3926,Z155,Z155⟩,(R Z983 u81 81),(R u101 (R u65 Z1703 65) 101),Z2666⟩,⟨⟨Z466,Z4020,Z466,Z466⟩,(R u85 Z1156 85),(R u101 Z1890 101),(R u121 Z2943 121)⟩,⟨⟨(R Z666 u69 69),Z4093,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u11 Z1353 11),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3319⟩,⟨Z810,Z1539,Z2472,Z3637⟩⟩,⟨⟨⟨Z182,Z3945,Z182,Z182⟩,Z1037,Z1765,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z499,Z4038,Z499,Z499⟩,Z1193,(R u37 Z1913 37),(R u121 Z3039 121)⟩,⟨⟨Z698,(R Z4117 u106 106),Z698,Z698⟩,Z1428,(R (R Z2270 u106 106) u124 124),Z3412⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1575 u63 63),Z2548,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,Z925,Z1608,Z2610⟩,⟨⟨(R Z326 u5 5),Z3968,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1082 21),Z1818,(R u127 Z2849 127)⟩,⟨⟨Z565,Z4060,Z565,Z565⟩,(R u57 Z1245 57),(R u101 Z1985 101),(R u64 Z3174 64)⟩,⟨⟨(R (R Z772 u75 75) u111 111),(R Z4144 u120 120),(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,(R u85 Z1490 85),Z2341,Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3906,(R u1 Z91 1),(R u1 Z91 1)⟩,Z959,Z1653,Z2650⟩,⟨⟨Z405,Z3993,Z405,Z405⟩,Z1129,Z1868,(R u121 Z2931 121)⟩,⟨⟨Z621,Z4080,Z621,Z621⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2050,(R u127 (R Z3263 u111 111) 127)⟩,⟨Z796,Z1520,Z2383,Z3559⟩⟩,⟨⟨⟨Z160,Z3930,Z160,Z160⟩,Z990,Z1726,Z2683⟩,⟨⟨Z474,Z4024,Z474,Z474⟩,(R u85 Z1166 85),(R u101 Z1895 101),(R u121 Z2979 121)⟩,⟨⟨Z671,Z4099,Z671,Z671⟩,Z1368,(R u11 Z2188 11),Z3325⟩,⟨Z814,Z1543,(R (R Z2482 u111 111) u128 128),Z3645⟩⟩,⟨⟨⟨Z186,Z3949,Z186,Z186⟩,Z1041,Z1782,Z2771⟩,⟨⟨(R Z509 u106 106),Z4042,(R Z509 u106 106),(R Z509 u106 106)⟩,Z1200,(R u101 Z1935 101),(R u57 Z3111 57)⟩,⟨⟨Z709,(R Z4122 u106 106),Z709,Z709⟩,Z1437,(R u37 Z2278 37),Z3424⟩,⟨Z883,(R u127 Z1583 127),(R (R Z2562 u58 58) u178 178),Z3747⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
