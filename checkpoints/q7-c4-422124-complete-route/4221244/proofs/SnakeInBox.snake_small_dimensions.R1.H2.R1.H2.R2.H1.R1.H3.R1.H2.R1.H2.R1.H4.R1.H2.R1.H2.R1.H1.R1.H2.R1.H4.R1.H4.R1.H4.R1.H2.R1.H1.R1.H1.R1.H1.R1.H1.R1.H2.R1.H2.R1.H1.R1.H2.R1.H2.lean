import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2080858 : Store4 := (node (node (node (node (node (lf 57349) (lf 1532077) (lf 15906611405) (lf 16040845503)) (node (lf 7379454313395251101828) (lf 1532083) (lf 118211661586583) (lf 3293509)) (node (lf 10268893331) (lf 11658617006051033448476) (lf 123710025212065) (lf 10201235480)) (node (lf 319523) (lf 47834058006599) (lf 1941733) (lf 126456722931776))) (node (node (lf 4630585349) (lf 15906218149) (lf 1712209) (lf 3211529)) (node (lf 360314359609671692) (lf 134702322458773) (lf 6241869907) (lf 3293521)) (node (lf 119307817394327) (lf 4362592315) (lf 4280113054993776934948) (lf 123155772080156)) (node (lf 125905692598437) (lf 1646665) (lf 16040911055) (lf 1925187))) (node (node (lf 2617319431) (lf 16040468655) (lf 15101206729) (lf 3260709)) (node (lf 46731190509587) (lf 104465551376534) (lf 51132995575837) (lf 3342701)) (node (lf 102265051635858) (lf 4362567728) (lf 1071984270166999206) (lf 876579)) (node (lf 15503532199) (lf 8560262142083443753096) (lf 1007715) (lf 123159664394326))) (node (node (lf 22541666164741) (lf 12953460911) (lf 51132995510293) (lf 3244337)) (node (lf 99516339658901) (lf 8254906427) (lf 6376054863) (lf 105562780467216)) (node (lf 51678791516174) (lf 1859779) (lf 15638257865) (lf 13087703092)) (node (lf 101716705222821) (lf 1053962173398220994) (lf 7852564565) (lf 101716705222821)))) (node (node (node (lf 548883) (lf 4094042157) (lf 7449747535) (lf 15973728446)) (node (lf 112710479093893) (lf 33538661834789) (lf 999917878962077846) (lf 3260743)) (node (lf 14429659287) (lf 12685107381) (lf 1013431976714698912) (lf 126454038577176)) (node (lf 29140078370853) (lf 56629748359175) (lf 1941677) (lf 13423370312))) (node (node (lf 4630814725) (lf 1433647) (lf 53331750363153) (lf 3326221)) (node (lf 1543675923) (lf 9002839869819446395028) (lf 8255168603) (lf 3195229)) (node (lf 7969714099905612644488) (lf 12953575611) (lf 8707908163813707907236) (lf 15771861020)) (node (lf 99517413499013) (lf 360328107062231048) (lf 15906709713) (lf 117661166649416))) (node (node (lf 4764917767) (lf 16040583343) (lf 1728595) (lf 3211559)) (node (lf 46731190542357) (lf 12953526441) (lf 14832853149) (lf 3309935)) (node (lf 51129237069845) (lf 869299194305118368) (lf 7047274597) (lf 11274838056)) (node (lf 1384489) (lf 745551) (lf 679987) (lf 15772336214))) (node (node (lf 40134926016521) (lf 12953460909) (lf 522468140014665748) (lf 3309875)) (node (lf 810733705035423890) (lf 12819341499) (lf 15101321431) (lf 117657408552976)) (node (lf 88521223381137) (lf 55531042054213) (lf 128108474212521) (lf 123157382692916)) (node (lf 8560118005452542083208) (lf 7315529805) (lf 2007221) (lf 8560118005452542083208)))) (node (node (node (lf 1597573) (lf 7315234853) (lf 5302181903) (lf 3195139)) (node (lf 3154255887) (lf 270245118056103956) (lf 119311441666201) (lf 3195211)) (node (lf 1253401) (lf 106115557073053) (lf 106993846205060452603936802) (lf 92369446043676)) (node (lf 55528088969221) (lf 98531217785703672605851654) (lf 15906480301) (lf 14362894422))) (node (node (lf 13221568645) (lf 7449485359) (lf 123709085573321) (lf 3178773)) (node (lf 14161191059) (lf 12819308695) (lf 999920078253867162) (lf 3342685)) (node (lf 7969822190145161560200) (lf 1564847) (lf 56631493189671) (lf 548899)) (node (lf 1026915284316102788) (lf 114912455614661) (lf 1071986469257216176) (lf 13422649416))) (node (node (lf 11208351879) (lf 35737416622097) (lf 6107619411) (lf 3326247)) (node (lf 46731190509573) (lf 101716973658265) (lf 1008927827197264028) (lf 3219847)) (node (lf 103914654638235) (lf 1597507) (lf 7047274537) (lf 117659019165736)) (node (lf 57727112241161) (lf 1695949) (lf 2007219) (lf 15772418144))) (node (node (lf 79791760605869319544422404) (lf 12953460881) (lf 531476438915366934) (lf 3277117)) (node (lf 1677910035) (lf 1548349) (lf 1843297) (lf 85772107743256)) (node (lf 123705863938193) (lf 55531042021381) (lf 876643) (lf 15772057652)) (node (lf 483373) (lf 7315628109) (lf 7986798679) (lf 483373)))) (node (node (node (lf 106662426886276) (lf 12685025453) (lf 16040730831) (lf 3293443)) (node (lf 9346855575561) (lf 522450545680875540) (lf 119311374549144) (lf 3342667)) (node (lf 1677901832) (lf 12685058221) (lf 55531981545509) (lf 13087506460)) (node (lf 88255274378863047984037892) (lf 118210990497927) (lf 16040911023) (lf 15302418532))) (node (node (lf 13221798021) (lf 7449600047) (lf 14027432137) (lf 3244315)) (node (lf 1220629) (lf 104465954128038) (lf 51133398294557) (lf 3342691)) (node (lf 10404369013426366930962) (lf 35738289143856) (lf 4353900032388126785574) (lf 14362001443)) (node (lf 10846892702916925472774) (lf 7969930299079227113608) (lf 958563) (lf 15301640276))) (node (node (lf 1122313) (lf 35737416572945) (lf 14430134419) (lf 3260715)) (node (lf 83418980840616371454885892) (lf 4094124083) (lf 53332690001999) (lf 83572547584016)) (node (lf 1812127759) (lf 811075) (lf 7047028777) (lf 11275165736)) (node (lf 468396903785332744) (lf 1794255) (lf 134155586912434) (lf 15435915366))) (node (node (lf 110511187370117) (lf 11289668610479358230546) (lf 122610110881991) (lf 3178821)) (node (lf 47830433718279) (lf 35738221977629) (lf 6510329948) (lf 105563317338136)) (node (lf 123708011454609) (lf 918844288368394372) (lf 1925347) (lf 12885590080)) (node (lf 876591) (lf 15906513101) (lf 16376496316) (lf 876591))))) (node (node (node (node (lf 155653) (lf 128655344124076) (lf 1695823) (lf 1949918)) (node (lf 9887797121270329483268) (lf 1466515) (lf 999917878962176198) (lf 3342661)) (node (lf 118207768879251) (lf 106115557187741) (lf 1013431976714764496) (lf 117657945423896)) (node (lf 417827) (lf 56630151028807) (lf 15906676941) (lf 12885778496))) (node (node (lf 1409392645) (lf 15906349229) (lf 53331750412361) (lf 3326217)) (node (lf 360314359609671688) (lf 6936804533563976614036) (lf 8255152219) (lf 3342673)) (node (lf 88520954912905) (lf 4362592303) (lf 4280131071041755185188) (lf 125354795368476)) (node (lf 99517145063557) (lf 44535120453701) (lf 16040911023) (lf 1597547))) (node (node (lf 4764803079) (lf 12819226791) (lf 123709085524113) (lf 3309861)) (node (lf 46732801122323) (lf 12953526453) (lf 12839366271999406604316) (lf 3211631)) (node (lf 119859250946194) (lf 106115691421873) (lf 1044962122311188646) (lf 1925155)) (node (lf 15503581351) (lf 647245) (lf 1007667) (lf 125358687682646))) (node (node (lf 40133852209157) (lf 11879702673) (lf 522468140014780484) (lf 3326257)) (node (lf 99516071190661) (lf 3959840795) (lf 123710025195735) (lf 9664225296)) (node (lf 51681207468054) (lf 1613893) (lf 15638257833) (lf 109963242962996)) (node (lf 6789194545579406164104) (lf 1679437) (lf 7852564533) (lf 6789194545579406164104)))) (node (node (node (lf 9518817198302440767492) (lf 7315267629) (lf 5436465167) (lf 15973728446)) (node (lf 112711552835717) (lf 33538661834773) (lf 999917328870719638) (lf 3293511)) (node (lf 14429642899) (lf 12685107357) (lf 1013431976446263456) (lf 10201423896)) (node (lf 55528357437477) (lf 56630687948871) (lf 15906480301) (lf 688195))) (node (node (lf 9463472261) (lf 3288719399) (lf 12396644407632502292552) (lf 3244303)) (node (lf 3422724115) (lf 9002857884217955877012) (lf 8255135771) (lf 3244381)) (node (lf 7969822190145161576596) (lf 1581247) (lf 9003074083391570215076) (lf 11274616867)) (node (lf 125906229502117) (lf 468414498119122952) (lf 15906513073) (lf 123158724870216))) (node (node (lf 4765048839) (lf 1450033) (lf 5839167571) (lf 3227943)) (node (lf 29138736029701) (lf 12953526425) (lf 15101305037) (lf 3342703)) (node (lf 51129237020685) (lf 869299194305052832) (lf 57731273498697) (lf 13087604776)) (node (lf 26940786663461) (lf 876623) (lf 4501537042519412064306) (lf 125359358771296))) (node (node (lf 40134926082057) (lf 11879686289) (lf 1761367) (lf 3178813)) (node (lf 810733704834072708) (lf 12685107355) (lf 15101321423) (lf 125353990062096)) (node (lf 106113677893785) (lf 46734143692805) (lf 15638012073) (lf 125356405981236)) (node (lf 8560118009301034123400) (lf 6241755205) (lf 16443547829) (lf 8560118009301034123400)))) (node (node (node (lf 1204359) (lf 7315365933) (lf 7449862223) (lf 3227907)) (node (lf 3154239495) (lf 522450545680990244) (lf 123709622395033) (lf 3244363)) (node (lf 13745439023113) (lf 12953559213) (lf 15504023779) (lf 98966515908636)) (node (lf 55528894341157) (lf 118211393167559) (lf 1957999) (lf 15033172035))) (node (node (lf 11074117765) (lf 4228243495) (lf 14027448521) (lf 3195157)) (node (lf 10403111059) (lf 12416508055) (lf 1810525) (lf 3318163)) (node (lf 3959660571) (lf 1581121) (lf 4353927054535982596166) (lf 1597475)) (node (lf 1368103) (lf 110514274869385) (lf 130857723101360) (lf 15772221512))) (node (node (lf 11208417415) (lf 35737416605737) (lf 5839151123) (lf 3162411)) (node (lf 46732801187861) (lf 106115288604825) (lf 1826911) (lf 3277179)) (node (lf 8117288054694580748428) (lf 565315) (lf 7047258185) (lf 123156577386536)) (node (lf 26940786647049) (lf 1679555) (lf 1859795) (lf 126459138850916))) (node (node (lf 92919001325703) (lf 1466419) (lf 531472590289027094) (lf 3326269)) (node (lf 47830433718291) (lf 35738222026805) (lf 53332690051153) (lf 10200834072)) (node (lf 123708011454621) (lf 97926090784102505085681668) (lf 1007723) (lf 12885450816)) (node (lf 876589) (lf 6241755149) (lf 8255135803) (lf 876589)))) (node (node (node (lf 1089541) (lf 15906250925) (lf 14966972615) (lf 3326211)) (node (lf 26939175854089) (lf 103916265447589) (lf 123159866572952) (lf 3178833)) (node (lf 1677885448) (lf 12685058205) (lf 59930162274341) (lf 109961632350236)) (node (lf 88255274414894044026257412) (lf 127008023109831) (lf 1958095) (lf 15435874371))) (node (node (lf 1105927) (lf 7449468943) (lf 114912724066449) (lf 3293467)) (node (lf 15944596496403) (lf 104465954128022) (lf 53332555767885) (lf 3178861)) (node (lf 102814874558611) (lf 4362584124) (lf 4353927054535982366758) (lf 15033172003)) (node (lf 10847144907794593103878) (lf 8560226109437932765320) (lf 958547) (lf 15435874388))) (node (node (lf 22541666164743) (lf 11215908654132681342992) (lf 14698569875) (lf 3309867)) (node (lf 86321931657363) (lf 4094124059) (lf 6510338135) (lf 9663963152)) (node (lf 4228046863) (lf 1614019) (lf 15638257893) (lf 15771959336)) (node (lf 468400752277372936) (lf 1925327) (lf 958565) (lf 468400752277372936))) (node (node (lf 92919001391241) (lf 1482931) (lf 122610110881943) (lf 3195205)) (node (lf 5838659603) (lf 35738221912093) (lf 6510329936) (lf 10201096216)) (node (lf 864779649611399312) (lf 1026930679425286276) (lf 1941613) (lf 117660629778496)) (node (lf 483363) (lf 14832738501) (lf 16376365244) (lf 483363))))) (node (node (node (node (lf 155655) (lf 1417261) (lf 5436465223) (lf 1949886)) (node (lf 9887797121271134789636) (lf 12550824083) (lf 999917878962176150) (lf 3211591)) (node (lf 10268893319) (lf 12953559227) (lf 8302034753247350751392) (lf 123155503644696)) (node (lf 811043) (lf 56630687899719) (lf 15906676909) (lf 15772155968))) (node (node (lf 2483200005) (lf 15906218125) (lf 53331750412305) (lf 3195149)) (node (lf 360314359609655304) (lf 9002857885867424759972) (lf 6241869851) (lf 3195219)) (node (lf 101715631349909) (lf 1432179870104240174) (lf 9003074085041039229124) (lf 126454307012636)) (node (lf 125906229469349) (lf 40136939708425) (lf 16040960209) (lf 1925315))) (node (node (lf 2617368583) (lf 11745419407) (lf 14027399313) (lf 3326245)) (node (lf 15944596496389) (lf 12416622761) (lf 12839352759550854397980) (lf 3244399)) (node (lf 1286173) (lf 106115691421857) (lf 1071984270166769830) (lf 98967321215016)) (node (lf 15503515783) (lf 745549) (lf 811091) (lf 126458199326806))) (node (node (lf 22541666230281) (lf 106114751766697) (lf 522468140014780436) (lf 3195187)) (node (lf 99516339626117) (lf 8254873627) (lf 15101321435) (lf 13087408144)) (node (lf 51681207468046) (lf 46734412161093) (lf 15638241481) (lf 12080283700)) (node (lf 8560118009301034123428) (lf 5436448837) (lf 7852433461) (lf 8560118009301034123428)))) (node (node (node (lf 1106053) (lf 4094009381) (lf 6375989319) (lf 3162371)) (node (lf 1171471) (lf 29140480991253) (lf 123709622509769) (lf 3342663)) (node (lf 14429642887) (lf 106115557138589) (lf 1013430876934635680) (lf 15771828248)) (node (lf 29139809902597) (lf 56630687883271) (lf 15906676941) (lf 1597524))) (node (node (lf 10000343173) (lf 4228259887) (lf 12396576851988690042896) (lf 3293455)) (node (lf 3422740499) (lf 9002857885867424645268) (lf 4501428942933745877018) (lf 3277149)) (node (lf 7969822186296669536392) (lf 12953575599) (lf 9003074085041038983332) (lf 12080021539)) (node (lf 125906229436549) (lf 468418346611163144) (lf 130857723298000) (lf 125357748158536))) (node (node (lf 11208302727) (lf 35737416622121) (lf 6107603027) (lf 3260711)) (node (lf 46730922074117) (lf 12416524441) (lf 15101304989) (lf 3252619)) (node (lf 414364153013288972) (lf 869299194036617376) (lf 57731273498665) (lf 109962437656616)) (node (lf 22542605918217) (lf 876635) (lf 2007267) (lf 126458870415456))) (node (node (lf 79791760533807327459983364) (lf 12953460905) (lf 531476438915366982) (lf 3195197)) (node (lf 810733705035423876) (lf 12819325083) (lf 14967070935) (lf 126453501706256)) (node (lf 123705863938201) (lf 55530236715013) (lf 893035) (lf 126455917625396)) (node (lf 8560118009301034107016) (lf 7315497029) (lf 974951) (lf 8560118009301034107016)))) (node (node (node (lf 1597575) (lf 3984766962290204639244) (lf 6375989263) (lf 3252619)) (node (lf 9961593105863934074886) (lf 522450545680990228) (lf 123159866687688) (lf 3260747)) (node (lf 1677901844) (lf 12953559197) (lf 1053968771944571074) (lf 105563585773596)) (node (lf 55528894275589) (lf 127007486189767) (lf 1648378493627121710) (lf 15033983072))) (node (node (lf 11074183301) (lf 3154436111) (lf 15101206735) (lf 3277077)) (node (lf 14161207443) (lf 12819259543) (lf 53332555817045) (lf 3162467)) (node (lf 6107144219) (lf 35738356260913) (lf 4353927054535982596134) (lf 13422362659)) (node (lf 56628003282983) (lf 114912455598217) (lf 130857454665904) (lf 14362001492))) (node (node (lf 13355901063) (lf 26941055115281) (lf 102157552558725185994768402) (lf 3195179)) (node (lf 46732801122309) (lf 864792845361676440) (lf 53332690034775) (lf 3309947)) (node (lf 8117414157133615939724) (lf 581699) (lf 7047258153) (lf 125355600674856)) (node (lf 216195324652584968) (lf 1925325) (lf 1859763) (lf 15301697636))) (node (node (lf 110511187370119) (lf 3959857203) (lf 531476438915268630) (lf 3244351)) (node (lf 1677910023) (lf 35738222026781) (lf 53332622934096) (lf 92369177608216)) (node (lf 123705863905425) (lf 97926681079912863791333380) (lf 1941739) (lf 13087801408)) (node (lf 385059) (lf 14027432133) (lf 1702428286225432634) (lf 385059)))) (node (node (node (lf 1409359877) (lf 12684992677) (lf 16040714439) (lf 3350935)) (node (lf 44533509398537) (lf 103916265447573) (lf 1794139) (lf 3211601)) (node (lf 88520954929301) (lf 12684992669) (lf 4280131071041755430980) (lf 10469670940)) (node (lf 99517413531813) (lf 8486430125394151096454) (lf 1958063) (lf 15436636262))) (node (node (lf 1006706695) (lf 11879702695) (lf 15101206733) (lf 3178789)) (node (lf 29138736029715) (lf 101167016493206) (lf 53332555767837) (lf 3195245)) (node (lf 120407060603027) (lf 35738289143856) (lf 4353927053985891008550) (lf 15301640227)) (node (lf 11745435815) (lf 8560262138234951729288) (lf 958515) (lf 876628))) (node (node (lf 40133852209159) (lf 106114751783081) (lf 981902380672499858) (lf 3326251)) (node (lf 99516071190675) (lf 8254890043) (lf 6510338127) (lf 92368640737296)) (node (lf 6375858199) (lf 1630403) (lf 128108608659657) (lf 105565196386356)) (node (lf 468400752277356552) (lf 1794243) (lf 958549) (lf 468400752277356552))) (node (node (lf 110511187435657) (lf 12550840499) (lf 119311441649815) (lf 3227973)) (node (lf 5838659591) (lf 33538661785629) (lf 6510313552) (lf 13087473688)) (node (lf 1008911880453062800) (lf 1026932878448541828) (lf 1639370194860933196) (lf 123158187999296)) (node (lf 876603) (lf 15906480325) (lf 15839494332) (lf 876603))))) (node (node (node (node (lf 286727) (lf 3288703013) (lf 6376005711) (lf 1818814)) (node (lf 95118293082253) (lf 1482805) (lf 972895731106496662) (lf 3227975)) (node (lf 118207768879239) (lf 103916399665309) (lf 1013431976714764448) (lf 125354526933016)) (node (lf 1351717) (lf 47833655336967) (lf 1941709) (lf 13422362691))) (node (node (lf 4630683653) (lf 8707709976289488437388) (lf 53331750395977) (lf 3244301)) (node (lf 7674638247921714299016) (lf 9002857885867424759956) (lf 6376087635) (lf 3178845)) (node (lf 6789122479188201341064) (lf 12953575611) (lf 9003074085041039229092) (lf 10469859356)) (node (lf 125905424130181) (lf 468418346611163204) (lf 16040960177) (lf 13422461000))) (node (node (lf 2617434119) (lf 16040452263) (lf 15101206673) (lf 3162407)) (node (lf 29139004497941) (lf 12416622745) (lf 15101305051) (lf 3285391)) (node (lf 33537051025429) (lf 869299194305118384) (lf 1908841) (lf 105564391079976)) (node (lf 1035923583082487942) (lf 876621) (lf 811059) (lf 14362173526))) (node (node (lf 40133852274697) (lf 11879686313) (lf 522464291522641940) (lf 3277107)) (node (lf 702645114753925252) (lf 4501284810151336230938) (lf 123710025162959) (lf 9664364560)) (node (lf 51681207435278) (lf 55530505183301) (lf 15638241449) (lf 117659824472116)) (node (lf 8560081976655523119240) (lf 6241787981) (lf 2007269) (lf 8560081976655523119240)))) (node (node (node (lf 1204357) (lf 3020201997) (lf 7449731143) (lf 3187075)) (node (lf 1140973575) (lf 33538661720085) (lf 123709622509721) (lf 3162443)) (node (lf 963853893275631750) (lf 12953559221) (lf 6913040483) (lf 10469269532)) (node (lf 55528894308389) (lf 98530627489893313900199942) (lf 15906676909) (lf 14362001475))) (node (node (lf 11074084997) (lf 3288719375) (lf 12396644407632502292496) (lf 3326223)) (node (lf 10134659219) (lf 12819308711) (lf 14967087323) (lf 3293533)) (node (lf 7969822190145161576584) (lf 1564859) (lf 1892455) (lf 12885426211)) (node (lf 810742502202318980) (lf 468418346611146760) (lf 130857723297968) (lf 126457259802696))) (node (node (lf 13355786375) (lf 26941189333009) (lf 5704933395) (lf 3309863)) (node (lf 46732801155093) (lf 106115288703129) (lf 14832738461) (lf 3187075)) (node (lf 414364153013239820) (lf 869298094524989600) (lf 7047274569) (lf 11274977320)) (node (lf 26940786663433) (lf 12175328519692063703106) (lf 2007251) (lf 15033262176))) (node (node (lf 79791760605864921497911300) (lf 11879653521) (lf 423386199232135190) (lf 3244349)) (node (lf 1237015) (lf 855787295844221082) (lf 14967038159) (lf 15771762704)) (node (lf 106113677893777) (lf 55531042086981) (lf 909419) (lf 12080472116)) (node (lf 385069) (lf 5167947789) (lf 974935) (lf 385069)))) (node (node (node (lf 1597587) (lf 11879686309) (lf 14966989007) (lf 3260675)) (node (lf 113261375774854) (lf 522446697188851732) (lf 123159866687640) (lf 3293515)) (node (lf 13745371906056) (lf 103915996946589) (lf 1876069) (lf 10469531676)) (node (lf 88253503491431971867082756) (lf 127008023060679) (lf 1958119) (lf 15301640259))) (node (node (lf 13221666949) (lf 7449468967) (lf 123709085556937) (lf 3227927)) (node (lf 7748434236364146507923) (lf 12819161239) (lf 53332555816989) (lf 3309923)) (node (lf 6107389979) (lf 35738289143856) (lf 4058752127208773959718) (lf 688163)) (node (lf 56627600613383) (lf 8560262142083443769540) (lf 129757943038128) (lf 15033172052))) (node (node (lf 13356032135) (lf 35737416605713) (lf 14698602707) (lf 3244331)) (node (lf 83417800140907063963435012) (lf 4228358203) (lf 6510338139) (lf 3342715)) (node (lf 8117414157133615890572) (lf 680003) (lf 57731139051561) (lf 126455112319016)) (node (lf 468400752277372964) (lf 1695939) (lf 1728691) (lf 15772450916))) (node (node (lf 92919001325701) (lf 3557187603) (lf 119311441748119) (lf 3350935)) (node (lf 5838675991) (lf 35738221977645) (lf 53332622934096) (lf 98966247473176)) (node (lf 123708011454617) (lf 125907840344261) (lf 1958123) (lf 109964048269376)) (node (lf 483375) (lf 14832771277) (lf 16376496348) (lf 483375)))) (node (node (node (lf 2483101701) (lf 11611185293) (lf 16040845519) (lf 3178761)) (node (lf 360297316978098184) (lf 134702591025317) (lf 6376104027) (lf 3244369)) (node (lf 119307280507029) (lf 1564735) (lf 4280131071041755430948) (lf 117658213859356)) (node (lf 95119098552453) (lf 8486466157489704943750) (lf 16040714415) (lf 876611))) (node (node (lf 1543577607) (lf 12819243183) (lf 14027432081) (lf 3227941)) (node (lf 46730922074131) (lf 104465954029718) (lf 53332555702301) (lf 3309933)) (node (lf 120409073885339) (lf 4362584112) (lf 1071984270166999238) (lf 15435874339)) (node (lf 11342766215) (lf 8560262142083443769480) (lf 974931) (lf 1925204))) (node (node (lf 40134925950983) (lf 11879702697) (lf 51132995624981) (lf 3211569)) (node (lf 86321931657349) (lf 4228341811) (lf 6376087639) (lf 98965710602256)) (node (lf 34086605471758) (lf 1728707) (lf 128108608659625) (lf 12080144436)) (node (lf 97318121824421) (lf 1925339) (lf 958517) (lf 97318121824421))) (node (node (lf 110512261243017) (lf 12148170899) (lf 122609976631495) (lf 3260741)) (node (lf 10256777027746147745798) (lf 11658630518499585654812) (lf 123710025212121) (lf 109961363914776)) (node (lf 303139) (lf 1630279) (lf 1639370194860736556) (lf 125357211287616)) (node (lf 10994736881380318609442) (lf 13758931085) (lf 134156258083004) (lf 10994736881380318609442))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11b22fac5730be9 0x136423647db870a 0x174415647dd8716 0x9ec15d42a38546) (w 0x1f8622584708fbf 0xca6194832d0405 0x11be23a85bf08dd 0x33c14a447589b6)) (q (w 0x1f9606781148fc7 0xcc430282470581 0x17f4185831d0406 0x14a42e6852c8fcf) (w 0x14b62ea85408a53 0x54c0ab82eb0285 0x1756225846482a7 0x193223ac0f708e9))) (q (q (w 0x16043b5464d8d8e 0x1fae2c087b88fd3 0xb3e16882cf0e8d 0x11b2168c50f0a65) (w 0x17a42fd47ed8896 0x17ea3f8c30f0fdf 0x165c30247f38632 0x14823fbc32b0feb)) (q (w 0x15a438347f98b8a 0x1ff62c085248ff7 0x1ffe16582cd0e8d 0x1ffc37a82c90df1) (w 0x200e0e085429003 0x11a2402c397090d 0x124c3be44698bba 0xe6424448078eee)))) (q (q (q (w 0x1fb62f787ec9013 0x80a404c4e91011 0x1104286480b84ca 0x1c6c2498720901b) (w 0xa642de8290901f 0xa662c085fc8523 0x17f22dec5d10bf1 0xb4c3a247eb8fd6)) (q (w 0x1d92167c2cf0eba 0x1acc34b48118bd2 0x204e0ff83cf0cb6 0xaf240ac59d0405) (w 0x9b41a34817837e 0x206e1cc80189033 0x160440ec59d0b5d 0x208618f82ba903f))) (q (q (w 0x19760ff861d0cb9 0x1482411c1bf057d 0xc6c3f748258b8e 0xcc42c48202904f) (w 0xc7c19f4829865e 0x18de36686369057 0x20b616382cd0e89 0xefa417c2cd0e21)) (q (w 0x80a418c3bd07ea 0xb343ac4833842e 0x20de2c385fc906b 0x112c2334839899e) (w 0x20f618d82a69077 0x80a41fc1bd057d 0x5dc3ae4841865e 0xd7440d48438ed2))))) (q (q (q (q (w 0x5b40b5877c9037 0x211e2bd85fc908b 0xaf241dc5dd1075 0x132c28148498bae) (w 0x1724233484b887a 0x196e32d81fe909b 0x17da427c4cd104d 0x1f9e3f388518ba2)) (q (w 0x4f622d813d0961 0x116e2c482670b6d 0x20f613d85e91079 0x214e0b58315069d) (w 0x4b242ac07d0251 0x37c09848578172 0x216e2e4829490b3 0x195c42ec6cd0c25))) (q (q (w 0xc64101485f8016 0x218e15388618612 0xf3c005885d0d25 0x2196366869290bb) (w 0x80a433c2f10679 0x186a434c30b063a 0x171428e461b8c3a 0x63c0eb461d88c6)) (q (w 0x21b6140820290d7 0x1192072c0e51079 0x179425e886f81a6 0x63c2ab852090e3) (w 0x1dfc1b4877690e7 0x21de077811890eb 0x1c4a43cc36908c5 0x108427e487b8192)))) (q (q (q (w 0x1854309800a90fb 0x90c11e83468c27 0x1c8c1b4871a8c2b 0xa5c2e4846490ff) (w 0x220e2ab83aa9103 0x1762442c0650231 0x1ac441488788ae 0x1d8c1b4876a9107)) (q (w 0x222e07781149113 0xa92446c03906f5 0x217c0ff488f84f6 0x195e32b81fe90bf) (w 0x80a349c693079d 0xa5a183c317060e 0xa9a18bc5e5109a 0x33c14b4891843a))) (q (q (w 0x33c43d48938bca 0x183c306800a90f7 0x183e25e84648c1b 0x224a44ac4bd09f1) (w 0x13e244bc17f0306 0x2e408a489989a6 0x218e13d88629137 0x121244ec0cb0235)) (q (w 0x2f408a489f89a6 0x228e13982ba9143 0x21c2452c1c10e8d 0x2e423248a78896) (w 0x22ae197860a9153 0xd02456c0ef08e5 0x2d422e48af84b2 0x11762e3851e816b)))))) (q (q (q (q (q (w 0xfe42d748b1852e 0x91404b43f98b6a 0x1e9405a85d8812f 0x14ca05ac3df0af2) (w 0x17e2122c4730b8a 0x4d4409421b8436 0x116424347a58266 0x13a430348b38216)) (q (w 0x80a45bc32b116b 0x119a181c3030622 0x22e63bf88750bc2 0x1a7433dc6d10cf5) (w 0x9f40d882a49177 0x15c15e42018402 0x144c2a048bd80aa 0x23060d98534917f))) (q (q (w 0x38c098802f0551 0x132c21b850c9187 0x112c4448466918b 0x139c28548c78742) (w 0x1e442c48c9886a 0x6cc07782bc90b3 0x15642a887ae9197 0x233e2c085f8919b)) (q (w 0x20ca468c38508e5 0xab413e8833847e 0x1f82156c34f054e 0x90430248d38bde) (w 0x235e194834d11ab 0x122230dc61b0015 0x156c2a148d989d2 0xcc442048db8a26)))) (q (q (q (w 0x17ac0d682a89083 0x237e12382b891bb 0xaf2470c3310c0a 0x238e13d87df0486) (w 0xaa2472c50f0a69 0x13a424248919122 0x23a642087de91cf 0xe14475c50f0a71)) (q (w 0xcac3ef48ed8be2 0x9ec470886091df 0xc4c182820291e3 0x14fa46ac8d511e7) (w 0xc7c30348f58a26 0xf3c432867c91ef 0x15d42fc486586ea 0xab61878349055a))) (q (q (w 0xce019821f0361 0xe7a028c051012d 0xd741ce409786ba 0xe761b08514843f) (w 0xde21bec35b06f9 0xd6c1bd437986b6 0xe7e1ad888c86f7 0x15f228ac2c311dd)) (q (w 0x15b42bf457d8ada 0x6e60c081b88aff 0x9e20ddc1810375 0xd5c22a42798306) (w 0xdd61a9837488ab 0xe421c7c355071d 0x5fc0cb439186aa 0x16562b78594832f))))) (q (q (q (q (w 0x14421b9c35306e5 0x5fc0cc45118ae2 0x66e0bf819a8333 0x20223f9c5e90fe5) (w 0x152c4764809891a 0x1f6e2f887da911b 0x21ca3eec5f10fb9 0xc6410d48738bc6)) (q (w 0x218e2f488628437 0x2a468c5f111a1 0x184400546198c32 0x2e30b800a8c23) (w 0x7fa30bc65303fd 0x19640ff46538caa 0x1956333827883ff 0x9e232cc66504f1))) (q (q (w 0x1a3c1e742798cd2 0x199e34883ce8ccb 0xf3a334c695079d 0x1a641e7468f8d2e) (w 0x11563528454879f 0x1442348c6b90a21 0x1ad428846958d6e 0x1a5e36985f48a23)) (q (w 0x17d234cc6d70be9 0x1b3c32345f58daa 0x185e36786168c8f 0x1442332c6cf0cc9) (w 0x1b4431245118d9e 0x18ce36886328c4b 0x1aa2336c6d10cd9 0x1b4435e46a58da2)))) (q (q (q (w 0x184636886108d53 0x1962329c6d10ca5 0x1b4433346598da2 0x115636884548ccf) (w 0x192a31fc6cd0c7d 0x1b3433e464b8d9a 0x1a1e36686868cfb 0x19fa320c6c70c81)) (q (w 0x1b1c344467f8d8e 0x2e363800a8d13 0x19a20ffc6c703fd 0x1acc31646698d8e) (w 0x18ee359863a8c5b 0x1a2a340c6b30d01 0x1acc350468b8d66 0x1abe35986ae8d43))) (q (q (w 0x1a3a30cc6b30c31 0x19dc317468f8d66 0x191633b86448c5f 0x188a328c6770ca1) (w 0x19dc33946238cee 0x18a633b86288ce7 0x62331c6770cc5 0xd7c00c43d787ae)) (q (w 0xd6e1ad801886bf 0x6233bc7330031 0xd4400c46b38f46 0xd761ae801886a3) (w 0x621b0c3610031 0xf7400c43d387a6 0x1ad63a5801887bb 0x6235bc7990031))))))) (q (q (q (q (q (q (w 0x1e3400c46b98f12 0x1b1e3ba80188d7b 0x62366c7910031 0x1bf400c46cf8f3a) (w 0x1b4e3ca80188da3 0x6236ac7610031 0x1c6400c46d78dca 0x5e00b83e08033)) (q (w 0xf82008c01107c1 0x6143484015802a 0x1a460c2869487c3 0x86a288c1850a21) (w 0xd0c46a421b8bd2 0x1a560c788b08687 0x1b9608281010d8d 0xa4a37ec18f0a45))) (q (q (w 0x1cce0c78719904a 0x1d2e2ac85550f59 0x1d8613b827510bd 0x1dd61488295031a) (w 0xaa4448802f0361 0x1cce2f187328f13 0x1e362f385810bed 0x1e462c1843d0b59)) (q (w 0x1e5627284eb0029 0xd023ccc8410575 0x34c233479d85f2 0x11042b583be8f47) (w 0x17742ed87b8904b 0x82c1f688129163 0x235628f85210ada 0x23b63b183850ed9)))) (q (q (q (w 0x158c477c5970b5d 0x9ec0d182a891f3 0x10d428148fb8bd2 0x177c3b548fd89d6) (w 0xcbc41948ff8bb6 0x14b40f581e90572 0x14b60e085970ac6 0x24062cb81c10a81)) (q (w 0xa4a481c5670a26 0xd32482c18f0bc6 0xd244798343065a 0x241e01a82a48687) (w 0x80c100c20104fa 0xd3c1a4821b047e 0x113442e421b855a 0x32408d42ad889e))) (q (q (w 0x242e02d82ac9213 0xa52486c4d30915 0x6dc42f490f909a 0x17a410d485f836a) (w 0xcac303421b861e 0x9f410082a69223 0x9f6062811a8403 0xdf2489c4d709f1)) (q (w 0x134c301491587f6 0x75a48cc593122f 0x242a48dc18102fe 0x32408d846500c2) (w 0x2e4233490b897a 0x247e25a8462923b 0x232e0eb88cb0229 0x211a490c57b0bf1))))) (q (q (q (q (w 0x248428e49238966 0x24961a983590f2e 0x2fc493c0f10229 0x244e25a89129253) (w 0x2e4495c1870555 0x1484497c27b125b 0xd4c1ac879708ce 0x7fc338493186ae)) (q (w 0x2c31a41ff8602 0x147c0c883728c6b 0x232a338c5db0a3a 0x223c15381870172) (w 0xd02465c27b0586 0x10042fd493385f6 0x24de05d8618926b 0x4400a80170d8d))) (q (q (w 0x24ee1b483ae9273 0x12cc232493d80d6 0x250616182ba927f 0x250e02d80f50231) (w 0x1cf24a2c0ef0a29 0x251e0bf81850a3e 0x14841618187111d 0x25261a983590f2e)) (q (w 0x13ea0a1c14302a9 0xcac305415589ba 0x148c03083729297 0xd4c231494d83ba) (w 0x11c306494f86ae 0x146c08c81d90302 0x118c03280cd017e 0x1a84226842d08ca)))) (q (q (q (w 0x15fc35d86bf0cca 0x13f427c83e9080e 0x82c28dc56d129e 0x16ca4a8c3a10bb6) (w 0x7e412d49538b26 0x244c332495583e6 0x1a6c351866312aa 0x20f24abc333085a)) (q (w 0x3d442e49598586 0x1624194860692b7 0x2e44ac495d8bf2 0xdbc4ab80650236) (w 0x2e408d4957880e 0x9ec0c381d30556 0x7e42b888d512b3 0x257e34e866703fa))) (q (q (w 0x764495c27b1255 0x2fc1e7861b008e 0x46c08c87830172 0x257c216806504b2) (w 0x258e13d82aa92c3 0x16c08c804703b1 0x255c489896092cb 0x251c1d0894f0636)) (q (w 0x254430e837106de 0x13f427c84070bd2 0x244c4af49678bb6 0x25a618785e912bf) (w 0x46c064872912b9 0xc3c4b4842d00ca 0x25a620384d30bd2 0x1c9c04180c9029d)))))) (q (q (q (q (q (w 0x1a74312866703e6 0x32438a4083885a 0x53e03282590236 0x253c4b082f10105) (w 0x259c4b48913029e 0x17a427e84f9080e 0xdbc4a383a1129e 0x176c4a8861d06e2)) (q (w 0x1a7448986668107 0x18964a28118829f 0x197a0a7c14f0859 0x197e12d857f0d52) (w 0x251633286bb0afd 0x25462b6820b07d2 0x253c30e836912ad 0x255e27c84fd0bb6))) (q (q (w 0x255c1b4836f12d1 0xc3c49089470c3a 0x13e427e85db129e 0x113443c49218bd2) (w 0x253c10589510a36 0x146e27e84f9080e 0x964216831b12bd 0x1c6c2f4892110ea)) (q (w 0x13e4203836f1216 0x1ec44a7894709fa 0x176c28d861d06d2 0x1840ec40838106) (w 0x242e2b689448a37 0x9c29149218416 0x10b4332869a928b 0x199c1ac867092af)))) (q (q (q (w 0x257e216869d0cf6 0x257c351866312a9 0x82c2bf4663885a 0x255426b866292ab) (w 0x101c216869d0d52 0x148a331c3330742 0x198c1f283e912b2 0x198e18785e90bb6)) (q (w 0x9c1b9861b0d05 0xb0c153495986a6 0x46c05c896184f6 0x13e4187866300ca) (w 0x19c2331c5e909fa 0x1aa44aa895f0ae2 0x259e216869d0cf6 0x259a4b4c5970c05))) (q (q (w 0x25ae1d0840709ae 0x1de44b6c15d0675 0x9ec05c82ab05e2 0x61c0e9811b0232) (w 0x25ac1f283e90a46 0x46a4b5c5e90bb6 0x9643bc496f804e 0x13f4041866312d6)) (q (w 0xf944b3466389f2 0x46c4a8852300d6 0x223c05c84d7030e 0x176c4a482c312c2) (w 0x252618785e9080e 0x259e1aa83531105 0x252421487b312b9 0x13e426984fd061e))))) (q (q (q (q (w 0x15c428f49498bd2 0x82c26b890a92d7 0xdb442e497192ce 0x61c28f85230ae2) (w 0x3d419d82f112c6 0x21821b6c5e902ba 0xdb24b9c577048e 0x25c44a3877909ae)) (q (w 0x46c08c80b90152 0x1e9c035842712ce 0x198c4a484070bb6 0x20e27e84f90106) (w 0x7621b6c50f0b95 0x10b2331c18102fe 0x165c2d949498d42 0x14dc28e879b0af6))) (q (q (w 0x14de1aa835306b2 0x36245dc8bb0859 0x12429c46358c6a 0x8c411588e492cf) (w 0x184066811a92e3 0x25de287851e92eb 0xdbc15649798bb6 0x25ee4a7846508d2)) (q (w 0x25f6161830f0545 0x25762f4830f12b9 0x14ca4bfc7430e5e 0x260620684138826) (w 0x186a4b7c06112dd 0x64408d81190152 0xc3c4b0498383a6 0xcac1a349858bd2)))) (q (q (q (w 0x259e0238966930f 0x14724c4c3e506e5 0x4e40b2498b8a1e 0x263e03581d8931b) (w 0x146a4a2c1911289 0x1aec360860d1306 0x17a443082aa8a37 0x25f613d897d0f0a)) (q (w 0x1dcc2f4830f1249 0x17a4187888e924b 0x14543bc49838586 0x167419886049323) (w 0x17e24bec97d1327 0xa7c3c288299052 0xb0415e82c30536 0xfc4485429b84f6))) (q (q (w 0x235428f81f1053f 0xfac1f88522932b 0x2fc05d84c4932f 0x19a430986ad1333) (w 0x82c32f499b8d26 0x26760a580848cbf 0x176c33884610a39 0x267e1f889208ce3)) (q (w 0x15b44aa865d0d81 0x12d425b80d89343 0x18a44ce809e81b3 0x248432f86c1082a) (w 0x18a624f83f112aa 0x18d24cec7f10f05 0x2a425d84bf01ea 0x12fc26e895a897f)))))))) (q (q (q (q (q (q (q (w 0x64408c811b0152 0x12cc4ce828703a6 0x25144ad44bf893e 0x256e054849f133e) (w 0x18a432f8023013d 0x18a623089588047 0x18a4291820b0045 0x256c2068415075a)) (q (w 0x265c08c811b0152 0x266c493861a8047 0x137420ac49f079e 0x2674011895b80c2) (w 0x265c4b284f30966 0x762011c5db097e 0x265c011822b12b6 0x26742ed84bf12ca))) (q (q (w 0x134c4bf89250966 0xa7447840238bb6 0x14543c285e90bf6 0x8bc0b3429d92fa) (w 0xfc428e44bf845a 0x12cc43b829c89e7 0x1de243bc18703a6 0x256e25a8925930a)) (q (w 0x256c4cd84bb1249 0x454030805b0172 0x1aac26249258232 0x18a41b980bb0cfa) (w 0x197c291462988c2 0xf0c1e48629097e 0x1ac030805b00ca 0x176c08c8115124a)))) (q (q (q (w 0x264225fc4b3133a 0x12ec4c8465f896a 0x18430d865f079e 0x3c4259899d03b2) (w 0x29a32fc0ef1286 0x14543708777088a 0x76402c806b00ca 0x92c32f840300a2)) (q (w 0x12cc14e829b0366 0x3bc14e803301de 0x21dc25981c9097e 0x1cba011c0830046) (w 0x1fc43b9429b8fe2 0x20c259829b0046 0xa6e1cb853e8047 0x259a14ec5970ac2))) (q (q (w 0x19c225fc5ed0a1e 0x3644aa86670ae2 0x1a74319867b0d52 0x25cc30240d9885a) (w 0xbc419d831f0582 0x3bc259827b0fde 0x592319c1d30232 0x195c190833b05b6)) (q (w 0x20a32fc9430c26 0x2652319c0230c66 0x265c24f84150ae2 0xdcc4aa8522882b) (w 0x2fc34e867b0d52 0x105427d80d9085a 0x4542ed899712ca 0x36608c806100d6))))) (q (q (q (q (w 0x1afc28d86af1331 0xf24314852312aa 0x1ac03081cf01b2 0x265c4b28119022a) (w 0x12d433340d98bb6 0x148c28f89890ae2 0x1a7433d86a912aa 0x6ea1b9c997085a)) (q (w 0x1b04324895512f2 0x46c054861b0c22 0xdcc27d451b83b2 0x17b44754373882a) (w 0x18a6178833a882b 0x13ec20580f10cbd 0x1ac1b983cb09ba 0x265c4b282530a36))) (q (q (w 0x96412680d90bb6 0x191c0dd40d9850e 0x255428783738d76 0x25bc0ec85230a42) (w 0x25944cb80d900c2 0x93404185db0c66 0x15ec2fb40238046 0x146e4a380d98bd2)) (q (w 0xd4c1ac80d90a39 0x12cc2ed851b0046 0x15b44b540238106 0x36613d89408107) (w 0x197c28dc40b09f5 0x3c430d83cf09ba 0x191e035811a8c67 0x6c2338c22f1319)))) (q (q (q (w 0x46a33dc5fd0b12 0x1aa602d8965125a 0x1e5c39e87d50c65 0x137432f463392ea) (w 0x111401980a7011a 0x266c05f87ad0556 0x45402c806b0172 0x25d435486330232)) (q (w 0x96412682530dd6 0x1cf43ea824b0392 0x12d425d85e90f2e 0x9ec25e87230636) (w 0x260c072867a811b 0x724046877f0586 0x12f4391831b0966 0x181a046c0230f72))) (q (q (w 0x57419d82f11052 0x3962f484d30fae 0xe5c1dd803906f9 0x171429c87d30ac2) (w 0xc6c23182ab0b7e 0xe3c1f183e50bd2 0x1c8c34f868d085a 0x3243d686130c36)) (q (w 0x16c0e780b9017e 0x46408a805900d6 0x1e5c39e827b01ca 0x25d4203842104b2) (w 0x13e427e87b90bba 0x5c00a86b681cb 0x24443bf45bf8022 0x39427c84d30c67)))))) (q (q (q (q (q (w 0x1a0a011c023011a 0x2364a681bb0ca2 0x3960c8806103b9 0x186418080bb124d) (w 0x197e30b865b0cd6 0x265c4bc806b0119 0x62c10981d703ba 0x246c2ed89430cbe)) (q (w 0x3941a0833f05ae 0x197e2f688e4811b 0x23233dc323067d 0xa1c3de867b0f16) (w 0x19240788610811b 0x118408a89650376 0x84c0eb852312f2 0x246c2ed81ff0316))) (q (q (w 0x1aae25e80e505ae 0x118435489270c19 0x14742f4827b0cd6 0x15b40f985710602) (w 0x246c2ed82870d56 0x12f407282d705e2 0x1aae2f489308d53 0x1aa235dc5610775)) (q (w 0xbc42ed86ab0646 0x8c0468341067e 0x17a418788ca811b 0x23401187790d53) (w 0x1b862cb85448d57 0x20a608d892f03b9 0x12f425988270e29 0x1aac04680230d52)))) (q (q (q (w 0x134c47b833e811b 0x452354c77909f2 0x8c35446ab82ba 0x1e1449c46a9811a) (w 0x2fc309869e90ef 0x16c032897b085a 0xfa430e48cb929e 0x19b418048eb87ca)) (q (w 0x7cc3c1869d0682 0x194465842d03fa 0xc6c38a48cb8bb6 0x20a41788341124b) (w 0x20a64ba82871196 0x194309869f0859 0x46c227805b1197 0x23ac41480c908ca))) (q (q (w 0x253c27e84f9080e 0x20a62ed891b12ea 0x118c2b680470559 0x187408c81db129e) (w 0x176c1d788eb0846 0x7740bf811b019a 0x1dca493c06b06d2 0xf9445d492d867e)) (q (w 0x254c29b48bb9312 0x1b8c2908271039a 0x1a742bd866706b2 0x19445d842d12be) (w 0x147229bc4210bb6 0x260a34ec56d0ae2 0xfa4291892f830e 0x19445d869d0a6e))))) (q (q (q (q (w 0x39426b86250bb6 0x39627e84f9080e 0x1aa4072806b0c49 0x180a072c08d0046) (w 0x17a441443e98b36 0x16242fc44d7924e 0x1aa62f483190a6f 0x394046802309ad)) (q (w 0x250c49488ca89af 0x23ac20389750c4a 0x246c4a784fd09f2 0x2342ed8023124e) (w 0x80a046c4d701ca 0xbc43f740e58402 0x6cc16042018682 0x189600b835c89af))) (q (q (w 0x13e4414c4d30c0d 0xcfc18f82010966 0x8e046877f0046 0x12cc27c84d312b9) (w 0x89a100c7d70fe2 0x8a043c0870b12 0x122a011c08d0402 0x2182046c60b056e)) (q (w 0x165c3f786050486 0xe5c2a387d70dc2 0x15543a585510fa6 0x226404642018046) (w 0x1b842cb853f0ba6 0xe5c2a382010966 0x1d2c2aa85510fa6 0x167443040238046)))) (q (q (q (w 0x196a046c7ef0c06 0x1502100c24d04a6 0x1c7a45dc5990386 0x232465c4bd104e) (w 0x1f2446584f909a6 0x181a046c0230f6a 0x1aa43e488cb9082 0x23425984f909a6)) (q (w 0x5436640238046 0x2363e480170022 0x165c24585d30a7d 0x182a493c561072e) (w 0x165c3708927056e 0x1aa446542b7872e 0x39643080e4924f 0x24c613483290c09))) (q (q (w 0xfe215bc561056d 0x13e249cc5610b2e 0x25d43094941880e 0x247a4a1c9431252) (w 0x12cc27c491f889a 0x9a41308202929b 0x256e2bb860292a7 0x18924aec6a90651)) (q (w 0xef21ccc3930732 0xe72312c83106fa 0xc41db439d8af2 0x241c1534579877e) (w 0x241e2c988e49063 0x19ea13fc27f0555 0x25c419f467b84a2 0x25964a7878a92bf))))))) (q (q (q (q (q (q (w 0xe3a4b5c98109f5 0x250427e496f8096 0x102420285329283 0xe9a4b5c96b0813) (w 0x1b0c2ca497d86fe 0x6f419882b892ff 0xd4c1d387869303 0x165c2d8498986aa)) (q (w 0x26460de82b8931b 0xe5c4cac1c10dc1 0x13b424149998ad6 0x24062b18900933b) (w 0x267e1b880cd08d1 0x17e24d1c42909f5 0xcac1a149a58442 0x24c62cb89308687))) (q (q (w 0x121c273804f043d 0x160c2db49a7890a 0x26ae08484849353 0x23cc1a385a70bf1) (w 0x121a2d3c6050b3a 0x26be08489ad9092 0xc4618888d70605 0x13e246bc07506bd)) (q (w 0x224447449b189b6 0x134c44a49b384f6 0x1d342a78756936b 0x183433c8374936f) (w 0x26ee07788d29373 0x13ea4dec32b0575 0x178443c49bf89b6 0x2706289852690f3)))) (q (q (q (w 0x1f8246fc24911bd 0x6cc44649c38be2 0xcac2d349c58572 0x27264ae85a6938f) (w 0x71a4e5c4210b65 0x33c23249cd80a6 0x2746108890a939f 0x11a24e9c4410b6d)) (q (w 0x135427c49d586d2 0x2766220850a93af 0x129e24f84a708c9 0x111c1d480670dc5) (w 0xea61a983550842 0xd5441d811308e5 0x276e2f7835306ae 0x17744eec0cf08cd))) (q (q (w 0x4524efc35306ae 0x12f423449e1818e 0x1e2a4f2c0c913c7 0x177c1a9835713ba) (w 0x123428149dd8ebe 0x152428e49e78882 0x27ae223850893d3 0x1e1a4f6c7a30e2d)) (q (w 0x155429049ef8882 0x226044815293e3 0x54e1ab835508e5 0x27ce2cd84eb0c11) (w 0x27d600b801106a1 0x34c4fbc2f90529 0xd542ac83aa93f3 0x63c4f849fb86a6))))) (q (q (q (q (w 0x27c62ef835906a6 0x214a4fec3150bf9 0x12f44b2485384da 0x5dc0b587930e2e) (w 0x1ac4fd49ff8f16 0x280620a879a93f7 0x280e05c84670f15 0x28163cd88050f0d)) (q (w 0x163c2f383130bf1 0xea61d489ee940f 0x17ea4f7c4cd0bf5 0xac0944a098636) (w 0xcfa015c0df02ae 0xbb43034a0b84b2 0x120c02a8484941b 0x28460298486941f))) (q (q (w 0x2772509c0670231 0x5dc28349dd8bd2 0x285e13685b6942b 0x46a083c1071011) (w 0x13a4281480980ca 0x1e8400a89f49433 0x286e11f85b293eb 0x12c250ec0b90251)) (q (w 0xd541d54a1f89c6 0x179c4674a2186a6 0x288e22b8a0e919f 0x1e22512c4591009) (w 0xc6c467478980fe 0x10ce21985b4944f 0x280e1a983571405 0xd422cfc59f0b5d)))) (q (q (q (w 0x120a514c07300ee 0xd4c4f44a2b843e 0x13b424249e986b2 0xc7c1604a2d88ae) (w 0x28c622b8484945f 0xaf415f82811065 0x70416681e903d6 0x153c2ac879b0e92)) (q (w 0xa0c15e41e98f42 0x1e6c3a481c11452 0x269a519c54f0ab2 0xa0c22c82bd0382) (w 0xf024d3c1091452 0x136c2364a358882 0x28de2f7835706aa 0xd544564a398f1e))) (q (q (w 0xcea51dc5ef06ae 0xa3c1a04a3d863e 0x17bc0a94a3f83ba 0x1e1a520c78f02a7) (w 0xd5c2394a438926 0x3bc1aa81090f1e 0x291e2f387fc948b 0x7a2524c0b9024d)) (q (w 0x5d452441e99466 0x24b2519c6e308ce 0x49c15f89ff063e 0xb2c1a1492d8bba) (w 0x2926259878c93ff 0x1652525c5dd12ca 0x292c3c54a4d846e 0x28060e08a009497)))))) (q (q (q (q (q (w 0x27c43a44a4f8366 0xb1c166875f14a3 0x295619582be94a7 0x28162a985491409) (w 0x1e1c52bc07f14a1 0x20f402c875f1442 0x12f405c8717025a 0xd5c502896508ce)) (q (w 0x176c529810906a6 0x21a438b4a058f16 0x12cc25e857b0bfe 0xd4c3d089650a3a) (w 0x1d2252cc78b06b2 0x15242aa879b0382 0x212415d824314b2 0x42450285cf0bae))) (q (q (w 0x1c5a502c5db14a6 0x12f405c875f107a 0xd5c4b2846713e2 0x29663c585db06a6) (w 0xd5452c8a010e91 0x24b2500c1b30aa6 0x2e40c381e30496 0xa0c51484670a42)) (q (w 0x29645008749057a 0x176c1ac835306ae 0x1e1c496c5530f16 0x294c0848a050922) (w 0x292c3cb8a370f1e 0x110403f83c09403 0x154c2aa87870e92 0x28043c98a4b0f2e)))) (q (q (q (w 0x292c52b87969453 0x29461668a5094af 0x296626585910bed 0x115c30389f51082) (w 0x2364274839b0b9e 0x1e6c084848f11ce 0x1e842f785ed0f1e 0x27d21cdca010f26)) (q (w 0x180c420841d14b2 0x115c2e787a10c0e 0x11fe500879308fe 0x2362514c5471451) (w 0x424500879308fe 0x28043c9810911ce 0x295c1d5878688ff 0x28a41a9835500b2))) (q (q (w 0x1e5c528812e94af 0x1e2a528ca571496 0x29440b687170f46 0x28043c9835306ae) (w 0x28ec52587970bb6 0x142223fc47f0f1e 0x134c210871702da 0x11b44c484b301a6)) (q (w 0xd5c1aa896508ce 0x1e3c1cd85db06a6 0x1e1c2a9878b091e 0x28043c9847f0926) (w 0xaf21cdca4b0f2e 0x290c514447f8382 0x1e4c52587970aa6 0x17a415449659402))))) (q (q (q (q (w 0x280c29081871403 0x1e5c2ed835906a6 0x1d7c163827b1496 0x4b21cdc9650736) (w 0x2024b2c031006e 0x4ac1d98175134e 0x25941a888b3025a 0x26ba040c39b0212)) (q (w 0x293a026c04d009e 0x9cc14a404f86aa 0x7a62a381e88767 0x1e3c459c5ef08d9) (w 0x107c1fe89f509da 0x181c30285f709a6 0x269e1cd835706aa 0x288402c80691465))) (q (q (w 0x17741a9835703d2 0x17ac15441e98f16 0x1fc09749f584f6 0x27b60b689ec9407) (w 0x2594247892d0f25 0x1e5c1cd83a106f6 0x17bc3c781091496 0x281446c8792925b)) (q (w 0x24b43c38491072e 0x17b43c7879b0212 0x24b652587970bde 0x292c3cb84911409) (w 0x24b45224a059472 0x1e263c4812c9443 0xd543f684d30a05 0x1fb4083878e8fdb)))) (q (q (q (w 0x17a43c480dd06a2 0xdf41fa83fb0f16 0x1e4c2498a2112ca 0x9ec1cd8a4b140a) (w 0xd5c4f6812a820f 0x124c3c585dd06a6 0x1d7c5108a050f26 0xd4c1ab891d020e)) (q (w 0x2902083c78b0bba 0x344b2808101de 0x292c083837b006e 0x13c15e40818736) (w 0x1e5c3c385530242 0x292c083827b0102 0xd54456812686fb 0xdc018892d06ae))) (q (q (w 0xe6c525810706f6 0xdf40f4874887eb 0x41c3c383f50242 0x7a6040848f0f1e) (w 0x3bc38b816d024d 0x7a43af81530f46 0xd5c040848f0f1e 0xc43c585dd06a6)) (q (w 0x292c083837b006e 0x9bc37140818736 0x13c4c481e30852 0x27c43a487870aa6) (w 0xdec0188797073e 0x1e4c1cd8a4b020e 0x9ec50040318102 0xdc018875f009f))))))))) (q (q (q (q (q (q (q (q (w 0x292c083837b073e 0x20652980318736 0xce2083c4eb07d1 0xc7442041e985c2) (w 0x1e842f385fb134e 0x34c38b84630966 0xd4c040879708ce 0xb1c3af83570bca)) (q (w 0xd02018c78b0062 0x118a040c5ff05e2 0x1a84327437b9492 0xb14153437d885e) (w 0x1e3c07b84728737 0xc437d835706aa 0xb140d289f4873f 0x277418d82aa87eb))) (q (q (w 0xaae13d80310df6 0x1524350c521030e 0x1d7c1ac8a4b0f2e 0x32438b80b913be) (w 0xd5c2ee835308ce 0x1e263c580310df6 0x277c3af83590d41 0x119c06487170172)) (q (w 0x1bec1ab85dd06a6 0x20f2350c78b0062 0x1a842aa8749058a 0x1c5c05c89df0ebe) (w 0x17741a984670192 0x1e2c01886fb06ae 0xd4409d82ee8d43 0xabc0d581ad0406)))) (q (q (q (w 0x71418388630556 0x15741cb85430386 0xfd43a489fb0f0e 0x1e6c35087970a26) (w 0x2e406487170f12 0x277c3af827b08ce 0x1e841cf878b0bba 0xc437d835306ae)) (q (w 0xc44fd86fa8277 0xaae1868716838b 0x8a157c9f10f2d 0xa743c987490a26) (w 0xc437d848d1332 0x11f415e430d8f1e 0x7042b182c50a8a 0xc343c381c50e92))) (q (q (w 0x165c2f7878f04f6 0xc3609d85ed0f36 0x158c2a284790c05 0x1e3c0e287490382) (w 0x17b43cd85970bde 0x144c15741c58276 0x1e1c4cc829d0e92 0x1e6c186875f038a)) (q (w 0x4ec2f785ed0f1e 0x4400b86bc8277 0x202a0e2c7bf002a 0x112c23942af84ba) (w 0xfc424f83ce861b 0x11e601c81ae873f 0x14cc29c82370371 0x150e289880288fb))))) (q (q (q (q (w 0x1a8606180d50c35 0x4400a80170da1 0x115c50f47878e1a 0x10dc00a4789898e) (w 0x210430244318862 0x88c1748202886f 0xa523cbc5fb0bee 0x115c4ce47618ec2)) (q (w 0x17bc07b84708f37 0x123c24447a18896 0x157c2a144898212 0xcac18883488a87) (w 0x10141c843118596 0x1e8e34785f48abf 0x13e4489840507ce 0x17742e5846d137e))) (q (q (w 0x7ec0c281830896 0x136c2f787410e62 0x1cac1fa873c83f7 0x121a1fac5510a92) (w 0x6044c747318212 0x43440b474182fe 0x200e27484888fdb 0x6140bf83690a41)) (q (w 0x1aa446780e49017 0x9ec3a188f111c2 0x205e16380e58bd2 0x17a43a182c3138d) (w 0x24760e480e490c7 0x14d43548593086d 0x1cd42b0873f0bda 0x247416386f30e82)))) (q (q (q (w 0x151c0c287430302 0x69447882a4923b 0xb142f4827b0e86 0x1d0c47885f8925b) (w 0x176c28f857b0bd2 0x6140bf892d0e7a 0x247439582c50a8e 0xb1407188fa923b)) (q (w 0x4140808676925b 0x26262bd894692cb 0x13a496c92d12c9 0x674474404f858a) (w 0xb144968743009e 0x3740718676809f 0x24b415e81bf009e 0x1762027c2c504f6))) (q (q (w 0xa8615081a5073a 0x8640f680590235 0xcbc10185e9054a 0x24743a180b10542) (w 0x238c05c804f0de6 0x9ec15e81c10fbe 0x17a441840b1858a 0x7b419782030432)) (q (w 0x2c433b81a3005a 0xaf447187df037e 0xb1448e827b0e86 0x2e402786f31116) (w 0x4540648736805b 0x3dc3a183070e1e 0x43a058c04f0de6 0xae417781bf0166)))))) (q (q (q (q (q (w 0x23a44208203021f 0x1d0c05882a3033a 0x11ac01682c504f6 0xb1413d8981009e) (w 0x19dc0d181e48163 0x238c15c810b047e 0xb143f6891d037a 0x32438742a184f6)) (q (w 0x1cdc1518307022a 0x3bc08586770346 0x1fb402786f30e86 0x1ce4150827b058a) (w 0x23ea027c02d0162 0x2242152c2c5005a 0xbb410182ef8bd2 0xa9433b8459016e))) (q (q (w 0x1fb4150804f0fbe 0x9ec3a180b10e72 0x1cd2016c02d058a 0x70c45f404f8e82) (w 0x39601680e48163 0xdfc36d84450775 0x96402c873506c6 0x7643a084670a72)) (q (w 0x1cdc2ee844b1236 0x6140bf81810aa2 0x1cbc016872b123a 0x1bcc2f780b90586) (w 0x147a150c0e5058e 0x16c439e857b0bb6 0x1b6c2cc84450162 0x1d0412582590e6a)))) (q (q (q (w 0xa960c2817f1236 0x155439e85990161 0xa84058c73f054a 0x1cbc016872b123a) (w 0x39416386f30586 0x1cf41cb88da8543 0xa962ac85550e6a 0x24742a28397009d)) (q (w 0xa9407282c70de6 0xb439587390386 0x1a1c362404f8b46 0x14d42078595071e) (w 0x1c0c087410a72 0xb1c37981f5030a 0xb439585510bda 0xa84003c04f0e7e))) (q (q (w 0x1c072404f81ca 0x1b6c22285b4800f 0x14d412582590b26 0x17bc0c281811236) (w 0xfd43a087350387 0x13c016872b123a 0x1cbc16386f3000e 0x1bcc05880e50586)) (q (w 0x39416182c70e5e 0x1e016872b123a 0x13e2f7829d0e71 0x1cf4058c5130539) (w 0x1cd42a8873f0aaa 0x245c23640e58ab2 0x14fc1bf85d90892 0x1cfc289804f0b2e))))) (q (q (q (q (w 0x1ce42ac87350aa2 0x155439e85eb01ca 0x9ec48e802d0e56 0x7d62c0873c809f) (w 0x2632150c02d102d 0x1cbc0e1873f088a 0x246c125891d10c6 0x19436d87410e6a)) (q (w 0x6040ec82a10de6 0xb4395804f02fe 0x7d62ed81f4854b 0x22aa183c4490bb1) (w 0xdfc183846d09a6 0x144c10185970a7e 0x7d44a385eb0b0a 0x218c39781c30e7e))) (q (q (w 0x1d0c2f782a50af6 0x1cd4003891d04f6 0x13c15086f30e82 0x251a003c02d0e56) (w 0x13c2bd81f50b02 0x1cfc2f685348387 0x11142d885930162 0x247412581850302)) (q (w 0x12341e041f5809e 0x148439d83630886 0x7d439e80230bb6 0x1b6c00387390386) (w 0x1bcc3a080650e6a 0x246c0ec80590542 0x24740c2817f0302 0x1e027802d0e56)))) (q (q (q (w 0xdfc1cb84150e7d 0x1404095402d8302 0x5400b8676809f 0x17742ea41858022) (w 0x7d6289829a8387 0xa6e0828073024d 0x7b2150c59b0865 0x19dc1018077033e)) (q (w 0xa040df81bd055e 0x1d0c15d82bf0506 0xa0415c42a58656 0x1c44b872c860f) (w 0x10ce249880c87eb 0x1cb42f285531015 0xbe41494501800e 0x5dc0b6872f0e1e))) (q (q (w 0x1c396817f0306 0x1cf428087348bab 0x17942ea878d0866 0x1c3a2eac0070e5a) (w 0x12cc266846501a6 0x1d06003872d0bca 0x17523f6c2f1108d 0xfd4379844b0e82)) (q (w 0x49c03f849487eb 0x60c14b44958256 0x1756003872d02fe 0x7ee1fa81fb0e75) (w 0x34c17889ef0e1d 0x5fc0c182970526 0xfd6003872d0bca 0x4a23a0c59d11e5))))))) (q (q (q (q (q (q (w 0x105c286480d80fe 0x211e1f384c4902f 0x1cda431c32b0c09 0x201439f41fb83f6) (w 0x225e2a985490e6a 0x1ce4405802d0e69 0x1c39685df03f6 0x1ce40848487112e)) (q (w 0x179c39e85cf03f6 0x1d0c0c2402d8e6e 0x1d0e1788922830b 0x1ce2405c1031449) (w 0x1cda44bc1fb0212 0x12cc27e43f587ea 0xa9616582a49157 0x198c14b805910ad))) (q (q (w 0x1cfc152872b0aa2 0x1cb42ef817f0306 0xa963fb82cb000e 0xb3439580e503b1) (w 0x604094812b00b2 0x175405c81fb0e72 0x1c39685df02fe 0x268c22c889e81cb)) (q (w 0x1fc03b87350cee 0x1cac166812d009a 0x5a419f86db04b2 0xbe439d870f01ca) (w 0x175405c829307ea 0x1cb42ef817f0306 0x1cbc0fd8739000e 0xa4a026c02d054a)))) (q (q (q (w 0x6142c385f905e2 0x5fc0c184ef09da 0x1cb42ef81fb0e72 0xc7c303802d000e) (w 0xde2026c897009a 0xbc446740398072 0x396280873d0526 0x13424887370e6a)) (q (w 0x7ec39c817f0306 0x136003872d0bbe 0x177c2ea80cf0e6d 0x1bcc003872d0257) (w 0x165c21b404d809a 0x16242fe41818b12 0xa962488804830b 0xbc446789890bf1))) (q (q (w 0x5fc0c18293005a 0x151c003872d0bbe 0x60c072402d809a 0x1c39685df02fe) (w 0x1ce439b84910e6a 0x1bca016c02d03f6 0x1c396802d0256 0xb618a8838800f)) (q (w 0x1a42018c0310df5 0xd641f0404d86b2 0x4ae1ac851081cb 0x202a0bfc9df0061) (w 0xb1447d41838922 0xf862a4841483f7 0x12fa1fac5490cbd 0x276c01844158a92))))) (q (q (q (q (w 0xea61d48030897f 0xe7a280c5db13d1 0xb3414d439f8ada 0x14462f186fc8537) (w 0x243a2eac54912f1 0x155c49e465f8bca 0x18762f0861c8cc7 0x91233bc5e111d5)) (q (w 0x5ac18842458be2 0xc362f7830c82d7 0x3b2188c5e30d29 0x19da007c0e9001e) (w 0x17a44e440e987ce 0xef401b862481db 0x15442aa87d2806f 0x12d425d83ce8c4b))) (q (q (w 0x63c2f185208cef 0x31449b46918a1e 0x23344db4695800e 0x1bce2a486908db7) (w 0x1ccc43c87430a21 0x65414b46fb8aa6 0x6dc02d81d88dfb 0x1cae00389b88e1f)) (q (w 0x1c52396c93f0bed 0xff42fe472f899a 0xe61fd803887fb 0x21e423386a10ced) (w 0x11ca39ac0070bca 0xe1439bc45301e6 0x110424c47398be2 0x14ca24cc5070a12)))) (q (q (q (w 0x1cf6287873b870a 0x6e22dfc7d70b7d 0x171c14b473f8082 0x3cc23845b98b72) (w 0x4dc0ad82e6900b 0x3407541378be6 0xe2c42e40eb8026 0x1c4e1846d01e6)) (q (w 0x215e22b848a9017 0x1c306863101ad 0x18c6103819a81af 0x15fa42ec50f0f99) (w 0x16ec290851d0422 0x205c28345bb8b8a 0x225e274848a902f 0x11c21cdc27b0735))) (q (q (w 0xe4244fc0f709be 0x9d43f148bf8d1a 0x236e2c785f68fc7 0x13e2475c0f70231) (w 0x1e9247dc4fb07ce 0x1c3ba47a5800e 0x217e003885e8eeb 0x183246ac00711a9)) (q (w 0x1c005460d800e 0x184600386108017 0x186a156c0070559 0x1c309461b800e) (w 0x186600386188c27 0x197232dc0070cb5 0x1c32b465d800e 0x185e00386168caf)))))) (q (q (q (q (q (w 0x25ea329c0070ca5 0x1c409490f800e 0x80600382009027 0x250a0ffc00703fd) (w 0x1c4cd491b800e 0x18d60038634923b 0x2682491c00712b1 0x1c3b0492d800e)) (q (w 0x1e00386a08ec3 0x1a8642386690d59 0x196a0fac55d03e9 0x2540b2455d8c32) (w 0x24de07e8470908f 0x24f63e1818f0ea1 0x1a4428f83ed0afd 0x24fe0c785e30a1e))) (q (q (w 0x88611082170b61 0x1bc2d8c60d0c3d 0x66430c864280df 0x196c31c86708c3f) (w 0x6e2338c6190c26 0x1e8a4a1c6570c96 0x1e8e2e5890f0946 0x1b4a34bc6970b95)) (q (w 0x1f4400b8011002a 0x161c21c85ac928f 0x259630d83ce92b3 0x25e626784c90f0d) (w 0x181c257841f0f0d 0x17e43f884010c0a 0xd2a4bdc30f0bd2 0xcac4bd434b82de)))) (q (q (q (w 0x1164085848492f7 0x26262c085b69303 0xa5a1fec3fb07f9 0x1d04302498d831e) (w 0x7ac01781e48e83 0x33c063871c805f 0x894111815683cb 0x266e16388e2931f)) (q (w 0xa4c14a80250c3d 0xe1c00380e48c3f 0x3dc08a499d870a 0x269e07a86129343) (w 0x35a4dbc2c5111d 0x135434940d78152 0x6f443649b989b2 0x182a436c2bf0f32))) (q (q (w 0x17944fc460b9082 0x271e0c788809387 0x27262ba85e70bf1 0x15024edc4d312b5) (w 0x13a44ad49dd8ab6 0x1a4c343839093bf 0x27b608482bc93d3 0x27be2ba85e90bf1)) (q (w 0x4c609780af0261 0x272425989c70b7d 0xf7c1ed83d50bfa 0x33c08b43d58aea) (w 0xf7e2bb860487b7 0xf7a4e3c36308d1 0x2f449143df8656 0x1dc406783d49393))))) (q (q (q (q (w 0xaea1eac9ef0f7e 0xae24f7c2b9139a 0x36613d80d9139a 0x149245fc61b117d) (w 0x4ba23cc52708f2 0xb1c15449cd8212 0x1efa154c27b0bd2 0x212424249f186d2)) (q (w 0x27ee147846893f3 0x28ba500c4cd0bf9 0xc7c3024a0581de 0x28043944a1f8aee) (w 0x186a394c2f105f2 0x147a510c3cf01f6 0x1972512c20d0426 0x217a514c2f305ee))) (q (q (w 0x28aa517c27504ee 0xda43484a2b941e 0x28e60c681dc9467 0xf7c3c2824b1055) (w 0x16c62d8806c9057 0x181251dc20d0681 0x195a415c5771056 0x287231fc1970c7e)) (q (w 0x112c469846501de 0x290642f81d6943b 0x87a508c0571421 0x1864327405780ae) (w 0x290e067865e8c9f 0x272227fc4ff0bed 0x6cc1fa49c9819e 0x36616180d8948b)))) (q (q (q (w 0x197a525c3df0f09 0x772527c0cf06d2 0x1482528c18b04a6 0xf82529c19106e2) (w 0xf5252bc1b7071a 0x287c3df85dd10ce 0x1d6c22386ef04b2 0x15d42bb85b31496)) (q (w 0x13ea1eac70d1056 0x10841ea87d113b6 0x20ac2ba85770b66 0xd9c27984fc87ab) (w 0x27c41d74367884e 0x108422386ef00ce 0x1f4448b84fa8ddf 0x10843d987d70dde))) (q (q (w 0x16cc2a3856b0ace 0x15d42bb83d50b5e 0xeba1eac70d1056 0x3e430d46ef80d6) (w 0xbc42fe470d81e6 0x1ece4ef87c88eb7 0x13f23e4c27505cd 0x13344fe47d78976)) (q (w 0x17a427f860290cf 0x13a27fc5750aee 0xb1c13d895b016a 0x15d42f485f707aa) (w 0x177422584650172 0x17a42fb84b30f7e 0x1f4427f846b0aea 0xcec2ba8728809f)))))))) (q (q (q (q (q (q (q (w 0x13c3b88785143e 0x1f443d983df0fa2 0x2d61b48732809f 0xf5611982390a69) (w 0xa4c0eb827309ad 0x15dc4e584fa87bf 0x13e027882b0aea 0x63c1b485b910e5)) (q (w 0x15d62f5896089ff 0x13a2bbc3690ff1 0x1724438404f93b6 0x35430945b99386) (w 0x1dc602581da8e53 0x35a3c2c3910086 0x17bc469846d0092 0x77206bc0310896))) (q (q (w 0x7720c8c01d0322 0x83432d47b38052 0x77430c823305ae 0x3e419f834103b6) (w 0x28ec0cd47bf8226 0xe3423947d183ae 0xc323fcc70d0c36 0x6dc1c681db007e)) (q (w 0xb7c16c8338836f 0xe7c28e430d84f2 0x12a4349836f08c6 0x1efc3f08473081a) (w 0x33422585ef0bba 0xc342e58573017e 0x17743fc86190c26 0x2fc066844b0bde)))) (q (q (q (w 0x7fa0dbc50f036e 0x6d419f834105ae 0x1e7c25f83e114a2 0x6de06481b706aa) (w 0x118a171c2e30959 0x172a1cfc36f09e6 0x12b62b981fd0caa 0x23941f0840f0b29)) (q (w 0x1b2c4aa85d50396 0x17f2207c9710d82 0x1c5c259857b0636 0x12fe2ee894f0a02) (w 0x13ce2f787f9081d 0x2fc06680c9097e 0x1774225850f073e 0x140625185ca897f))) (q (q (w 0x1a4c405838b0825 0x112c0058613095a 0x19a435684c28827 0xeec22084968cab) (w 0xf2426143bd877a 0x202e26989268ff3 0x12fc14381b71341 0x16c3b844bf9342)) (q (w 0x1dc6386861b08e6 0x20ae1198301066d 0x29440ed81bb03ee 0x10341c848738226) (w 0x10343c2491788e6 0x256e22587e108e6 0x19240dd81f90f7d 0x44c07c81db0c22))))) (q (q (q (q (w 0x17bc3b8868d12b6 0x1efe05f80cd0896 0x1f824adc0f702a5 0x19bc324849f10e6) (w 0xe043098611079e 0x3a434e8883070e 0x1efc331836910f2 0x17bc2ee895b0ee2)) (q (w 0x33406482870896 0x15c425647bf817e 0x1e8407b891690e7 0x112c2f7861b0d1a) (w 0x23aa48bc0bf019a 0x245e48b895b80b6 0xe0430d86a3085d 0xda40748883070e))) (q (q (w 0x2fc06689170cc6 0x1412217c7bf04b2 0xea40b884d30276 0x1c5c371846d0966) (w 0x10bc1aa894f0f26 0x17bc2ee87bf04b2 0x247209dc0c90896 0xe1c074869d093e)) (q (w 0x112c331836910f2 0x24aa1d4c40d019a 0x4ea18dc5e90636 0x13ca09dc9a1097e) (w 0x28dc28781b7073e 0x2fc066844b0bba 0x101425a8692836f 0x13ec23688fb09f2)))) (q (q (q (w 0x13f2217c44b0bde 0x26e425fc67701d2 0x2c439842f09b2 0x177407c870d0c26) (w 0x22fa279c44b0bde 0x46426c805b00d6 0x17bc27987e108e6 0xc6c29045058896)) (q (w 0x14141a983590e2e 0xa1c2ee813b036e 0x2fc06680c90172 0x213c3a9413b9342) (w 0x4ec4d080c90e22 0xf3c1b78462836f 0x136426a861b0cee 0x4643f084730086))) (q (q (w 0x1d243ac81b709e6 0x268406680bf0276 0xa1c22585ef0bba 0x10341d488be8277) (w 0x24920dbc0bf019a 0xb8c13c431b861e 0x145438a42e38b86 0xb7e16f82788753)) (q (w 0x7640ee822b0375 0x260c01a80e689e7 0x3cc08a4035930a 0xa1c2f784a70826) (w 0xe7c5298a570f42 0x39e2ee844b0a1e 0x39c05f889f0825 0x143c52b8a53073e)))))) (q (q (q (q (q (w 0xa1c22585ef0bba 0x186c02d811681cf 0x141c840f38e1a 0x1c34079868508e6) (w 0x3ce27083cf0cce 0xfac25385ef0f06 0x112c2ee846508ce 0x3cc49780828827)) (q (w 0xfac25385ef0826 0x119c1b8836908ca 0x762079c5dd0896 0x16c23984138096) (w 0x44c27940f981f2 0x6dc30884730c92 0x2fc066844b01f2 0x17a418d89628227))) (q (q (w 0x44c0c380c90172 0x1e84073813b01e6 0xa8a073c5dd0bde 0x2e406481870556) (w 0x1dcc16184670a42 0x1774073835306b2 0x1fc2073c13b0896 0x112c2ee84650966)) (q (w 0x3ce09d80e70e8e 0x1d1c07980b91309 0x1262073c0e70276 0x6ea079c173099a) (w 0x18c40cd81db03de 0x1944279411389e6 0xaae1f284fc8277 0x1dc430d863101f1)))) (q (q (q (w 0x66c07c43598c8a 0x7cc43986410016 0x1c542f58a0881f3 0xb6c0af44998efe) (w 0x80404a83210676 0x17d42e54505849a 0xc3416b85310c8b 0x14141a0833f0fa2)) (q (w 0x18ac30c88bf0c86 0x23ac48d805b00ca 0xf3c1f386ef0932 0xd6423980c901f2) (w 0x33405f85dd02a6 0x12cc2f7844b050e 0x11cc206849f08c2 0x39c4d080f70f42))) (q (q (w 0x44a07cc5ef0896 0x184430c86490c86 0x1c5426684988cc7 0x13c49344998efa) (w 0xef62b283bc8dc7 0xb5c29886990b95 0xd0419f87d1061a 0x18ac032889f0a0a)) (q (w 0x118c1ba83c71236 0x186432183590d06 0x17bc239805b117e 0x54c05f80cd0896) (w 0x23ac03582870bba 0x39c07c84db0932 0x11cc20689a10192 0x1e8422585ef01ee))))) (q (q (q (q (w 0x1c8c07987ca81f3 0x444235830f0aea 0x136c06480b909a6 0x39c3d089a101f2) (w 0x841d2872a81e7 0x841d2886481f3 0x45e2398117081a 0x45a0a9c0210235)) (q (w 0x119c1f587e1094e 0x177407b844b08ca 0x39c3ac87490bde 0xef43a6411781e6) (w 0xd8c4758059074a 0x39c3aa811108d6 0x17bc07b847306fe 0x28221acc0f30896))) (q (q (w 0x17741ac84630966 0x1c4407387550bd6 0x3cc22581170192 0x3ce17c829081cf) (w 0x5c36a4117831e 0xef61e684c286b3 0x1d7c1e7895b0c35 0x12662f7889f0ede)) (q (w 0x143c0db805b0231 0x11cc2068499073e 0x112c2f785dd01ee 0x6de067875f017e) (w 0x17da24cc61904f1 0x21ec3b484cd0fd2 0x33c0db876b0bce 0x6de4d080e70f42)))) (q (q (q (w 0x1416008801506b1 0x1e820dbc975036d 0xa420dbc1b709b6 0x26822bac2f70326) (w 0x6dc3a286ef819e 0x7bc17f40e781ce 0xcc13f86c68e2f 0xac094815700ea)) (q (w 0x5b407085e90636 0x1df43bb8715100e 0x1c1442786f08057 0x103c18640338dee) (w 0x172c05686190c36 0x7bc41541298a1e 0x9640eb81bb03ee 0x188c28c84f300da))) (q (q (w 0x1a342e5866d0ca2 0x22fc1c880ad0d0a 0x4a602480310252 0xac1f585ef08da) (w 0xcc28b84b301de 0x55e00883588057 0x205c28688c50862 0x2224389849302da)) (q (w 0x12e4019802b0ed2 0x17741e4849d0946 0x12cc46980e70896 0x13c1b483710a2e) (w 0x1c242d184368057 0x3ec30d83cf0716 0x17a43f985fb10c2 0x17bc23680490062))))))) (q (q (q (q (q (q (w 0x39c37b804f0896 0xdc41f584b311a6 0x177423284670056 0x72c472427f8896) (w 0xc3649085950baa 0x13c16387f311d1 0x13c16388e88637 0x158422083b686b3)) (q (w 0xcda2d1c4930863 0x3bc18d46238402 0x9fc336c8d30966 0x1dc622585dd08ca) (w 0xdfc1c584310ed9 0x1da444484931442 0xd8c07380310ee2 0x17bc236804907d6))) (q (q (w 0xac1b8851711a6 0x112c2ee846508ce 0x25ec37b402b84fe 0x1e54272815684ff) (w 0x124c50a88c5102e 0x1fc43b488891086 0xccc28b80e704fe 0x145437b4157809e)) (q (w 0x12cc0ab802a8ee3 0x1774225846708ca 0x2b400584ac8057 0xac2b985710b96) (w 0x119c073803106e2 0x17bc23680490bba 0x44a015c8d30896 0x1994349863d0c96)))) (q (q (q (w 0x12b6524870682af 0x1e5601880fb0e55 0x1192089c6510225 0x12b622585dd095a) (w 0x1efe07082c71079 0x4ac072863d0225 0x1241f587948227 0x172c25181568f2b)) (q (w 0x44e33180ad0226 0x1e541c083a5070a 0x1241f580310896 0x3bc18d875c82af) (w 0x1e5616382bc8637 0x1e523e8c78d0ed5 0x1f8625185cb04e6 0x2543d2832102c9))) (q (q (w 0x204c353862f0986 0x18be0188665079e 0x764298813b01c9 0xc84099816481cb) (w 0x192435286530986 0x18bc208838b09e6 0x3bc22580e50fc2 0x7640d9822b0092)) (q (w 0x1f440ee825304b2 0x55c01080290636 0xfac25988d30bba 0x4ee22585ef08da) (w 0x17ac07082c71365 0x13c3ae877f0752 0xdac1c0896481c3 0x119409d846682af))))) (q (q (q (q (w 0xac256844b0bba 0xb2c52a413b81ce 0x18f407d860c8637 0x76c0ec80290c62) (w 0x3e21d4c0490062 0xc6c0d983a901f6 0x1241f580ef0062 0x234c22585ef08da)) (q (w 0x119c07384ad0276 0xac22585dd08ca 0xea652484648277 0x4ec3ea844b0bba) (w 0x209c378402b8056 0x39c256c6f70277 0x1c52317c4bd0966 0x6d440946538f7e))) (q (q (w 0x1b2418641b58716 0xc36126868f13d2 0xc34353c405137d 0x7a2364c0310bde) (w 0x1a3c09485f505ba 0x1b24094c6a70062 0x7a602485ef0ca6 0x7a22fac2dd0b95)) (q (w 0x17bc23683eb0bba 0x12f425a88d30896 0x1db20f4c36906e2 0x1f7403e84450d76) (w 0x17bc12c830d0dbe 0x17bc094430d86fe 0x7a43ae8889061a 0x145c1b883690c5e)))) (q (q (q (w 0xd8c07380310bba 0x17bc236804907d6 0x12f425a88d30896 0xe041d281128253) (w 0xfac22587db06d6 0x289c37841138092 0x7a625e86f70e0e 0x10b2070c0ef01c1)) (q (w 0xa44df81dd04b2 0x1994432869b0042 0xc3625a83eb0062 0x44c0f480e10d4e) (w 0x39c01885dd0252 0x234c22585ef08da 0xb2c4de40e1897a 0xc542fd81138ba2))) (q (q (w 0x39c13f87f10e26 0x12f446984b301de 0x1efc39340e181c2 0x12f4070870b0ede) (w 0x177423284670056 0x1be2015c0e70896 0xca415d40e18ca6 0x13044b24129809e)) (q (w 0x7720f4c0d10972 0x1be2317c01d004a 0x9ec3ca46538cda 0x21044c785b28ccb) (w 0x5c44f582c10c02 0x1bc436c827b088e 0x6cc332804f0e0a 0x18bc0ec824b04b2)))))) (q (q (q (q (w 0x2e406b801d004a 0x19b646980ef0966 0x8040ed80a100d9 0x59419183210376) (w 0x101420883810716 0x1884324887303d2 0x52430886190016 0x177433680d10296)) (q (w 0x11b402480a90062 0x19b6469844b0bde 0x1a6e2b985710b95 0x4ea353c5610dc1) (w 0x287209dc0ef0cca 0x118c02c83a5100e 0x112c2f7846d0bba 0x93e12786568d77))) (q (q (w 0x1b260c482f70521 0x1b660c482090521 0x148c399821305fd 0x9c1b486628f2b) (w 0x1e96109857e8cc7 0x1f860c783110522 0x205e0bb82cb024d 0x118c28887430e65)) (q (w 0x20ae02789fe8e87 0x20f61d2838509e5 0x1d72421c0a10b61 0x192c27940e181c2) (w 0x6d60ec8657036a 0x21963ee87db10c9 0x1c8c3e981810fcd 0x23d20c0c78d009e)))) (q (q (q (w 0xce2441c55b0b2e 0x231632b82010646 0x128c2e582750512 0x1cac1c28157009a) (w 0x6340c786130c32 0x1241f580310896 0x20f42d881dc8513 0x195c32482010cf6)) (q (w 0xc430986110c32 0x129442348f58092 0xcd40da862d0792 0x774115820104b2) (w 0x9d447a802103b2 0x1b2414482970522 0xa2602483eb0062 0xe140ab84b90301))) (q (w 0xc40c6818f0e56 0x15fa0c0c3eb0966 0x20f43958311144a 0x186c30886c10c92) (w 0x124232846707d6 0x234c22585ef08da 0x177414b85c70522 0xc5b))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,15089819494550180372486),(5,1805979735667294212),(7,98966516727957),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(17,8412530502476195242009),(21,415979288739577498482359214100),(22,13758898333),(23,8560118009301034123397),(24,548888),(25,684599923408338968),(26,869294244355047570),(27,70126110225834137407889544),(28,121509458256037),(38,222108194734179),(39,235),(40,13825794191),(43,1035941177416278183),(55,178283314408939000453610389508),(64,1099008066214961200),(65,522476387627212836),(67,6936768500367971557521),(68,544759511306622050728527675525),(70,981902380337037398),(75,1035945575865442438),(88,127008962699465),(90,31435797935129352399659049),(107,232759024658408804971605827588),(108,8486371573100229017768),(112,864726316317114392),(114,257521754969624567618824372230),(115,756661917842055193),(116,468429892288651341),(117,98966516703367),(118,128655813968053),(121,292763115253374996),(124,247610980067397176060280905734),(131,1843407),(135,4340906129222799348160511339593879),(137,134703127666838),(139,3726535066004918345748),(148,869295895099048086),(149,213861857525859),(152,7969822190145161552008),(155,3357577669831729274895),(157,8117382635226101121047),(158,999920078253432979),(161,544759510679549847462585974924),(167,2150175604047360819385107185418256),(169,37934829043717),(170,6510215247),(171,144294679154210597108698960016868626284550),(181,128655813746841),(191,5704802357),(192,13702759916072234554409940720173224465478317129734),(193,1040449724912705683),(194,14765490349),(200,3837377657284981858309),(203,10773132750418941878276),(204,10773348923201055662084),(205,10773348927599370608644),(218,79328117625517378872391409611159713054468502150250502),(219,6198574430962116272153),(220,1324083581899038726),(221,1324114368627269638),(225,50583374045204),(226,119860593524820),(242,85765463941141),(244,2150165700526935801809428260470790),(250,1071983720276877513),(253,99517144924293),(255,32038784983802034472189980),(256,14905446628855839596585),(269,70730573032049313576190112),(271,1035941177416278150),(272,1071984268623061157),(290,4058752127208035762198),(295,119687567112827634096349201),(316,1819486138784964626),(318,15944596389893),(319,106113073053720),(324,48548210241241957037001124763728720519595472716517169562782957586),(328,32988905898004),(332,15369732284),(333,761196308224704647),(334,127008761372873),(335,4021809092317285990444),(336,127557242003632),(337,846777897163456660),(338,8523364151435908554902),(340,99516809420948),(341,53332488593477),(342,262468981064678267941168398340),(343,1053948428160475305),(347,127008492937417),(359,833250047998459944),(360,4353927054535982620742),(367,1819488887564034066),(369,1000283964893958988116212998162),(375,828761849185280148),(385,1053948428361777309),(387,104466155503782),(390,9683608122196620969806569763397043131738201858072),(392,3984965149811403989012),(395,382843355278901268),(397,106114013405334),(404,128655814025388),(417,128655813968032),(421,7121298999746992775313),(424,80273342496835),(428,99517346291862),(429,108311694327940),(430,109411205955716),(431,116008275722372),(432,124804368744580),(435,35062686146509022597587017),(438,36876591452321773685194802),(441,1643869942170574854),(442,11953940561512800755716),(444,112163609419908),(445,1031388092047179844),(446,10884011393588319059984),(455,12027664488512367419398),(456,12027736546106405347334),(460,70730204196258027646017668),(461,1098981675319500948),(462,15436906723),(463,35062686146509021792321613),(468,1031388092047179796),(473,806208109000695828),(478,12839415813244776448028),(487,15053020595190753755202),(489,112709740839044),(490,4353900032388126728239),(491,113809252466820),(493,382835107062530056),(494,120406322233476),(495,3854029241768288956469143056752676),(496,56631627399206),(500,1818831),(506,60480052568102),(508,130857454641328),(510,13758931132),(516,4353900032388126875727),(519,1010194739205935629501982973993),(521,3837242545447534395399),(522,56631627014151),(535,119687567288492761461465154),(536,8523409190730717511876),(537,1013430875927609497),(539,15973826732),(554,14499546213186808733714),(557,127557308883113),(558,4280131071041755045924),(564,50583239688212),(567,51682885550102),(570,53332152991769),(572,604186074354943536044875022504),(574,727944410248868925175312482310),(575,1040432680939102358),(580,1013431976379072665),(586,554661821920362761248994148500),(588,19949416080169151068422148),(595,522469789684899860),(598,990875484395110424),(607,8275485593014008022767903345057858),(619,104465551245351),(633,88859885123832280323784710),(639,3726625148993387438100),(640,35667591764660558150385714),(642,8634058124478226268212),(648,3984965149812410720297),(650,12953493654),(653,53332622827535),(660,1062977070777794724),(662,1053969318747119752),(667,16376103085),(673,127008962560169),(686,262463237744553761983627837444),(687,12027736547755672788998),(698,454899300049461268),(699,35062686146501874832449572),(700,8560262142083443769477),(702,200118431940684),(703,200118431744044),(714,201218077605934),(719,1062977069301235887),(721,8523409182484178960537),(723,1099006964892418232),(728,178283313818643190094904737796),(732,436895897461628957),(733,13429698115552707969092),(734,15839232179),(735,1026940575633997924),(746,59380540940324),(762,35667591764654508822978610),(773,130857588998316),(774,1751936540138848260),(775,4280081520999218257940),(776,1769950938648330244),(777,1787965337157812228),(778,869298094524981415),(779,1751958533056086060),(780,1823994134176776196),(781,1842008532686258180),(782,3984965149814021595204),(783,19275834343267866352692088810019897350),(785,122105418783589237736816681),(786,126459138875433),(788,12684107838),(790,141573084832840978835875861135289451954180),(791,468400752277233669),(792,10773348927599706152964),(793,125359224553536),(794,207993875794555023565875363844),(795,3252503),(797,3318043),(799,262460819671553603842240454660),(800,3285285),(802,1000291219334351921026771140658),(803,40134926082068),(805,3252519),(806,3285287),(807,1328598175166021636),(808,3350823),(809,475423682447330355988620902424),(810,262472305979671133941301526556),(811,1783483730447679532),(812,1769946542883889170),(813,1819512527466643500),(814,1842030525603495980),(815,382843355748802580),(817,1159777599653824388224422744613607238621265926),(818,99516943638678),(819,14499618272979467206722),(820,14794766178158820032578),(822,2018359013884303230914661579273508509096017941),(824,1182067456647239044499895981469226663439024132),(825,3350845),(827,123314344747336099095494722),(829,4362461201),(830,3252549),(831,3285317),(832,3318085),(835,3252551),(836,3285319),(837,3318087),(839,14942340130748496445506),(840,3837386693623106936873),(841,14610298737421724516418),(842,14942159953224739758086),(843,990387699020068878827578146866),(844,224308627193914),(845,531488534885449778),(846,522476387627212868),(848,2150165702038314504837535380291612),(850,3219805),(851,127007083511974),(852,1482925),(853,52231030382612),(855,3318109),(857,80273342496875),(858,756685010740740136),(859,1026900988382969956),(860,900800198816596040),(861,31904717463213234926358581083833368585),(862,80273342496852),(867,864771401797632064),(868,292763115857453076),(870,963850593599782998),(871,1035908187637710950),(872,684627416702812184),(873,1008886589873487968),(874,810728206269186100),(875,657604719426961424),(876,238717721305751572),(877,126457260343401),(880,127558852591782),(881,1818805),(882,864775251229179968),(887,47834460495897),(889,463926291520200745),(893,30528513261097223467737129),(894,4280099517803394138117),(902,15089828501747556081668),(903,3837386660635610390535),(907,11658630518499585679388),(908,35062686146492527439945764),(916,119989023840511190087385094),(917,247610980104290664207699984388),(918,9003074021259699961876),(919,1013431425078657052),(920,972895731106496665),(921,3837377668281373466665),(922,144296507045528899218114112860379381407750),(923,531472589483352083),(924,463918595274121235),(925,35667370430758769427931209),(926,35667370430758769629257801),(927,1324083581899038729),(928,128655814017213),(929,287233524912143358077335674921),(933,125357748199465),(941,15839494205),(944,19275956037725488262696618093675855876),(952,869278301032972312),(954,19275956037725488262696618095085256710),(962,807168341448865030987638505513),(963,981897982155882520),(964,123709756727450),(966,1876188),(968,1071984270032773325),(970,430136187703625782319672357830221831110684),(971,1099006966704365742),(972,1053943479821238422),(973,120411020517574),(974,35737685065757),(976,51682885672985),(977,723424706477518566485827923446411717051039300071844790276),(978,200118431744061),(985,3837233542096905895941),(991,12147990681),(996,4501284810151336255514),(1000,120958359470132),(1003,53332018856013),(1005,463922444504809545),(1006,463924093772251215),(1007,104465954152598),(1008,110016086962603933848379412),(1009,4280027464058251157529),(1010,46732801155094),(1011,1062978169685123222),(1012,130304208306228),(1013,120958896341076),(1014,14764843069),(1015,14765490357),(1016,14765531317),(1017,14765433005),(1018,1892542),(1019,1892545),(1020,12839366271998668406812),(1021,8597088054792686436376),(1022,1099005867797004484),(1023,101715093749800),(1024,101709120864280),(1025,123709488152729),(1026,4353854987594685947923),(1027,8006751703237483102272),(1028,22541666254865),(1029,15704957023),(1030,65289410611503914898604180),(1031,8006589573650897764380),(1032,16442359860),(1033,262470492037476332793191841836),(1034,131407344517292),(1035,8301904112020087799944),(1036,869299194305118377),(1037,968384434159108228),(1038,129757942775983),(1039,127558718193839),(1040,101167016362047),(1041,855785095612776583),(1042,8302007721203017785480),(1043,14765432989),(1044,1556575),(1045,12953321625),(1046,101715093651496),(1047,833251703238492188),(1048,9002857885867424759941),(1049,1053947328648847525),(1050,101715094102056),(1051,14765629628),(1052,13758857373),(1053,47834460618772),(1054,5963285941298592584784126486544390),(1055,855785096015585430),(1056,15705039020),(1057,108902321805420255890136716660038300647428),(1058,725165861937872960),(1059,668516033848837616197232099334),(1060,116010826121366),(1061,123709958062285),(1062,522464290582978580),(1063,15100977309),(1064,15839494323),(1065,869295894494945433),(1066,65289410570967669760229521),(1067,999919528229519510),(1068,65289410679057909577621637),(1069,522463190534496276),(1070,1035951066376331360),(1071,2150190453584585897409895756611588),(1072,128655545508014),(1073,1949889),(1074,1182079708474612026951274028812962803644645380),(1075,129757473153181),(1076,128655545450653),(1077,3837377660034230853670),(1078,8633932011591884415126),(1079,4280059003001081602077),(1080,436895898602479645),(1081,120896935915540699075215378),(1082,8412616123095850721344),(1083,981897982156210240),(1084,454914145604223049),(1085,810733700538114069),(1086,14026547292),(1087,8412616103304641421340),(1088,4280059002999135305748),(1089,15504023750),(1090,22541666271249),(1091,1099002568590942386),(1092,8412616116498780954676),(1093,10133643284),(1094,463926292795432998),(1095,1098981675520925860),(1096,9002839869819446468756),(1097,382835108740366361),(1098,53332622876701),(1099,1013428127752831126),(1100,14966071388),(1101,9999425558),(1102,29138735923205),(1103,531474789647925273),(1104,29138736037907),(1105,104465953898547),(1106,1040437078246555688),(1107,436896998315434013),(1108,671100122327326802),(1109,14831853648),(1110,680108420758126662),(1111,35738154770449),(1112,1867893),(1113,51682885648454),(1114,15101255870),(1115,15101255873),(1116,68916151280401209981665300),(1117,127558852821167),(1118,109413756452999),(1119,252563344724350999821138575364),(1120,6161744005855139651682),(1121,604180027954741832651149353093),(1122,1000375239309731620998233817129),(1123,564555063856052548669203185684),(1124,1013428677844263072),(1125,15705292972),(1126,126457259827241),(1127,1876156),(1128,463918595878494230),(1129,51682885672982),(1130,157908300264026684373581145366796356141092),(1131,7785431306752970793092),(1132,1013428677844189334),(1133,134155788320941),(1134,8449437547608159715461),(1135,131403989008559),(1136,12349489327),(1137,101167217893526),(1138,4353927054535982620710),(1139,1013428677844287638),(1140,1053943480022565014),(1141,5838675976),(1142,8486403092793753395252),(1143,129757943226544),(1144,128655545532597),(1145,128655814009006),(1146,79328117592044481839916324256499127419030984139620356),(1147,1818687),(1148,129757875667113),(1149,6510329933),(1150,123709823844559),(1151,15302295669),(1152,15503999145),(1153,15504023721),(1154,454896551270432809),(1155,8818075149170713075750),(1156,46731190542344),(1157,4021795574921199894572),(1158,968389381894357087),(1159,2353021987840693798823959604543492),(1160,1818817),(1161,6510305365),(1162,125359158239364),(1164,909407),(1165,1787975785739788313),(1167,522470889196527684),(1169,25390246441303524251942918),(1172,5704458259),(1174,4021732513529488326700),(1176,128658364178609),(1177,35737349496861),(1178,134156325068988),(1179,531476438915366919),(1180,127007351972016),(1181,3837377677628564643848),(1182,8412679160296561352741),(1183,110016086971624876998492201),(1184,6510313551),(1185,32038674249289998237229062),(1186,35062833733974056664997893),(1187,1008926177124515936),(1188,14942227534160608165904),(1189,15973728449),(1190,14831853662),(1192,4021795576570601553969),(1193,128655813984433),(1194,200118431744049),(1195,262470492148165809933201719312),(1196,130857454641353),(1198,128655814025397),(1199,35667149065325183559516207),(1202,262470492037476332790507159556),(1203,4353900032388126400519),(1204,1892574),(1205,4353900032388127006799),(1206,52231164887063),(1207,12027664488512367419431),(1208,4353900032388327940143),(1209,131404324577447),(1210,46731995848709),(1211,4280131071041889673252),(1212,995408777883877400),(1214,896273505820680260),(1215,215511728767022),(1216,122060287959187),(1217,12953493668),(1218,12953493652),(1219,106115490054320),(1220,127558718455984),(1221,4280131071041889673284),(1222,4280099517803394310164),(1223,8744747577974843482260),(1224,855785096216961193),(1225,175),(1226,127558852591785),(1227,4280113054993441464356),(1228,127008023060649),(1229,99517547618454),(1230,2028486098790218399601680219283477),(1231,454914145603756037),(1232,5838675988),(1233,53332622778385),(1234,134153036472485),(1235,14647012045846229434372),(1236,1044961021591658672),(1237,999917878962176153),(1238,7969961822626411495574),(1239,7969961822626411495577),(1240,6510313559),(1242,122602056753181),(1243,1098981675319500964),(1245,83019436843093),(1247,6510272592),(1248,9003074085041173471396),(1249,382841706011574301),(1250,57430765635211376213024841),(1251,108308070047764),(1252,22972247214602081519443974),(1253,130857722839121),(1254,7969961814928219381896),(1255,4280059003001081602073),(1256,4021795574921199894565),(1257,1062977070509400240),(1258,454914145604149268),(1259,53332488708183),(1260,1013431976446206112),(1262,1071983720276967590),(1264,29139004497942),(1265,436895897662758932),(1266,436895897662758937),(1267,1013431976714756297),(1268,2150187984958800258232302042628102),(1269,1013431976714305681),(1270,968375086901149849),(1271,8486358059002610696360),(1273,15101190334),(1274,1031425481885646996),(1275,4279937388216808874004),(1276,8191327264456402321558),(1277,3394583752918373408805),(1280,129757473112221),(1281,65289410679062857581273238),(1282,97867675459607),(1283,15369511085),(1285,35738288988177),(1286,14899699867),(1287,999917878962176135),(1288,972895731106242695),(1289,40133852315665),(1290,8302034753247350628505),(1291,1062977069368484009),(1292,1013430876934693072),(1293,1071986467646464175),(1297,999919528296767623),(1298,4280113054993776877613),(1299,15369412765),(1300,15089914069593136472110),(1301,69521425955105635693084872),(1302,120411020517526),(1303,2150190453584401461496005454520324),(1304,999919528296767638),(1305,31435871794169839217975337),(1306,8560302678878136598664),(1308,3837161484502867968005),(1310,12818325564),(1311,31434469625427112065409032),(1312,144297005627674727207321776929832091926532),(1313,382843355748802585),(1314,91816603738213),(1315,127558718603460),(1318,201218077605927),(1319,3726625148993857298457),(1321,35062686146509021791985669),(1323,463926292795170823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2080858,get4 s2080858 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2080858 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6d433584b905fd 0x77436c822b0c2e 0x9d4316802103b2 0xa240c082970522) (w 0x119c1f580ef0062 0x11b402485dd08ca 0x606469844b0bde 0xe041c2868f0099)) (q (w 0x1b421580a08c5b 0x1a3c322406d83b6 0x602322c3810c5a 0x1f520c0c8d301f6) (w 0x15b418889178f1a 0xac23284b30302 0x606073844b0bba 0xc430c86131189))) (q (q (w 0x231419082e6918b 0x35406184a3094a 0x2476147828d0312 0x1f2c38384330f59) (w 0x1f2c383872302da 0x10ca492c78d1243 0x128c34c492782da 0x24ae14985cb05e6)) (q (w 0x10da1dec3c70779 0x13c4204437809e 0x93e12a824e9083 0x1c2c393816b0f05) (w 0x13343914255809e 0x133438d492f8f96 0x1594294494f8f56 0x854462495b8b02)))) (q (q (q (w 0x186413a828b0402 0x1cbc3be48c58062 0xcac35d82d48e5f 0x1c5235dc2c1057a) (w 0xcac35d86f9108a 0x177414983df04e6 0x234c077828701ce 0x1aee0eb81b303ba)) (q (w 0x93c11585b103b1 0x211601886130cae 0x7dc16e836d0375 0xc84191865686db) (w 0x8d42d881da92c3 0x51c32b81650122 0x184c4b0833705ea 0x10440b249638062))) (q (q (w 0x198a4bdc14903d2 0xca331c385074a 0x1d72019c0e10636 0x199437c46538ca6) (w 0x201c21846658eba 0x1df437c87770f02 0x22242d1876c8863 0x1dc428a83630ed2)) (q (w 0xeba218c3630862 0x130c19c83e703a6 0x624147891d12c2 0xc400386b101a6) (w 0xc8c0dd45a388c2 0xa2c10081d70672 0x168c495833984ea 0xe1401880070896))))) (q (q (q (q (w 0x1c35883bd133a 0xcea2d1c0d30062 0x624147877192c2 0x2a406a891d8c26) (w 0xc400386b1077a 0x1fe2495c0d30092 0xa2c1a047f98786 0x26ce0eb85310b96)) (q (w 0x8044b082f30f91 0x128c25289b304a6 0x1f2601886190c26 0xbdc17982011481) (w 0xfcc1f888c50526 0xef430c87c90986 0x24ac01887f9117e 0x17bc2ee844b0b46))) (q (q (w 0x1ac430c861301a6 0x3543088649000e 0xef601880a90092 0x1ccc4cb82f70afd) (w 0x11841de818f0a22 0x12400386c10bba 0x17cc31143bd8062 0x1a6c2e5815712c2)) (q (w 0x20f40c4828d051e 0x184c225899d06ca 0x35430886490c32 0xc4054891c8b47) (w 0xbdc17988f48c47 0x188c46282930f93 0x1cac1e383ed07de 0xc405480d50b46)))) (q (q (q (w 0x8044d945a38092 0xa4c2e182750672 0x168c0c780830f92 0x177422583bd08c6) (w 0x184432486190bde 0xc4054804901aa 0xebc03488468673 0x130c0fb82e107ce)) (q (w 0x1ac4251869905ca 0x8cc11a8164877b 0x8bc1168164846b 0x168e11a81d7045f) (w 0x168e2d18325108d 0x1a42d184a50271 0x172c13a828d09e6 0xe041c2899d077a))) (q (q (w 0x19d4003844b08da 0x192430986390c56 0x34c01880d50c22 0x24403643bd88c2) (w 0x184431081db0b62 0x21432b822f0062 0x170e01886130c4e 0x10ac311c09f04b5)) (q (w 0x7dc09b806d03a6 0x12942e585310b86 0x189c26180850946 0x184431086130cc2) (w 0xc402487f9117e 0x16c404880a080db 0x4e4117803103b6 0x184c31c885f0cae)))))) (q (q (q (q (q (w 0x76a042c0310092 0x14c40ac80919086 0x12401885cb05ce 0x5940528094826f) (w 0x17041728535039a 0x22fc309862b026e 0x2560fb80310092 0x172c2d8853103b5)) (q (w 0x2540ad82e10142 0xc402488bf0b2a 0x165429a409583ee 0x56417340a583ee) (w 0x170412d809f02b6 0x2540e581d3014a 0xf9c042c08503ee 0xa3c03683c507e6))) (q (q (w 0x1b2c3518189051a 0x1fe445f86130cc2 0x2a401880490d62 0x217c42281d680db) (w 0x15f410a40958062 0x7742d881650132 0x93c2d140998062 0x7bc1928099013f)) (q (w 0x19d413a828b012a 0x22fc12a86130c56 0xb5c0b240998062 0x16c40eb809b049e) (w 0xa4c2e580e50a62 0x130c25184a50132 0x1fe445f82550c26 0x27c10a40998062)))) (q (q (q (w 0x9d41458139012a 0x184c31c862b0cea 0x75a04fc2550062 0x1a6410485cb0a62) (w 0x26c0b240a585fe 0x14c42d881d7026f 0xb5c16d85cb01ca 0xa4c052815b85ba)) (q (w 0xf141f983f1013e 0x1fe445f806d0132 0x184c33786c10d62 0x95401880490152) (w 0x2a406a8007077a 0x11b419c80490062 0x234c22585ef0bba 0x8d40ed406d81a6))) (q (q (w 0x12ac2f98657045e 0x55c0c4828d0b96 0xe944ce8365107a 0x184432486130896) (w 0xc4054804901aa 0xa3414780848133 0x184c33086cb0312 0x2a40188049117e)) (q (w 0x184c33780a4810b 0x27c149815b0062 0xfb41f788bf010a 0x1cac1e183c507ca) (w 0x1c03684630132 0xc4054804901aa 0x1774236833904aa 0x34c469844b0bde))))) (q (q (q (q (w 0x7dc16b884680db 0x130c3ca8069094a 0x21e405a84f3132e 0x112c1c0838506d2) (w 0x2160c7866f0c56 0x118434887f9117d 0x1c35880d501a6 0x1aec38b81ba8133)) (q (w 0x13cc2d8824f03ae 0x21404c818f0cde 0x1844324833904aa 0x35430980070d62) (w 0x11b4024806d01a6 0xc40c088d30152 0x177422585ef01ce 0x84c10586ba813f))) (q (q (w 0x2640c785d5012a 0x192419c8255010a 0x184c00386b10c22 0x12403680d301aa) (w 0x60446980a908da 0x112c2f780e70062 0x16c204ac09f0bba 0xb6c43581d9026e)) (q (w 0x9d4149836d05ae 0x1b40c78085012a 0x184435886490672 0x34c06a80070c26) (w 0x60405480e70062 0x17bc2ee846d0092 0xdf2036c8d30896 0xebc279825907ce)))) (q (q (q (w 0x35c00e80250c5e 0x118c336876f03d2 0x17741c083850cc6 0xcea042c0310896) (w 0x258c4b0820105ea 0x25601886190c26 0x25404cc2531265 0xc406b800b10e6)) (q (w 0x177423680490152 0x256469844b0bde 0x1b7c249817510a9 0x19b43b486f70ec6) (w 0x9c317846304b2 0x2e40738085012a 0x1240c080a901de 0x112c2f785dd08da))) (q (q (w 0x118a042c06d11a6 0x112c1c0866303d2 0x2460188090812b 0x148a04fc1d30c45) (w 0x172c026809f0afe 0x8b419281f105c2 0xb7c18d81b30122 0x9fc20284110716)) (q (w 0x52c26081e912f6 0x186407784610ca6 0x198433a861b0d82 0x2c43980950c26) (w 0x112c236804901ae 0xc446980a90bde 0x5640a640918bba 0x14c40ed85b10142))))))) (q (q (q (q (q (q (w 0x9e445f86990b96 0x83c1e183c507ca 0x66c39581f1041a 0xc430c86430c36) (w 0x8ec0b2409f8092 0x22fc42f88e50472 0x184c32b83c9026a 0xe2c21840a18062)) (q (w 0x172a05ac37f014b 0xb8c05081358be6 0x14641b780b5079e 0x3bc04f85170316) (w 0x2c43986190c36 0x27e22580310092 0x14543b488170ded 0x75c02c81b30cca))) (q (q (w 0x27e077809f03ba 0x25c417181350cad 0x184c30d88bf079e 0x29400588730c32) (w 0x18c428b851906de 0x190c1bf844b040e 0x172a050c0310c32 0x93c2d8869901ca)) (q (w 0x1864309861b04f2 0x296018800b10e6 0xc4309866104b5 0x172c04d80e4816b) (w 0xb5c16c82dd02ca 0x7dc09980b5029a 0xf141f780a503e2 0x10c204dc0310e56)))) (q (q (q (w 0x145c018861b081e 0x27c050809b06de 0x21cc04a809108c6 0x2e401880d70016) (w 0x1241bf80a901de 0x112c2f785dd08da 0x6cc019400b91a6 0x34400e802503b2)) (q (w 0x3bc0c080e70016 0x2e042806d11a6 0x119423383eb0e55 0x128c16e86988067) (w 0x11b41d189be80db 0x245c33b40858896 0x118c23384b3000e 0x12401885dd010a))) (q (q (w 0x17bc236838111a6 0x1e343bf40858896 0x19142fa82948123 0x112c316815704ee) (w 0x12ec33b800708ce 0x2561c0844b096a 0x19fc179812b0d2d 0x1f741ba82950cf2)) (q (w 0xa24186800304ee 0x112c2f7846d0bba 0x118425d84b511a6 0x26e2598085122e) (w 0x27e39580f91471 0x1a6c2e588650099 0x62433982ff05ba 0xa5414b86830d02))))) (q (q (q (q (w 0x286001827706ea 0x6d43c1832b0581 0x9cc13a81b30456 0x63436c829703b2) (w 0x28439580f9013e 0xc42ee84610136 0x11b4024887101de 0x214469844b0bde)) (q (w 0x10ba04dc4bb096a 0xc405480d50c26 0x112c2f7846d0092 0x12cc4698917013f) (w 0x1774225809b08ce 0x1dfc41587068137 0x1cac1f284f48143 0x118c05480d5014b))) (q (q (w 0xc42ee809b08ca 0x112c2f7846d0092 0x39c005808511a6 0x6cc09d87d0810b) (w 0x35c00e802503b2 0x12f425980e711a6 0x26e042802b0016 0x2a401886630149)) (q (w 0x118c2368049004e 0x112c2f785dd11a6 0x214015800b01ce 0x1b043f040858136) (w 0x26e1b882770c36 0x119423382970976 0x2962ee818f0062 0x118428887a50e65)))) (q (q (q (w 0xc400386c10976 0x11b44698049014a 0x13ca05ac44b0bde 0xf7a068c1dd081e) (w 0x24fc10282131082 0x13dc2af809d0baa 0x63c07780d10b62 0x184432486c10d1a)) (q (w 0xc400380310092 0x12405280d50186 0x21e42f7846d11a6 0x2c05a846306de) (w 0x2142ee844b01ce 0x1241b98954813b 0x25140ec850f0456 0x74012819114a6))) (q (q (w 0x177425d84bd01ae 0xac042800b01ce 0x17bc23688d3013a 0x225406b40258896) (w 0x1774012846306e2 0xac042800b01ce 0x130a005c44b013a 0x186c356818d01e6)) (q (w 0x3ec07e83cf0cd2 0x232a012c7d509c2 0x13c2f385f70b1e 0x12cc26980250057) (w 0x9d410040258062 0xc7c17c89c3066e 0x19a435686070986 0x12cc01587d50d1e)))))) (q (q (q (q (q (w 0x94239840d010b 0x129c26980310bde 0x112c233846507d6 0x1baa012c4db0bba) (w 0xebc0b6806913d6 0x1f2c38389210e46 0x138404283e70056 0x12cc230849f09b6)) (q (w 0x1a606984d30062 0x16742d288690bf9 0x24bc0b686030a12 0x13c3e587070e46) (w 0x1f3c2668726810b 0x253c0c3895a813b 0xf3c13a83650526 0xcdc30d86190402))) (q (q (w 0x30c06a815d01fa 0x1384069809d06c6 0xe1c0ab40a589be 0xba440a40b586ca) (w 0x256c10e86070c06 0x11ca068c04f119e 0x112c26f80a5016a 0x253c069809d0186)) (q (w 0xc446782f101a2 0xac069836309a6 0x136c06984d3010a 0x1a6225806908c6) (w 0xf3c23980fd000d 0x30c2258365016a 0x35e24989d8814b 0x29627084df0149)))) (q (q (q (w 0x942f785dd00d1 0x1fe2012c0e70016 0xbe435f84d90d5e 0xa444cb857f1216) (w 0x119418884a70d92 0x249a034c18f0896 0x10c20940e5899a 0x1c07cc0fd08e6)) (q (w 0x112c27084df079e 0xc4225874306de 0x17bc2ee818f0106 0xc400580690257) (w 0x9601285dd01ce 0x2843e581770efd 0x12cc26d878d0e0e 0x253a034c44b08ca))) (q (q (w 0x294492892f01a2 0x34c12a84d30062 0xac04240a186c6 0x28423184b30057) (w 0x136c06984d30896 0x265c04d406980d2 0x63c2328467052e 0x1a40c780f90256)) (q (w 0xc42f7800b004a 0x962ee844b01ce 0x1a60c482fd0521 0x2772042c4e1079d) (w 0x21204dc5130b2e 0xeaa042c031000e 0x202a02fc38700be 0x2c3b780a1809e))))) (q (q (q (q (w 0x24443ae412b804a 0x132c08385048267 0x13c3b487d1098e 0x7a209bc0a1026b) (w 0x4dc005413b8182 0x4de00584db004a 0x1f620a5c55b0a49 0x52a04dc7d50136)) (q (w 0x13c194414b8a26 0x55e0278202829b 0x21a20acc04f0fcd 0x13c181415b809e) (w 0x62602788328303 0x21820c5c04f11e5 0x13c4784191809e 0x6d602788e88337))) (q (q (w 0x14b20e5c04f0f31 0x13c00841d7809e 0x766027821a8023 0x5a00ac04f0029) (w 0x13c0764017809e 0x7a602785a681db 0x25720f7c04f12a5 0x13c49841f1809e)) (q (w 0x80e027834283ef 0x232a104c04f0731 0x13c0b5420f809e 0x856027879682d7) (w 0x182a10dc04f055d 0x13c3a0422f809e 0x13e027886c846b 0x8ee0e484db0015)))) (q (q (q (w 0x1b520a3c14702bd 0x72409b424f8022 0x11cc1168784826f 0x24c52b80fd028e) (w 0x1a4c40986870c26 0x261409940938bde 0x2e406080e1028f 0x942ee844b08ca)) (q (w 0x72400584d3036e 0x1d7415486f881c3 0x184c07c8187028e 0xc427084df0d26) (w 0xdbc07085ef09a6 0x6dc012800b06e2 0x119405c81370392 0x112c231844b0bba))) (q (q (w 0x66c3f740e18bba 0x4cc3f886f9058e 0x9407084b309a6 0x3860e481b70016) (w 0x64207cc13b08cd 0x2244153822f11be 0x724050800a828f 0xbec17a80928143)) (q (w 0x1c4c12c80c1066e 0x142c0ba816d0dbe 0x124c303831f0882 0x1bdc3b184e109be) (w 0xc401280a10ed2 0x8ec00584d3036e 0xdbc1b8887908ca 0x112c0e480e108c6)))))))) (q (q (q (q (q (q (q (w 0x83a049c1370bba 0x38637b80c18fe6 0xe7c28785970ed9 0x1104281422f8bba) (w 0x231a12dc49304ab 0x1d8c444805f0276 0x180c117865504b6 0x384050876909c2)) (q (w 0xc401285dd0896 0x4dc28b84d3036e 0x24c24f84b30476 0x1b3a005c1c90016) (w 0x960088017002a 0x2e00581c90255 0x17e00580e70de9 0x1b82049c1b3120d))) (q (q (w 0x1be2050c1c10ac6 0x3862ee875d139e 0xd341a4825d0301 0x39e0b982c90656) (w 0x4ae03f856b1469 0x4b409bc37f1159 0x606249807f104a 0x6de00b8015049d)) (q (w 0xd241a782650299 0x7c60f88818845f 0x8ee00880170d69 0xc140a6821b0699) (w 0x7c2117c22f0626 0x5dc11741f1861e 0x17a40cd839a849f 0x17f42d2860284b7)))) (q (q (q (w 0xc7410742798a12 0xa04087427984f2 0x11f2087c04f02ae 0x10c239428992ce) (w 0x2fc38681190c36 0x17a154c5ef0896 0x2032157c2c7058a 0xbdc32d42d78926)) (q (w 0x33c3b442d985e6 0x1fc41242df8e0a 0x160429442e38926 0x124c09542e58ace) (w 0xb9e28785208257 0x134c0e180b9028d 0x51e157827b0bd2 0x21ec37880d30ded))) (q (q (w 0xbfe0ad85fc85fb 0x162408a82fd099a 0x1da437b884101ee 0x56c0c243038662) (w 0xb7c26681859082 0x181c198846505fa 0x118a186c5dd0896 0x145c2ee844b1112)) (q (w 0xc962b589d28637 0x21042c482670636 0x2c3a28769026a 0x1c440c0871a826b) (w 0x7aa0c0c16d105e 0x99c3e687cb148a 0x165c03f80d10ad6 0x1d4c3d582cd1082))))) (q (q (q (q (w 0x17bc22580a50302 0x164c30381110062 0x34c05c84d30c06 0x13244a3431b86c6) (w 0x56c2c488390bfa 0xcc439088410b36 0xb441c680848653 0x1ebc4a7802b06de)) (q (w 0x137c052859701ae 0x118c069831b0652 0x181c2c9813508ca 0x17bc2ee844b0c06) (w 0xc3408880310016 0x216269814709b6 0x2642052c0cd0551 0x124c09640d79082))) (q (q (w 0x134c060413580fe 0x181a0a3c0850966 0x23c0af42a98606 0x23e09d814901fa) (w 0x1d8a0a4c5dd118d 0x99c0478149064a 0x2c3a2875f0b12 0x5d438986df0bce)) (q (w 0x4ea047c4e102da 0x112c23383a7070e 0x222413c87130bba 0x142424984210ec6) (w 0x179c154808f0a0e 0xc7c1988841042a 0x136c3b484e10c0e 0x12cc26981470ebe)))) (q (q (q (w 0xc84409408f810a 0x51e08288228277 0x52612f826702ad 0x19520afc56b03ce) (w 0x119c1f5849f09c2 0x79e3c985dd0896 0x79c154c0f713c1 0x21426d870505be)) (q (w 0x1e8a0f3c08f050e 0x184c13b829505e6 0xb7e23383710a1e 0xac1cf896910b9) (w 0x195425985dd0896 0xc424f84d309c2 0x79c26d80850222 0x81c19188128607))) (q (q (w 0xa441a0833b04ea 0xc3617c80d31386 0xc0c26089110efa 0x21424f84d309c2) (w 0x79c0888031011e 0xb4c11741e789b6 0xc6e377808e8607 0x1bc430383310309)) (q (w 0x21425984d30636 0xc3448886f8830b 0x130427089a10062 0x127c269818501a6) (w 0x1d1a0c2c08f010a 0x1c520b5c71102d6 0x1dda18dc17702da 0x1c92192c8071406)))))) (q (q (q (q (q (w 0xac0c089010e7a 0xcc410a80b90b9a 0x180c30384670b26 0x1c44270865507d6) (w 0x17bc2ee844b02da 0x127c25984d30016 0xae088803109e2 0xac25984d304f1)) (q (w 0x60604281e7030a 0x1c8c39e89690e49 0xcc440782150bce 0x180c30385070b26) (w 0x134c2f7802b0302 0x79c27880850966 0x9543bb402b830a 0x6060bb84f1100e))) (q (q (w 0x179c0c083a11171 0x112c3038331042a 0x23c06984b309a6 0x79c0bb80850056) (w 0x13841864181830a 0xce60888031061b 0xc424f830d0301 0x130404781850222)) (q (w 0x22e20c0c0850056 0xcc424982150bce 0x112c48886070a0e 0x6140f384b309a6) (w 0x214015808f01a6 0xac26083390302 0x23c042849f030a 0x17ac0d289b68057)))) (q (q (q (w 0x23e13f86f8810b 0x294386815308cd 0x19da052c5dd0896 0x29605284fb080a) (w 0x234c2368355095a 0x112c27c84b3097a 0x43a0a9c02b0bde 0xcac1a3825d04ca)) (q (w 0xc4c4dd804e821f 0x606235832b021e 0x6020c2c5dd139d 0x112c07081851002) (w 0x386143805f0016 0x1be43788315021d 0x12f402f846b0f42 0x386015815301c2))) (q (q (w 0x2c07087a11001 0xb7c3fd40e18056 0xe8c37f89e9076e 0x19dc003883b06c6) (w 0x13ec2178421080a 0x13c423584970bba 0x17bc236837f02fe 0x1e25d84b50896)) (q (w 0x17bc2ee83690129 0x17c00384f88303 0x112c2f7846d0092 0xac0a980e111a6) (w 0x1c0528184800f 0x54c469817f08da 0x1e01585ef0896 0xcac1368235068d))))) (q (q (q (q (w 0x106c20e8602814b 0x210402740e1812e 0x54e2648876809f 0x5ac08888010149) (w 0x16240ac40a58016 0x3bc0f3c04f030b 0x5ac052871511a6 0x200427c84b3097a)) (q (w 0xac00381110016 0x146403685ca814b 0x60439a406d8c36 0xb4204ac0950702) (w 0x9040c841818b26 0x10e44ac85f90b6e 0x25212ec5e90b0e 0x2562f785dd0896))) (q (q (w 0xa5c14a86fd00d9 0x1efc3a2406d88ce 0x15ac22d427f8e22 0x1b7c21089a30ec6) (w 0x1daa186c16909f6 0x10bc309858f06e2 0xaf42e880fb0bfe 0x36c23386d5037e)) (q (w 0xc3424a80b901be 0x11ac413804f063a 0x44401884f10bba 0x17bc236804901de) (w 0x6744db430d8896 0x1c4c0da85e90632 0x3bc416827f061a 0x12f425988d30016)))) (q (q (q (w 0x9fe015800709f2 0x55c472828109ad 0x1fd42c9859d0eae 0x6143aa8841086e) (w 0x17bc077830d8f1a 0x12f438884b311a6 0xce6015800b09f2 0x12cc07782cd03cd)) (q (w 0x1c01584f911a6 0x8742fe41e78672 0x15ac133858903da 0x15a416f87228687) (w 0x108420283bb13d2 0x119c1b184fb085e 0x12ec25a837f013e 0x12f40f3871b00fe))) (q (q (w 0x11b44698049012a 0x9fc22585ef0bba 0xc401580a509f2 0x1e19c80070222) (w 0x1c1204ac0f70ded 0x96c02f409f81ee 0xcf2052c1c30172 0x27c46941e792e2)) (q (w 0x3bc3f9804e813f 0x294259805f11a6 0x1e8437b40a58056 0x252052c02b014a) (w 0xac05288d3055e 0x9ec17781b4812b 0x22a4005882d01de 0x25446985dd0896))))))) (q (q (q (q (q (q (w 0x23b423640a58056 0x179c2c7852b0a26 0x118c1b188890342 0x1d142f785dd0896) (w 0x2c3a2804f0016 0x96c454813484b7 0x112c41688d301de 0x1da400587450bba)) (q (w 0xac0038095014a 0x238c10a87de814b 0x96e46985e901de 0x9fe220856b0b69) (w 0xac05284b304b5 0x96e0058095105a 0xd0a16fc24b03c5 0x2d407c42ef80fe))) (q (q (w 0x12e42ee844b0702 0x1db4446876281f3 0x23e415e81b305de 0x162413387d110a2) (w 0x2c3a2882d009e 0x12cc12d88d301de 0x2560158095014a 0x1f2a052c0290065)) (q (w 0xe141b487cd0a86 0xac04f425b8f56 0x184c3b8409f800e 0x1eac2b582a08673) (w 0x12cc2648879128e 0x61413388390f96 0x34c390831d119e 0xb34077804f0896)))) (q (q (q (w 0x292150c00b0ea6 0x119c232829700da 0x3bc177804e814b 0xa8423284b3059a) (w 0x177400587530896 0x254003809f11a6 0xa84233825b0056 0xdfc00587530bba)) (q (w 0x234c22585ef08da 0x1c04a809f0056 0x1be4189810e813f 0x3bc235804f01ee) (w 0x96c07b880084b7 0x17c01588d30016 0x13942c3878684b7 0x13340c242a189d6))) (q (q (w 0x2104150860685df 0xbf4266815905de 0x3bc04f8287019e 0xa8604a802b11a6) (w 0x6cc0e085350e11 0x210421b82c10b26 0x614177c5c704e6 0xbc414c8706830b)) (q (w 0x12cc0bf829500da 0xa419c406d88ca 0x81437882f90522 0x3ec03682ef030a) (w 0x1240bf80ef00be 0xac46985ef08da 0xa8423384650966 0x177404a825b0896))))) (q (q (q (q (w 0x1b9202fc02b0f42 0x13a036c1010112 0x21dc0368159131e 0x1c5413c84eb09ca) (w 0x5ac3ff82030e5e 0x2e4069806d8636 0x27c04a80070016 0x9941a6408980be)) (q (w 0x164402741858656 0x1394372887702b2 0x1c5413c80df09d6 0x1b40b582030e5e) (w 0x80a036c7ff0636 0x5ae3ff874702ee 0x3ac17181d701c1 0x1ffc235807f026a))) (q (q (w 0x179c46d40e18016 0x3ae23288b90966 0x5dc4dd804f01c2 0x5ac3ff85dd0896) (w 0xe8407540e18016 0x3bc0278185064a 0x5140b580e111a6 0x177422587ff00da)) (q (w 0x1c01580890016 0x17c04f8095050e 0xcec12b896080db 0x133418640898682) (w 0x1c92070c5ef0e22 0x4d438d83850142 0x2861bf816d105e 0x22633d82d90111)))) (q (q (q (w 0x3ae266898f02b1 0xe14141847f0e49 0x1dc075871b0032 0xb3414d804f024e) (w 0x2c07080a105ae 0x28606980b901de 0x158c2cb82670b5d 0x17bc050846c81c3)) (q (w 0x17c01588d30896 0x28a050c095013e 0x1014208865b04a2 0x1884349857500e2) (w 0x184430c86130066 0x3e413a82910052 0x3ec4e182f90972 0x12401887110dba))) (q (q (w 0x112c233846507d6 0x4ac43f40718bba 0xd8c23284b30f1a 0x5b42ee844b08ce) (w 0xcc2ba87708147 0xa4405a80290c26 0x270c17c84b904ee 0x5b40ba80710146)) (q (w 0x12408880310016 0x1774225846708ca 0x28e00a823a8067 0x12cc077830d0e21) (w 0x2c2ee80a108ca 0xac469844b0bde 0x110c24983b8826b 0x3e4038874d00fa)))))) (q (q (q (q (q (w 0x2c07d8135028a 0x1241bf81110062 0x1774233836308ca 0x112c2f7846d0142) (w 0x17c036802b11a6 0x4ba038c095013e 0x1f603f8493059a 0x89427280db0285)) (q (w 0x56413c80eb063a 0x29413982bb065e 0x13c088803101f6 0x112c23284b3059a) (w 0x3bc03e871b01de 0x8542f387d2814b 0xb3415d88e108fe 0x186402685cb04e6))) (q (q (w 0xdac32a84a301f6 0x2941c2838106d2 0x12407781110062 0x119c23283eb0966) (w 0x11fc3d7404d8896 0x1f4349838b059a 0xa4405a80290c26 0xbe425c827304ee)) (q (w 0xcc038804d1386 0x12407781110062 0xac46985ef08da 0xfac003809f00be) (w 0x112c050846708ca 0x1e2ee809500da 0xae05f80cd0c35 0xce3bb88530e35)))) (q (q (q (w 0xe343ea85430fb1 0x136239808306fe 0x6cc0e085350fb1 0x147202fc5710ade) (w 0x1f642a187d506d2 0x15b42f785dd0e76 0x1c3ac85710ade 0x14d41c8406d8016)) (q (w 0x1c632686890372 0x2ac0e184b30181 0xdfc036807110e6 0x17c15e80ef08e6) (w 0x17bc2ee844b0b96 0x15bc0fc83cb0ae6 0x9ec00587590ae2 0x134c003876f055e))) (q (q (w 0x65c077804c80e3 0x21cc02f8641057a 0x112c03880050002 0x1d640f985ef0bba) (w 0x1dbc157827b0016 0x17c15e4005800e 0x1d642f788d301de 0x14026c00b000e)) (q (w 0x1c3b7827b055e 0x2740b68278800b 0x1c2c26d87270f9e 0x1c00280cf01a6) (w 0x4dc15e407189a6 0x172c02f827300da 0x17742b8844b0ae6 0x17bc003800b0eb2))))) (q (q (q (q (w 0x4ac4d0870a80db 0x119c1b184db0f9e 0x1774005875900e2 0x1c03687b10896) (w 0x17bc2e58273009a 0x15c42ee844b0ae6 0x1bbc385404d800e 0x2c003804d106a)) (q (w 0x8644204005800a 0x2e15c81e3000f 0x1502026c64f0e7d 0x159c293406d8b32) (w 0x9240ad40718b02 0x160c1bb852880fb 0x131c26581b68107 0xa6014865e812b))) (q (q (w 0x259204fc43d0a19 0x852050c38d0716 0x5242cf40a58ba2 0xa4205ac30b02b6) (w 0xb2408740bf803e 0x3ae26781528183 0x143c07cc18f0a3d 0x4ae503814c821f)) (q (w 0x4d6302841f0c0d 0x4de15c861513dd 0xc420a1c0690ee9 0x1cea0a4c2910fda) (w 0x16240a641538be2 0x5ae2c48840829b 0x8740d741858fea 0x6be11e8544832f)))) (q (q (q (w 0x165c3fa814d0b5d 0x151c384814d83ee 0x15543e541c3800a 0x86c0f541e38ea6) (w 0x5362a3814c83e7 0xc140c581ef1039 0x151c3128581119e 0x5dc43887cc8407)) (q (w 0xb4c429822f0e4a 0x70c0a682030eae 0x1d5a0e1c0050896 0x8660a682038406) (w 0x53416981f10ed9 0x140e1808f0432 0x7c646787068387 0x261a112c8cf0ea9))) (q (q (w 0x7c411282d304da 0x70c00285510a92 0x7cc12385ae83e3 0x1fc0c585810477) (w 0x1c4401987230436 0x1f2a019c315060a 0x91c13f85af0b02 0x20020f9c07f03e6)) (q (w 0x9460e180050aa2 0x1c1c0c5821b103d 0x1d5212bc3050dea 0x93c3d5425b903e) (w 0x7bc12d88a703e6 0x142a485510a8e 0x95c01983050316 0x15442a381f104a2))))))))) (q (q (q (q (q (q (q (q (w 0xce0e180050a92 0x1fc0c5821b0475 0x1bdc3a282cf0fd2 0xc3c18280330ec6) (w 0x15242a8854703e2 0x12019c1c3000a 0xce0e180330a9e 0x140e485510431)) (q (w 0x4400a86b88387 0x152410141f1802e 0x3020a6c225029a 0x140a6811108d6) (w 0x10da019c0330386 0xc4c0c5814d8b3a 0x50a019c0330387 0x87446741438452))) (q (q (w 0x1604289852708f2 0x15443bf87810bce 0x7ce2a381c90aaa 0x69c1bc83fb0f19) (w 0x179c28980710a4a 0x153c3bf87810b02 0x1d1c2a383a10aa6 0x20040eb407183e6)) (q (w 0x7cc3a386f900fe 0xcc00280710eee 0x2d605a80ea80e3 0x12cc05a886f0e29) (w 0x1dfc0488581119e 0x112c03887810a92 0x1d1c3ae85470bba 0x1c6019800503e6)))) (q (q (q (w 0x165c21b858901c1 0x1d1c2a487810123 0x2d6019800503e6 0x33c05a83a90efd) (w 0x1d742ee844b00e2 0x161c2db40718066 0x165c21b40b58872 0x15243c080e18d52)) (q (w 0x69e0388033000a 0x16b42d783b1035d 0x149446781910b32 0x15443bb87810a26) (w 0x16042f485470ab2 0x25cc1da815e835f 0x97c3bb85af0b6e 0x1e040c883090a9e))) (q (q (w 0xb942938513119e 0x16040d78747034a 0x142a381a70efe 0xce03885e90066) (w 0x12c2038c58902ad 0x16ba0afc5cf027e 0xc740a641a7847a 0x15344bb41af82b6)) (q (w 0x69e12381a683e7 0x80e23c82170a4d 0x270210bc1af05f9 0x133c2fb42198ab6) (w 0x9d4409421b8b1a 0x8960ad85fa843b 0x13b442b4229899a 0x51e16681468477))))) (q (q (q (q (w 0x86a041c5650105 0xd5c156421b8bce 0x91e105892c847b 0x1bf2127c451113d) (w 0x17c439e42518bc6 0x96e1a9872a84af 0x28ca132c5e50fc5 0xb4c42942798aae)) (q (w 0x8be164822e84ff 0x2202114c5e70451 0xd544f442998bca 0x2861aa80a08537) (w 0x43a150c5e10a41 0x1784487410f8a9a 0xabe2f2872c855b 0x43a12bc54b04ad))) (q (q (w 0xda437d410f8bc6 0xb5e033811a859f 0x116c04b8055009d 0x1fc22082e303ae) (w 0x15943fe4055820e 0x16b42cc819083af 0x6b41bc843d07fa 0x156c28982190a4a)) (q (w 0x17e20d6c5810bd2 0x12bc30442ef926a 0x9742d784d1047e 0x289c3c685810aca) (w 0x8fe46781910b3a 0x97637a80c90e21 0x1d5a182c74b0e99 0xc2e31287550a92)))) (q (q (q (w 0xc363a985510f99 0x1d2c18285530ea9 0x154c2ac87548627 0x6442ce85ac862b) (w 0x160411f88cf0882 0x17344a68214847f 0xdfc353853f0486 0x151c2f7844b08da)) (q (w 0x165c3fa8315060a 0x14185896909a6 0x16fc2aa80a28487 0x90c0f1810709ca) (w 0x151c2cb896912b2 0x1418a83050616 0x151c10188ee83c7 0x144c2c085e7000a))) (q (q (w 0x69c036424383c6 0x160428988cf0322 0x78c00285470486 0x1241f2825a80db) (w 0x11c423684f50152 0x9c1b180d109a6 0x1e34259846508c6 0x1b436d830d0742)) (q (w 0x177400285ef0896 0x28a024c1e30a2e 0x132c2cd80250aa2 0x11043c685ad098e) (w 0x1b62c085470db6 0x1b4121823f0359 0x1240f180050a8e 0x11b41bf89948093)))))) (q (q (q (q (q (w 0x17bc225896909a6 0x1b602480050a8e 0x3463b585490ed9 0x24dc47d84050535) (w 0x136c4df891308da 0x154c2a487d90f9a 0x69e00285ef0896 0x1c1c0d6c2cd009d)) (q (w 0x3bc07b845b03c7 0x136c4df84710842 0x17bc22581a70f96 0x1403680490a8e) (w 0x3dc0d68708834f 0x181c269847101de 0x1ebc220845b1082 0x17bc22585530a92))) (q (q (w 0x6b602480050a8e 0x11c407780f703c5 0x116c420860709a6 0x1f4c2a787ad0882) (w 0x151c2f7844b035a 0x69c03680050092 0x1774225837a834f 0x1e3425989b0835b)) (q (w 0x1c82121c1a703c7 0x17e40d784b310de 0x177422582430f1a 0x90e0d385810bce) (w 0xd04125887d0b6d 0x17e412dc4b305e2 0xcc12187d10ed2 0x179c28b80050a8e)))) (q (q (q (w 0x92019c1a70b02 0x1e3426384cb020e 0x179c22582ae8487 0x15214dc1a70b02) (w 0x17e44a78217059a 0x153c14d80d30f1a 0x142a3846b0486 0x1240d385810bce)) (q (w 0x15601984f100da 0x85e2c085e7055d 0x16b43c6859b0129 0x1db42a787630882) (w 0x1604036803300aa 0xce0028547034e 0x15638385490e11 0x69417283630359))) (q (q (w 0xce02481a70066 0x1262f481910bf5 0x1b62a985490f5d 0x1b43d6854f0fa5) (w 0x5c008836080db 0x17342fd41a7802a 0x5260c78148835b 0x15d414881950ec1)) (q (w 0xcac09a42438bc6 0x50e0a1818a8537 0x228a100c2f30401 0xcc38042af863e) (w 0x155418842e59342 0x131c26581c4860b 0x454502833a861b 0xc56123851e8623))))) (q (q (q (q (w 0xc4617c83b30621 0xbd617a82fb0cb5 0xd0217dc0210a41 0xc6e17b8291040e) (w 0x27aa192c5e31319 0xf941d5433982e2 0xd260d788388687 0x46416d803d0ce1)) (q (w 0x8143bc833b067e 0x3dc0b18167049e 0xc7c26988410656 0x1ef42f787f512d2) (w 0x32c06380330f16 0xcc3b282e5017a 0x59e228847082c7 0x58e01981630e01))) (q (q (w 0xb6e0c7845d1209 0x248a10cc5e70431 0xd1a172c29104ee 0x25a2169c26d05a6) (w 0x20c40d8434d89ca 0xc3c13d89830586 0xd3e32586c48363 0x54e3ed85c502a5)) (q (w 0x181a1a9c2c9130d 0x88c0e2884109ca 0xc342fd85f70b0e 0x70c1a94355820e) (w 0x16340e2435784da 0x244418684e50bee 0xaa438e43638536 0x98e13181568553)))) (q (q (q (w 0x63c48282e50e65 0x9f6030827c85cb 0x1f621b5c0611139 0x25fa1b6c56f04ae) (w 0x95c4468667046e 0xbe419d436d86da 0xc6406b819086e7 0xbea06bc27b058a)) (q (w 0x1e0a17dc89d032a 0x96c46743779222 0x1dfa12dc5810f1a 0xc421bcc7810a92) (w 0x2fc08d4311818e 0xbd634a82f4817f 0x6c21bdc4531009 0x26643e341b18bd2))) (q (q (w 0xdf63ac87d90f62 0xe06274848d0905 0x1ec21c3c55b04b5 0x240c0fa87590ab2) (w 0x25a43ec41f58b2e 0x33c3de439189d2 0x3843ec4399822a 0xe1c07c87d48737)) (q (w 0x15b43c183910f9e 0x1fdc3e387d90ae2 0xda415040f98fb2 0xe1e2ee87bc8543) (w 0x3bc08481150e15 0x226c46e43918172 0x42c086870b0d66 0xe7e13d80ef0212))))))) (q (q (q (q (q (q (w 0x3e43ac81c10135 0x7d41cd876f0bbe 0x26e3e387d90faa 0x176c07c80910eb1) (w 0xdf207cc7d90136 0x26e04d85550aa6 0x26c07c839b0edd 0xbc13388408137)) (q (w 0x7442a382b90eb2 0x46429e85330366 0xbe2f685710ade 0xdfc0778607056a) (w 0x260450786b30906 0x14f207cc8e709d2 0xdfc24089f90366 0x13a42f685710ade))) (q (q (w 0x33c021849883a3 0x172c49481150232 0x434359801b005e 0x17740e888d901de) (w 0x3e42eb84490f7a 0x15c40fe85731302 0xbe27485ed0f3e 0x13207cc4771091)) (q (w 0x45408c80cd00d6 0x24a407c848b01de 0x14d41bf83890366 0x15c42b781f90a66) (w 0x1ec42a785ed0f3e 0x13a4017848d0f7a 0x13623d8376805f 0x1d6419f81a905bd)))) (q (q (q (w 0xae4011831f1082 0xe643b7827b073e 0x15c42b785350366 0x164085810d0d66) (w 0x1f3c07785ed0232 0x1f1c04d804d005e 0x152412d87d481f3 0x1f3c02680f90a8e)) (q (w 0x1363e3809b005e 0x17ac0d58319111d 0xcac0f440f9836a 0x151c12d41a98f06) (w 0x163c0ad85f88357 0xc4442083310e4e 0x6ac29a81b3057e 0x3e43b785e70352))) (q (q (w 0xe1c2f685710ade 0xe64078861081f3 0xfd402581b90c92 0x17540ca818f05a2) (w 0x1e7c2b781f90ada 0xaf20e8c5490bda 0x1dbc0fac27b148a 0x13407c87d503a2)) (q (w 0x26c01787cf0ade 0x15bc0fa404d8f8e 0x17c1bf89ac81f3 0x17540c7875905a2) (w 0x15b42a480f90ede 0x26b202fc5ed0ade 0x14cc29a837f0366 0x1f542f381a90356))))) (q (q (q (q (w 0x17b42b8856f00be 0xe641cf876e80bf 0x7ec3ac40f981de 0x43435980230722) (w 0x248a0d5c7c70216 0x1a741688043074a 0x45406780bd0232 0x176c2a481ab0ede)) (q (w 0x17c07780f90faa 0x17b401787cf009a 0x26c3e3856f078e 0x1361478646805f) (w 0xe94308844f08cd 0x1314067811b00c6 0x7240dc86490d4a 0x1fbc3b782d505f2))) (q (q (w 0xf341e381f90966 0xccc178870b0f3e 0x262c46787d480bf 0x15b402f84fd0746) (w 0x153c29983890a6a 0xbc42f685710ade 0x175406787ea80bf 0x13e402686470966)) (q (w 0xb24269876f0eb2 0x17c3c183770586 0x1c2c017856d05e2 0x70c467404d8136) (w 0x1dbc3ac82db0faa 0x15b43c182c30592 0x1e344c587d480bf 0x13e427d84b30746)))) (q (q (q (w 0xcec18f860709a6 0x153c299804d00be 0x17b42b8856f0ada 0x136385802f0136) (w 0x115406586590b95 0x2024054802b0c22 0xf340fe8573110a 0xb5202fc79f0ae2)) (q (w 0x13ec26989110dc6 0x6e40e4805f085a 0x1a3434386510d3e 0x14d4025838f0d0a) (w 0xf1c0fc83cb0a66 0x26c2f685710ade 0x136026870b005e 0x1f54164825b0f05))) (q (q (w 0x151c2a885490eb2 0x1c2c017809b009a 0x43c3ea404d870e 0x5400886b280bf) (w 0x28c42e782150996 0x13a4303898111ce 0xb144ba87588153 0x1e7c0fe876f0932)) (q (w 0xc4404e82148197 0x172c19889290196 0x173c2eb84490582 0xdfc1c481b3112e) (w 0x17742a785330a6a 0x15cc24687b10bda 0x22dc3c185710ade 0x2a204ec7cf0f7a)))))) (q (q (q (q (q (w 0x180c303841d0662 0x274054c8d909d2 0xac4303409d8f9e 0x1343e784e9013a) (w 0x26c3e3870b005e 0xcec1788536805f 0x173c026c31f1082 0x17a04ec48b0c0e)) (q (w 0x134c27c84b30f1a 0xdfc40187cf013a 0x1e0c2a885ed0a66 0xb1c16588350ede) (w 0x4242b8856f0ada 0xaf419880a480bf 0xfd448b409d857e 0x2762b7809d0366))) (q (q (w 0x2963c181130351 0x179c15e8a450fa9 0x272065c56f0ba2 0x2762698109129a) (w 0x274065804d0c0d 0x13602f8109014a 0x1343e7848f0151 0x1f1c04d802f0212)) (q (w 0x1362e78482805f 0x119202fc57906b5 0x1714236409b90b6 0x50204ec409080e) (w 0x29605982eb02a2 0x28aa054c4c704a9 0x32e1ec845712d2 0xbe432f40f98152)))) (q (q (q (w 0x262c3e2410f81a6 0x15ec3c687c312d2 0x43c3b385e90bee 0x1c7c3e1855306d2) (w 0x1e3407c877b0f52 0x131c2838a1502da 0x3e605485dd0066 0x283c10f88bb02ad)) (q (w 0x17f42c485a90906 0x1e2409f8151035a 0x140c28383d908ae 0xb5c3744113898e) (w 0x1c0c3b380cf0f52 0x5ec41381130066 0x111c07c80a90a0e 0x120a089c4c70a06))) (q (q (w 0x115c2a9836912fa 0x108437f87030e0e 0x1e3405480330a06 0x150207cc0f9098e) (w 0x16a42d283470566 0x6b42fe83270b56 0x28c405980a50282 0xf6422b87891456)) (q (w 0x131c28381730a06 0x19c2a9893a814b 0x29437487c30f52 0x1e34223811301f2) (w 0xcc26385030842 0x23dc1b940a58152 0x1c743bc83551022 0x131c2838a1502da))))) (q (q (q (q (w 0x3dc50940a9814a 0x1c0437387b50f4e 0xbc447b833a8167 0x5e43bc88110bf6) (w 0x131c28380a90166 0x1ed207cc0a50196 0x5c407c87010552 0x131c28380a90166)) (q (w 0x140c22080cb014a 0xcc3b340a5898e 0xaa438040a98eca 0x2442059c0330152) (w 0xcc35e40cb89ca 0x44e178814281f3 0x31c2bd88670e39 0x1eec0c781490baa))) (q (q (w 0x11ac3f881630152 0x2ca09fc7010aaa 0x762059c46b050e 0x2ca0a0c22f0586) (w 0x1d3c3dc813f099a 0x2ce11781410eca 0x2ce05985e706c5 0x261401a80af0a29)) (q (w 0x1d9201ac0b302e6 0x5cc38e803513c2 0xd638080b301ee 0x120a057c30f119d) (w 0x22dc3da40b38726 0x20fc0c54035806a 0x262a09fc2c9068a 0x22dc060414186d2)))) (q (q (q (w 0x304445813e8183 0x39c117871f0192 0xd401988b70e06 0x33c4c287668183) (w 0x6c2073c0330172 0x260c18780af134a 0x2622057c0c10bd2 0x151c2aa87c304e2)) (q (w 0x1c7c08985f8827f 0x1d443b3878f10ce 0xa6c04641138bce 0x32c089858d0287) (w 0xfc3b385e5005e 0x39c057811b022a 0xd401980c10e06 0x32c26581428227))) (q (q (w 0x1f0c0a480350066 0x1ea4221813f0226 0x46c032806b0dd2 0x1c0c07380c10ea2) (w 0xd401980af0ece 0x139c24680b2806b 0x2e44c2887a80cb 0xd645b8034815f)) (q (w 0xd601a81771055 0x2ce04680330389 0x3061ae835f0905 0x452065c4e30149) (w 0xab2073c119003a 0x267c08a811b007e 0xfc010823c8227 0x45408d846908ca)))))))) (q (q (q (q (q (q (w 0x1040218538827f 0x7c20a1c4150232 0x1dea0a8c0cb1096 0x7ba0b1c779000a) (w 0x246423741718502 0xcc3db4173848a 0x13bc27681b682ef 0x17a0d4c2b702f3)) (q (w 0x60c24883b71422 0x160410c405f872e 0x114424f88b28357 0x6c62748602835b) (w 0x6ce2048383074d 0x183a013c027145d 0x30c39441c58bba 0x766227846483a3))) (q (q (w 0x14ca0fac0cf09fd 0x22d20fcc53512de 0x17a42ec41fb863e 0x41436641fd84f6) (w 0x34c42642198202 0xf540f3422f9386 0x81c31f41e78a1e 0xcec17088d503a6)) (q (w 0xc00481e70682 0x257a004c5db0a1e 0x7fc0e9c50f07aa 0x12a400482dd144a) (w 0x2f405585cb0d36 0x176c2878119022a 0x143c2a6896a8013 0x17842bb84628157)))) (q (q (q (w 0x4a4140815683ff 0x84c10583408253 0xaa608d86f684ab 0x42158c103090d) (w 0x6da104c2090726 0xace257841707ee 0x55a035c06b1211 0x27c0db42b58492)) (q (w 0x27e06588c9012a 0xae621a843d036d 0x16dc2da82230569 0x5c41a3422385d2) (w 0x15443fb876c82e3 0x24e40d442b5800a 0xdfc11d41a983ee 0xaec2e881e885ab))) (q (q (w 0x1d9c165832b0212 0x102427b41e9856a 0x16c2e2823d05af 0x1c4c08d81c50966) (w 0x161c01680af0bfa 0x1da41f18975046a 0x1dbc26984e902f2 0x1bdc2a882b50ece)) (q (w 0x244419585ed03d2 0xb438940af8eda 0x7a437b817900d6 0x1d9c05781a90ec6) (w 0x2bc2cb894b056a 0x2be21c89a880d7 0x9840d4c18b119d 0x1e6c511821e83d3))))) (q (q (q (q (w 0x18c02e8612856b 0x1d9c002876480c7 0x12cc43e42db891e 0x1064159860285bb) (w 0x25416e87688567 0x12444d542b38566 0xb7e20c860285bb 0x165c4ac817912d1)) (q (w 0x34606880a90a8e 0xb862db82b30f19 0x3442c0854703d2 0x16042a382e085d3) (w 0x144c3b642e181a2 0x151c3a282030aa2 0x1da424680ca85d7 0xb8c0bd430f8152))) (q (q (w 0x27c0bdc4cb0412 0xc3c24682290f1a 0x97c13782e90ed2 0x3442f3858105d6) (w 0x1d7412d82e10152 0x3462a380d105d2 0x96c3b480650129 0x179c10185d30152)) (q (w 0x7a43ae85810aca 0x92c2c085e70102 0x202032c1e90eba 0x5ea040c5810bce) (w 0xc3c246809f099a 0x20412d80a90ed2 0x7a43ae806504de 0x17da032c5650496)))) (q (q (q (w 0x159403285b70566 0x1da2032c5e70b02 0x12cc44c4081806a 0x5ee1bf8532813f) (w 0x71638982fd0389 0x4ca0f4c07911ad 0x254281413389a6 0x2a43b48441091a)) (q (w 0x3440c086028407 0x17b41bf80650ed6 0x1c4a0c0c3970eda 0x1da43b288950692) (w 0x2a426984e902f2 0x285a0c0c0a90302 0x80a114c7450ad6 0x2a43b4810709d2))) (q (q (w 0x7a417e82a88407 0x11641fd83b900b2 0x6043cd8483036e 0x7a63b282b30152) (w 0xb441fa804b0479 0x3a40e2899f12d6 0x7a424886f71156 0x3443b784b30eca)) (q (w 0x2a430185930406 0x25a43b6850f0bda 0x452068c0650ed6 0x124407786f705fa) (w 0x173c408804d0916 0x9240c080d1042a 0x13605486030c0e 0x8942fe815f00e1)))))) (q (q (w 0x56c41c81b70992 0x180c124804d00e3 0x1ac114404d8c0e 0x12cc17f871280d7) (w 0x256412084f9112a 0x1d942c384390b6e 0x1d6c45740d18406 0x244c27d89570966)) (q (w 0x1db42f680ab09f2 0x3442b585610e8a 0x161c3b2806b0eba 0x134c0bc83e30872) (w 0x2a43b7875f009a 0x80c032876b0742 0x9b 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,6980034645),(3,12819341489),(4,1315885541293805080085562145781456516143038483),(5,57128534180344007165771912),(7,98966516727957),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(17,8412530502476195242009),(18,1035947774888738918),(19,17614360203194986091019809019274780693),(20,3136216737647807332357),(21,15089819494548301324294),(22,13758898333),(23,876630),(24,548888),(25,712789),(26,1843393),(27,70126110225834137407889544),(28,121509458256037),(36,14765433006),(38,113263188017204),(39,101166613864598),(40,13825794191),(42,1035953268822188056),(43,1035941177416278183),(47,574474001627545014367587459225),(49,14647043593583743614985),(52,238715522013962260),(54,126459139653737),(55,178283314408939000453610389508),(56,8191282209218003968052),(62,131404458860701),(64,106114952462388),(65,125907840344228),(66,125906699329705),(67,6936768500367971557521),(68,14906752695288235204625),(70,981902380337037398),(71,83567179104280),(72,1892521),(73,8818295833249102749797),(74,1013431426019131444),(75,1035945575865442438),(76,35737148137501),(77,4280059002999605207060),(78,35667149065317488052002886),(79,14967087201),(80,262474421489161483201370275844),(81,981897982156013608),(82,123709958086872),(84,14362771508),(85,4353895527688920752169),(87,1044961021390299312),(88,127008962699465),(89,119861130412236),(90,127557107785904),(95,270245116378251269),(96,8191327264453851922564),(101,123709756735703),(107,12685058217),(108,8486371573100229017768),(112,1892533),(114,123708548292761),(115,1677901829),(116,468429892288651341),(117,995408780232728640),(118,12953518261),(121,292763115253374996),(124,80273342496855),(131,1843407),(135,382843356084346909),(137,32040260876468462656102420),(139,3726535066004918345748),(148,869295894830612630),(149,15369511103),(152,7969822190145161552008),(153,98962422366260),(154,1695934),(155,69520355926840925075423400),(157,2150158270771006118245676999884844),(158,999920078253432979),(159,287234129043011769866664484884),(160,35062833733975160203681865),(161,35667149065325185773805575),(163,104464947290247),(164,8117035822322343550996),(165,1099008066954502340),(166,1433772),(167,2150175604047360819385107185418256),(168,68010268680587348956217416),(169,4058752127208505663561),(170,6510215247),(171,12483674284),(172,129757137313942),(173,12685000861),(177,117660629925952),(179,531476439183843350),(181,1941695),(184,869299194305118387),(185,468430991934406678),(187,15033172055),(188,1004420928095289396),(189,7342335626572550955106),(191,5704802357),(193,1040449724912705683),(194,1941735),(196,105015844151461),(197,12953559214),(200,12685058222),(203,851279296895164548),(204,10773348923201055662084),(205,12685082805),(211,124809201172684),(212,15369511086),(213,15504023716),(214,51133398310982),(215,1548445),(216,15973753047),(217,35667149065323535231688772),(218,101167217868950),(219,981897982156111924),(220,1324083581899038726),(221,1324114368627269638),(225,1581245),(229,101167016542358),(232,14647097636781151133702),(233,4353900032388328071215),(235,1099004218328031428),(236,522468140014272531),(241,15368724567),(242,85765463941141),(243,35667149065325183559499823),(247,12953534641),(248,981897982156275784),(249,4280131070491999150116),(250,3726625148993387438105),(251,15503728817),(252,6612357717889013334045957464637512),(253,15101255743),(254,15168323765),(255,31435797966661147733557284),(256,122105418783588687511167017),(260,981902929958609095),(263,1818796),(266,134155184103598),(267,1031371049415385108),(268,963854443031330902),(269,15369609373),(270,2150158270771006118239079124811820),(271,1035941177416278150),(272,1071984268623061157),(273,1044949475578585264),(279,4280027468456700321821),(282,12953567421),(285,120410953269398),(287,127558718398645),(289,2150185501824687082370019671310342),(290,4058752127208035762198),(291,490934144717955118),(295,64877293658137),(296,454892702778163205),(298,7315398701),(299,495452590638293065),(301,127558717546561),(302,6198808653876867432469),(305,102266461061265),(306,382838957635182617),(316,3800484189480675614761),(318,22541934731269),(319,106114214764697),(324,727944410248868925175312482327),(328,32988905898004),(332,414377898519330836),(333,1695937),(334,127008761372873),(335,4021809092317285990444),(336,3837377684775725768740),(337,846777897163456660),(338,8523364151435908554902),(341,53332488593477),(342,262473817100029646078455365636),(343,101165136601139),(344,7969961829224420679827),(346,69521425968616984666554568),(347,127008492937417),(348,1013429776953016372),(359,3726625153942532038697),(360,4353927054535982620742),(361,869299194304995481),(362,120410952876103),(363,292185285143130410515008553039),(364,14905446628856040955950),(365,8302012213254752632884),(366,999917328870744217),(367,14899880143),(370,2109620688057955812204622354128902),(371,4280113056093489889316),(375,16376242364),(378,2150098845719558013830939430526982),(381,35062686146509019644370949),(382,810733705034899477),(385,106114214789273),(386,486444288650321940),(387,104466155503782),(389,126459139391593),(390,123709890871380),(393,125357748715625),(394,2353017036080757977688354706538532),(395,382843355278901268),(397,35737685041172),(402,454892702778335252),(404,1076483469062438940),(412,1013431976714281105),(417,3837287601237500936200),(420,1679517),(421,7121298999746992775313),(422,15503991003),(423,3006759),(424,80273342496835),(425,106115489988777),(427,1581225),(428,99517346291862),(429,108311694327940),(430,109411205955716),(431,116008275722372),(432,124804368744580),(435,35062686146509022597587017),(437,29139809804293),(438,4665209255016674736903205031583810),(441,35738289086493),(442,11953940561512800755716),(444,1035953271506542656),(445,531476438914899987),(448,1013428127752855750),(462,15436906723),(487,15053020595190753755202),(489,112709740839044),(491,113809252466820),(493,382835107062530056),(494,120406322233476),(496,56631627399206),(500,1818831),(506,60480052568102),(508,130857454641328),(516,4353900032388126875727),(522,56631627014151),(537,1013430875927609497),(539,1949868),(564,50583239688212),(567,51682885550102),(570,53332152991769),(580,1013431976379072665),(607,8275485593014008022767903345057858),(639,3726625148993387438100),(640,35667591764660558150385714),(653,53332622827535),(686,262463237744553761983627837444),(698,454899300049461268),(703,200118431744044),(714,201218077605934),(732,436895897461628957),(733,13429698115552707969092),(734,15839232179),(746,59380540940324),(774,1751936540138848260),(777,1787965337157812228),(779,1751958533056086060),(780,1823994134176776196),(781,1842008532686258180),(782,3984965149814021595204),(783,19275834343267866352692088810019897350),(786,126459138875433),(788,12684107838),(793,125359224553536),(794,207993875794555023565875363844),(795,3252503),(797,3318043),(805,3252519),(807,1328598175166021636),(811,1783483730447679532),(813,1819512527466643500),(814,1842030525603495980),(819,14499618272979467206722),(827,123314344747336099095494722),(829,4362461201),(830,3252549),(837,3318087),(839,14942340130748496445506),(841,14610298737421724516418),(848,2150165702038314504837535380291612),(851,127007083511974),(852,1482925),(853,52231030382612),(857,80273342496875),(859,1026900988382969956),(860,900800198816596040),(862,80273342496852),(867,864771401797632064),(870,963850593599782998),(871,1035908187637710950),(872,684627416702812184),(873,1008886589873487968),(875,657604719426961424),(881,1818805),(889,463926291520200745),(903,3837386660635610390535),(908,35062686146492527439945764),(920,972895731106496665),(921,3837377668281373466665),(923,531472589483352083),(924,463918595274121235),(933,125357748199465),(944,19275956037725488262696618093675855876),(963,981897982155882520),(964,123709756727450),(966,1876188),(968,1071984270032773325),(973,120411020517574),(974,35737685065757),(985,3837233542096905895941),(1003,53332018856013),(1005,463922444504809545),(1010,46732801155094),(1015,14765490357),(1018,1892542),(1019,1892545),(1023,101715093749800),(1028,22541666254865),(1037,968384434159108228),(1040,101167016362047),(1044,1556575),(1045,12953321625),(1046,101715093651496),(1051,14765629628),(1052,13758857373),(1056,1564844),(1061,123709958062285),(1062,522464290582978580),(1063,15100977309),(1064,15839494323),(1068,65289410679057909577621637),(1073,1949889),(1077,3837377660034230853670),(1082,8412616123095850721344),(1083,981897982156210240),(1089,15504023750),(1091,1099002568590942386),(1092,8412616116498780954676),(1093,10133643284),(1094,463926292795432998),(1095,1098981675520925860),(1096,9002839869819446468756),(1097,382835108740366361),(1098,53332622876701),(1099,1013428127752831126),(1100,14966071388),(1104,29138736037907),(1106,1040437078246555688),(1111,35738154770449),(1112,1867893),(1114,15101255870),(1115,15101255873),(1116,68916151280401209981665300),(1118,109413756452999),(1120,6161744005855139651682),(1121,604180027954741832651149353093),(1126,126457259827241),(1127,1876156),(1128,463918595878494230),(1136,12349489327),(1138,4353927054535982620710),(1141,5838675976),(1149,6510329933),(1150,123709823844559),(1151,15302295669),(1154,454896551270432809),(1157,4021795574921199894572),(1158,968389381894357087),(1160,1818817),(1161,6510305365),(1162,125359158239364),(1165,1787975785739788313),(1167,522470889196527684),(1172,5704458259),(1180,127007351972016),(1182,8412679160296561352741),(1184,6510313551),(1185,32038674249289998237229062),(1187,1008926177124515936),(1188,14942227534160608165904),(1190,14831853662),(1192,4021795576570601553969),(1196,130857454641353),(1200,1783483730917580844),(1203,4353900032388126400519),(1204,1892574),(1205,4353900032388127006799),(1206,52231164887063),(1208,4353900032388327940143),(1212,995408777883877400),(1220,127558718455984),(1225,175),(1229,99517547618454),(1232,5838675988),(1233,53332622778385),(1235,14647012045846229434372),(1237,999917878962176153),(1239,7969961822626411495577),(1240,6510313559),(1242,122602056753181),(1247,6510272592),(1249,382841706011574301),(1250,57430765635211376213024841),(1251,108308070047764),(1252,22972247214602081519443974),(1253,130857722839121),(1254,7969961814928219381896),(1256,4021795574921199894565),(1258,454914145604149268),(1259,53332488708183),(1264,29139004497942),(1265,436895897662758932),(1266,436895897662758937),(1267,1013431976714756297),(1270,968375086901149849),(1273,15101190334),(1274,1031425481885646996),(1275,4279937388216808874004),(1277,3394583752918373408805),(1280,129757473112221),(1285,35738288988177),(1286,14899699867),(1292,1013430876934693072),(1293,1071986467646464175),(1298,4280113054993776877613),(1300,15089914069593136472110),(1302,120411020517526),(1303,2150190453584401461496005454520324),(1310,12818325564),(1311,31434469625427112065409032),(1313,382843355748802585),(1314,91816603738213),(1315,127558718603460),(1318,201218077605927),(1319,3726625148993857298457),(1323,463926292795170823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2080858 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x132032c2710695 0x13405484ef07d2 0x1ae2778602809b 0xae428140d18b36) (w 0xb6c04a84e9014a 0x242c30e415f8152 0x81427e84270846 0x12742588a0d02ae)) (q (w 0x1343b185530ebe 0x167430382150b9e 0x25420c0c4bd0c06 0x108c30e833d123e) (w 0xbc40e1875d09fa 0x6040db85870bfa 0xc7c0388713097a 0x1d7c30186070b3a))) (q (q (w 0x1c602687630aa6 0x17f44da81af0e25 0x222403881790b0e 0x1da405488ff0eca) (w 0x1343b1855302be 0x48424140718ed6 0x247c4e841218916 0x101c213861d03fe)) (q (w 0x22240bcc4f909fa 0x1da403884b30eca 0x1d8c2a9875f02be 0x1c647f876b009a) (w 0x42e141810b0579 0x180a0afc20d0a45 0x60630382150492 0x15720aac42302a9)))) (q (q (q (w 0x17b428789710286 0x276202809c836f 0x71608281010d79 0x7a638180c70e3d) (w 0x269a101c52f06d9 0xc8430b420d81e2 0x22440e542158646 0xcc381422584f6)) (q (w 0xcc3a842298e02 0x622120c74f047b 0xe40d541898502 0xb4201cc5810296) (w 0x52e2f683e1149a 0x2920d5c1090431 0x133419c40a589ca 0x2be2b280ae8433))) (q (q (w 0xb7a124c4590561 0x17840a0427189de 0x88e00382228283 0x27211fc565047d) (w 0xda40ff409d8be2 0xaa61f386a083ff 0x50a158c5e305f5 0x15240db41438a92)) (q (w 0x1fc24983be836f 0xae642083068567 0xb6e38d854f0e49 0xb7e1ae835f0e61) (w 0xb863e586f30f99 0x1f0c171c0330f71 0xbae21387d685d3 0x1dea103c2070a3d))))) (q (q (q (q (w 0x1eea17dc7790066 0x13a410c42ff8066 0x8663dd80330f8a 0x13a417fc2ff0f89) (w 0xc1c21e8502860f 0x9c42814307899a 0x32c183802509ce 0x1db2012c2ff099a)) (q (w 0x19c08d80cf109e 0x1eec24787090f5e 0x1bb401282ff091a 0x8e429d40258432) (w 0xd0c1d640678466 0x1b0c362866700c6 0x246c4b042198b2a 0x8e613582628467))) (q (q (w 0x17f2131c7370c69 0x162404a831f0c52 0x13a410780d1116a 0x46407a802a812b) (w 0xf3c34980630236 0x108c27d402b9252 0x3443c6807080c7 0x1d7c3b7802b0dee)) (q (w 0x12cc0aa82eb1226 0x1da4026876309f2 0x18a44674119812a 0x181c038826b863e) (w 0x134c01586f701a2 0x244c17581550232 0x2543b4804d0ec6 0x1c6054875f0ede)))) (q (q (q (w 0x244c17581550055 0x8ac118853a8057 0x19e2f68067067e 0x1d9204ac0e70141) (w 0xdec04a407180e2 0x25626d847501ee 0x4cc02689a30ec5 0x20ac3ae40a180e2)) (q (w 0xac37b40a980e2 0x1dbc02687630152 0x13e2026c7650ebe 0x1c4c25e80710266) (w 0x1d9402686df02de 0x13605080710eba 0x1d72050c0f708dd 0x13602680710102))) (q (q (w 0x16ca038c0210f65 0x166c21a8609000e 0x131c265808d09d6 0x2063c68581119e) (w 0x232054c7f50f89 0x23208cc4c70996 0x13f2099c4e509d6 0x2504089416f880e)) (q (w 0x8ae274820e8227 0x1f1209bc171026d 0x1c720b8c5ef0bda 0x4da118c71f0066) (w 0xb0c076413785a6 0x5dc3e040ed809a 0x20241f689c882ef 0x1ba4379870f03e6)))))) (q (q (q (q (q (w 0x1d443e1893d0e06 0x24f40f942718bbe 0x992161c7510f86 0x7d43bb426585e6) (w 0x1320fac77f0ef2 0x7d437c40238046 0x59e26a816683eb 0x1d3a169c1030909)) (q (w 0x1aa183c74d06d2 0x13b4051406b8b42 0x186c10688a0861f 0xc4626e83cf0d26) (w 0x17f42c3830f0481 0x12cc14d89110386 0x90444c89108483 0xa6e019874e8483))) (q (q (w 0x90612080350ea5 0x279425e82ab027d 0x1bd43ac871104ba 0x212c051413f8bba) (w 0x181212ec4e901a2 0x18a155c59d1436 0x13b415a406389b2 0x87414a42b587b2)) (q (w 0xcec1a0822d0636 0xc3e063831a843b 0x1320cec19d0099 0xa8c02642a7854e) (w 0x37606e804c8547 0x132071c0e30099 0x17ac02643278bd2 0x68e0d1804c8673)))) (q (q (q (w 0x132162c2c50099 0x9ec02642c7858e 0xc26184804c84f7 0x1320d2c1a50099) (w 0x223c02643198632 0x6460c8804c867b 0x1320cdc19b0099 0x230c02641b5836a)) (q (w 0xd16371804c8687 0x1321a5c6a90099 0x27d402643558fde 0x3e143800e86c7) (w 0x13206cc0d90099 0xd64026436d9336 0xbf614382fc86b3 0x132042c0850099))) (q (q (w 0x8fc02640e181c2 0x35e06b804c847f 0x65a024c0490099 0x7f40264197850e) (w 0x136112804c83fb 0x8961b8884d04a1 0x7c23385c91125 0x6ac093401f8042)) (q (w 0x123c15a4021859a 0x3540148290824f 0x15041fc81a68053 0x1ee445882e684a3) (w 0x81e1058206850f 0x26a105c4ed0c05 0x1b042bf409b8bca 0x21ac03880410c36))))) (q (q (q (q (w 0x289413b878f03ba 0x171c29083ed0522 0x177c2aa818f064a 0xd4a020c751060a) (w 0x9841a341dd84da 0xbe4500871e84c3 0x1c2d7430585e2 0x208419d43538c0a)) (q (w 0xdde0e1877a86e3 0xddc09bc2cb026d 0xb2e3bd832b0fee 0x268c27e849f0621) (w 0x1f1c37482710852 0x154428782b10f1e 0x1bcc2ef82c307da 0x9c638187510f86))) (q (q (w 0x7a408d81cf0081 0x23940a1827100ca 0x62c0d487c30a1e 0x1f140b880d90aa2) (w 0x1d4419585930b2e 0x1f0419586050e06 0x1dec01a82cb1326 0x10411a81dc8083)) (q (w 0x252020c77b0656 0x28bc14b4065849e 0x10c30d4095839a 0x3662ef89f68087) (w 0x26aa025c04b1285 0x42424d418b891e 0xd9421383a68353 0x73e069809a839b)))) (q (q (q (w 0x34c4e185c9042d 0x4fc25e816e83bb 0x22d209fc74f0e22 0xcc3a8816f947a) (w 0x163c42041e98e9e 0xcc3a888b50bf2 0x7a417885e70e9e 0x6420f4c2410e8e)) (q (w 0x108446785810556 0x1d4c3c684b309fa 0xbe404d41e983d2 0x9043a3874f01a6) (w 0x133c06880a2842f 0x7a410b87110992 0xcc3a8878d0966 0x27c3c641e98e9e))) (q (q (w 0x69c21c805e813f 0x1a9c14e84ef0ba6 0xe5c24882b70f36 0x16540fc405f8ac2) (w 0x199c34286c3034f 0x3a4212867b1226 0xc2c28785ed09fa 0x1d243ac805f0eae)) (q (w 0x11ac0f487550e9e 0x10240a741f98742 0xc2c2f684fd01d2 0x143c3a787490eb2) (w 0x17c0f487550eae 0x9043a383a103f2 0x22d403e85fc80bf 0x89203ec4cd0362))))))) (q (q (q (q (q (q (w 0x5ac30340e981aa 0x13240a7c4ed0bfa 0x6bc41c80a302d7 0x84c0af40a381a2) (w 0x7e64fd81fe82bf 0x242a109c1e90625 0x8962338217889a 0x118c2e584a31215)) (q (w 0x1784112828d042e 0x28c11e42118422 0x32c12e40a38e9e 0x32e14d8751091a) (w 0x8bc10bc4e90689 0x1c442f082410e8e 0xc1c14d87510146 0x32c3a781e90eaa))) (q (q (w 0xc1c10981788197 0x1d542f087490e9a 0x1c443a784bd03d2 0x17c09f41798146) (w 0x12f414d8751112a 0x5e405187110e9e 0x20da02fc0cb0ea6 0x21402f40a38996)) (q (w 0x15842228220810b 0x4fe2a581408197 0xebc1d3801d0085 0x8603d8020803b) (w 0x51c2b580970565 0xc7c02f81350122 0x110417c8373115e 0x5d437480e50e3e)))) (q (q (q (w 0xaf403b81aa8087 0x24f416681bd0016 0x214438c815b030e 0x1f0c2ed83050bfa) (w 0x4cc107400b899a 0x6bc00588390b12 0x154c2ed822f0e3e 0x2043e187b506d2)) (q (w 0x2384024400b8f52 0x464005827b058e 0x10c193400b820e 0x23421985870bee) (w 0x2c24980a50232 0x7b402f400b820e 0x1ee0d2805e8087 0x17a048c4db0f6d))) (q (q (w 0xfdc2d9407380e6 0x3961fb85ac812f 0x13fc22f81f90e65 0x155408cc2cf06d2) (w 0x4241ac414180be 0x5d62c38946828f 0xcec187822d0ec1 0x46c08a8341007e)) (q (w 0x5e606382f90bbe 0x23625784010119 0xcf40ce888b009d 0xb1419382a70172) (w 0x2ca027c0d704f6 0x17e409a84af0b0e 0xd2c42085fb068a 0x4d404640d7864e))))) (q (q (q (q (w 0x21042fd83450bf2 0x6961a5808d864e 0x53618c814d0321 0x8c0ba40d781ae) (w 0x233c2fc88b509da 0xd2c06888410c0e 0x5340d5c46b064e 0x13e027805f01ae)) (q (w 0x1ae206bc567148d 0x3e436684910282 0x3e436682df0d6e 0x179c0eb40f98d7a) (w 0x1adc35981128283 0x33c1b0835b0282 0xb7a089c6d30d7a 0xf4c1ee80b30922))) (q (q (w 0x15ac02f414d87ae 0x1a3c16c821c83af 0xd7c1c0811283d3 0x7c40a686d106ba) (w 0xf5c1e983dd0166 0x25ac0e981e88227 0x52402f83570d8e 0x44c25984bb096a)) (q (w 0x1b4c2f6850f0a92 0x33c14e83810d9e 0x50435b814d0da2 0xd441b086b303e2) (w 0x2cc1af835d06b6 0x17941eb83d307ba 0x1acc01541138d7a 0x50608986bd06a2)))) (q (q (q (w 0x154c02f80d70d6d 0x5361ad83610ab2 0x16042958197119d 0xd6c1b080d70bce) (w 0x50407c878681af 0x35c1eb83d307ba 0x4844da801881f3 0xd7c1ae830304fe)) (q (w 0xf4c1ee80b30d7a 0x5a4010412187ae 0x30c00e84290dae 0x1afc2dd84670172) (w 0x55417583cf0d1e 0x1b1c117891f0032 0x1adc1b480f90242 0xcc1a886b301ae))) (q (q (w 0x44c0a686bd0bca 0xf4c1ee81410f0e 0x1f94368401987ae 0x225c06080ef091e) (w 0x2cc1af835d09d2 0x1af41eb83d307ba 0xd5200cc0190da6 0x13a4099401d8966)) (q (w 0x30619682608043 0x21a01cc5e70071 0x17940744087863a 0x3a62a4814a81af) (w 0x19200fc0cd003d 0x143c0a140658be2 0x3e6133805e819b 0x17a089c19f00bd)))))) (q (q (q (q (q (w 0x9b402f4121833a 0x5062b3805e8267 0x17a0a1c56300bd 0x9bc02f414b8592) (w 0x5a60ef805e829b 0x17a0cbc25f00bd 0x1dc02f407f80fe 0x6760d1805e80ef)) (q (w 0x17a0cfc2cd00bd 0x6f402f41a3858a 0x7060e0805e837b 0x17a0d0c1a100bd) (w 0x6fc02f41df83c2 0x17e0f5805e837f 0x8620e3c1c9038d 0xd840fe41c98ade))) (q (q (w 0x1b1a00cc35f0032 0x49402141e1837e 0xcac09b41238246 0x7662ee81d8824b) (w 0x5e20f4c19f13d9 0x2fe06382f9017e 0x55a063c1bf0031 0x26ba0bcc0f9032e)) (q (w 0x41400c4197837e 0x62082c131025e 0x71a039c10500e6 0xa0c08582bb0662) (w 0x1fc03a80190306 0x1d6084812d00f2 0x29a03cc3f70bf9 0x17c1e0805107fe)))) (q (q (q (w 0x10ec1e881d7029a 0x29e0eb80b480a3 0x65a028c05102f9 0x67415140b59036) (w 0x62402f40e381c6 0x55a085c2bf057a 0x210414082bf037a 0x3e4021412d8396)) (q (w 0x4c603d8362825f 0x536468896d0fb5 0x5f63be87f70f99 0x161c2d6835300f1) (w 0x25a42cb84ed128e 0x14c0e3406b80d6 0x7bc13482b90252 0xcac1a380c10266))) (q (q (w 0x1e6276820e80a7 0x17dc0c883f70555 0x306193858705de 0xd2c02781470e09) (w 0x9c08b404f82ee 0x1f2c170890507ea 0xbe43e687cf0f26 0x9c0ee87b6804f)) (q (w 0x164c1078329040a 0x13b4105860712d2 0x7743e5402782ee 0x1edc06980f3031e) (w 0x3cc1a4872081e7 0x1df40278027128e 0x1aa013c17701a2 0xca4303404f8286))))) (q (q (q (q (w 0xd244a384ed0416 0x5dc035c72101a2 0x221c0ba85f681e7 0xb440f3804a822f) (w 0x17b44ac859307ea 0x6dc19b404b83ae 0x181c16e831f0e0a 0x173c025894709da)) (q (w 0x26c3d584b3022e 0x9cc13b82750aea 0x43c4e180d306d2 0xe7407982f901ae) (w 0x3443e787930f96 0x9c02787cd0f6e 0x56a025c77d02ee 0x5041a987210b3a))) (q (q (w 0x12c2c088cf03ba 0x12e3db80270efa 0x64443b859d0415 0x13e0e180d10182) (w 0xbc425981cf0ef1 0x3443c680eb0e2a 0x35e467804f0386 0x87c24d81030475)) (q (w 0x5ec11d40f3856a 0x3262f680c91116 0x32437c849105a5 0x164c064c77901e6) (w 0x1c5422c84ed0416 0xf02079c52f01d6 0x43e124821f00fe 0x124408bc87508d1)))) (q (q (q (w 0x2304160410f821e 0x3c44580b705da 0x164c142810f0df2 0x11642db85ad02f2) (w 0x143c2f685490a5e 0x1de438a80d30efe 0x75c4ea8776801f 0xfdc3bc80d3001e)) (q (w 0x3cc43b85870182 0x35c3bf85490a1e 0x34407587150966 0x21dc2c380e4816f) (w 0x1e042cb81430416 0x35c0688915016e 0xd4c2fe40b78032 0x50c10588770b0e))) (q (q (w 0x3a072c0d10b2e 0x12f40698019138e 0x45a007c7790e2a 0x34c25e800f0872) (w 0xd4c2ce815b0e2a 0x3042c3878101a2 0x34c4f1400f8ef2 0x43c0ac8714821f)) (q (w 0x21d452186f90206 0x17f4178800f03ae 0x642c380c10ef2 0x32438a400f81ca) (w 0x13b4105813d0b26 0x1524287800f10ee 0x34405b80e50f02 0x35c3bf801908b2)))))))) (q (q (q (q (q (q (q (w 0x34c25e8298801f 0x1c543bc80b7831e 0x143c079813d0092 0x82c4b4859d0f02) (w 0x1dfc2aa80d109da 0xd2438a40c981ae 0x21dc0608779016e 0x3443bf800f0192)) (q (w 0x242a007c01901ae 0x187448f81930366 0x3261b4850f03fe 0x2742029c14b00a5) (w 0x143c09f82e70366 0x3bc16a82d081cb 0x3ce2f680cf022a 0xb74084821f0475))) (q (q (w 0x1de2081c4ed08ae 0xde408186f901e6 0x244431985930f02 0x3ce06884ed0416) (w 0x3e411382f10135 0x161c107808b0226 0x1c5405b84bd01a6 0x45a045c7790692)) (q (w 0x44c07c804303ae 0x42403b87ff025a 0x1bc21284f680ef 0x32407a80f1055a) (w 0x1dc37c89e10236 0x12f405b808b09a6 0x1de438a85ed01a6 0x1dcc3bf878106f2)))) (q (q (q (w 0xd241f185df0036 0x6e06880f30022 0x50c452817904a1 0xcbc1a48715016e) (w 0x1de406087f50b2e 0x165c10580d10efe 0x7dc04b85fc80ef 0x542c380770386)) (q (w 0x22e06885970416 0x65415684dd05ad 0x25e28785ed0532 0x2dc38a80eb02b1) (w 0x4342ea857b0ef2 0x12f404d40b7831e 0x6bc0f4871505fa 0xbc4006801303c2))) (q (q (w 0x1e0405b85fd10a2 0x36068877f0116 0x16242c380790029 0x25a006c0d1001a) (w 0x12cc075871501a6 0xde43c1803b001a 0x35c3bf808b0f02 0x5c00c400d81a2)) (q (w 0x131c008c011002a 0x222c44b40138996 0x17b406782d106fe 0x164c3d687af0dfe) (w 0x1de200ac06d0362 0x10f443b4017806a 0x6cc0af829e806b 0x293c09f8469089a))))) (q (q (q (q (w 0x1dfc43a88b90a1e 0x1dcc2ee80cf0f1a 0x16da01dc7770a9e 0x1e60a0858501f2) (w 0x49c50c88fd0069 0x1e41074035891e 0x25e2ad87908117 0x26e21e858b0b65)) (q (w 0x2de0858113018d 0x31e1b982af01b1 0x6d40c881210679 0xc9c08480c986da) (w 0x37402640d3905a 0xd0c039404d8202 0x322039c27b105a 0xac3da40c9905a))) (q (q (w 0x39206cc78f0f52 0x253442840dd923e 0x3ae30382bb09a6 0x7a427c80571219) (w 0x17f42de85cf0966 0xc7c19d82f10bf2 0x424096858901d6 0x84202bc0d1033e)) (q (w 0x4fc1b482a112d6 0x6bc46787c30a1e 0x1f143d4823105d6 0x444018805702e2) (w 0x232075c5b9000a 0xd2c069808d8336 0x3ae00280eb105a 0x13f426984210115)))) (q (q (q (w 0x12cc0d782db112a 0x22e036878d119e 0x13408f811d00e5 0x67c19c81310192) (w 0x1ce04580ea809b 0x372045c14104b5 0xac37840c986d2 0xd2438d402b8692)) (q (w 0xad4008802b01bb 0x14017817f01a2 0xac06c87028057 0x126c2dc8005005e) (w 0x304008402b80e6 0x3ae06882b501b3 0x2361a581a30119 0x22c17580c905d1))) (q (q (w 0x5c43e287a90f1e 0x126c2ee802b01d6 0x2252015c073000a 0xfdc16d82231052) (w 0x233c06880110436 0xad403685470f1a 0x1f142a787a88193 0xac24d80330192)) (q (w 0x1284280402b80e6 0x10541a781b880e7 0x19c171888d01d2 0x153c1c2808b00c6) (w 0x153c3da838502e6 0x21044e282e28193 0xd2c416804d04f6 0x80c0d689d6809b)))))) (q (q (q (q (q (w 0x22c4171850f06ce 0x153c1c2808b00c6 0x1eec02b80c880c7 0x1c7202bc02b0f4e) (w 0x3ac00880bf0692 0xad43c587bd01a2 0xac02b87010936 0x15c03187b480af)) (q (w 0xac3d3878b0f76 0xad40d4823a8057 0xf8c0e6887706fe 0x21d43bf891f01ca) (w 0x17743b980d101ae 0x1e042a781630bda 0xae01587770ef2 0x34c02bc54f0095))) (q (q (w 0x1f342a780050f82 0x126c02b80ea80c7 0x153c00287c100c6 0xac3db87cd0f56) (w 0x15e0cf89cc8057 0x4240c585d706e1 0x193a031c4e9033e 0xa4c30f8289032a)) (q (w 0x4b42e485c5040a 0x3bc07d80fd029a 0x17b43c5819f02e6 0x3262ef87b5070a) (w 0xc7c03e83730de1 0x1f611588b50b12 0x183402e896707b5 0x171c13b81990c7a)))) (q (q (q (w 0x33c52782950522 0x17742f6806300fa 0x8ac102817f0052 0x17618f83728053) (w 0xa401288b50e4a 0xa60838012804b 0x1e32012c0250055 0xac03680638052)) (q (w 0x6042e7801480db 0x544009848f0f1a 0x13a40368025020e 0x293c17440158056) (w 0x1ea4040800b0452 0x560158033002a 0x3442c480130bf9 0x55c1768788804b))) (q (q (w 0x28c012859d0022 0x1b645a81b101a2 0x1f600a82f10056 0x28c2c48021041d) (w 0x54178807d060a 0x87a00ac02b0066 0xaa03ec5d7117a 0x2a051c015042e)) (q (w 0xcc04640d38066 0x1f200ac0150146 0x67c0c5848901a2 0xbc4012407d89d2) (w 0x96015822b02de 0xbdc17982371285 0x32407e8257111a 0xc343c6817305c6))))) (q (q (q (q (w 0x153c3de804d020e 0x5ca026c7b5070a 0x13840e440a381ee 0x284127824500ce) (w 0xe142f6854f01ee 0x1ed402687010e72 0x1e9c3c587bb004a 0xbea00ac02b002a)) (q (w 0x9600a802b00fa 0x34410b80130075 0x1be43bc85ed05f6 0xac00a8781004a) (w 0x134c44a87248027 0x960e18124802b 0x4c015c1c300a5 0xee01980408027))) (q (q (w 0x36c06f80b50031 0x66248819f00ea 0xdc06d80510411 0x3e409181a1016e) (w 0x1d40968a2d03ae 0x1fc0cf810900ae 0x196a01bc0130922 0x7c30c806f0cf6)) (q (w 0x24a408d831b01ea 0x42026c2650fca 0x6bc0688979029e 0x19ec32b40518692) (w 0x24a407a820d00de 0x33c026401f803e 0x11ac01785df00a2 0x134378405382fe)))) (q (q (q (w 0xbc2ef805305fa 0xe842dc817f08d6 0x3400d800e809b 0xbc026800d81ae) (w 0xdc009804b08d6 0x1440ee86f0801f 0x5ac008401b80aa 0x1360688349035e)) (q (w 0xc6c132817f003d 0x177c08d8115019e 0xbc00d801f819e 0x35c1bc401b88d6) (w 0x4c1d0800f0036 0xa44f3400f806e 0x3e009800f09d2 0x1d438e80b9018d))) (q (q (w 0x12440cf81090032 0x13438e40198ef2 0x1ef43c580bf0037 0x4c3bc80190e02) (w 0x24c3e1400f801e 0xc7c045805f0c0a 0x67c1a0833b0496 0x6603f800503ae)) (q (w 0x28a434586cb034d 0x143c0e9896b05b2 0xbc446787c3006f 0x1f1400983a10032) (w 0x140b887c10f8e 0xdc0e982428033 0x46c01f808b0f86 0x6438180cf0fca))))))) (q (q (q (q (q (q (w 0x143e087c50f8e 0x5c40bf80130742 0x1c7c0d788ce8033 0x16e401980538f86) (w 0x640bb82ff0a92 0x21640824019801e 0x1560b6807f033e 0x15200fc01f0e05)) (q (w 0x34c00f40558926 0xcc3e380130742 0x15e04087c2803f 0xbec007801f0031) (w 0x7140964019801e 0x19e04587b8803f 0x17442c480ef0395 0xaa42fd85fd02ce))) (q (q (w 0x26fc4d8896b0966 0x1e2c3de871d035e 0x164c5224075833e 0xc7c125860500be) (w 0x1d417c833b0f3a 0x19c0eb850f033e 0x4c03f87b70f76 0x3c0b887790f6a)) (q (w 0xf9c032405f8032 0x17c38089bf1362 0x1ed43dd87bd0f6e 0x2ca02fc00f0032) (w 0xc7c1258135014e 0x8c417c83730682 0x4c24980a500aa 0x17c00780190ef2)))) (q (q (q (w 0x184c30c808880ab 0x23ac07380bd00de 0x28c1c680f71342 0x1ed41d0878b0f7a) (w 0x15438080130f76 0x15600780190ef2 0x1ee43da81e30f6d 0x77c0b482b880bf)) (q (w 0x2cc057808302f2 0x210410789f309ca 0x1ee402f844100f2 0x643dd80550a92) (w 0x221a007c013001e 0xe7400cc01104f6 0xc9c068823f0182 0x4ba02ac00f0026))) (q (q (w 0x3bc0da805f8242 0x68c08d811500b2 0x154002808c80cf 0x164021406f801e) (w 0x2e41a0811b0496 0x1ec042813105e2 0x15243e140598346 0x4c01982ff047e)) (q (w 0x1be02a806f001e 0x18d4229800906f5 0x33407b89a101ce 0x67400f40098bda) (w 0x242a00fc82d0242 0x1754143825507da 0xc2407140758f16 0x4b402181c502f2))))) (q (q (q (q (w 0x1fc416805f003e 0x4c0eb806f001e 0x10e0eb8058803f 0x24073838b04c5) (w 0x15243c5814501ee 0x1ee43da85ed019a 0xcec10389608013 0x31417a86130682)) (q (w 0x74c004871d0176 0x15242878067019a 0x1c0402188b10f72 0x17b402a81d7003e) (w 0x1de43de878b0f76 0x26009800f00de 0x1ef404888fb00c9 0xac004400f8f6e))) (q (q (w 0x3e00787008013 0x17e2009c0390f19 0x7e2cb818506a6 0x7042a0802b8b9a) (w 0x21da01cc1430b2e 0x165c06880770416 0x30410580108087 0x41c06c405581a2)) (q (w 0x2601c800880b3 0xe619f82010675 0xe202fc0c303b1 0x184c30c831b12c2) (w 0x46c07880f500c2 0x16c3094061822a 0x1844b080bd147e 0xd0417b836b067e)))) (q (q (q (w 0xbac0aa868e80b7 0x13438d40619226 0x119c192837480cb 0x744001844f015a) (w 0x57402388fb01fe 0x11e33e86370062 0x119c19284bb06e9 0x30c227805f04ee)) (q (w 0x582001c5dd0006 0x1864022805f9052 0x3540388316808b 0x11c0224067831a) (w 0xbc0188061063e 0xf402f40458066 0xc7c02281db007e 0x18ec3ce89130272))) (q (q (w 0x18400180670c32 0xc419083230cb6 0xbc4b0867d0bba 0xccc02580090066) (w 0x11400081ba807b 0x192c019802f0cb6 0x20c1528624808b 0x100c23380110892)) (q (w 0x19dc1ba8187051e 0x28b427c88fb03aa 0x1774077815d007e 0x124400485550ab2) (w 0x102c0b080ff0002 0x134c27c84fb0cee 0x19409c80450c0e 0x16e400183411226)))))) (q (q (q (q (q (w 0x18dc32e8031063e 0x196c31d89610cfa 0xcc01783210646 0x242ac85510bba) (w 0xc63fa87cc8003 0xc42dc800100a5 0xc7c01e85510aaa 0x2332000c0090066)) (q (w 0x189201ec0090fea 0xc0201fc0090fea 0xccc0138341112a 0x1161a284d30012) (w 0x1c1430389b50de1 0x114000870300a2 0xbc18f82150cd6 0xd02000c3210066))) (q (q (w 0xbc400e404585ee 0xccc013834109f2 0x1141a284d30012 0x5fc02d40018002) (w 0x54303401d8012 0xc405480b1009a 0x742a8803d007e 0x560048033005e)) (q (w 0x233c01181ab0f81 0x24019834105e2 0x618f8001002a 0xcc020802f0019) (w 0xb409b86f0802b 0x225400880150386 0x181c06884d309da 0x7601980410fea)))) (q (q (q (w 0x12c38287f70049 0x35c01f401d803a 0xb602687228047 0x12cc00480d70292) (w 0xcc020889509f2 0x2544354031819e 0x19c08d80690f96 0x5f40e1806b119e)) (q (w 0x1aac0bf80310096 0x1774004801d019e 0xcc0208023005e 0x51a00ec31f0002) (w 0x6aa018c08f0696 0x1040048031009e 0x400e80318066 0x1dfc05887768003))) (q (q (w 0x7ec000401d8fee 0x2c1198702807b 0xbc004803d0f1e 0x10201ec0010066) (w 0x401e803303f6 0x1f0c17e8574807b 0x20400580590692 0x83c01084e50082)) (q (w 0xcc01e88b5040a 0xcfc000c31f0002 0x36006877c8043 0x63c3e588950e45) (w 0x17f417e84b30532 0x340e18125119e 0x13b40088587009a 0x1fd430380d109a6))))) (q (q (q (q (w 0x1401780090062 0x5201ec021001b 0x35c19580310086 0x541958026802b) (w 0xf400480210063 0xf419f8040807b 0x13a000c0050002 0x1e344f3803503ea)) (q (w 0x22dc014806d12d2 0xd6004802989d2 0x2400280290081 0x4a000c0010042) (w 0xac14e40138162 0x242a380130e96 0x1e0419580228027 0x15542ac8551003a))) (q (q (w 0x8400ec03b0012 0x27c30340018002 0xbc03080388043 0x8e004817f000a) (w 0x241998021004d 0x146c0b2402184d6 0x4ac013402989ba 0x84004800d002a)) (q (w 0x9d41b78314802b 0x63c48287330b8e 0xa425f868e8043 0xc31d89130272) (w 0xcd40bf85b90046 0x28a434182d905e6 0x2412685dd0042 0xb4002802f0002)))) (q (q (q (w 0x30400c40038b72 0x9c00180d1064e 0xccc00a839d0012 0x24018800c8007) (w 0xd12001c003001b 0x562dc889509a6 0x9340108279006d 0x6bc46782e9034a)) (q (w 0x10400080150e3e 0x5c42ee8009000a 0xbc00187c50f82 0x11144c44003800a) (w 0x233400e82590dda 0xc2a385510c4a 0xe000824b0012 0x156c00cc5e7003d))) (q (q (w 0x464375401d8006 0x24e42d980dd087e 0x34410580110b0e 0x165c000824b0012) (w 0x7400182590b72 0x165c02a80010012 0x32c3d4401f8006 0x541188119010e)) (q (w 0x38437487c31082 0x96400e801f0152 0x14bc000824b0012 0x5600280030b2e) (w 0x16002800d0081 0x141998015004d 0x643e140058012 0x242aa85470026))))))))) (q (q (q (q (q (w 0x140018033001b 0x22d2002c0630007 0xc002802d00ba 0x15c00184e9068a) (w 0x1b2002c0030066 0xd14126802105e2 0x1400080090bba 0x692002c00309d2)) (q (w 0x195c19d826505e2 0x2c114891b0466 0x93412980050f1e 0xcc01780090002) (w 0xd402040018006 0x1f4a002c0030066 0x15442aa800d00c6 0xcc00480050002))) (q (q (w 0x17438e40018006 0x402683450c0e 0x25c4055813a8007 0x1e741b98099096e) (w 0x3043c6871d0f72 0x17b43c587bd009a 0x12cc00087b70012 0x13b400884f911f6)) (q (w 0x1edc00184d309de 0x2522001c0010f76 0x282c47d8039013a 0x164c18f89bf02a6) (w 0xd1430186070122 0x1ed43dd87b70f7a 0x1600480030002 0xb9403a828b00e5)))) (q (q (q (w 0x295c287818f0292 0x12cc04e878d0f72 0x17b427c84fb11f6 0x54c2ef80010012) (w 0x2e26986050b26 0x1b9c4df82391395 0x18044208a0b0b12 0x122006c31f065e)) (q (w 0x1814005859d129a 0x2400087bb001a 0x1ed43db800509a6 0x6a001c0030002) (w 0xc7c00687b506e6 0x165c07087f50c06 0xc3db8009000b 0x93412340038002))) (q (q (w 0x241438e82750f3a 0xfb42fe82f1035e 0x1bcc0c781f30af6 0x41c186878d0f72) (w 0x177c00480030002 0xd12005c0010f76 0xc005805909ca 0x26c00385fc8017)) (q (w 0x61421b830d0022 0xd342cb81070fea 0xe00180010016 0xc2a880050f75) (w 0x42002c0010012 0x1e2cb834d012e 0xe5400380050f6d 0x1eec3d387b91106))))) (q (q (w 0xc2a885590aaa 0x1de2001c0010012 0x160008003004a 0x9f408d80690129) (w 0x164c38e81e507ea 0x35c302804d0f72 0xcac004878b0f7a 0x177c00080030ef2)) (q (w 0x1eec002870101da 0x1e00080030ef2 0x1c3da8005001d 0x1de2002c0010f76) (w 0x165c000800310c6 0x40018017000a 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  intro h15 h16 h28 h44 h60 h64 h81 h91 h106 h120 h126 h127 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u124 := (R u60 Z3052 60)
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u120 Z3292 120) 126) 127)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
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
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2080858 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1062 85),(R u101 Z1939 101),(R u127 Z3257 127)⟩,⟨Z190,(R u121 (R u91 Z1274 91) 121),Z2211,Z3639⟩,⟨(R u91 Z541 91),(R Z1525 u62 62),Z2465,(R Z3929 u106 106)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1770,(R u126 (R u120 Z2790 120) 126),Z4072⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1109 85),Z2011,Z3352⟩,⟨(R (R Z377 u16 16) u136 136),Z1334,(R u37 Z2281 37),Z3694⟩,⟨Z598,(R u15 Z1556 15),(R Z2565 u178 178),Z3952⟩,⟨Z922,Z1818,(R u127 Z2849 127),Z4092⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1159 85),(R u120 Z2054 120),Z3493⟩,⟨Z466,(R (R u91 Z1393 91) u123 123),Z2347,Z3817⟩,⟨(R (R Z665 u69 69) u79 79),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R Z2642 u123 123),Z4005⟩,⟨(R u91 Z971 91),Z1870,(R u57 Z2923 57),Z4124⟩⟩,⟨⟨Z155,(R u120 Z1217 120),Z2135,Z3547⟩,⟨Z497,(R u21 Z1462 21),(R u15 Z2400 15),Z3903⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R u101 (R u65 Z1704 65) 101),(R u120 Z2679 120),Z4037⟩,⟨Z1026,(R u101 (R Z1904 u69 69) 101),(R u57 Z2954 57),Z1026⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u21 Z1078 21),(R u37 Z1961 37),(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨Z291,Z1293,(R Z2221 u123 123),Z3647⟩,⟨(R u91 Z548 91),(R u126 Z1533 126),(R Z2485 u128 128),Z3933⟩,⟨Z894,Z1775,(R u126 (R u120 Z2794 120) 126),Z4080⟩⟩,⟨⟨(R u1 Z45 1),Z1129,Z2029,Z3380⟩,⟨(R u1 Z408 1),Z1338,(R u37 Z2290 37),Z3743⟩,⟨Z613,(R u127 Z1583 127),Z2590,Z3956⟩,⟨Z926,(R (R Z1840 u44 44) u164 164),(R u120 Z2897 120),Z4104⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1170 85),Z2064,Z3500⟩,⟨Z472,(R u91 Z1425 91),(R u126 Z2365 126),Z3824⟩,⟨Z678,(R Z1655 u128 128),(R u60 Z2649 60),Z4020⟩,⟨Z989,(R u37 Z1879 37),(R u57 Z2928 57),Z4128⟩⟩,⟨⟨Z160,(R u120 Z1223 120),(R (R Z2143 u44 44) u170 170),Z3560⟩,⟨(R Z508 u106 106),(R u85 Z1475 85),(R u127 Z2414 127),Z3908⟩,⟨Z814,Z1726,Z2689,Z4041⟩,⟨Z1039,(R u37 Z1908 37),(R u126 (R u121 Z2979 121) 126),Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1083 21),(R u37 Z1971 37),Z3319⟩,⟨(R u15 Z308 15),(R (R Z1309 u28 28) u154 154),Z2258,Z3663⟩,⟨Z565,Z1540,Z2511,Z3943⟩,⟨Z899,Z1788,(R u126 Z2799 126),Z4084⟩⟩,⟨⟨(R u65 Z65 65),(R u21 Z1133 21),Z2042,Z3412⟩,⟨(R u65 Z441 65),(R u91 Z1373 91),(R Z2325 u125 125),Z3749⟩,⟨Z617,(R u127 (R u91 Z1597 91) 127),Z2610,Z3989⟩,⟨(R Z932 u81 81),Z1845,(R u120 Z2908 120),Z4108⟩⟩,⟨⟨(R u65 Z126 65),Z1190,(R u57 Z2076 57),Z3506⟩,⟨Z477,Z1434,(R Z2377 u106 106),Z3868⟩,⟨Z700,Z1659,(R u60 Z2656 60),Z4024⟩,⟨Z999,(R u101 Z1889 101),(R u121 Z2934 121),Z4136⟩⟩,⟨⟨Z165,(R u120 Z1228 120),(R (R Z2193 u44 44) u171 171),Z3602⟩,⟨(R u15 Z513 15),Z1500,Z2435,Z3918⟩,⟨Z818,Z1732,(R u37 (R u21 Z2719 21) 37),Z4045⟩,⟨(R u21 Z1046 21),(R u37 Z1913 37),(R u57 Z3013 57),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R u85 Z1104 85),(R u101 Z1987 101),Z3325⟩,⟨Z354,(R (R Z1314 u28 28) u154 154),(R (R Z2273 u106 106) u124 124),Z3670⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u126 Z1544 126),Z2551,Z3948⟩,⟨Z906,Z1800,(R u120 Z2839 120),Z4088⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1144 21),(R u120 Z2049 120),Z3445⟩,⟨Z459,(R (R u91 Z1389 91) u123 123),Z2336,Z3774⟩,⟨(R Z643 u5 5),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2618 u179 179),Z3997⟩,⟨(R Z957 u27 27),Z1866,(R u57 Z2916 57),(R Z4116 u106 106)⟩⟩,⟨⟨Z141,Z1199,(R u121 Z2106 121),Z3522⟩,⟨Z484,(R u21 Z1452 21),Z2387,Z3895⟩,⟨(R u15 Z735 15),(R u37 (R u1 Z1678 1) 37),(R u60 Z2667 60),Z4028⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1895 101),(R (R (R u121 Z2945 121) u123 123) u125 125),Z4148⟩⟩,⟨⟨Z182,(R Z1256 u27 27),Z2201,Z3632⟩,⟨Z521,Z1512,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3925⟩,⟨Z823,(R Z1760 u106 106),(R u101 (R u85 Z2745 85) 101),(R Z4068 u106 106)⟩,⟨(R u21 Z1052 21),(R u101 Z1934 101),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R u21 Z1052 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1958,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨(R Z270 u5 5),(R u121 (R u91 Z1277 91) 121),(R Z2217 u123 123),Z3641⟩,⟨Z542,Z1529,(R Z2482 u128 128),Z3930⟩,⟨(R u21 (R u1 Z847 1) 21),Z1771,(R u120 Z2791 120),Z4073⟩⟩,⟨⟨(R u1 Z40 1),(R u85 Z1111 85),Z2016,Z3359⟩,⟨(R (R Z378 u16 16) u136 136),Z1335,(R u37 Z2284 37),Z3696⟩,⟨Z602,(R u15 Z1561 15),(R Z2567 u178 178),Z3953⟩,⟨Z923,Z1819,(R u127 Z2850 127),Z4093⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1166 85),Z2055,Z3495⟩,⟨Z469,(R u91 Z1421 91),(R Z2353 u62 62),Z3820⟩,⟨(R (R Z670 u69 69) u79 79),Z1634,(R Z2644 u123 123),Z4006⟩,⟨(R u91 Z980 91),(R u37 Z1873 37),(R u57 Z2925 57),Z4125⟩⟩,⟨⟨Z156,(R u120 Z1218 120),(R (R Z2138 u44 44) u170 170),Z3551⟩,⟨Z499,(R u21 Z1464 21),Z2409,Z3904⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),Z1712,(R u120 Z2680 120),Z4038⟩,⟨Z1036,Z1905,(R u57 Z2955 57),Z1036⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1080 21),(R u37 Z1962 37),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨Z292,Z1294,(R Z2222 u123 123),Z3649⟩,⟨(R u91 Z554 91),(R u126 Z1536 126),(R Z2486 u128 128),Z3934⟩,⟨Z896,Z1782,(R u120 Z2795 120),(R Z4081 u106 106)⟩⟩,⟨⟨(R u65 Z62 65),(R u21 Z1130 21),(R Z2032 u56 56),Z3385⟩,⟨(R u1 Z414 1),Z1339,(R u37 Z2296 37),Z3745⟩,⟨Z614,(R u127 (R u91 Z1586 91) 127),Z2592,Z3981⟩,⟨Z927,(R (R Z1842 u44 44) u164 164),(R u120 Z2901 120),Z4105⟩⟩,⟨⟨(R u1 Z104 1),Z1182,(R u57 Z2067 57),Z3501⟩,⟨Z473,(R u91 Z1426 91),(R u126 Z2369 126),Z3825⟩,⟨Z689,(R Z1656 u128 128),Z2650,Z4021⟩,⟨Z990,(R u37 Z1880 37),(R (R u57 Z2929 57) u185 185),Z4133⟩⟩,⟨⟨Z161,(R u120 Z1224 120),Z2170,Z3598⟩,⟨(R Z510 u106 106),(R u85 Z1481 85),(R u127 Z2416 127),Z3910⟩,⟨Z815,Z1727,(R u120 Z2692 120),Z4042⟩,⟨Z1040,(R u37 Z1910 37),(R u121 Z2981 121),Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1085 21),(R u37 Z1972 37),Z3321⟩,⟨(R u15 Z317 15),(R (R Z1310 u28 28) u154 154),Z2267,Z3665⟩,⟨Z567,(R u126 Z1541 126),(R u121 Z2516 121),Z3944⟩,⟨Z901,Z1796,Z2806,Z4085⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1140 21),(R u120 Z2043 120),Z3413⟩,⟨(R u65 Z443 65),(R u91 Z1375 91),Z2329,Z3756⟩,⟨(R u15 Z621 15),Z1606,(R Z2615 u179 179),Z3990⟩,⟨Z936,Z1848,(R (R u120 Z2909 120) u128 128),Z4109⟩⟩,⟨⟨(R u65 Z128 65),Z1193,(R u57 Z2080 57),Z3517⟩,⟨Z478,Z1437,Z2382,Z3870⟩,⟨Z719,(R u37 (R u1 Z1666 1) 37),(R u60 Z2661 60),Z4025⟩,⟨Z1001,(R u101 Z1890 101),(R u121 Z2942 121),Z4141⟩⟩,⟨⟨Z175,Z1235,(R (R Z2194 u44 44) u171 171),Z3604⟩,⟨Z516,Z1501,Z2437,Z3920⟩,⟨Z819,Z1734,(R u37 (R u21 Z2720 21) 37),Z4065⟩,⟨(R u21 Z1048 21),(R u37 Z1914 37),(R u57 Z3124 57),(R u21 Z1048 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1106 85),(R u101 Z1995 101),Z3327⟩,⟨Z359,Z1325,(R (R Z2275 u106 106) u124 124),Z3689⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u126 Z1545 126),Z2560,Z3949⟩,⟨Z908,Z1808,(R u127 (R u120 Z2840 120) 127),Z4089⟩⟩,⟨⟨Z88,(R u21 Z1145 21),Z2050,Z3447⟩,⟨Z460,(R (R u91 Z1390 91) u123 123),Z2340,Z3810⟩,⟨Z650,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R Z2619 u179 179),Z3999⟩,⟨(R Z962 u27 27),Z1867,(R u57 Z2917 57),(R Z4117 u106 106)⟩⟩,⟨⟨Z149,(R Z1206 u56 56),(R u121 Z2109 121),Z3524⟩,⟨Z486,(R u21 Z1455 21),(R u15 Z2389 15),Z3898⟩,⟨(R u15 Z741 15),(R u101 (R u65 Z1692 65) 101),(R u120 Z2674 120),Z4029⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1896 101),(R u60 (R u57 Z2948 57) 60),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨Z184,(R u121 (R u91 Z1265 91) 121),Z2203,Z3633⟩,⟨(R u15 Z525 15),Z1514,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3926⟩,⟨(R Z824 u79 79),(R Z1762 u106 106),Z2753,Z4069⟩,⟨(R u21 Z1053 21),(R u101 Z1936 101),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R u21 Z1053 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1076,(R u37 Z1959 37),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨(R Z272 u5 5),(R u121 Z1280 121),(R Z2219 u123 123),Z3644⟩,⟨(R u91 Z546 91),(R u126 Z1530 126),Z2483,Z3931⟩,⟨(R u21 (R u1 Z849 1) 21),Z1773,(R u120 Z2792 120),Z4074⟩⟩,⟨⟨(R u1 Z43 1),(R u85 Z1112 85),Z2020,Z3373⟩,⟨(R (R Z379 u16 16) u136 136),Z1336,(R u37 Z2285 37),Z3699⟩,⟨Z603,(R (R Z1575 u27 27) u63 63),Z2588,Z3954⟩,⟨Z924,Z1822,(R u120 Z2888 120),Z4094⟩⟩,⟨⟨(R u1 Z100 1),(R u85 Z1167 85),(R u120 Z2056 120),Z3496⟩,⟨Z470,(R u91 Z1422 91),(R Z2354 u62 62),Z3821⟩,⟨Z671,Z1635,(R Z2645 u123 123),Z4017⟩,⟨(R u91 Z982 91),(R u37 Z1875 37),(R u57 Z2926 57),Z4126⟩⟩,⟨⟨Z158,Z1219,(R (R Z2140 u44 44) u170 170),Z3555⟩,⟨Z502,(R u21 Z1467 21),(R u127 Z2411 127),Z3905⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1723,(R u120 Z2685 120),(R Z4039 u106 106)⟩,⟨Z1037,(R u37 Z1906 37),(R u57 Z2956 57),Z1037⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1081 21),(R u37 Z1969 37),Z3317⟩,⟨Z300,Z1296,Z2254,Z3651⟩,⟨(R u91 Z558 91),Z1538,(R Z2487 u128 128),Z3935⟩,⟨Z897,Z1785,(R u126 Z2796 126),(R Z4082 u106 106)⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1131 21),(R Z2034 u56 56),Z3388⟩,⟨(R u1 Z420 1),Z1340,(R Z2299 u173 173),Z3746⟩,⟨Z615,(R u127 Z1588 127),Z2593,Z3983⟩,⟨Z929,(R (R Z1843 u44 44) u164 164),(R (R u120 Z2906 120) u128 128),Z4106⟩⟩,⟨⟨(R u65 Z117 65),Z1187,(R u57 Z2070 57),Z3503⟩,⟨Z474,(R u91 Z1428 91),(R u126 Z2371 126),Z3854⟩,⟨(R (R Z695 u16 16) u142 142),(R Z1657 u128 128),Z2651,Z4022⟩,⟨Z992,(R u37 Z1885 37),(R u121 Z2932 121),Z4134⟩⟩,⟨⟨Z163,(R u120 Z1226 120),(R (R Z2191 u44 44) u171 171),Z3599⟩,⟨(R Z511 u106 106),(R u85 Z1487 85),(R u127 Z2420 127),Z3911⟩,⟨Z816,Z1728,(R u37 (R u21 Z2710 21) 37),Z4043⟩,⟨Z1041,(R u37 Z1911 37),(R u60 (R u57 Z3001 57) 60),Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1102 u150 150),(R u37 Z1973 37),Z3322⟩,⟨(R Z323 u5 5),(R (R Z1311 u28 28) u154 154),(R (R Z2270 u106 106) u124 124),Z3666⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u126 Z1542 126),(R Z2537 u81 81),Z3946⟩,⟨Z903,Z1797,(R (R Z2830 u56 56) u63 63),Z4086⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1141 21),(R u120 Z2045 120),Z3417⟩,⟨(R u65 Z447 65),(R u91 Z1379 91),Z2330,Z3765⟩,⟨(R u15 Z622 15),Z1608,(R Z2616 u179 179),Z3993⟩,⟨Z943,Z1857,(R (R u120 Z2910 120) u128 128),(R Z4114 u106 106)⟩⟩,⟨⟨(R u65 Z129 65),Z1194,Z2086,Z3519⟩,⟨Z479,(R Z1446 u124 124),Z2383,Z3871⟩,⟨Z721,(R u37 (R u1 Z1672 1) 37),(R u60 Z2662 60),Z4026⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1892 101),(R u121 Z2943 121),Z4142⟩⟩,⟨⟨Z176,(R u57 Z1242 57),(R (R Z2195 u44 44) u171 171),Z3609⟩,⟨(R u15 Z517 15),Z1503,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3922⟩,⟨Z821,Z1735,(R u101 (R u85 Z2736 85) 101),Z4066⟩,⟨(R u21 Z1049 21),(R u101 Z1932 101),(R (R Z3129 u62 62) u63 63),(R u21 Z1049 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1107 85),(R u101 Z1996 101),Z3328⟩,⟨Z372,Z1326,Z2276,Z3690⟩,⟨Z592,(R u126 Z1546 126),(R Z2562 u178 178),(R Z3950 u106 106)⟩,⟨Z920,Z1814,(R u127 (R u120 Z2841 120) 127),Z4090⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1156 85),(R u120 Z2051 120),Z3488⟩,⟨Z462,(R (R u91 Z1391 91) u123 123),Z2342,Z3811⟩,⟨Z651,(R (R (R Z1630 u16 16) u64 64) u160 160),(R Z2620 u179 179),Z4001⟩,⟨(R u91 Z967 91),Z1868,(R u57 Z2918 57),(R Z4118 u106 106)⟩⟩,⟨⟨Z150,Z1213,(R Z2112 u106 106),Z3525⟩,⟨Z488,(R u21 Z1456 21),(R u15 Z2391 15),Z3900⟩,⟨(R u15 Z743 15),(R u101 (R u65 Z1698 65) 101),Z2676,Z4035⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1898 101),(R u60 (R u57 Z2949 57) 60),(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨Z185,(R u121 Z1268 121),Z2205,Z3635⟩,⟨(R u15 Z530 15),Z1517,(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3927⟩,⟨(R Z827 u79 79),(R Z1763 u106 106),(R (R Z2774 u56 56) u62 62),Z4070⟩,⟨(R u21 Z1057 21),(R u101 Z1937 101),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R u21 Z1057 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u21 Z1077 21),(R u37 Z1960 37),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨Z287,Z1288,(R Z2220 u123 123),Z3645⟩,⟨Z547,Z1532,(R Z2484 u128 128),Z3932⟩,⟨Z883,Z1774,(R u126 (R u120 Z2793 120) 126),Z4079⟩⟩,⟨⟨(R u1 Z44 1),Z1128,Z2022,Z3375⟩,⟨Z402,Z1337,(R u37 Z2287 37),Z3742⟩,⟨Z612,(R u91 Z1580 91),Z2589,Z3955⟩,⟨Z925,(R (R Z1839 u44 44) u164 164),(R u120 Z2889 120),(R Z4103 u106 106)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1168 85),(R u120 Z2057 120),Z3498⟩,⟨Z471,(R u91 Z1423 91),(R u126 Z2358 126),Z3823⟩,⟨Z677,(R Z1654 u128 128),Z2647,Z4019⟩,⟨(R Z985 u81 81),(R u37 Z1876 37),(R u57 Z2927 57),Z4127⟩⟩,⟨⟨Z159,(R u120 Z1221 120),(R (R Z2141 u44 44) u170 170),Z3559⟩,⟨(R Z507 u106 106),(R Z1470 u157 157),Z2413,(R Z3907 u106 106)⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),Z1724,(R u120 Z2686 120),Z4040⟩,⟨Z1038,(R u37 Z1907 37),(R u126 (R u121 Z2977 121) 126),Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1082 21),(R u37 Z1970 37),Z3318⟩,⟨(R u15 Z305 15),Z1305,Z2256,Z3661⟩,⟨(R Z560 u79 79),(R u126 Z1539 126),(R u57 Z2490 57),Z3941⟩,⟨Z898,Z1787,(R u126 Z2797 126),Z4083⟩⟩,⟨⟨(R u65 Z64 65),(R u21 Z1132 21),(R Z2035 u56 56),Z3390⟩,⟨(R u65 Z434 65),(R u91 Z1372 91),(R u101 Z2304 101),Z3747⟩,⟨Z616,(R u127 (R u91 Z1592 91) 127),Z2594,Z3987⟩,⟨(R Z930 u81 81),(R (R Z1844 u44 44) u164 164),(R (R u120 Z2907 120) u128 128),Z4107⟩⟩,⟨⟨(R u65 Z118 65),Z1188,(R u57 Z2074 57),Z3505⟩,⟨Z475,Z1432,(R u126 Z2375 126),Z3866⟩,⟨(R (R Z697 u16 16) u142 142),(R Z1658 u128 128),(R u60 Z2655 60),(R Z4023 u106 106)⟩,⟨Z995,(R u37 (R Z1888 u5 5) 37),(R u121 Z2933 121),Z4135⟩⟩,⟨⟨Z164,(R u120 Z1227 120),(R (R Z2192 u44 44) u171 171),Z3601⟩,⟨Z512,(R Z1496 u125 125),(R u127 Z2425 127),Z3913⟩,⟨Z817,Z1729,(R u37 (R u21 Z2716 21) 37),Z4044⟩,⟨(R u21 Z1044 21),(R u37 Z1912 37),(R u60 (R u57 Z3002 57) 60),(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1103 85),(R u101 Z1986 101),Z3323⟩,⟨(R (R Z352 u69 69) u79 79),(R (R Z1312 u28 28) u154 154),(R (R Z2272 u106 106) u124 124),Z3668⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1543,Z2541,Z3947⟩,⟨Z904,Z1799,(R u127 (R u120 Z2837 120) 127),Z4087⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1142 21),Z2048,Z3425⟩,⟨Z455,(R u91 Z1384 91),Z2333,Z3773⟩,⟨(R u15 Z634 15),(R (R (R Z1627 u16 16) u28 28) u160 160),(R Z2617 u179 179),(R Z3995 u106 106)⟩,⟨Z946,Z1865,(R (R u120 Z2911 120) u128 128),(R Z4115 u106 106)⟩⟩,⟨⟨(R u65 Z130 65),Z1196,(R u121 Z2102 121),Z3521⟩,⟨Z480,(R u21 Z1449 21),(R u15 Z2386 15),Z3872⟩,⟨Z723,(R u37 (R u1 Z1677 1) 37),Z2663,Z4027⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1894 101),(R u121 Z2944 121),Z4143⟩⟩,⟨⟨Z181,(R u57 Z1245 57),Z2200,Z3613⟩,⟨(R u15 Z519 15),Z1511,(R (R (R Z2457 u16 16) u44 44) u176 176),Z3923⟩,⟨Z822,Z1750,(R u101 (R u85 Z2742 85) 101),Z4067⟩,⟨(R u21 Z1050 21),(R u101 Z1933 101),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R u21 Z1050 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1108 85),(R u101 Z1998 101),Z3351⟩,⟨(R (R Z375 u16 16) u136 136),Z1329,(R u37 Z2278 37),Z3691⟩,⟨Z595,Z1553,(R Z2563 u178 178),Z3951⟩,⟨Z921,Z1817,(R u120 Z2842 120),Z4091⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1157 85),(R u120 Z2053 120),Z3491⟩,⟨Z463,(R (R u91 Z1392 91) u123 123),Z2344,Z3816⟩,⟨Z654,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R Z2641 u123 123),Z4003⟩,⟨(R u91 Z970 91),Z1869,(R u57 Z2921 57),(R Z4119 u106 106)⟩⟩,⟨⟨Z151,(R u120 Z1215 120),Z2124,Z3546⟩,⟨Z496,(R u21 Z1458 21),(R u15 Z2395 15),Z3901⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R u101 (R u65 Z1703 65) 101),Z2677,Z4036⟩,⟨Z1016,(R u101 Z1901 101),(R u60 (R u57 Z2950 57) 60),Z1016⟩⟩,⟨⟨Z187,(R u121 Z1271 121),Z2207,Z3637⟩,⟨(R Z536 u27 27),(R Z1524 u62 62),Z2462,Z3928⟩,⟨(R u21 (R u1 Z836 1) 21),Z1765,(R (R Z2777 u56 56) u62 62),Z4071⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),(R u126 (R Z3209 u125 125) 126),(R u21 (R Z1059 u5 5) 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
