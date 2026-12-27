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
private def s2058830 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244349) (lf 57349) (lf 57349)) (lf 29140078370853) (lf 35738289143856) (lf 1826911)) (node (node (lf 40134926016521) (lf 13087408144) (lf 40134926016521) (lf 40134926016521)) (lf 8560118009301034123400) (lf 7896134315035445444742) (lf 56631493189671)) (node (node (lf 10403094675) (lf 126455112319016) (lf 10403094675) (lf 10403094675)) (lf 26941055115281) (lf 14832738445) (lf 1957999)) (node (node (lf 119307817394313) (lf 14362214486) (lf 119307817394313) (lf 119307817394313)) (lf 12953526425) (lf 46734814781461) (lf 17248805055))) (node (node (node (lf 1409359877) (lf 3162443) (lf 1409359877) (lf 1409359877)) (lf 99517413499013) (lf 9445602263833815416992) (lf 1843297)) (node (node (lf 92919001391241) (lf 13087473688) (lf 92919001391241) (lf 92919001391241)) (lf 128655344124076) (lf 119311039013063) (lf 1908841)) (node (node (lf 29138736029701) (lf 12885450816) (lf 29138736029701) (lf 29138736029701)) (lf 797232803100295312) (lf 16040730831) (lf 4169459615997977296944)) (node (lf 102265051635858) (lf 4501284810151336230938) (lf 122609976631447) (lf 3293443))) (node (node (node (lf 11074183301) (lf 3293533) (lf 11074183301) (lf 11074183301)) (lf 15503532199) (lf 55531042086981) (lf 9445746397715736690848)) (node (node (lf 1140973575) (lf 109961632350236) (lf 1140973575) (lf 1140973575)) (lf 12684992653) (lf 745551) (lf 57731139051561)) (node (node (lf 810731505810817156) (lf 14362894422) (lf 810731505810817156) (lf 810731505810817156)) (lf 33538661834773) (lf 62128917192781) (lf 2007219)) (node (lf 6936696433977169445004) (lf 106115557187741) (lf 1794139) (lf 3178773))) (node (node (node (lf 13355835527) (lf 3309935) (lf 13355835527) (lf 13355835527)) (lf 101716168335525) (lf 56630687899719) (lf 130307766132963)) (node (node (lf 360314359609655304) (lf 14362001443) (lf 360314359609655304) (lf 360314359609655304)) (lf 11879702671) (lf 5436448837) (lf 876643)) (node (node (lf 14429642887) (lf 126457259802696) (lf 14429642887) (lf 14429642887)) (lf 12819308723) (lf 1008921229322191048) (lf 7986798679)) (node (lf 106113677893777) (lf 1564735) (lf 53332555816989) (lf 3260711)))) (node (node (node (node (lf 548871) (lf 3350935) (lf 548871) (lf 548871)) (lf 55528088969221) (lf 106115691421857) (lf 6510338135)) (node (node (lf 79791760605864921497911300) (lf 123154966773776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 876589) (lf 44535120453701) (lf 4353900032388126785574)) (node (node (lf 12013756563) (lf 105565196386356) (lf 12013756563) (lf 12013756563)) (lf 35737416572945) (lf 5436465223) (lf 13503516619794991923246)) (node (node (lf 7969714099905612644488) (lf 15772418144) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101716973658265) (lf 522464291522641940) (lf 17181687998))) (node (node (node (lf 4630618117) (lf 3293515) (lf 4630618117) (lf 4630618117)) (lf 810742502202318980) (lf 680003) (lf 6510329948)) (node (node (lf 7379382255801213173892) (lf 123155503644696) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7315267629) (lf 128107668906181) (lf 57731273498665)) (node (node (lf 46732801187861) (lf 117660629778496) (lf 46732801187861) (lf 46732801187861)) (lf 1466419) (lf 13893165199) (lf 958547)) (node (lf 33537051025429) (lf 855787295844221082) (lf 999917878962176150) (lf 3211529))) (node (node (node (lf 1105927) (lf 3309923) (lf 1105927) (lf 1105927)) (lf 15503515783) (lf 97926681115943859833552900) (lf 106993846205060452603936802)) (node (node (lf 113809185431687) (lf 125354795368476) (lf 113809185431687) (lf 113809185431687)) (lf 1433647) (lf 12175328519692063703106) (lf 7047028777)) (node (node (lf 47830433718291) (lf 15435874371) (lf 47830433718291) (lf 47830433718291)) (lf 522450545680990244) (lf 62128917192721) (lf 134155586912434)) (node (lf 8117414157133615890572) (lf 12685107357) (lf 6241869851) (lf 3244315))) (node (node (node (lf 7305658333200028598407) (lf 3187075) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 128104984289447) (lf 56630687883271) (lf 134705812644037)) (node (node (lf 7674566190327676371080) (lf 876579) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16040452263) (lf 7315497029) (lf 1925347)) (node (node (lf 1677901844) (lf 14362001492) (lf 1677901844) (lf 1677901844)) (lf 12819259543) (lf 1728595) (lf 17248985277)) (node (lf 123705863905425) (lf 12953575611) (lf 53332555702301) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 1204357) (lf 1204357)) (lf 88255274378863047984037892) (lf 141300197728433) (lf 123710025195735)) (node (node (lf 110511187370119) (lf 15771762704) (lf 110511187370119) (lf 110511187370119)) (lf 876603) (lf 468418346611163204) (lf 131407277777063)) (node (node (lf 15944596496403) (lf 12080283700) (lf 15944596496403) (lf 15944596496403)) (lf 91882494649641645491191824) (lf 6375989319) (lf 16040714415)) (node (node (lf 7969822190145161560200) (lf 15772450916) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 4228358203) (lf 423386199232135190) (lf 17248821441))) (node (node (node (lf 2508919334607006007301) (lf 3244369) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 56628003282983) (lf 1728707) (lf 123710025212065)) (node (node (lf 9887797121271134789636) (lf 15771828248) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 7315365933) (lf 8560226109437932765320) (lf 7047274569)) (node (node (lf 86321931657363) (lf 12885778496) (lf 86321931657363) (lf 86321931657363)) (lf 1482931) (lf 8781650092566125265038) (lf 1007715)) (node (lf 270231922305826828) (lf 33539064504349) (lf 123709622509769) (lf 3326217))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (lf 22542605918217) (lf 125907840311429) (lf 59930162520133)) (node (node (lf 1187857) (lf 10469900316) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 1925325) (lf 128108474212521)) (node (node (lf 5838659603) (lf 1597547) (lf 5838659603) (lf 5838659603)) (lf 522450545680875540) (lf 101553901350691461298487312) (lf 7852564565)) (node (lf 34086605471758) (lf 106115557073053) (lf 4501428942933745877018) (lf 3195173))) (node (node (node (lf 22541666164743) (lf 3342715) (lf 22541666164743) (lf 22541666164743)) (lf 97318121808009) (lf 118211393167559) (lf 9003074085041039229124)) (node (node (lf 7674638256168252833928) (lf 105564391079976) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8781505959783715618958) (lf 14027432133) (lf 13429734148749317144652)) (node (node (lf 88520954929301) (lf 876628) (lf 88520954929301) (lf 88520954929301)) (lf 104465954128022) (lf 6107619411) (lf 15906611389)) (node (lf 1008894837687255184) (lf 12953575599) (lf 15101305051) (lf 3326251)))) (node (node (node (node (lf 1597587) (lf 3227975) (lf 1597587) (lf 1597587)) (lf 125905692598437) (lf 9445602264933595545776) (lf 15101321423)) (node (node (lf 110510650499205) (lf 92369177608216) (lf 110510650499205) (lf 110510650499205)) (lf 1925293) (lf 114912455614661) (lf 1071984270166999206)) (node (node (lf 46732801122323) (lf 126455917625396) (lf 46732801122323) (lf 46732801122323)) (lf 97318390276241) (lf 6375989263) (lf 62129856716849)) (node (node (lf 6107144219) (lf 15435956326) (lf 6107144219) (lf 6107144219)) (lf 4228341811) (lf 119311441748167) (lf 3195139))) (node (node (node (lf 13221568645) (lf 3178845) (lf 13221568645) (lf 13221568645)) (lf 10847144907794593103878) (lf 55530505183301) (lf 141302345474265)) (node (node (lf 112710479126669) (lf 98966515908636) (lf 112710479126669) (lf 112710479126669)) (lf 15906250925) (lf 647245) (lf 62129454227529)) (node (node (lf 99516339658901) (lf 13423370312) (lf 99516339658901) (lf 99516339658901)) (lf 1466515) (lf 62128917192783) (lf 679987)) (node (lf 88521223397517) (lf 33538661785629) (lf 123159866687688) (lf 3162383))) (node (node (node (lf 10134560903) (lf 3162479) (lf 10134560903) (lf 10134560903)) (lf 468396903785332744) (lf 1026932878448541828) (lf 4280131071041755430980)) (node (node (lf 44533509398537) (lf 548899) (lf 44533509398537) (lf 44533509398537)) (lf 7449600047) (lf 1794243) (lf 128108407095464)) (node (node (lf 10268893319) (lf 13422461000) (lf 10268893319) (lf 10268893319)) (lf 9002857885867424759956) (lf 123709085556937) (lf 2007221)) (node (lf 51681207435278) (lf 12685058221) (lf 14698569883) (lf 3326245))) (node (node (node (lf 40133852209157) (lf 92368640737296) (lf 40133852209157) (lf 40133852209157)) (lf 6789194545579406164104) (lf 127007083520135) (lf 9003074083391570215076)) (node (node (lf 3422724115) (lf 11274977320) (lf 3422724115) (lf 3422724115)) (lf 62125695688745) (lf 14832738501) (lf 15906676909)) (node (node (lf 101715094462601) (lf 125358687682646) (lf 101715094462601) (lf 101715094462601)) (lf 12953526453) (lf 14430134419) (lf 140753327849660)) (node (lf 319523) (lf 35738356260913) (lf 123709890863261) (lf 3277107))))) (node (node (node (node (node (lf 155653) (lf 3277117) (lf 155653) (lf 155653)) (lf 55528357437477) (lf 4362584112) (lf 53332690034775)) (node (node (lf 40134926082057) (lf 109960827043856) (lf 40134926082057) (lf 40134926082057)) (lf 8560118009301034107016) (lf 8486430125394151096454) (lf 61029808136231)) (node (node (lf 14161191059) (lf 11275165736) (lf 14161191059) (lf 14161191059)) (lf 62125695672361) (lf 15906480269) (lf 62129856897103)) (node (node (lf 119309428072601) (lf 125359358771296) (lf 119309428072601) (lf 119309428072601)) (lf 12416524441) (lf 51132995510293) (lf 16040845503))) (node (node (node (lf 2483101701) (lf 3195211) (lf 2483101701) (lf 2483101701)) (lf 125906229502117) (lf 1597507) (lf 53332690051153)) (node (node (lf 110511187435657) (lf 109961363914776) (lf 110511187435657) (lf 110511187435657)) (lf 1417261) (lf 114912455614601) (lf 62129454243941)) (node (node (lf 46730922074117) (lf 13087801408) (lf 46730922074117) (lf 46730922074117)) (lf 864788446912544912) (lf 14027448463) (lf 508967238012370992)) (node (lf 119857237680274) (lf 12819341499) (lf 118211661586583) (lf 3326211))) (node (node (node (lf 13221666949) (lf 3342685) (lf 13221666949) (lf 13221666949)) (lf 127004935774343) (lf 55531042021381) (lf 9445746396616225063072)) (node (node (lf 3154255887) (lf 10469670940) (lf 3154255887) (lf 3154255887)) (lf 15906349229) (lf 876623) (lf 7584161865)) (node (node (lf 810733704834072708) (lf 15033172035) (lf 810733704834072708) (lf 810733704834072708)) (lf 29140480991253) (lf 62128917192777) (lf 1859795)) (node (lf 8117288054694580748428) (lf 12953559227) (lf 6376104027) (lf 3195157))) (node (node (node (lf 11208417415) (lf 3342703) (lf 11208417415) (lf 11208417415)) (lf 128104447402149) (lf 47833655336967) (lf 130307497681093)) (node (node (lf 114910844559501) (lf 15033172003) (lf 114910844559501) (lf 114910844559501)) (lf 16040468655) (lf 6241787981) (lf 1007723)) (node (node (lf 963853893275631750) (lf 13422649416) (lf 963853893275631750) (lf 963853893275631750)) (lf 12819308711) (lf 941365585509941392) (lf 8255135803)) (node (lf 123705863938193) (lf 4362592315) (lf 51133398294557) (lf 3309863)))) (node (node (node (node (lf 548883) (lf 3178821) (lf 548883) (lf 548883)) (lf 55528894341157) (lf 106115557171377) (lf 6510338127)) (node (node (lf 79791760605869319544422404) (lf 125353990062096) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 483375) (lf 40136939708425) (lf 4353927054535982366758)) (node (node (lf 14161240211) (lf 12080144436) (lf 14161240211) (lf 14161240211)) (lf 62126769446953) (lf 6376005711) (lf 16040911055)) (node (node (lf 7969822190145161576596) (lf 15033303136) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288604825) (lf 522468140014665748) (lf 15973728446))) (node (node (node (lf 2483200005) (lf 3342667) (lf 2483200005) (lf 2483200005)) (lf 1026915284316102788) (lf 811075) (lf 6510329936)) (node (node (lf 7379454313395251101828) (lf 125354526933016) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 4094009381) (lf 119310502109321) (lf 7584161895)) (node (node (lf 46732801122309) (lf 123158187999296) (lf 46732801122309) (lf 46732801122309)) (lf 3959857203) (lf 16040845519) (lf 958515)) (node (lf 51129237069845) (lf 1548349) (lf 972895731106496662) (lf 3227913))) (node (node (node (lf 1006706695) (lf 3342691) (lf 1006706695) (lf 1006706695)) (lf 1035923583082487942) (lf 125907840344261) (lf 15504023779)) (node (node (lf 113811198713999) (lf 126454307012636) (lf 113811198713999) (lf 113811198713999)) (lf 3288719399) (lf 1695949) (lf 128108608659657)) (node (node (lf 1677910023) (lf 15436636262) (lf 1677910023) (lf 1677910023)) (lf 522450545680990228) (lf 101553901350691461298487368) (lf 958565)) (node (lf 1812127759) (lf 106115557138605) (lf 6376087635) (lf 3293467))) (node (node (node (lf 1122313) (lf 3219847) (lf 1122313) (lf 1122313)) (lf 101716168335497) (lf 98530627489893313900199942) (lf 128108474179749)) (node (node (lf 7674638247921714299016) (lf 1925155) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819226767) (lf 5167947789) (lf 1941613)) (node (node (lf 13745371906056) (lf 15033172052) (lf 13745371906056) (lf 13745371906056)) (lf 12013854871) (lf 5839167571) (lf 17248919773)) (node (lf 123708011454617) (lf 12953575611) (lf 51132995575837) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3293509) (lf 1597573) (lf 1597573)) (lf 88255274414894044026257412) (lf 141300197695665) (lf 15101321435)) (node (node (lf 110512261111943) (lf 9664593936) (lf 110512261111943) (lf 110512261111943)) (lf 10994736881380318609442) (lf 468414498119122952) (lf 128108608413863)) (node (node (lf 29138736029715) (lf 117659824472116) (lf 29138736029715) (lf 29138736029715)) (lf 106114751783081) (lf 7449731143) (lf 1076488969238724782)) (node (node (lf 1269787) (lf 15301738596) (lf 1269787) (lf 1269787)) (lf 4094124083) (lf 531476438915366934) (lf 17248821441))) (node (node (node (lf 9463472261) (lf 3293521) (lf 9463472261) (lf 9463472261)) (lf 56627600613383) (lf 1859779) (lf 141302345490641)) (node (node (lf 86321394720901) (lf 10201464856) (lf 86321394720901) (lf 86321394720901)) (lf 3984766962290204639244) (lf 8560262138234951729288) (lf 7047274537)) (node (node (lf 99516071190675) (lf 15772155968) (lf 99516071190675) (lf 99516071190675)) (lf 12550840499) (lf 1712209) (lf 1007667)) (node (lf 414364153013288972) (lf 35738221977645) (lf 123709622509721) (lf 3195149))) (node (node (node (lf 2617434119) (lf 3260781) (lf 2617434119) (lf 2617434119)) (lf 26940786663433) (lf 1026932878649893058) (lf 59930162520101)) (node (node (lf 9346855575561) (lf 11274616867) (lf 9346855575561) (lf 9346855575561)) (lf 4228243495) (lf 1695939) (lf 128108541542600)) (node (node (lf 5838659591) (lf 1925315) (lf 5838659591) (lf 5838659591)) (lf 134702322458773) (lf 123709085573321) (lf 7852564533)) (node (lf 51678791516174) (lf 12953559213) (lf 14967087323) (lf 3227941))) (node (node (node (lf 40133852209159) (lf 83572547584016) (lf 40133852209159) (lf 40133852209159)) (lf 128105521160357) (lf 127007486189767) (lf 9003074085041039229092)) (node (node (lf 1204243) (lf 11274838056) (lf 1204243) (lf 1204243)) (lf 1450033) (lf 14832771277) (lf 13429734148749316948012)) (node (node (lf 119307280507029) (lf 1925204) (lf 119307280507029) (lf 119307280507029)) (lf 101167016493206) (lf 5839151123) (lf 140753864851676)) (node (lf 1008911880453062800) (lf 1564859) (lf 123709890977949) (lf 3211569)))) (node (node (node (node (lf 106662426886276) (lf 3260743) (lf 106662426886276) (lf 106662426886276)) (lf 99517145063557) (lf 9445602264933595545760) (lf 14967070935)) (node (node (lf 92919001325701) (lf 98966247473176) (lf 92919001325701) (lf 92919001325701)) (lf 1532079) (lf 119310502125765) (lf 1044962122311188646)) (node (node (lf 15944596496389) (lf 12080472116) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766673) (lf 7449731087) (lf 62129722499121)) (node (node (lf 6107389979) (lf 917611) (lf 6107389979) (lf 6107389979)) (lf 8254906427) (lf 119311441748119) (lf 3227907))) (node (node (node (lf 10000375941) (lf 3195229) (lf 10000375941) (lf 10000375941)) (lf 11745435815) (lf 55531042054213) (lf 9445746397716005191888)) (node (node (lf 95118293049477) (lf 105563585773596) (lf 95118293049477) (lf 95118293049477)) (lf 12684992677) (lf 630851) (lf 62129454227497)) (node (node (lf 99516071190661) (lf 688195) (lf 99516071190661) (lf 99516071190661)) (lf 12550824083) (lf 53331750412305) (lf 4501537042519412064306)) (node (lf 103914654638235) (lf 11658630518499585654812) (lf 123159866687640) (lf 3244303))) (node (node (node (lf 11208302727) (lf 3211631) (lf 11208302727) (lf 11208302727)) (lf 468400752277372936) (lf 1630279) (lf 4280131071041755430948)) (node (node (lf 360297316978098184) (lf 1597475) (lf 360297316978098184) (lf 360297316978098184)) (lf 7449468943) (lf 1925339) (lf 1925227)) (node (node (lf 118207768879239) (lf 117661166649416) (lf 118207768879239) (lf 118207768879239)) (lf 9002839869819446395028) (lf 114912724066449) (lf 16443547829)) (node (lf 88521223381137) (lf 12685058205) (lf 999920078253867162) (lf 3162407))) (node (node (node (lf 40134925950981) (lf 98965710602256) (lf 40134925950981) (lf 40134925950981)) (lf 8560118009301034123428) (lf 127008023109831) (lf 9003074085041038983332)) (node (node (lf 3422740499) (lf 117659019165736) (lf 3422740499) (lf 3422740499)) (lf 35737416622097) (lf 15906480325) (lf 130307497500845)) (node (node (lf 88520954912905) (lf 126458199326806) (lf 88520954912905) (lf 88520954912905)) (lf 12416622761) (lf 14698569875) (lf 134156258083004)) (node (lf 417827) (lf 35738289143856) (lf 15101304989) (lf 3309875))))) (node (node (node (node (node (lf 548869) (lf 3326269) (lf 548869) (lf 548869)) (lf 29139809902597) (lf 4362567728) (lf 6510338139)) (node (node (lf 79790579942186610048679940) (lf 9664364560) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 385069) (lf 8486466157489704943750) (lf 4353927054535982596166)) (node (node (lf 10403111059) (lf 15771959336) (lf 10403111059) (lf 10403111059)) (lf 35737416605713) (lf 8707854109071898083468) (lf 62129856897071)) (node (node (lf 119309428007049) (lf 126458870415456) (lf 119309428007049) (lf 119309428007049)) (lf 106115288703145) (lf 522468140014780484) (lf 17181819102))) (node (node (node (lf 4630585349) (lf 3244363) (lf 4630585349) (lf 4630585349)) (lf 125905692565637) (lf 565315) (lf 53332622934096)) (node (node (lf 110512261177481) (lf 10201235480) (lf 110512261177481) (lf 110512261177481)) (lf 3288703013) (lf 128107668906183) (lf 7047274597)) (node (node (lf 46732801155093) (lf 109964048269376) (lf 46732801155093) (lf 46732801155093)) (lf 864788446912512144) (lf 14966972615) (lf 508966138500743216)) (node (lf 119859250946194) (lf 12685107355) (lf 122609976533143) (lf 3350935))) (node (node (node (lf 13221798021) (lf 3318163) (lf 13221798021) (lf 13221798021)) (lf 11745419399) (lf 97926090784102505085681668) (lf 1859683)) (node (node (lf 3154239495) (lf 117658213859356) (lf 3154239495) (lf 3154239495)) (lf 15906218125) (lf 745539) (lf 7584161833)) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (lf 33538661720085) (lf 53331750363153) (lf 1859763)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 6241869907) (lf 3277077))) (node (node (node (lf 13355901063) (lf 3252619) (lf 13355901063) (lf 13355901063)) (lf 101716705222823) (lf 56629748359175) (lf 130307497681061)) (node (node (lf 114910844690577) (lf 15301640227) (lf 114910844690577) (lf 114910844690577)) (lf 12819226791) (lf 7315529805) (lf 1941739)) (node (node (lf 1253401) (lf 15772221512) (lf 1253401) (lf 1253401)) (lf 12819308695) (lf 1008921229322158224) (lf 1702428286225432634)) (node (lf 123708011454621) (lf 4362592303) (lf 53332555767885) (lf 3326247)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195205) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 106115557171361) (lf 6376087639)) (node (node (lf 92918464454791) (lf 126453501706256) (lf 92918464454791) (lf 92918464454791)) (lf 876591) (lf 44535120453641) (lf 4353927053985891008550)) (node (node (lf 7748434236364146507923) (lf 13087703092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695639569) (lf 7449747535) (lf 16040911023)) (node (node (lf 7969822186296669536392) (lf 126459138850916) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 864792845361676440) (lf 1761367) (lf 2105569))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (lf 1026919682631049348) (lf 1614019) (lf 6510313552)) (node (node (lf 9887797121270329483268) (lf 126454038577176) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3020201997) (lf 8560262142083443769540) (lf 62129454243913)) (node (node (lf 83417800140907063963435012) (lf 125357211287616) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187603) (lf 14966972559) (lf 974931)) (node (lf 51129237020685) (lf 35738222026805) (lf 999917878962077846) (lf 3260681))) (node (node (node (lf 1543577607) (lf 3178861) (lf 1543577607) (lf 1543577607)) (lf 1384489) (lf 112713432342661) (lf 1053968771944571074)) (node (node (lf 113261375783055) (lf 10469859356) (lf 113261375783055) (lf 113261375783055)) (lf 4228259887) (lf 1679555) (lf 128108608659625)) (node (node (lf 5838675991) (lf 876611) (lf 5838675991) (lf 5838675991)) (lf 522446697188851732) (lf 101553310987325458780586000) (lf 958549)) (node (lf 4228046863) (lf 106115557138589) (lf 8255168603) (lf 3326235))) (node (node (node (lf 13745036271623) (lf 3277179) (lf 13745036271623) (lf 13745036271623)) (lf 128104447402121) (lf 98531217785703672605851654) (lf 130307497435301)) (node (node (lf 7674638256168252850316) (lf 917539) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040583343) (lf 7315628109) (lf 62129722662989)) (node (node (lf 1677901832) (lf 15301640276) (lf 1677901832) (lf 1677901832)) (lf 12819161239) (lf 6107603027) (lf 17248919741)) (node (lf 123708011454609) (lf 12953575599) (lf 12839366271999406604316) (lf 3260715)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (lf 99517413531813) (lf 141300197695649) (lf 123710025162959)) (node (node (lf 84122371432581) (lf 85772107743256) (lf 84122371432581) (lf 84122371432581)) (lf 1433773) (lf 468418346611163144) (lf 131407143297191)) (node (node (lf 46730922074131) (lf 123157382692916) (lf 46730922074131) (lf 46730922074131)) (lf 106114751783057) (lf 5302181903) (lf 62129856946257)) (node (node (lf 1946378259) (lf 15435915366) (lf 1946378259) (lf 1946378259)) (lf 4094124059) (lf 531472590289027094) (lf 3162371))) (node (node (node (lf 10000343173) (lf 3342673) (lf 10000343173) (lf 10000343173)) (lf 56628003266567) (lf 1613893) (lf 123710025113761)) (node (node (lf 95117487743109) (lf 10469269532) (lf 95117487743109) (lf 95117487743109)) (lf 11879686309) (lf 8560262142083443769480) (lf 57731273269289)) (node (node (lf 99516339626131) (lf 12885819456) (lf 99516339626131) (lf 99516339626131)) (lf 12148170899) (lf 53331750412361) (lf 811091)) (node (lf 414364153013239820) (lf 35738221977629) (lf 119311441666201) (lf 3244301))) (node (node (node (lf 4764917767) (lf 3309933) (lf 4764917767) (lf 4764917767)) (lf 26940786647049) (lf 918844288368394372) (lf 55531981545509)) (node (node (lf 26939175854089) (lf 12080021539) (lf 26939175854089) (lf 26939175854089)) (lf 3154436111) (lf 1794255) (lf 128108541542568)) (node (node (lf 10268893331) (lf 917571) (lf 10268893331) (lf 10268893331)) (lf 6936804533563976614036) (lf 114912858284177) (lf 7852433461)) (node (lf 51681207468054) (lf 12953559197) (lf 14967070931) (lf 3260709))) (node (node (node (lf 40134925950983) (lf 85771570872336) (lf 40134925950983) (lf 40134925950983)) (lf 101716705222793) (lf 127008023060679) (lf 8707908163813707907236)) (node (node (lf 1543675923) (lf 13087604776) (lf 1543675923) (lf 1543675923)) (lf 35737416622121) (lf 15906513101) (lf 13429720636300764741676)) (node (node (lf 101715631349911) (lf 917588) (lf 101715631349911) (lf 101715631349911)) (lf 104465954029718) (lf 102157552558725185994768402) (lf 140753864851644)) (node (lf 1008911880453030032) (lf 1564847) (lf 14832853149) (lf 3244337)))) (node (node (node (node (lf 1089541) (lf 3293511) (lf 1089541) (lf 1089541)) (lf 125906229469349) (lf 9445602264933595480224) (lf 14967038159)) (node (node (lf 110511187370117) (lf 105563317338136) (lf 110511187370117) (lf 110511187370117)) (lf 1925295) (lf 128106595147973) (lf 1071984270166769830)) (node (node (lf 29139004497941) (lf 15772057652) (lf 29139004497941) (lf 29139004497941)) (lf 106114751733905) (lf 14027448519) (lf 508967238281003088)) (node (node (lf 10404369013426366930962) (lf 1925232) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 3959840795) (lf 122610110881943) (lf 3252619))) (node (node (node (lf 11074117765) (lf 3244381) (lf 11074117765) (lf 11074117765)) (lf 127005338443943) (lf 46734143692805) (lf 9445746397716005191840)) (node (node (lf 112710479093893) (lf 10469531676) (lf 112710479093893) (lf 112710479093893)) (lf 11611185293) (lf 745549) (lf 7047258185)) (node (node (lf 99516339626117) (lf 1597524) (lf 99516339626117) (lf 99516339626117)) (lf 1482805) (lf 53331750395977) (lf 2007267)) (node (lf 103914654638229) (lf 11658617006051033448476) (lf 119311374549144) (lf 3293455))) (node (node (node (lf 13355786375) (lf 3244399) (lf 13355786375) (lf 13355786375)) (lf 468400752277356552) (lf 47834058006599) (lf 4280113054993776934948)) (node (node (lf 360314359609671692) (lf 13422362659) (lf 360314359609671692) (lf 360314359609671692)) (lf 11879702695) (lf 1053962173398220994) (lf 893035)) (node (node (lf 14429659287) (lf 123158724870216) (lf 14429659287) (lf 14429659287)) (lf 9002857884217955877012) (lf 123709085556881) (lf 974951)) (node (lf 106113677893785) (lf 12684992669) (lf 1810525) (lf 3211559))) (node (node (node (lf 22541666230281) (lf 105562780467216) (lf 22541666230281) (lf 22541666230281)) (lf 8560081976655523119240) (lf 118211393151111) (lf 1892455)) (node (node (lf 3025491222364862709779) (lf 123156577386536) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 62126769446959) (lf 13758931085) (lf 15906480301)) (node (node (lf 101715631349909) (lf 14362173526) (lf 101715631349909) (lf 101715631349909)) (lf 12416622745) (lf 981902380672499858) (lf 17248936159)) (node (lf 811043) (lf 35738289143856) (lf 14832738461) (lf 3178813))))) (node (node (node (node (node (lf 155655) (lf 3244351) (lf 155655) (lf 155655)) (lf 55528894308389) (lf 106115691421873) (lf 53332690001999)) (node (node (lf 79791760533807327459983364) (lf 117657408552976) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 483373) (lf 1646665) (lf 4353927054535982596134)) (node (node (lf 14161207443) (lf 11275206696) (lf 14161207443) (lf 14161207443)) (lf 62126769446957) (lf 1695823) (lf 13503521126143666798638)) (node (node (lf 6789122479188201341064) (lf 15033262176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 106115288703129) (lf 522468140014780436) (lf 17181819070))) (node (node (node (lf 1409392645) (lf 3260747) (lf 1409392645) (lf 1409392645)) (lf 125906229436549) (lf 581699) (lf 53332622934096)) (node (node (lf 110512261243017) (lf 117657945423896) (lf 110512261243017) (lf 110512261243017)) (lf 4094042157) (lf 128106595147913) (lf 57731273498697)) (node (node (lf 46731190509573) (lf 12885590080) (lf 46731190509573) (lf 46731190509573)) (lf 864788446778294416) (lf 16040714439) (lf 958563)) (node (lf 1286173) (lf 12819325083) (lf 999917878962176198) (lf 3178761))) (node (node (node (lf 7231862348606289805445) (lf 3162467) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 15503581351) (lf 97926681079912863791333380) (lf 6913040483)) (node (node (lf 9961593105863934074886) (lf 123155772080156) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 8707709976289488437388) (lf 876635) (lf 62129453998121)) (node (node (lf 1677910035) (lf 15301640259) (lf 1677910035) (lf 1677910035)) (lf 270245118056103956) (lf 62127843385361) (lf 1728691)) (node (lf 8117414155484147122316) (lf 12685107381) (lf 8255152219) (lf 3326229))) (node (node (node (lf 13356032135) (lf 3162491) (lf 13356032135) (lf 13356032135)) (lf 97318121824393) (lf 56630687948871) (lf 130307766132933)) (node (node (lf 6493974569610265067656) (lf 15435874339) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11745419407) (lf 6241755205) (lf 1958123)) (node (node (lf 13745439023113) (lf 13422690376) (lf 13745439023113) (lf 13745439023113)) (lf 12416508055) (lf 1008921229187940496) (lf 17248985309)) (node (lf 106113677861009) (lf 1432179870104240174) (lf 53332555767837) (lf 3162411)))) (node (node (node (node (lf 1106053) (lf 3227973) (lf 1106053) (lf 1106053)) (lf 88253503491431971867082756) (lf 106115557105825) (lf 6376054863)) (node (node (lf 92919001325703) (lf 9664552976) (lf 92919001325703) (lf 92919001325703)) (lf 483363) (lf 44535120437257) (lf 131407277777095)) (node (node (lf 1220629) (lf 109963242962996) (lf 1220629) (lf 1220629)) (lf 62126769446929) (lf 5436465167) (lf 131407143362735)) (node (node (lf 7969822190145161576584) (lf 15301697636) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1531963) (lf 531476438915366982) (lf 2105537))) (node (node (node (lf 4630814725) (lf 3211601) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 1630403) (lf 123710025212121)) (node (node (lf 9887797121271134814221) (lf 10201423896) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 7315234853) (lf 7969930299079227113608) (lf 62129454243881)) (node (node (lf 83418980840616371454885892) (lf 126456722931776) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 11289668610479358230546) (lf 16040714383) (lf 974899)) (node (lf 51131384569877) (lf 35738222026781) (lf 999917328870719638) (lf 3293449))) (node (node (node (lf 2617319431) (lf 3195245) (lf 2617319431) (lf 2617319431)) (lf 26940786663461) (lf 125907571875973) (lf 1876069)) (node (node (lf 113261375774854) (lf 15771861020) (lf 113261375774854) (lf 113261375774854)) (lf 3288719375) (lf 1794253) (lf 128108608430249)) (node (node (lf 47830433718279) (lf 1925187) (lf 47830433718279) (lf 47830433718279)) (lf 4279914870218672078868) (lf 101553901283135817486237712) (lf 958517)) (node (lf 6375858199) (lf 12953559221) (lf 8255135771) (lf 3178789))) (node (node (node (lf 40133315338247) (lf 3309947) (lf 40133315338247) (lf 40133315338247)) (lf 101716705222821) (lf 98531217821735768159698950) (lf 134705543946405)) (node (node (lf 7674638256168252850312) (lf 98967321215016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16040452239) (lf 6241755149) (lf 62129722662957)) (node (node (lf 1677885448) (lf 15435874388) (lf 1677885448) (lf 1677885448)) (lf 104465954128038) (lf 5704933395) (lf 17248788669)) (node (lf 864779649611399312) (lf 1581247) (lf 12839352759550854397980) (lf 3309867)))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (lf 95119098552453) (lf 7121298999747529801888) (lf 15101321431)) (node (node (lf 92918464454789) (lf 10200834072) (lf 92918464454789) (lf 92918464454789)) (lf 1532077) (lf 468418346611146760) (lf 1071984270166999238)) (node (node (lf 46731190509587) (lf 125356405981236) (lf 46731190509587) (lf 46731190509587)) (lf 106114751766697) (lf 7449862223) (lf 62129856946225)) (node (node (lf 3959660571) (lf 15772467302) (lf 3959660571) (lf 3959660571)) (lf 8254890043) (lf 531476438915268630) (lf 3187075))) (node (node (node (lf 11074084997) (lf 3195219) (lf 11074084997) (lf 11074084997)) (lf 10846892702916925472774) (lf 46734412161093) (lf 141302345490593)) (node (node (lf 95118293082253) (lf 92369446043676) (lf 95118293082253) (lf 95118293082253)) (lf 12685025453) (lf 8560262142083443753096) (lf 7584161893)) (node (node (lf 86321931657349) (lf 13422362691) (lf 86321931657349) (lf 86321931657349)) (lf 1532083) (lf 62127843434569) (lf 811059)) (node (lf 88521223397525) (lf 35738221912093) (lf 123709622395033) (lf 3326221))) (node (node (node (lf 4765048839) (lf 3342701) (lf 4765048839) (lf 4765048839)) (lf 468400752277372964) (lf 1026930679425286276) (lf 59930162274341)) (node (node (lf 44531361898505) (lf 12885426211) (lf 44531361898505) (lf 44531361898505)) (lf 7449468967) (lf 1925327) (lf 128108541313192)) (node (node (lf 118207768879251) (lf 1597552) (lf 118207768879251) (lf 118207768879251)) (lf 9002857885867424759972) (lf 123709085573265) (lf 2007269)) (node (lf 51681207468046) (lf 103915996946589) (lf 14967070875) (lf 3309861))) (node (node (node (lf 22541666164741) (lf 9663963152) (lf 22541666164741) (lf 22541666164741)) (lf 128105521225897) (lf 118210990497927) (lf 9003056068993060733092)) (node (node (lf 1812111379) (lf 109962437656616) (lf 1812111379) (lf 1812111379)) (lf 26941189333009) (lf 14027432077) (lf 15906676941)) (node (node (lf 119307817394327) (lf 123159664394326) (lf 119307817394327) (lf 119307817394327)) (lf 104465551376534) (lf 14698602707) (lf 140753864720572)) (node (lf 303139) (lf 1581121) (lf 15101305037) (lf 3326257)))) (node (node (node (node (lf 872488965) (lf 3342663) (lf 872488965) (lf 872488965)) (lf 125905424130181) (lf 9445602264933327044768) (lf 1008928926708973774)) (node (node (lf 110512261111941) (lf 10201096216) (lf 110512261111941) (lf 110512261111941)) (lf 1925307) (lf 110514274869385) (lf 1071983720075411622)) (node (node (lf 46731190542357) (lf 12080513076) (lf 46731190542357) (lf 46731190542357)) (lf 864788446912544936) (lf 14966989007) (lf 508967238281003056)) (node (lf 120407060603027) (lf 8254873627) (lf 122609976631495) (lf 3260675))) (node (node (node (lf 13221601413) (lf 3277149) (lf 13221601413) (lf 13221601413)) (lf 11342766215) (lf 55530236715013) (lf 9445746397716005126304)) (node (node (lf 918828891648401540) (lf 13087506460) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218149) (lf 876621) (lf 7047258153)) (node (node (lf 702645114753925252) (lf 14362001475) (lf 702645114753925252) (lf 702645114753925252)) (lf 33538661834789) (lf 62127843418185) (lf 2007251)) (node (lf 121506840682645) (lf 106115557187765) (lf 123159866572952) (lf 3326223))) (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (lf 97318121824421) (lf 56630151028807) (lf 4280131071041755185188)) (node (node (lf 360314359609671688) (lf 688163) (lf 360314359609671688) (lf 360314359609671688)) (lf 12819243183) (lf 1679437) (lf 909419)) (node (node (lf 14429642899) (lf 125357748158536) (lf 14429642899) (lf 14429642899)) (lf 9002857885867424645268) (lf 123709085524113) (lf 974935)) (node (lf 123705863938201) (lf 7084401006900703232156) (lf 53332555817045) (lf 3227943))) (node (node (node (lf 40133852274697) (lf 9664225296) (lf 40133852274697) (lf 40133852274697)) (lf 8560118005452542083208) (lf 127008023044231) (lf 61029808365639)) (node (node (lf 10134659219) (lf 125355600674856) (lf 10134659219) (lf 10134659219)) (lf 35737416605737) (lf 15906611405) (lf 1067481769849749676)) (node (node (lf 101715631349897) (lf 15772336214) (lf 101715631349897) (lf 101715631349897)) (lf 12953526441) (lf 51132995624981) (lf 17248936127)) (node (lf 1351717) (lf 4362584124) (lf 1008927827197264028) (lf 3195197))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x163a3b2c6e30ec9 0x181c2c7499f88c2 0x168430f49a188ce 0x268e3a385d506ee) (w 0xd561aa874106bd 0xd524d2c33106e1 0x164a4d3c13d0436 0xfc415049a98ad6)) (q (w 0x1b3c25843eb87d6 0x165c39685909357 0x165e27e80be8b23 0x1642396c75b08b1) (w 0x4941a549ad8c12 0x26c630e85a6935f 0x5a24d9c4610b21 0xba41bb49b5824a))) (q (q (w 0xa841fa8787136f 0x26e63bc83c907ba 0x19d633a873d0cf5 0x68233dc7450d31) (w 0x692080c1b70202 0x6de0e181c9074a 0x16b20e1c56b0b0d 0x26b24ddc61508e2)) (q (w 0x217c3f049ad829a 0x26f632386848fc3 0x163a4dfc78f0eed 0x21ac41149c18ad6) (w 0x214e42f88529387 0x27161e78759137d 0x271e3c683d90eed 0x25da4e4c6ab0e45)))) (q (q (q (w 0x256a4e5c95d0b6a 0x272e4e585b30b6e 0x19724e6c47700d1 0x1b4445549cf8e6a) (w 0x274e368867093a3 0x27561c0838311e1 0x275444c837f1139 0x2766120869a93af)) (q (w 0x11d434d49db88ea 0x277e23a85aa93bb 0x24aa2c5c74d0b15 0x16b24f0c9250b6e) (w 0x1d7c4e049e388ee 0x279630b89e29383 0xa824f3c78d0eed 0x16dc46349e9862e))) (q (q (w 0x1bac3bd49eb9182 0x1cac1a349ed8bba 0x1d64488434786a2 0x1fbc422882886a3) (w 0xdca395c2930992 0x11dc00d49ef847e 0x27ce1f0837093e3 0x1d644fac3cf0eed)) (q (w 0xa4c3d287f093ef 0x8541f584188fe3 0xce41b849f9879e 0x27f639b865c93f7) (w 0xf6c4ffc7590eed 0x280e1f084029403 0x28161be838311dd 0x12d2503c383116d))))) (q (q (q (q (w 0xa82504c4b309e2 0xe0c4814a0b856a 0x283e2b58588941b 0x284645986b71155) (w 0x1a72509c3390035 0xf6c1ac4a158482 0x286611d8374942f 0x242250dc3f30541)) (q (w 0x27c250ec91503d6 0x7ac49349f1885e 0x7ac4944a1f92d6 0x7744954a2192ee) (w 0x1bac3bc4a2383be 0x283e3a68a0e944b 0xdca4f1c61113c5 0x1ce42c44a278e8e))) (q (q (w 0x1fbe3f782929453 0x28ae36782430501 0xc8a516c5fb1401 0x284c1b94a2f856a) (w 0x28ba509c24108f2 0xdd4140827f07ea 0x28c63a08772945f 0x67c2ed49b99372)) (q (w 0x854141419f8af6 0x1d6450b4a33862e 0xf542104a178662 0x28c0c44a3583ba) (w 0x14cc03584b6946f 0x28ee051818e9473 0x64251ec30f0809 0x1ce41a54a3f826e)))) (q (q (q (w 0x13244e1885a9483 0x290e0ff82569387 0x1e6a522c08110e5 0x343f58a4790ca) (w 0xf1c1ec82a09493 0x3452388249497 0x21944124a478992 0x293e04b8282949b)) (q (w 0x1002528c6f70ce1 0x1bdc3394a538756 0x295e19d874894ab 0xf261e483dd0541) (w 0x19623d1c7a50f45 0x29662c287a58e6a 0x19c252dc3370e91 0x285a52ec585086a))) (q (q (w 0x81c12b4a5f826a 0xa82531c6bb14c3 0x4f450b4a65866e 0x29a6094858694cf) (w 0xd32535c7550bce 0x1b0432e4a6d83fe 0x10ec4924a6f840e 0x150c3164a71925a)) (q (w 0x29d6185840294e7 0x18aa53bc14502d9 0x10ec2c24a798a92 0x29f608f88b894f7) (w 0x3253fc5330c59 0x10623cdc79d0f36 0x161a3cec2e505ba 0x124a540c34d0e72)))))) (q (q (q (q (q (w 0x15dc3a44a838d82 0x2a0e0418a82950b 0x2a1e487843b122d 0xdc2544c14502d1) (w 0xd5a545c24714ca 0x8f41504a8d8662 0x150c3638494847b 0xa4a548c083151f)) (q (w 0x150c2484a499492 0x1fae3f582929527 0x132254ac3e10f15 0xefc1504825904a) (w 0xf5c1e282a0952f 0x10ec35c8490878b 0x295e2bc8a569533 0x234254dc30b14c5))) (q (q (w 0xaec1ac4a9d823e 0x1d54092834c953f 0x29f60928a7c9543 0x22e2551c0b7058d) (w 0x15244414aa58bce 0x1be43394aa78a86 0x2aae21a85889553 0x32556c5e50b09)) (q (w 0x161a3cac7970f2a 0x179c31447978bce 0x7dc0fd8aa0955f 0x2ace30086289563) (w 0x5a255ac4350b09 0x4840b74ab7821e 0x2dc18c80f09573 0x2af608981689577)))) (q (q (q (w 0x23c255fc32906e1 0x2e42b04ac18482 0x2b0e0ed80e701de 0x161a562c56b14d5) (w 0xfcc3c54ac7821e 0x2b2e05381909593 0x1012566c1450b29 0xf2c54b4acf8612)) (q (w 0x2b46083857c952f 0x2b4e1a687370cb5 0x96a173c2e7019d 0x2b443a44ad58106) (w 0x2b4626d86e912a6 0x165456bc7350d09 0x106c37c83ea95b3 0xfaa56dc3cf0eea))) (q (q (w 0x2b7620d84210636 0x1caa56fc2b90ee9 0x1a6a570c1970332 0x1c341504ae38c96) (w 0x15dc30885a695cb 0x57c2bc85aa95cf 0xfbc30b878895d3 0x20c03e888295d7)) (q (w 0xf041e882a095db 0x2bc63a8858895df 0x2032579c92d14e2 0x8ac1ab480d90d6) (w 0xdca57ac2970666 0x1a6257bc06500ce 0xb941254af98c96 0x16ac1b9837115ee))))) (q (q (q (q (w 0xdc1ad4afb82ba 0x190a57ec13b0322 0x162257fc5f70ab2 0x2c06243856b150e) (w 0x1a7a581c09d147d 0x2c1e3808b0588b6 0xdca584c48f0cbd 0x62a585c22f028a)) (q (w 0x125a586c18f006a 0x2c460408b0f8a8e 0x1dda589c2dd083d 0x116c3444b158bba) (w 0x2c661f7836e962f 0x2baa58dc6950f15 0x1acc4b04aeb8f22 0x11842ca4b1d8d92))) (q (q (w 0x282e16f8a0a963f 0x282a590c05d0d35 0x10841ac835f0666 0x2c8e3af89a886bf) (w 0x1b5a592c64b0d3d 0xe433b4b278d3e 0x2cae0d085da9653 0x2cb639e874506ad)) (q (w 0x2cbe39e874506b5 0x107c598c2e30f0d 0x1e8c0064b3387d6 0x2cd630b85ac8f47) (w 0x125a59bc2b90cf1 0x151c3924b398102 0xfb4589836e9677 0x1b1435f89929627)))) (q (q (q (w 0x2cfe1248372967b 0xd6a50dc3f51435 0x1e1a5a0c75b044e 0xba41b74b438e02) (w 0x2d1e1fa8787168b 0xcc44d282e506e5 0x2d2e32386869693 0x16a254fca9f06b5)) (q (w 0xf841ba4b4d8c2e 0x2d46380878a969f 0xc244494b5387c2 0x286c4d24b558616) (w 0x2d66323868896af 0x22ca5adc76108c2 0x26925aec873061a 0x2d1c5254b5f87de))) (q (q (w 0xc344414b618662 0xf0c1504b6392ce 0x2d9e5988b6587a6 0x24d25b4c2b90ce5) (w 0x1e225b5c87d061a 0x29344074b6d87c2 0x259a526c4470992 0x1dd25b7c6c90d8a)) (q (w 0xf3c20d835f0dca 0xf415e822a86bf 0x165e01f859696e3 0x1212173c05f05cd) (w 0x1b9c3894485885e 0x120e21784828e27 0x1202326c4330c99 0x10b42294481885e))))))) (q (q (q (q (q (q (w 0x15f6218857c88a7 0x1cb222cc42d08b1 0x10b422a472d885a 0x115e216845688ab) (w 0x1bfa4ddc5b11375 0xde45af46ff8dca 0x1bc636e86f096bf 0x1bca37ac6dd0de9)) (q (w 0x7e411b46f38dba 0x8e60fc8238846f 0x15d2197c1fb065d 0x109422445758852) (w 0x111e21284468893 0x11ba235c42708d5 0x109c236446f884e 0x83e0fb820e88db))) (q (q (w 0x1112383c6df0e0d 0x1b7c3844445884a 0x192637086488e13 0x84a108c1f70421) (w 0x1d644e3421383ee 0x27962d889e4938f 0x28ca515c0931455 0x1d5c52a4a33870a)) (q (w 0x2aa63ab8aa894ab 0x267a5adc6a716b5 0x1d844d0499f8ec2 0x29be3a98a6e9343) (w 0x284a56fc3d915bd 0x10445b34a13885e 0x2b6e3ab8ada8823 0x3258fc761163d)))) (q (q (q (w 0x1e6400647a18f42 0x363cf800c8f33 0xa4a3cfc7e70525 0x1fb414947e78fd2) (w 0x1fa63fc832e8527 0x1322197c7fb065d 0x208c26447ed9042 0x1fee41384c88ff3)) (q (w 0x1322410c8290991 0x20dc2ba44c99056 0x208e42586488aeb 0x1922413c8490c91) (w 0x21b43b24649908e 0x20ae43887649053 0x1d9241bc86f0ec9 0x21a43dc476590ce))) (q (q (w 0x1f6e43487da8f73 0x1e7a423c86910b1 0x21a43f6479f90d2 0x192643486488fdb) (w 0x1eca3b2c8690ec9 0x21ac3e147b390d6 0x1f4643587d08f87 0x20ea3ffc86b0ffd)) (q (w 0x21ac427483b90d6 0x1e6643587989093 0x1fe23f3c86b0fcd 0x21ac2ba47f990d6) (w 0x1eae43287aa8aeb 0x1f7a3e9c8650fa5 0x219440747df90ca 0x20664328818901f))))) (q (q (q (q (w 0x1eb23eac85f0fa9 0x217c40847ad90be 0x206e42f881a9023 0xa4a006c85f0019) (w 0x217c3fd429390be 0x1ebe42287ae8ff7 0x1f2a3dec8450f79 0x211440947cb908a)) (q (w 0x2076422881c9027 0x2102419c8451065 0x21143d04841908a 0x208642288208f43) (w 0x1f623dfc8090f7d 0x20243e647d99012 0x1f9640487e48f9b 0x1f1a3d8c8090f61))) (q (q (w 0x202440247c79012 0x1ede40487b6900b 0x6a3fbc8090fed 0x134c00d480992a6) (w 0x10c6218801a89a7 0x6a216c42d0035 0x254400d484591b6 0x108e211801a9097)) (q (w 0x6a217c42f0035 0x133400d44338866 0x136626c801a899b 0x6a427c8f50035) (w 0x24f400d48599272 0x2196491801a90bf 0x6a433c9570035 0x252c00d48699282)))) (q (q (q (w 0x21b6450801a90d7 0x6a437c9450035 0x220400d4871921a 0x6e45f801a9103) (w 0x137200cc01909b9 0x5c26e40138026 0x13760fe8822802f 0x1922411c1fd104d)) (q (w 0x1d6456f464983fa 0x22865458374904f 0x104245fc6c71621 0xe144fc4407880e) (w 0x236e3c78ada8823 0x219247ac20715a5 0x197a486c15902aa 0x27f41a44923840e))) (q (q (w 0x292249ec2071273 0x8144a0c32d0656 0x8aa4a2c3470696 0x252e1ad8a9f006e) (w 0x10b249ec7531279 0x5a4a8c15902aa 0x1dda4a9c6130c32 0x8b24abc6ff0586)) (q (w 0x1b3c515827f056a 0x286c1b849f98486 0x2a2e1da84049457 0x25b2569c1290b11) (w 0x1caa56dc74d0e96 0x197436e82a909d2 0x118448c4adf8cb6 0x118c3cd4b11921e)))))) (q (q (q (q (q (w 0x2d9e2c985910ae6 0x2dce307860d1041 0xd6a5bac30f0805 0x2dde3ac83310436) (w 0x2de648f86b7122d 0x2dee35b86c312bd 0x2df64b686b712e9 0x2dfe35286b71331)) (q (w 0x2e06513823f0861 0x245a4abc9570ee5 0x213a5c1c74b0e9e 0x21c25c2c15902aa) (w 0x2cea5c3c15902aa 0x90434c4b3b8d86 0xc3403e825c9713 0x81c3a983489717))) (q (q (w 0x2e3e1f8841e971b 0x2e3a203cb65080e 0x2b7656e8b65062a 0xd5a203c4070835) (w 0x2bd41998b8f8082 0x106c41382df0542 0x111257ac35f0842 0x15b45234b919016)) (q (w 0x47c2c54b938ade 0x2e5e2a18496972b 0x18b25ccc11f02dd 0xafc37f4b9b8a82) (w 0x2e7e0388b92973b 0xd2a5cec4ff1739 0x8cc5244ba19452 0x1c0438f4a498462)))) (q (q (q (w 0x2e8e3ba87870dd6 0x100c20283e10756 0x2e965be87590616 0x2bd61e7875915e9) (w 0x18045d3c3ef0f11 0x249c1e78b150c52 0x95a58ac759174a 0x2a341b781ff045e)) (q (w 0x10141f083ab0662 0x2e963ac830b0806 0xc5618d83150541 0x2dc412e806b01e1) (w 0x16ba5d4c24d03fe 0x1e3c4934bab88ea 0x2df458a8ba5175b 0x14e42a084c8962b))) (q (q (w 0x2ebe376871c974b 0x1fba5d8c11b02dd 0x80c07987a107ca 0x8bc02f825710be) (w 0x3c407783770076 0x1ac03b8071028a 0xd74087816f02d2 0x14cc2a488851752)) (q (w 0x25c449d88df12da 0xee19883e10616 0x3ce31689ed0e49 0x17844f6c6050c51) (w 0x1e7c5d287fd077a 0x1d225d4c3910fe2 0x19143c583770b42 0x196c17182dd1767))))) (q (q (q (q (w 0xa8c3778203063e 0x3cc01d83e51752 0x10141f083310722 0x2eb41fb830b0806) (w 0x25b43ac824d067a 0x2df44b8893b11be 0x2eca01dc96915b6 0x95c32d8701045e)) (q (w 0x2eb637782030e3e 0xf845d683e51751 0xc2c20180f3080a 0xec20a89270662) (w 0x237c4b68759067a 0x2b6c5be89711276 0x1e1201dc969162a 0x2c525d4c7010c02))) (q (q (w 0xf845d14b1586f2 0x2c54493830b0806 0xee5be87590076 0x249c58ac30b0809) (w 0xee01d83ab079e 0x2e8e36e86df0e3d 0x2eb60fc81f704ad 0x161a5d9c5df0991)) (q (w 0x2e7a5dac5e7023e 0x47c0b7858700ee 0x215437a4bb78bce 0x52c3d14bb99042) (w 0x5bc0b68123022a 0x2ef608785889777 0x5a25dfc5df0b09 0x2892585c2571616)))) (q (q (q (w 0x51c0b44bc18bba 0x1e8c5e2c1151787 0x2eec03b8071178f 0x27b62ef89ec9777) (w 0x2eee4f68bbb1749 0x1bfa5e4c3791519 0x1c043914bcb89fe 0x2f3e3ae8684979b)) (q (w 0x43c5e8c1ff06b9 0x19745eac33117a7 0x109421589470b12 0x3cc5dd8bd78852) (w 0x2b6c5d18bad0eb2 0x1c7a5ddc6c50076 0x200a5ecc7010dde 0x2e6a5edc3bd0526))) (q (q (w 0x2f1c5d24b9b8bca 0x343e24bc793da 0x196c104844497bb 0x2c2a5efc74b0cb2) (w 0x2a341ac81ff021e 0x1012585c33106f2 0x13fc3bb4be1876e 0x2f9623889b097c7)) (q (w 0x18b25f3c1110f41 0x2e6c2f38bb70a72 0x5c00c886497d3 0x2fa401d4beb8026) (w 0x24b449088bb0e96 0x1b142028bad1746 0x2eec1e783db0756 0x20c21d84969777)))))))) (q (q (q (q (q (q (q (w 0x2fb63c7878897d3 0x264009855501e1 0xde41b84bef8166 0x48c221803097e3) (w 0x5b2018c20900ee 0x2f1c5f9c0710296 0xc63db80af0062 0x5a4057c14516bd)) (q (w 0xcc41bc8359021e 0x9540b74bc78eb2 0x191c1ae865b021e 0x216c50d8709057e) (w 0x182c38087f90f16 0x18043bd86eb0e3a 0x18ac2ee85e50bbe 0x24cc17c87590c5a))) (q (q (w 0x2fd618583311262 0x2edc4f680311749 0x24c45fa85390a82 0x2f5c5e3892d11ae) (w 0xc0c185830d0eb2 0x1c72018cadb0d8a 0x23925e3c6dd0dbe 0x2fd60fb81fd0cb6)) (q (w 0xc601d80311775 0x7c2758539173d 0x18b40b785870b16 0x22ec2f3811f036a) (w 0xf6c49088d71262 0x2b6c01883ab079e 0x7e5dd830b0076 0x2a32018c08302d9)))) (q (q (q (w 0x251c32e837903fe 0x71201dc4250856 0xfbc20b4b9f834a 0x2fde305862a9777) (w 0xfbc3c54bf9974a 0x2ff63ae89bc97f7 0x97432f80770889 0x10a4212858497ff)) (q (w 0x300e3c787749803 0x14c3ca4c058dd6 0x195c0b6825903f2 0x161403e8123022a) (w 0x20cc2b6854f0b0e 0x1bcc42688550fda 0x18b431484e50a16 0xaa4603c6dd1802))) (q (q (w 0xc42604c4870e96 0x1fb2605c289051a 0x20d43fb8c0b13da 0x30361fb854f105a) (w 0x291a607c379142d 0x43c6074c118296 0x1104606807d02de 0x43c0b74c0d8a16)) (q (w 0xcc40ff825506ba 0xa343708adf181f 0x304e41787f90522 0x96460ac33117a1) (w 0x45426487a300a6 0x5bc0b68931021e 0x304c2a7807d0612 0x3066198835c982f))))) (q (q (q (q (w 0x1c40b6805304b1 0x30344f68c169837 0x2fd42438c0107b6 0x302452c84430882) (w 0x18b4314850b0eb2 0x304a60ec01f0e96 0xf3c3ac8c1393da 0x1f454e816e983f)) (q (w 0x307e2858c1f0a9e 0x2334056811f0369 0x20bc3d987f90512 0x47c45d40ad8a9e) (w 0x6d603e830902de 0x300460b83ab0159 0x307460f89ed036a 0x1d6431686290a16))) (q (q (w 0x11045fa84871802 0x7c6048a590886 0x2bc0b640ad8e96 0x1bcc42487f2836b) (w 0x213437947b38622 0xaa427287f38fda 0x10ec6064c098dba 0x18b43a58c0114b2)) (q (w 0x110460f4c0d8c52 0x2fd452c8c0d0876 0x1d2c60083cf180a 0x30163ac86290c5a) (w 0x3024603856d14f5 0x18a42858c010552 0xf6c6094c078c5a 0x301453883090a9e)))) (q (q (q (w 0x11045db88c10eb2 0x2fd431686290a16 0x296421d89631802 0x7c056874b180e) (w 0x2ede03b8258815b 0xaa43f9c6dd0fe5 0x301e016865e980b 0x30362a787ed1059)) (q (w 0x20343fc842b17bd 0x302a609c54f105e 0x153c60988350fee 0x302e15486f28fef) (w 0x212460586050fed 0x121c285854f105e 0x303c32f47f787ee 0x1d2c3fb84e109ca))) (q (q (w 0x20523fbc3cf0eb2 0x109401684450f46 0xcc41bc8358981f 0x1f40b7810f182f) (w 0x18b431483cf0fee 0x1b845ef47f78eb2 0x20344248c0b1826 0x1814609c54f105e)) (q (w 0xffa60ec4870a16 0xeac4938c1f839e 0x5b4198810f06ba 0x197c0ff825502de) (w 0x1d2c60e84e109ca 0xb40b74c1d8eb2 0x307418489269843 0x18b4056801f0fee)))))) (q (q (q (q (q (w 0x138460947f78c52 0x5bc604865f0106 0x2a34087860503fe 0x1d2c01d8379182e) (w 0xee1e787590a16 0x2a0e21384251505 0xec068854516c5 0x196a01dc6290c5a)) (q (w 0x18143f940d18dc2 0x291a5b1ca830552 0x196c32f86e1087e 0xffc1d58c1903fe) (w 0x30263ac81cf0296 0x2d8c5fa89270c0a 0x5bc0b6810f01ea 0x2564041853d1506))) (q (q (w 0xec285874b003e 0x18a4056801f0fee 0x1cdc344403b8c5a 0x1fde323873a815b) (w 0x2a0e0fc81f704b1 0x1a225b1cbdd025d 0xb2c5a54bdd80aa 0x48c0b74c1385a2)) (q (w 0x191c32d4c1d80ee 0x2e4a612c74b1847 0x30042c3858b0882 0x30a628b8684984f) (w 0x1dc6104c2b8a22 0x5b407a87a29843 0x30b612a820902de 0x30be3ac83cf182d)))) (q (q (q (w 0x2f72618c3ef0831 0x13842224bdd80a6 0x30d62728c0a9867 0x301a61bc6470cb1) (w 0x30b45db4c078412 0x2ede42688570f2a 0xde43ac83cf1519 0x30b65f98c2c9873)) (q (w 0x1fca61dcb5f1269 0x2b7c32d828709da 0x139c276865e987b 0x45408885ee987f) (w 0x1fec3cd883f1883 0xaa43d94c43904a 0x31160d680b08f67 0x1d2c5ef85830cb1))) (q (q (w 0x311e2768c0497bf 0x1b7460587f110ad 0x177c2f0812e9893 0x1edc62280da825f) (w 0x30143d988570a32 0x1ede2e184ed1816 0x24d2622c9c51261 0x52c5b14c4b8f1e)) (q (w 0x313607a85e50bd2 0x3d4626860b1821 0x954104816d02de 0x170c2ee8c45067a) (w 0x311c6038c10989f 0x36a608c0f50b86 0x9e3db87b3004e 0x9a3dbc583181d))))) (q (q (q (q (w 0x12543db865f0552 0x3d460885110a32 0x9e61f816d02de 0x13246218bc30f45) (w 0x1dc30585198b86 0x1774622802718a3 0x313c61f8c1b0c46 0x314412c40278e96)) (q (w 0x306c61f80270596 0x1774622874b189e 0x762013c8ed12aa 0x1962627c2cd059e) (w 0x29dc61d4c5189da 0x30bc4934c5384aa 0x315262bc5df18ab 0x43c62b8c430bca))) (q (q (w 0x5b40b4807700e2 0x203c41e85ee98ab 0x160c3db84450222 0x313c3d9865e901f) (w 0x1f425c84c1101e 0x3154041807700e2 0x31143a5816d02d2 0x51461d47b38bba)) (q (w 0xec0138c530f66 0x271446b4027803e 0x9c4e289208f67 0x9e01d85dd0f66) (w 0x19646048bf30f6d 0x43c6088c470dc2 0x170c0b6816f01ea 0x1ede23a86968f67)))) (q (q (q (w 0x30263ae864717b9 0x1d2c00f860b0f65 0x1ece01382550076 0x302c3fc86e117bd) (w 0x1f0c4068849025e 0x13223e1c54f105e 0x343e2812f1336 0x82419e8bf3185a)) (q (w 0x9540b6816f01ea 0x1f161ca81d6825f 0x1e6c3f583e307fe 0x130c2878bdf97e6) (w 0x7c3d9862b025e 0x82417f82f50076 0x9540b6816f01ea 0x5b40b78c4d004e))) (q (q (w 0xec19e82550412 0x14643708c3c825f 0x197a28ccc3f0b86 0x203442484451816) (w 0x1f0c2a78115105e 0x30fc60d85190c56 0x1dc04181690e96 0x210462047b382da)) (q (w 0x197c6058855176e 0x94c3d984c1101e 0x5b40b4808300ee 0x1ece3a58c3f1836) (w 0x30cc37085df0ff1 0x2124605865f0cb6 0x30fc2a7882f101a 0x302c61282388f87))))))) (q (q (q (q (q (q (w 0x1e8c3cc88570fba 0x203e12c816f01ea 0x146628c87c30c55 0x2d623e1c3af0361) (w 0xeac1ff48498eba 0x2f7a5dbc3e116b3 0x182c315850f028e 0x203c04185190986)) (q (w 0x1d2c61f8c1b05fe 0xcf418482f50f66 0x21343ed82388a1f 0x197460586470a33) (w 0x1dc61082590cbe 0x4bc60d8c3f0a1e 0xbd401d874b003e 0x7c4768955004e))) (q (q (w 0xee0418494804f 0x2fc2068c6dd01a1 0x3d45b1412f8662 0x1ece022842c8a1f) (w 0x5ba3edc08302dd 0x203e0388c1b17a6 0x9e00f80271325 0x2ffc11c87e51029)) (q (w 0x82403b825c97a7 0xef40888bc297bf 0x1e7c3f787fd0f42 0x30940418bd28223) (w 0xac412b825d187e 0x1d2c5f981110406 0x10142018391175a 0x1d745a5411197be)))) (q (q (q (w 0x2fc61f2840297a7 0x25c45f8893b0221 0x51c3cc4111867a 0x5a460d82390fba) (w 0x95c32f8c250b06 0x1d2c5ed82030562 0x179c5ef8391175a 0x203c5e1879497ff)) (q (w 0x1d6419887fd0b06 0xa2437083bd0cb2 0x1d2c19e8bff0dba 0x2f7c1c883ab175a) (w 0x1d645eb480f8bce 0x2f0c1f2880e9787 0x101420183ab0e96 0x2c2a088c0270222))) (q (q (w 0x249c407c759079e 0x2802585c111004e 0x2f5412e4a019896 0x280445d4bc382de) (w 0x203c2f385dd003e 0x4465858111004e 0x2faa407c01f12e9 0x7fc32f4a019266)) (q (w 0x4543cd88309617 0x1c403e8c270a9e 0x139452c4bd59802 0x1ffc1de4bd789c2) (w 0xa24498882f080a 0x1f45ea854f0522 0xf6c45d482f8e96 0x2f0c1d5840517ab))))) (q (q (q (q (w 0x20be60e833d105e 0x1f43cd88310a9d 0x5bc2b780711787 0x2f5c417811f0b0e) (w 0x300431686290a16 0x1d2c00f8bad183a 0x1b740298b92905f 0x5b412d8c010b0a)) (q (w 0x125c5eb853514b2 0x7dc0b781230e96 0x2fae041843b04ba 0x19625ffc4031241) (w 0x30e2608c6dd0dc2 0x174c2ff4c1b83fe 0x2fac3ac882e9843 0x20be4078111004e))) (q (q (w 0x6d45f98bc51785 0x18a45eb850b183a 0x2fac5d68c010c5a 0x4443a58027003e) (w 0xdda013c82f101e 0x642174111845e 0x9c00f8992836b 0x1e2c1b685ae803f)) (q (w 0x7e59e801e804f 0x203e17a82ff0fdd 0x21a2417ca1b0f11 0x25fc00c8013002e) (w 0x2fae06780ea9787 0x16aa616c36d0f15 0x18a2619c47702c2 0x30743cd4c3b8a16)))) (q (q (q (w 0x1eca5f9cbf3178a 0x2c5c2d74c3d802e 0x2efe2b68bbe962f 0x18a2620c7090e3d) (w 0x149c3c54c458bba 0x31363738784988f 0x1a6a627c45b0b5d 0x6d2629c5af0e86)) (q (w 0x219a0dac47108ee 0x31564ce8019002e 0x315e2ad844d096d 0x12ca62cc4750b59) (w 0x315a62dca0908b2 0x1ba43264c578132 0x12d401c84ac8c9b 0x317e22c84ac98bb))) (q (q (w 0x1dea5c7cb8f06b1 0x1c4a630c4f509e6 0x1e243c28c6385da 0x11342ad84ae98cb) (w 0x5842d64c678132 0x15e42184c6988ee 0x31b605c81c898d7 0xd72637c11f1189)) (q (w 0x14443154c71866a 0x2fc2639c5350922 0x304c2014bf185f6 0x31de600893a98eb) (w 0x11aa615cc2b0c55 0x11dc2184c7980ae 0x30ee61d862c98f7 0x30ac28685090d09)))))) (q (q (q (q (q (w 0x23404b88649857 0x31f6194873a811b 0xdba63fc2f30501 0x24da640c23b07ea) (w 0x320e21384250922 0x169a642c23b06dd 0xabc1074c878c36 0x110c091858a9913)) (q (w 0x14942d284809917 0x41c2be45a580ca 0x323e2a2862a991b 0x213a648c5530c81) (w 0x4ec0c84c938122 0x1d641af4c95813a 0x325e15f877486bf 0x101a64cc78d16c1))) (q (q (w 0x10ec249440787de 0x185402e84829937 0x2c8264ec5a90b56 0x5742d44b2180b6) (w 0x23fc35b8906993f 0x101e3c784069943 0x19c17486950495 0x32963c787869947)) (q (w 0x16aa653c5430c55 0x32ae0ae8ca9944e 0x2bba656c5490e49 0x10c2599c3d11666) (w 0x18243144caf8122 0x32ce2a4862c9963 0x32d61988a9f16ad 0x117e381845f0d09)))) (q (q (q (w 0x240265bc601155d 0x111a65cc8f70d62 0x2c8a65dc7951016 0x2dc0784cbd828a) (w 0x33061f78370997f 0x241a661c3d5116d 0x4dc4274cc58d86 0x18243154cc78262)) (q (w 0x29ee3a88a7a9993 0x213a5a2c2ed1689 0x1d844d44ccb826a 0x1a442958712999b) (w 0xfbc6528789168e 0x10ec5ca4ccf9632 0x33460f08878972b 0x213a669c0630495))) (q (q (w 0xdc41b780ff00c6 0x335e092858699ab 0x209266cc2b90831 0x7b456e4cdb8fa6) (w 0x3376187872295bb 0x162a3d2c7a50b11 0x1a8c32d4cdf8876 0x4f46654ce18c8e)) (q (w 0x170c2e585869997 0x283c0b385948b97 0x1d7c2128429084e 0x1d34092858899c7) (w 0x5a2672c4250852 0x4740b44ce7823e 0x33ae2f3858a99d3 0x1b0c5494ced823e))))) (q (q (q (q (w 0x24ea677c425084e 0x1e343b94cf18e9a 0x33d656988bc99e7 0x11ce38584730d2d) (w 0x6da67bc6bf0cb9 0x109c2ca4cf9817a 0x1b244794cfb8852 0x109c035809b0926)) (q (w 0x151c0424cfd884a 0x17b441f89550f5a 0x131425d8009000a 0x4c21144bb8c42) (w 0xed41a544c58032 0x300267fc1290f5b 0x24da600c93b0bba 0x124a67ec09d19fa))) (q (q (w 0x10942138d018d92 0x10941038cf69a07 0x1de267bc74f0856 0x1b0c4aa4d0587aa) (w 0x5140c3806b0926 0x24fc2dc859503d6 0x24dc2128429084e 0x3426053818c9a0f)) (q (w 0x250c45e85e718ed 0x342e49d81eb03ba 0xd52686c595127d 0x340a687c21d070a) (w 0x21244a44d118106 0x43c2c4893a9a27 0x25244ef89369a2b 0x317e62e8c5e9a2f)))) (q (q (q (w 0x1be43ab83d30ee9 0x346e3e982109a33 0xf6c68ec5fb13cd 0x34861ed89e69a3f) (w 0x4a691c6f70ef5 0x12dc259851d18c2 0x724019818898c3 0x14942d54033826e)) (q (w 0x2840c34d258b52 0x34a618484029a4f 0x692695c3a70f11 0x16a2695cd2b0aee) (w 0x2a4a696c5a700ca 0x16b2549c425084e 0x18c2d5447d88fa 0x34c603f816c9a5f))) (q (q (w 0x10942148bbd0311 0x10540c64d338e9a 0x90c34d4d358312 0x18f269bc4790c96) (w 0x23ca69cc79303d6 0xe1c0a14d3b9a06 0x12ba69ec18f0312 0x35062ac8d3f8896)) (q (w 0x5ba4f2c15b13c9 0x278c00b4d4380fa 0x5c26249e39376 0x56c23e44c5929e) (w 0x11dc6a089e288fb 0x6224f1c09102b6 0x192c33b4d41821e 0x351e30885da9a8b))))))))) (q (q (q (q (q (q (q (q (w 0x124a4fac79313e9 0x2ef26a4c425084e 0x13126a5c4250852 0x12ba6a6c6110c2a) (w 0x15dc6964d4f813a 0x354e18587229aa3 0x3556201830b11e5 0x108c6abc57913bd)) (q (w 0x356604e809102f2 0x18b24a5c0a71295 0x345251cc16f1472 0x12ba6adc4250852) (w 0x2442694d5d8a3e 0x23c04d84229abf 0x2ba46af84b29ac3 0x357e4a781b5098a))) (q (q (w 0x358e2bb861b0b51 0x28aa6afc15d1abe 0x5744a78afb0432 0x359e1f083769acb) (w 0x8a414a8b750496 0xe041be83831242 0x108c19c85791aca 0x11d44aa887f0cea)) (q (w 0x12cc2ad84f508ee 0x357e6af815d096e 0xf841bb822f04b5 0xe0449083090806) (w 0x277c4a48afb0d66 0x21fc21183390af2 0x29c051809111e6 0x357e0ae8d5f00d6)))) (q (q (q (w 0x35346b2c5770b51 0x25526a6c559098a 0x35a662b887f16ea 0xddc1d5874118c1) (w 0x35a45aa83e1080a 0x8bc6b184c518ae 0x248447986b30d12 0x253c21383810706)) (q (w 0x11d44a4875d0856 0x27425b84b30a3a 0x33ac49d4c5782ba 0x6340878137117a) (w 0x14746a6894318ae 0x357c04e84b70966 0x21fa62bc15d084a 0x151445e8c6183b6))) (q (q (w 0x10942138491155e 0xdd419b8a0a9a9b 0xe0c13f828106e6 0x1b244a488f30482) (w 0x34ca6afc94f0d62 0x33bc4aa4d699a9a 0x35b662b8d6b926e 0x2b4c0878a050319)) (q (w 0x21fc45e85890102 0x352469981e903be 0x10942148d6d1286 0x5746af893b0e9a) (w 0x6326b6cc57126e 0xdc2114d6f977a 0x1d1419c805b0cee 0x35c61b883750e82))))) (q (q (q (q (w 0xdca69dc3831a75 0x9046b08d738672 0x1ac4364894911e6 0x57469d8d491aeb) (w 0x90464e4d7780d6 0x358419c857906e6 0x35dc6b64c9d82ba 0xfea62bcc57126e)) (q (w 0x16542c78345039e 0x10a4213825d0b12 0x35b63af874f084a 0x35b46bbc6c512a9) (w 0x28c43f83091276 0x24840358d03126e 0x242c1c188f30702 0x35b662b893f06fa))) (q (q (w 0x77c6bcc6091285 0x5140c488bd1af7 0x16542c7810f0252 0x109421484270b12) (w 0x35b449d875f0e9e 0x315c49f837d1216 0x35f6304858e9adb 0x1d7c6bfc429084e)) (q (w 0x315c6c1c93f1b03 0x340c49b4d859286 0x10a42138acc9b0f 0x34540c64d898ebe) (w 0x35b421284291b12 0x279a62bcc57127e 0xffc1d587571802 0x35b46c28d7107c2)))) (q (q (q (w 0x34540c54c0198ae 0x10a4600892103d6 0x30066c28d6d084a 0x108c479809d1b0d) (w 0x300402c81551ac2 0x9fa600cc5700d6 0x2440c74c578482 0x30066788c009a2b)) (q (w 0x10a46a4806b1add 0x1a8449d874d084a 0x35b60ae8cf19802 0x8bc0c684a71955) (w 0x1d342c48689021e 0x10ac2128429084e 0x25243ae815d0d42 0x35b449b893b0d96))) (q (q (w 0x2dd443f4d6d9802 0x342c05183e11242 0x8bc0c5818d06ea 0x1654344810f028a) (w 0x252449d874d0b12 0x10a421386cb12aa 0x3004350842b084a 0x35be6b6893f0ebe)) (q (w 0x2b346b78cf1126d 0x109c6b6893f0ebe 0x1d7c2ca4cf18852 0x35b60a2815d127e) (w 0xffa6b7c429084e 0x2ba42114d7187c2 0x24dc25389e31b0b 0x34cc0358cfd1a76)))))) (q (q (q (q (q (w 0x253c56988bd03be 0x242c3a784250852 0x1ac6b44d3b86fa 0x24dc6418d030c46) (w 0x1bac3924d6998ee 0xeac2a4877b1b0f 0x362e0ed840510fe 0x33f425380911b09)) (q (w 0x25541858d8b1a66 0x22f463b85dd1ad2 0x10a469d894315a6 0xe0c47986a1084a) (w 0xdf4485874f0eae 0x300449d83811242 0x7a46bc4cfd99e2 0x34ee1a284049a67))) (q (q (w 0x28c5aa8d6984ba 0x6240358d03126e 0x16242c7810f1af6 0x1d7c49d8ad3117a) (w 0x10a42138cfd127e 0x248460086a1084a 0x1d3c1c188f30702 0x3006678837d1216)) (q (w 0x24fc678c75f19f5 0x30066b78c0099f7 0x57449f84290b29 0x228267ec145084e) (w 0x35aa681c94f1436 0x16cc4a18d798b6a 0x35ee600875f127e 0x24826c2c78d0c7d)))) (q (q (q (w 0x61c1c083831aaa 0x1ac2a3887f1a66 0x25543618d491906 0x43c2ca858f039e) (w 0x10942148427141e 0x16cc49f8d6f1af6 0x250c49d85b7126e 0x35563048d339802)) (q (w 0x163a600cd791801 0x109c600893f1aaa 0x30066998d7b0852 0x357a699c10f030d) (w 0x7a46994d559aea 0x2ffa699c87f0b12 0x61c1ba8d0b07c2 0x1ebc3f14bff8e9a))) (q (q (w 0x36411b87af810a 0x357e004800504a6 0x16542c781cf0805 0x10a421385b3127e) (w 0x2a4e54989549adf 0x35bc49083811a0d 0x357c54989430b66 0x1a14641810f05ae)) (q (w 0x1d346a485890d12 0x10ac2128429084e 0x24ec358848702ca 0x357e6bf893e9a0f) (w 0x8bc689c2411a25 0x35d667b88f29adf 0x35e61be83831216 0x345a6bdc3ef06e9))))) (q (q (q (q (w 0x35d268bc6bd0d4a 0x352449b8d7f814e 0x63450b806b1216 0x16242f3810f117a) (w 0x10942148d1718ee 0x24ec3a58d7902ba 0x1dec1e488bc9a2f 0x19642ee85e70dd6)) (q (w 0x10ac212894f18ee 0x9044794d8d9276 0x363435286bf1292 0x1d1c513837105ca) (w 0x35e40ae8d170e7e 0x285c45e4d178e96 0x33dc2f3810f1216 0x10942148c770b12))) (q (q (w 0x23ca6c6c93b0e96 0x1af42138d8d1a26 0xbcc5ff4d13845e 0x197408781ff04f2) (w 0xdcc19c8d610b12 0x10a46c68d1311e6 0x24ec3a5842b084a 0x16d449b8bff8d7a)) (q (w 0x24fc6bc815d1a2e 0x344e60089471b02 0x30044a386b712a9 0x30046bf89469ac3) (w 0x35d61c18d749aff 0x13142fb86fd0ee5 0x1e243c28a1b0a4e 0x15dc39f894f0f1a)))) (q (q (q (w 0x2cd468989430b3e 0x2d340ae8d131286 0x3606689894302ba 0x1ac6bf8493126d) (w 0x35fe6b08425084e 0x30044a38d75031d 0x2b4c49d4d759afe 0x10a46ba81df117a)) (q (w 0x1d2c6898943084a 0x24fc6c48c01128e 0x4a425d4d759b02 0x162467b84931906) (w 0x1094214842718ee 0x1af449d874b02ca 0x250c6ba85b7126e 0x12ee60089471a26))) (q (q (w 0xd6a67bc24106e5 0x19740ff8d138eb2 0x1d2c21584251ab6 0xdf41988c01128e) (w 0x12ee6b084bb1216 0x300601c80430319 0x127c0f48c9d0155 0x108c574818d0316)) (q (w 0x2ae25d815d1802 0x32aa64ec5791699 0x35ba6adc05b00ba 0xca41a54d61884e) (w 0x35563508d549adf 0x186c49f875f0b1d 0x180429584fb098a 0x109c3c487870ee6))))))) (q (q (q (q (q (q (w 0x1dd2262c4bb0852 0x35340c34cd999b2 0x1614641810f0c46 0x10a46a4806b0b12) (w 0x355449d874d084a 0x17743bd4d4d926e 0x340c15d85851aeb 0x24ec3a684250852)) (q (w 0x254425d866d0cde 0x204699466d8976 0x10a46aa8d4900d6 0x19be49d874d084a) (w 0x340e3258aa91a05 0x19b633684bb12a2 0x33bc699c66f1285 0x19b40228d029aab))) (q (q (w 0x10a42138d6d0976 0x5140ae8d0c8cdb 0xcc43ad835a9a07 0x341c25589369a1b) (w 0x1d7425d818b030e 0x6bc18483fa8957 0x77c0f488bd10fe 0x22f41848c6090ff)) (q (w 0x21fc4a185e70806 0xdd468583e11242 0x1a24087822f0956 0x1acc67e85890b0a) (w 0x10ac2128429084e 0x21fe3ae893b0e9a 0x29c0c685b51abd 0x21fc479875d1a9a)))) (q (q (q (w 0x109c2c4810f1a06 0x24ec3a684250852 0xd6a630c9490eba 0x340e3ad821d0266) (w 0x63a630c66d18c1 0x342e2db8d07814e 0x352e49d874d1a95 0x12ac67ac1df19e9)) (q (w 0xce4681890b1a96 0x109421489510846 0x23cc49d874d0976 0x250c336894910fe) (w 0x8bc34444ab98c2 0x11449b827f0d62 0x10ac2138039089e 0x21fc479875d0976))) (q (q (w 0x286a630c66d1292 0x23c1ba827f0432 0x31844a884ab047e 0x19b44a4887f11e6) (w 0x1eba255c4bb129e 0x320c38282370a8e 0x1d746a486850d12 0x1b344aa89371292)) (q (w 0x14213824d0da2 0x1a840b2842b0012 0x33f469940058956 0x2554365893719de) (w 0x14479887f1292 0x5746aa40098956 0x2554004875f127e 0x21fc4a486cb126e))))) (q (q (q (q (w 0x16255800511e6 0x30042d98bff1285 0x251c25d848708ae 0x1d7c49f815d000a) (w 0x345c59a89428013 0x2449b85b508ea 0x1d7449f894902ba 0x2600289470ebe)) (q (w 0x144a385b51a2d 0x2467e44ab9b06 0x1ebe4a5818c8cdb 0x180443fc78d0c75) (w 0x24fa4a5c4271382 0x4cc211894b13ca 0x13e449d87590f5e 0x19b4600845909e2))) (q (q (w 0x1425589430b6e 0x62a3d7c3310976 0x1d34212842919ea 0x12ac4a185b71276) (w 0x2ef43d7890b0cda 0x24ec3a684250852 0x2ac0a28cfa8957 0x115c021800f1802)) (q (w 0x2ae25d80050956 0x1af40bb8d6106e5 0xcc40558947126e 0x61a336c0050956) (w 0x242148427159a 0x12ac22b80430072 0x23ca004c4bb000a 0x240bb866d0cde)))) (q (q (q (w 0x16cc49f84ab126e 0x77c0c340098156 0x33c45698145117a 0x16cc49f80091216) (w 0x1d3421284290156 0x115c02180391276 0x1625d80050956 0x144a184ab1ad5)) (q (w 0x261988d12800b 0xff2055cd790009 0xf7450d41778736 0x1d5c3c689e7098a) (w 0x22f42c285dd129e 0x251c4a185890252 0x10a43aa84250156 0x24ec002837d1216))) (q (q (w 0x26e437c8a1a88af 0x29ac45e894f098a 0x24dc22789510eae 0x115c2c285dd1526) (w 0x141be890b0eaa 0x251c21284291276 0x622255c4bb0156 0x163c051893f0b6a)) (q (w 0x1c940e486230b2e 0x109c37586f90eda 0xc2c6c58589021e 0x24dc227895112aa) (w 0x29ac45e84bb1526 0x242c3aa85850bba 0x23cc212842906fa 0x1d5c1c089210706)))))) (q (q (q (q (q (w 0x251c00284571276 0x1012255c4ab0156 0x12ac3bd84c58756 0x17744aa830b0eae) (w 0xdf448587550b0a 0x251c21284291276 0x24841c188f30156 0x622255c0050702)) (q (w 0x24fc4a485b51ab2 0x362c255875f0eba 0x113c4a889550616 0x248425d8a93126e) (w 0x43c1c188f30702 0x1d542c285dd0b12 0x242c53588bd084a 0x143ab842906fa))) (q (q (w 0x2ac4a3893b08ae 0x115e15e82288157 0xe0c4798d770155 0x20cc3f14005800a) (w 0xdec1ac40ab8aa2 0xdec10e8d0c8957 0x14688889e8977 0x165e1e688bc8aa3)) (q (w 0x19b6367809f04fd 0x5c009801910bd 0x4ec42f466f92e6 0x11fc63547af8266) (w 0x217a419c5ad0b52 0xd5a45ec131026e 0x27a24a3c21d0666 0x15ac2ca494b8626)))) (q (q (q (w 0x13b42e184c892a3 0x27a602282289383 0x1a1434482d7046d 0x2b4e32589d89527) (w 0x1e8a22fc6ad08bd 0x21b2356c1190256 0x22c400980170032 0x2ffe10386f4977b)) (q (w 0x30062f885771a8d 0x31862a98559002d 0x31ae35886c31331 0xa82641ca1b0f0d) (w 0x1ddc3b982c30746 0x33d6092897499df 0x31564ce801318a9 0x321a4a0c9410695))) (q (q (w 0x4ec54f4c878aee 0x1d7c0a6859299f7 0xc6413e4cfd8ad6 0x16b2681c097042e) (w 0x19e2688c15d0b66 0x2b4a689c4510df6 0x14bc3894ad38d9a 0x2ccc20d4d1785de)) (q (w 0x2cce1c083ef0f22 0x20da699c50908d9 0x14242718d479042 0x163c664862913da) (w 0x7ec2b5874d0e76 0x23a446c828f03fa 0x321246cc6090ebe 0x5844f748e987da))))) (q (q (q (q (w 0x98c50d836e93df 0xcc4475835b153e 0xc2c5d64d4986f6 0x34426a6c8ed1a97) (w 0x10ec32e4d118c2e 0x2c626aac1fd03ee 0xcc41bd8c3904c6 0xf6c2f388b49ab3)) (q (w 0x87446e835714e6 0xdc26afc7590da2 0x51438b8d619406 0x239c0b4875d0d0e) (w 0x23746a486cf021e 0x357c4728bf51aaa 0x1a8419881fd03f2 0x356446b837b0eb2))) (q (q (w 0x2fd646f874d11da 0x211411f815906e5 0xcc46a481330276 0x2fd444b837b0eb2) (w 0x333e3c78cce97eb 0x23b45d6830b11ae 0x2fd446986a10662 0x356618588ec9a93)) (q (w 0xde46afcd4d11ad 0x2fd446986a11a92 0xcc41bc8cce97eb 0x235c3508d4c999f) (w 0x1c046414ccf999e 0x87464c83569a93 0x238c3ac833111d6 0x1dd264cc37b17ea)))) (q (q (q (w 0x1d64475878d16c2 0x196c3758bf511c6 0x7dc64c88e50e96 0x234c1bd86a103fa) (w 0x4ec5bb4bf5999e 0x5544224c9986f6 0x22667cc9902b2 0x8545ab400986f6)) (q (w 0xdec66788eb0012 0x4cc09d88448013 0x333c1b9823f0012 0x1d22004c37b0662) (w 0xd4e1a9821d0c9a 0xadc141806b02dd 0xfcc150875906ae 0x2fd4475810306a6))) (q (q (w 0x2d240878009112e 0xcc41b98241134a 0x1d645c7435386f6 0xa0c1f982a1056e) (w 0xd4c422821b006a 0xdcc5a489a5047e 0xdec5fa833111d6 0x43c00488971512)) (q (w 0xd4e16f827a806b 0x22d40b4811f11bd 0x225c0a688eb078a 0x4140b14ccf8012) (w 0x35ae1b783a9047e 0x8545ab8a1b0542 0xcc44758ccf06aa 0x242c6803506f6)))))))) (q (q (q (q (q (q (q (w 0x32061bd83311902 0xb7c422821b04f5 0x8ec5a4836f02be 0xcc41bd89ef17ea) (w 0x5a408f88b485bf 0x86c46f8355078a 0x23ac0a2815f108a 0xdec4f78009112e)) (q (w 0x320447082df0662 0xd45bb4009806a 0x1d6454f4ccf86f6 0x4341d382a11adb) (w 0x269466788450af2 0x23844f782df0012 0xdec19888eb1902 0x91c57c4009806a))) (q (q (w 0x4366ac88d6806b 0x30bc0048d5f11a5 0x239c01a88e485bf 0x2d1416f86b30d7e) (w 0x244698bf50662 0x4ec0b4889685bf 0xfd41b78245108a 0x3fc0a28331021e)) (q (w 0x23b2122c2df1692 0x234c6a682df8d8a 0x9141bc88d70012 0x2416f88d2848b) (w 0xfbc3c7841885bf 0x234c16f8bad05e6 0x23ac54b83790012 0xb7c5d6810d048a)))) (q (q (q (w 0x239a004c00911a6 0x7e422d84751092 0x916318818a821b 0x352a16fcd5b031d) (w 0x1bfc3ba43a78d8a 0x211257cc5f70c63 0x2eb600980170032 0x18aa5fac2231551)) (q (w 0x1d340e14c818a66 0x1bac1d5877a8387 0x18b439284050bba 0x2112667c30f0a92) (w 0x192c3db4d4b8af2 0x356610a827a9a9b 0x5a6adc4fb08a9 0xefc4a34d5f8a56))) (q (q (w 0x18926bbc3850eb6 0x149c2404d798912 0x23c0c34d7f8d32 0x11e434d4d8182b2) (w 0x85c1414d838486 0x362e22d8ad29b13 0x2ac60048ab111a9 0x355255ac5dd1569)) (q (w 0x2446a87550d7a 0x22d41da83489b1b 0x7ec0f581df11ae 0x363e00488d503ee) (w 0x17ec2c381291169 0x2446a87550bba 0x364e1d58a249b23 0x7ec0fb81290699))))) (q (q (q (q (w 0x365600488d50eaa 0x139c2f687651071 0xa3c2c385890b8e 0x7f40fd873b0c42) (w 0x15ac00488d50eaa 0xb1437f428f9b2a 0x7243ab87658a06 0x36663bb8d978ef2)) (q (w 0x7dc0fd83490756 0x2b2a6cdc00911aa 0x1e346cd4acb8b6e 0x365445a828f021e) (w 0x23543aa8d8f1b22 0x2ac444b856b0012 0x61c05385b8851f 0x7ec1a64d8f8316))) (q (q (w 0x2446a8d9183ee 0x238a6cec10f1b37 0x1dda147c28f11b2 0x4a41d588b50bf6) (w 0x7dc0fd834d0692 0x236600488d50eaa 0x190a6cfc0a70311 0x138c2f74da18a3e)) (q (w 0x36961f78ca49b47 0x36a63438da78e02 0xa3e3af828f11bd 0x239a6d5c45b0965) (w 0x1af435288dd13be 0x355408688dc9b5b 0x23543a7828f11c2 0x5742d58dad0012)))) (q (q (q (w 0x239439f828f11c2 0x62a6aac8df0eae 0x2eb26d6c15d0702 0xeac5e04bad91d6) (w 0x276e32589da9783 0x36be227809d0965 0x357a6abc1571aad 0x277c2d68a090aee)) (q (w 0x355c422815b1642 0x192c23a86971b5e 0x211614788e111d6 0x282428f8c87002d) (w 0x11dc04885ad096a 0xa3c47088eb02b6 0x36bc6a585aa9abf 0x7f40fc868908b6))) (q (q (w 0x239c6af86ab0eba 0x57414788e1108a 0x234a6a5c28f11c2 0x357e03580a71506) (w 0x1e1430e8bad1412 0x2f4c0868701190e 0x352c47286b703f2 0x2382086c28f11c2)) (q (w 0x2eb26d7c28f02ba 0x277c2d685770a3e 0x357c25a8a091b5e 0x239c14788e108ea) (w 0x352c47286b7021a 0x236646c88de821b 0x1ddc6a5c5dd0c59 0xeac46c88e30a86)))))) (q (q (q (q (q (w 0x1d3c0fb81fb0692 0x43446e800911aa 0x2372086cd5511da 0x1afc36488e5108a) (w 0x1be46a4871c908b 0x1d5c47587750dd6 0x23ae022845491b3 0x150c6c688d911c9)) (q (w 0xd241d585b311c6 0x1d3c2da88dd0d86 0x43446f81f703f6 0x2446a828f11c2) (w 0x49446f410d91da 0x35263a78d9b11b3 0x225c6afc00911aa 0x3642086c10d1b37))) (q (q (w 0x364600488d50e9e 0x23744728d8d11bd 0x36c608686cf0d9a 0x22d446b82f31469) (w 0x237c09483a704ae 0x2446a81f703f2 0x36ce0868d910d42 0x234a4efc5b513bd)) (q (w 0x36ce4768db11b66 0x36cc1c083a711ad 0x36c64768db111a6 0x36446d888d9112d) (w 0x2eb246cc00911aa 0x1e1427f861b0c3a 0xeac38087770eea 0x7ec0fc83490d0e)))) (q (q (q (w 0x23543a781fd03ee 0x1d7408686a10012 0x2364473828f11c2 0x1b4c2da8d5483fb) (w 0xa3c47081fd0eae 0x357c44b88d9021a 0x7f66a48896821b 0x43246cc06b092d)) (q (w 0xe0c0c34d498f1e 0x333c43b81db0142 0x352446b83a711a6 0x363408788e50eae) (w 0x1b0c6ca88b5069a 0x1d3c0fb81fb11da 0x225c6d7800911aa 0x225c2d988df11c6))) (q (q (w 0xe9e14788e11abe 0xe9c46e85b503f9 0x2446a828f11c2 0x26c6ce818c83fb) (w 0x5741c18b81074f 0x7f400488d50e9e 0x237614788e10af2 0x237c46e8ab1112d)) (q (w 0x8fc1d384cc91bb 0xdc41ba8bad0672 0x16a43c0861b0c3a 0x357c44b815d0706) (w 0x1d3c14788e111ba 0x7f4086800911aa 0x1acc42288e6851f 0xa3c46981fd0d42))))) (q (q (q (q (w 0x22d40ed8876874f 0x62446b83b50612 0x95c0fe8daf1a6a 0x2a0c035834903f2) (w 0x234c086834d021e 0x23540fd874f051e 0x266cd81f70012 0x2600483a71b35)) (q (w 0x208a002c005113d 0x10ac26e410d8856 0x7e6215864883ef 0x120fdc71b1869) (w 0x1e3c68c41fd99ca 0xe9e2da8d56851f 0x212226ec37b16ed 0x1a945e946498d4a))) (q (q (w 0x21163528c089047 0x27d2424cce30009 0x1b744e048778eb2 0x227e3ad8946912f) (w 0x276a45ac3831b01 0x1d4c49148d38d9a 0x235e3528c2491ab 0x104246ec5b513c5)) (q (w 0x3c4fc44118f1e 0x23863aa8ba091bf 0x2ee2471c6c117d1 0x1d4452c48e58dba) (w 0x23b63a88bd691cf 0x2b62491c79315b9 0x77459949478ec2 0x25463af89509383)))) (q (q (q (w 0x23d24edc2ab17fd 0xa5419348f58ea6 0x132c2b24325864a 0x24c46f43278ace) (w 0x159e27188ec8acb 0x263246fc10b1a55 0x1612476c6b30d7e 0x1d45c986ad1766)) (q (w 0x1244249853d0a6a 0x13224f1c0090256 0x19724fac5df0bca 0x27e632382070ea6) (w 0x46e004811b17cd 0x32e252cc0191879 0x29144514a83963a 0x1a944fc4a4595da))) (q (q (w 0x29ec5e088d49563 0x72256cc6bd127a 0x2bb63bc8add8eca 0xd32599c74f0695) (w 0x2465d4b77841a 0x2eb63c687849743 0x1de25d9c5fb1175 0x1ab44fa4bb989f6)) (q (w 0x243aa8a7b0b12 0x2f5e230868497a7 0x1e3c6824be78c8e 0x2ffe027823697d3) (w 0x302639387370699 0xe82612c1490b25 0x66e3b1819b039a 0x30d6047823f04fd))))))) (q (q (q (q (q (q (w 0x30f600a800f0285 0x163c0a48467148d 0x1962523c009199a 0x1ca421c8cb98dda) (w 0x15dc2d747298e6a 0x1e543e0812c9977 0xa9410947c18012 0x55c099818a99c7)) (q (w 0x34663048ca699cb 0x2dec4c986bd12cd 0x34ae386869c96f7 0x1a7c572c6e715c9) (w 0x15242a289669a6b 0x1d041c18cf69a93 0x355e6d0863c9aab 0x16ba6afc5fb0ef5))) (q (q (w 0xb5c3914d818c2e 0x90458c4d8d8596 0xaa44724d9186fe 0x12aa6cac71d0e46) (w 0x19c2d644ab8662 0x1742d64d9b80c6 0x1bbc3954d9d80b2 0x2432e865b09d2)) (q (w 0x2b9e23a8ae69b43 0x36be0a6860d0b25 0x12426d8c81f08d9 0xcac4d74db38d7a) (w 0x36d637c8772935f 0x5340b64db792ae 0x18ac27186289b73 0x2b860048ae09b77)))) (q (q (q (w 0x29224a2c0091289 0x2456f4a498012 0x1e56004879495bf 0x1e62006c0090019) (w 0x245c947998012 0x1e8e00487a29727 0x1e823cdc0090f35 0x243f747a18012)) (q (w 0x1fc600487f08fdf 0x1e7a3f5c0090fd5 0x243f3479f8012 0xa4e00482928fcf) (w 0x309a5b3c00916cd 0x243954c278012 0x203e004880e8e57 0x2fca5edc00917b5))) (q (q (w 0x246214bf38012 0x2d8e0048b629887 0x303a287c0090a1d 0x246244c0f8012) (w 0x250600489409893 0x187a004c0090d59 0x1fec41f46ad8ba6 0x35326d1cda31b7b)) (q (w 0x1e843f74d4d8d96 0x3d407b81d49b7f 0x3706232868883ab 0x164a6e1c0c703ad) (w 0x81c47d4dc582a6 0x13a43794dc792f2 0x1d4c32389f90cb6 0x6940e34dc9840e))))) (q (q (q (q (w 0x372e0088041007a 0x2243d3c7950f4d 0x8443d087d69b9b 0x76c050818e9b9f) (w 0x1fac3ef82369ba3 0x37562a187229ba7 0x1cec61385c71a8d 0x375e414873a9a8f)) (q (w 0x64009801710dd 0x1e8c2644dd99312 0x174c2958bbc9bb7 0x13fc3c78ca50f12) (w 0xf3c3ac8c03138a 0x377e0f0841c9bbb 0x16a26eec3ef1bb9 0x2ee26f0c57902be))) (q (q (w 0xdc13d4bb989f2 0x47446140378502 0xb0c0e44de3824a 0xdf45a44de5858a) (w 0x366c6ce89cc9bcf 0xe041b84d9b82b6 0x373a6f4c74702ba 0x373e1a4834b0056)) (q (w 0x7da6f5c2250ce9 0x37b623084630012 0xf7a6f7c14d02d1 0x1e6a6f8c2950536) (w 0xdec5464df38296 0x90c23f869a9beb 0x37de2da8a368487 0x2e4a3e0c0f50f81)))) (q (q (q (w 0x10f431685870a6a 0x180c4124df9886e 0x8ec5324dfb8c0e 0x2d02532c3751456) (w 0x1e2a6fec13b06fa 0x1d5467f4dff9436 0x380621b8dda99ff 0x19ca701c1290b15)) (q (w 0x1b94268867111d6 0x180462648eb8dd2 0x17743bc4e058c4a 0x19d44c84e078dca) (w 0x313630b8c4c9c13 0xd643a481031011 0x11b2705c6e9171e 0xdca706c8251032))) (q (q (w 0x1d643ba4e0f82ba 0x3fc0c84e118dca 0x5644044e13831e 0x1cfc2d74e1582aa) (w 0x38662f3862c9c2f 0x1e1a70dc12502d5 0xdc270ec3ef0dce 0x283a669c36f19a6)) (q (w 0x1b9c6d24e1f824a 0x36c63d18db09c43 0x2e2637386e91711 0x19c2711c74d12e5) (w 0x61a4f4c67313d2 0x38544fd4e25826e 0x4ec40449fb9012 0x1b3c18f4e278266)))))) (q (q (q (q (q (w 0x38a6710829d0532 0x3822715c15d031d 0x382637284350876 0xcc43ac837d06b5) (w 0x38be501878a9c5b 0x62409b8131085d 0xa6418f4e3183b6 0x36e2719c29d1c42)) (q (w 0xbcc7174e358106 0x38de71089330dce 0x2a5271cc45b1531 0x289c2d44e3b8dce) (w 0x38fe3738e2e9c7b 0x2e2413b8a0306e9 0x24cc17985a50482 0x38de71b8e331c42))) (q (q (w 0x1ba414f82991a69 0xa7c1348696853f 0xa7e71986e90dce 0xa7c71b8e291711) (w 0x2ad43bd429f9c66 0x25cc3ab856b0ce2 0x101437486e50756 0x3884499874f05e6)) (q (w 0x24cc1798404956b 0x55c4044e299c42 0x22c42da818d02b6 0x17742c5810f024a) (w 0x9bc138821f086a 0x19cc338877b11d6 0x38a41d589730eae 0x1ba43728ab512fe)))) (q (q (q (w 0x16d453f84b684df 0x10ec09289651162 0x8b432e8a81008a 0xcf414c81ff04e2) (w 0xa7c4cb89910c8e 0x26243bd85dd12e6 0x233c1d586e51abe 0x1167108933076a)) (q (w 0x1c0c38285cd1b41 0x14cc3428625133a 0x29c25984b708b6 0x49439d88b10b6a) (w 0x1b6c1a083450b02 0xa7c4cb8647129e 0x1dec2ee8973075a 0xeac3728d5f1312))) (q (q (w 0x388449983b5119e 0x1c944ce4271886a 0x23ae17985330b03 0x12dc0538a391161) (w 0x30ac4228b929473 0x28e42da88b102d2 0x161c540865711d6 0x110c220896504e2)) (q (w 0x253c36d84351c12 0x191c352875d0e9e 0x17744b9829f132e 0x1b946af89890ef6) (w 0x24cc1da88cf0756 0xd142c542719c42 0x114138865d1473 0x1d3c372877b0bba))))) (q (q (q (q (w 0x265c4c886470d4a 0x1164b983ab053e 0x9c614f8c2b132d 0x1fcc38282351695) (w 0x253c36d872b1726 0x1e344c442358ada 0x1de411a8271156b 0x16242c585dd09da)) (q (w 0x197432c8345041a 0x1a943ae874f0dca 0xeac14f89970c8e 0x24cc4b983ad0766) (w 0x29425b42359c42 0xa642d883230abe 0x2a02138ce21053a 0x1c140878da10bbe))) (q (q (w 0x272432b81c90e06 0x14cc47580e501c6 0x267419180a5096e 0x253c36d829d0532) (w 0x1a94710874f05e6 0x10d414f89970c8e 0x3812071c43b12ca 0xc8c05284b70a66)) (q (w 0xa6407185dd0ece 0x259421a8e21053a 0x5146b340e38876 0x4940b4840301cb) (w 0x262407185b51162 0x10d421d896504e2 0x25cc0228741046a 0xeac1da83ad119e)))) (q (q (q (w 0x2644710893305e6 0x185c3c5404584de 0x11420240e38dce 0x116710893305e6) (w 0xf84137c78d0f0d 0x1e343bc42718dce 0xeac1da88cf0bf6 0xbcc372827107fa)) (q (w 0x100a3b3ce211266 0x23ae710893305e6 0x359e1f0861f0f15 0x1b9c022876711d6) (w 0x2022022c4db09ae 0x5443d14da18436 0xcc41b74e058992 0xdec501836e9c13))) (w 0x388449982f30e82 0x2b441b94e29923a 0x2474714837b0662 0xe29808a))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,548888),(4,15089819494550180372486),(6,1805979735667294212),(9,1053962173398220933),(11,1053962173398220935),(12,1053962173398220947),(13,702641815212294172),(15,8412530502476195242009),(19,8781650096414617288871),(24,40134926082070),(25,544758906216522944908151144581),(26,1071984270167023791),(27,8560118009301034123397),(29,3837283095438648746009),(34,8671014647075161030709),(70,7084310912915574169664),(85,89162411699641512257749008),(86,4353900032386247581734),(87,12953493527),(104,522476387627212836),(113,129207717519550),(114,97867675459607),(121,73751411481228033456209968),(128,102265387180181),(134,222108194734179),(136,104465551245351),(141,14942159953224739758086),(151,106115624247446),(187,553978492321488944),(205,3357577669831729274895),(207,999920078253432979),(218,70730204196258027646017668),(219,66498963579883003948712076),(225,50583374045204),(234,51681207427091),(251,224307217989731),(252,213861857525859),(253,200118431785009),(254,5704802357),(263,10773132750418941878276),(264,10773348923201055662084),(265,10773348927599370608644),(282,8670766907307434942517),(283,1324083581899038726),(284,1324114368627269638),(286,8634116660276118233255),(289,8560329705974398263431),(290,557140423447298398545568252052),(311,15973753022),(312,15772426303),(327,15369511085),(329,1806001728584532012),(335,15772475569),(367,65289927187891973176606855),(371,13825794191),(394,1053948428160475281),(402,105564995911824),(403,123159329702032),(407,1819486138784964626),(419,32988905898004),(424,16442359860),(425,70124745022643199228035236),(426,846777897163456660),(431,9445602261634590703764),(467,1040449724912705683),(482,1053946228801650845),(484,128655545450653),(501,128655814025388),(515,128655813968032),(520,8633945520741767520421),(529,80273342496835),(534,108311694327940),(535,109411205955716),(536,116008275722372),(537,124804368744580),(546,11953868503918762827780),(547,11953940561512800755716),(548,11953940565911115702276),(553,125358017413317),(554,112163609419908),(555,810740302977540228),(556,125358017388676),(559,4353940564784773193801),(565,12027664488512367419398),(566,12027736546106405347334),(567,12027736550504854511622),(569,1044962122311262409),(574,8191327264457945718919),(576,963883583378350214),(577,1035941177416278150),(578,1035945575865442438),(597,1098981675319500948),(605,125906229469332),(610,12684107824),(612,15053020595190753755202),(614,112709740839044),(617,113809252466820),(620,120406322233476),(622,99517144924293),(647,207993875794555024665588318212),(652,1643869942170574854),(680,4899495977),(690,69823878703367138647023751),(691,468429892288651341),(698,14499546213186808733714),(702,119861130453138),(704,1058405293039943728),(709,50583239688212),(712,51682885550102),(715,869298644078583836),(722,122608969900183),(741,522469789684899860),(792,9445831969406386143404),(804,56631627399206),(806,15436906723),(822,69822882502617717389164677),(823,119860593524820),(826,1062977070777794724),(829,1071984270166614182),(854,1008928926910300366),(888,1639371844329701452),(889,1639371844329504812),(890,1639370194458083372),(895,130307430383788),(899,1648379043718479918),(900,1648378493358686254),(905,131407076245678),(916,4169432590550513066057),(917,262470492037476332793191841836),(918,1103494072113733764),(946,15906668685),(947,129207717208117),(970,1751936540138848260),(971,4280081520999218257940),(972,1769950938648330244),(973,1787965337157812228),(974,9445602263833815408807),(975,1751958533056086060),(976,1823994134176776196),(977,1842008532686258180),(978,35062833733974059618172948),(979,1193490186344906756),(981,3252489),(982,4279937388216808874004),(983,815235655193903188),(984,3350793),(985,108312969494662),(987,8781695141208057897161),(988,3186959),(990,3318031),(991,3350799),(992,163423802254450953630540414980),(993,2398342457904920166412),(994,423372453927411726),(995,3350805),(997,3318043),(998,3350811),(1000,3219749),(1001,3252517),(1002,3285285),(1004,3350821),(1005,40134926082068),(1007,3252519),(1008,3285287),(1010,3350823),(1011,1769972931565568044),(1012,1801471740275482642),(1013,1783483730447679532),(1014,14352044320389790793794),(1015,1819512527466643500),(1016,1842030525603495980),(1017,33853944744784538091667500),(1019,36876591452321773685194802),(1020,14499618272979467206722),(1021,14794766178158820032578),(1023,3219773),(1026,3350845),(1028,129202415255684),(1030,3219781),(1031,14905446628855839596585),(1032,3285317),(1033,3318085),(1036,3252551),(1037,3285319),(1038,3318087),(1040,14942340130748496445506),(1041,60480052568102),(1042,14610298737421724516418),(1043,140749636509869),(1044,219910580682810),(1045,224308627193914),(1047,140753193648300),(1049,8523395679932774531204),(1051,222109603938362),(1053,3219805),(1056,3318109),(1058,56631627014151),(1059,3187055),(1060,47834460610569),(1061,80273342496875),(1063,756685010740740136),(1065,3285357),(1068,900800198816596040),(1071,80273342496852),(1074,864771401797632064),(1075,80273342496880),(1076,963850593599782998),(1077,1035908187637710950),(1078,684627416702812184),(1079,1008886589873487968),(1080,810728206269186100),(1083,123709823656117),(1087,1013431976714764496),(1088,657604719426961424),(1099,15053034108739421585474),(1103,8449455565305607004329),(1104,8634116662475946819734),(1114,761196308224704647),(1118,707149264137011284),(1119,508946894631018513),(1129,1040457422434017449),(1130,3984965149812410720297),(1131,59380540940324),(1132,617050328923709508),(1133,8634107656925959594144),(1134,70730610069669692843434119),(1135,1153043564827664539),(1136,382843355748802580),(1137,3726625152843020312601),(1138,32946918338680239438708780),(1139,3984965149814021595204),(1140,869295895099072681),(1141,15772033086),(1142,126459138875433),(1146,3984965149811403989012),(1158,864775251229179968),(1169,1053966020816339089),(1180,35062686146492527439945764),(1182,3837377668281373466665),(1184,19275956037725488262696618093675855876),(1186,19275956037725488262696618095085256710),(1187,4058752127208035762198),(1189,1053948428160475305),(1192,47834460635158),(1193,1053966022829768839),(1195,1153055660328059084),(1231,463922444504809545),(1232,463924093772251215),(1233,8265145763751085457574),(1234,104465954152598),(1235,6936804533563372576901),(1236,531476438915391510),(1237,69823140833611887920095368),(1238,53332152991769),(1239,4280027464058251157529),(1240,972895731106570438),(1241,463922444504735766),(1242,46732801155094),(1243,1076464776492998806),(1244,9445795943908975550614),(1245,1013428127551529110),(1246,4353927054535982620742),(1247,134155184119996),(1248,1053966020816117913),(1249,13540387581146570522690),(1250,14765531317),(1251,123709823557805),(1252,508967237945262128),(1253,977365238222078024),(1254,64987179143083960426365063),(1255,4280113054992770301988),(1256,8597088054792686436376),(1257,73753182891143743537709225),(1258,101715093749800),(1259,101709120864280),(1260,1044962122311188649),(1261,110016271317446433922424869),(1262,8560329705974398525606),(1263,8523364151435908554902),(1264,8006751703237483102272),(1265,1293587518520282169524912848000835800816492565),(1266,1013428127148482695),(1267,134155519885500),(1268,604186074354943536044875022504),(1269,8006589573650897764380),(1270,6510305365),(1271,968375086901174407),(1272,968384434159108228),(1273,101167016362047),(1274,123314344747336099095494722),(1275,140752253886645),(1276,3837386693623106936873),(1277,8670825499738028163204),(1278,4280113054991763529764),(1279,140752253845685),(1280,981897982156210240),(1281,12818325552),(1282,101715093651496),(1283,833251703238492188),(1284,8560262140434176327816),(1285,1053947328648847525),(1286,101715094102056),(1287,47834460618772),(1288,125354526973976),(1289,69822882570179958338142340),(1290,1071984270166769833),(1291,101167217746068),(1292,855785096015585430),(1293,15705039020),(1294,6641553030194527731764),(1295,725163659089313856),(1296,7895931627206777421888),(1297,725165861937872960),(1298,140752253845613),(1299,116010826121366),(1300,522464290582978580),(1301,1053943479821238422),(1302,140752589332637),(1303,574462213456920968485252759688),(1304,140753327849651),(1305,8560158544446727987336),(1306,9445602261634255134873),(1307,65289410570967669760229521),(1308,3394583752918373408805),(1309,65289410679057909309161617),(1310,62126769537041),(1311,65288783381671362859958405),(1312,522463190534496276),(1313,743151116342337574),(1314,900803498021822473),(1315,10779756655022886570788088330953265099869750607876),(1316,2150190453584585897409895756611588),(1317,128655545508014),(1318,2150183033198643116711202311913476),(1319,70124486732194071404748933),(1320,9003056068993060806852),(1321,103908211408944),(1322,1044961022799618212),(1323,1099002568322277523),(1324,8634058124478226407589),(1325,134155586912443),(1326,4949492321115697447244426442874962),(1327,101167217746067),(1328,3837377660034230853670),(1329,4169419053361002782758),(1330,8633932011591884415126),(1331,101167217746053),(1332,4280059003001081602077),(1333,436895898602479645),(1334,743157713747722260),(1335,3726683695789549985833),(1336,8412616123095850721344),(1337,62128917282889),(1338,62126769553449),(1339,10133643272),(1340,62128917299217),(1341,454914145604223049),(1342,810733700538114069),(1343,14026547292),(1344,4280059002999135305748),(1345,126457260343401),(1346,1099002568590942386),(1347,8412616116498780954676),(1348,10133643284),(1349,35737685065757),(1350,1098981675520925860),(1351,4169401049959085973512),(1352,4169401049959085973529),(1353,727944410248868925175312482310),(1354,15973728319),(1355,1053948428361834670),(1356,4169419070955336572998),(1357,4169419059958408093734),(1358,702623120225411093),(1359,9002839869819446468756),(1360,382835108740366361),(1361,71333560125763489279221905),(1362,6641530481409864146996),(1363,900799097895395409),(1364,1044961022799356068),(1365,887272903971323924),(1366,4280081520999218651204),(1367,53332622876701),(1368,463926291520200745),(1369,14966071388),(1370,17248903264),(1371,9999425558),(1372,29138735923205),(1373,62870525954606529082695816),(1374,29138736037907),(1375,104465953898547),(1376,1040437078246555688),(1377,4543769842966944693432111093366920),(1378,436896998315434013),(1379,671100122327326802),(1380,15973728443),(1381,68009493773195773224362132),(1382,680108420758126662),(1383,35738154770449),(1384,1099007516057419927),(1385,127008962560169),(1386,3837251556495415623705),(1387,4353927054535982473286),(1388,633855828627375797971819339817),(1389,1867893),(1390,71637267518359673010102420),(1391,157908300264026684373581145366796356141092),(1392,262466865186185465618499870747),(1393,1044962122512515238),(1394,131407143190700),(1395,8523409192380991725769),(1396,118761685827731),(1397,15101255873),(1398,77379665161529161589956756),(1399,1053948428361777309),(1400,454910297112084500),(1401,68916151280401209981665300),(1402,633896030687146750061927792800),(1403,109413756452999),(1404,77380255493388662373580972),(1405,569517707998579925212902785177),(1406,604180027954741832651149353093),(1407,9445746394416463552672),(1408,564555063856052548669203185684),(1409,65289410679057909577621637),(1410,1071983720075149383),(1411,1040455769877504071),(1412,287234733948715494193385209865),(1413,6087948021261535060036),(1414,7969822190145161576581),(1415,4169432575156343152648),(1416,8486403092793753395252),(1417,9445602261634389500064),(1418,62126769537065),(1419,4503227309701703632106578493849638),(1420,106115221569702),(1421,1040453573069488295),(1422,126457259827241),(1423,463918595878494230),(1424,1044962122310688903),(1425,51682885672982),(1426,1071983720276738214),(1427,71939683467732264783511718),(1428,73753035317191151377784965),(1429,67103500542408130997485714),(1430,1022420481855627428),(1431,1022418282630906004),(1432,140750240489647),(1433,32988906012692),(1434,1013428677844189334),(1435,73752924623199418436657316),(1436,3837283095438514528273),(1437,508966136420106257),(1438,15301681193),(1439,1040432680938946695),(1440,8449437547608159715461),(1441,17181425775),(1442,131403989008559),(1443,140749837844655),(1444,101167217893526),(1445,4353927054535982620710),(1446,1013428677844287638),(1447,101166211055679),(1448,14899724399),(1449,14899077183),(1450,79169199677481),(1451,1053943480022565014),(1452,12684107838),(1453,463926292795432998),(1454,684626311486185496),(1455,12953493654),(1456,1153050160152379573),(1457,207993875794555023565875363844),(1458,128655814009006),(1459,982960057972650308992139182084),(1460,73753035317191152250495140),(1461,864770297587703849),(1462,17181687871),(1463,13422633001),(1464,125355601207437),(1465,14942340133497879494722),(1466,62126769553425),(1467,4280099517803394138117),(1468,125356406022196),(1469,15302459497),(1470,15301681236),(1471,15435898981),(1472,7785354754355667026052),(1473,15302295669),(1474,756688860172288040),(1475,810732055700734004),(1476,129208187412649),(1477,4169432557562009690129),(1478,454896551270432809),(1479,9002857885867424759941),(1480,14315051745353585434628),(1481,262468981064678267941168398340),(1482,3726656680789190877209),(1483,4169432588350818648072),(1484,46731190542344),(1485,62128917225549),(1486,130307430523045),(1487,544759510679549847462585974924),(1488,247610980104290664207699984388),(1489,62129588469808),(1490,123314603042287727034376258),(1491,17181688001),(1492,17180778591),(1493,8523395679382683590806),(1494,15973753054),(1495,4169459613798752714829),(1496,15944596389893),(1497,1013431425078657052),(1498,4280081520999218257945),(1499,12819341377),(1500,140751247286460),(1501,869298094524989600),(1502,981897982155882520),(1503,522470889196527684),(1504,140744803983421),(1505,981902380337037398),(1506,5704458259),(1507,62129588469840),(1508,1098984424568430756),(1509,130307430523052),(1510,1076422440328495152),(1511,495453140528414790),(1512,9002857884217955745829),(1513,144296507045528899218114112860379381407750),(1514,864795044451188764),(1515,35667370430758769427931209),(1516,8818052631172441571373),(1517,32038784983802034472189980),(1518,4353900032388126400519),(1519,3837377657284981891077),(1520,35737349496861),(1521,1153055660931915964),(1522,972895731106570441),(1523,35667370430758769629257801),(1524,129757137608861),(1525,515045322516465967765447049350),(1526,14899749054),(1527,4746623650774252489188737853563013),(1528,4362461201),(1529,1787975785739788313),(1530,1044961022799421613),(1531,6510215247),(1532,123314603042287727034359874),(1533,15973728449),(1534,495453140528439366),(1535,1324083581899038729),(1536,123709756727450),(1537,134156257861820),(1538,33853944744784538091667505),(1539,35062833733974056664997893),(1540,54429382639636),(1541,1639371844329504817),(1542,2271892346101135253292025345753104),(1543,25390246441303524251942918),(1544,522476387627212868),(1545,4353900032388327940143),(1546,1098981675319328805),(1547,1098984424568430740),(1548,1098981675319459988),(1549,12953493541),(1550,46731995848709),(1551,52231164887063),(1552,1008928926910218396),(1553,4280131071041889673252),(1554,4353854987594685947923),(1555,2353021987840693798823959604543492),(1556,35667149065323536305479750),(1557,4353900032388127006799),(1558,130856783241367),(1559,12953493652),(1560,1153027620096901296),(1561,972895731106521223),(1562,8560118005452407775367),(1563,4280131071041889673284),(1564,12953493668),(1565,6510313551),(1566,98966516703367),(1567,4280113054993441464356),(1568,906206264896267624863181963310),(1569,17614157431096058850378155918396276740),(1570,14831853662),(1571,122059683848382),(1572,33853944681723146380099628),(1573,17247895616),(1574,140753260781783),(1575,999917328870326343),(1576,35062686146509022329151556),(1577,70126220933327874010955926),(1578,119860593524848),(1579,8560329682881567031432),(1580,8523395679932774949014),(1581,70126110225834137407783044),(1582,8560262142083443769477),(1583,70126110225837986101665990),(1584,8634089656273023344775),(1585,131407076245695),(1586,140752925212878),(1587,7969916788280344584325),(1588,999917878962102407),(1589,15435898953),(1590,66498484090639526938181777),(1591,7895909072374262341653),(1592,9002857884217016221843),(1593,468427692862677060),(1594,35667149065325183559516207),(1595,7785381955),(1596,12027664488512367419431),(1597,7933050321730756821124),(1598,6604483882421530148946),(1599,8560118005452541853745),(1600,14026547294),(1601,140753462182060),(1602,855785096216961193),(1603,120411020517574),(1604,10773389459995748507652),(1605,454914145603756037),(1606,119861130453143),(1607,53332622778385),(1608,77379554490087314904653984),(1609,60754721230774898969837608),(1610,65289410679069454651039877),(1611,1153055657643319461),(1612,99517144965253),(1613,3837377677628094857224),(1614,1013428677843796115),(1615,999917878962176153),(1616,125355600715816),(1617,131404995559591),(1618,15973490878),(1619,62128917299273),(1620,7969961822626411495574),(1621,7969961822626411495577),(1622,4169450606599229276177),(1623,7785431306752970793092),(1624,6510313559),(1625,62128917282833),(1626,9003065051450283573396),(1627,122602056753181),(1628,35063018201414797586178116),(1629,999919528229519510),(1630,83019436843093),(1631,62870636653085369849487496),(1632,106115221569686),(1633,869298643205947420),(1634,92366023761960),(1635,6198813158030546354216),(1636,6510272592),(1637,6678478045741919027240),(1638,463922444504834070),(1639,9002520071909268791313),(1640,7121199905710507622416),(1641,8486358059002610696360),(1642,57430765635247113562521640),(1643,4280059003001081602073),(1644,77380255335743431747502253),(1645,10810269458237556883522),(1646,4169459613797343305745),(1647,454914145604149268),(1648,4280153591239049781284),(1649,10773348927599706152964),(1650,65289927187903518518485139),(1651,46731190542358),(1652,29139004497942),(1653,436895897662758932),(1654,436895897662758937),(1655,9445831972705994793134),(1656,5839020054),(1657,134156258123996),(1658,61576208130069),(1659,1040432680939102358),(1660,544759511306622050728527675525),(1661,73751264213560905472090245),(1662,51682885672985),(1663,382841706011574301),(1664,328801260268757000),(1665,8560068465856640852101),(1666,1153051261744455837),(1667,65289410679062857581273238),(1668,65289410679062857111486612),(1669,68009493773195773224362134),(1670,1031425481885646996),(1671,8449478083853298245780),(1672,123709488152729),(1673,73752924623204365970473093),(1674,65289410679057909309161607),(1675,16040902799),(1676,62128917241929),(1677,14647165178680061501444),(1678,134155519623325),(1679,134155519565981),(1680,1099002018901958813),(1681,1099004217925411004),(1682,972895731106570390),(1683,55616823422429918951276689),(1684,35738288988177),(1685,1044962120431952038),(1686,999917878962176135),(1687,7969961829224420794503),(1688,40133852315665),(1689,12027736547755672788998),(1690,8523413684433733386406),(1691,8560329707622726180999),(1692,8302034753247350628505),(1693,292763116058746901),(1694,4381478367606713826228097866858628),(1695,69218973103238798703640712),(1696,7969714099905612546069),(1697,22541666254865),(1698,9003056070092773687460),(1699,723424706477518566485827923446411717051039300071844790276),(1700,109957673000977),(1701,14831853648),(1702,1071983720276877513),(1703,65289669010057028514816133),(1704,999919528296767623),(1705,4169459613797343305769),(1706,1103508913641431190),(1707,9445746396616225054880),(1708,70124486754715918436475046),(1709,130305551278212),(1710,67405584369311056089612424),(1711,1099008066551513245),(1712,828760198037905456),(1713,120411020517526),(1714,999919528296767638),(1715,8781659105263407972415),(1716,31434469625427112065409032),(1717,4340906129222799348160511339593879),(1718,828761849185280148),(1719,806208109000695828),(1720,12818325564),(1721,101166211055763),(1722,134156257820765),(1723,1031430430090764457),(1724,3579091739247060246597),(1725,106115221471382),(1726,531478088182808646),(1727,574474002033391393989526339718),(1728,1013428127752831126),(1729,8560329705973458739335),(1730,1013431976714698912),(1731,1067415241073754160),(1732,70124486732196270763475077),(1733,127008962322503),(1734,508963937866604583),(1735,554661821920362761248994148500),(1736,127006546477225),(1737,140752253198397),(1738,2292184663457042605729569818902594),(1739,77380292350827667714711700),(1740,9445723861022143651988),(1741,67103352950436192794558599),(1742,999917878961578119),(1743,65289410611503914898604180),(1744,8670784959095850025094),(1745,2150165702038314504837535380291612),(1746,1949889),(1747,1581167),(1748,7120974694389434302502),(1749,8560262138234817019975),(1750,7969961819876021706900),(1751,531474789647925273),(1752,252563344724350999821138575364),(1753,454907547729051716),(1754,1153055660395167917),(1755,1153055659791057069),(1756,5838675976),(1757,6510329933),(1758,12876304794493026664514),(1759,262463237744553761983627837444),(1760,35667149065323534828748807),(1761,668516033848837616197232099334),(1762,531476438915366919),(1763,8412679160296561352741),(1764,901254202360092743365554438185),(1765,66498963705999737574629509),(1766,178283314408939000453610389508),(1767,19275834343267866352692088810019897350),(1768,65288783422203759506407569),(1769,32038674249289998237229062),(1770,4169459613798484222000),(1771,990387699020068878827578146866),(1772,1008926177124515936),(1773,262470492037476332790507159556),(1774,106115020029976),(1775,77378373754336014173970577),(1776,122060287959187),(1777,85765463941141),(1778,8744747577974843482260),(1779,99517547618454),(1780,968389931314954393),(1781,8707908163811694452869),(1782,2028486098790218399601680219283477),(1783,5838675988),(1784,864795044384989340),(1785,14647012045846229434372),(1786,1098981675319500964),(1787,64987179116064012466552977),(1788,19275956114487443285660343825151983622),(1789,119687567288493311217205314),(1790,1031423832416788613),(1791,130857588998316),(1792,17614096571487847391846150224063021060),(1793,414377899526103069),(1794,2150158273491163044391430826016772),(1795,140753260478557),(1796,104465954152614),(1797,73753145812984920309907590),(1798,2150187984958800258232302042628102),(1799,968375086901149849),(1800,140753260478645),(1801,7969822190145161552008),(1802,129202885156996),(1803,1103503968926482582),(1804,53332018855965),(1805,382835107062530056),(1806,17181794497),(1807,391859901389250585),(1808,1925313),(1809,1925237),(1810,55616491367525793297137797),(1811,1058445428503257222),(1812,8671014667416663040166),(1813,7969961814928219381896),(1814,99516809420948),(1815,130856782405680),(1816,534850246823776878918754173062),(1818,47833655091225),(1820,7342313103625336520777),(1821,15772401727),(1822,8191327264456402321558),(1823,129207514964016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2058830,get4 s2058830 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2058830 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38ce15582b10cb5 0xcc44f78da104fd 0xcc41b9815f06f6 0x38a4022891d06f6) (w 0x5740b688b09b43 0x9d41988373028a 0x24747148da100d6 0xeac6fa4045808a)) (q (w 0x388449982f3080a 0xeb41d987f084eb 0x38a63a0836e9b43 0x292271bc0a30969) (w 0x207a720c32b065a 0x1cb448e4e438f46 0x11645078673024a 0x1ba437284d112e6))) (q (q (w 0x16d471b472d886a 0x391621d89f89c6f 0x280a723c20504b9 0x57430f4e4985e6) (w 0x21a725c4db09ae 0xaac20247a78f4e 0x3884022831e9c9b 0x1e2a022c29d0532)) (q (w 0x188437383751c96 0xc7c13b88eb07c2 0x38840228299053a 0x5a409289729c97) (w 0xdd41988145123a 0x9dc47583e106de 0x11414c829d063e 0x11672588b11c42)))) (q (q (q (w 0x23ae10787d30fd5 0x1e1a55ac0451569 0x3502725c6e707c2 0x15ac5918587028a) (w 0x38443b3891c9a83 0x392c17983fd0756 0x262455a8e211266 0x5741ba4045808a)) (q (w 0x2ad6041825c8ecf 0x92a708ca4904ad 0x34ba02dc05b04ce 0x97c339426780ce) (w 0x11437486e504d2 0x19e03384829a5f 0x392e134825f0ce9 0x16dc4bf8e1f1161))) (q (q (w 0x134421a84530b62 0x11844b2445392e6 0x387e2d985b712fe 0xa7414c824d063d) (w 0x1d5c6974e4f9c42 0x2644697ce4f120a 0x157c13484b49c9f 0x388414c8323063e)) (q (w 0x192422d829d00b6 0x114117829f132e 0x1184688897e9ca3 0x116c70f8e5112ca) (w 0x1141178e4f0c92 0x38a70fc29f132e 0x387c17985bd1406 0x1cb2729ce211266))))) (q (q (q (q (w 0x1b9412f8e4b089e 0xa7414c831f008a 0x25fc70f88b11c42 0xc7a396ce530b62) (w 0x388414e829904d2 0x1cb63968e1f808a 0x114c02184dd1239 0xc7c2af84b108b2)) (q (w 0x192422d8e1f0646 0xa64729872d1322 0x11402d822f09a2 0x262414f8997053a) (w 0xdb459a43239c42 0x19c230897f01c6 0x135c728864912ca 0xa7c4cb8045045e))) (q (q (w 0xc8e72783231312 0x8d669782351321 0x264435282f30b01 0x14cc14f89971a5e) (w 0x1606382872a88a7 0x1cb64a786db0fe6 0x114c39685df0c59 0x10d422084b10a66)) (q (w 0x16c71983ad046a 0x191c4b9874d053a 0x116c3ae8b4b0a26 0x24cc19186a50c92) (w 0xa7c4cb89911c42 0x10146978045045e 0x16e710893305e6 0x259421d82350809)))) (q (q (q (w 0x24cc4b982f300b6 0x9a469789911c42 0x8bc1798a61120a 0x34bc4c886a5008a) (w 0x9d202dc29f132e 0x97c02d891d0eb2 0xa7414c831f008a 0x17ec46740459c42)) (q (w 0x8d6169872a80b7 0x1d041b887810b51 0x1e843f1425f8e7e 0xa7609288e084eb) (w 0xa7e37786ed0e55 0x161a191c62f0ee5 0x18424144538ad2 0x34be11788228c5f))) (q (q (w 0x322632e8c890cb1 0x387e10182ff04b9 0x1972725c68304b5 0x1922727c2090886) (w 0x18b2728c23308d2 0x10e629e843918a2 0x2e92729c083092d 0xc2c1fe4e558fe2)) (q (w 0x39660a689a89caf 0x1e441f084031265 0x38e4bf8c4d01c6 0x38a72dc8b11cb2) (w 0x3872071ce5b0ebe 0x396e4998e1d8f22 0x24140718e5d8616 0x180471f40e3933a)))))) (q (q (q (q (q (w 0x241472e80e31cb6 0x38e4c48973133a 0x8d271dc6011c75 0x25cc1d98a630bbe) (w 0x1d5c3ac8991123a 0x14e41d583910ef6 0x18ac2028dbb0bba 0x253c37286db0c52)) (q (w 0x38e4ce80e3120a 0x1b9c0718ca51265 0x53c3d140e387c2 0x388449942358292) (w 0x38e07184031c43 0x2fec4994e3f9c76 0x38c3008e3f0806 0xc2c71040e38dce))) (q (q (w 0x38e4ce890501c6 0x1d7c4588e5912e5 0x25fc3c68c4c9c7f 0x38fe4c48e3f189b) (w 0x1c7272cc30707f9 0x247272dc7230552 0xecc3bd8e5d8eb2 0x1b9418384050756)) (q (w 0x1cac4f689729cbf 0xf941f18e5f1cc3 0x18ac6dd85dd0a72 0x1b9c65289330c52) (w 0x38fc4ce894f0db6 0xeb472e4e5f87c2 0x14e41d5872b0ef6 0xc1c17e85dd0bbe)))) (q (q (q (w 0x18a43158dbb07fe 0x253c37286db0806 0x25cc72f8e3f133a 0x1b9c5d64e3f9c42) (w 0x397e19583a09cbb 0x262471f86011cb9 0xcc44f78e0a9cc7 0x233a705c75906f6)) (q (w 0x1d241ed8569176a 0x1ba43ac83311c16 0x25fc3a688b101c6 0x18b2071ce3f0c12) (w 0xbf43954bb58bca 0x182c705c3b3075a 0x172c1f083ff0806 0x38c48e81250f16))) (q (q (w 0x18044a786db0dce 0x22c45cd874d1c7e 0x25cc7318e21133a 0x18f42af85bc81c7) (w 0x138c39248b18c7e 0x2fee3738bfa9c43 0x34163c985fb1a09 0x127e253849f0ce9)) (q (w 0x1d643c683231759 0x912191c6e50dce 0xdf41988e5d15a2 0x1b943ac877301c6) (w 0x15ac2c3810f0f1a 0x1dcc2ee89730e9a 0x163437287590f1a 0x1de2122c9890646))))) (q (q (q (q (w 0x1b941d583b500b6 0x24cc3c6827107fe 0x38744c48245123a 0x16e4c48c4d1312) (w 0x91631585451121 0x359a138c43b1279 0x163426d84d70dce 0x2672191c05b0c42)) (q (w 0x2414253c4030616 0x25ca4c4c3231266 0x297c568c8cf155e 0x1d6470a87491702) (w 0x16c30486e91932 0x262419880e30706 0xbf41d68e609313 0xffc6dd8539054e))) (q (q (w 0x1b6c4ce8cc90806 0x24741918609129e 0xc8e499805b1312 0x135c191861f17f5) (w 0x16c2c6862109b6 0x18ac29c89f48647 0x16c4a786db0c52 0xb4c16c868689b7)) (q (w 0xdf46b889a49313 0xc8c4bf80e302ba 0x95c1948110989b 0x329c4b241118692) (w 0x43c04d818d0b6a 0xce411f834b1012 0xe0c1b883750652 0x388c02d8b15120a)))) (q (q (q (w 0xc8c4bf80e302ba 0x26741f08c4d123a 0xffc4994c4d9266 0x12742d54c4d989a) (w 0xe422a449d8b6a 0x326607184d1030e 0x259464c81e70489 0x264433c8673093a)) (q (w 0xd2408781ff040e 0x38c37486e50696 0x3134191897f00b6 0xdc448e83290e82) (w 0x5746f48381025e 0xc8c4bf80e31c46 0x267224ec905189a 0x326602d862b0a92))) (q (q (w 0x2b426b3caaf119d 0x22440f38417079a 0xe1c02d80451932 0x16d4684441781c6) (w 0x22440f38d2695a3 0x18ac56889650a8a 0x38c1c5805b1933 0x116c3244d09821e)) (q (w 0x16d436885ab1322 0x105c6264d2781c6 0x105c1f78c4c882f 0x38c0ee8d66882f) (w 0xfbc24e4d6780b6 0xca4660449d989a 0x179c66f89649c2b 0x233c4b98d271322))))))) (q (q (q (q (q (q (w 0x10c09b82830cf2 0x1d044fd89970136 0x37a4117823f0482 0x1ba4372837506e2) (w 0x38c1c5805b008a 0xd3c0ff8c9907de 0xe2c3a7805b1a12 0x38c1c58e1501c6)) (q (w 0x105c48e832312fe 0x38c0ae8c4d093a 0x285a1a7c32312fe 0x2abc46784178272) (w 0x16c071837d12e6 0x3024537449d923a 0x1cb2626c2070876 0x191c46b86851856))) (q (q (w 0x116c4cb82070eba 0x1d5c2d589df1322 0x17742ef877b0e7e 0x1b942da86291b76) (w 0xeac191897f01c6 0xd3c4b983ad0766 0x3122396c49d00b6 0x8bc12b8a9b05ea)) (q (w 0x278c2f2845b0d3e 0x265c39a8c090b0a 0x10ec7228a6f0cbe 0x1ba436d86e7040e) (w 0x1ba602d874f129e 0x18944f1c5431339 0x1b943ab877b0bba 0x2642372c05b0756)))) (q (q (q (w 0xeb41d986e50dd2 0x241424e834f12e6 0x259439689048dcb 0x25fc071815d0dca) (w 0x29b2372c9330646 0x8fc4f782790652 0x23c3a780450706 0x4c440486e981c6)) (q (w 0x1cb6071810f026e 0xed4467832312fe 0x14ec39549919266 0x76c2ef889117e2) (w 0x624314862b1b76 0x253c36d85b5014e 0x27ea29dc05b01c6 0x38c1c18375047e))) (q (q (w 0x1e04703862893df 0x33dc1b98483004e 0x1b9c40485790672 0x38c1c1805b09ae) (w 0x136c4ce44d793de 0x135c02486e90012 0x76c12244d7929e 0x61a122c05b01c6)) (q (w 0x38c1c184d70136 0x264429d8965048a 0xecc1d5832312fe 0x25cc1da88cf075a) (w 0x1b94499849d069e 0xc8c4bf80e302ba 0x12763ad8c16848b 0x1141c08d671775))))) (q (q (q (q (w 0x9141a783ab01c6 0x9161588724808b 0x341a022c04512e5 0x10ec4e7434f8b6a) (w 0x129c71d804489af 0x29aa253c9051266 0x1e2a26dccff0e72 0x14ee02286010dce)) (q (w 0x129c372c60117f5 0xe2420b44a7808a 0x352a20bc4a701c6 0x2fc44881c90a8a) (w 0xa640c3809b0142 0x2fe02d80e309a2 0xf84201830f1339 0x38c0ed88910a76))) (q (q (w 0xf8445a89fa8533 0x2fc04d83ab07fe 0x2b444b28299030e 0x25fc07183830e5a) (w 0x105c48e84a70646 0x11dc25740bf9266 0x10d46fc89650b6a 0x389c2c58049011e)) (q (w 0x38c4a786db021e 0x16c3a6832312fe 0x2b444f189648533 0xe2431685330532) (w 0x129c191897f01c6 0x16c05f88cf0bce 0xa6426d891c8533 0x16c49980bf119e)))) (q (q (q (w 0x16c372804480b7 0x25fc071815d12e6 0x1b144ce40458646 0x267202dc045120a) (w 0x1a845c489970d56 0x1e6a022c05b008a 0x144c391405b8256 0x38e02b825a817f)) (q (w 0x1c8a14cc46d00a2 0x1f02191c5170a16 0x1d7c591858f00aa 0x97220bc0050ad6) (w 0x2fa104c0210412 0x1e8c40f82991a66 0x1d7c591858f00aa 0xeac4f340bf8ad6))) (q (q (w 0x13463c68788894f 0xb4c1c882ab0fdd 0x101412d825d0f42 0x14ee0b3814f0806) (w 0x151612b8e4d0425 0x139444b8ba10b09 0x151434189c90e3e 0x11a43d087a30fae)) (q (w 0x14ec4d485950646 0x48c2b5875f0e9a 0x1b6e1858ba3022a 0x8d43d184690b29) (w 0x96c02689508dcb 0xff2373c23308d2 0x1ba619783990726 0x11042c288970cb1)))))) (q (q (q (q (q (w 0x165428885cd104a 0x1d7c3a6853b1352 0x1b8c08a81230ad6 0x1e843cd86e90e76) (w 0x15ac3af874d0dca 0x191c37381150246 0x1cb61c88bda8dcf 0x387c1188403080a)) (q (w 0x109c4a688490c92 0x1742373c11f0dce 0x31442c245d1873a 0x1fa439d47c18882) (w 0x1c1a3f4c6e30522 0x93c5a586490a26 0x215c4318c0b11ae 0x1d7c37288099826))) (q (q (w 0x22462e3873a8dcb 0x209452384671851 0x15ac006879b0fd2 0x1fec41f85ec919f) (w 0x247626085ec920b 0x1b92499c7b10111 0x1f04373830b12aa 0xcf42b5874d0c8e)) (q (w 0x1b966f781150246 0x1e8c2ca807101c5 0xef41fd40e3846a 0x144414c46e785a6) (w 0x253e2b589a90b2a 0x1f7411c828d0a75 0x59c0a7825b0f32 0x1d7c071881f129e)))) (q (q (q (w 0x14ee08a81230ad6 0x36e24a7c6e10fd1 0x170c621496580e2 0x29ec23185671822) (w 0x48c2b588e30876 0xf6c60a48e38a22 0x15c46882590eb2 0x14ec6d8830b00e2)) (q (w 0x5342ca851111c6 0x43c2b5875f0e9a 0x47c67e81150246 0x1cb229dcdef0dca) (w 0x96c201840505a6 0x2554424830b1c3e 0x47c19e853b129a 0x177c412453b9bde))) (q (q (w 0x163c6dd86290a12 0x1b962b5875f0c56 0x37ec4fa85670c59 0x344a786e50c0e) (w 0x1d340a782350f36 0x347a396c56b0ebe 0x22dc47e88498eb2 0x25ce29d8def023e)) (q (w 0x27d426484410b09 0x14430386030f46 0x1cb40b689a90b2a 0x14ec479890312e6) (w 0x1d346f78123022a 0x14ee19e856b0ebe 0x48c28888e31b61 0xf3c5ea472d822a))))) (q (q (q (q (w 0x1ccc2e8832e91c7 0x25ce5af88ba8ba3 0x8e21ccc399065d 0x25fe12c825d0596) (w 0x30bc61c8041027d 0x265e0318b189323 0x172c467814902d1 0x394467e833d0ebe)) (q (w 0x15ac32387c11c9e 0x36bc467499d8e9a 0x393c3e0899d022a 0x1d7c3a686471ca2) (w 0x27d2467c33d0ad6 0x161c3038169046a 0x5aa4cec56b0e9a 0x273e11a87a300e2))) (q (q (w 0x205c2ca800708d9 0x13243fc8235139e 0x1d7c49889cf8c1e 0x161c2c484e70b96) (w 0x3424f1c56b0e9a 0x1d7c4f189cf1836 0x10ec2c384e70b96 0x1d342b585890886)) (q (w 0x278e02b8258939f 0x27be0a780710b2a 0x16543ee816712fd 0x15ac4f7872d0f32) (w 0x30624fdc1150246 0x47c087875911c6 0x14ec4e789fb03fe 0x1d343af8cfd119e)))) (q (q (q (w 0x7fc2cb8354919f 0x162432e810f023e 0x1094215892106f2 0x14ec2b5874d119e) (w 0x267443b88fc8857 0x161c2c485dd0886 0x240c479856b0e9a 0x33f429d842b11e2)) (q (w 0x165c0878c2e8b2f 0x10ae215853b11e2 0x7943c985fb15d9 0x84c143832e8a77) (w 0x96c14282388b2f 0x233e4bf8ce30426 0x266a4cec7e512fd 0x138431649cf8e3a))) (q (q (w 0x291e4fa858513f7 0x38c3d18ce313dd 0x84c4f740e38fb2 0xa244a787d5001a) (w 0x24ac3ad8d2093df 0x742536c92d1176 0x31c1f183ff072a 0x1cea537c2f5101e)) (q (w 0xe443408ad1906e 0x101420185450dd2 0x1e846d887d714de 0x2fcc038807d0f76) (w 0x138c7298a6d1b72 0x165408f89ef0992 0x4543a68cf101c6 0x1d7c2b5833d0246)))))))) (q (q (q (q (q (q (q (w 0x170c30485830bba 0x53467e85950a22 0x1d7c2b5842b1bde 0x1f743eb88ce93df) (w 0x29b25c4c7990f42 0x29b649588bb0bf6 0xe44340882b0e75 0x101420185450dd2)) (q (w 0x1eec03e8daf14de 0x161422384bf17e6 0x1e843eb80e3102a 0x1d7c2ca80711b62) (w 0x33c408a81230ad6 0x36e4041833d0e9a 0x10ac4f7860914da 0x16542888def023e))) (q (q (w 0x33f42b5875f029a 0x232429d89828a8b 0x96a24ec3cf093a 0x305a4f7c25919c6) (w 0x43c24e4a6d879a 0x37bc2a28609023e 0x2e8224ec42b19fa 0x29322a2c0250916)) (q (w 0x5ac28880250916 0x940b7416b8b2a 0x26a42e5816a94df 0x15ac2c3858909ce) (w 0x1d345ddc14d02d7 0x10ac48188f30ebe 0xc3c3924bd5893a 0x13a4044890717f7)))) (q (q (q (w 0x1e642a287a909c2 0x23cc6dc80510916 0x2f5408a81230856 0x15ac3af814d0b2a) (w 0x348260ac49d11e2 0x23f460a85850bba 0x10ac47f875b0e9a 0x15ac5ea811f116e)) (q (w 0x291c2644c15893a 0x180c0b680510f46 0x240c479874d182a 0x14445ea81150246) (w 0x5344d4856b0b2a 0x22da523c75f093a 0x2f54087811f14da 0x291c21588ff0eb6))) (q (q (w 0xed41a3442b893a 0xeec1498802893b 0x291e00c88708527 0x1e8a536c4c70bd9) (w 0x246c48584c912ca 0x5b25eac75f1b5e 0x1f04323872d00e2 0x5342ca851117aa)) (q (w 0x4542b5875f0e9a 0xcba396c1251216 0xf5429d47c18f42 0x11b436d891e8a77) (w 0x14446dc808300e2 0x38c40f814d0b2a 0x1d7c2b581151216 0x33f448481250e5a))))) (q (q (q (q (w 0x38e6f7842b024a 0x17ec1ea87570eed 0x29f448b86db8f26 0x24540718cfd0e5a) (w 0x30742158def024a 0x1cb61ea89be81c7 0x182467e4bd58eae 0x82c1a340e381c6)) (q (w 0x4946f7420b8766 0x10ac07188ef182b 0x306e14283ba8857 0x2445b88c7110c9) (w 0x238c01981890392 0x27840ef81390eb2 0xce49589251176 0x226c45488491129))) (q (q (w 0x1ba418588089093 0x1cec07d87a10f46 0xa1437346e98c8e 0xc2412b82390516) (w 0x1ec432a897f010e 0x207c39d87ff0fca 0x36c423680fb102e 0x1b9e02a80050dd2)) (q (w 0xcc273875f0b1e 0x212432785dd028a 0x1ba60098a468067 0x355c3218aff18c2) (w 0x22e42db878d03be 0x21240198915150e 0x13042e085c70bc6 0x2c8c215856b0e9a)))) (q (q (q (w 0x10ec221864f0bba 0x1c346414033808a 0x1e8c2648467115a 0x271c4f38a4b02a2) (w 0x15400287590f1a 0x1142b5875f0b1e 0x291e0028e048fff 0x10ac44d87ff1151)) (q (w 0x110c27385dd1646 0x1d342c385890066 0x93c5a54b718ad6 0xc2c602870711ae) (w 0x161c2738a46980b 0x15ac2c4844300aa 0x271c5ab4a478e9a 0x2d5a614c04506fa))) (q (q (w 0xfea624c04506fa 0x5146144c51901e 0x2dc4630cb230bba 0x31c62b5874d0b0e) (w 0x2a7c124813310dd 0xcc4624837319f6 0x31c43ac898506fa 0x5142158a4708ce)) (q (w 0xcc3af858f1646 0x15ac3a685870b12 0x354c48f4a4796e2 0x3814284851316e3) (w 0x10ac0028a471212 0x1d7c2c7805509ce 0x162401984431646 0xce2b5874d0b0e)))))) (q (q (q (q (q (w 0x1ba2523cddd1135 0x2bfc6ab89530c26 0x28742db87931a72 0x291c4e28915150e) (w 0x1141fb864f0856 0x16242c385dd0066 0x1fa2019c74d0ad6 0x1b8439d80fb001a)) (q (w 0x1422180330dc6 0x1543a685890856 0x2c8c2b5875f0b1e 0x1f3c3ef88ce8067) (w 0x972374c7ed104a 0x1ffc459802f0616 0x21240a885e30a8a 0x15427385dd000a))) (q (q (w 0x2c8c2b5875f0b1e 0x2e823f4c8a91136 0x233a3ffc00502a2 0x1fa42c449538fca) (w 0x1fa62b5874d0b0e 0x226c3f48b5f1139 0x285a3f4cb23028a 0x254a50ec13906fa)) (q (w 0x254e0fc81f70f9e 0x1ffe02a84e70ffd 0x254c39d85c70dd1 0x1184374cb8901f6) (w 0x15ac3ff845d0916 0x1ffe02a84e7000a 0x5144848c291255 0x30a61be837292a7)))) (q (q (q (w 0x31c62e3873b0652 0x31c57083e303ad 0x1cac41c87bf0bda 0x1efe00287ed0992) (w 0x964340899d03ed 0xf8c0cb81d683ef 0x1f7441d87e70bda 0x1efc28a846712fe)) (q (w 0x5142b581f718e2 0x96411782cb00aa 0x247c12e82ff0612 0xbc12e89530616) (w 0x2c8c3a687ff004a 0x1d7c2c784e70bba 0xdf465a47bf8ad6 0x24b44b9875b0272))) (q (q (w 0x376a3f3c0451212 0x16223ffc43d08ba 0x15ac3a685870f7e 0x1efe21580330fd2) (w 0x35ea41cc30d0a99 0x5443ca483b8702 0x9640178ce30f9e 0x254e02a800504b6)) (q (w 0x8bc4a981510a89 0x139c0a280051076 0x1e4c210495380aa 0x254c2c7499d879e) (w 0x1efc591856b0ebe 0x161c2c4842b0fd2 0xce019856b0e9a 0x266c3dfc30b1745))))) (q (q (q (q (w 0x1fa443b89308fd3 0x177401989871236 0xce2b5874d0b0e 0x12b4706867d0da9) (w 0xc2c39285330a12 0xf6c6ba88b30dd6 0x225444e88a30eb2 0x142c6889b0b76)) (q (w 0x163c02a845b0856 0x1884591856b0ebe 0x254e32785e70bbe 0x1caa638ca1d1175) (w 0x301264cc4670462 0xbd44108e0d10c2 0x30162848cc890c3 0x2186002875f10c2))) (q (q (w 0x1b9c41b839702ed 0x1b9e60280051042 0x1543af8c7110c2 0x21861cb873a906f) (w 0x163c273874d106d 0x177c591856b0ebe 0x20de21d84430bce 0x1b9a65ac30b123d)) (q (w 0x20dc4848cb50ebe 0x1d34221843b12a6 0x163c27384350856 0x177c591856b0ebe) (w 0x122c37446e78bce 0x15ac4cf843d08ba 0x392a374c05509ce 0x14242578e0d00d6)))) (q (q (q (w 0xc2c392871f0a66 0x228c6ba88b30dd6 0x225444e875b07b6 0x163444d88ab0b76) (w 0x15422d84e7086a 0x1ba42f385df0c42 0x14591856b0b1e 0x242241bc74d0ebe)) (q (w 0x5143f3495398e2 0xc24185854e8fcf 0x940178cc904ba 0x143f68a4d105a) (w 0x30142a7c5df09ce 0x1b9c37488370fce 0x163c21580050e9a 0x179c591856b0ebe))) (q (q (w 0x1ba61c08cc08dcf 0x1e3c1ea87770e82 0x10ac52389c51172 0x179c59185dd028a) (w 0x287446646e78dce 0x179c37388af1236 0x1d342c385890066 0x2c8a019c42b0ad6)) (q (w 0x31c444e40af815e 0x1f9e124869a8dcf 0x49c2f185eb1bb5 0x84015825c905b) (w 0x24ac630889c906f 0x30a61988c28980b 0xc2c1178c619166 0x84015883704b2))))))) (q (q (q (q (q (q (w 0x31c65918145082e 0x203c12d80dd010d 0x75c1f283e30472 0x142428a845d08ce) (w 0x1ea43ee894f105a 0x6ac3cc87a1001a 0x1d346388127035a 0x163c02a80f5000a)) (q (w 0x31c6591856b0ebe 0x33c637186e10e75 0x3186185814518c1 0x33ee28485130e39) (w 0x1ac24589e11a81 0x1d7c2c7874d0b0a 0xbdc3f54d098ad6 0x8041d9834685ef))) (q (q (w 0x80415383469a3f 0x349e154825c9a43 0x197c49e82b10775 0x7ee0fd825c9a73) (w 0x2e26016843b1711 0x23d41a382b10de5 0xe040c34d41840e 0x2f0449e4d6783d6)) (q (w 0x25fa5e0c58511aa 0x1e9a6eec48b08c2 0x1b9c4844df981ba 0x32643ef897e8dcf) (w 0x2932702c2590fd6 0x262a703c9a1133e 0x1d5c46883c913ce 0x1c8270ac0451326)))) (q (q (q (w 0x1c8617c825b05ae 0x1fac40783e507f9 0x1cec195833f1c3b 0x11843ff810d0b8e) (w 0x81c3cd87a11742 0x139c002856b040a 0x1e9c12e4e1f80aa 0x1f744078bf11bba)) (q (w 0x1e6c3cc87a10fd6 0x370a711c055000a 0x38143de84c10b92 0xb2c407830907f2) (w 0x388c012825904ba 0x387c1a683470656 0x15427380051a3e 0xb243908e148f7b))) (q (q (w 0x1cec37a832b0fd6 0x122408685c70bc6 0x2e8442b84610ffe 0x1e8c3cd87a10a8a) (w 0x15ac10282070402 0x1c8627385dd000a 0x178c12b8c99017d 0x1bcc3f583bb05f2)) (q (w 0x37745d088f51c66 0x1e6442b88010fba 0x162427387a30f36 0x1d7c2c780550b0e) (w 0x1cdc1a38b230ad6 0x2fe3a6834d0656 0x38143fe85e30775 0x97469082cb0f3e))))) (q (q (q (q (w 0xcac05f802504b2 0x1ef4390834d068e 0x161c2c484e7000a 0x1d7c2c780550e9a) (w 0x43205fcb230ad6 0x1c8622e84611042 0x1c7c043854b01b9 0x1d5c4df408784b6)) (q (w 0x1c844108ad08ffb 0x54405f4c9988ba 0x1fa449840bf9646 0x33c419486e91c2b) (w 0x2c8c0a280bf115e 0x15ac3af874d0066 0x1e6c70e40bf8856 0xe8270ec0050f42))) (q (q (w 0x171c2e48e1d07c6 0xd0c100812b0232 0x171c4154e1f868a 0x389e1a4873b075a) (w 0x320a536c4bf14d9 0x11450d4c83808a 0xc0c17c87ea9437 0x38fe27686f49c77)) (q (w 0xbda725ca1b06ed 0x270449842f78602 0x1144578987119a 0x25742fd88c08603) (w 0x262c2fd88d09c9b 0x203c1598e1c9cbb 0x143d0832b0682 0x2ece5d9892a9c3b)))) (q (q (q (w 0x22ac46489c11259 0xe32730c0451306 0xddc1b983ef1a12 0x227451188ba9a13) (w 0x44419483ef1a12 0xcf4215874d0692 0x8bc12e8b23028a 0x1e9c12c4d0984ae)) (q (w 0x1e6c3f582f70596 0x1fdc11c4e63800a 0x25fa3fbc28b072e 0xf943f54e658f4e) (w 0x1e9c12d4e6787c6 0x1fac0eb80c305aa 0x399c1fd83af0352 0x75a734c0050f36))) (q (q (w 0x39ae0d5882d0a2a 0x2d7c1ba83811135 0x122c5c44e6d9436 0x20ec4244b8988c2) (w 0x301448448498dce 0x2424614889c980b 0x39c65b083589cdf 0x247a739c37d0662)) (q (w 0x125a73ac93516be 0x17b41fe84e304aa 0x8041a28e1f1cce 0x1400488430252) (w 0xf9411c4e1f8b06 0xd04407825707fa 0x387c7138e778656 0x118400280090ad6)))))) (q (q (q (q (q (w 0x244218a6d1bda 0xffa70fc129000a 0x8041a28e279cce 0x3d40958e798f36) (w 0x14004884314da 0x247273dc12900aa 0xd04202491d8972 0x39f612b86810e76)) (q (w 0x203c73383ad1cbd 0x171c2e48e7d05fe 0x397e00287a10f36 0xecc1d6880f1c21) (w 0x13bc2768e1d0692 0x29b43d08e5f0bda 0x29b6002891d1b62 0x1d342b58e1f1cf6))) (q (q (w 0x1e843cd81290ebe 0x1e643ee80091086 0x1407a80550256 0x12346c68a9a9c23) (w 0xeb453686f30fd6 0x24f461f897f0766 0x81c60888d513f2 0x1d342b585831c22)) (q (w 0x210c3cd81290ebe 0x1e643ee800910ae 0x1407a80550256 0x399c3b18c5094db) (w 0xd14678873b0ffe 0x10dc6ee82010686 0x1e843cd856b1bda 0x314609587990fba)))) (q (q (q (w 0x384600280f51cf1 0x387e1d983ad1c45 0x13ac7088e1d0692 0x31445d084bf09d2) (w 0x15400280f50256 0x39dc4078e7c98a3 0x387c1a487330656 0x1614628820701a2)) (q (w 0x1d7c3a6856b14da 0x4ac3cc87dd0f42 0x1cce00280f500aa 0x138c24b80811b85) (w 0xe7c2f6828b0736 0x29b642185c71056 0xb5616982d503ad 0xb3e16782cd03ad))) (q (q (w 0x370a628c2d504ae 0x672628cc5107ce 0x25fc0408c510b92 0x29b439d832b0686) (w 0x163c22e84611bda 0x1eec40380090ad6 0x1e643ee879b0f92 0x160c09480050256)) (q (w 0x1e9c061808694db 0x143cc87a904b6 0x1ed405887eb059e 0xc42708c0050f36) (w 0x1c722a5c54b01b6 0x21c12a854b1072 0x19fc708828b0336 0x171c2e4873b0d02))))) (q (q (q (q (w 0x1ed42f686f50162 0x1e643d4879b0fea 0x1402a891d1b62 0x1e9c06180dc810f) (w 0x674167800504b6 0x1e6c3e48a490fd6 0x96a058c00500aa 0x1a040e580c39bf2)) (q (w 0x154002873b0742 0x75c07080c68337 0x1cc41cf868704a2 0x36c43cd87bb0336) (w 0x386145800500aa 0x1cec3d3868104b5 0x3840e6839b01ba 0x1546d887250e0e))) (q (q (w 0x370a070c28b000a 0xe7c1cd8707061a 0x66e145873b0d0e 0x36c0e681cb0741) (w 0x1cc433f871d0622 0x38412782550336 0x138c058c0b10516 0x21c25e84ef09da)) (q (w 0x20d41008343068a 0x1fd43dd886310ae 0x210c48e8db10f36 0x21e07a800500aa) (w 0x145248e6304ad 0x1c8c37882b281c3 0x1a0c0eb80d301ae 0x1412e82570f4e)))) (q (q (q (w 0x35e17b8c5081a7 0x38414283e701a6 0x1eec403832b0682 0x146d883010f36) (w 0xbdc1c881d681a7 0x1a043d3825701aa 0x34c1a4873b03ee 0x1e6c2f685c70b92)) (q (w 0x1448e8db10602 0x38406b82b281a7 0x201c1958341033a 0x143cd87c90f76) (w 0x1a0412b40d78602 0xeec41582a70e76 0x93e06a81d68337 0x7dc34087a704ae))) (q (q (w 0xe5c1c883950e76 0x35c1a4819b04a3 0x34c25e84ef09da 0x210c48e8db1010e) (w 0x3d43cd880110ae 0x21e180800500aa 0x34e12b82d50471 0x4ac0048a6d010d)) (q (w 0x1ccc02a800501ea 0x15ac3af874d0b1e 0x96a043c1291646 0x1d8c3f582cf05aa) (w 0x8041a1873b0b9e 0x37b421b8ddd0ffe 0x1f743cd856b0916 0x3d402a812b0f32))))))))) (q (q (q (q (q (q (q (q (w 0xd1405842b3800a 0x1eec43182010686 0x1546d8879b0fea 0x66a058c0f5000a) (w 0x944002879b1002 0x36c405880d70692 0x12f427084e909d6 0x16141598ba10972)) (q (w 0x1540958009010e 0x1ccc180800501ea 0x15ac3af874d0b1e 0x370a043c1291646) (w 0x2042e4828b0722 0x25fc61f85ed1a72 0x118421d8a7b04e2 0x20043dd856b08ba))) (q (q (w 0x24746d840b1840e 0x4ac094858313f2 0x8e206bc0091086 0xbdc12b8d091836) (w 0x81c400897f0f4e 0x1ccc18080b101ae 0x2442187990fba 0x21c094812b0f36)) (q (w 0x2c8c07a858f00aa 0x1d7c2158005017e 0x34220cdc74d0ad6 0x235c07082b10552) (w 0xc0405880d7040e 0x210c3cc87dd0e66 0x4a4095879b0012 0x3d42c78055010e)))) (q (q (q (w 0x10ac00280bf1646 0x66c3a6856b0ebe 0x96412787a681af 0x1fdc1c8839514c2) (w 0x2c406b832b0692 0x1f743998087040e 0x243cd87991086 0x10ac00281290256)) (q (w 0x163c02a80bf01ea 0x2c8c2b5875f0e9a 0xc2c27180aa810f 0x20dc24b897f0612) (w 0x20b420b80210056 0x2e242c28c711236 0x15ac3a6845d08c2 0xebc1ff40ab800a))) (q (q (w 0x1e6c7348e67101e 0x2f82058c0050f42 0x253c05880d785fe 0x3d40028417001a) (w 0x1d7c3a6858f00aa 0x28da058cb230ad6 0x243c43d85b703d2 0xc2463889151136)) (q (w 0x2c401688370b0a 0x514087842b0156 0x163c02a80bf01ea 0x2c8c2b5875f0e9a) (w 0x20b42c240ab810e 0x2c62b5845d1712 0xc42061c0050185 0x95432980db0e3a))))) (q (q (q (q (w 0x1e9c18686f281b7 0x43406d897f0cbe 0xf9c143839b0e76 0x20ec11780c3059a) (w 0x144c28a84670732 0x20b47358a470a12 0x160c60281ad0bd6 0x1e8c42b87a1028a)) (q (w 0x1f743cd87f5100e 0x344a780b10f32 0x15ac2c78055082e 0x1459180f50ebe) (w 0x72c0d940c38e9a 0x1a0412d87a701ba 0xcbc6d8882b0e76 0xab425c84bd09c2))) (q (q (w 0x84c5d082870556 0x143d087d70f46 0xb6c0eb40db80aa 0x36c45248b4b05b2) (w 0x1e6c3f584c10332 0x1c9473a40dd800a 0x1d8c39d41998a12 0x13242e880dd0337)) (q (w 0x195422086570332 0x1e8c0a280db0406 0x154006894f0f42 0x226a06dc56b000a) (w 0x39bc5af89151ace 0x97412b806b045e 0x1faa06dc14501b6 0x132460985d10336)))) (q (q (q (w 0x1e843cd87a31b62 0x39d206ec00d129e 0x37428485130e3a 0x338c32a84410cae) (w 0x1e843eb856b054a 0x7dc39d4199800a 0xcbc17b87a71056 0x253c3d0879b0f46)) (q (w 0x1c720cdc005001a 0x1e9c18889ef0d06 0x1e843eb879b0fea 0x3540fb41ad800a) (w 0xe4c1cb81d70e76 0x65c0d681b30722 0x36c40cd82870516 0x12f427084e909d6))) (q (q (w 0x3560028ba10972 0x143cd8e3b1ce9 0x25fc18687a6832f 0x1e643ee8e750337) (w 0x191c06e41ad800a 0x65c14381ad08ce 0x36c0cc80d50882 0x253c05880c30b0a)) (q (w 0x43c0028417001a 0x163c02a80f5028a 0x2c8c2b5875f0e9a 0x13243f28238801b) (w 0x2122058c45d08c2 0x840158259045e 0x2fc215800d024e 0x2ac0438b23028a)))))) (q (q (q (q (q (w 0x16242738ba0801b 0xe5c41540878b0e 0x2d943fe40ab8b8e 0x1dc433c40bf808a) (w 0x122466440c38eae 0x36e2b5858f01ab 0x162400487e913e9 0x143a680db0b0a)) (q (w 0x163c22e8b2300aa 0x326206dc56b0ebe 0x1ffc058832d0516 0x1ba2058c4370ad6) (w 0x22bc67889310652 0x142b580b101bb 0x1892058c055028a 0x122412d80b10bbe))) (q (q (w 0x1d7c2c7874d0916 0x2c606d856b1646 0x23344988bd5131d 0x177400489f5032f) (w 0x36c05885850b12 0x15453580050e9a 0x1d7c2c7845d1646 0x266c4fa40b18ad6)) (q (w 0x1d3406a85890012 0x117402a80050ad6 0x36e6bc858481ab 0x15ac3a6830b01aa) (w 0x3264430834a81ab 0x15ac39087ff065a 0x27d400485890333 0x11742b585df0bca)))) (q (q (q (w 0x35406e80db035b 0x514002874d0162 0x2c8c3af858f00aa 0x7e46eb40b18ad6) (w 0xd2c4058811075a 0xc19689a1088e 0x163c3a687bd0a9e 0x177c591856b0ebe)) (q (w 0x2c43f485830bca 0x2e842a28e4681ab 0x1cec703810c81b7 0x20141dd839719e2) (w 0xd3440a88130402 0xc19684470696 0x24c41f7837681bb 0xcac11782cb1c0a))) (q (q (w 0x34841a682590652 0x2e842a280db040a 0x1d342c180d501ba 0x1545358145000a) (w 0x2c8c2b5875f0b1e 0x3562f285df0162 0x3d4095879b0dc9 0x1d7c2c78055000a)) (q (w 0x37659180db8ad6 0x33c46d883431cf9 0x1d3406e86e30986 0x1d7c2c78055000a) (w 0x4ac59180f50ad6 0xc2c4cd80da81bb 0x16240588b2301ba 0x3763a6856b01aa))))) (q (q (q (q (w 0xcac1a1819d01a5 0xe7c1cd81d681a7 0x34c0d9c73b1056 0x1e643ee879b0f92) (w 0x1454086800501ea 0x15407a87a11342 0x34e002875f0b1e 0xcac1a182f71cc9)) (q (w 0x143cc87dd0f36 0x3d43d0810d0366 0x268428a80d3000a 0x2406e819713ea) (w 0x177c06a85890256 0x29ac002874d0bba 0x15ac3af858f00aa 0x101a069c0b11646))) (q (q (w 0x138431240d58702 0x3d409580dd9742 0x1d3406985870b0a 0x1d7c2c78055000a) (w 0x340588b230ad6 0x318448f40b18856 0x97412c830b045e 0x2c8c20b80210056)) (q (w 0xcc00685e70856 0xa3c73640d38162 0x8bc37389c5122e 0x514010802b04b2) (w 0xcc2158b23082e 0x179c2ee80d30162 0x2e2406e40d3801a 0x15401680f5000a)))) (q (q (q (w 0x1d3459185850b1e 0x34215856b0ebe 0x2c606980b10066 0x3502069c9731171) (w 0x215c5308d331b1a 0x3843f78e63103e 0xcb419587a30f42 0x1794221843b0562)) (q (w 0x162447a834d068e 0x81c06880050b0e 0x66c39140dd8e9a 0x144c22e82b10de6) (w 0x23544fc893d0a12 0x215c2f2858313ea 0x143cc87dd0012 0x15406e812b0232))) (q (q (w 0x15ac3af858f1646 0x386103874d01a2 0x65e12e880912fd 0xa8c1588a1b0221) (w 0x34cc06c88d71b92 0x5140cb87a70c4e 0x1f7442b881f040e 0x2400280550f32)) (q (w 0x3740958119000a 0x1d7c2c78b2300aa 0x3842c2844114f6 0x1d342b5842b001a) (w 0x7ec46b40d98162 0x18942a48d330f4e 0x81c0708a7b01b2 0x215c40f81190256))))))) (q (q (q (q (q (q (w 0x3405880dd0012 0x163c02a842b000a 0x366591856b0ebe 0xb2c02a85191815) (w 0x34c5f486e681bb 0x191c37580dd0616 0x8247278c0704b2 0x179c20b80210056)) (q (w 0x10ac3a685dd0bca 0x36401980b1001a 0x1d7c2c78b23028a 0xe1c1aa40dd8ad6) (w 0x110c557841681c3 0x10ac3a680dd0b0a 0x36401980b1001a 0x12742f6400d8ad6))) (q (q (w 0x1fec3d1883f040a 0x183c0a881530992 0x1be44174033931e 0x2c602287570ee6) (w 0x2c406cc78d1315 0x1774300803301bb 0xcac4074033800a 0xf841da8cff07f6)) (q (w 0x1fec41f87890bda 0x260c4c7878d1042 0x66206ec5dd01ba 0x144406e419788c6) (w 0x143af80330b2a 0x161c27385cb0c02 0x18243a6856b0b12 0x37605889928067)))) (q (q (q (w 0x17ec466419981b2 0x118c3ff419b930e 0x397405841b3886e 0x4a430080d91326) (w 0x54c00441cb8c12 0x10dc0d984c90b2a 0x183c30681190ad6 0x340e5803283af)) (q (w 0x210448e40338856 0x1fcc1da88550c0e 0x347c1a38c3f0de6 0x15ac2c388f50b96) (w 0x1444f141cb840e 0x240fbc1530b2a 0x15ac307860d0992 0x3645e081f98882))) (q (q (w 0x81c06880050ad6 0x7ee3af874d0c12 0x10ac002800d0396 0x372019c0330e9a) (w 0x18042b585870bba 0x270446840dd9896 0x114459898b126a 0x37606e86090252)) (q (w 0xcb46a0879b10a1 0x16241a68c3f0886 0x7dc0fd82070b0e 0x3401980dd040e) (w 0x15ac21580050ebe 0x2a2c48240338e9a 0x139c47287250c46 0x161c2c485cb1a3e))))) (q (q (q (q (w 0xc2c19187bf0e9a 0x72e274872481bb 0x75c52681fb89c2 0x826306812b0646) (w 0x93e48284ed1c41 0x15ac30682090b0a 0x115a104c1290646 0x93a01ec679007a)) (q (w 0x822127c3230b86 0x1322128c30b000a 0x7da0e5cba50396 0x72c138c0091a76) (w 0x37418583230f7e 0x72e301875f0ad6 0x72c2c2827113e9 0xc2c19187bf0e9a))) (q (q (w 0x9443af856b01ba 0x1d7c3a687bf01ba 0x3421580050ad6 0xfbc5f640dd8066) (w 0x1652128c92d0397 0x1e8c0cb827182a6 0xd2c102832d149a 0x65e264856b068e)) (q (w 0x261c49881eb01a9 0x1cea06ac045115e 0xb5c0868257067e 0x239417c871f0e0a) (w 0xec41dc87f11052 0x65c26489050ff6 0x139c2b5860f16e6 0x15ac2c385890b96)))) (q (q (q (w 0x36da0cbc0d5000a 0x1e241f78a1b1766 0xab62fd863c8517 0x2934145c4df0515) (w 0x1d5c307860d03ae 0x4ac0948601000a 0x1e3c3c6892a8567 0x16141458904859f)) (q (w 0xb3c159860f0c1a 0x65c0948e610eae 0x1804002856b01aa 0x10ac3af874d0c12) (w 0xce06e8033001a 0xd1a06ec0750929 0x1e8a0cbc2010772 0xd342218897065a))) (q (q (w 0x81c2c3858911ea 0xa2e002856b0c1e 0x1d3414580d103f1 0x15ac10381f7000a) (w 0x37ec2f641f98ebe 0x7e42c28c3f0b86 0x464004879b1086 0x7dc14581290256)) (q (w 0x1d34019820701a2 0x10ac002856b0ebe 0x183c2644033801a 0x124a0fcc0050012) (w 0x233a145c46300ea 0xace2ca8b1f0916 0x3ee22387a301f6 0x22741be890d06e5)))))) (q (q (q (q (q (w 0xe0458c42db9212 0x17b216dc2db148e 0x143fd883f0362 0xcbc1ce83930c12) (w 0x202c07d80030052 0x1fb426487d70fc6 0x172c002875f1042 0x1d342c3858909ce)) (q (w 0x165a07dc60f0ad6 0x142c06e41b18fae 0x204c41084470a22 0x1c00081f70362) (w 0x16242e584e701f6 0x15ac3af874d0b0e 0x30e448a40dd800a 0x56443740fb9256))) (q (q (w 0x24ac4e289148363 0x3421580dc85ef 0x1efc06a40dd8066 0x1d342c385e71336) (w 0x22bc50e88cd0ad6 0x374019842b1236 0x6540a880fc81ab 0x203c57087c281bb)) (q (w 0x96412e823105fe 0xbc012802912fe 0x24143f180dd0f46 0x183c27388210992) (w 0x354678842b000a 0x162400685cb0ebe 0xa62b5874d0b0e 0x4526846304e1)))) (q (q (q (w 0x111c40987d681fb 0x134029849513de 0x4288850b0b2a 0x27bc0298594832b) (w 0x29343eb846300ea 0x65600081951042 0xcc4138cba71211 0x96411782db059e)) (q (w 0x1e8c00e802f004a 0x2414300800501ba 0x139c0ca80290992 0x33c42c485cb0b0e) (w 0x34019874d01aa 0x1d7c2b5842b000a 0x34304800d0c1e 0xc2c50187888053))) (q (q (w 0x1654234829881ab 0x7dc145815319c6 0x205c08b8127105a 0x20843fc89050fae) (w 0x66206ec5830ad6 0x93a093c5dd0c02 0x1efc18580dd0bd6 0x142e1860f024e)) (q (w 0xac447240dd8ebe 0x354c1fe871f09c2 0xf84380891f0616 0x24543c687890f0a) (w 0x183c0ca8dda824f 0x1f8c15941998c1a 0x65452680f50fae 0x183c016819916e6))))) (q (q (q (q (w 0xdf473841958c1a 0x3643ac83311166 0x65206cc10f008a 0x3643df830b03f6) (w 0x1d7c307860d024e 0x3742c28601000a 0x227206cc74d0ad6 0x9c43ac8c2f1ce6)) (q (w 0x43c30080d9059e 0x45c41640d9808a 0x3421580d881bb 0x9c2014c0290066) (w 0xa206cc9090f1e 0x361a014c00d0c12 0x1c345d641278a66 0x279c4978a4b032b))) (q (q (w 0x6660228759138a 0x1c920fdc6f90451 0x290c33c42598616 0xb6e02283ea8567) (w 0x26e2150c0450541 0x1142084301808a 0xd0602288a08623 0xf121cac0450791)) (q (w 0x11454b4399808a 0xe7e0228aee873b 0x282a1ddc04511b5 0x1145b243c5808a) (w 0xf9e0228a4a8793 0x2d5a1f5c04516c1 0x1145154411808a 0x4e0228012882f)))) (q (q (q (w 0xc52223c04515e9 0x11400b4315808a 0x660228018802f 0x101a22bc04517dd) (w 0x1140da4407808a 0x12e6022882e836b 0x248a25ec04511b9 0x1144e044c1808a)) (q (w 0x13be0228cee89d7 0x296228cc0451295 0x1146ff4545808a 0x8f6022823c8a97) (w 0x1c22022c04514c9 0x1824006454f85a2 0x5540d84597849a 0x6a60d481d08363))) (q (q (w 0x1f1c58f80f50259 0xb400284c9149a 0xfbc5898cd2825b 0x4c43845cb8662) (w 0x174611882568b9f 0xa62014c24d0051 0x54c0d48595059a 0x20643cd80c51ca2)) (q (w 0x3163af88250e56 0x45c3738c2f01b1 0x1d342b58587021e 0x3430080e30066) (w 0x30bc13841a9849a 0x227207dc0fb0f22 0x7fc07d89091c5a 0x1834412879b03ee)))))))) (q (q (q (q (q (w 0x182430080050c1e 0x110c22081a90ebe 0x9340718033001a 0x1d342c3810f0052) (w 0x1d342b585850ad6 0xdf41f589fe81f7 0x36443b889d059e 0x18242ee860105ee)) (q (w 0x38c006803301f6 0x3742c440fb849a 0x140c6f286fe8353 0x35445941f78ef6) (w 0xf9a06ac8a90f1a 0xd64138c54b168a 0xcc41be8299953e 0x38c06a82f78eb2))) (q (q (w 0x43c2cb800d0c02 0x15ac12680fb0b0e 0x14cc5b840d58e9a 0xedc1d780c48a07) (w 0x22e4184811707f6 0x19040f481df10f6 0x1e2438083e10a06 0x183c30685b7175a)) (q (w 0x245444d890f0f1a 0x38c002803301aa 0x161c2cb800d0c02 0x1614220844314f6) (w 0x1d342b5824d01f6 0x271c25c40c58052 0x226c45480d58f1a 0xc2c0ac8d6087f7)))) (q (q (q (w 0x4cc09d898b10de 0x35417b833106fa 0x3142ee83fb01f6 0xcc00686010b2e) (w 0x2dc217bc24d01c6 0x18ea313c7010ace 0x2c02281c5b70a06 0x243c543828b01ba)) (q (w 0x1c0431389050a06 0x24543c6860f175a 0xcc3a683fb05ee 0x193c30080e3000a) (w 0x17742cb80fb0052 0x93400680c50b86 0x3ee46c8186818b 0xab20fbc1f70391))) (q (q (w 0x5c435428b8b6e 0x261a156c0130032 0x1e3c22381eb0c12 0x193c0068e15070e) (w 0x246c07188af0052 0x36062824d0066 0xa6006842b1131 0x2272019c6cf0959)) (q (w 0x3163a6890919ae 0x107c20d8313073d 0x7941bf83ef0f22 0x1444285849081c7) (w 0x10841e582da85ef 0xb6c20d43fb883e 0xc4c18b839d0857 0x116c56643fb87f6))))) (q (q (q (q (w 0x165e11d839c8a07 0x173e00c80170b9d 0x106c210831705b5 0x12ee08784ba8c4f) (w 0x1462329c6010395 0xd541ac83110666 0x213a188c759079e 0x107a33fc0130032)) (q (w 0xf0c373c2db0a32 0x1e3c378c62707a6 0x1c4c34882788e43 0xa5418b82151466) (w 0x17fc26a86ff0f0a 0x189c27f81eb02f6 0x27141888c030272 0xe2c3c78759079e))) (q (q (w 0x1a460f587208623 0xa3c28c82db0831 0x1e3c1e783111aee 0x35dc57c43118716) (w 0x267441385190eee 0x22ea398c759079e 0x2274087811f142e 0x70c1bd856b018a)) (q (w 0x15ac062800d11e2 0xfac25547338ca6 0x3447887638eb2 0xf7425c47b5821e) (w 0x2ecc51187bb9b32 0x1ed448481291176 0x1c4a3dac601021e 0x18f4290817319ee)))) (w 0x1ed42c347bd8c7e 0xb3c399874d0ad6 0x1ccc1c186530c12 0x194e006865311e2)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,548888),(4,15089819494550180372486),(6,57180443811881),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,702641815212294172),(15,8412530502476195242009),(19,8781650096414617288871),(20,756688307261988949),(24,40134926082070),(25,69823436013043914066395305),(26,1071984270167023791),(27,8560118009301034123397),(29,3837283095438648746009),(30,604186074244249544311061151885),(34,855785095814258838),(45,119989023840511190087385094),(51,1035941177416278183),(67,19275834390316237638592738916032364548),(70,7084310912915574169664),(85,224308627218493),(86,4353900032386247581734),(87,869294240193765461),(88,140752858104028),(95,125908846911662),(97,8449626720783950127268),(98,58035080853966462424596544),(104,522476387627212836),(105,702644009537273884),(106,123709958095029),(107,35737148137501),(108,122057870802996),(109,2150175606767665305959457129422869),(110,262471398990104467994314973190),(112,7121289988698641997972),(113,123708011520157),(114,97867675459607),(121,73751411481228033456209968),(125,3732359554131425969765865579159620),(126,160630891486090920759429394964380205465607),(128,102265387180181),(134,222108194734179),(136,3854029241768288956469143056752676),(141,14942159953224739758086),(147,1067468018236063792),(150,9683596971822858508291848056152254807904096550933),(151,106115624247446),(181,19608465959815047403207627107616342036),(187,553978492321488944),(202,127008694321327),(203,238715522013962260),(204,8302034753245001072704),(205,121503216304156),(207,999920078253432979),(212,19275956104581807240535029031027056646),(214,10779868162833264689943619368616495780792751267846),(216,1008890439305035872),(217,2150158273491421285300415744196626),(218,8043748802220925706372),(219,66498963579883003948712076),(225,50583374045204),(229,1818817),(234,51681207427091),(235,19608263108480400939470256204157460501),(251,73752887702685274065838228),(252,17614197995917986568899581444951810054),(253,8744788114220317450372),(254,5704802357),(260,88308680067990880474897908851174957122666634370482197),(261,454899300049461268),(263,10773132750418941878276),(264,10773348923201055662084),(265,10773348927599370608644),(282,15089828501747556081668),(283,1324083581899038726),(284,1324114368627269638),(286,1040433780048076967),(289,8560329705974398263431),(290,4169432579004164341805),(295,2292174759936580771259925106393116),(296,125359224553536),(300,4169450606598088564777),(303,9482729954557101015190),(307,972895731106242695),(311,15973753022),(312,8191205650223831859372),(314,1328598175166021636),(325,77379554490079065412968601),(327,15369511085),(329,32038895677780574146494492),(332,9003011008254755356820),(334,382843355748802585),(335,2292182188181463838263381710028846),(336,12483674284),(342,1035947774888738918),(345,4949492320208892266954423460503590),(359,17247764544),(362,51680200941594),(365,12953575596),(367,65289927187891973176606855),(371,13825794191),(379,468426593351049284),(384,1153051261744160918),(392,999905232296419481),(394,106115355779217),(401,508963938873499696),(402,105564995911824),(403,123159329702032),(407,1819486138784964626),(416,1040435979876663446),(419,32988905898004),(423,64987179224159200287596694),(424,16442359860),(425,70124745022643199228035236),(426,846777897163456660),(431,9445602261634590703764),(458,12685000861),(460,103915996954781),(462,106115557138606),(463,106115557081245),(467,1040449724912705683),(477,1031430429889437856),(482,105015844151461),(484,12953559214),(499,12685058222),(501,140750173438133),(509,9445602261634590777504),(515,12953518240),(520,101167217868950),(523,101167016542358),(529,80273342496835),(533,9445602263833815384224),(534,108311694327940),(535,109411205955716),(536,116008275722372),(537,124804368744580),(540,35062686146509022597587017),(546,11953868503918762827780),(547,77379665039929774037074080),(548,11953940565911115702276),(553,950323299224297492),(554,112163609419908),(555,539803519761609985081052635269),(556,125358017388676),(559,4353940564784773193801),(565,12027664488512367419398),(566,12027736546106405347334),(567,12027736550504854511622),(569,1044962122311262409),(574,8191327264457945718919),(576,963883583378350214),(577,1035941177416278150),(578,1035945575865442438),(590,292763115253374996),(591,8707894637619850805385),(595,134155519885373),(597,1098981675319500948),(604,17181687980),(605,125906229469205),(606,8449622213886123122823),(608,123708011643025),(610,12684107824),(612,15053020595190753755202),(614,112709740839044),(616,15101313214),(617,113809252466820),(619,35062686146501874832449572),(620,120406322233476),(621,436895897461628957),(622,99517144924293),(629,123708011421849),(631,1153055659790950574),(641,896299346894184530),(647,207993875794555024665588318212),(652,106115355779241),(669,1026944423051894932),(674,981897982156251301),(677,15973728428),(679,1648378493358686257),(680,4899495977),(690,69823878703367138647023751),(691,468429892288651341),(698,14499546213186808733714),(702,119861130453138),(704,18777597050402363529304283675741339692),(709,50583239688212),(712,51682885550102),(715,869298644079419559),(722,122608969900183),(741,77379738826906068875280544),(743,981897982156111924),(744,3837386664484639416356),(787,9445602263833815359648),(791,1035941177416278159),(792,9445831969406386143404),(804,56631627399206),(806,15436906723),(809,3837350659879560978496),(822,69822882502617717389164677),(823,119860593524820),(826,1062977070777794724),(829,1071984270166614182),(831,8043708269822064246824),(840,1013416031379857561),(854,1008928926910300366),(877,125909182455965),(882,119687567288492761461465154),(883,77378373736319416372895904),(884,106114818711702),(888,1153027619828342944),(889,1639371844329504812),(890,1639370194458083372),(895,130307430383788),(899,1648379043718479918),(900,1648378493358686254),(905,131407076245678),(912,106115221495968),(916,4169432590550513066057),(917,262470492037476332793191841836),(918,134155184119965),(920,77379554359465331779772576),(945,1153022671824691348),(946,15906668685),(947,968378385838686361),(970,1751936540138848260),(971,4280081520999218257940),(972,1769950938648330244),(973,1787965337157812228),(974,9445602263833815408807),(975,1751958533056086060),(976,1823994134176776196),(977,1842008532686258180),(978,35062833733974059618172948),(979,178283313818643190094904737796),(981,3252489),(982,4279937388216808874004),(983,815235655193903188),(984,3350793),(985,108312969494662),(987,8781695141208057897161),(988,3186959),(989,9445732885813584437396),(990,2854820732743736800419646962371588296231035029),(991,508965588744806441),(992,19949416080169151068422148),(994,423372453927411726),(997,3318043),(998,3350811),(1000,3219749),(1001,3252517),(1002,3285285),(1004,3350821),(1005,40134926082068),(1007,3252519),(1008,3285287),(1010,3350823),(1011,1044962122311188615),(1013,1783483730447679532),(1014,14352044320389790793794),(1015,1819512527466643500),(1016,1842030525603495980),(1017,33853944744784538091667500),(1020,14499618272979467206722),(1030,3219781),(1031,14905446628855839596585),(1036,3252551),(1037,3285319),(1038,3318087),(1040,14942340130748496445506),(1041,60480052568102),(1042,14610298737421724516418),(1049,8523395679932774531204),(1053,106114013405334),(1058,56631627014151),(1059,3187055),(1061,80273342496875),(1063,756685010740740136),(1065,3285357),(1068,900800198816596040),(1071,80273342496852),(1074,864771401797632064),(1075,80273342496880),(1076,963850593599782998),(1077,1035908187637710950),(1078,684627416702812184),(1079,1008886589873487968),(1080,810728206269186100),(1087,1013431976714764496),(1088,657604719426961424),(1096,35667591764660558150385714),(1099,15053034108739421585474),(1103,8449455565305607004329),(1112,633893310382813301942974087313),(1114,761196308224704647),(1118,707149264137011284),(1119,508946894631018513),(1129,1040457422434017449),(1131,59380540940324),(1132,617050328923709508),(1135,1153043564827664539),(1136,382843355748802580),(1137,103915996053532),(1138,32946918338680239438708780),(1139,3984965149814021595204),(1140,869295895099072681),(1141,262460819671553603842240454660),(1142,126459138875433),(1146,3984965149811403989012),(1154,262472305979671133941301526556),(1158,864775251229179968),(1177,123615321566895229081010180),(1180,35062686146492527439945764),(1182,3837377668281373466665),(1184,19275956037725488262696618093675855876),(1186,19275956037725488262696618095085256710),(1187,4058752127208035762198),(1191,120896935915540699075215378),(1192,47834460635158),(1193,864775245390053404),(1195,1153055660328059084),(1202,47831507476487),(1220,4353900032388126728239),(1224,869294244355047570),(1227,869295895098876039),(1231,463922444504809545),(1232,463924093772251215),(1233,8265145763751085457574),(1234,104465954152598),(1235,6936804533563372576901),(1236,531476438915391510),(1237,69823140833611887920095368),(1238,53332152991769),(1239,4280027464058251157529),(1240,972895731106570438),(1241,463922444504735766),(1242,46732801155094),(1243,1076464776492998806),(1245,1013428127551529110),(1246,4353927054535982620742),(1247,134155184119996),(1249,13540387581146570522690),(1250,14765531317),(1251,123709823557805),(1252,508967237945262128),(1253,977365238222078024),(1254,64987179143083960426365063),(1255,495455339820154960),(1256,8597088054792686436376),(1257,73753182891143743537709225),(1258,101715093749800),(1259,101709120864280),(1260,1044962122311188649),(1261,110016271317446433922424869),(1262,8560329705974398525606),(1263,8523364151435908554902),(1264,8006751703237483102272),(1266,1013428127148482695),(1267,134155519885500),(1268,604186074354943536044875022504),(1269,8006589573650897764380),(1270,6510305365),(1272,968384434159108228),(1273,101167016362047),(1274,123314344747336099095494722),(1275,140752253886645),(1277,53332488593477),(1278,4280113054991763529764),(1280,981897982156210240),(1281,12818325552),(1282,101715093651496),(1283,833251703238492188),(1284,8560262140434176327816),(1286,101715094102056),(1287,47834460618772),(1288,125354526973976),(1289,69822882570179958338142340),(1290,1071984270166769833),(1291,101167217746068),(1292,855785096015585430),(1293,1564844),(1294,12147990681),(1295,725163659089313856),(1296,7895931627206777421888),(1297,725165861937872960),(1298,140752253845613),(1299,116010826121366),(1300,522464290582978580),(1302,140752589332637),(1303,574462213456920968485252759688),(1304,140753327849651),(1305,8560158544446727987336),(1306,9445602261634255134873),(1307,65289410570967669760229521),(1308,3394583752918373408805),(1309,65289410679057909309161617),(1310,62126769537041),(1311,65288783381671362859958405),(1312,522463190534496276),(1314,900803498021822473),(1315,106113073053720),(1316,2150190453584585897409895756611588),(1318,2150183033198643116711202311913476),(1319,70124486732194071404748933),(1320,9003056068993060806852),(1321,103908211408944),(1322,1044961022799618212),(1323,1099002568322277523),(1325,134155586912443),(1326,4949492321115697447244426442874962),(1327,101167217746067),(1328,3837377660034230853670),(1329,4169419053361002782758),(1331,101167217746053),(1332,4280059003001081602077),(1333,436895898602479645),(1335,37934829043717),(1336,8412616123095850721344),(1337,62128917282889),(1338,62126769553449),(1339,10133643272),(1340,62128917299217),(1341,454914145604223049),(1342,810733700538114069),(1343,14026547292),(1344,4280059002999135305748),(1345,126457260343401),(1346,1099002568590942386),(1347,8412616116498780954676),(1348,10133643284),(1349,35737685065757),(1350,1098981675520925860),(1351,4169401049959085973512),(1352,4169401049959085973529),(1353,727944410248868925175312482310),(1354,15973728319),(1356,4169419070955336572998),(1357,4169419059958408093734),(1358,702623120225411093),(1359,9002839869819446468756),(1360,382835108740366361),(1361,71333560125763489279221905),(1362,6641530481409864146996),(1363,900799097895395409),(1364,1044961022799356068),(1365,887272903971323924),(1366,4280081520999218651204),(1367,53332622876701),(1368,463926291520200745),(1369,14966071388),(1370,3837251556495415607321),(1371,9999425558),(1372,29138735923205),(1373,62870525954606529082695816),(1374,29138736037907),(1375,104465953898547),(1376,1040437078246555688),(1377,4543769842966944693432111093366920),(1378,436896998315434013),(1379,671100122327326802),(1380,15973728443),(1381,68009493773195773224362132),(1383,35738154770449),(1384,1000291219334351921026771140658),(1385,127008962560169),(1386,3837251556495415623705),(1387,4353927054535982473286),(1388,633855828627375797971819339817),(1389,1867893),(1390,71637267518359673010102420),(1391,157908300264026684373581145366796356141092),(1393,1044962122512515238),(1394,131407143190700),(1395,8523409192380991725769),(1396,118761685827731),(1397,15101255873),(1398,77379665161529161589956756),(1400,454910297112084500),(1401,68916151280401209981665300),(1403,109413756452999),(1405,569517707998579925212902785177),(1406,604180027954741832651149353093),(1407,9445746394416463552672),(1409,65289410679057909577621637),(1410,1071983720075149383),(1411,1040455769877504071),(1412,287234733948715494193385209865),(1413,6087948021261535060036),(1414,7969822190145161576581),(1415,4169432575156343152648),(1416,8486403092793753395252),(1418,62126769537065),(1419,4503227309701703632106578493849638),(1420,106115221569702),(1421,1040453573069488295),(1422,126457259827241),(1423,463918595878494230),(1424,1044962122310688903),(1425,51682885672982),(1426,1071983720276738214),(1427,71939683467732264783511718),(1428,73753035317191151377784965),(1429,67103500542408130997485714),(1430,1022420481855627428),(1431,1022418282630906004),(1432,140750240489647),(1433,32988906012692),(1434,1013428677844189334),(1435,73752924623199418436657316),(1436,3837283095438514528273),(1437,508966136420106257),(1438,15301681193),(1439,1040432680938946695),(1440,8449437547608159715461),(1441,17181425775),(1442,131403989008559),(1443,140749837844655),(1444,101167217893526),(1445,4353927054535982620710),(1446,1013428677844287638),(1447,101166211055679),(1448,14899724399),(1449,14899077183),(1450,79169199677481),(1452,12684107838),(1453,463926292795432998),(1454,684626311486185496),(1455,12953493654),(1457,207993875794555023565875363844),(1459,982960057972650308992139182084),(1460,73753035317191152250495140),(1461,864770297587703849),(1462,17181687871),(1463,13422633001),(1465,14942340133497879494722),(1466,62126769553425),(1467,4280099517803394138117),(1468,125356406022196),(1469,15302459497),(1470,15301681236),(1471,15435898981),(1472,7785354754355667026052),(1473,15302295669),(1474,756688860172288040),(1475,810732055700734004),(1477,4169432557562009690129),(1478,454896551270432809),(1479,9002857885867424759941),(1480,14315051745353585434628),(1481,262468981064678267941168398340),(1482,3726656680789190877209),(1483,4169432588350818648072),(1484,46731190542344),(1485,62128917225549),(1486,130307430523045),(1487,544759510679549847462585974924),(1488,247610980104290664207699984388),(1489,62129588469808),(1490,123314603042287727034376258),(1491,17181688001),(1492,17180778591),(1493,8523395679382683590806),(1494,15973753054),(1495,4169459613798752714829),(1496,15944596389893),(1497,995401077208121372),(1498,53332018856013),(1499,12819341377),(1500,140751247286460),(1501,2393611567360235278711868543410196),(1502,981897982155882520),(1503,522470889196527684),(1505,981902380337037398),(1506,5704458259),(1507,62129588469840),(1508,1098984424568430756),(1509,130307430523052),(1510,1076422440328495152),(1511,495453140528414790),(1512,9002857884217955745829),(1513,144296507045528899218114112860379381407750),(1515,35667370430758769427931209),(1516,8818052631172441571373),(1517,32038784983802034472189980),(1518,4353900032388126400519),(1519,3837377657284981891077),(1521,1153055660931915964),(1522,972895731106570441),(1523,35667370430758769629257801),(1524,129757137608861),(1525,515045322516465967765447049350),(1526,14899749054),(1528,4362461201),(1529,1787975785739788313),(1530,1044961022799421613),(1531,6510215247),(1532,123314603042287727034359874),(1533,4169450606598088564753),(1534,495453140528439366),(1535,1324083581899038729),(1536,123709756727450),(1537,134156257861820),(1540,54429382639636),(1542,2271892346101135253292025345753104),(1543,25390246441303524251942918),(1544,522476387627212868),(1545,4353900032388327940143),(1546,47834460495897),(1547,1098984424568430740),(1548,1098981675319459988),(1550,46731995848709),(1551,52231164887063),(1552,1008928926910218396),(1553,4280131071041889673252),(1554,4353854987594685947923),(1555,2353021987840693798823959604543492),(1556,99516943638678),(1557,4353900032388127006799),(1558,130856783241367),(1559,12953493652),(1560,1153027620096901296),(1561,972895731106521223),(1562,8560118005452407775367),(1563,4280131071041889673284),(1564,12953493668),(1565,6510313551),(1566,98966516703367),(1567,4280113054993441464356),(1568,906206264896267624863181963310),(1569,17614157431096058850378155918396276740),(1570,14831853662),(1571,122059683848382),(1572,99517346291862),(1573,17247895616),(1574,3726625148993387438100),(1575,999917328870326343),(1577,70126220933327874010955926),(1578,119860593524848),(1579,8560329682881567031432),(1580,8523395679932774949014),(1581,70126110225834137407783044),(1582,8560262142083443769477),(1583,70126110225837986101665990),(1585,131407076245695),(1586,140752925212878),(1587,7969916788280344584325),(1588,999917878962102407),(1589,15435898953),(1590,66498484090639526938181777),(1591,7895909072374262341653),(1593,468427692862677060),(1594,35667149065325183559516207),(1595,7785381955),(1596,12027664488512367419431),(1597,7933050321730756821124),(1598,6604483882421530148946),(1599,8560118005452541853745),(1600,14026547294),(1601,17181819052),(1602,855785096216961193),(1603,120411020517574),(1604,5922750837791199965689772211765252),(1605,454914145603756037),(1606,119861130453143),(1607,53332622778385),(1608,77379554490087314904653984),(1609,60754721230774898969837608),(1610,65289410679069454651039877),(1611,1153055657643319461),(1613,3837377677628094857224),(1614,1013428677843796115),(1615,999917878962176153),(1616,125355600715816),(1617,131404995559591),(1618,15973490878),(1619,62128917299273),(1620,7969961822626411495574),(1621,7969961822626411495577),(1622,4169450606599229276177),(1623,7785431306752970793092),(1624,6510313559),(1625,62128917282833),(1626,810683670544654377),(1627,122602056753181),(1628,35063018201414797586178116),(1629,999919528229519510),(1630,83019436843093),(1631,62870636653085369849487496),(1632,106115221569686),(1633,869298643205947420),(1634,92366023761960),(1635,6198813158030546354216),(1636,6510272592),(1637,6678478045741919027240),(1638,463922444504834070),(1639,9002520071909268791313),(1640,7121199905710507622416),(1641,8486358059002610696360),(1642,57430765635247113562521640),(1643,4280059003001081602073),(1644,77380255335743431747502253),(1645,10810269458237556883522),(1646,4169459613797343305745),(1647,454914145604149268),(1648,4280153591239049781284),(1650,65289927187903518518485139),(1651,46731190542358),(1652,29139004497942),(1653,436895897662758932),(1654,436895897662758937),(1656,531488534885449778),(1657,134156258123996),(1658,61576208130069),(1659,1040432680939102358),(1660,544759511306622050728527675525),(1661,508966138500735047),(1662,51682885672985),(1663,382841706011574301),(1664,328801260268757000),(1665,8560068465856640852101),(1666,129757473153181),(1667,65289410679062857581273238),(1669,68009493773195773224362134),(1670,1031425481885646996),(1671,8449478083853298245780),(1672,123709488152729),(1673,73752924623204365970473093),(1674,65289410679057909309161607),(1675,16040902799),(1676,62128917241929),(1677,14647165178680061501444),(1678,134155519623325),(1679,292763115857453076),(1681,1099004217925411004),(1682,972895731106570390),(1683,4021858607171692167176),(1684,35738288988177),(1685,1044962120431952038),(1686,999917878962176135),(1687,91816603738213),(1688,40133852315665),(1690,8523413684433733386406),(1691,8560329707622726180999),(1694,4381478367606713826228097866858628),(1695,69218973103238798703640712),(1697,22541666254865),(1698,9003056070092773687460),(1699,723424706477518566485827923446411717051039300071844790276),(1700,109957673000977),(1701,14831853648),(1702,1071983720276877513),(1703,65289669010057028514816133),(1704,999919528296767623),(1705,4169459613797343305769),(1706,1103508913641431190),(1707,9445746396616225054880),(1708,70124486754715918436475046),(1709,130305551278212),(1710,67405584369311056089612424),(1711,1099008066551513245),(1712,828760198037905456),(1713,120411020517526),(1714,999919528296767638),(1716,31434469625427112065409032),(1717,4340906129222799348160511339593879),(1718,828761849185280148),(1719,806208109000695828),(1720,12818325564),(1721,101166211055763),(1722,134156257820765),(1723,1031430430090764457),(1725,106115221471382),(1726,531478088182808646),(1727,574474002033391393989526339718),(1728,1013428127752831126),(1729,8560329705973458739335),(1730,1013431976714698912),(1732,70124486732196270763475077),(1733,127008962322503),(1735,554661821920362761248994148500),(1736,127006546477225),(1737,140752253198397),(1738,2292184663457042605729569818902594),(1739,77380292350827667714711700),(1740,9445723861022143651988),(1741,67103352950436192794558599),(1742,999917878961578119),(1743,65289410611503914898604180),(1744,15089914069593136472110),(1745,2150165702038314504837535380291612),(1746,1949889),(1747,1581167),(1748,7120974694389434302502),(1749,8560262138234817019975),(1750,7969961819876021706900),(1751,531474789647925273),(1753,454907547729051716),(1754,1153055660395167917),(1755,1153055659791057069),(1756,5838675976),(1757,6510329933),(1758,12876304794493026664514),(1759,262463237744553761983627837444),(1760,35667149065323534828748807),(1762,531476438915366919),(1763,8412679160296561352741),(1765,66498963705999737574629509),(1766,178283314408939000453610389508),(1767,19275834343267866352692088810019897350),(1768,65288783422203759506407569),(1769,32038674249289998237229062),(1770,4169459613798484222000),(1772,1008926177124515936),(1773,262470492037476332790507159556),(1775,77378373754336014173970577),(1776,122060287959187),(1777,85765463941141),(1778,8744747577974843482260),(1779,99517547618454),(1780,968389931314954393),(1781,8707908163811694452869),(1783,5838675988),(1784,864795044384989340),(1785,14647012045846229434372),(1786,1098981675319500964),(1787,64987179116064012466552977),(1790,1031423832416788613),(1792,17614096571487847391846150224063021060),(1793,414377899526103069),(1796,104465954152614),(1797,18777495598732707710884520403325591601),(1798,2150187984958800258232302042628102),(1799,968375086901149849),(1801,7969822190145161552008),(1803,1103503968926482582),(1804,53332018855965),(1805,382835107062530056),(1810,55616491367525793297137797),(1811,1783483730917556268),(1812,134702926594214),(1813,7969961814928219381896),(1815,130856782405680),(1816,534850246823776878918754173062),(1817,4280113054993776877613),(1818,47833655091225),(1819,70125630574459423940616337),(1820,7342313103625336520777),(1822,8191327264456402321558),(1823,1639370194458222636),(1824,2150190453584401461496005454520324),(1825,1472713363241877508),(1826,31435871794169839217975337),(1828,12819243073),(1829,97868078956694),(1830,995405475254698012),(1831,35062686146509021791985669),(1833,3837283095438514528281),(1834,2292174757820739162940200808988716),(1835,508942496182009897),(1836,508942496182009901),(1837,508967238012370989),(1843,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2058830 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11415083371ad5 0x1ed65ee8a928e67 0x16523e1c0b3008d 0x8d40b687a300a2) (w 0x1f1e3af856b022a 0x1f261be837b0051 0x367a3f1c6cd1a89 0xecc3f747e98b6e)) (q (w 0x49448a47f5875a 0x362c48c47f79152 0x45c07a812d0b2a 0x15ac41280fd0f36) (w 0x3f648b802d0ebe 0x1c2c27785f71779 0x1e345d687890e1a 0x1fee37b8bbc825b))) (q (q (w 0x9c23fec6470cb9 0x43c14c47ff953e 0xcc43ac86010386 0x49448f42998f92) (w 0x4a444d48019166 0x22aa402ca7d112a 0xa2a403c917024a 0x23f447b878d03be)) (q (w 0x2026659887a8517 0x1d342b588010b0d 0x36640f1887a9023 0x1e342fd839516ea) (w 0x78c5ba88729027 0x204c09283951b32 0x1e343c483e107ea 0x43c40287f70bf6)))) (q (q (q (w 0x2342408c8110386 0x4a44c5882783be 0x20ae1c18aca9053 0x75c416c90712ce) (w 0x161408788291316 0x1d342b5891f0b0e 0x594002800d0ebe 0x194c14c86091022)) (q (w 0xcbc56848298c02 0x239432883af16e6 0x1c8c38f840109c2 0x22e443d8117061e) (w 0x59400281df03d2 0x20a42c281c31022 0x183c3a6856b0ebe 0xf845d687010c1a))) (q (q (w 0x1e343c48a1b0546 0x18043298609122a 0x10dc07e432f8532 0x2b2c543890f0c9e) (w 0x2814307860d065e 0x1400688ef122a 0xa64304881102ca 0x16140e1810f0c02)) (q (w 0x3f63a6856b0ca6 0x101422083b30e55 0xc3c5f883e30412 0x140ed888916ea) (w 0x231c3af874d02ca 0xcbe306860f0252 0x1a7429982f31799 0x90436789ab006e))))) (q (q (q (q (w 0x87c1798282905f 0x11044c182090da2 0x20bc4c2846903f2 0x5542ca886f08b6) (w 0xcbc45a8187028a 0x18340eb895d014e 0x342b588fd0706 0x1d340878165000a)) (q (w 0x36620fcc4350ebe 0x2dd443a4209872a 0x22da197c1df03d2 0x824460428b8516) (w 0xa2c1c18acb1c9a 0xf841fa81d7065e 0x4a40fc878d0f12 0x70c087858501fa))) (q (q (w 0x20440b280051052 0x1d7c3a6856b0c12 0xa643298601001a 0x75e09187c681fb) (w 0x1d6419887ff0955 0x133411f836e83f3 0x85410e86ff1436 0x297c5338df50ef6)) (q (w 0xa663ac833107b6 0x22a40fc810f1bdd 0x3447e87c90c02 0x6c420841f98c12) (w 0x9c20d8c2150436 0x6c43ac8df507b2 0x180400688fd03f2 0x7e63e483310c12)))) (q (q (q (w 0x632138ca1b1909 0x7e2306c0a70b6e 0x3f42ee860101aa 0xf041e886e683f3) (w 0x1e3410443c18c4e 0x86459b82788413 0x1d043a285b7150e 0xdd41b9818f1436)) (q (w 0x21c421a823f011e 0x4c409b8589170e 0xf460ef8383021e 0x37bc08788131009) (w 0xfd41f0889b123e 0x194e48a878d0f12 0x6ac0a980c103a1 0x14cc66e40c181ba))) (q (q (w 0x2a1c2db863b123e 0x1d342b580c10b12 0x77c45c890b0bba 0x1e3430081e910f6) (w 0x822060c7570c1e 0x13bc3a08bad0f7a 0xe0c3c6878907ea 0x124423180dc8357)) (q (w 0x22e43a6856b0b12 0x14cc4878a870356 0x30431e863f0b6e 0xfd427787570ca6) (w 0x183c3c4870107c2 0x245406c878d175a 0x7e448588ef0c12 0x3f42ee8601001a)))))) (q (q (q (q (q (w 0x3761f1872a8183 0x7e6098813710dd 0x139c2e1860f1209 0x250c3a6856b0b12) (w 0x194e0a68ce888c7 0x182445487f708c6 0x118e060833d01fa 0xcb41a583ad1a8d)) (q (w 0x162422186470f36 0x24ac51184068dcf 0x262c187824e8f7b 0x231c3de81db1112) (w 0x182400688fd0706 0x3f42318165000a 0x2dc1ee81c88f8f 0xc3c38088890a96))) (q (q (w 0x1f1c4c5824f0e3a 0x1d342b58589021e 0x139c27184ed0bba 0x170c300860f120a) (w 0x1ef407e8165000a 0x3447e8383118e 0x1caa0e4c4630c12 0xffc19582a507ca)) (q (w 0x4a467f8347080a 0x72c495824f876a 0x180430781c90bd6 0x1406080fd0b86) (w 0x726304846302ca 0x38e44a80e31139 0x22ca231cc150181 0x1ef60f1887316ea)))) (q (q (q (w 0xf841fa810f0412 0x139c3c687890b12 0x1444a80e3120a 0x1d342b5860f08c6) (w 0x3f42e185dd0c02 0x38e01481c90c42 0x1412781cb1139 0x4a42f5860f1bde)) (q (w 0x3f42e1860101c6 0x13ac47840e38182 0x77c45d4463916e 0x341c49244eb83d6) (w 0x6ac45d47c793c2 0x3423184eb0396 0x72407e85dd0c02 0x2dd4468446381c6))) (q (q (w 0x21d43c6878907c2 0x1ffe30081df03d2 0x1624087878d0f75 0x15ac307890509ce) (w 0x170c2ee86010e9a 0x1ffc0b280050c42 0x3f40e480e308c6 0x9e418c85628f77)) (q (w 0x1ac0ff88cb0482 0x232424b8c3f17ce 0x24143ab84df09ce 0x27ac299860f09de) (w 0x14841fa8a1b0b6e 0x1e2431e863f0e02 0x22dc503878d175a 0x1d3423187ff0f76))))) (q (q (q (q (w 0x1774300800d0ebe 0x72431080fd0b86 0x118e0718165000a 0x35542ed81550341) (w 0x154c2ac87131402 0x18844f089250c76 0x2bca3ddc73f03d6 0x13bc3ab87bb090e)) (q (w 0x1e143c483f507e6 0x342b588f10f1a 0x4a40d385dd0c02 0x7ac07e84630182) (w 0x93a3ddc0e30392 0x594002824f8c1e 0x170c12787ba8c1f 0x3040718165000a))) (q (q (w 0x93e07e84630bd6 0x16dc277875715e5 0x72c3c4863d07ea 0x1774300856b0f1a) (w 0x30409480e30392 0x183c12780fd08c6 0x170c07184630bd6 0x37d2060c0c101fa)) (q (w 0x2a4a071c75b043a 0x291c44e40fd8c8e 0x93e14c88948393 0x75c11a8a6f0b11) (w 0x93a0ebc74d0ad6 0x93e014889b0f92 0x75c315850913e9 0x163c213824f03af)))) (q (q (q (w 0x18a42ee85e71646 0x93e060875f0ad6 0x106418983170e65 0x32f4022446387de) (w 0xfbc3c7846307a6 0x1d3466b460f8b1a 0x1ccc4eb860e8e67 0xa4006856b018a)) (q (w 0xf5423140c5867a 0x33f444e88950f1e 0x3142f380290b1a 0x275a062c0c1049e) (w 0x30400680c519fa 0x12b437389d0818b 0x10d424488a31c1a 0x14244fa8009141e))) (q (q (w 0x1d3431586e50a66 0x7f4310858d0b76 0x15ac3af858f08b6 0x6b22ddc5e50bbe) (w 0x183e3af874d0876 0x15401485bb0c51 0x2c8c2b5875f0b1e 0x316060824f018a)) (q (w 0x163c06281d70e65 0x15ac1278b2303fa 0x1e12062c0c10ebe 0x121429281d78a4e) (w 0x1e1c295861e849f 0x286c02245bb8f12 0x1cce2fa8a00808b 0x23c445b81dd080d))))))) (q (q (q (q (q (q (w 0x21d23ddc16513ae 0x79c31588d10a92 0x5944eb872103ba 0x21f23ffc00d0f76) (w 0x204e0ed862b0a92 0x1dec15f82b904f1 0x219411f83730e82 0xf740c381370262)) (q (w 0x16e4098818a9053 0x26c04780a710ca 0x11449a88131052 0x18842c68b23028a) (w 0x179c3dd87ff1176 0x344eb86290bba 0x1ffe06080c502ca 0x1e8c32a80ab0e75))) (q (q (w 0x11743078bd28157 0x1d7c3a6856b035a 0xd2c5bb80aa835b 0x23ba055c589069a) (w 0x247a307c8b7143a 0x76c315887b0a92 0x1be422189169053 0x5443bd86e50f36)) (q (w 0x21c411f83730e82 0x43c09b81310b12 0x1141ee88291b1e 0x18843a6858d0532) (w 0x1540a28165000a 0x20a62b5875f0b1e 0x1d641ec82151be9 0x183c41488b90822)))) (q (q (q (w 0x6a307c145140a 0x20a60098019002e 0x1774591800d0c1d 0x30406286290bce) (w 0xb5438286868c1f 0xcac1d9872b033a 0xbc1a68c09068e 0x38343e680090b12)) (q (w 0x1b942848ba50f36 0x144838cc902a2 0x1d7c3a6858f00aa 0x17942ef8b230ad6) (w 0x340b286290bce 0x163c5918055035a 0x18a4307856b0ebe 0x59400280c10ffe))) (q (q (w 0x1b9c4c942d5818a 0x14242588e0d0da2 0x116c31586e50a66 0x162421a875f0b1e) (w 0x14053874d0ad6 0x59406d896702ca 0x15ac3af858f00aa 0x1540d685e50bbe)) (q (w 0x15ac3af858f1646 0x3043ff86290c1e 0xb540628165000a 0x76c55d80448f9b) (w 0xe0c25886d11116 0x162421a845b014e 0x1b9470686e70a66 0x142c7862b0a12))))) (q (q (q (q (w 0x15ac3a6875f02ca 0x220c1c18dd0905f 0x163406d882f0b72 0x17942ef81450c42) (w 0x163c5918055035a 0x14314860f0ad6 0x29e416a80c502ca 0x3043ff875f0f9a)) (q (w 0x1b4437388c88f9b 0x14cc28484b11c1a 0x162421a862b0dca 0x17942ef845b01b6) (w 0x179c3e688c1014e 0x163c5918055035a 0x183c2b5875f0e9a 0x1406087ff0c52))) (q (q (w 0x31616a80c502ca 0x196a06dc14d1135 0x53445441ad83fe 0x43c3b1802885ab) (w 0x304c200460f8386 0xb543c6860e8803 0x183e06280c11646 0x11216ac2d51645)) (q (w 0xa45918145138e 0x30430785dd05aa 0x33f444d460f818a 0x36a307c0c10c1e) (w 0x3043078b230f92 0x33dc19c88708c1f 0x18340c38b110136 0x15ac50283d1116a)))) (q (q (q (w 0xd5a1e8c1df11de 0xcc420881b107b2 0x2c8c0a287590712 0x10420d8c00d11fa) (w 0x28140a283311ada 0x1d342b58ac7001a 0xe26060860f1646 0x19e43258b110b1d)) (q (w 0x2a1c10c87570df2 0x1d342b58585086a 0x11400688ef0ebe 0x1832372c00d11de) (w 0x2c8c0a286e5158e 0x23bc3a6856b140a 0x183c1c48915001a 0x26921c4c0c1018a))) (q (q (w 0x1e340a28b4909de 0x6c42ee8b230eb2 0x281406080c50712 0x9e20d8c00d0c1e) (w 0x6cc0d446e585e6 0x178c3a6856b08ba 0x154c38987848353 0x12cc25786cf0c6a)) (q (w 0x63c31ac589086a 0x29c30685b7021e 0xf4445c81a9121e 0x1d342b5858f08b6) (w 0xa540b280050ebe 0x3450288ef008a 0x24543c6815302a2 0xe240d88b23028a)))))) (q (q (q (q (q (w 0x6c606080c50c1e 0x260a1c4c02f010d 0x118421d898515a6 0x30416a43d192ba) (w 0xf4c20c42d5818a 0xfbc02283170f1e 0x3447e892b0716 0x1e6c713460f997a)) (q (w 0x22245ba898a8ec7 0x231c3cd8e6703b6 0x3d4094812b1b1e 0xa8c4a1858d021e) (w 0x23f41c18145008a 0xbc1a647cd801a 0x399c1b8879b0652 0x2ac1c447ff87c2))) (q (q (w 0xe262c48587069a 0x20be37c83dd0ef5 0x178c4c188c70eae 0x1c143f5872b0dce) (w 0x261411784670d0e 0x1cdc1958cf706e6 0x121c4c583890652 0x51402282a31286)) (q (w 0x54427385dd0706 0x1543e685870b12 0x23f42b5875f0b1e 0x183c591874d001a) (w 0x3040d880c505aa 0x1d343e6858907a2 0x15422d800d11fa 0x2c8c2b5875f0b1e)))) (q (q (q (w 0x6c416a80c10c1e 0x151c66e42d5818a 0x118a307c70107a3 0x53444e879107a6) (w 0x1b9e0a2858d008a 0x34373814d13ad 0xb5401480c11646 0x1c74187854c8dcf)) (q (w 0x1c0438f8a7b19f6 0x1bdc64188b3100e 0x184c5de84df0dfa 0x1e342b588110c32) (w 0x399c3de47cd8dd6 0x1e3418082a31bca 0xe843f747bd8bf6 0xbf41a283431cce))) (q (q (w 0x172438f865f060e 0x17b445988070b8e 0x184c5de84df0dee 0x320c3c487010c32) (w 0x1f342c187bd1436 0x17ec3c683010dd6 0x1e843cd88351086 0x4a40958009100a)) (q (w 0x1d34087812501ea 0x7f40a282d5067a 0x15ac3af858f00aa 0x6c437380c11646) (w 0x1a1c4564343818a 0xddc380822f0482 0x1cdc1948a1b1906 0x399c17e83fc8743))))) (q (q (q (q (w 0x1e843cd833f0fde 0x22cc45584430cb6 0xcac1d082a30df2 0xc04375874d0e6e) (w 0x22ac3ab89e68f7b 0x7f41a580ab0756 0x1d8a055c5870bba 0x22541da8347005e)) (q (w 0x2ac1d087bd0546 0xa416a878d02a2 0x163c02a81fd028a 0x17740608b230ebe) (w 0x15ac1a185890b0e 0x33f43a681b10dce 0xce467b40298182 0x55467c890c8157))) (q (q (w 0xc046f280448687 0x18643098a010686 0xb3c5d988bb0356 0x13ac3dd89d5080e) (w 0x8260ca82088687 0x3408781290685 0xa416a81b1018a 0xfbc18b841e8743)) (q (w 0x1bf402246e78f22 0x184c4868a010602 0x22ec0d581370c32 0x1eec20382cf1766) (w 0xd0e4ea84eb0686 0x275447881eb080d 0xa543a6863489d7 0x18d62db80a7008a)))) (q (q (q (w 0x93c56086cf145d 0x29c3068c3d0c6a 0x344ea856b0b1a 0x36d2127c1eb03d2) (w 0x161c57985dd0eae 0x32f4022824f0c6b 0x1d342b581eb059e 0x93e00684eb13aa)) (q (w 0x1f1c16784870c69 0x2c8c0a280450dce 0xd0c0d384eb049e 0x343a6856b13aa) (w 0xcf406280c10742 0x93e01482d50362 0x10141ff83051ccd 0x77c2db8a36860b))) (q (q (w 0xd0e45b88f710f2 0x11841c78ae51201 0xbf418383430fde 0x320c380871f061e) (w 0xc043758de5120e 0x22dc3c685fb03be 0xcbe19788d08687 0x281c02282a31cce)) (q (w 0x1fd418243a183be 0x3794180430597e2 0x232a275c78d0bf6 0x6c230833919ee) (w 0x61c04d84eb1182 0x1fa41c188b5008a 0x51400683430742 0x1e6c3d08129021e)))))))) (q (q (q (q (q (q (q (w 0x1408c80550256 0x17ec104401b82ca 0x1d7c00d858e8413 0x93c0608b230ad6) (w 0x6e0d882d50052 0x14543f782fb01bd 0x2094105808b0a12 0x1e843cd80870f52)) (q (w 0xcac1a3802f0f32 0x33fc1da85e30352 0x1445b887902a2 0x16242c384e700aa) (w 0xcba045c74d0ad6 0x54402282a30ffe 0x594002800d140e 0x1d342b58589028a))) (q (q (w 0x82c71342fb83be 0x6cc017879b010e 0xed42f1832d068e 0x7a404582fb19fe) (w 0x594002800d03be 0x15ac2c4858700aa 0x5c33f40878e9a 0x18642db8aff05f7)) (q (w 0xa2e3c6828b11ee 0x1c74392885b0a9d 0x118421e84890f32 0x33ec48285c10516) (w 0x22dc18089070dd6 0x1540a28165000a 0x16242c384e70bba 0x343c6874d0036)))) (q (q (q (w 0x2c8c2b5875f0b1e 0xb5406280290182 0x157c2db84ae8517 0x6a404588f70146) (w 0x340a8828b034e 0x15422d8165000a 0x1d342c484350b0e 0x1d7c2c7801b010e)) (q (w 0x93c0608b230ad6 0x22e0d882d50052 0x29c2db8383031d 0x184c0988b9e8353) (w 0x6ac27583dd058a 0xca41b883f30602 0x59400281510712 0x17741c180450f1a))) (q (q (w 0x23040a2856b0b0e 0x2632145c1450352 0x2d1c67b84ef0eae 0x1cec194838306e2) (w 0x1e340a887a1021a 0x10ec21e89050b8e 0x14145846108ba 0x177402a814502ca)) (q (w 0x15ac2c4858709ce 0xe0c67b8960821b 0x1e6c0d4882508ce 0xcb41a381b3005e) (w 0x33fc1da85e30652 0x14043808b021a 0x163c02a814502ca 0xa40608b230ebe))))) (q (q (q (q (w 0x161c27380c505aa 0x93c2b5801b0b12 0x1c8a00dc74d0362 0xcc467b40298e0a) (w 0x21e3a289d880ab 0x2a2a045c6cf19ee 0x1b3c4ec40c1861e 0x9041b740c590d6)) (q (w 0x6a63c98730821b 0x2a320d8c3a90541 0x10f470041b387ce 0x45409187a2849f) (w 0x10cc06288588517 0xb5650b88c8818b 0x2092045ca130115 0x138c24843018fbe))) (q (q (w 0xd0e36d853a865f 0x11a44c78ad31329 0x3462ca80d108b6 0x8bc12086871329) (w 0x19621c4c6e10dbe 0x2654569898f0876 0x1b743af874d17ae 0x6c48186e10dbe)) (q (w 0x1a1c23643a1801a 0x11763f0881b046e 0x3e40e185dd01a9 0x261c1d0845d129e) (w 0x5142ca860908b6 0x15ac39d838906e6 0x130c371875f0e9a 0x240c37086df051a)))) (q (q (q (w 0x246c3e48331001a 0x34206ac6010036 0x1f541b9820f028a 0x1c000894f0712) (w 0x1d7c3a6856b01aa 0xcc400689030512 0x600d891b0f92 0x2c8c0a2838906e5)) (q (w 0x3400d89030ebe 0xcc43e4800101a3 0x6aa000c01b1236 0x23344c3819b03be) (w 0x49409488af0c12 0x6c000800d1206 0x140c1b940d58c02 0x1cec1c483290742))) (q (q (w 0x1d34370856b0dc6 0x1d7c00d800d1206 0x1c74299887e8357 0x1b7c36e85b71336) (w 0x37bc45742898c02 0x177430489870512 0x6ac4b180d50386 0x1cec19480d10036)) (q (w 0x1d342b586e30ebe 0x22ba068c01b0dc2 0x6c0688a0d182a 0x1a6a000c001001a) (w 0xfd4277400d9afe 0x34615b8a1a8037 0x22a206ac36f04f2 0x12ba0d5c8c7023e)))))) (q (q (q (q (q (w 0x2ffa0e1c559089a 0x116c4ec428984ea 0xcc4474839c8743 0x11b610c8aa888bb) (w 0x6a2275caa90541 0x2cb427541a983d6 0xa0c16e83e7113e 0x87405386d104fe)) (q (w 0x13ae2f38a7a85bb 0x356a281c3070e49 0x145633b86730086 0x6229dc1e910f5) (w 0x36522a7c5f30bf2 0xf5448445c78e02 0x143438f46359172 0xbb41ca467f8e4a))) (q (q (w 0xf060f283c08db7 0x3082373c70b1759 0x2cb428a473189fe 0x1fc43d47639a1e) (w 0x17dc2e747bb82da 0x209c41647bd8be2 0x9f23e3c10f1002 0x23823e4c21916d2)) (q (w 0x2bdc21747cd805e 0x1f863668c568fab 0x35ea32ac6550b11 0x346c73347e986fe) (w 0x201e3cd8e668fff 0xdca1e0c37f0781 0xe7c313481182aa 0x7741cf84208c4f)))) (q (q (q (w 0x189e0ee86268843 0x189c1f88313083d 0x119c6ed43f183ba 0x1524391441f88d2) (w 0xcdc572867a8c4f 0x1b4469b467b86de 0xd341d982109037 0x1f443d448278696)) (q (w 0x20d61878cac905b 0x20de3ab86f70ee5 0x118a41cc023068d 0x14fc482446386fe) (w 0x210638a89bc907f 0x4b40ca85f109dd 0x17f4399412d8f12 0x210e14782da8e67))) (q (q (w 0x14ac3c448498f12 0x93a42dc78710ab 0xba41ba424f884a 0x21ae0cb894490c3) (w 0x21de1a38d9311e9 0x1c4a44fc5391885 0xaec11448a185d2 0x77409c835e8453)) (q (w 0x22d604e8e2486bf 0x1d5c33881fb0ced 0x113c113867683f7 0x174c3fd8774919f) (w 0x216c38680bf0792 0xa3c16d8789194a 0x22cc35b88ab0eae 0x328205fc001115a))))) (q (q (q (q (w 0x2dbc47b47fb967a 0x22dc36288d091ab 0x237628c828091b7 0x64009842d03f5) (w 0x1e2442d85d3002e 0x26fc3ba84ff1086 0x1a843fd87570c96 0x24363868ca491d3)) (q (w 0x23a43fd88430792 0x15ac53588d091d3 0x1adc53588c8923b 0x260a48ec56b123a) (w 0x7ac48e898b0d6e 0x24761c583f10e42 0x26fc3c485d30b75 0x262a2ddc7571086))) (q (q (w 0x16ea348c38b0d22 0x16ee1c5872103d6 0x1a6248ec58d123a 0x8b432589238e1a) (w 0x146411e803704f6 0x24741e983c30792 0xcf435088e90716 0x8b63628998806f)) (q (w 0x232c0f58a6b1309 0x24041c583f10e42 0x15ac05f8037045a 0x1b1447740378002) (w 0x7ac35640bf923e 0x27141dd878910b6 0x23a41c387fb1086 0x1ab611689008777)))) (q (q (q (w 0x16ec5bc43bb8776 0xc4439887748e43 0x1d640d4835f138a 0x6a61c5858d0e42) (w 0x246416e8b7f1319 0xa0216ec38b12c2 0x146411e890f014e 0x6a41e983c3079e)) (q (w 0x7241dd838b05ba 0x4350858d006e 0x2dec2dd88b2806f 0x1b2436189070b1a) (w 0x29ac34841a9890e 0x15ac45988d1123e 0x241c0d483cf07aa 0x401b86c90d86))) (q (q (w 0x113c10f87e2806f 0xde3c780368353 0x2e9a16ec2e30e25 0x26fc27f85ff0ba6) (w 0xfc43ab86210eea 0x241c1c589930d22 0x1aac3528c4b1166 0xc4601b80010d66)) (q (w 0xdc00086b313ad 0x29c11d88dc86bf 0xf0c1e48967120e 0x435586b30d42) (w 0x1aac188835f1166 0x2188c0370002 0xde01b83110d62 0xf241e982db1219))))))) (q (q (q (q (q (q (w 0xd7e5448a188623 0x93419e88e90459 0x247a116c0010d66 0x411680af0d8a) (w 0x18044248992815f 0x436286bf015e 0x8b647486ac815f 0x64009801710b1)) (q (w 0x283c5378ba08777 0x2fd416d8cd48787 0xde46178331119e 0x23dc47f86ad0c96) (w 0x118a1f8c7590d42 0x241a2ddc1650b1a 0x1a460b2858d08c6 0x5942c684630459))) (q (q (w 0x1c8600086910d56 0x1634390846307e1 0x1a4435b86ab02ca 0xfc601b80af0002) (w 0xd7a2ddc5bb006d 0x241a1afc37f05b6 0xf241af822d0d56 0x29f41e980af0002)) (q (w 0xdc1f883cf07aa 0x264c355898c815f 0x2be3c780ae845b 0x1d8a1f8c2c910d5) (w 0x241a348c385043a 0x1b0c3648c4b0b76 0xf222ddc001015e 0x4942dd83d306be)))) (q (q (q (w 0x1b244838037123e 0xde00080af0d86 0x1d641e786911325 0x1af43508907006e) (w 0x121c00086c90d86 0x1b1449a4037815e 0x17c42fb8a00815f 0x16ee361893486bf)) (q (w 0x1a46150823d1245 0x2804390c44b14a1 0x1a4419d87490af6 0x6a4432846d08e6) (w 0x24bc3ab881b0c96 0x24d435b86ab125a 0x2bc47885bb124a 0xde01b80010d42))) (q (q (w 0x19ca057c6a91845 0x1dea19dc9e90576 0x17542be457b8bea 0x70616281c08b77) (w 0xf74641870d0729 0x1cc638987868bab 0x1d8e37b85fd0ee5 0x255a40dc32b0e55)) (q (w 0x78c077486589ea 0x23761ca8776919f 0xf7a398c85b0e61 0x279c6db88e98746) (w 0x21964328772921b 0xe5415086fd0ef1 0x248e03a8a8e923b 0x23724a2c2fd0fe9))))) (q (q (q (q (w 0x1c3401a494b8bf6 0x16063818580806b 0x17f42ad80b90a09 0x6924a7c6f70896) (w 0x17642be45d78bae 0xcdc52d83a90216 0xea603a825a8217 0x2b9a4b9c1df0411)) (q (w 0x186c65d497f8b62 0x26761988dfc931b 0x30d202ac37b00a9 0x1ae439449b98706) (w 0x27062da8d9a8e53 0x1d8a3dfc6c50f7d 0x10a45c947638eae 0x27462b88dae938f))) (q (q (w 0x2f9a4ebc75316ed 0x10945d049e18ec2 0x26be3aa89ae93c7 0x1e9a4f4c6c11c89) (w 0x1d4472747a7800a 0xa661bd829893d7 0xfea22ec38508b9 0xdfc37843fb870a)) (q (w 0x23763ab88dc8de3 0x2a024a5c7571295 0x109452649ef8eaa 0x172e1bc85ca93f3) (w 0x107a14fc6dd053d 0x1b7c2c0441f884e 0x27fe3a8865c8b03 0x118a503c5fb1b31)))) (q (q (q (w 0x1d4461344638f1e 0x204e4098a229417 0x101a4f0c6a713c1 0x1e345034a138702) (w 0x4b63c6812c940f 0x2b62409c1dd1025 0x10ec5784a238876 0x28be03f816e9457)) (q (w 0x1c7a51bc4f90ee5 0x154c0094a438562 0x2f8c3ba4a4b8ab2 0x1a7c2d2854a949b) (w 0x91c38686cb06ee 0x192c08582a1006a 0x2540c44a519436 0x226408f88b6812b))) (q (q (w 0x246409488ca94b3 0x22cc50b8a9c94bf 0xbf43f84a65821e 0xcdc5284a67860e) (w 0x23fc352890094db 0x1acc48348ed91da 0xf9c5284a7b8d56 0x2fd41988759006a)) (q (w 0x29ec3568a518c96 0x262a540c6a10ff6 0xf0a547c8fd0d8a 0x331446a41498292) (w 0x29b415043c396de 0x19c42bd854491ab 0xe5446a86f91552 0x151601a864b0eae)))))) (q (q (q (q (q (w 0x315430985f10161 0x24343c440b18f1a 0x1b1417d86130be2 0x2b14547878d0162) (w 0x1634239854511b6 0x192c390803707ee 0x1fec3ab86a10786 0x405f8a7b0d5a)) (q (w 0x240c362899a8a8b 0x17743b58a5c8af7 0x13844f1476b8eae 0x236e3a2837091ab) (w 0x42c68a810a89 0x24361c180448a8b 0x278e3ac83e70eed 0xdec53286b705a9))) (q (q (w 0x43c092811f16f2 0x450885451bde 0x8b65bf822c85ab 0x283c4a884351b55) (w 0x1a42508c0010d42 0xdbc532c745066e 0xad4536c2411436 0x9041c1827f0502)) (q (w 0x2dec053822d0d42 0xb562a282d50002 0x116c3af856b1af9 0x2a0616a854515a6) (w 0x22b40b5814f0291 0x161c2738425132a 0x283c3a6856b0ebe 0x22cc53789f88293)))) (q (q (q (w 0x52435589a11336 0x454085df18d6 0x161c27382d50c9e 0x526507874d0ad6) (w 0x5244c38bbb1151 0xb543278a0f084a 0x22b20a4c74d0ebe 0x1aac5408919024a)) (q (w 0x40a488010fee 0x5143048ccc8293 0x247c3558918829f 0x43508a6c82d7) (w 0x4350864b08da 0x26862a2838305aa 0x86446d8e490505 0x29be1c1804508da))) (q (q (w 0x26644b380a7029e 0x1a84635803705aa 0x29ba0a7c5450002 0x25840538609197a) (w 0x31ac16a814f0d56 0x5244d085450d42 0x262a01bc0370002 0x268401b89850d56)) (q (w 0xd1a01bc0010292 0x17743f181ff094e 0x15ac5078587086a 0x1d3416a85450eae) (w 0x524092812c8293 0x163c30080370eae 0x1514569845b1342 0x36c3af856b05aa))))) (q (q (q (q (w 0x2b4c4d0845b12a2 0x2c206dc2d50a8a 0x29c25b85530ab2 0x259c6f788b30b6e) (w 0xdc16a85450d42 0x36c507843518d6 0x77c61e40b18002 0x514242860d1a16)) (q (w 0x12dc2598a110aa6 0x22b41c185b7014e 0x2c435589611bde 0x1a842c68a0f086a) (w 0x36c63580370a8a 0x77c41540b18002 0x1aac4b08a5f115a 0x43c09281290f8e))) (q (q (w 0x36c635816b0162 0xdc2a2824d0002 0x8ec1a9836e806f 0x19d43b6877113c6) (w 0x38c1bd8331043a 0x1a843a6856b1556 0x401b82d50a8a 0x151416a80370976)) (q (w 0x259c3558960806f 0x36e10388768163 0x216a096c04f0471 0xc444df414987de) (w 0xb563a78910829f 0x203a1a9c3f10791 0x23d44c943f1875a 0xf8455f44a7923e)))) (q (q (q (w 0x151619483768977 0xa82306c0371149 0x37bc3064771848e 0xffc4a284028c1b) (w 0x20ae35f88f48f8f 0x21de2f885f70cdd 0x35bc0b480e507fd 0x17ec46140e5876a)) (q (w 0x10cc21789d8928b 0xebc1db87ee92a3 0x275c21f89fc9343 0x9432e49d9841a) (w 0x286c19b837693c7 0x283e152840493fb 0x972508c3b3068e 0xd0c46143098612))) (q (q (w 0x184c2ae866e8687 0x78c1048d570c86 0x25146dc807f110a 0x230c4b585bd0f1a) (w 0x43c01b858d090e 0x1012104c60d023a 0xc3c5f88a5f8fea 0x399a537c7a11b9a)) (q (w 0x2a3e3cd8a818766 0x221430081e31161 0x1634028806d0b22 0x101454084029163) (w 0x22c43cd8a6f0616 0x25c449d814d1b72 0x1e344a28343124e 0x824461896b12ea))))))))) (q (q (q (q (q (q (q (q (w 0x48408e810f006e 0x227a104c60d0226 0x5b43158dbb00a2 0x18244d689d11962) (w 0x25c44ba875f029a 0x183409080371276 0x82601b89110412 0x2d9a1a1c5710b25)) (q (w 0x2292306c79b02a6 0x21e2104c0370412 0x2aa44fc30b061e 0x5a055c38302aa) (w 0xd02458c4f10a42 0xeac5c6434185b6 0x2a0608780da94df 0x8ec0f880a50501))) (q (q (w 0xde45c7822a952f 0x2a761e783311872 0x18ea058cc6b0161 0x1b343484aa98aa6) (w 0x2aee1bf8c309557 0x19ba373c6190dcd 0x21dc30987730dee 0x230a55fc1490396)) (q (w 0x17a43164ac58ca6 0x2b2e17a8402958f 0x163a184c0810611 0x18d2213c4270852) (w 0xadc18f442991c6 0x238e05184ae8c6b 0xdba566c04f0f4d 0x15045634ad18492)))) (q (q (q (w 0x2d9c0a8860c958f 0x2b666de85ee8c1b 0x10fe03d843f172d 0x1892570c2471a55) (w 0x2ec22f4c5410bd2 0x1dc55c4ae580ee 0x1c0c23389bc95cf 0x1efe3df899a95df)) (q (w 0x1b5a578c78f1261 0x7fc33c86750c96 0x1c9412e84350dd6 0x121c18680811672) (w 0x156c2aa82fa95eb 0x180c2f0862895f3 0x1a0c102825695ff 0x18a42f08ba49603))) (q (q (w 0x1b7c4e745e18c56 0xed41ff49cf8dba 0x2c4e2768ad89623 0x8bc3408c7d06ed) (w 0xf6413883e68d03 0x219a138c33106f6 0x278a591c093013e 0x24c24f1cab9041a)) (q (w 0x2a2420b4ab98396 0x12ac546810f042a 0x9c61bd833104e2 0x12ae01180250cbd) (w 0x4740724b2d9b9a 0x20e641c816e81cb 0x2f6a59bc5731849 0x1b3c6c14b399c66))))) (q (q (q (q (w 0x13ec3bd4b578e86 0x9041bd8e0896c3 0xcee3b6833a96cb 0x2e5c12c865704b9) (w 0x1c4a3b6c5430616 0x1d6454e4b678a4e 0x2da60ae89de953b 0x2dbe30b85b10b4d)) (q (w 0x1adc4b188d3131d 0x15ee4cd857b0d86 0x261a043c0871b21 0x12b448d85b1003e) (w 0x304432d8435040e 0x25f437086dd0c9e 0x180462289be96e3 0x261c55c83110eae))) (q (q (w 0x22bc5b8898f15d6 0x240c186888f1c6e 0x2e8c1fb8475010e 0x266c2bd89cf0a66) (w 0x2bac4c3408792fa 0x5744574b718a86 0x81c48d801f16be 0x261c481898f0cb6)) (q (w 0x21c57586cf0d96 0x266c4e78b7112c6 0x26542bd86e10dba 0x11b425c408792fa) (w 0x185c32586cd0f1a 0x5a409289708973 0xdec06a835496e3 0x2dce19882410436)))) (q (q (q (w 0x2dde49887bf1205 0x2dfe4ca8b5f00aa 0x21c5c4c7bf1261 0x11d4367869a810f) (w 0x266c2a189ce971b 0x314c3c1869c9727 0x27fe21d89fe973f 0x22ba5d0c74d12e1)) (q (w 0x43c0a2815d02d2 0x2ade55b8b409763 0x57c0b088af1096 0x2d06198814502ba) (w 0x2d041bc837b16ed 0x2dde4be898f16fe 0x2f1c2a184b9130d 0x240c469899b12c6))) (q (q (w 0x2ddc48d874f010e 0x25f44ca898f0af6 0x11d42d880328973 0x14cc4b8843b12c6) (w 0x304421a8995139e 0x2944d540338e96 0x15244b1888f08ea 0x266c4e785330a86)) (q (w 0x304421a8033130e 0x1d2c4be80871206 0x266a019c9950972 0xce01984b90d6e) (w 0x266a043c6b3179d 0x1b7c34284b98d56 0x116c2bdc75d0dc2 0x1a32447c6170b4e)))))) (q (q (q (q (q (w 0x116c2d18e3d045e 0x185c3ae86e10dbe 0x49402887c08d1b 0x1cec5e2816902da) (w 0x584425801d0af6 0x1d343468b35028a 0x3784447856912e2 0x253437082910dc6)) (q (w 0x289a2bdc6170eba 0x20c144468d8b36 0x5140b4816d0246 0x8bc5e2868d0b5e) (w 0x1a14343845b08ca 0x253437086df051a 0x25c44b186b10eba 0xa2630b857b0b62))) (q (q (w 0x1b922bdc59d1571 0x286c48184030442 0x2d041b7801f07c2 0x8bc5b8891b0662) (w 0x212c37086df0d0e 0x5b4035815f02c2 0xa244c381450eba 0x12e44be80330af6)) (q (w 0xf64546457b8066 0x1b96208875b0446 0x32940a488a106e9 0x223e4988af107de) (w 0x1e0437c83950ee9 0x16bc50d83f5119a 0x8bc346837501ca 0x12e4342868708b6)))) (q (q (q (w 0x1b9448d8757111e 0x1d7433e86e10dbe 0x51c3cc46e59742 0x15c11b87dd16e2) (w 0x83410389bd1046 0x1b7c14686dd11ae 0x2336352875d129a 0x246c1988d2f06e5)) (q (w 0x15ec372898f119a 0x15ee4be80330dbe 0x1a1c22d822f1951 0x1b8436f84b90d0a) (w 0x2d0448d44b98eba 0x240a372c14516e2 0x212c00f8bb109ba 0x13764be815f02c2))) (q (q (w 0x26f4028848b181d 0x494089816d1822 0x1a9426e891b02d2 0x514372898f0e96) (w 0xa244c3857b0972 0x25f436f84bf0eba 0x1ac45c942898066 0x15d434044b98066)) (q (w 0xfbc145814501ea 0x94c498816f02da 0x207c3f282370f7e 0x1a1c02b846b102e) (w 0x266c3558ba30d0a 0xa3426186e30972 0x253437086df098e 0x2e8445780330eba))))) (q (q (q (q (w 0x5c009884a80af 0x359439f84ef0bee 0x185c3c48de1169a 0xdec60e890281eb) (w 0x2534148891b0f82 0x94e3c684ee846f 0x2f1411b80e50336 0x15a41bb873b07ea)) (q (w 0x8bc6c0873f0e8e 0x1a14343845b08ca 0x258c3ae874d0d62 0x1b8436f86e30b62) (w 0x261c4b88aeb1262 0x149c1fa80f48337 0x185c5d6878d0f12 0x261c0cd80f5966a))) (q (q (w 0x66c1b284d08337 0xa2402b89870c2e 0x15e019897d115e 0x66e1c08b891419) (w 0x258c22d85b51955 0x240c5c986850712 0x1b7c4cd87bf0d56 0x574447875d0dc2)) (q (w 0x3d20cdc19b0cfa 0x5740cd89870b66 0xce4be803300ae 0x16ba02bc73f0b4d) (w 0x29042c340f58ad2 0x8de3638dd48337 0x3192144c15d06ed 0x6ec0d0428d8f1a)))) (q (q (q (w 0x11a148c105074a 0xa5c16282bf0202 0x1bfc24c84a3085e 0x1de43ab85a71a5a) (w 0xe2608282910eee 0x260224cc4c50eed 0x1adc39244a3947a 0x12e64bc8981061e)) (q (w 0x1bac25c83891ac9 0x1cfc2ed81bb0ef2 0xdc29984cf12ae 0x6ec60084a28973) (w 0x12e43ab87770756 0x18ec2af81ef006e 0x128e2f8863d07ee 0x15dc60083890b51))) (q (q (w 0x17c431e863b099e 0x12140bf84b28713 0x19843328663165e 0x36dc3a483df0c96) (w 0x13543bb877310ca 0x2a2c4894485899e 0x121225cc0370eb2 0x4040d08335002a)) (q (w 0x1ddc6db83a507be 0x17c425c85d9099e 0xdc0ef88c507ee 0x176c39f84988203) (w 0xe244c0830f0202 0x18ec01b863d0946 0x10243c441018be2 0xdc5d389288713))))))) (q (q (q (q (q (q (w 0xf7e4bf8c64874b 0x40626a8101074a 0x157c08083df110d 0xdc2f8863b09aa) (w 0xe9669684828203 0xf7e09483b511c1 0x133c26a81e90ac5 0x12162f8863d0c76)) (q (w 0x284473344998202 0x36dc20844a39622 0x128c489875906f6 0x1e403981450f36) (w 0x23ec0b78169178a 0x256c462811f0fb6 0x24a4453893f12fa 0x1d5c37f44a3806e))) (q (q (w 0x6843bb8779052e 0xa466b281050522 0x7b40f184a31802 0x135408084990ac6) (w 0x17c431e863b099e 0x18f426782908203 0x158a148cc010be2 0x133c26a829103c6)) (q (w 0xa462f8863b0c7a 0x25a44ac814d1a61 0xffa24cc8a5110a 0xd443bb83ab16da) (w 0x121424c81ed124e 0x40414885f10c7a 0x229456289688947 0x12640f184a30973)))) (q (q (q (w 0x4042f8863d090a 0x28f449342918522 0x7be1c481ee890b 0x22140f781e50909) (w 0x28f450f41ef8756 0x18843bb83ab03de 0x157c4ba88850c7a 0x4042f8863b0522)) (q (w 0x7bc0608a1e8713 0x18f431081bb1186 0x176c1a88975110a 0xa442af83890e7e) (w 0x6ee08085f10c76 0x77c50f80c11185 0x25d4442863d0c42 0xa442af838906a2))) (q (q (w 0x30608085f10c76 0x194c0828d6512d1 0x249a082c8c30342 0x229408281e517f6) (w 0x1bac37f82970182 0x176c5be81bb0ef2 0xe2439f875706a2 0xa442af888512ea)) (q (w 0x18f431d85330202 0x1e8a060c5f1099e 0x40626481470296 0x13ba082c37f1431) (w 0x1e9448b41a18e7e 0xf4c3bc41bb950e 0x244401b891283df 0xa4456288a48523))))) (q (q (q (q (w 0x184c5d34351806e 0xd4e1d583528713 0x230a1c4c7930711 0x235c08e86eb1a0a) (w 0xa444b7820701b6 0x16343c989f70412 0xd42242c8a50d7e 0x111a1a8c58d067a)) (q (w 0xd42223c6f106f2 0x23e44b684850bf6 0x1e4c37884471222 0xd443ab8abe86a3) (w 0x3fc5af43518f26 0x7946178991088f 0x33a4488448586a2 0x5340f288c3090a))) (q (q (w 0xdba1a8c8a506a2 0xb6c20c83210f3a 0xcc41e787930446 0xc861bc84c11872) (w 0x169a242c15f1981 0x2bac4b4449988e2 0x1854554435186a2 0x102450c83c88947)) (q (w 0x10ec61b440986fe 0x118e5758462897f 0x47c2318a890811 0x229c1e086f1118a) (w 0xd4401b879315d6 0x49461789128783 0x2a72231c037021e 0x30e41e78321192e)))) (q (q (q (w 0xc861e087930eb2 0x1dd2260c6c51301 0x24fc68288c506a6 0x1e4c3ab88fb1226) (w 0x130e0a48bc286a7 0xcc1c483530dee 0x5a402689130eaa 0x229c231832102de)) (q (w 0x1e4c1a880370782 0xe242fb84c286a7 0x36c1a880370f26 0x1e4c260835312f2) (w 0x229c23183c111f6 0xd4401b83211226 0x18542d884988643 0x116c3808b2686a3))) (q (q (w 0x192c3b8869e86a7 0x16c430a8c908713 0xc8657583208783 0x7ae19081eb1425) (w 0xc865e180370cdd 0x118e2d387430d3d 0x126621784310b4d 0xb52260c6110181)) (q (w 0x2a244dd42d58e9a 0x1c2c23d86968987 0x5840af842c898f 0x5b4010816889bb) (w 0x24ac65389348ac7 0x329c48f4575924a 0x176629680cc8af7 0x282a268c61709a1)))))) (q (q (q (q (q (w 0x322c0b4816f009a 0x19dc01c827c8c23 0x28c4874653843e 0x944e3466190f6) (w 0x5bc2c58587009a 0x144344466382d2 0x1a06422816d009e 0x5ba35bc7470b4d)) (q (w 0x4494450f8a1e 0x151c57a46df924e 0x1fc442b86f48dc3 0x1b962a08bae8dc7) (w 0x9e23b8c8bd1185 0x2ea42c8479d842e 0x26c4a847a5928e 0xe0c120827f1372))) (q (q (w 0xdc4b540ab8156 0x187430d85ce8f83 0x2bc1548256908b 0x139c19740af8406) (w 0xcbe000885e8407 0x1e5a447c6171759 0x1bdc33c47978e9a 0x234e30e85ac919b)) (q (w 0x16a470c52f0f15 0x18042d3405b8232 0x147628e8482928f 0xcba4a6c60b0c49) (w 0x49462649518d86 0x263e361800092af 0x26463438c790d09 0x115427e84f101e1)))) (q (q (q (w 0x282e5128658932b 0x281a506c3e109a1 0x78c50683ff0756 0x20a40b6807f1102) (w 0x21b40b4810f023e 0x51442c885f0b66 0x185c6c08b6f0932 0x1334269842f09b2)) (q (w 0x16fc4a344998862 0x16ba4a3c487194e 0x10bc653860102ba 0x10c421789470862) (w 0x133426984991bb2 0x1804640494789b2 0x9c2503c5a7095e 0x9c64da88710eb2))) (q (q (w 0x1cac1d6829910e1 0x14e42ee85df1052 0x18043158629155e 0x21b413881450b5e) (w 0x2945cd8a070b6a 0x108c42589470776 0xffc218842f085a 0xbf41838b751102)) (q (w 0x3764201830b109e 0x136426684d30932 0x329c42c427190be 0x16bc2d586010b6a) (w 0xa66218842f02ba 0x216619887590e91 0x217a219c4330862 0x5142198871136a))))) (q (q (q (q (w 0x18ac4f68e54928f 0x212c42f81251422 0x134c24c8dd90846 0x10cc43884d9099a) (w 0x16bc1f283e30c02 0x9c4218842f128e 0x126414c8dd884e3 0xa6626c84cd09a6)) (q (w 0x9c614c827110d9 0x45608a81230f41 0xa6641288191321 0x238a211c0831c35) (w 0x15241dd88810b6a 0x10b426c85330a86 0xeee26684d3085e 0xeec219c6010c55))) (q (q (w 0x133426986171bb2 0x1ac50343bb89b2 0x12662d5814502da 0x5040f08d97137d) (w 0x1e3c4fb888107aa 0x2abc2a485dd1052 0xeec42f862b0c52 0x280430086171bb2)) (q (w 0x133426c84d304e2 0x9c40e58a008777 0xeec26684d909a6 0x2f0c362832e8777) (w 0x136426684d30776 0x435580c4865f 0x217c197884f085e 0x133426c83bb1786)))) (q (q (q (w 0x90436c432f89a6 0xcba34bc69f0d2e 0x13341dd8bc312a2 0x302197c4d909a6) (w 0x13e45b040c18f1a 0x265c5af44d38e7a 0x84226cc33106f2 0xcac1a4834b0256)) (q (w 0x5644344829875a 0x4a4514484b82aa 0x2624200486d99fe 0xa9447544018c8e) (w 0xffc1cd8adf04aa 0xc0058401080a 0x2f6a005c74b0c8e 0x262463a4255872e))) (q (q (w 0x38cc5ed82a58c8e 0x33c42e6800b072e 0x5a408980f90e76 0x2e3a5864702da) (w 0xc107882d0111 0x135c2c24003800e 0x148c07340078ea2 0x18244d9439b81e2)) (q (w 0x135e6ae85ac8803 0x148e293852b0b59 0xaa615882a90809 0x1122295c6c91569) (w 0xe0416f444989c2 0xeac39a8a0a85bf 0xa763aa829d0b12 0x100a270c537107d)))))))) (q (q (q (q (q (q (w 0x55c2d545cd9cce 0x6d42388012905b 0x21c452b823c836b 0x6a4121846d171a) (w 0x2fc0b587570c96 0x173a0d4c6a116f2 0x8f62e9851f09e6 0x33a121c1370311)) (q (w 0x55c438483f85de 0x20c5cc488182b6 0x2e6c615829891c7 0x2e5c03a846e8533) (w 0x23ae2a186c71532 0x21c24a3cb590ee9 0x26f24a8c16102be 0x1d0c52e498988b6))) (q (q (w 0x173a4cbc5af0e7e 0xc7452749b38946 0x281e6ce843093ef 0xb763c382dd0831) (w 0x16a2505cbf31049 0x35442414a0d908a 0x14bc41f4a19990e 0x20fe1f181d08a5f)) (q (w 0x182c2ed872b0326 0x17d45cd862b0c02 0x173c48a85c10aee 0x14cc2aa855b0abe) (w 0x5a440280b301d6 0x242c6e6814b0096 0xbf418382f31236 0x23bc187887b014a)))) (q (q (q (w 0x226c5e2890f0616 0x132250fc01d1222 0x17045cd862b0c16 0x156c2af85cf122a) (w 0x1e8c07585330aaa 0x5b4402814b0166 0x742978a1f02de 0xbcc48d890b001e)) (q (w 0x23bc187887b014a 0x226c5e2890f0616 0x1cc3cd455f9222 0x1b0c48f4a1f80f2) (w 0x44884a41921e 0x293e2d989139226 0x245252bc5dd14fd 0x148411e8a57175a))) (q (q (w 0x1ef452b8914847b 0x16d464f423d847a 0x297621b858a94af 0x246254ec5210f09) (w 0x198a554c75d16d2 0x2ae648d889b100a 0x1daa0d4c1a90521 0x27e23b5c7350c8a)) (q (w 0x1e3c41b4abf805a 0x130441b89b2958b 0x1e4e14885b10f26 0x242441bc84310b5) (w 0x26ce48485cf0f1e 0x2abc300814f18c9 0x242448884290f1e 0x1d5c48489bf0eae))))) (q (q (q (q (w 0x245456289b309aa 0x21223c9c9090f26 0x1ac53b48498f1e 0x38dc44d84b50b5a) (w 0x2afc2c349b38522 0x2abc45c4abf8b0a 0x212430088450bfa 0x1e4c48482911222)) (q (w 0x2b160f589148f27 0x20da3c9c9090f26 0x188c55f4af18f1e 0x2e6c14c8d950e6a) (w 0x26341b58748957f 0x1c8457ac5cf0aee 0x192c365869b0e16 0xa443ab84751a9a))) (q (q (w 0xa443ab8af4964f 0x1d1c1b585ae95eb 0x19dc01f8430965f 0x984135823f01d6) (w 0x1dfc1b8838d04ca 0x32412542619a2e 0x152c298829508da 0x177437c899684cb)) (q (w 0x98439884ef1436 0x15e42cd826505d2 0x9863ab8b2f0e92 0x99645c85e71571) (w 0x116c57a855504c1 0x8bc343868b0e6a 0x21ec48882d507ee 0x16d42d88915199e)))) (q (q (q (w 0x1d7448f87930352 0x1c844228b271232 0x49a130c2910eae 0x1e2c25886710abe) (w 0xcbc0358369089e 0x57c0b0816d0e92 0x226c24381450b36 0x247c3c981a90b6a)) (q (w 0xa443ab8721108a 0xe342368a1a824f 0x16bc3a38a2706ee 0x16d43c983f7024e) (w 0xa443ab8721108a 0x194c477412784c2 0x424179830b085e 0x1dac37585db0e3e))) (q (q (w 0x1a1463286710e92 0x11dc24d8599036a 0x984093845b08e2 0x24443ab8721108a) (w 0x247c3c981a905aa 0x2c9c48c875d0522 0x19144f682988213 0x121c2c6891b1216)) (q (w 0xa442d889151222 0x24643ae891f0352 0x7fc2e84127964e 0x1bac15486790dc6) (w 0x2c5438f84030722 0x1b4425488ef0616 0x2c9c48c81270212 0x2e6c3ab864f1236)))))) (q (q (q (q (w 0x244448f87930352 0x42614885b1122a 0x17743bd86f90a95 0x100c1d587190c5a) (w 0x21143c583e107fe 0x333c132887b129e 0x1c046a689190e06 0x244416a8b9b0212)) (q (w 0xa442d885b5122a 0x247c3c987570352 0x1be4422854a8213 0x49e14887010dee) (w 0x17743c58bb70ef5 0x986315862d0c02 0x1e2c135c5dd1565 0x100c1d583e10ef6))) (q (q (w 0x49c1308719080a 0x1c0444789150eae 0x49e48f87930522 0x2abc3168539157d) (w 0x242c2e085f51172 0x121c148858d1236 0xb5448881270c9e 0x2c9c48c875d123e)) (q (w 0x2afa130c5dd0352 0x2abc316853913da 0x9842e7894f1172 0x163448d890b0bba) (w 0x2444093864f090e 0xb543ab8ccf10f6 0x24643ae891f0f26 0xa445f281a9164e)))) (q (q (q (w 0x23a43c5449b8212 0x141455782c10c02 0x253c2ad877b1172 0xfdc3ab86f70896) (w 0x1d22160c7931222 0x116c342864506d2 0x2114506878b0b4e 0x49c084849b0582)) (q (w 0x1d5c667887b0522 0x24643ae891f0f26 0x23ba1b4c1a9164e 0x26cc1f086d114ea) (w 0x173c0da878b0aaa 0x333c43d8109108a 0x6a448f87930eae 0x12a614883690aee))) (q (q (w 0xb453e81171599 0x1614185825d04ae 0x177447781ff0f2e 0xb044e986791172) (w 0x12a437b844b129e 0x121c1b485690e86 0x1d5c667887b1222 0x6a448f879305aa)) (w 0x5b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6980034645),(1,178279083316243392578520743945),(2,548888),(3,31435797966661147733557284),(4,15089819494550180372486),(5,1315885541293805080085562145781456516143038483),(6,70126220951341722898841734),(9,119860593524869),(11,119860593524871),(12,119860593524883),(13,140753864720575),(15,8412530502476195242009),(19,8781650096414617288871),(20,4169432591649823129647),(22,8781681613913413394484),(24,40134926082070),(25,876630),(26,127558852845743),(27,712789),(29,3837283095438648746009),(30,604186074244249544311061151885),(34,101166613864598),(42,127005741097110),(43,1103503968993730758),(45,14647097636781151133702),(51,1035941177416278183),(67,495452590436827177),(69,8523301086745326698628),(70,7084310912915574169664),(74,65287897906426778783719557),(85,1044962118485704857),(86,4353900032386247581734),(87,35062686155517867629813798),(88,15436677225),(95,98967321649204),(96,123709958086872),(97,8449626720783950127268),(98,59848063728020279710761032),(104,12819341489),(105,702644009537273884),(106,57128534180344007165771912),(107,35737148137501),(108,122057870802996),(109,77379369491158589524746260),(110,2150158270771006118245676999884844),(112,7121289988698641997972),(113,125906699329705),(114,6124841485766031024153),(121,73751411481228033456209968),(122,999917328065019987),(125,3732359554131425969765865579159620),(126,727944410248868926824579923974),(128,262470492037476332790977060868),(130,869299193432580246),(132,1031443625169813556),(133,9003029039146543317179),(134,1040435979876712617),(136,3854029241768288956469143056752676),(138,14942245541958624911366),(141,14942159953224739758086),(147,1031434827666939956),(150,1324114368627269641),(151,106115624247446),(164,17181565121),(167,134155922538689),(181,126455917649972),(187,553978492321488944),(202,127008694321327),(203,238715522013962260),(204,8302034753245001072704),(205,4280059002999605207060),(207,999920078253432979),(208,1153042465047437486),(212,110512999047220),(213,8264843990133075779605),(214,6087948021261535060066),(216,7010609522607788490906),(217,1098979476296286372),(218,981902929958609095),(219,66498963579883003948712076),(221,4624884620054237022499286485991444),(224,71635791567149200395419796),(225,68010047270111171421732997),(228,83567179104280),(229,1818817),(234,51681207427091),(235,140752388219079),(245,1843393),(247,1153051261744455853),(251,73752887702685274065838228),(252,8264848494286016135264),(253,70126147164355531113824388),(254,5704802357),(257,468425493705203782),(260,127005673848919),(261,454899300049461268),(263,10773132750418941878276),(264,10773348923201055662084),(265,10773348927599370608644),(276,851279296895164548),(278,15436906601),(282,15089828501747556081668),(283,4169459609948582707241),(284,1324114368627269638),(286,121510062096436),(289,65287897924442826694787205),(290,4169432579004164341805),(295,262470492295739760873408970758),(296,125359224553536),(297,1099002018902040750),(298,37178379937641641206448156),(300,4169450606598088564777),(303,9482729954557101015190),(304,69219157620216931266863156),(306,3651220011893018941833181347282996),(307,972895731106242695),(309,14967087201),(311,15973753022),(312,7932757550916841644097),(314,1328598175166021636),(324,968378385436033177),(325,15089819494548301324294),(326,126458938507470),(327,15369511085),(328,14362771508),(329,32038895677780574146494492),(332,10779834717160981827742390518693961323023272837186),(334,5192841583587911130978055094476820),(335,279807395833728110513388732462),(336,12483674284),(338,4353900032388328071215),(340,7315398701),(342,1035947774888738918),(345,4949492320208892266954423460503590),(359,17247764544),(362,1474677),(365,12953575596),(366,77379738885457812437565624),(367,65289927228424369822941319),(371,13825794191),(379,468426593351049284),(381,981897982156013608),(384,10884056434532395089986),(386,14906752695288235204625),(388,3837251565841264443409),(392,15503728829),(394,106115355779217),(400,119861130412236),(401,508963938873499696),(402,105564995911824),(403,123159329702032),(407,80273342496881),(413,636374933228002652451205709992),(416,1040437629144105110),(417,531476439183843350),(419,32988905898004),(423,64987179224159200287596694),(424,1013428127752904905),(425,70428267821685761735778375),(426,846777897163456660),(431,1013431426019229760),(452,8781690636507039613100),(458,12685000861),(460,103915996954781),(461,7637744768020833730696),(462,106115557138606),(463,106115557081245),(464,1044962122310950983),(466,569519521424225367597751271623),(467,1040449724912705683),(468,3837251556495415623687),(477,968354193227153521),(480,9445746393866841956512),(481,13423149161),(482,105015844151461),(484,12953559214),(488,4169459613796873543697),(495,382843356084346909),(499,12685058222),(501,140750173438133),(504,122105418783588687511167017),(509,1153027619627016352),(512,463924093772177430),(515,12953518240),(516,869298643274047638),(520,101167217868950),(523,101167016542358),(527,262474421489161483201370275844),(528,77378373727307819205763225),(529,3136275284443231625238),(531,64877494984771),(532,103908144218140),(533,9445602263833815384224),(534,108311694327940),(535,109411205955716),(536,116008275722372),(537,14966071376),(540,35062686146509022597587017),(543,34155991781797499349835781),(546,11953868503918762827780),(547,106115020005523),(548,11953940565911451246596),(553,950323299224297492),(554,112163609419908),(555,539803519761609985081052635269),(556,125358017388676),(558,106115557138601),(559,4353940564784773193801),(561,71939609662750368669941926),(565,12027664488512367419398),(566,1044961022799356073),(567,12027736550504854511622),(569,1044962122311262409),(574,8191327264457945718919),(576,963883583378350214),(577,1035941177416278150),(578,968380035106226323),(588,534855084482626408422480551961),(589,69219157579684534620528692),(590,292763115253374996),(591,8707894637619850805385),(593,77379554481080116186833097),(595,68915413050362937269886996),(597,4280131071041754701829),(604,963856092365488181),(605,101165136601139),(606,8449622213886123122823),(607,35062833733975160203681865),(608,1153045214363582679),(609,8302003220902125445140),(610,12684107824),(611,1044962122311327951),(612,15053020595190753755202),(614,112709740839044),(616,15101255870),(617,124808328683708),(619,534855084371945943980223676552),(620,12953493639),(621,436895897461628957),(622,118210721669252),(624,2292174757518618429041629762961436),(629,3726679198787932069917),(631,1153055659790950574),(641,4169450606598088564781),(647,1703885830508994771068798403395588),(650,73753035317191153793925269),(652,106115355779241),(654,1035942826683719814),(657,1076479072627450006),(661,328789163828871193),(663,16040190086),(669,8301845569623179034640),(674,104464745938995),(677,15973728428),(679,1013431426018943123),(680,4899495977),(687,39715047537843505043367509408640041009),(689,1677901829),(690,69823878703367138647023751),(691,468429892288651341),(698,1008916280579440704),(701,810701265549467700),(702,119861130453138),(704,279808000370424893023302664236),(709,50583239688212),(712,51682885550102),(715,869298644079419559),(722,122608969900183),(733,122609909522578),(739,4847775701157388791428572875685954),(741,9445768899768605802656),(742,1783483730917457964),(743,981897982156111924),(746,140752992051357),(747,122608030015634),(748,122607224619151),(752,123314603042287727302688797),(756,508960090515677213),(774,119990241451739539671891972),(775,8818052631170562662417),(776,32040260876468462656102420),(787,4169459613798484017169),(791,1035941177416278159),(792,9445831969406386143404),(794,864795044183654568),(804,56631627399206),(806,15436906723),(810,35062575457030233252995092),(816,6641516992599805034512),(817,287234129043011769866664484884),(822,69822882502617717389164677),(823,119860593524820),(826,1062977070777794724),(829,8560329686181108613286),(831,508966138500735024),(832,35667149065325185773805575),(838,977399330800861350),(840,8560329705972452130985),(843,8781690635959162962118),(854,126455112343654),(859,999917878962077875),(877,131404458860701),(879,117660629925952),(880,604183956373053484374830686225),(881,32947139744644019507281964),(882,4169459613798752854093),(883,15503990991),(884,106114818711702),(888,140750441750688),(889,1639371844329504812),(890,1639370194458083372),(895,130307430383788),(899,1648379043718479918),(900,1648378493358686254),(905,131407076245678),(912,9003056068993060806857),(916,508962288800735305),(917,262470492037476332793191841836),(918,134155184119965),(920,140752924950702),(921,995408780232728640),(945,140752857964701),(946,15906668685),(947,968378385838686361),(950,279805884676485114675465625608),(952,689132665597231132),(969,1031434827666554932),(970,1751936540138848260),(971,436895898602283028),(972,1769950938648330244),(973,1787965337157812228),(974,55617081735402543207481477),(975,1751958533056086060),(976,1823994134176776196),(977,1842008532686258180),(978,9445201396731224834070),(979,21761550277852453192908804),(981,3252489),(982,4279937388216808874004),(983,815235655193903188),(984,3350793),(985,108312969494662),(986,727944410248868925175312482327),(987,8781695141208057897161),(988,3186959),(989,6641476425017444212758),(990,1013431426019131444),(991,7181180969),(992,15033172055),(993,59243416400319521383055493),(994,423372453927411726),(995,14905478176593689428021),(996,604184865318429917036764512392),(997,3318043),(998,3136216737647807332357),(1000,3219749),(1001,3252517),(1002,896317492863058052),(1004,3350821),(1005,40134926082068),(1007,3252519),(1008,8523427187534893187208),(1009,9003051565391419875492),(1010,3350823),(1011,1044962122311188615),(1012,106114214838422),(1013,1783483730447679532),(1014,14352044320389790793794),(1015,1819512527466643500),(1016,1842030525603495980),(1017,33853944744784538091667500),(1018,14905446628856040955950),(1019,8264952076524132671509),(1020,14499618272979467206722),(1021,15302197353),(1022,4280113056093489889316),(1023,262473513872351464558688509956),(1024,810731503327289365),(1026,810733705034899477),(1027,262463238002884740209226858500),(1028,6641476447010697216052),(1030,3219781),(1031,14905446628855839596585),(1032,828760199112368275),(1033,5940558740996196384832),(1036,3252551),(1037,2150158270771006118239079124811820),(1038,3318087),(1040,14942340130748496445506),(1041,60480052568102),(1042,14610298737421724516418),(1043,5922750836580945777829956307550212),(1044,5922750836581683701641048892997672),(1045,486444288650321940),(1046,7969961829224420679827),(1047,1099004217925148829),(1049,8523395679932774531204),(1050,4169450606599229415441),(1051,140752857981121),(1052,270245116378251269),(1053,106114013405334),(1055,292766413117112334),(1056,292188005447612497211935039558),(1057,15369511103),(1058,1004420928095289396),(1059,3187055),(1060,15369748673),(1061,963854443031330902),(1063,756685010740740136),(1065,3285357),(1066,140753529069758),(1068,15168323765),(1069,17181565118),(1071,80273342496852),(1072,1076464776895651990),(1074,1153055660328059089),(1075,80273342496880),(1076,963850593599782998),(1077,19275956037725488262696616445012508678),(1078,4280027468456700321821),(1079,1008886589873487968),(1080,810728206269186100),(1083,123709890871380),(1087,1013431976714764496),(1088,7932910683750807928884),(1095,15973753047),(1096,35667591764660558150385714),(1099,15053034108739421585474),(1103,756683909819277361),(1104,131407076245671),(1112,1076480171736342663),(1114,60755311558116503454924933),(1118,707149264137011284),(1119,508946894631018513),(1126,9003042556543501893796),(1127,68009751991577410062631048),(1129,972895730905170070),(1130,30226134187202777844858884),(1131,59380540940324),(1132,617050328923709508),(1133,124807321944214),(1134,1153047413453602973),(1135,1153043564827664539),(1136,122059683774607),(1137,382846103252607001),(1138,32946918338680239438708780),(1139,3984965149814021595204),(1141,443746983879400091072975632908191170854953),(1142,126459139391593),(1146,3984965149811403989012),(1154,262472305979671133941301526556),(1158,94569342640278),(1161,117659824619572),(1166,9445723870369737457821),(1169,4169401049959085973511),(1177,123615321566895229081010180),(1180,35062686146492527439945764),(1182,3837377668281373466665),(1184,19275956037725488262696618093675855876),(1186,123709889871900),(1187,1153055660863660094),(1189,1153047413789147293),(1190,53332488618063),(1191,1031437028099858577),(1192,968372886065676340),(1193,864775245390053404),(1195,3726625148993387438105),(1202,47831507476487),(1209,8523409194026299236500),(1215,1040455223679312073),(1220,7342335626572550955109),(1222,120410953269398),(1223,62128246136905),(1224,6612357717889013334045957464637512),(1226,60453559790618005377974404),(1230,125906229338245),(1231,463922444504809545),(1232,14905446628856040898589),(1233,8265145763751085457574),(1234,104465954152598),(1235,6936804533563372576901),(1236,531476438915391510),(1237,69823140833611887920095368),(1238,53332152991769),(1239,382838957635182617),(1240,972895731106570438),(1241,4706068738714299257254844950519860),(1242,46732801155094),(1243,1076464776492998806),(1244,1044928033289609351),(1245,1013428127551529110),(1246,4353927054535982620742),(1247,134155184119996),(1248,8191322753158112985223),(1249,13540387581146570522690),(1250,14765531317),(1251,32039670540121858879045636),(1252,508967237945262128),(1253,977365238222078024),(1254,64987179143083960426365063),(1255,7181500496),(1256,64877293658137),(1258,101715093749800),(1259,454892702778163205),(1260,35062686146495275748982789),(1261,110016271317446433922424869),(1262,8560329705974398525606),(1263,8523364151435908554902),(1264,495452590638293065),(1265,35062686146509019644370949),(1266,1013428127148482695),(1267,134155519885500),(1268,3800484189480675614761),(1269,3837377684775725506565),(1270,6510305365),(1271,414377898519330836),(1272,968384434159108228),(1273,101167016362047),(1274,123314344747336099095494722),(1275,70124818809616195195641989),(1276,262473514794756239832910438404),(1277,53332488593477),(1278,102815881281686),(1279,3837377684775725768740),(1280,981897982156210240),(1281,12818325552),(1282,101715093651496),(1283,67103352950441689882894468),(1284,8560262140434176327816),(1285,262470492295739762522475274265),(1286,65289927305009754555990068),(1287,35738154803237),(1288,35737685041172),(1289,12953321625),(1290,1071984270166769833),(1291,101167217746068),(1292,69521425968616984666554568),(1293,1564844),(1294,12147990681),(1295,14647043593583743614985),(1296,7895931627206777421888),(1297,77374979080490209713233961),(1298,140752253845613),(1299,116010826121366),(1300,522464290582978580),(1301,454910297112125460),(1302,140752589332637),(1303,40133852299281),(1304,140753327849651),(1305,8560158544446727987336),(1306,9445602261634255134873),(1307,1153055660864807109),(1308,3394583752918373408805),(1309,65289410679057909309161617),(1310,62126769537041),(1311,65288783381671362859958405),(1312,109963243233332),(1313,4169459613796068098093),(1314,900803498021822473),(1315,106113073053720),(1316,2150190453584585897409895756611588),(1317,1013429776953188485),(1318,140753864597692),(1319,8302012213254752632884),(1320,1044962122512646325),(1321,103908211408944),(1322,1044961022799618212),(1323,999917328870744217),(1324,6198808653876867432469),(1325,134155586912443),(1326,414377900130246676),(1327,14905446628855504044078),(1328,3837377660034230853670),(1329,4169419053361002782758),(1330,1044962119156859049),(1331,15089945617330784911409),(1332,4280059003001081602077),(1333,436895898602479645),(1334,1044962119492403369),(1335,851235858467405865),(1336,8412616123095850721344),(1337,62128917282889),(1339,10133643272),(1340,62128917299217),(1341,11275149415),(1342,810733700538114069),(1343,14026547292),(1344,77379369693822225245184041),(1345,126457260343401),(1346,1099002568590942386),(1347,8412616116498780954676),(1348,10133643284),(1349,35737685065757),(1350,1098981675520925860),(1351,2150098845719631868374422348939268),(1352,4169401049959085973529),(1353,727944410248868925175312482310),(1354,15973728319),(1355,38552155635221291162852649183992840344),(1356,4169419070955336572998),(1357,4169419059958408093734),(1358,140752388235471),(1359,9002839869819446468756),(1360,382835108740366361),(1361,71333560125763489279221905),(1362,6641530481409864146996),(1363,900799097895395409),(1364,64987511342119767568736308),(1365,8523427210625778286761),(1366,4280081520999218651204),(1367,53332622876701),(1368,463926291520200745),(1369,14966071388),(1370,3837251556495415607321),(1371,69217792390006043381538838),(1372,3651220011893018919315183210430516),(1373,1153027620096835753),(1374,29138736037907),(1376,1040437078246555688),(1377,4543769842966944693432111093366920),(1378,106114952462388),(1379,62128917159965),(1380,15973728443),(1381,35738289037353),(1383,35738154770449),(1384,1040435979876712583),(1385,127008962560169),(1386,3837251556495415623705),(1387,4353927054535982473286),(1388,262471399174598936929398964252),(1389,1867893),(1390,71637267518359673010102420),(1391,157908300264026684373581145366796356141092),(1392,127558852591791),(1393,1044962122512515238),(1394,22541934731269),(1395,29139809804293),(1396,118761685827731),(1397,15101255873),(1398,77379665161529161589956756),(1399,35667481111223211886567503),(1400,15369625793),(1401,68916151280401209981665300),(1403,109413756452999),(1404,8043721778971679006760),(1405,569517707998579925212902785177),(1406,604180027954741832651149353093),(1407,53332421566493),(1408,274854124593013465284138573829),(1409,65289410679057909577621637),(1410,1071983720075149383),(1411,1040455769877504071),(1412,287234733948715494193385209865),(1413,6087948021261535060036),(1414,7969822190145161576581),(1415,4169432575156343152648),(1416,35738289086493),(1417,269902968529932455462302138396),(1418,62126769537065),(1419,4503227309701703632106578493849638),(1420,106115221569702),(1421,1040453573069488295),(1422,126457259827241),(1423,463918595878494230),(1424,1044962122310688903),(1425,905316443633033328),(1426,1071983720276738214),(1427,1040457421494321204),(1428,73753035317191151377784965),(1429,67103500542408130997485714),(1430,157908964938879227842099293584634570416134),(1431,999917328065257639),(1432,140750240489647),(1433,32988906012692),(1434,1013428677844189334),(1435,531476438914899987),(1436,19275956131821324398311097262049443868),(1437,508966136420106257),(1438,15301681193),(1439,1040432680938946695),(1441,17181425775),(1442,131403989008559),(1443,140749837844655),(1444,101167217893526),(1445,4353927054535982620710),(1446,1013428677844287638),(1447,101166211055679),(1448,14899724399),(1449,14899077183),(1450,79169199677481),(1451,1040447525889581191),(1452,12684107838),(1453,463926292795432998),(1454,684626311486185496),(1455,12953493654),(1457,207993875794555023565875363844),(1458,127006345175209),(1459,131407076188334),(1460,1040449725517078681),(1461,864770297587703849),(1463,1013428127752855750),(1465,8523211006505032679557),(1466,62126769553425),(1468,125356406022196),(1469,15302459497),(1470,15301681236),(1472,7785354754355667026052),(1473,15302295669),(1474,756688860172288040),(1475,810732055700734004),(1477,4169432557562009690129),(1479,9002857885867424759941),(1480,14315051745353585434628),(1481,58830852202569),(1482,3726656680789190877209),(1483,4169432588350818648072),(1484,46731190542344),(1485,62128917225549),(1486,130307430523045),(1487,70126220901793330300764310),(1490,123314603042287727034376258),(1491,17181688001),(1493,8523395679382683590806),(1494,15973753054),(1497,995401077208121372),(1498,53332018856013),(1500,140751247286460),(1503,522470889196527684),(1505,981902380337037398),(1506,5704458259),(1508,1098984424568430756),(1509,130307430523052),(1512,9002857884217955745829),(1516,8818052631172441571373),(1517,32038784983802034472189980),(1518,4353900032388126400519),(1519,3837377657284981891077),(1522,972895731106570441),(1524,129757137608861),(1525,515045322516465967765447049350),(1526,14899749054),(1528,4362461201),(1529,1787975785739788313),(1531,6510215247),(1532,123314603042287727034359874),(1533,4169450606598088564753),(1534,495453140528439366),(1535,1324083581899038729),(1537,134156257861820),(1540,54429382639636),(1542,2271892346101135253292025345753104),(1545,4353900032388327940143),(1547,1098984424568430740),(1548,1098981675319459988),(1550,46731995848709),(1551,52231164887063),(1552,1008928926910218396),(1556,99516943638678),(1557,4353900032388127006799),(1558,130856783241367),(1561,972895731106521223),(1563,4280131071041889673284),(1564,12953493668),(1565,6510313551),(1568,906206264896267624863181963310),(1569,17614157431096058850378155918396276740),(1570,14831853662),(1571,122059683848382),(1572,99517346291862),(1573,17247895616),(1574,3726625148993387438100),(1575,999917328870326343),(1577,70126220933327874010955926),(1578,119860593524848),(1580,8523395679932774949014),(1581,70126110225834137407783044),(1582,8560262142083443769477),(1583,70126110225837986101665990),(1585,131407076245695),(1586,140752925212878),(1587,7969916788280344584325),(1588,999917878962102407),(1590,66498484090639526938181777),(1591,7895909072374262341653),(1593,468427692862677060),(1595,7785381955),(1597,7933050321730756821124),(1599,8560118005452541853745),(1601,17181819052),(1603,120411020517574),(1604,5922750837791199965689772211765252),(1606,119861130453143),(1607,53332622778385),(1609,60754721230774898969837608),(1610,65289410679069454651039877),(1613,3837377677628094857224),(1614,1013428677843796115),(1615,999917878962176153),(1617,131404995559591),(1618,15973490878),(1619,62128917299273),(1621,7969961822626411495577),(1623,7785431306752970793092),(1624,6510313559),(1625,62128917282833),(1626,810683670544654377),(1627,122602056753181),(1628,35063018201414797586178116),(1631,62870636653085369849487496),(1633,869298643205947420),(1635,6198813158030546354216),(1636,6510272592),(1637,6678478045741919027240),(1639,9002520071909268791313),(1640,7121199905710507622416),(1641,8486358059002610696360),(1644,77380255335743431747502253),(1645,10810269458237556883522),(1647,454914145604149268),(1648,4280153591239049781284),(1650,65289927187903518518485139),(1651,46731190542358),(1652,29139004497942),(1653,436895897662758932),(1654,436895897662758937),(1657,134156258123996),(1658,61576208130069),(1661,508966138500735047),(1663,382841706011574301),(1664,328801260268757000),(1665,8560068465856640852101),(1670,1031425481885646996),(1672,123709488152729),(1673,73752924623204365970473093),(1674,65289410679057909309161607),(1675,16040902799),(1676,62128917241929),(1678,134155519623325),(1679,292763115857453076),(1681,1099004217925411004),(1682,972895731106570390),(1683,4021858607171692167176),(1684,35738288988177),(1686,999917878962176135),(1688,40133852315665),(1690,8523413684433733386406),(1694,4381478367606713826228097866858628),(1695,69218973103238798703640712),(1697,22541666254865),(1700,109957673000977),(1701,14831853648),(1703,65289669010057028514816133),(1705,4169459613797343305769),(1707,9445746396616225054880),(1708,70124486754715918436475046),(1711,1099008066551513245),(1712,828760198037905456),(1713,120411020517526),(1716,31434469625427112065409032),(1719,806208109000695828),(1720,12818325564),(1721,101166211055763),(1722,134156257820765),(1723,1031430430090764457),(1728,1013428127752831126),(1730,1013431976714698912),(1732,70124486732196270763475077),(1736,127006546477225),(1737,140752253198397),(1738,2292184663457042605729569818902594),(1742,999917878961578119),(1744,15089914069593136472110),(1745,2150165702038314504837535380291612),(1746,1949889),(1747,1581167),(1748,7120974694389434302502),(1750,7969961819876021706900),(1753,454907547729051716),(1756,5838675976),(1757,6510329933),(1759,262463237744553761983627837444),(1760,35667149065323534828748807),(1762,531476438915366919),(1763,8412679160296561352741),(1765,66498963705999737574629509),(1766,178283314408939000453610389508),(1767,19275834343267866352692088810019897350),(1769,32038674249289998237229062),(1770,4169459613798484222000),(1772,1008926177124515936),(1775,77378373754336014173970577),(1776,122060287959187),(1777,85765463941141),(1779,99517547618454),(1780,968389931314954393),(1781,8707908163811694452869),(1783,5838675988),(1784,864795044384989340),(1785,14647012045846229434372),(1787,64987179116064012466552977),(1793,414377899526103069),(1797,18777495598732707710884520403325591601),(1799,968375086901149849),(1801,7969822190145161552008),(1803,1103503968926482582),(1804,53332018855965),(1812,134702926594214),(1813,7969961814928219381896),(1815,130856782405680),(1816,534850246823776878918754173062),(1817,4280113054993776877613),(1818,47833655091225),(1819,70125630574459423940616337),(1820,7342313103625336520777),(1822,8191327264456402321558),(1823,1639370194458222636),(1824,2150190453584401461496005454520324),(1825,1472713363241877508),(1829,97868078956694),(1833,3837283095438514528281),(1835,508942496182009897),(1836,508942496182009901),(1837,508967238012370989),(1843,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2058830 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2014171866101d5 0x132c4a785010e26 0x345c43d8911090e 0x281a08bc23d164e) (w 0x21140da84af0132 0x161c2c28435022e 0x98424d85690af2 0x42414885dd047a)) (q (w 0x1d5c667887b1222 0x6a448f879305aa 0x37841974117805a 0x42414880991b3a) (w 0x1e4c3ab8ccf10f6 0x2392130c1a9123e 0x1c7c2a085390552 0x1704477830b1aa6))) (q (q (w 0x12bc25b81b50da2 0x49c084864f1216 0x9840d4891f0f26 0x29fc130c291108a) (w 0xb544888585086a 0x169c22d86848583 0x1c8a1b4c5690e6a 0x98452b85330abe)) (q (w 0x15dc0cf8871089e 0xb42438477036a 0xb042f388b9022e 0x247c3c9884506d2) (w 0x49c59389190eba 0x244414881a90212 0xe54333877a8937 0x155438882611366)))) (q (q (q (w 0x22e424d8c870b9e 0x21141b482c10bce 0x244414881270212 0x1e4c3ab8ccf10f6) (w 0x2c9c48c875d123e 0x98608b802d0352 0x253c3898df10ef5 0x45c13084cb0dee)) (q (w 0x1d5c667887b005a 0x2c9c48f879307ee 0x14ec402402d8352 0x252c2ee858716ea) (w 0xbb425183690782 0x1e3430b83e118c6 0xb448a888f09a2 0x244414881270212))) (q (q (w 0x1d7448f879305aa 0xb60d48b271232 0x1a72084c091095d 0x58412080c50abe) (w 0x11d433e848702be 0xc2c47786cf0522 0x1e2c5ec8bda818b 0x10141f083e307ca)) (q (w 0x24440b4811f0806 0xb448b81a91236 0x126422684dc822f 0x21142ce85a1122a) (w 0x226c06281170c2e 0x5741488475028a 0x57414840c58522 0x20343768444822f))))) (q (q (q (q (w 0x2f143d48ce10cba 0x1a046e680890006 0x191c3ae816d0ac6 0x245c0a284871216) (w 0x6a406289191706 0xc1c01681171136 0x2f6a001c30b061e 0xe4471987ef0236)) (q (w 0x101415281690d02 0x45c44d80030806 0x31448c875d0c8e 0x6a448d890b028a) (w 0xe0168b83122e 0x21744888bf311dd 0x24643db87090d9e 0x191432387010a1a))) (q (q (w 0x1bbc719871f0e4a 0x992062c90b050a 0x2f6c0d385e10646 0x2e6c48d890b0fe2) (w 0xe440b2891107ca 0xf842688915018a 0x245c5c184050806 0x31614881a9005a)) (q (w 0x8bc38b81ad04f9 0x1d743238689137a 0x129422d84751232 0x6a44228a0d0b5e) (w 0xa440168b83122e 0x23bc05282f30006 0x46e187887b0616 0xa642218717186d)))) (q (q (q (w 0xe4c39d856d138e 0x9940d38bdb072e 0x1d743238c2b0d02 0xa442c6891b1216) (w 0x24445c18917090e 0xc1c0d4802d02ca 0x1eda093c0c505fa 0x16bc2698bb90efa)) (q (w 0x6b623a86cf1356 0x2454130c6170519 0x6b448c827d824e 0x46c26584df0ab6) (w 0x23bc05280030522 0x314187887b0616 0x19f413e41ad8756 0x9f626f84cb0522))) (q (q (w 0x2d5c4d5844d0861 0x156c13e891908ea 0x21ec18588ef014a 0x6b42bc80c5061e) (w 0x1c2c3db427d8522 0x2e6c09389190d9e 0x9f42e789bb122a 0xa440d687430aee)) (q (w 0xc2c47780031222 0x6e40d84127818a 0x3ac0778395016e 0x1554470871104ca) (w 0x1d1c2bb85cf0a0e 0x2e0c422811b0f16 0x2941798911005a 0xc3c43d830b11de)))))) (q (q (q (q (q (w 0x46e14884d1122a 0x345c1778b57019d 0x132c05280b901d6 0x20143cb41ad8ab6) (w 0xb9c4d141b99172 0x2e40d680eb0f16 0xf8405285690372 0x6b62ad84cb122a)) (q (w 0x18a429c85df01b9 0x246c48586010c56 0x2ff448c40dd9736 0x116c23a870104cb) (w 0x6b406e85af0f16 0x134448a8b9b0236 0x23bc09383ff07c2 0xbf4187830b10f6))) (q (q (w 0x59406282f3060e 0xa4401689170352 0x28da062c0031222 0x1cfc2cf84af09f6) (w 0x16ac4c489188237 0x245c0d489df1552 0xc14885b5005a 0x6b611e8864824f)) (q (w 0x46a13ec09d195d 0xb4148877d035a 0x11d4132411b8e7e 0x9f408d85ad08b6) (w 0x49c2bc85770b9e 0x245c0d487010a46 0xc14885b5005a 0xc3c52980f28237)))) (q (q (q (w 0x1c6420141278a92 0x38c445c85e70c5a 0x1d744de812710f6 0x11d423b827d1232) (w 0x1cfc2bc83e108b6 0x6a42d4878b0b5a 0xa442da802d122e 0x226c08d80031222)) (q (w 0xc1c06e411b818a 0xeac1ff840507ca 0x12bc27d84f90ef6 0x1cfc42289110b6a) (w 0x15e413e811b0b3e 0x376062889b0522 0x21ec3bd830f0989 0x37411e855b09ea))) (q (q (w 0xa4408d88450e7e 0x21ec3308e3081bb 0x18ac55785491172 0x180406e85ab08ee) (w 0xc48884870236 0xa44062889b0b6a 0x1ef417681a081bb 0x13443c689bb169a)) (q (w 0x16d406e8915111e 0xc14880c51136 0xc6c20986308007 0x12bc22c84571606) (w 0x3160ee83d50aaa 0x1cfc0168d4b03ed 0x116444084d681bb 0x21ec2a480dd026e))))) (q (q (q (q (w 0xb42e781b5018a 0x9f42da85770e7e 0x7741ea82910af2 0x12ba062c0031212) (w 0x13ec27a813718f6 0x3142fe877b15ba 0x242401683d503ba 0x9f42da873f0006)) (q (w 0x34f2062c2910af2 0x1e5a06ec5791102 0x1dda08dc189021e 0x17fc0c8840b0826) (w 0x113401f804301e2 0x14cc2a484af10f6 0x37408d85a30c5a 0x15a439f80031212))) (q (q (w 0x9f42da86210aee 0x31445c85e70af2 0x1ba206ec2911222 0x79c404411b82ba) (w 0x31445c85e701ba 0x31648880031212 0x37648885690371 0x300c46f81c105b5)) (q (w 0x43c300878f17da 0x21ec2c3862903c2 0x15a45c1862d0a92 0x31406e890907aa) (w 0x244401680030e7e 0x177439641a18522 0x242406280dd0342 0x2424562873f0006)))) (q (q (q (w 0x2f942e740c58006 0xc0f5890881bb 0x31406e82908343 0x6b6643829081bb) (w 0x6b423a884518c9 0x37606e84d50522 0xf4c37e8c450ef1 0x319416d8601035b)) (q (w 0x1d744de87010f0e 0x6a422d84751232 0xc484802d122e 0x68448a82910996) (w 0x7063008c648373 0x1b540528a7910f5 0x1de427a84ad095e 0x22e421485fd1772))) (q (q (w 0x132c00181c1155e 0x374488802d0372 0x21ea0e0c1a1122a 0x1c7c2a482f31bbe) (w 0xb6c65287010e3a 0x17f43bc86eb0dfa 0x180455783111172 0x24240d481c10b4e)) (q (w 0xa4448880c50006 0x3740dc81a1122a 0x31600189090f1e 0xb6c30081ad1089) (w 0x1c043c78ca50f0a 0x1d7432389ed0532 0x163448d890b1232 0xb448b81a9090e))))))) (q (q (q (q (q (q (w 0x68448a80031212 0x2cb206ec2911222 0x2fcc0b4816f0296 0x784576810f178a) (w 0x2fa443d88250dd6 0x22e42ee85490a72 0x242c55786290c56 0x1e3c5c184871236)) (q (w 0x37400189090622 0x245c0d489ed1736 0x24542da889b005a 0xa4406289110342) (w 0x31630080d8805b 0xe48f8003005a 0x11ba016c4371559 0x366248849700a2))) (q (q (w 0xaa432f82ab141d 0x11fc2d540dd9212 0xce40af83728343 0x6b615384028353) (w 0x1e2427782ed0f09 0x70629a8bf68373 0x34320fbca1f1049 0xdf462481330446)) (q (w 0x304c3408dbe847b 0x11b2132c75d0c8e 0x1152146c64b0d9a 0x217a01fc03f09fa) (w 0x1b6214cc15902aa 0x8bc34e869f0c96 0x124c38c845b04b6 0x1b1c12684871ca6)))) (q (q (q (w 0x36e44b442a98106 0x329c4b542c18c2e 0x25d404186010582 0xf601e85048583) (w 0x226436486e11165 0xc6e012844485df 0x16442c787350f69 0x12042928c4686d3)) (q (w 0x51c0a588068727 0x10140b682ff072f 0x51c6f943c187fe 0xf941f1879e8817) (w 0x111623c87e68853 0xddc1d18a1b0215 0xa5c3ad83310c96 0xd62083c1070af2))) (q (q (w 0xe8e19883a306c6 0x1d6c32583c70215 0xe8c083410b8af2 0x1d243ad81030216) (w 0x41e3ad864b0662 0x1d6c19881030e91 0xb0c1ae41038c96 0x42e3ad82230ce6)) (q (w 0x40c08580350541 0x40e198864b020e 0x25a44628a451731 0x10b2083c8fb114e) (w 0x19dc0218515088a 0xcc432582230216 0x219a085c1030eb6 0x20c68042c3865e))))) (q (q (q (q (w 0x111623f87e68747 0x10c3d983c706b9 0x219a1e3c75b085a 0xf1c33b82270776) (w 0x1a6c123810b0542 0x1114081875b0662 0x4a085c64b14a2 0x19dc22883c7950a)) (q (w 0x1d6c198842f044e 0x11ec32584450206 0x1d22081ca510216 0x192c217810b8af2) (w 0x10b623f875b0662 0xf1a22aca7706ed 0x19e422a8a1b0df6 0xcc432583a3086a))) (q (q (w 0x11ec349845b0eb6 0x1b2c4b38083044e 0x1b34483899d1166 0x114446643c78206) (w 0xf1c21644558026 0x1d6c1138454878f 0x11562ae88ce885b 0x2a14216810b0775)) (q (w 0x11fc3ad83310c96 0x11a1ddc3c708f6 0xbbc43943c7827a 0x114433c42ef9146) (w 0xdca22bc75b044e 0xcc41bc8af702c6 0x8d42b8859482c7 0x14dc40588150fda)))) (q (q (q (w 0xec01784490a7e 0x1d7c18583a30a56 0xb6c07f8a9e8077 0xde40b1836f06e6) (w 0xcc4452803b124e 0x25a449d897108b6 0xdf414c83728077 0x23e44ac803b133a)) (q (w 0x1a843ad83310c9e 0x40c34986cd0d96 0x20443ea403b8776 0x58e198899d06fa) (w 0x120426a8c8d0e91 0x192c57b8373046b 0x1a4c365875b0662 0x256a1d1c3bb0206))) (q (q (w 0x23ec45384498fb6 0x31bc45344598002 0x256a240c00108b2 0x447d88a7156a) (w 0x447d89290616 0x126636686cb0d42 0xcc432580650469 0xeec08186cb0eb6)) (q (w 0xec0878458846b 0x1b3434981630776 0x116608186a10d96 0x11641ae83d71435) (w 0x1b2c350875b0902 0xec1dd81630d9a 0x40c349823506ee 0x7fc24c42358662)))))) (q (q (q (q (q (w 0xec1d18379046a 0xeec081869302c6 0x58e00089808077 0xeec01d823592ea) (w 0xd7201dc1030d42 0xe8e3ad822307b2 0xe741c4cb450711 0xde460b8a9f077e)) (q (w 0xeee01d875b0662 0xb6c1ce82231791 0x56459f43d78eb6 0x2b445a283d688b3) (w 0x92434f833106f2 0xf5a240c03b0c96 0x126e1bc89a51692 0xefc1ce83cb0711))) (q (q (w 0x126c07f82c3171e 0xcc41bc83bb0902 0xb0a1c4c03b0eb6 0xcc44ce837d08b2) (w 0xcc454f84168777 0x4d409e82c2877f 0x4f611e83ba826b 0x6ce12383670365)) (q (w 0x68c33c86f90361 0xd5c09a804306ca 0x1a7c38783e706ba 0xb0c113842d0366) (w 0xcc43258a8502c2 0x229a021c03b0eb6 0x2f420d1c8a5006e 0x2314185852b07b6)))) (q (q (q (w 0xdc08f898112b6 0x38d44b441b1821e 0x2a240d881b392b2 0x8f60d1875b0662) (w 0x23e41abc03711f5 0x8f636f823d06cf 0x1b2c35083bb0086 0x10e1c481030d9a)) (q (w 0x10c0af81550479 0x40c36686cb0d42 0x6c422440438712 0xcc40d181b3006e) (w 0x4f20d8c3670dbe 0x42c0d8413d8086 0x1b2c3668389027a 0xcc43ad81030d42))) (q (q (w 0x18e43bd41b38c96 0x2d545b5423d8eea 0x1a7c3c183768777 0x10b416182490893) (w 0x4f40d88a850c3a 0x1b3401d83890086 0x1d6c08186a10d96 0x12060d9864b0662)) (q (w 0x286c216813f0745 0x1344373878d145a 0x6cc24085ad0b7e 0x10c09e81b1150a) (w 0x1b2c366803b0712 0xcc43ad81030d42 0x8a4061403b8c96 0x1dfc0dc877509f2))))) (q (q (q (q (w 0x10e37b87570f06 0x10c34f847f0af9 0x1d241bb8a1b051a 0x1d5c124803b0c96) (w 0x40e11e85b88187 0x19e42dc84f904a5 0x286c14681030452 0x1d5c01d864b07ea)) (q (w 0x9bc2dc413d8dee 0x1d5c32586730d1e 0xaec555413f8dee 0x4f409f81030452) (w 0xec325847f08f2 0x16ba09ec6f70eae 0x40e3ba81030efa 0xadc33c89950199))) (q (q (w 0x61403481030452 0xa3c1ba838d0306 0x34d4365870d0086 0x4f434d8ad30d3e) (w 0x192c0618747066e 0x1bdc3ab82490076 0x1b2c2de4043802e 0x1940ac81610d36)) (q (w 0xb0c124864b0086 0x3364fe82a08087 0x1b343f180350432 0x243410c89b88207) (w 0x13e43bd413d8d9a 0x192c114875703f6 0x1bec032813d0076 0x5c52a82c3002e)))) (q (q (q (w 0xd4066864b0586 0x33616180650492 0x62407480b90285 0xc9430f86370c66) (w 0x1e1c19b82a105e2 0xec50d83770f16 0x17423f8043002e 0x19441d813d00c2)) (q (w 0x33434782c30492 0x11fc3c6861e827f 0x1a3c16187870f16 0xc941634183819a) (w 0x6340a181db037a 0xb0c032805d031e 0x6141b08748830b 0x19ac33484fd0afa))) (q (q (w 0x4f423f803b0c96 0xb0c12480651076 0x19406141858df6 0xc9c01e40c38586) (w 0x50c0ed81df037e 0x1d041b0818f031a 0x1bec0c181850186 0x192c09e80cd027e)) (q (w 0x11e402180170076 0x10e161806500ba 0x7fc4b484991301 0x1bec33886790412) (w 0x2bdc1ba87411436 0x11fc124803b0c96 0x30e01d838d00ca 0x41a066c03b0719)))))))) (q (q (q (q (q (q (q (w 0x41e0fa81b70412 0x41e083878d1461 0x41c07586350ef5 0x2bdc1ba874107ea) (w 0x13ec27c84fd019a 0x5c12480c309e2 0x19402e847908fe 0xec0a082c300c2)) (q (w 0x187c5d340c38086 0x3ba066c41503da 0xc5406680e709ee 0x1e1c20982f0819b) (w 0x1d040a741078e1a 0x19412483ef06ee 0xb044ac413d8586 0xd34177812511f2))) (q (q (w 0x1e2c1e1891305aa 0x19c433c868f03fe 0x1bec09e864b09f2 0xcdc06681070542) (w 0xddc1ba83290e82 0x92401d80c307de 0x17423c847f002e 0x10c161806100ca)) (q (w 0x19cc10c86908087 0x40c3a484fb066e 0x15f43ab86cd0c96 0x92423f80650086) (w 0x239a021c2c3002e 0xcdc1e2405d8876 0x30e37e81ee80c3 0x89c1ac8335065d)))) (q (q (q (w 0x28aa066c3550eb6 0x1f5c3ca81150ade 0x40e03980790f9e 0x17ec3ab878d0371) (w 0xaa43418918820f 0x2fcc2e6413d8e02 0x60e485891b027f 0x7fc37587570cf1)) (q (w 0x211c3844185922e 0xf020d8c2130f9e 0x1c7c16b81b10556 0x246c48c864b030a) (w 0xc2c55a8ad51216 0x10f421a8c9b122e 0x1b0c24a85370926 0x185c71741858106))) (q (q (w 0x19d4375871f0e02 0x24540c2867d0dae 0x124c5488917086a 0x93448984871936) (w 0x1b0c55a81ff0106 0x122409e40838616 0x60a09ec71f0e4a 0x2ad4041813d055e)) (q (w 0x226c361830b15aa 0x4f63ab8d228107 0x17620c1c6451609 0x29ec356418585d6) (w 0x5263c781488363 0x3020d9c15d1095 0xfb408240c18c26 0x6f63ab8720820b))))) (q (q (q (q (w 0x20b20dfc52d11c1 0x187454e41ef8af2 0x7ee1f683d683eb 0x2bba109c5fd1239) (w 0x1af464d42298ec2 0x94e3a884be847b 0xb7a137c6dd0dc5 0x18743c2428f82b2)) (q (w 0xaee360843e8553 0x2ba160c7690675 0x10ec00340af8d52 0xb563a989d8800f) (w 0x368a16bc4270c19 0x1d5441442df89c6 0xbbe3a989e285d7 0x1a02178c6c10ed9))) (q (q (w 0x49414e43158d4a 0xc9612686e0853b 0x33a132c6a504c9 0x3a607880e905c2) (w 0xfa416d85191ab1 0xb0a170c24116ca 0xdc4b643278026 0x2ed219dc979066b)) (q (w 0x1c4c2a543618a7a 0xdba1c4c2970536 0x24a21d1c37905b6 0x27721e0c927006e) (w 0xab21e2c64b0d96 0xdc4b743d78aba 0xf5e2ab83d687d3 0x9821f6c26f0e39)))) (q (q (q (w 0xdc4bd84138996 0xab430a8d84882b 0x78c2fd83d7082a 0x9821ebc03712f6) (w 0xdc4bd83d709aa 0xfa44bd43d792de 0x18ea209c41307d3 0x104c156861503ea)) (q (w 0x1e341f485fb0982 0x104e0928a2e855b 0x5bc0928a2d1231 0x22b43c6896100fe) (w 0xfa42d8896f0b66 0xab61eb888d055a 0x33221ebc16106ed 0xa6c18f44158a92))) (q (q (w 0xb64345431f852e 0x7d432042d385a6 0xe961d2805683eb 0x90a213c1251455) (w 0x13e462f4243813a 0x146413d443d895a 0x10fe1c2821d1aee 0x362223cc5b518b1)) (q (w 0x4cc3ea409f813e 0x93a240c3310276 0x162c2c3856d0ade 0x56c2da8d148913) (w 0x16cc0ab8c9c8933 0x1d2c3528c368937 0xf4e1e98cd88947 0x162c51584ed138d)))))) (q (q (q (q (q (w 0x18042bd44a58876 0xc487878f0372 0x1774539891e8953 0x12a6001890f0952) (w 0x284a256c1e71475 0x394c44d84b183ce 0x24542a189110876 0xc48786bb03d6)) (q (w 0x1cec12a8176897f 0x1d7432387050b02 0x206427580f911d6 0x132441289c70f46) (w 0x2a645df8513094a 0x1bb437789110876 0xaec12c8d5300ea 0x242c48d854305e2))) (q (q (w 0x1d2c001890f0d76 0x3e618582910b1a 0x1d40c4810f0949 0xa4203ac06b00f6) (w 0x43c0dd407b9a22 0x14dc03580750312 0x1ec22d8491047a 0x10ec527815d03d2)) (q (w 0x1aec327891b0106 0xa443a58003121e 0x12fc48480f9122a 0x10ec45f40759222) (w 0x243c03a887b1222 0x1fb45c840758006 0x1c14118868681f3 0x6ee5a28cd282ef)))) (q (q (q (w 0x38c212ac73f0749 0x16b415dc4770146 0xe9610b866c85e3 0x2ae36682190155) (w 0x12fe34b87830b5d 0x1e72260c5dd14e5 0x12fc23f8871012e 0xbcc187887b1226)) (q (w 0x1d1451380450806 0x247c1ba83e10672 0xdcc5bc87e91212 0xe9404544c58482) (w 0xa34262408b8482 0x37aa022c0450116 0xae424f80a90072 0x2ac13d87e10632))) (q (q (w 0x1b340328a6d0432 0x244201cc24115a6 0x1eec44d408b950e 0x1140a2809b012e) (w 0x45c44d40a9921e 0x9e418c887b1a62 0x2ae02281450482 0x2a45c3816d1135)) (q (w 0x243c0a280ab00d6 0x1ac0b640a9808a 0x6a40b082708157 0x58414841178522) (w 0x24246c8833910e2 0x2a410b891f022e 0x1e2a054c0450482 0xa8469a870d0b4a))))) (q (q (q (q (w 0x286c0868745066e 0x2a602282410152 0x5b4201806b18fd 0x2c64086890907c2) (w 0x2e1c438889b0672 0x1b3c2b28a6d074a 0x1140a280390152 0x11d45cf40398482)) (q (w 0x1fbc08a8910808b 0x242c48d830705fa 0x375426889148153 0x1c34150838f0152) (w 0x5b403981690e02 0x152c2d28a148153 0x29941bb81450152 0x281444d82411436))) (q (q (w 0xe41bf8909049a 0x100a054c003121e 0x1fc18780df039a 0x21ec03fc5471a62) (w 0x226c12080a91a06 0xdfc484824d140a 0x2a6001890f0072 0x1c2437785370e49)) (q (w 0x100c42e8e6707ca 0x19f4485891b0816 0x24241268a051136 0xc487803906fe) (w 0x43650184d081bf 0x242406f8dd5122a 0xc487803906fe 0x17743a0877a81bf)))) (q (q (q (w 0x244450d800706ee 0xc4878241058e 0x45601c827304ee 0x197c543848f0a1d) (w 0x2cc08a86eb0e3a 0x83c1d589a11172 0x1e8473387cf07fe 0x52c0a3840b0f2a)) (q (w 0x1fc43d8b831216 0x281444d8003121e 0x514054891b049a 0x7406f82fd060e) (w 0xe41bf8909122e 0x146c3e24117923e 0x399c38483ff0a2e 0x102c08b885d0fd6))) (q (q (w 0x246c06f830705fa 0x281444d867d1216 0xe41bf8909049a 0x37e48b891f003a) (w 0x197c3758b590229 0x745c1820f1cce 0x2f1450f8103150e 0x29f4059890b02da)) (q (w 0x37c05481691222 0x245c48f807f10f6 0xdfc4848003121e 0xe41268a051136) (w 0x244454380dd1236 0x245c1bf80031706 0xaac58440a98072 0xc1c37784050e4a))))))) (q (q (q (q (q (q (w 0x74417b80c681bb 0x100c07b81d505fa 0x31e3dc84290f2a 0x329c63986051885) (w 0x134448a85430c5a 0x1f3c107865f0dda 0x5a4485891b018e 0x2e0c0b680dd00e6)) (q (w 0xd9404580c7922e 0x1fc00e80df0152 0x2424001890f123e 0x934502889b06fe) (w 0x1424237408b8072 0xa2c2498497103e 0x1cd464440a982ce 0x5bc51580790206))) (q (q (w 0x2a60a580a880f3 0x1c6c6d981150741 0x2dc201865f0dd6 0x191453e887b1436) (w 0xeac0b681031912 0x2a406383e107fe 0x1e4091867d0b1a 0x24444858b83150e)) (q (w 0x245c03f808b12a2 0x242448f8003121e 0xe4502889b06fe 0x374107407f849a) (w 0x2a40b6810300fe 0x19f448580790246 0x2a1c5c189170b1a 0x2424487891f1222)))) (q (q (q (w 0xe4502889b06fe 0xdda01cc003049a 0x1a4452d807f8b46 0x11b43ab8a1b14ca) (w 0xe43258ad30d9a 0xc52089130482 0x22e52d82a08073 0x2452054c003121d)) (q (w 0x31e0f587570952 0x244405480831212 0x23bc48f8075122e 0x2c6c2d740dd8072) (w 0x37c689884481bf 0x20ec1a08741044a 0x192c1c086e91bd2 0x23bc48f8075122e))) (q (q (w 0xa4406e815d0072 0x1c04219878a81ef 0x2a436485431aa6 0x23bc07b8909123e) (w 0x1a5414440f78072 0x34445a687470f16 0x3dc48a8a4f0c2e 0x2a436480dd02ba)) (q (w 0x37601c88ef0522 0x243c3c58701046d 0x247c484830b0006 0x16c4041890e81ef) (w 0x20cc07b8915149e 0x2fc14880dd12a2 0x247c484803911de 0x245465380a8817f))))) (q (q (q (q (w 0xa4405f86010c2e 0x1d448b80c7123e 0x244401c88ef123e 0x23bc65a840280eb) (w 0x1d41f083ef1212 0x297455c40398072 0x1ef42fd8507100a 0xc487874d0bba)) (q (w 0x5b40a5828a80eb 0x13244128a1f02de 0x16d417840a9978a 0x982063c15d017f) (w 0xe4447807b0a4e 0x1c04417854a80f7 0x2a645438d950eae 0x150c219890b0922))) (q (q (w 0xe40b58915123e 0x71206ec003121e 0x1dec43d82c503b6 0xfcc1ee8127034a) (w 0x5ac3c5854b07c2 0x150c31685dd0072 0x245448f8003121e 0x354c502837081ef)) (q (w 0x6e407b87010efe 0x16bc39f87470af2 0x57406e845b131a 0x10cc0e0836113da) (w 0x247c2a1862d0bba 0x5ac489807b122a 0x2a94001890f0072 0x1ec48a85430c5a)))) (q (q (q (w 0xe40b58913123e 0x2a203dc003121e 0x2a64f683610382 0x1b4c4a8836d1a05) (w 0x1cfc3ab887b0b5e 0x6e450d852707a2 0x134413080750e02 0x245430b888f0f1a)) (q (w 0x226c04188ef0152 0x246c001890f00f6 0x5ac489891f1216 0x4dc04a40398072) (w 0x1ee3238b3880eb 0x100c16582d10d15 0x107a041c75d05a6 0xe448840958ac6))) (q (q (w 0x53459b80948073 0x243a04ac609135a 0xe40628003191e 0xe4509890881bb) (w 0x3dc054889a81ef 0x242c48d8003121e 0x31431440039222 0x78445c85e70072)) (q (w 0x2424488800310f6 0x295a001c0dd0072 0x2e407640c59bd2 0x2b1448440dd8ab6) (w 0x3d2001c0030072 0xe654c8a2b08b6 0x3192076c6fd0ef5 0x14a431740f589aa)))))) (q (q (q (q (q (w 0x234408f88b281ef 0x26740d989a48207 0x45e1ce8002822b 0x337a093c12912d1) (w 0xf3c00141678252 0x184c30c8bc282d7 0x1cfc1be83be839b 0x83e05980ea83ab)) (q (w 0x8962488b070e45 0x6ee1f781bb1949 0x25d207ac61b01e9 0x130c1304273806e) (w 0xa4627f8c5484ef 0x2602162c14519d1 0x42416142cb84e6 0x4262da83a708ea))) (q (q (w 0x90c0c480910585 0x339424c82c285a3 0x142c31642d3992a 0xd0661d861085e3) (w 0xb4e1c385b505a5 0x300c41b85d30521 0xfdc62589bf1092 0x27145ce83548523)) (q (w 0x46a1d0c3cf1806 0xb2c08dc0030662 0xf3e0008974874b 0x5840af8ab70585) (w 0xcc41bc812f028a 0x22cc0d8823503f6 0x165c21f44338076 0x10ce21980e30da2)))) (q (q (q (w 0xf341ce840f152d 0x6a411a439d86f2 0x2c8c51983a2846b 0x103e1988379046a) (w 0x86c4d389f703e1 0x26040af8b5e887f 0x10fc16189750002 0x8b41ce840f047e)) (q (w 0xd521cec37905c2 0xde411a8263088e 0x86c61c42358d42 0xa207c00304c7) (w 0x103c161443f89b2 0x117411a440f887e 0xe94219839d081e 0x7a11ac9670006))) (q (q (w 0x10cc11a890704e6 0x259c00183a51166 0x1d5c14842359316 0x7846a188928523) (w 0xca40dd439d920e 0xeac188840d0696 0x36ec37984a68377 0x72c0dd86010522)) (q (w 0x65c4268907067a 0x51c0a580770f2a 0xe74468816902de 0x241c3a7895519ea) (w 0x65e4c588b3046a 0xf1412383c90521 0x1fec0d882731302 0x16aa0cbc967032e))))) (q (q (q (q (w 0x329441d8de91946 0x26040ae85b507de 0x65e4b3819704e6 0x23444c58cb714ad) (w 0x1d1c37441bb83ba 0x25d4165815d0376 0xdfc19c84848377 0xdd40c285ae873b)) (q (w 0x2e0411f847700d2 0x27b426440698586 0x191c22087a31856 0x264c25181470296) (w 0x1a8436886eb02d2 0x85c04f875d058e 0x146415089990176 0xdc41ba83370482))) (q (q (w 0xe7c034801d07de 0xdfc4aa899b020a 0x7841ce8b23024a 0x27e0a289b480d3) (w 0xb14204406980d2 0xfdc6258aba8177 0x23440f8831d0176 0x6ec459897500d2)) (q (w 0x262c4b38235032e 0xa1437940698596 0x95c42887dd0472 0x81c20587991056) (w 0xbcc4c987fb183a 0xf2433e841d0522 0x1bc448389550e62 0x186c62a84df07de)))) (q (q (q (w 0x52413989810396 0x2cca05dc14b028e 0x392c20e83290756 0x2ec14a82e305d2) (w 0x5a41f78ca5028a 0x25d467a83f71896 0x15e457d40bb80d2 0x2c341618339074e)) (q (w 0x5742da8499069e 0x5144d48974820b 0x4144c086090ebe 0x9240d841978702) (w 0x234445a82c3047e 0x2604000856b14d6 0x20ec19c8975020a 0x22cc1c081970dd2))) (q (q (w 0x1a44c589670176 0x1fec170822c8177 0xb0a0cbc3790d42 0x5840af890704c6) (w 0x25d40008981003e 0x259c4598433032e 0x26740cb83ce8377 0x5640aa89810586)) (q (w 0xc5af81bb05a6 0x262c4b380690176 0x2ee0d8800080d3 0xb0a0cbc3790005) (w 0x26020ddc16102be 0x1a6034827315d6 0x8d63af875d12f5 0x230a11cc12513dd))))))))) (q (q (q (q (q (q (q (q (w 0x107a131c8c5006e 0x6d42d742858ae6 0xb162b38c0c8523 0x25a2165c7c112ed) (w 0x13a418d42d38bce 0x26ba170c8d70ffa 0x14842b0431b875a 0xd3e2288012863b)) (q (w 0x190a18ec4f70639 0x17ec3bc43798aba 0x6cc59f832e873b 0xe7e198813b0266) (w 0x24b449389571249 0xf3e1f783d2874b 0x227200fc01f0005 0x17f433743a5874a))) (q (q (w 0x8244ad43d38bea 0xd0e30183428813 0x12cc34e88b10969 0x103e0ab85a8881b) (w 0xc8220fc15b0585 0x4c00b801904e2 0x107c41940138bee 0x9c40ab883284e3)) (q (w 0x107e2fe81b684e3 0x10ce47b843b11f1 0x1032223ca4b18b9 0xc9a02cc05900c6) (w 0x153c2f98063802e 0x6403143278bf2 0x18e0f183788033 0x224a154c70b0551)))) (q (q (q (w 0x174c00c43799a92 0x17d42fe8018881b 0x11762ac801888a3 0x18f46ab86130031) (w 0x75c12a406380c6 0x138c2c0405780ae 0xa12ac71f0e4a 0x330c3bc43cd879a)) (q (w 0x26c2236c5dd0bce 0x10720ebc61d03ae 0x1c74179854919a2 0x14bc073446f8e3e) (w 0x1e8c2058abc890b 0x123e30584c9104a 0x1bdc1ea87fb08dd 0x179c23688b70dd6))) (q (q (w 0x1e3c30d82fb11f2 0x32943808367120e 0x11b61f781490396 0x11b62368ab30395) (w 0xa237c61d05f5 0xdc47c4493971e 0x11b40f588fc8933 0x179c4fd866288db)) (q (w 0x240c45b8a5919da 0x15e4427449f9132 0x2a82253c1bb0522 0x49439b87350caa) (w 0x130e09286628953 0x24ca262c74d093d 0x622269cba50a92 0x11b44784189970a))))) (q (q (q (q (w 0x4e609c800289af 0x136626a861b1431 0xb34508881b0695 0xa26ec3ff080a) (w 0x4745084387870e 0x886110800289d3 0xa10ac2150005 0x2694001435b86b6)) (q (w 0xd661ac800289d7 0xa1e5c3cb0005 0xd54001435d86ba 0x50619e814086ab) (w 0xa0a1c33d0285 0x4ec00141338266 0x13be3ac80028277 0xa278c75b0005))) (q (q (w 0x86c0014385870a 0xdee1bd80028437 0xa1bec37d0005 0xccc00143318662) (w 0x87610e80028667 0xa111c2230005 0xcf41c64227844e 0xf6e1ed8002871b)) (q (w 0xa1ecc3d90005 0x2a3400144f7942e 0xe661cc800289fb 0xa280cb5f0005) (w 0xfac00143e787ce 0x1046208800287d7 0xa282cafd0005 0x30e4001412f825e)))) (q (q (q (w 0x143e60c80028a1b 0xa28ac9c50005 0x332c0014519992a 0x14a63d780028a37) (w 0xa296cd0d0005 0x2674001453b9bce 0x155619e8df08a9f 0xa0ccc1990005)) (q (w 0x30a40014557943a 0x157619e87f68ab3 0x20122afc5cb0005 0x1540014565867a) (w 0x159e19e880080ab 0xa071c0e30005 0xcf416043fb87f6 0x15ae5b980028583))) (q (q (w 0xa104c33d0411 0x216400140e181c2 0x7ee0fd80028af7 0xa1dfc3bf0005) (w 0x115c00143c7878e 0x10b6216800288af 0xa01ec33d0079 0x3340014135826a)) (q (w 0xee01d8002819b 0xa1d1c3a30005 0x45400144818902 0xe7e1cf8002822b) (w 0x10220eac1d50005 0xe84001433d867a 0x110c51489d68007 0x162439c8aa08743)))))) (q (q (q (q (q (w 0x972204c0250046 0xd1a221c6c5061a 0x19d22bec12b0f9a 0x125439e822f06a6) (w 0x10d40ff86eb0e46 0x2cec2a3832504b6 0xc340408b0f0886 0x20612686c3090e)) (q (w 0x1a7212dc1370f85 0x131c3858743004e 0x26ea186c47b0c3a 0xc96268826106ca) (w 0x11721a9c7010a95 0x353c08443658aa6 0x30b4231410988ea 0x110e23a85ad0e16))) (q (q (w 0x24d222ec70b0f15 0x17dc0da446380d2 0x267c4ac45958be2 0x166601d801e8b2f) (w 0x5140dd80ab0385 0x25fc2218b351402 0x185c49284750b62 0xc60a280310157)) (q (w 0x5a408781250ad5 0x249c698887d011a 0xc4478815f028a 0x662018c1bb0156) (w 0xe9436c830d06be 0x121c30b81650cfa 0x2aa046c24d0156 0xec49381250fb6)))) (q (q (q (w 0x2ca43e4408d811a 0xce4532842f0432 0x7da0ccc64b0e82 0xa3472541c38a6e) (w 0x1ca40e141998332 0xe411e856f0ada 0x11fc0cc892d15e6 0x24c44908c5308b6)) (q (w 0x15409284870c2e 0x1a3c4474039924e 0x1b3457985690b5e 0x2b0402a81250072) (w 0x121c018808d11e2 0x24d430b89270156 0x327c0ae81d48063 0x15630b81f48073))) (q (q (w 0x66a046c78f079d 0x80469340ab8eaa 0x4dc09884cc8333 0x70e038825c8337) (w 0x18a429e86051041 0xe7446241d58c5a 0x3a20fac3ab076a 0x6dc26a84cf0ac2)) (q (w 0x4400781370166 0x153c0d940e983b6 0xf6c09c8358836f 0x13c4198835883ef) (w 0x13f41118410851b 0x13c4146813b0366 0x4e40c8428d8756 0xffc1f084ea86bf))))) (q (q (q (q (w 0xdc2146c28d036e 0x24a419881fb036e 0x271c21341b7851a 0x1cdc0bb894083f7) (w 0xd1c1a58201040a 0xa617c802882ef 0x252097c1bb025d 0x2b5c2c7409593a2)) (q (w 0xa36303870308ce 0x6a1cec7f10bc1 0x1443d1401b8f02 0x109e3a787ac879f) (w 0x1c7a217c3650c75 0xecc1838349055e 0x2fc6b1846e855f 0x21e44a7815d0b6a))) (q (q (w 0x329c31588f70a92 0x23ec4838aaf116e 0x119e47c867d0176 0xf6c28782270375) (w 0x5140b489b5021e 0x11be3ab889911f2 0x19941c6851b0a1d 0x286c19c874906e2)) (q (w 0x15e437c875708da 0xf1e11383c6899b 0x26428dc40b136a 0x23cc00e844f0166) (w 0x1334427454f91f2 0xa442b48588899b 0xbec044861d004a 0x11dc145898d02de)))) (q (q (q (w 0x23e43a688f30092 0x1372148c7b111ee 0x15861d583db024a 0x15843bd854f0999) (w 0x1d5c4a7846f0522 0x177c29c8ba5104a 0x18a4315887911ee 0x226453c8ca71736)) (q (w 0x241c05d88fb08ce 0x240c3a68aaf116e 0x23c433e88f911e6 0x185c0dc40bb88da) (w 0x119e1b387570f1a 0x23f22a7c40b0fd5 0x2ee05d856b88ce 0x15ac47b8ca7120d))) (q (q (w 0x6f426382fa8b37 0x1b2c1b384c78c96 0x167605d89010b36 0xdae1b587570e91) (w 0x11d42ce8577131a 0x192c2cd8367078a 0x16ba05dc0bb1202 0x192c300857706d6)) (q (w 0x131a1b5c475078a 0xdae05d836b0d96 0x1bac3bd82c107cd 0x241c1e185430e3a) (w 0x1804380870d0372 0xdac47b864b0176 0xb043bd43c38eae 0xb94150803b0df2))))))) (q (q (q (q (q (q (w 0x18040dc8ac90f16 0x192c34c87570176 0x16cc64f42c18786 0xb06160856a85cb) (w 0x100a1e1ca9516e9 0x182c1ff83611c16 0x2d446ca43c58c0a 0x182c1e2836107c2)) (q (w 0x193c47989030c0a 0x23c401d80bb0c02 0x241c47e854311f2 0xb04350846d08ce) (w 0xd62160c36b11ee 0x14f4248436b821e 0x6b41ff4467886e 0x27245a98402835b))) (q (q (w 0x241c2998af9113e 0x1bdc01e842c898f 0x113c3a18471036a 0x23c42bb873f098e) (w 0x1804160890108da 0x5b444c403d8176 0x12bc0a2806b013a 0x113c263803d0b5a)) (q (w 0x11b447880bb0c02 0xf616089010aee 0x15e401e8c690861 0x143a01ec0bb0c02) (w 0x494278822707b6 0x339c0b488b7021e 0x213c0a288f91132 0xf469685a91bc2)))) (q (q (q (w 0xf464f80bb0c02 0xbc201ec0bb0c02 0x23e445b84c50bce 0x182c28d882485e3) (w 0x333c43c80990166 0x177c2f289070362 0xbc447989030c5a 0x11b447882c111f2)) (q (w 0x16d42d888fd1132 0x113c00e80bb007a 0x26405983c6885b 0x32cc5cd88790986) (w 0x241c22788f91206 0x188c28588f90e9a 0x23f444c82f1085a 0x2ec01e85b50b62))) (q (q (w 0xf1e2a089068167 0x1bdc23782910999 0x241c0d8877b199e 0x18b42f289f50ac2) (w 0xbc424388f31206 0x23c416088f90e9a 0x18142da889908da 0x16c447e80bb0166)) (q (w 0x1aac34440b3807a 0x144036804f181a 0x102c2c2816d0e6a 0x198c091828b13f2) (w 0x1d743a684c9104a 0x2cc31183c700db 0x193c47989030c0a 0x16c447e84870176))))) (q (q (q (q (w 0xf447c85b51132 0x23f2059c2c11202 0x2ec01e85b10c16 0xf43ab80b2807b) (w 0x2ce5398906807b 0x155a0d8c03d11ee 0x1e2c44c83e1078a 0x365445b87010152)) (q (w 0x6c42ef85e50bce 0x240c4838a830a86 0x2ec300864f11e6 0x23dc23688f10582) (w 0x2ec30588f9007a 0xf647c83570ad6 0x23ec05dcd7109a1 0x286a0d8c8f9006e))) (q (q (w 0x13443c687750df2 0x1d5c47c803711f6 0x11b447881b10756 0x1d1c0ba84928363) (w 0x75c2918055109e 0x11f4447878d0936 0xd720bac6150b66 0x17ec01e4291844e)) (q (w 0x15e40af85ae8583 0x15b421b8cda82bf 0x161c2c5802f0422 0x2ca017c1250472) (w 0x6c447e803d0bba 0x4ac72140b391ee 0x2e5c06c856f00a2 0x10dc01684670b16)))) (q (q (q (w 0x1222016c5430eaa 0x12720d8c75500b6 0x115c33c812903fe 0x17fc42784ff09f2) (w 0x358c6348de10e86 0x23e42da815d193e 0x1d5c1b388b70166 0x2e6c33142f1807a)) (q (w 0xbc444c8a59120e 0x240c55786010a16 0xf447c874d0bba 0x177431688b70c42) (w 0xa4442742f1807a 0xbec0f786b708fa 0x17f41ed85b5036a 0x2cc01e83670bea))) (q (q (w 0xf21aec13909e2 0x31c44c426b84d6 0x2e6c2a484c310f2 0x18a42858903120e) (w 0x2cc01e85dd0c5a 0x23e43a682f104d6 0x2e6c302806c818f 0x240c1ae89071132)) (q (w 0x2cc243864f11e6 0x1774314862d0a16 0xec48088f9007a 0x1b6178826b018e) (w 0x17740368cb111f5 0x16aa036c4d7007a 0x161c0a285690b2a 0xf42ee8a5902d2)))))) (q (q (q (q (q (w 0x23e43a688990b62 0x1b447e849911f6 0xb0447e40c78166 0x353a063c0c700da) (w 0x26ec0ab884f089e 0x17c42ca82fb0aa6 0x12f42d8803d0bee 0x23ec03688fd018e)) (q (w 0x213a01ec0b30932 0x16d40ae82430936 0xbea036c9e503be 0x21e4138844318ce) (w 0x241c3148cb30c02 0x2ce23a85b5190e 0x31e2da815d0485 0x1d1c00d824906ed))) (q (q (w 0x9c40ad81a10e7e 0xe9c2da80c7109e 0x7bc6498c5a8343 0x18aa121c5b5007a) (w 0x90c22d89bd0e2a 0x24043ae88ff018e 0x241c03688fd11da 0x9ae0d0803d0daa)) (q (w 0x96c23b8cc70311 0x7fc43c80a30966 0x128c6708835086a 0x16d401e88ff0ea2) (w 0x23c447c806d11fa 0x213c2bc840e8313 0x1804063824308ee 0x24042da818904d6)))) (q (q (q (w 0x1b54483846d11da 0xa7a063c1a1007a 0x29e441a83e30c16 0x18b42ef8b7517e2) (w 0x23cc48387fb0a92 0x62647c803d11fe 0x21e20d0c7071321 0x76c47881898312)) (q (w 0x1b447e80c703ba 0x1144238843c818f 0x18b429980b30daa 0x1b447e85b5007a) (w 0x10f2036c0c70bba 0xc9c0da84430daa 0x16c401e85f90be6 0x185c2d8887f0c2e))) (q (q (w 0x31c0608364818f 0xe4414f40c78b62 0x1c94391832305b2 0x90e3158403080a) (w 0x11d44da864d0af5 0x15dc6b18c87028a 0x177c121889f15f2 0x23fc47987fb0c5a)) (q (w 0x11b44788907007a 0x226447c80c711fa 0x20fa12dc53300da 0x5b43958c430096) (w 0x514305856302d2 0x15dc2ed898d0326 0x227c183862b15f2 0x177c2f2824305fa))))) (q (q (q (q (w 0x96c31684a10bba 0x23fc47989030ff6 0x11b44788907007a 0x226447c80c711fa) (w 0x6220c9c53300da 0x23c40c9861b15f2 0x62606388fd08da 0xf422186d518bd)) (q (w 0x33820c9c4710996 0x207c0ff89910e2a 0x43c14584ef0a1e 0x240c31686630986) (w 0xc545cd875111e6 0x23fc47c86470eba 0x1ed2121c899007a 0xa2c40b816908d6))) (q (q (w 0x177c4fa87f90fca 0x191c3ae83150486 0xf447f88f31206 0x23e45cd84870b1a) (w 0x129a121c5071132 0x4d4150850f0442 0x1cac6d0838f09de 0x32417e89ed0992)) (q (w 0xffc20188790196 0xf841e18531035a 0x90c480845d0e16 0x2e6c0c488f31206) (w 0x241c47c803d0ff6 0x11b447880c711fa 0x141c26a84cb00da 0x177c26140c988e2)))) (q (q (q (w 0x141c06483db0ac2 0x23fc3a888f31206 0x241c47c803d1736 0x11b447880c711fa) (w 0xe5a064c06d1132 0x15f409289b51422 0x32e1d583db07fe 0x177c269848f0c55)) (q (w 0xbbc0b78341009a 0x240c09284a9136a 0xf447f875111e6 0x6b647c8b9b090e) (w 0x18ac38e85170ff1 0x177c04484d30f52 0x5bc1a0804d0956 0x8865cd875102d2))) (q (q (w 0x69414d831f17d5 0x440078099099e 0x71c15f822b0dfe 0x1d94110810f0a1e) (w 0x333c3bd88790dd6 0x32422880cb09de 0x121c47f88f31206 0xf43fd81ad11f2)) (q (w 0x23c406388fd0312 0x1b444c890708da 0x160c585850e8023 0x1dec3758221021e) (w 0x1874667862908a2 0x32c00884ef0c02 0x31c47e87fb035a 0x23cc481846d11e2)))))))) (q (q (q (q (q (q (w 0x23e401e88ff0ea2 0x241c0368899090e 0x1b601e87fa8023 0x23f2063c54309c1) (w 0x13bc6af877b0982 0x212064c8f707b6 0x20943d482f7191e 0x21608c805b0f32)) (q (w 0x32e35c8c730949 0x2efc06581250109 0x32e37686b90ea2 0x223c26886db0ef1) (w 0x32a0c4c5fb0f1a 0x1ae42a1849100a2 0x4ae09583a08197 0x62447e8b970196))) (q (q (w 0x23cc48186eb0192 0x1ae447c84330ea2 0xf447f801111ee 0x124402880848193) (w 0x150c5df8b970bca 0x23f430b8972810b 0x240c2548899010a 0x94c480805d11e6)) (q (w 0x1cd4515802b021e 0x1d44064865f0cb2 0x23dc35c88f90866 0xae01e88ff0022) (w 0xac1ed84ef0a1d 0x1cd40ff8a2b021e 0x1d4406486590cbe 0x23dc35c843311f2)))) (q (q (q (w 0x241c01e88ff0022 0x1e51c80068023 0xae24b85090479 0x4647c801106ad) (w 0x1e63a8811f00f1 0x10d422d884111cd 0x1b543ae84b71c6e 0xf447f88f91202)) (q (w 0x28c0368533120e 0x2cc24c88fb0b6a 0x14e447b8879093e 0x179c31685430a92) (w 0x23e401e88ff0ea2 0x126447d8011116e 0x14840c94085920e 0x18ea059c49911f6))) (q (q (w 0x30405983650026 0x241c30b888f0f1a 0x23ec04288fd0b62 0x30421740b38932) (w 0x3262d886170f1a 0x6e41f381750025 0x13443c680c105da 0x13bc4838617111e)) (q (w 0x21b403c88990b66 0x23dc03684330ea2 0x23fc00888b70166 0x23f447988f9007a) (w 0x4624c88fb010a 0x135a009c5f10025 0x1b241d440118022 0x1b61c58010807b))))) (q (q (q (q (w 0x1e6373887713cd 0x2152042c51f1539 0x1dda059cc831436 0x420bac7751796) (w 0x7040ea40e381c6 0x5dc5248dc08327 0x1cdc195832d040a 0x1ad41a583470e5e)) (q (w 0x6b6353825282ef 0x125c2488021079d 0x21cc5ae86268043 0x179c44a41d59166) (w 0x2342102c1e10c5a 0x11d45b742219c06 0x221401b88868457 0x132c26a85fe847b))) (q (q (w 0x94e2a38bfa8487 0x21ac39b82331b51 0xeac49f897d0696 0xf5446283c90592) (w 0x1b14188823507d2 0x2314093874f1302 0x30840e5412787aa 0x1d5c60189bf09fe)) (q (w 0x23142f389ef1b8e 0x25a40938977049a 0x1d5c19d412783d6 0x96e3c7872d01b6) (w 0x49c12d814908a1 0x284a093c9810d8a 0x68c09488c503ba 0x49e4b48127024a)))) (q (q (q (w 0x3541b9809b0365 0x7fc6e383830476 0x1de45188939072a 0x17ec4bc874b03ea) (w 0x152470c896881ab 0x7740f388c5110e 0x79e49489811442 0x79e0f38a131251)) (q (w 0x13bc001425b87ee 0x9ae14180108007 0x9c6277816b06b1 0x5ac28a84ff1805) (w 0x13ec27a84ae8507 0xa0e27782828517 0x96a10ec21d0021 0x2a9c1bc411b8236))) (q (q (w 0xa7e0ae853a84b7 0x1062138c38704e1 0xb0616d82a11662 0xb02176c60912d5) (w 0x9c419983870f1e 0x9c4111800284e3 0x2001c0e1070e 0x5ac00140e18d8a)) (q (w 0x1e441fd855e8007 0x4cc21f832e84e3 0x121c03480030276 0xbc6355800085df) (w 0xbee001843f0a51 0x19f408d80b10001 0x42177c2fb05de 0xdc08d408f811e)))))) (q (q (q (w 0x25bc19884588237 0xc1c3811b0a52 0x9fc008400385de 0x9fe1c087668237) (w 0x31342bf80071279 0x3762003ca230876 0x4b412e42ef9412 0x4b63ef820714c2)) (q (w 0x250217dc7eb04de 0x1341ff84e9059a 0x1d3c0b78169080a 0x2f0a18fc11d076a) (w 0x1dd43bb85d309fe 0xeac277878910b6 0xf6c2778d1c864f 0xcce15f84fc865f))) (q (q (w 0x134450d83eb0eea 0x24da1a0c4ef0f1a 0x1c0452143578aa2 0x1804302878b0e56) (w 0x18b429c85410c52 0x186c30e801886bb 0x36845fc872a86cf 0x1f6417543798766)) (w 0x177c2f289f50e56 0xe1e267841e85d7 0x24ea1c5c4a50359 0x3a1806e))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6980034645),(1,12953264180),(2,548888),(3,77375089833013895275913257),(4,15089819494550180372486),(5,1315885541293805080085562145781456516143038483),(6,70126220951341722898841734),(8,1376296),(9,1013431426018582593),(11,119860593524871),(12,14631420108),(13,134155385667775),(15,8412152194057900466201),(16,1012666387158558897180176982034),(19,8781650096414617288871),(20,4169432591649823121449),(21,31435797935132651807080456),(22,1260133678131243885693762707725487688963866677),(23,1293587517855566759585947921142780916461273113),(24,8523409190180356620313),(25,876630),(26,127558852845743),(27,712789),(28,8191327264454321799220),(29,15504023604),(30,328789163828887559),(31,13423386765),(33,69823915673428575634210948),(34,70126220901794979568205974),(42,9445746394417134690464),(43,77380292395882359444660424),(44,574474001738252496559116836999),(45,14647097636781151133702),(46,3984965149814021595209),(48,105015374389413),(49,77379554481080112495435921),(51,1035941177416278183),(52,12952928328),(54,106115288473640),(58,65287897924442826694860933),(60,1099005317772443732),(61,19275956131821928971901369018894106652),(63,7933050320630641475750),(64,1031386441974095889),(65,468430990793515055),(66,17181581519),(67,495452590436827177),(69,1099002567986626732),(70,134153372106925),(71,84121834545192),(74,35667222852299280850976793),(79,83018832584729),(84,3911146639524423548953),(85,414377898989232148),(86,4353900032386247581734),(87,4280108551390592573478),(88,15436677225),(89,17181565100),(93,123709487063100),(95,67103315993873461336522897),(96,15101288664),(97,1153042464644800685),(98,8191322753160797733017),(99,279806488844215496011892146204),(100,123709823836361),(101,10323070848559328824303634325366660474566172811268),(102,69217939977452939333476404),(104,12819341489),(105,702644009537273884),(106,2854816649853855079942798165867035263351922741),(107,35737148137501),(108,807168341448901064183173947460),(109,77379369491158589524746260),(110,61964864639088882328150158),(111,69823657405502943237824662),(112,62128246136873),(113,125906698272808),(114,6124841485766031024153),(116,554663635899333946507105730693),(118,1098999269116313773),(121,73751411481228033456209968),(122,140752925188311),(123,126457260597391),(124,2150158272584468679683760567369732),(125,3732359554131425969765865579159620),(126,727944410248868926824579923974),(128,262470492037476332790977060868),(129,702645112270397461),(130,968384433152589977),(131,125909182693533),(132,69823436044572959950012569),(133,1099002568322203795),(134,123709487063088),(136,3854029241768288956469143056752676),(138,8449464570853513150516),(139,106115557081140),(141,8560118003803140194344),(147,963876428901163049),(149,522473087816867845),(150,982955827027492602367839682601),(151,968380035508502580),(153,84122639949876),(154,86321663098932),(156,86321931657268),(157,84122639835188),(158,125908847009980),(159,262468980437430407245248929817),(160,684629066775560245),(161,702643465285042229),(164,1695937),(167,134155922538689),(175,122060220711059),(177,117655261216853),(179,3726656680789191073821),(181,12953559092),(186,1153055660327796908),(187,157909795746946364684211885827934518583316),(193,1071983716048068679),(194,122608365469839),(196,129757473333405),(201,14942340134597726642242),(202,127008694321327),(203,12953526324),(204,4021858611570007154696),(205,923324245542609030),(207,999920078253432979),(208,498227553606683809067770071284758568566830),(209,14362542104),(212,118209849376915),(213,8264843990133075779605),(214,486445391383535689),(216,8052379083746471807875246555832326),(217,84122774044758),(218,981902929958609095),(219,8449572657244570042420),(220,140753864736988),(221,14429642884),(222,1044961022799618249),(223,13893091471),(224,6510207049),(225,3837138962656105013255),(228,83567179104280),(229,1818817),(230,1013432526067826774),(234,45944494303102277114994712),(235,1153040266292773071),(243,117658012532800),(245,1843393),(247,972895730300821651),(250,633896635039470614642577350709),(251,9002839868168769577012),(252,8264848494286016135264),(253,17614319677993487670919285338238140420),(254,5704802357),(257,468425493705203782),(258,477893520036859548621035143192),(260,127003794268213),(261,454899300049461268),(263,62870636581019528467644549),(264,10773348923201055662084),(265,1153034217032368285),(266,95119098552372),(269,92919806599220),(270,125905154768936),(272,5755888604738885287989),(273,125905692565556),(274,4685796217515883806402185171337264),(275,125905155432500),(276,4169432591651232735311),(277,1040455223410835657),(278,15436906601),(282,15436791927),(283,4169459609948582707241),(284,414377898519330841),(286,14362476560),(289,123160135065756),(290,4169432579004164341805),(295,262470492295739760873408970758),(296,125359224553536),(297,4169450606597618802705),(298,18777536198221792527885992874081648684),(300,4169450606598088564777),(301,109960827248721),(303,9482729954557101015190),(304,126458938450126),(305,14362574876),(306,17614360282423148789742580149585592324),(307,972895731106242695),(309,8560118009300698333224),(311,4021840609816753848364),(312,1035951622306660404),(313,917591),(314,1328598175166021636),(315,8486515702033541177364),(318,950370032562618505),(319,968380035508781209),(321,13758898228),(322,262474421489161487049996951556),(324,968378385436033177),(325,8744729581171271843976),(326,35667481111223211618132047),(327,7969961819876021706887),(328,73752924452052735045443636),(329,32038895677780574146494492),(332,84122774044756),(334,633891794871571182980719616025),(335,118209245290548),(336,12483674284),(338,4353900032388328071215),(340,140752992264399),(342,126458937974886),(343,287236245327364443365815238701),(345,4949492320208892266954423460503590),(349,534855084150575985353580265617),(352,9445602263833949700268),(353,9798992004),(354,152464114761145271638584423135167287672848),(357,15034138720),(359,17247764544),(360,534850851397385166723711402130),(361,963823652813062173),(362,3837377671029682503685),(363,14647246270964299276292),(365,12953575596),(366,77379738885457812437565624),(367,262471399174598938578800623644),(368,6571787945108127219751975408402441),(370,1013431976379170969),(371,13825794191),(373,1182075624587667325345406149861536414713610280),(374,123151678365780),(375,4706073691079214479008087099375712),(376,62129319895125),(379,468426593351049284),(381,148380726358096481724865879658069454323753),(384,10884056434532395089986),(386,14906752695288235204625),(388,3837251565841264443409),(390,127558852731087),(392,15503728829),(394,4353895527688987418631),(397,382841706414252057),(398,1076483470271250573),(399,32038969482768517574107140),(400,119861130412236),(401,508963938873499696),(402,1035951623783391417),(403,9445696840518924214324),(407,15100780596),(408,1466420),(409,9003078564448390455348),(410,15301640279),(413,15302574180),(414,8523359642335434047541),(416,123709488037940),(417,531478088451285014),(419,32988905898004),(423,1031444175261311109),(424,1013428127752904905),(425,14899576943),(426,846777896022474804),(427,13422321705),(428,9002857885867223187508),(429,9002839868169239298100),(430,258633376355546633003963515793892402659374),(431,65288783381671362859958324),(432,53332018831433),(434,123709689569481),(435,14967038156),(436,727944410248868922977430323240),(437,9002857885867222401045),(444,153825244086824919354070533238271919956014),(445,12416524340),(446,12416393268),(450,106115288604724),(451,7563885732482891530380),(452,126458737049787),(453,2150190464163683096357859592552452),(454,864792844556238901),(457,963880284776284294),(458,12685000861),(459,262463238002884740209696759812),(460,103915527053364),(461,7637744768020833730696),(462,2292174757820886669334397223010333),(463,69822255173696624142237748),(464,712771),(465,869292596161462324),(466,68916151280438042413146153),(467,1040449724912705683),(477,105562780344361),(479,1098979474215698484),(480,14362869824),(485,106115557072948),(486,106115556941876),(488,4169459613796873543697),(489,121509860581460),(491,968378385436033159),(492,12684992564),(493,12684861492),(495,382843356084346909),(499,12685000756),(500,15436791910),(501,140750173438004),(502,2292184663457042560691373179519020),(504,122105418783588687511167017),(512,463924093772177430),(515,12953518240),(516,35061984954021302178488325),(517,1787965337627713540),(518,122610379243724),(520,101166613708852),(521,382846104057880593),(522,62128917241873),(523,101167016542358),(528,77378373727307819205763225),(529,3136275284443231625238),(531,292763116192899092),(532,1751958533525987372),(533,9445602263833815384224),(536,116008275722372),(540,35062686146509022597587017),(543,12953116724),(545,8523395679932774998217),(546,1044962122311327879),(547,70125999554385140944257157),(548,69823805015477732058120342),(552,14832746653),(553,950323299224297492),(554,68009641311112967805321352),(556,1040432680938971271),(559,4353940564784773193801),(561,7516782656),(565,12027664488512367419398),(569,1044962122311262409),(572,8523395679382079217814),(576,896317491185360948),(577,1035941177416278150),(578,72239811696543703319511174),(580,287234129043011769866463117318),(585,9002857885867223064628),(590,292763115253374996),(594,2211045120614873819911350741155844),(596,4280099543094510657561),(598,65289410719603500095029393),(600,12953264273),(604,963856092365488181),(605,101165136601139),(607,4685801187413691855381298725511318),(612,15053020595190753755202),(616,15101255870),(620,1035948325315731656),(621,436895897461628957),(622,19275956097152051163223448050863611924),(629,104465953898548),(631,2007092),(632,16443547700),(635,101165607059508),(638,1098981675520786484),(640,12953239604),(641,4169450606598088564781),(642,604180027954728311956192665652),(646,12953354292),(650,14765531188),(652,65289410679057909309022260),(654,1035942826683719814),(657,1076479072627450006),(660,689132665597231156),(661,328789163828871193),(662,1031425480744665140),(663,16040190086),(669,96217536315444),(674,104464745938995),(677,15973728428),(679,262463237744553761984097738756),(682,864795044049289269),(683,10537345076),(684,91269733990452),(686,8264825944947502260245),(689,1677901829),(690,702645110458195989),(691,684608721716158485),(698,1008916280579440704),(704,279808000370424893023302664236),(709,50583239688212),(712,51682885550102),(714,1013431426623283399),(715,7379161551928325472338),(716,8522832658500157775897),(733,122609909522578),(739,4847775701157388791428572875685954),(746,140752992051357),(747,122608030015634),(756,508960090515677213),(775,8818052631170562662417),(804,56631627399206),(806,15436906723),(826,1062977070777794724),(829,8560329686181108613286),(831,508966138500735024),(838,977399330800861350),(879,117660629925952),(882,4169459613798752854093),(883,15503990991),(884,106114818711702),(890,1639370194458083372),(900,1648378493358686254),(905,131407076245678),(917,262470492037476332793191841836),(920,140752924950702),(921,995408780232728640),(945,140752857964701),(952,689132665597231132),(971,436895898602283028),(972,1769950938648330244),(973,1787965337157812228),(976,1823994134176776196),(977,1842008532686258180),(978,9445201396731224834070),(979,21761550277852453192908804),(981,3252489),(986,727944410248868925175312482327),(991,7181180969),(993,59243416400319521383055493),(995,14905478176593689428021),(997,3318043),(1000,3219749),(1001,3252517),(1005,40134926082068),(1007,3252519),(1013,1783483730447679532),(1015,1819512527466643500),(1016,1842030525603495980),(1017,33853944744784538091667500),(1018,14905446628856040955950),(1020,14499618272979467206722),(1022,4280113056093489889316),(1023,262473513872351464558688509956),(1031,14905446628855839596585),(1033,5940558740996196384832),(1036,3252551),(1038,3318087),(1040,14942340130748496445506),(1041,60480052568102),(1042,14610298737421724516418),(1043,5922750836580945777829956307550212),(1050,4169450606599229415441),(1052,270245116378251269),(1053,106114013405334),(1057,15369511103),(1060,15369748673),(1065,3285357),(1069,17181565118),(1072,1076464776895651990),(1076,963850593599782998),(1077,19275956037725488262696616445012508678),(1079,1008886589873487968),(1083,123709890871380),(1095,15973753047),(1096,35667591764660558150385714),(1099,15053034108739421585474),(1104,131407076245671),(1118,707149264137011284),(1129,972895730905170070),(1130,30226134187202777844858884),(1132,617050328923709508),(1133,124807321944214),(1134,1153047413453602973),(1137,382846103252607001),(1138,32946918338680239438708780),(1146,3984965149811403989012),(1154,262472305979671133941301526556),(1169,4169401049959085973511),(1182,3837377668281373466665),(1186,123709889871900),(1187,1153055660863660094),(1190,53332488618063),(1191,1031437028099858577),(1193,864775245390053404),(1195,3726625148993387438105),(1202,47831507476487),(1215,1040455223679312073),(1222,120410953269398),(1223,62128246136905),(1224,6612357717889013334045957464637512),(1231,463922444504809545),(1232,14905446628856040898589),(1233,8265145763751085457574),(1242,46732801155094),(1243,1076464776492998806),(1246,4353927054535982620742),(1248,8191322753158112985223),(1249,13540387581146570522690),(1252,508967237945262128),(1253,977365238222078024),(1254,64987179143083960426365063),(1255,7181500496),(1256,64877293658137),(1258,101715093749800),(1261,110016271317446433922424869),(1264,495452590638293065),(1267,134155519885500),(1268,3800484189480675614761),(1269,3837377684775725506565),(1270,6510305365),(1272,968384434159108228),(1273,101167016362047),(1274,123314344747336099095494722),(1278,102815881281686),(1279,3837377684775725768740),(1282,101715093651496),(1284,8560262140434176327816),(1285,262470492295739762522475274265),(1288,35737685041172),(1289,12953321625),(1293,1564844),(1295,14647043593583743614985),(1298,140752253845613),(1299,116010826121366),(1301,454910297112125460),(1303,40133852299281),(1304,140753327849651),(1306,9445602261634255134873),(1310,62126769537041),(1311,65288783381671362859958405),(1314,900803498021822473),(1315,106113073053720),(1318,140753864597692),(1323,999917328870744217),(1327,14905446628855504044078),(1329,4169419053361002782758),(1331,15089945617330784911409),(1332,4280059003001081602077),(1333,436895898602479645),(1335,851235858467405865),(1336,8412616123095850721344),(1337,62128917282889),(1340,62128917299217),(1344,77379369693822225245184041),(1348,10133643284),(1349,35737685065757),(1351,2150098845719631868374422348939268),(1353,727944410248868925175312482310),(1354,15973728319),(1356,4169419070955336572998),(1357,4169419059958408093734),(1361,71333560125763489279221905),(1367,53332622876701),(1368,463926291520200745),(1377,4543769842966944693432111093366920),(1379,62128917159965),(1381,35738289037353),(1383,35738154770449),(1388,262471399174598936929398964252),(1389,1867893),(1390,71637267518359673010102420),(1391,157908300264026684373581145366796356141092),(1392,127558852591791),(1393,1044962122512515238),(1394,22541934731269),(1395,29139809804293),(1396,118761685827731),(1397,15101255873),(1398,77379665161529161589956756),(1400,15369625793),(1407,53332421566493),(1408,274854124593013465284138573829),(1409,65289410679057909577621637),(1414,7969822190145161576581),(1415,4169432575156343152648),(1416,35738289086493),(1417,269902968529932455462302138396),(1418,62126769537065),(1419,4503227309701703632106578493849638),(1420,106115221569702),(1422,126457259827241),(1423,463918595878494230),(1424,1044962122310688903),(1426,1071983720276738214),(1429,67103500542408130997485714),(1431,999917328065257639),(1433,32988906012692),(1434,1013428677844189334),(1435,531476438914899987),(1438,15301681193),(1441,17181425775),(1443,140749837844655),(1445,4353927054535982620710),(1447,101166211055679),(1450,79169199677481),(1453,463926292795432998),(1457,207993875794555023565875363844),(1459,131407076188334),(1460,1040449725517078681),(1466,62126769553425),(1469,15302459497),(1470,15301681236),(1477,4169432557562009690129),(1481,58830852202569),(1482,3726656680789190877209),(1483,4169432588350818648072),(1485,62128917225549),(1491,17181688001),(1493,8523395679382683590806),(1494,15973753054),(1497,995401077208121372),(1503,522470889196527684),(1506,5704458259),(1517,32038784983802034472189980),(1518,4353900032388126400519),(1519,3837377657284981891077),(1522,972895731106570441),(1524,129757137608861),(1526,14899749054),(1528,4362461201),(1529,1787975785739788313),(1531,6510215247),(1535,1324083581899038729),(1540,54429382639636),(1550,46731995848709),(1551,52231164887063),(1557,4353900032388127006799),(1561,972895731106521223),(1568,906206264896267624863181963310),(1569,17614157431096058850378155918396276740),(1573,17247895616),(1574,3726625148993387438100),(1575,999917328870326343),(1586,140752925212878),(1588,999917878962102407),(1590,66498484090639526938181777),(1593,468427692862677060),(1595,7785381955),(1603,120411020517574),(1604,5922750837791199965689772211765252),(1615,999917878962176153),(1619,62128917299273),(1621,7969961822626411495577),(1624,6510313559),(1625,62128917282833),(1627,122602056753181),(1628,35063018201414797586178116),(1631,62870636653085369849487496),(1636,6510272592),(1639,9002520071909268791313),(1651,46731190542358),(1652,29139004497942),(1653,436895897662758932),(1654,436895897662758937),(1657,134156258123996),(1661,508966138500735047),(1663,382841706011574301),(1672,123709488152729),(1675,16040902799),(1676,62128917241929),(1678,134155519623325),(1679,292763115857453076),(1681,1099004217925411004),(1682,972895731106570390),(1684,35738288988177),(1690,8523413684433733386406),(1695,69218973103238798703640712),(1701,14831853648),(1705,4169459613797343305769),(1712,828760198037905456),(1713,120411020517526),(1716,31434469625427112065409032),(1719,806208109000695828),(1721,101166211055763),(1722,134156257820765),(1728,1013428127752831126),(1737,140752253198397),(1738,2292184663457042605729569818902594),(1744,15089914069593136472110),(1746,1949889),(1747,1581167),(1750,7969961819876021706900),(1756,5838675976),(1757,6510329933),(1762,531476438915366919),(1765,66498963705999737574629509),(1766,178283314408939000453610389508),(1767,19275834343267866352692088810019897350),(1769,32038674249289998237229062),(1772,1008926177124515936),(1776,122060287959187),(1777,85765463941141),(1780,968389931314954393),(1783,5838675988),(1787,64987179116064012466552977),(1799,968375086901149849),(1801,7969822190145161552008),(1803,1103503968926482582),(1804,53332018855965),(1812,134702926594214),(1813,7969961814928219381896),(1819,70125630574459423940616337),(1820,7342313103625336520777),(1822,8191327264456402321558),(1823,1639370194458222636),(1824,2150190453584401461496005454520324),(1829,97868078956694),(1835,508942496182009897),(1836,508942496182009901),(1837,508967238012370989),(1843,1783483730917580844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2058830 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7321d4c003148d 0xc4a941cd8c2e 0x8a635182288787 0x110a03ac1db00e9) (w 0x13bc0fb43c58c3a 0xe8e19883a283ef 0x4521e3c37d0901 0xdf41cf411586fa)) (q (w 0x4262da8108873f 0x172014c6af0051 0x109407c405d8d7a 0xaee2da82ba81f3) (w 0x18a095c7550255 0x1c9c254406383c6 0xa363b0828c8793 0xda2015c6bd0055))) (q (q (w 0x1b7425243698ec2 0x48e0918408879f 0xc5204ac7610129 0xc5c00843158c8e) (w 0xc6618c8010862f 0x4210bc2170021 0xc4c0084215842a 0xfee36680108627)) (q (w 0x42204c6d10021 0xdfc008440f8d9e 0xe161c2801086ff 0x42134c2690021) (w 0x29400840a18142 0x29e0538010814b 0x4204dc09b0021 0x24c0084097812e)))) (q (q (q (w 0x86e10d80108127 0x421c1c3830021 0x9b4008437b86f6 0x8ee11d801084db) (w 0x42120c2410021 0x87c00842198432 0x8fe11f8010843f 0x4213dc27b0021)) (q (w 0xa04008427984f2 0x92e126824a8023 0x1b52140c24d0db1 0x9341c64419849a) (w 0xe36120869a849b 0xd1c1da823f0ee1 0x8fc1b9441f821e 0xca41da88c3117a))) (q (q (w 0x1d3c0ff834d068e 0x5f41354425821e 0x1b451a417b82f6 0x3e607c8c8882fb) (w 0x1c8c67d83030de9 0x6a4161442d8a26 0x46a217c3830136 0xdda219c383014e)) (q (w 0xe0c7074045808a 0x1e641968826886f 0x25c078443d8fa2 0xc7a05ac0b50632) (w 0xc7e08e83b51072 0x32aa221c23f0585 0x35cc1614457847e 0xe0c04d808f04da))))) (q (q (q (q (w 0x9041bf8b1884db 0x63c0ac82c288bb 0x8241f444679c26 0x23c16142098b1a) (w 0x4c4161446d88ce 0x7746d68b0d051e 0x9e2147c15d0702 0x5841ba446f842e)) (q (w 0xecc72c447d847e 0x123e1f087c68903 0x70c1178e290f42 0xc2c54d877b049a) (w 0x1de44c582cf0f1e 0x25ac11c89eb0bba 0x1bac0b289871286 0x70e4c186bf040e))) (q (q (w 0x8e6089832d0699 0x6a41b883f50495 0x24416183a70672 0x5740c6809d014e) (w 0x11446918dd8813b 0xeac3ab878b0c3a 0x2a6c1748983080a 0x358c11783630496)) (q (w 0x2741c1830b02ba 0x936147892b1316 0x11c1d584511b95 0x5fc22680bd080a) (w 0x2f94168886f1bb2 0xfd414487470672 0xc2c0ae8d630536 0x24ac4c5809d0706)))) (q (q (q (w 0x3b20bfc24d051e 0x2f941508dd908a2 0xa243a08747066e 0x101420183ab07c2) (w 0xa3c495815d1ac6 0x1d0c22485ac81db 0x5745b484750e8e 0xa240bf80ec8513)) (q (w 0x262c04e83830616 0x1dea076c28f1256 0xa2c08484f3072a 0x1cfc13e8dd9089a) (w 0x11d41e2824710de 0x3b412683a716d2 0x1dea076c15d1ac6 0x10141d5810988a2))) (q (q (w 0x18746ec828b1256 0x11dc0488c690e7e 0xe0c18580ed1866 0xa3c6b1892b013a) (w 0x2bb2076c98b02ba 0x107422882e311ba 0x5fe1ea878710b6 0x11d41e28c8705dd)) (q (w 0x1b1435580a7130a 0x112c159424d8d42 0x92449584190616 0x934117823f051e) (w 0x16ac3a1873f1316 0x187400b8a090516 0x2440ad8d630b5a 0x156c69f424d88ee)))))) (q (q (q (q (q (w 0x268c14481850832 0x5c2d58a090c3a 0x11dc6b185ad0c3a 0x5e0ad8091139a) (w 0x358c0da88d31bb1 0x8bc5a188228123 0x29320adc3ef1076 0x99c3c0873f07d6)) (q (w 0x13ac173824b1382 0x132c1be85590a76 0x33fa048c15d0122 0x2c544c541858652) (w 0x24446383b504cf 0xf840c283708123 0x8fc41d418587fe 0xfbc097428f82b2))) (q (q (w 0xace4f88456825f 0x43c0fc8427118d 0xbbe29f826e85a3 0xd52196c52500cd) (w 0x10ba1a6c13b0436 0x18400843558482 0xa82030c37506e6 0x286c19b83750476)) (q (w 0x8742964363882e 0x112619c86e8883b 0xb0c18b809b08dd 0x1d143a383390116) (w 0x117414782410e82 0x103c1c9445780da 0x1c343a28d350d32 0xa3c12082950536)))) (q (q (q (w 0xa6e1f7845708ba 0x1122056c0ad0691 0x307c4cf439382aa 0x18408d4449963e) (w 0x24e11f80930237 0x9ee1b780d104f5 0x115e165861b174d 0x11be14181491bb1)) (q (w 0x33a459981450a89 0xeac1ea88c7023a 0xddc04f896a823b 0xba408e8a4d0e82) (w 0x11bc1f78da50e62 0xe8a04fc2cb01ea 0x45e1e581170476 0x120c2df81571319))) (q (q (w 0x29c42c5411d89b2 0xe8e0948cea82af 0x2caa1e5c1ff04f1 0x13542bb861b023a) (w 0x2ba41968de0823b 0x26c0c0842f0586 0x186c0e54181811e 0x10842ee8220865b)) (q (w 0xc14a80c3062e 0xe8c46840c380da 0x30c16d841b03ba 0x10ec001800700da) (w 0x23442f381668187 0xcb400c80c307aa 0xc243899316f6 0x17dc2f880188187))))) (q (q (q (q (w 0xe61e3803882cf 0x1224211873517b9 0x249a017c02f0b0e 0x1cfc172422183d6) (w 0x185c15481670372 0x3c04b848485b7 0x67c0a08aec812f 0x3242ca8d108283)) (q (w 0xee45ca802e833f 0x47c358874d0156 0xb964ab8992805f 0xbcc077831d01cd) (w 0xc763808d171392 0x329c41081cf0f8d 0x73e0e0836113da 0x179c3bd83951175))) (q (q (w 0x12ec1ff432d8bba 0x17743bd83ab0696 0x96c1d1c74f0c5a 0x15e430e80268773) (w 0xb0c1738d1701ee 0x8fc18c80b501de 0x9c29983a2804f 0xd8c1dc831904f2)) (q (w 0x180454a87c6816b 0x27b40e08ca71042 0xcb453940f786c2 0xe8e4938925126a) (w 0x2d61b18295016a 0x2a2c23e81f9118d 0x22245ba830f07c2 0x27cc58843c78706)))) (q (q (q (w 0x7e416888c70652 0xf1c18c8279047e 0x43c05a892b1316 0x9b40c386f90432) (w 0x1d5c1c1815d06c6 0x14ec1f340b58da6 0x1b4c05a815d01c6 0x1e041178b16816b)) (q (w 0x1d0c32288db086e 0x5741c1875d0e8a 0x1be410c867285a3 0xce4085441b8eae) (w 0x23c04d82c28217 0xae415f826a811f 0x61c08783b90137 0x5741b1810b011e))) (q (q (w 0xbac4b642b98706 0x8bc32480830a0e 0x16bc21b845b00ce 0x180415c873f0e82) (w 0x106c151862d0c56 0x2c41c1815d06c6 0x241c5406784b6 0x31cc2328897041a)) (q (w 0x6b453c8cb30ffa 0x24b443e8a711532 0x19c4938925126a 0x5741b1841b04b6) (w 0x19e3a780b10706 0xaf41cd82e701cd 0x28418c826b0022 0x10ec2a380fa8107))))))) (q (q (q (q (q (q (w 0x262c4c18889078e 0x19c4b5895d1256 0xd8c041841b0162 0x3da033c38302ba) (w 0x2d403340e78c1e 0x59400280b105a2 0x2b7a033c58d0066 0xf8c06c86510cae)) (q (w 0x1c743918d9507ca 0x1fe438087c7102e 0x179430580f71042 0x150c3168ca70b86) (w 0x24bc4cc896112de 0x140588067130a 0x1634019874f02ca 0x18b41ee8d7480cf))) (q (q (w 0x1be43ab825b03e6 0x2cbc28e80ea816b 0xd3c1b8861d037e 0xb0c1ff811d07c2) (w 0xb1c11f83ab0ede 0x2d418c81db04f2 0x86437c8181052e 0xfc1c1815d06c6)) (q (w 0x1be43ab82950746 0x3661c1815d06c6 0xb1c5ba8269169d 0x231c0ed83dd1112) (w 0x25ac495898b07be 0x19e421a803f01b2 0x1d5c37c82190216 0xe0c0ae83630da6)))) (q (q (q (w 0x110a01fc0b105a2 0x352a030c061042e 0xadc18c877b04b6 0x26c085806104d6) (w 0x3dc4b6406186c6 0x116c324899312be 0x8bc3c0877f0b5e 0x1cfc3a0843706e2)) (q (w 0x106c0b2800500c2 0x1861c1815d06c6 0x2a64300873f189d 0x24b42ba83a30a86) (w 0x1844938925126a 0x2c4168841b052a 0xe0c0ae83630136 0x1bc1a283ce80c3))) (q (q (w 0x22241798b0f080a 0x231c0ff81db04d6 0x4ac1ef87fd08be 0x260c21d8647035a) (w 0x25ac4ae892b1316 0xb4401f841b00c2 0xd8c3a780b10eba 0xfe0c0838302ba)) (q (w 0x232c0ed80e71119 0x25bc2a1862d0bce 0x2614497899912c2 0x16340198067007e) (w 0xfe0b280050162 0x1861c1826d031d 0x25c450887ff1621 0x4dc131849d09b6))))) (q (q (q (q (w 0xb0c0c8801d021e 0x1840ac8155011e 0x1861c186d30c9e 0x18b466482d304c5) (w 0x20c047825b0262 0xe0c1b1818f0316 0x98c1798a8a80cf 0x644020813704d6)) (q (w 0x5640aa808f0586 0x186030838300ce 0x19e58884bb084d 0x6340ed810f04c6) (w 0xb2c1b1826d016a 0x2602037c3830b72 0x8f412d8ccf1992 0x2564200896881b3))) (q (q (w 0x3ae0ed826309b6 0x1b7c037814501b2 0xfa436987570596 0x2c436f85b900c2) (w 0xc64135406f8596 0x36610c80b50142 0x21a416a80490715 0x4dc098895b12d2)) (q (w 0x96c0f989cf1992 0x136c2124049821e 0xc640ed826b04c6 0xe0c2dc818d0092) (w 0x2dd2024c2cb0dbe 0x33241b8898107c2 0x23c11e825b0672 0x191c61580490142)))) (q (q (q (w 0xe0c1b180d90676 0x25a2024c2cb0dbe 0x33244c0895b01ce 0x3ac11e825b139e) (w 0x5940028049028a 0x18403782cb0dbe 0x1b7c1f482350b72 0x2c401f80498596)) (q (w 0x18610a84fc807f 0x1be29d841107ce 0x36650284ef02ba 0x39e0aa8133077d) (w 0xcc4502850508d9 0x1be502806e81d7 0x5c4161821b06b5 0x39c075806f02b2))) (q (q (w 0x281419880d90b72 0xfe01f80d989de 0x3ee1cb87a10f8d 0x3dc0e089ed0b8d) (w 0x228c459854306c2 0x22b207bc1fd136a 0x25244b0896f0152 0x249c4da889c823b)) (q (w 0x6b40658b968267 0x228c45988ad0876 0x32e05881fd136a 0x25ac454855d02d1) (w 0x228c0e788b282ab 0x6060fe80a882b3 0x6044b38ccf0111 0x48c026843d0f52)))))) (q (q (q (q (q (w 0x3dc0ac812502de 0x1d5c327874f03fa 0x2b6422d82028317 0x70430086050b5a) (w 0x25d418f8ca714e6 0x63e4ac893b114a 0x22ac0ac812b0195 0xa942a7415983fa)) (q (w 0x28444b0895f0246 0x26d418d818102de 0x7f40c58159024a 0x566058874f031e) (w 0x249c49280a91139 0x4743ae81591242 0x52c09180fa82b3 0x2f140b4816f1422))) (q (q (w 0x24ac4c588a90aba 0x16fc0ac894312d6 0x32c07b40fb8e9e 0x140c73340cb8162) (w 0x1e843d187c7112e 0x7040398113143e 0x5a46538a730a86 0x24ec452897502da)) (q (w 0x2c409980cb12b2 0x5140dd801d02aa 0x1ce2c6803301f6 0x2a44b440cb807e) (w 0x2b6207bc93f12b6 0xc7c23086030406 0xa344ac8ca714e6 0x3dc01b82730742)))) (q (q (q (w 0x5565c9896281f7 0x1b7c0d183e901f6 0x2c406580fb8596 0xf64030403f807e) (w 0xb0a030c4ef06f6 0x8fc249835901fe 0x286c1b7823b07ce 0xcc4277806106c6)) (q (w 0xfe01f80cb86f6 0x1804410848f0f11 0x704653836113da 0x6e42938e1681ff) (w 0x18042ee878518ca 0x24d42a185750c5a 0x28465f4159924a 0x2fc400c8893010a))) (q (q (w 0x704468872b0426 0x59400280ff13da 0xd841518297052a 0x2fc405a888a8303) (w 0x1fcc39581db035a 0x7040c088d11332 0x141b080ff13da 0x136c15180f502ca)) (q (w 0x100c17983ff075a 0x2d614a873107c2 0x2e6c17e89ed06f1 0x100c05a83ad12ce) (w 0xf840b2800507fe 0xe6a05ac2950e62 0x6405081db016e 0x230c5ba8213110a))))) (q (q (q (q (w 0x2d41da82f312ea 0xf840ac83ff0806 0xd8c14a82970e62 0xfc07a838302ba) (w 0x9a050c58d0066 0x2224047868d03b6 0x149c1e8815f0b5e 0x2143c287010a46)) (q (w 0x231c1098dd90c3a 0xa5c39883e11622 0xe0c0ae8363052a 0x2844ae892b1316) (w 0x12401f80b101ea 0x38c0ba40278162 0x362024c3eb00c2 0x3ec0398027804e))) (q (q (w 0x122013c0270162 0x1322024c37b09de 0x9c024407394ce 0xeb41bc4027807e) (w 0x4642c18020807f 0x93c0118b968043 0xa9c12240858f46 0x177c04289f48143)) (q (w 0x5cc0b880ea810b 0x13c420e806f01ce 0x3dc45340b58706 0x3ae2e2889081b3) (w 0x148a07bc5351299 0x16cc130888f02ba 0x41c3b181cc81f7 0x1cc20240ff8f1a)))) (q (q (q (w 0x139c2f1845f00e7 0xf7c05587370656 0x1d741da812919fe 0x6b437580d48157) (w 0x98c07f833b0876 0x3ec4c0878d0156 0x9c01b80b10066 0x29a206ac165000a)) (q (w 0x75c2ee8bb30ad2 0x1e3413080570372 0x3541e086170b66 0x15e3a680270c42) (w 0x9c02b80fb07d1 0x3561c18e2a80af 0x5142c485691b01 0x1d340b781690916))) (q (q (w 0xdc07f415988b6 0x17ec290863e82bf 0x185c3c68261111e 0x222c5ba899282e3) (w 0xf8437581e3035a 0x57c268818902e2 0x1be44a3415f804e 0x13443ab80b307c2)) (q (w 0x26f2059c78d04c2 0xed444a88c902b2 0x2cc1f0870107fe 0x57c2b284d1111e) (w 0x9c05880570eba 0x22b418f88ca8167 0xdc01980b3055a 0x2ce02b81fd004e)))))))) (q (q (q (q (q (q (q (w 0x18e3c685fb00c5 0x8f4031831f04c5 0x16f4453897d0826 0x7f401380370166) (w 0x6b412840b380ae 0x185c0c480ff0dd6 0x56418a80fc81ff 0x20943ab87df04a2)) (q (w 0x17742f585e30372 0x141c07f88bb005e 0x7f401b878d04c2 0x24bc3ae86171262) (w 0x2cc1e0889d024a 0xbe058802700ae 0x230444181e302e1 0x259c4928b1116ea))) (q (q (w 0xdc4ad84d107c2 0x122017c027005e 0x28140db40498f1a 0xbc024802680af) (w 0x78c5ba8884805f 0x230c268817107c2 0x1244ba80bb076a 0x2ce0178927004e)) (q (w 0x373c3da820d04e9 0x1ce439a82a30692 0x5440a9844906c6 0x1e341c187a5028a) (w 0x25a4230875d1276 0x3f64b788a50e9e 0x22142de80630971 0x2c407e8165147a)))) (q (q (q (w 0x374a031c95912ea 0x54c4f08b5b0e0a 0x34743ab87a5066a 0xed41d688c30f1a) (w 0x2c403183ab0766 0x25a4230897512e2 0x2cc024896f12b2 0x9e013802f124e)) (q (w 0x1e92017c1670371 0xc5c2154063829a 0x1b40be83d503ba 0xba413f40b38f1e) (w 0x3f66d283ef0e26 0x54e01380ff8292 0x1e3c0a483d505b9 0x8140f8415987de))) (q (q (w 0x150c054840702b2 0x52404f801882bf 0x22ca04fc8a90f1e 0x57e0fe80a902be) (w 0x57c097821b0a19 0x2abc460412f86fe 0x4bc0e581590c02 0x9c019837f013e)) (q (w 0x54c2df84d90b1a 0x54e0aa80a8825f 0x4be01381eb025d 0xfbc653860117d9) (w 0x25d44ac896b004e 0x4be0138aeb025e 0x23120aac1dd147d 0x23c16181551c32))))) (q (q (q (q (w 0x3641bf8393051e 0x26042a1897d004e 0x4bc058800112b6 0x16e4058800112ee) (w 0x15c418040b1825e 0x7042cb83691b76 0x25ac49d897105da 0x25a44ac86b108c2)) (q (w 0x7ac09780b112de 0x18046344027804e 0x4c409b88130586 0x180452b40b18b6a) (w 0x22ec5358aaf0ad2 0x2c649589350162 0x4c409b82b30585 0x3662da8383013a))) (q (q (w 0x1c0c2c083ad09b9 0x102411788c91696 0xc644f6817b04f2 0x333c0a188750082) (w 0x1d3c168825f0216 0xd8c151809d021e 0x3645cd838302ba 0x29c06a8165000a)) (q (w 0x1063ae84db0b6a 0x100c1ff82fd007d 0x10439883e113da 0x36446888cb1736) (w 0x9c0b2800509b6 0xe0c0ae8363052a 0x1060ed83c6807f 0x10446383b50309)))) (q (q (q (w 0x574058803f1316 0x29c06a8383013a 0x163401980270b6a 0x6d40f782c2807f) (w 0x86433a844b089e 0x358c04d822d0b6a 0xe0c0ae809306c6 0x16d4053803f0d42)) (q (w 0x14e45fb403f804e 0xf8c1bc80728083 0x10441087c707ca 0x1ce4f681fd1736) (w 0x1e846e68bf10fdd 0x5bc508814b0246 0x159c18d89b5178a 0x7f43a780731166))) (q (q (w 0x163424380330127 0x2094091840a8137 0x27b40208b9b02de 0x4940fe874f0266) (w 0x26c49a80b1913a 0xfc2c68033004e 0xe5c5ba8dcc8137 0x28445e28123009a)) (q (w 0x7f43a7816f02d2 0x24ac4c5855d1152 0xcc01384870136 0x1faa01fc03f0b1a) (w 0x52c2058dcd17e2 0x7f4091809b978a 0x5a40928a110636 0x356092874f02de)))))) (q (q (q (q (q (w 0x42e013819f007d 0xd442ee856508a5 0x4be13080c90bf6 0x9c01f810b0e9e) (w 0x230c0878066807f 0xe0c0ae80d9013a 0x222033c9270b6a 0xd1c0b480230296)) (q (w 0x144056408982de 0x9940b6821117fe 0x44c09087a10816 0x1eac3e987df0112) (w 0x1d3c1f18e670fde 0x28f418382cd0eba 0x9c24383ff080a 0x24ec4b789750d56))) (q (q (w 0x3024549405192e2 0x2064011846b0113 0x1d7473383970fbe 0x1f7c04440ad8296) (w 0x20743f5802308d6 0x2dd43e382fd1b9a 0x51c0a580ad0806 0xeb41d9816f02d2)) (q (w 0x8e3ae86ab0082 0x7640e886050339 0x1e840a5816d0096 0x74a044c7c70f96) (w 0x1c9412a86230b92 0x5b418a804b1c7e 0xe5c1ae879b109a 0xfe41f28e670852)))) (q (q (q (w 0x2243ae86ab07c2 0xeb401181130242 0x9c24380510766 0x25bc18f89750b1a) (w 0x19c45289711276 0xfc493896b004e 0xfc49380bb0047 0xed44a280c88097)) (q (w 0xfc49380270096 0x25f403940238046 0x25dc025c981007f 0xdc4c040518002) (w 0x19c35583e880cf 0x682028c0510113 0x1fd46d0881d10c6 0x2b632382a51856))) (q (q (w 0x119a028c02300a1 0x77c05383831606 0x35606a88a68177 0x1cc205dc5b70175) (w 0x2c4419483e1168e 0xe0c05d826319fe 0x121c06a878d004e 0x14401b897d004e)) (q (w 0x14601183c10046 0xb7c1b181450685 0xe0c6648cb10106 0x24ec4b881db034e) (w 0xa641b140838812 0x9ac10c821f01ab 0x230c1da840505e6 0x102405383830106))))) (q (q (q (q (w 0x22144b7828d004e 0x20e3ab8975199e 0x25b206cc44f0f85 0x14c6e940838106) (w 0xc1c1f188230686 0xffc152871905be 0xa346648cb1080a 0x61c20f837280a7)) (q (w 0x3ac0a28329067e 0x221416f81db0686 0x332420a8cb100a6 0x29c49d8971034e) (w 0xe0c3a7828d0c8e 0xbb41f1839c80a7 0x3ae4b5893b12e2 0xffc20282a5060e))) (q (q (w 0x25ac02988c3076a 0x25ac4b7808312ea 0x8d44938969004e 0x252029c0510046) (w 0x20e6648cb109c6 0x25ac029810b914a 0x1444b4896f12e2 0xc3c4ba40538046)) (q (w 0x21dc32181e9047a 0x2c4420283e110b6 0xd9405d8263076a 0x9c2db878d0182) (w 0x14c0118051124e 0x1e6c3d083048177 0x36e42b181131b9a 0x18c234814d1bde)))) (q (q (q (w 0x121c3c6893b12e2 0x2294013896f12d2 0x8c02889270176 0x1aac4ba402380a6) (w 0x8e028896f0046 0xdbc249823b07cd 0x18420b8a1b0376 0x146277833106f6)) (q (w 0x110465c40538046 0x39c2dd854a8177 0xcc427780610e92 0x20644c8870106f6) (w 0x191c4f68041104a 0x25ec02b864d12f2 0x15e5cd893f12fa 0x8ec0b483e706d5))) (q (q (w 0x286c20b836f028a 0xdec19884ef00c2 0x9c2438057114e 0x8d400089770046) (w 0x15e029816300a6 0xe630b80391a21 0xe62073c1df06bd 0x874071827b0476)) (q (w 0x4ce1bd83310812 0x224011804900ad 0x4e427b405780a6 0x25ac0858023140a) (w 0x25bc029896912e2 0x2814073408980ae 0x2cda073c5b7014e 0x158c5b185730016))))))) (q (q (q (q (q (q (w 0x1d7418a814d1bde 0x2294099896d0452 0x9c0d3808901ce 0x25a449d89270046) (w 0x25bc4ba86ab00a6 0x8c05a400b80ae 0xa64277806e8113 0x20843eb80f9003a)) (q (w 0x191c1468ac715fe 0x25ac0448adb12da 0x25c40118027090e 0x1aac02989691276) (w 0x2c461896f12ea 0x86c06a400b80ae 0x14a2037ca05042a 0x28142ac818d047e))) (q (q (w 0xdb406882788113 0x1e1c31b878a81a3 0xdbc11786870e02 0xa641a6851901a2) (w 0x25b4323806f0112 0x2c2db8331016a 0x8c01380a7140a 0x25bc4ba86ab0eba)) (q (w 0x25c4041400b80ae 0x1bc024896a80df 0x25bc011800b114a 0x2e02b805312d2) (w 0x1e1c18982e90021 0x8e3c788430e62 0x2bc407a87630031 0x186c00c40498f1e)))) (q (q (q (w 0x3c468b80b90f16 0x18743c5405381de 0x14e0778d1700a6 0x1d5c07a8a4d0031) (w 0x40202bc78f15e2 0x1be4da804113da 0x20e4c282f112ed 0x349411d87131b49)) (q (w 0x16d46f4827f02ba 0x22600583ef004e 0x35ba05ac37f02b1 0x1cc416e8b470756) (w 0x3461f7878f0292 0x2d406ac5650e9a 0x226005837f0112 0x98a011c0a70045))) (q (q (w 0x35405981cb196e 0x224041837f02b2 0x9c243800b00d2 0x15a044c00b03d6) (w 0x224028405782d6 0x2ce08b80e280a3 0x208a06ac00b0112 0xcc41b7822f1b4e)) (q (w 0x25ec4bc80e387de 0x14406a822d0002 0x1460058089070a 0x8a044c0b50015) (w 0x342011c37f0812 0x8c45280b59bc6 0x2c028837f0112 0x2212011c0270e9e))))) (q (q (q (q (w 0x314256860114f2 0xa12062c5b502ba 0x17a42c885930686 0x72c0ad8601028a) (w 0x3144b4875d0f1e 0x22446183ef12e2 0xe4c14782c3003a 0x121c005806900da)) (q (w 0x8c4b6896f004e 0x2d2011c05112d6 0x22941bf81590e9e 0x884028800b0046) (w 0x8e005805107ee 0x25c41768dbb0129 0x1b64b4802792d6 0xe1405980e312d9))) (q (q (w 0x2c028896f0046 0x136c2f381568017 0x11fc29740238252 0x14617386990d36) (w 0xfa044c02d11c9 0x1b7a01fc067006e 0x25649289350d86 0x5741c183550235)) (q (w 0xfec32584450482 0x2d603988b28167 0x3162c680330166 0x1fcc17983cb0cbd) (w 0x2efc0e083610806 0x1cc4b389930876 0xd8c04783e10546 0x5741c181a906ea)))) (q (q (q (w 0x142c680330e9a 0x90406280b516f6 0x3162c680330016 0xb0c2a380e91111) (w 0x11ec23f8a9908a2 0x6a44c5895d08b6 0x231c25f82410706 0x260c04783e11622)) (q (w 0x289c0d483750e8a 0x5741c184370166 0x2c12080c51152 0x24b471c84be818b) (w 0x2cc1ba8a270e8a 0x27542a1815d086e 0x249449a892b113a 0x2ce0058241018a))) (q (q (w 0x1fa062c03300e5 0x106c50d808b0e8e 0x2b8c01a864b0eae 0x2c01ac24107f6) (w 0x22e2c680c480ff 0xd8421d8c7303f5 0x13404589671326 0x1d340b781690246)) (q (w 0x2dec092858d0066 0x287c015408b80fe 0x15b42f68905107a 0x28ac05d858b0ade) (w 0x262c4c183c90876 0x3940fe808b12ba 0x9043a6807f16f6 0x4942c680330016)))))) (q (q (q (q (q (w 0x2494054892a8057 0xcc059802b1242 0x22bc05a402b8b1a 0x2c84032811b0706) (w 0x192c1fd8ae3001a 0x1cc4c0408b8482 0x2dec000804a8167 0x2a2025c2cb0116)) (q (w 0xdc19e893f12fa 0x263c4c5408b82ca 0x12c045895d12ee 0xae005802b012a) (w 0x1c72025c78d05b5 0x1bac2e0805d018e 0x225410981890032 0x6541ef83f30e02))) (q (q (w 0x1e34268888f0dce 0xcc02588ab0876 0x1760fe8617006e 0x16cc0ae83831c79) (w 0x228c02e88b28117 0x2dec12086170116 0x25621d829c80bb 0xc6400c80970281)) (q (w 0x175410981e3016e 0x286c04a88c91116 0x1b9c0ca801307e6 0x22c3c684d1111e) (w 0x1d3407282410c2e 0x2dec02e8125145e 0xac005824100fe 0x17743c68094812f)))) (q (q (q (w 0x25c4c9843b0b16 0x1fc02e812516f6 0x5a204ac00b0056 0x82c04bc16f0136) (w 0xc6c04a895f0256 0x1fc0fe805d024a 0xac00580370066 0x174018889c80bb)) (q (w 0x90401586170116 0x16f406040318016 0x194021811b0706 0x1c2c00a800f1642) (w 0xfec5718699001a 0x3600582410c96 0xdcc56e81370365 0x1de43a0838303be))) (q (q (w 0xa742ea89e7114e 0x1e3413186e70026 0x344bc843b07be 0xf044ad89810d86) (w 0xac01b82410062 0x282400c400d8016 0x29c2da8c87078a 0x22a2007c475081e)) (q (w 0x2a2402240158126 0xcc3a28015024a 0x103c2438241071a 0x5600784750b1a) (w 0x24c449a80b11255 0x2c006800f002a 0x5401f82ca802b 0xad450d867a8057))))) (q (q (q (q (w 0x29c1c184330022 0xf02008c241081e 0x10c200ac0150056 0x2cd4223857900b2) (w 0x16c44bf84750456 0x2c008800c8057 0x6f40e681b88063 0x11cc3c687570026)) (q (w 0x2c20780370c96 0x25f449f8096807f 0xc6c105812b006e 0x229c092803f12f2) (w 0xac4c084870062 0xdc005800d081e 0x5401583c1002a 0x36005800d081e))) (q (q (w 0x1e3c188808d0581 0x90422e8e29066e 0x5600583ef06fe 0xaa4061400d801a) (w 0x2342015c3f71896 0x17fa018c849196e 0x53c526861b08a2 0xaa418887571092)) (q (w 0x10ec112403f8f1e 0x286c1b740438a86 0xcc41bd824100c2 0x3600680ca80b3) (w 0x17630b878d005d 0x1e3427786e7005d 0x2b0c461402f8c2e 0x11fc5888319019e)))) (q (q (q (w 0xf841fa888508f6 0xd8c0478ccf097e 0x1d043a2874706ea 0xe0c21b815d0352) (w 0x345be897512d6 0x60a030c00b0482 0x1b9410184390e02 0x287c32b823880cb)) (q (w 0x145c41e84950e3a 0x2b642f782f70a22 0x39465385c300ca 0x90403088a514e6) (w 0x1d3c49d89710016 0x25642a18b7d12da 0x1fc006896b12ea 0x83a030c00d124e))) (q (q (w 0x1c7438f853305e6 0x33c3bd80a50dd6 0xf4c44281bb02c2 0x230c6678045072a) (w 0x39439e87450e02 0xc341c68ae10d3a 0x25d44b5874f0482 0x103c493807f16fa)) (q (w 0x18400788a508ea 0x2562007c00d0016 0x3400580111a32 0x25a44ba867d0412) (w 0x2c006800f12d6 0x90413f829a801f 0x54007404587de 0x5630b808a801f))))))))) (q (q (q (q (q (q (q (q (w 0x2bb43a084591179 0x1e340ef85d500f2 0x1fac30082d680c3 0xf8c1f283070f12) (w 0xed4588840507c2 0x1d5c03c40658ebe 0x1863c685d500c2 0xf8400e829906e9)) (q (w 0x1841318b1100ca 0x25c43c686e70026 0x249c00889590706 0x544b48975008a) (w 0x34007800b0482 0x14fc29b84c88023 0xbf438e85c10fe2 0x84c20186eb0032))) (q (q (w 0xa8c46183ad0312 0x1c045be8b1107fe 0x6541f083f31436 0x1344447803512b2) (w 0x4c4b480c90c2e 0x1e3411082090dce 0x24ec4b8800b0cfa 0x340088975001e)) (q (w 0x3e3098320801b 0x2e005800d00b1 0xa541fa88610a95 0x100c1f883fe801b) (w 0xf944078a5e8023 0x704410801107c6 0x1cc4b389ed06c2 0x2d9c597401586ae)))) (q (q (q (w 0x761ba83710f16 0x1c046a982ef0e3d 0xeb41f083e50f16 0xc2c58a84030766) (w 0x123439b8086806b 0x14fc1378199055e 0x1e2c3808d530e3e 0xc2c1f083e307ca)) (q (w 0x161c01e8008808b 0x15b411888570bba 0x239413786f50ef6 0x1c7c29f85370dd6) (w 0x27a4185874d1aa6 0x395c1d683ab0902 0xf6119803c8013 0x1fac37c8d750361))) (q (q (w 0x1c0438287030a96 0x120400483ab075a 0x27a43a680451cae 0x2c185803d0eae) (w 0x399c02d81768013 0x1141008110808b 0x6c3bd83ab07fa 0x17f446340458616)) (q (w 0x6437b80450156 0xf4004861d0c36 0xc2c4f489830eae 0x26144c5895d02ba) (w 0xdc019874d002a 0x260058b1d06ae 0xcc45980731151 0x1cc4ae403d806e))))) (q (q (q (q (w 0x4943ed8967008b 0xcc0058009007a 0x372c0234009806e 0xe2422680bd0756) (w 0x9f40cd84050bfa 0x2d540da847113e2 0x37842d685a918d2 0x16d46b1800b017e)) (q (w 0x4f44c9403d82ba 0x14a023c3ab015a 0xbcc1f080a303b6 0x2b3c20283ff1126) (w 0x642288533008e 0xf4300861d0c56 0x121c2da815d1ac6 0x2c4cc86b30eba))) (q (q (w 0x1fac7338aca807b 0x159c18d8bf31a3e 0x136c468803d1166 0xcc005807312aa) (w 0x3400e403d806e 0x7601e8008801b 0x3b40fc824d002d 0x4fa00bc5b50122)) (q (w 0x22a42ae803d9a3e 0x250c4c5830b002e 0xcc0058009003a 0x2cc4bb4009806e) (w 0x2601b80330012 0x5e6d288a11075 0x1bac37c83530e39 0xc742c188d8803b)))) (q (q (q (w 0xa541d5854b0696 0x1d342ee832d0ef6 0xcac31689250a86 0x76c2a1801d0eae) (w 0x27a4496808110fa 0x24492800b0d8a 0x14e2328922808f 0x22ec09483b110d5)) (q (w 0xa40fe874d008e 0x2449280530a86 0x386414940478016 0x11c3f5805b02ee) (w 0x24942a1802900a6 0xdc01981fd0e9a 0x396a023c00b0012 0x11c2a182a306a6))) (q (q (w 0x2436280ff124a 0x10b424840478016 0x842c1808510ae 0xcac0bb83490232) (w 0x14e0298543050e 0x27d202cc58107d9 0x396c1a387030042 0xeac02980590402)) (q (w 0x177c3ab86f70ef6 0x1ccc0148625125a 0x249445d854313d2 0x6426f815d002e) (w 0x180430e861b155e 0x7f4004874d008e 0xdc019800b0d8a 0x225402488aa8043)))))) (q (q (q (q (q (w 0x1ba014c0a913d2 0xa44518047983a 0x6430084df155e 0x16fc0a481cb09b2) (w 0x7f400480210162 0x8601b80330016 0xe542a582e91c95 0x66c05e81c707ba)) (q (w 0xe2445d81a50e66 0x10c40da847114d6 0x378463487470ad2 0x16d46b18a570b5a) (w 0x106425a402982ba 0x28c15d894f0ab6 0x29e400c88bb10fa 0xa4300861d155e))) (q (q (w 0x2c42da815d1ac6 0xa601b80330016 0x372023c1fd008d 0x2254439805383c2) (w 0x1cc468b82e3008e 0x137c07e83ef1b4a 0x18745578a790032 0x1e3c07a81cb0c02)) (q (w 0x2c00480210052 0x472010c0370066 0x9fc465888d00a6 0xb8c5578a790032) (w 0x180430d8d1705d2 0x72c1f78da50e26 0x24010892f0292 0x24a2010c0370066)))) (q (q (q (w 0xdc0108029824e 0xc2010c00b0012 0x118c4f489930092 0xa40108999126a) (w 0x86004800b006e 0xe04006861d002d 0xfbc4c5808302ba 0x3600480211256)) (q (w 0x24ac16780f5013d 0x244c58083001a 0x3607d80098042 0x2c00bc30b0219) (w 0x4943ed89248043 0x2c010889d025e 0x3600680090e9a 0x3600681eb0011))) (q (q (w 0x1d3409787db12cd 0x3407d85671166 0x7d2006c0090016 0xf8438f8e570dd6) (w 0xc2c5d687890e02 0x115411e40218f1a 0x1554567837702f2 0x1de40fa8a311c52)) (q (w 0x345c38f86eb19e6 0x1e1c17482e30e02 0x7343c6830b0e62 0x1acc01086190026) (w 0x24a44c0800b07d2 0x395c37e81f48063 0x73401883e11436 0x24a44c0878d0042))))) (q (q (q (q (w 0x7ac00583e90d66 0xc60068009006e 0x347c4be893f027d 0xc2c01888a7024a) (w 0xdc4c081eb1252 0x26005800d0012 0x363c6805504c1 0x1cfc3a080df06ed)) (q (w 0x2a018c6eb0ef6 0x4b401a403784ce 0xcc36283e51cce 0xd61d9830b0b1a) (w 0x1e2c38080310e3d 0xdc01a84028063 0xcc004867d00e6 0x114005830b0b1a))) (q (q (w 0x24f201ac58d0066 0x22201bc92d14e2 0xcb431280f70c0a 0x150c0fe864f0eae) (w 0x191402140458dd6 0x81c53189ff045e 0xfd41518045125a 0x1c94380878b0a96)) (q (w 0x24ac2a1867d046e 0x11438e40438396 0x150c33e87010e1a 0x181401689c28093) (w 0x1c7431280f70e12 0x1e2c1fa8045065a 0x19f43ab801d0092 0x72c495854303fa)))) (q (q (q (w 0x1ac0288ac2803b 0xc3424b88bb0c8a 0x29c4011820713fe 0xc0c00e892d0502) (w 0x10c17982f90776 0xcc00586c50012 0x249449585430b1a 0x114200ec0350396)) (q (w 0x8e3c580310e16 0x240ae84790039 0x1c7c1ca8a24803b 0xb6380870d0efa) (w 0xce41a5810f070d 0x19fc62040318652 0x1b146d082fb10c6 0xd61d683b30616))) (q (q (w 0x11fc1248b251305 0x10e08781f9189a 0x9ba022c1db18d9 0xc241298bf1040e) (w 0x137c02180451112 0xa2412481f88087 0x10c4ae89cb01da 0xed44638451005a)) (q (w 0x2c541d583b3075a 0xcc362800900e6 0x187430d80190b1a 0xb6005830b003a) (w 0x6c19682471345 0x1d5c37b86250e92 0x249401b85430c96 0x9240cd401b8c02))))))) (q (q (q (q (q (q (w 0x6c2da8df70512 0x284c43e80b90062 0x18040ae881308a2 0x6e30e861b0032) (w 0xc645d84b110e9 0x9242eb829713f9 0x2e4098819b038a 0x284c1d5887d008a)) (q (w 0xc440984510036 0x243a68a79155e 0x18040ae800b0d8a 0x6e30e861b0032) (w 0xc4437487411499 0xb400d82cf1256 0x7430e861b0032 0x5fa00dc15d0012))) (q (q (w 0x22540f084511502 0x137c02388ab03aa 0x186c3808aaf0032 0x72c6d283ef0c02) (w 0x2c401f878f0552 0x2c362800900e6 0x762c680330036 0x70a016c30b0079)) (q (w 0x81c1e488f50472 0x1d34188803f1306 0x24aa018c00b0012 0x1b140fe8031005a) (w 0x22a42c680330016 0x6e00d801d0aba 0xa2c46883950211 0x9f400c824714d6)))) (q (q (q (w 0xf14144873f0ad2 0x16d41d38b69131a 0xaa00ec15d08ea 0x259c00a8935007e) (w 0x266c004800b003a 0x4200ac01b1316 0x1e6c3d08a111cce 0x5bc0a3814b00ee)) (q (w 0x1f6c231801182d2 0x159c459899b12aa 0x5600d800b002a 0x6e00a804b0011) (w 0xc2c72b8d930e3d 0x7457583a4803b 0x1c041f080c90eae 0x223c268816700ba))) (q (q (w 0x54004878d0dce 0x6e00d800b0d8a 0x3243ab82e512cd 0x12c0b3805d1166) (w 0x2c00a801b0dce 0x1b2c0de40158012 0x1cc014401b8c96 0x38400a897712fa)) (q (w 0x1bdc679401d8016 0x1fd456740298eae 0x4643d387a117e2 0x1c06d825d009e) (w 0x25e4103812b1536 0x1b1401081cd0052 0xc2c070897d127e 0x24a400981650f1a))))) (q (q (q (q (w 0x1b9c00580e103d6 0x1e00a801d0012 0x1c45381250059 0x25f400e81eb1252) (w 0x5400580e1127e 0x3582003c01500ce 0x26198837d02ba 0x56003800b0616)) (q (w 0x18042a189c11249 0x18a4316824b00be 0xa7c0ae85e706e6 0xc1e1833106fa) (w 0x5400580031256 0xe7c1df4015800e 0x542c6837d02ba 0x2f6a00ac00709de))) (q (q (w 0x1c0438f82b107ca 0x100c1f083910f16 0x1efc362830b162a 0xd7200ec0070016) (w 0x1dec12187130592 0x1e2c380871f0dd6 0x100c1d583af07c2 0x69c2f38c77162a)) (q (w 0x1efc185874d003a 0x1c277800b0d8a 0x200c42986f48043 0xac45ed83bd054a) (w 0x1c044e4871f09ca 0x100c1f083910f16 0x1d7418586c5162a 0x7406b813e8053)))) (q (q (q (w 0x5401089431152 0x7600587bf0616 0x22ac16c807b1159 0x1bac37b871f003e) (w 0x1efc31485dd0ef6 0x100c1c883ab09de 0x863628b150616 0x2e2c295867f0a99)) (q (w 0x28415582b11062 0x250c454813f17e6 0xae3628b150616 0x137c0158aaf0041) (w 0x1d3400e860106ce 0x1efc00a858d000e 0x27b4505401d8016 0x2c010cb9b0082))) (q (q (w 0x15c016c9311242 0x540e4858d003e 0xc600e80070016 0x24ac16780f508dd) (w 0x76003801d0062 0xf841c883e506b9 0x177463b80318806 0x1c0438f86eb0ef6)) (q (w 0x100c1d583e10f16 0x1efc185874d162a 0x1c277800b0d8a 0x7c01f802c8067) (w 0x1c00580330392 0xb600e80150b1a 0xb6438480051385 0x1bac37b871f003e)))))) (q (q (q (q (q (w 0x14e42ee85df0ef6 0x3cc20186290f7e 0x1b141858b150756 0x2492002c4df09de) (w 0x72400f801b194e 0x18041b38283000a 0x1634003800b005a 0x1600e867d002a)) (q (w 0x5144ae85691755 0x6ac0b487db0b0e 0x1bac3bd85dd08a2 0x1e2c380870b0e3e) (w 0xf8458a83ab0e9a 0x1b14454830b0806 0xd9c26f802a8037 0x54005801b130e))) (q (q (w 0x1400384ef003a 0xaa422b8018802b 0x5449582cf0506 0x1600e8007000a) (w 0x3784634813b0861 0x16d41be8c9f013a 0x662d98038802b 0x3200dc007000a)) (q (w 0x5c4002400d805e 0x760038005005e 0xae00580170391 0x5c45d88e31249) (w 0x14003800b0056 0x1c138802b8036 0x3200ec01d000a 0x14003801d0b62)))) (q (q (q (w 0x360038005005e 0xaa00ec1350199 0xae0038005065e 0x5bc0a2811f01a5) (w 0x7b452283a902da 0x1c01583f703ca 0x3400d800b000a 0x1c1928340801b)) (q (w 0x1c017800d000a 0x26844684005800a 0x7041b0882103ee 0xdf4198899b12aa) (w 0x2abc468400d93da 0x54082860103b6 0xf841ff800d12ce 0x242758b5505ea))) (q (q (w 0x1c4c5837d02ba 0x259a006c00b000a 0x1acc4c5895502a6 0xaac12e40159332) (w 0xeec567807d027e 0x24d44cd89551126 0x4d4148401b9166 0x8bc1bb83d70376)) (q (w 0x100c15583e104ae 0x13c41988405027e 0xa82015c58d003e 0xb650d854b136e) (w 0xf6c11186f91545 0xd9c4a7801a8067 0x89c04c80d8806f 0xb40b081bb026a))))) (q (q (q (q (w 0xbfc01987eb071e 0x6c01582f305ea 0xcc44cd895517e6 0x1634459801f126a) (w 0xf6c00580051316 0x7c00a8037000e 0x1acc4c5858d1166 0x2c00280071332)) (q (w 0x13446a862c8037 0x5bc2f38ced0ade 0x40c468879702d2 0x193c00a84870036) (w 0x34459801f183a 0x24d4005898b0b1a 0x22ca006c007000a 0x64c16240158aae))) (q (q (w 0x2abc4d0862d0a16 0xbd400a88d10bce 0x100c69483ff13da 0xdf40ae84eb07c2) (w 0xec4598b3d1326 0x1634003800d0b32 0x24d44c5899b12aa 0x54a006c00b000a)) (q (w 0x1a445984870d92 0x2c4c5800d0006 0x360028955000e 0x40c3ed827712cd) (w 0xbc00c88b3065e 0x14003800d0016 0xf94057872a800b 0x25e4117804113da)))) (q (q (q (w 0x24fc1be811506de 0xe445cd833112fa 0x229a006c3e1162a 0xc2c201800d0042) (w 0x1d344bb893f12f6 0x3600580e112fa 0x231200ac3cd0039 0x51400f801519ce)) (q (w 0x14040cb843f114e 0x3844bb892903ce 0xe7c2778358802b 0x16641d588a706fa) (w 0x54185800d080a 0x144bb80070662 0xc9a006c00b01c2 0x2c5420183e10f1a))) (q (q (w 0x3840f589290616 0xccc0ba40158016 0x1e3427783eb0eea 0x3400380148033) (w 0xec4cc400d800a 0x260400086b3167a 0x2c0038005001a 0x458a89748003)) (q (w 0x253c20c40058016 0x1e2c15d83671c6e 0x14cc2a1870112b2 0x20d412c871f110a) (w 0x44ba830b0d8a 0x170c58940078016 0x150c653862d0646 0x276c170825c801b)))))))) (q (q (q (q (w 0x13b4405884d04de 0x1d3c018842907ca 0xed400683ad0766 0x1c006c6c50616) (w 0x25d449d897107c2 0xed4461815d0016 0xc2c201800112de 0x1e000800b12ea)) (q (w 0xa2403a82490585 0x256444285b5074e 0x8c3008ca714f2 0x1b14185896b07c2) (w 0xeac005800112ea 0x1c201815d000a 0x25ac00283b51186 0x2c00089750616))) (q (q (w 0x35a4038879a800b 0x100c0088e670226 0x229420283b315ce 0xc2c49d8971000a) (w 0x2c00089750d8a 0x253c1b38028800b 0x6bc0b44007834e 0x35c20183970062)) (q (w 0x256400388c315ca 0x2214079896f0a86 0x333c1d5801f0b32 0x242778b15114a) (w 0x1b1449d8971000a 0x25d4185896b0b1a 0x25b2002c0010016 0x1dcc6f1875701b6)))) (q (q (q (w 0x5fa003c78f17d2 0x1e3c0878de303c2 0x36c37b896c8013 0x2431485dd000e) (w 0x29e444284b1114a 0xfbc00089750d8a 0xa0c0e586010f1e 0x25ac0e583670016)) (q (w 0x400289270002 0x1400b8220800b 0x16000800b12ea 0x343d08b010e3d) (w 0xd46e2858f02a2 0xf942b883430fde 0x2a2c56c83b3075a 0x14e42a08b150806))) (q (w 0x249c1858cb11992 0x1b1449d89710962 0x25d420a88850c12 0x144b4875f0016) (w 0x3c00112d6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,85),(1,12953264180),(2,215),(3,15033638965),(5,40),(7,1013432526067843276),(9,1013431426018582593),(12,125359426568244),(19,1008862947218980889),(29,15504023604),(49,9445201396731224834073),(54,1008923971188064281),(109,77379369491158589524746260),(117,4543539551964088593297492727398429),(121,73751411481228033456209968),(131,125909182693533),(164,1695937),(229,1818817),(260,83569729527861),(272,15100182592),(321,13758898228),(408,1466420),(446,12416393268),(518,122610379243724),(631,2007092),(650,14765531188),(683,10537345076),(746,140752992051357),(920,140752924950702),(945,140752857964701),(1069,17181565118),(1186,123709889871900),(1202,47831507476487),(1256,64877293658137),(1267,134155519885500),(1335,851235858467405865),(1349,35737685065757),(1351,2150098845719631868374422348939268),(1357,4169419059958408093734),(1368,463926291520200745),(1398,77379665161529161589956756),(1418,62126769537065),(1443,140749837844655),(1519,3837377657284981891077),(1569,17614157431096058850378155918396276740),(1624,6510313559),(1783,5838675988),(1824,2150190453584401461496005454520324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2058830 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (w 0x1c45280270411 0x1e000800512d2 0x230c1db83e501d5 0x25a42ab8b150806) (w 0x1c00189270616 0x2c0008975000a 0x2294002806c8007 0x310a004c0010006)) (q (w 0x2f7c6f78cb113a2 0x244b7803b12da 0xeac07985390a82 0x25c4185840512ca) (w 0x25ac4b4875f1276 0x1b140028003114a 0x1c277800b12ea 0x103428a40038002))) (q (q (w 0x249c0e581490506 0xe00080070006 0x41c3b18619001d 0x1e001878d000a) (w 0x1bbc7208a6f0ef1 0x191c32d80250dd6 0x81c3a786c51562 0x2bb42ea896e8013)) (q (w 0x36c12e810f0012 0x1c4b682071536 0x2a2c461894503be 0xc2c3c6893b12e2) (w 0x2c4ba86c50442 0x1cc2003c0010006 0x645a383e10076 0x1c198837d0806)))) (q (q (w 0xc110830b0f1a 0x1e005800112ea 0x44c58a8a8f0805 0x18c2348def0242) (w 0x25a449d89710412 0x884185878d000a 0x2c4ba86c50006 0x160008007114a)) (w 0xf844f3885b0025 0x13bc58a84030756 0x884185878d000a 0x2c00089750006)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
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
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u127 (R u121 (R u91 Z3038 91) 121) 127)
  have u124 := (R u60 Z3052 60)
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2058830 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3601,(R u1 Z3 1),(R u1 Z3 1)⟩,Z894,(R (R (R Z1630 u16 16) u64 64) u160 160),Z2382⟩,⟨⟨Z160,Z3905,Z160,Z160⟩,Z1040,Z1813,Z2610⟩,⟨⟨(R u65 Z437 65),Z4027,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1194,(R u101 Z1940 101),Z2806⟩,⟨⟨Z609,(R Z4129 u120 120),Z609,Z609⟩,(R u91 Z1426 91),Z2126,(R u127 Z3247 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R u1 Z37 1),(R u1 Z37 1)⟩,Z926,Z1658,Z2435⟩,⟨⟨Z184,Z3927,Z184,Z184⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),Z1849,Z2647⟩,⟨⟨Z473,Z4065,Z473,Z473⟩,(R Z1231 u120 120),(R u101 Z1987 101),(R Z2882 u184 184)⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1470 u157 157),Z2209,Z3325⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3747,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z971 91),Z1729,Z2486⟩,⟨⟨(R u15 Z305 15),Z3949,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u85 Z1110 85),(R u37 Z1879 37),Z2663⟩,⟨⟨(R Z509 u106 106),Z4084,(R Z509 u106 106),(R Z509 u106 106)⟩,Z1294,Z2025,(R u121 Z2934 121)⟩,⟨Z718,Z1529,Z2276,Z3412⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3824,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1017,Z1773,Z2568⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z3997,(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,(R u85 Z1158 85),(R u37 Z1906 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u91 Z558 91),Z4107,(R u91 Z558 91),(R u91 Z558 91)⟩,(R u91 Z1368 91),(R Z2058 u120 120),(R u57 Z3013 57)⟩,⟨Z817,Z1553,Z2333,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3613,(R u1 Z11 1),(R u1 Z11 1)⟩,Z899,Z1635,(R u15 Z2389 15)⟩,⟨⟨Z164,Z3909,Z164,Z164⟩,(R u21 Z1048 21),Z1819,(R Z2618 u179 179)⟩,⟨⟨(R u65 Z449 65),Z4035,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1199,(R u37 Z1959 37),(R Z2832 u63 63)⟩,⟨⟨Z613,Z4136,Z613,Z613⟩,Z1434,(R (R Z2141 u44 44) u170 170),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z930 u81 81),(R u37 (R u1 Z1677 1) 37),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176)⟩,⟨⟨Z189,Z3931,Z189,Z189⟩,(R u21 Z1080 21),Z1858,Z2651⟩,⟨⟨Z478,Z4069,Z478,Z478⟩,Z1235,(R u101 Z1997 101),(R u57 Z2917 57)⟩,⟨Z677,(R Z1496 u125 125),(R Z2219 u123 123),Z3352⟩⟩,⟨⟨⟨Z88,Z3773,Z88,Z88⟩,(R u91 Z982 91),Z1737,Z2511⟩,⟨⟨Z333,Z3953,Z333,Z333⟩,Z1129,(R u37 (R Z1888 u5 5) 37),(R u60 Z2667 60)⟩,⟨⟨Z516,Z4089,Z516,Z516⟩,(R (R Z1310 u28 28) u154 154),Z2031,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨Z723,(R u126 Z1536 126),(R u37 Z2285 37),Z3445⟩⟩,⟨⟨⟨Z139,Z3866,Z139,Z139⟩,Z1022,Z1785,Z2581⟩,⟨⟨Z401,Z4005,Z401,Z401⟩,(R u85 Z1168 85),(R u37 Z1911 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R Z4114 u106 106),(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,(R u91 Z1379 91),Z2064,(R u126 Z3197 126)⟩,⟨Z821,(R u91 Z1580 91),Z2344,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,(R u65 Z21 65),(R u65 Z21 65)⟩,Z906,Z1647,Z2409⟩,⟨⟨Z176,Z3913,Z176,Z176⟩,(R u21 Z1057 21),(R (R Z1839 u44 44) u164 164),Z2627⟩,⟨⟨Z460,(R Z4039 u106 106),Z460,Z460⟩,Z1206,(R u37 Z1969 37),(R u127 Z2852 127)⟩,⟨⟨Z617,Z4143,Z617,Z617⟩,(R u21 Z1449 21),(R (R Z2192 u44 44) u171 171),(R u127 Z3300 127)⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3691,(R Z61 u130 130),(R Z61 u130 130)⟩,Z943,(R u101 (R u65 Z1703 65) 101),Z2465⟩,⟨⟨(R Z272 u5 5),Z3935,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1085 21),Z1867,(R u60 Z2655 60)⟩,⟨⟨Z486,Z4073,Z486,Z486⟩,(R u121 (R u91 Z1265 91) 121),Z2009,(R u57 Z2923 57)⟩,⟨(R (R Z692 u16 16) u142 142),Z1506,Z2254,Z3359⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,Z992,Z1757,Z2547⟩,⟨⟨Z353,(R Z3957 u120 120),Z353,Z353⟩,(R u21 Z1133 21),(R u101 Z1892 101),Z2689⟩,⟨⟨(R u15 Z525 15),Z4093,(R u15 Z525 15),(R u15 Z525 15)⟩,(R (R Z1314 u28 28) u154 154),Z2035,(R u57 Z2954 57)⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1540,(R Z2299 u173 173),Z3489⟩⟩,⟨⟨⟨Z149,Z3872,Z149,Z149⟩,Z1027,Z1796,Z2588⟩,⟨⟨Z405,Z4019,Z405,Z405⟩,Z1180,(R u101 Z1932 101),(R Z2774 u62 62)⟩,⟨⟨Z592,(R Z4118 u106 106),Z592,Z592⟩,(R (R u91 Z1390 91) u123 123),(R u57 Z2076 57),(R u126 Z3204 126)⟩,⟨(R Z825 u79 79),(R u127 Z1588 127),(R u126 Z2358 126),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3645,(R u65 Z32 65),(R u65 Z32 65)⟩,Z922,Z1654,(R u127 Z2416 127)⟩,⟨⟨Z180,Z3922,Z180,Z180⟩,(R u85 Z1064 85),Z1845,(R Z2642 u123 123)⟩,⟨⟨Z469,Z4043,Z469,Z469⟩,Z1220,(R u37 Z1973 37),Z2869⟩,⟨⟨(R u15 Z622 15),(R Z4150 u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,(R u21 Z1458 21),Z2198,Z3319⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3742,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z962 u27 27),Z1724,Z2473⟩,⟨⟨Z288,Z3944,Z288,Z288⟩,(R u85 Z1106 85),(R u37 Z1873 37),Z2659⟩,⟨⟨Z497,Z4080,Z497,Z497⟩,(R u121 (R u91 Z1277 91) 121),Z2019,(R u57 Z2928 57)⟩,⟨Z699,Z1517,(R (R Z2270 u106 106) u124 124),Z3382⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3818,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1013 u28 28) u148 148),(R Z1763 u106 106),(R Z2562 u178 178)⟩,⟨⟨Z372,Z3989,Z372,Z372⟩,(R u21 Z1144 21),(R u101 Z1898 101),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u91 Z546 91),(R Z4103 u106 106),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1337,Z2048,(R u126 (R u121 Z2979 121) 126)⟩,⟨(R (R (R u15 Z749 15) u16 16) u143 143),(R u126 Z1544 126),(R u101 Z2320 101),Z3496⟩⟩,⟨⟨⟨Z156,Z3900,Z156,Z156⟩,Z1036,Z1801,Z2592⟩,⟨⟨(R u1 Z414 1),(R Z4023 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1189,(R u101 Z1936 101),(R u126 Z2797 126)⟩,⟨⟨Z599,Z4125,Z599,Z599⟩,(R u91 Z1421 91),(R u121 Z2106 121),(R u126 (R Z3208 u125 125) 126)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1608,Z2370,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3602,(R u1 Z5 1),(R u1 Z5 1)⟩,Z896,(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),Z2383⟩,⟨⟨Z161,Z3906,Z161,Z161⟩,Z1041,Z1814,Z2613⟩,⟨⟨(R u65 Z441 65),Z4028,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1195,(R u101 Z1941 101),Z2812⟩,⟨⟨Z610,Z4133,Z610,Z610⟩,(R u91 Z1428 91),Z2135,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R u1 Z38 1),(R u1 Z38 1)⟩,Z927,Z1659,Z2437⟩,⟨⟨Z185,Z3928,Z185,Z185⟩,Z1076,Z1851,Z2648⟩,⟨⟨Z474,Z4066,Z474,Z474⟩,(R Z1232 u120 120),(R u101 Z1988 101),(R (R Z2884 u64 64) u184 184)⟩,⟨(R (R Z666 u69 69) u79 79),(R u85 Z1475 85),Z2211,Z3327⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3749,(R u65 Z70 65),(R u65 Z70 65)⟩,Z972,Z1732,Z2487⟩,⟨⟨(R u15 Z308 15),(R Z3950 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,(R u85 Z1111 85),(R u37 Z1880 37),(R u60 Z2664 60)⟩,⟨⟨(R Z510 u106 106),Z4085,(R Z510 u106 106),(R Z510 u106 106)⟩,Z1296,Z2028,(R u121 Z2942 121)⟩,⟨Z719,(R u126 Z1530 126),(R u37 Z2278 37),Z3413⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1019,Z1774,Z2573⟩,⟨⟨Z395,Z3999,Z395,Z395⟩,(R u85 Z1159 85),(R u37 Z1907 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z560 u79 79),Z4108,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u91 Z1372 91),(R Z2060 u120 120),(R u57 Z3124 57)⟩,⟨Z818,(R u15 Z1556 15),Z2336,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R u1 Z16 1),(R u1 Z16 1)⟩,Z901,Z1643,(R u15 Z2391 15)⟩,⟨⟨Z165,Z3910,Z165,Z165⟩,(R u21 Z1050 21),Z1822,(R Z2619 u179 179)⟩,⟨⟨(R u65 Z450 65),Z4036,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1200,(R u37 Z1960 37),(R u127 Z2849 127)⟩,⟨⟨Z614,(R Z4137 u120 120),Z614,Z614⟩,Z1437,(R (R Z2143 u44 44) u170 170),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z932 u81 81),(R u37 (R u1 Z1678 1) 37),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176)⟩,⟨⟨Z190,Z3932,Z190,Z190⟩,(R u21 Z1081 21),Z1859,(R u60 Z2652 60)⟩,⟨⟨Z479,Z4070,Z479,Z479⟩,(R u57 Z1242 57),(R u101 Z1998 101),(R u57 Z2918 57)⟩,⟨Z678,Z1500,(R Z2220 u123 123),Z3353⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3774,(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z985 u81 81),Z1750,(R u121 Z2516 121)⟩,⟨⟨Z336,Z3954,Z336,Z336⟩,(R u21 Z1130 21),(R u101 Z1889 101),Z2676⟩,⟨⟨(R u15 Z517 15),Z4090,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1311 u28 28) u154 154),Z2032,(R u60 (R u57 Z2948 57) 60)⟩,⟨(R u15 Z735 15),Z1537,(R u37 Z2287 37),Z3447⟩⟩,⟨⟨⟨Z141,Z3868,Z141,Z141⟩,Z1023,Z1787,Z2583⟩,⟨⟨Z402,Z4006,Z402,Z402⟩,(R u85 Z1169 85),(R u37 Z1912 37),Z2753⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z4115 u106 106),(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R u91 Z1381 91),(R u57 Z2067 57),(R u126 Z3198 126)⟩,⟨Z822,(R u127 Z1583 127),Z2347,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3639,(R u65 Z23 65),(R u65 Z23 65)⟩,Z908,Z1650,(R u127 Z2411 127)⟩,⟨⟨Z177,(R Z3914 u120 120),Z177,Z177⟩,(R u21 (R Z1059 u5 5) 21),(R (R Z1842 u44 44) u164 164),Z2630⟩,⟨⟨Z462,Z4040,Z462,Z462⟩,Z1213,(R u37 Z1970 37),(R Z2855 u120 120)⟩,⟨⟨Z618,(R Z4144 u120 120),Z618,Z618⟩,(R u21 Z1452 21),(R (R Z2193 u44 44) u171 171),(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3694,(R u65 Z62 65),(R u65 Z62 65)⟩,Z946,(R u101 (R u65 Z1704 65) 101),Z2469⟩,⟨⟨Z284,(R Z3936 u120 120),Z284,Z284⟩,(R Z1102 u150 150),Z1868,(R u60 Z2656 60)⟩,⟨⟨Z488,Z4074,Z488,Z488⟩,(R u121 Z1268 121),Z2011,(R u57 Z2925 57)⟩,⟨(R (R Z695 u16 16) u142 142),Z1511,Z2256,Z3373⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3814,(R u1 Z102 1),(R u1 Z102 1)⟩,Z995,(R Z1759 u106 106),Z2548⟩,⟨⟨Z354,Z3981,Z354,Z354⟩,(R u21 Z1140 21),(R u101 Z1894 101),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u15 Z530 15),Z4094,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1334,Z2042,(R u57 Z2955 57)⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R u126 Z1541 126),(R u101 Z2304 101),Z3491⟩⟩,⟨⟨⟨Z150,Z3895,Z150,Z150⟩,Z1030,Z1797,Z2589⟩,⟨⟨Z406,Z4020,Z406,Z406⟩,Z1182,(R u101 Z1933 101),(R Z2777 u62 62)⟩,⟨⟨Z595,(R Z4119 u106 106),Z595,Z595⟩,(R (R u91 Z1391 91) u123 123),(R u57 Z2080 57),(R u126 (R Z3205 u125 125) 126)⟩,⟨(R Z827 u79 79),(R u127 (R u91 Z1592 91) 127),Z2359,Z3546⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3647,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z923,Z1655,(R u127 Z2420 127)⟩,⟨⟨Z181,Z3923,Z181,Z181⟩,(R u85 Z1066 85),Z1846,(R Z2644 u123 123)⟩,⟨⟨Z470,Z4044,Z470,Z470⟩,Z1222,(R u37 Z1974 37),Z2875⟩,⟨⟨(R u15 Z634 15),(R Z4154 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,(R u21 Z1462 21),Z2200,Z3321⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3743,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z967 91),Z1726,Z2482⟩,⟨⟨Z290,Z3946,Z290,Z290⟩,(R u85 Z1107 85),(R u37 Z1874 37),Z2660⟩,⟨⟨Z499,(R Z4081 u106 106),Z499,Z499⟩,(R u121 Z1280 121),Z2020,(R (R u57 Z2929 57) u185 185)⟩,⟨Z700,(R Z1524 u62 62),(R (R Z2272 u106 106) u124 124),Z3385⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3820,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1014 u28 28) u148 148),Z1765,(R Z2563 u178 178)⟩,⟨⟨(R (R Z375 u16 16) u136 136),Z3990,(R (R Z375 u16 16) u136 136),(R (R Z375 u16 16) u136 136)⟩,(R u21 Z1145 21),(R u101 Z1901 101),Z2700⟩,⟨⟨Z547,Z4104,Z547,Z547⟩,Z1338,Z2050,(R u121 Z2981 121)⟩,⟨Z814,(R u126 Z1545 126),(R Z2325 u125 125),Z3498⟩⟩,⟨⟨⟨Z157,Z3901,Z157,Z157⟩,Z1037,Z1808,Z2593⟩,⟨⟨(R u1 Z420 1),Z4024,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1190,(R u101 Z1937 101),Z2798⟩,⟨⟨Z602,Z4126,Z602,Z602⟩,(R u91 Z1422 91),(R u121 Z2109 121),(R u126 (R Z3209 u125 125) 126)⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z1627 u16 16) u28 28) u160 160),(R u126 Z2371 126),Z3560⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3604,(R u1 Z7 1),(R u1 Z7 1)⟩,Z897,(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),(R u15 Z2386 15)⟩,⟨⟨Z162,(R Z3907 u106 106),Z162,Z162⟩,(R u21 Z1044 21),Z1817,(R Z2615 u179 179)⟩,⟨⟨(R u65 Z443 65),Z4029,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1196,Z1957,Z2813⟩,⟨⟨Z611,Z4134,Z611,Z611⟩,Z1431,(R (R Z2138 u44 44) u170 170),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3665,(R u1 Z39 1),(R u1 Z39 1)⟩,Z928,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z186,(R Z3929 u106 106),Z186,Z186⟩,(R u21 Z1077 21),Z1852,(R u60 Z2649 60)⟩,⟨⟨Z475,Z4067,Z475,Z475⟩,(R Z1233 u120 120),(R u101 Z1995 101),(R (R Z2885 u64 64) u184 184)⟩,⟨(R (R Z670 u69 69) u79 79),(R u85 Z1481 85),Z2214,Z3328⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3756,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u91 Z979 91),Z1734,Z2488⟩,⟨⟨(R u15 Z317 15),Z3951,(R u15 Z317 15),(R u15 Z317 15)⟩,(R u85 Z1112 85),(R u37 Z1882 37),(R u60 Z2665 60)⟩,⟨⟨Z512,Z4086,Z512,Z512⟩,Z1305,Z2029,(R u121 Z2943 121)⟩,⟨Z721,Z1532,(R u37 Z2281 37),Z3417⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1020,Z1775,Z2574⟩,⟨⟨Z399,Z4001,Z399,Z399⟩,(R u85 Z1166 85),(R u37 Z1908 37),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z565,Z4109,Z565,Z565⟩,(R u91 Z1373 91),(R Z2062 u120 120),(R (R Z3129 u62 62) u63 63)⟩,⟨Z819,(R u15 Z1561 15),Z2340,Z3506⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3633,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z903,Z1644,(R u15 Z2395 15)⟩,⟨⟨Z173,Z3911,Z173,Z173⟩,(R u21 Z1052 21),Z1825,(R Z2620 u179 179)⟩,⟨⟨Z455,Z4037,Z455,Z455⟩,Z1201,(R u37 Z1961 37),(R u127 Z2850 127)⟩,⟨⟨Z615,Z4141,Z615,Z615⟩,(R Z1446 u124 124),Z2170,(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z934 u81 81),(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176)⟩,⟨⟨(R Z270 u5 5),Z3933,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1082 21),Z1865,Z2653⟩,⟨⟨Z480,Z4071,Z480,Z480⟩,(R u57 Z1245 57),(R u101 Z1999 101),(R u57 Z2921 57)⟩,⟨Z689,Z1501,(R Z2221 u123 123),Z3355⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R u1 Z90 1),(R u1 Z90 1)⟩,Z989,Z1751,(R Z2537 u81 81)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z3955,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u21 Z1131 21),(R u101 Z1890 101),Z2677⟩,⟨⟨(R u15 Z519 15),Z4091,(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1312 u28 28) u154 154),Z2033,(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u15 Z741 15),Z1538,(R u37 Z2290 37),Z3449⟩⟩,⟨⟨⟨Z146,Z3870,Z146,Z146⟩,Z1025,Z1788,Z2586⟩,⟨⟨Z403,(R Z4009 u120 120),Z403,Z403⟩,(R u85 Z1170 85),(R u37 Z1913 37),Z2765⟩,⟨⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R Z4116 u106 106),(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,(R u91 Z1384 91),(R u57 Z2070 57),(R u126 Z3199 126)⟩,⟨Z823,(R u91 Z1584 91),(R Z2353 u62 62),Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,Z920,Z1651,Z2413⟩,⟨⟨Z178,Z3918,Z178,Z178⟩,(R u85 Z1060 85),(R (R Z1843 u44 44) u164 164),Z2639⟩,⟨⟨Z463,Z4041,Z463,Z463⟩,Z1216,(R u37 Z1971 37),Z2862⟩,⟨⟨(R u15 Z619 15),Z4148,(R u15 Z619 15),(R u15 Z619 15)⟩,(R u21 Z1455 21),(R (R Z2194 u44 44) u171 171),Z3317⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R u65 Z63 65),(R u65 Z63 65)⟩,Z955,Z1712,Z2470⟩,⟨⟨Z285,Z3941,Z285,Z285⟩,(R u85 Z1103 85),Z1869,Z2657⟩,⟨⟨Z491,(R Z4075 u120 120),Z491,Z491⟩,(R u121 Z1271 121),Z2016,(R u57 Z2926 57)⟩,⟨(R (R Z697 u16 16) u142 142),Z1512,Z2258,Z3375⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3816,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1001,(R Z1760 u106 106),Z2551⟩,⟨⟨Z359,Z3983,Z359,Z359⟩,(R u21 Z1141 21),(R u101 Z1895 101),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u91 Z541 91),(R Z4095 u120 120),(R u91 Z541 91),(R u91 Z541 91)⟩,Z1335,Z2044,(R u57 Z2956 57)⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),(R u126 Z1542 126),(R u101 Z2313 101),Z3493⟩⟩,⟨⟨⟨Z151,Z3896,Z151,Z151⟩,Z1032,Z1799,Z2590⟩,⟨⟨(R u1 Z408 1),Z4021,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1187,(R u101 Z1934 101),(R Z2778 u62 62)⟩,⟨⟨Z597,(R (R Z4120 u106 106) u120 120),Z597,Z597⟩,(R (R u91 Z1392 91) u123 123),Z2086,(R u126 (R Z3206 u125 125) 126)⟩,⟨(R Z828 u79 79),(R u127 (R u91 Z1597 91) 127),(R u126 Z2365 126),Z3547⟩⟩⟩,⟨⟨⟨⟨Z35,Z3649,Z35,Z35⟩,Z924,Z1656,(R u127 Z2425 127)⟩,⟨⟨Z182,Z3925,Z182,Z182⟩,(R u85 Z1068 85),Z1847,(R Z2645 u123 123)⟩,⟨⟨Z471,Z4045,Z471,Z471⟩,Z1225,(R u101 Z1985 101),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨(R Z643 u5 5),(R Z4155 u120 120),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u21 Z1464 21),Z2203,Z3322⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3745,(R u65 Z67 65),(R u65 Z67 65)⟩,Z969,Z1727,Z2484⟩,⟨⟨Z291,Z3947,Z291,Z291⟩,(R u85 Z1108 85),(R u37 Z1875 37),(R u60 Z2661 60)⟩,⟨⟨Z502,(R Z4082 u106 106),Z502,Z502⟩,Z1288,Z2022,(R u121 Z2932 121)⟩,⟨Z709,(R Z1525 u62 62),(R (R Z2273 u106 106) u124 124),Z3388⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3821,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1015 u28 28) u148 148),Z1770,(R Z2565 u178 178)⟩,⟨⟨(R (R Z377 u16 16) u136 136),Z3993,(R (R Z377 u16 16) u136 136),(R (R Z377 u16 16) u136 136)⟩,(R u85 Z1156 85),(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u91 Z548 91),Z4105,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1339,Z2052,(R u60 (R u57 Z3001 57) 60)⟩,⟨Z815,(R u126 Z1546 126),Z2329,Z3500⟩⟩,⟨⟨⟨Z158,Z3903,Z158,Z158⟩,Z1038,Z1809,Z2594⟩,⟨⟨(R Z429 u137 137),Z4025,(R Z429 u137 137),(R Z429 u137 137)⟩,Z1191,(R u101 Z1938 101),(R u126 Z2799 126)⟩,⟨⟨Z603,Z4127,Z603,Z603⟩,(R u91 Z1423 91),(R Z2112 u106 106),(R u127 Z3245 127)⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u126 Z2375 126),Z3598⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3609,(R u1 Z9 1),(R u1 Z9 1)⟩,Z898,Z1634,Z2387⟩,⟨⟨Z163,Z3908,Z163,Z163⟩,(R u21 Z1046 21),Z1818,(R Z2616 u179 179)⟩,⟨⟨(R u65 Z447 65),(R Z4030 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1197,Z1958,(R Z2830 u63 63)⟩,⟨⟨Z612,Z4135,Z612,Z612⟩,Z1432,(R (R Z2140 u44 44) u170 170),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3666,(R u1 Z40 1),(R u1 Z40 1)⟩,Z929,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2457 u16 16) u44 44) u176 176)⟩,⟨⟨Z187,Z3930,Z187,Z187⟩,(R u21 Z1078 21),Z1854,Z2650⟩,⟨⟨Z477,(R Z4068 u106 106),Z477,Z477⟩,(R Z1234 u120 120),(R u101 Z1996 101),(R u57 Z2916 57)⟩,⟨Z671,(R u85 Z1487 85),(R Z2217 u123 123),Z3351⟩⟩,⟨⟨⟨Z87,Z3765,Z87,Z87⟩,(R u91 Z980 91),Z1735,(R u57 Z2490 57)⟩,⟨⟨(R Z323 u5 5),Z3952,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1128,(R u37 Z1885 37),Z2666⟩,⟨⟨(R u15 Z513 15),Z4087,(R u15 Z513 15),(R u15 Z513 15)⟩,(R (R Z1309 u28 28) u154 154),Z2030,(R u121 Z2944 121)⟩,⟨Z722,(R u126 Z1533 126),(R u37 Z2284 37),Z3420⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3865,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1021,Z1782,Z2579⟩,⟨⟨Z400,Z4003,Z400,Z400⟩,(R u85 Z1167 85),(R u37 Z1910 37),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z567,(R Z4110 u120 120),Z567,Z567⟩,(R u91 Z1375 91),(R Z2063 u120 120),(R u126 Z3196 126)⟩,⟨Z820,(R (R Z1575 u27 27) u63 63),Z2342,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3635,(R u65 Z19 65),(R u65 Z19 65)⟩,Z904,Z1646,(R u15 Z2400 15)⟩,⟨⟨Z175,Z3912,Z175,Z175⟩,(R u21 Z1053 21),Z1831,Z2626⟩,⟨⟨Z459,Z4038,Z459,Z459⟩,Z1202,(R u37 Z1962 37),Z2851⟩,⟨⟨Z616,Z4142,Z616,Z616⟩,Z1447,(R (R Z2191 u44 44) u171 171),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,(R u1 Z45 1),(R u1 Z45 1)⟩,Z936,(R u101 (R u65 Z1698 65) 101),Z2462⟩,⟨⟨(R Z271 u5 5),Z3934,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1083 21),Z1866,Z2654⟩,⟨⟨Z484,Z4072,Z484,Z484⟩,(R Z1256 u27 27),(R u101 Z2000 101),(R u57 Z2922 57)⟩,⟨Z690,Z1503,(R Z2222 u123 123),Z3357⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R u1 Z91 1),(R u1 Z91 1)⟩,Z990,Z1754,Z2541⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3956,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1132 21),(R u101 Z1891 101),Z2683⟩,⟨⟨Z521,Z4092,Z521,Z521⟩,(R Z1313 u154 154),Z2034,(R u60 (R u57 Z2950 57) 60)⟩,⟨(R u15 Z743 15),(R u126 Z1539 126),(R u37 Z2296 37),Z3488⟩⟩,⟨⟨⟨Z148,Z3871,Z148,Z148⟩,Z1026,Z1791,Z2587⟩,⟨⟨Z404,Z4017,Z404,Z404⟩,(R u85 Z1171 85),(R u37 Z1914 37),Z2766⟩,⟨⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R Z4117 u106 106),(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140)⟩,(R (R u91 Z1389 91) u123 123),(R u57 Z2074 57),(R u126 Z3200 126)⟩,⟨(R Z824 u79 79),(R u127 (R u91 Z1586 91) 127),(R Z2354 u62 62),Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,Z921,Z1653,(R u127 Z2414 127)⟩,⟨⟨Z179,Z3920,Z179,Z179⟩,(R u85 Z1062 85),(R (R Z1844 u44 44) u164 164),(R Z2641 u123 123)⟩,⟨⟨Z466,Z4042,Z466,Z466⟩,Z1219,(R u37 Z1972 37),Z2863⟩,⟨⟨(R u15 Z621 15),Z4149,(R u15 Z621 15),(R u15 Z621 15)⟩,(R u21 Z1456 21),(R (R Z2195 u44 44) u171 171),Z3318⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3699,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z957 u27 27),Z1723,Z2471⟩,⟨⟨Z287,Z3943,Z287,Z287⟩,(R u85 Z1104 85),Z1870,(R u60 Z2658 60)⟩,⟨⟨Z496,Z4079,Z496,Z496⟩,(R u121 (R u91 Z1274 91) 121),Z2017,(R u57 Z2927 57)⟩,⟨Z698,Z1514,Z2267,Z3380⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3817,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1011 u28 28) u148 148),(R Z1762 u106 106),Z2560⟩,⟨⟨Z360,Z3987,Z360,Z360⟩,(R u21 Z1142 21),(R u101 Z1896 101),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨Z542,(R Z4096 u120 120),Z542,Z542⟩,Z1336,Z2046,(R u126 (R u121 Z2977 121) 126)⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1543,(R u101 Z2317 101),Z3495⟩⟩,⟨⟨⟨Z155,Z3898,Z155,Z155⟩,Z1033,Z1800,Z2591⟩,⟨⟨(R u1 Z411 1),Z4022,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1188,(R u101 Z1935 101),(R u126 Z2796 126)⟩,⟨⟨Z598,Z4124,Z598,Z598⟩,(R (R u91 Z1393 91) u123 123),(R u121 Z2102 121),(R u126 (R Z3207 u125 125) 126)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1606,(R u126 Z2369 126),Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3651,(R u1 Z36 1),(R u1 Z36 1)⟩,Z925,Z1657,(R Z2430 u79 79)⟩,⟨⟨Z183,Z3926,Z183,Z183⟩,(R u85 Z1073 85),Z1848,(R Z2646 u123 123)⟩,⟨⟨Z472,(R Z4046 u120 120),Z472,Z472⟩,(R Z1230 u120 120),(R u101 Z1986 101),(R (R Z2881 u64 64) u184 184)⟩,⟨Z651,(R u21 Z1467 21),Z2207,Z3323⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3746,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u91 Z970 91),Z1728,Z2485⟩,⟨⟨(R Z296 u69 69),Z3948,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1109 85),(R u37 Z1876 37),(R u60 Z2662 60)⟩,⟨⟨(R Z507 u106 106),Z4083,(R Z507 u106 106),(R Z507 u106 106)⟩,Z1293,Z2023,(R u121 Z2933 121)⟩,⟨Z710,Z1527,(R (R Z2275 u106 106) u124 124),Z3390⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1016,Z1771,(R Z2567 u178 178)⟩,⟨⟨(R (R Z378 u16 16) u136 136),(R Z3995 u106 106),(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,(R u85 Z1157 85),Z1905,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u91 Z554 91),Z4106,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1340,Z2055,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z816,Z1547,Z2330,Z3501⟩⟩,⟨⟨⟨Z159,Z3904,Z159,Z159⟩,Z1039,Z1811,Z2606⟩,⟨⟨(R u65 Z434 65),Z4026,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1193,(R u101 Z1939 101),(R Z2802 u120 120)⟩,⟨⟨Z608,Z4128,Z608,Z608⟩,(R u91 Z1425 91),Z2124,(R u127 Z3246 127)⟩,⟨Z883,(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R Z2377 u106 106),Z3599⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
