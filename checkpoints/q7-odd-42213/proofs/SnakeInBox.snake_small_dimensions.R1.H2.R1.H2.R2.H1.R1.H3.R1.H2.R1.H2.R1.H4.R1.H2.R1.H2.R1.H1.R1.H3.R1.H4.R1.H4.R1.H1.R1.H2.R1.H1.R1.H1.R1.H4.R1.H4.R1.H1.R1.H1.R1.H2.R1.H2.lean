import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 57349) (lf 5436465223) (lf 16577781943) (lf 57349)) (node (lf 88859811120685952352403462) (lf 1810525) (lf 3178789) (lf 88859811120685952352403462)) (node (lf 12282405043) (lf 140752589668572) (lf 17046683664) (lf 12282405043)) (node (lf 17248526513) (lf 1135037413930401964) (lf 16913031292) (lf 17248526513))) (node (node (lf 1728659) (lf 6510223439) (lf 68727664902236) (lf 1728659)) (node (lf 1925293) (lf 139103322218715) (lf 3211569) (lf 1925293)) (node (lf 104465887019174) (lf 9003074083391570215076) (lf 12080021544) (lf 104465887019174)) (node (lf 55531042086981) (lf 60480119504944) (lf 138552827412566) (lf 55531042086981))) (node (node (lf 12751945870) (lf 14430134419) (lf 572024230805094494) (lf 12751945870)) (node (lf 15906250925) (lf 69825498701903) (lf 3162443) (lf 15906250925)) (node (lf 8389107771) (lf 7047274597) (lf 116560312827956) (lf 8389107771)) (node (lf 15638077639) (lf 2007219) (lf 16912449643) (lf 15638077639))) (node (node (lf 55528894308389) (lf 122060220809414) (lf 3162371) (lf 55528894308389)) (node (lf 16040583343) (lf 14967038159) (lf 3285391) (lf 16040583343)) (node (lf 1432213954964701230) (lf 1941739) (lf 12214689846) (lf 1432213954964701230)) (node (lf 1794243) (lf 16443547829) (lf 1794243) (lf 1794243)))) (node (node (node (lf 1335443) (lf 7449731143) (lf 8389615707) (lf 1335443)) (node (lf 26940786663461) (lf 68725718605909) (lf 3162407) (lf 26940786663461)) (node (lf 1482805) (lf 6913040483) (lf 12215148598) (lf 1482805)) (node (lf 17181425840) (lf 8523735087) (lf 123159530176596) (lf 17181425840))) (node (node (lf 1745077) (lf 15101206735) (lf 139104127525053) (lf 1745077)) (node (lf 1532067) (lf 139103322218701) (lf 3211583) (lf 1532067)) (node (lf 135252682399910) (lf 4353927054535982596166) (lf 14227767336) (lf 135252682399910)) (node (lf 14295867589) (lf 974899) (lf 15033262176) (lf 14295867589))) (node (node (lf 158336117121040) (lf 5704925252) (lf 572022031244836926) (lf 158336117121040)) (node (lf 3288719399) (lf 123710025195735) (lf 3293515) (lf 3288719399)) (node (lf 8389107757) (lf 7047274537) (lf 126455917625396) (lf 8389107757)) (node (lf 647245) (lf 2023603) (lf 139654889193596) (lf 647245))) (node (node (lf 88255274414894044026257412) (lf 1108007568553951430) (lf 3252619) (lf 88255274414894044026257412)) (node (lf 3288719377) (lf 1843297) (lf 3219847) (lf 3288719377)) (node (lf 12819292335) (lf 1941613) (lf 14227767363) (lf 12819292335)) (node (lf 5436448837) (lf 974935) (lf 5436448837) (lf 5436448837)))) (node (node (node (lf 4630814725) (lf 16040730831) (lf 114248139091603012690067514) (lf 4630814725)) (node (lf 57177826205732) (lf 68725987057749) (lf 3309863) (lf 57177826205732)) (node (lf 4026966052) (lf 55531981545509) (lf 14362632278) (lf 4026966052)) (node (lf 581699) (lf 1144045712696983758) (lf 15772319828) (lf 581699))) (node (node (lf 1252030384766599174) (lf 5839167571) (lf 9445872513899808129212) (lf 1252030384766599174)) (node (lf 3288703013) (lf 1135030266232520916) (lf 3178821) (lf 3288703013)) (node (lf 8254890043) (lf 9076870068535266394310) (lf 15435874344) (lf 8254890043)) (node (lf 1630279) (lf 811091) (lf 126459138850916) (lf 1630279))) (node (node (lf 811043) (lf 52232641470487) (lf 9445881521099733975230) (lf 811043)) (node (lf 7449468967) (lf 140202833862871) (lf 3211615) (lf 7449468967)) (node (lf 16980091061) (lf 860201) (lf 139650057355316) (lf 16980091061)) (node (lf 12175328519692063703106) (lf 1859795) (lf 12175328519692063703106) (lf 12175328519692063703106))) (node (node (lf 1368103) (lf 6376087635) (lf 3326211) (lf 1368103)) (node (lf 11215841098488869093392) (lf 53332555735073) (lf 12080021520) (lf 11215841098488869093392)) (node (lf 17114325167) (lf 8389501005) (lf 15033172035) (lf 17114325167)) (node (lf 7315497029) (lf 8523800631) (lf 7315497029) (lf 7315497029)))) (node (node (node (lf 13825851535) (lf 16040845519) (lf 17114816731) (lf 13825851535)) (node (lf 10994736881380318609442) (lf 6241820749) (lf 3244331) (lf 10994736881380318609442)) (node (lf 34638307581975) (lf 468429893160960036) (lf 1335403) (lf 34638307581975)) (node (lf 1630403) (lf 7449976881) (lf 125358687682646) (lf 1630403))) (node (node (lf 119859250946194) (lf 5839151123) (lf 69827243663455) (lf 119859250946194)) (node (lf 7315234853) (lf 53332690034775) (lf 3211591) (lf 7315234853)) (node (lf 16845889723) (lf 9076870068535266164902) (lf 17046683688) (lf 16845889723)) (node (lf 14430101703) (lf 2023669) (lf 15435915366) (lf 14430101703))) (node (node (lf 1859747) (lf 531476438915366934) (lf 141304359002337) (lf 1859747)) (node (lf 11879702671) (lf 17114603743) (lf 3342691) (lf 11879702671)) (node (lf 1564735) (lf 893035) (lf 117659958689846) (lf 1564735)) (node (lf 1925325) (lf 16980549861) (lf 1925325) (lf 1925325))) (node (node (lf 56628540153895) (lf 14967087323) (lf 3293463) (lf 56628540153895)) (node (lf 3959857203) (lf 53332488618016) (lf 14362001424) (lf 3959857203)) (node (lf 12819292335) (lf 110016824868412175078228012) (lf 15436636262) (lf 12819292335)) (node (lf 15906513101) (lf 17114783975) (lf 15906513101) (lf 15906513101))))) (node (node (node (node (lf 155653) (lf 6376005711) (lf 16577650871) (lf 155653)) (node (lf 127005875364007) (lf 53332555817045) (lf 3227941) (lf 127005875364007)) (node (lf 12550840499) (lf 1153045214564942032) (lf 327715) (lf 12550840499)) (node (lf 12752224432) (lf 1957999) (lf 17046683715) (lf 12752224432))) (node (node (lf 1482899) (lf 6510223437) (lf 68727664902204) (lf 1482899)) (node (lf 1433763) (lf 139103053766869) (lf 3326257) (lf 1433763)) (node (lf 1107989974220161190) (lf 1892455) (lf 12214255656) (lf 1107989974220161190)) (node (lf 55531042021381) (lf 59380607877168) (lf 139652339056726) (lf 55531042021381))) (node (node (lf 14899724442) (lf 1744981) (lf 572024230805094462) (lf 14899724442)) (node (lf 15906218149) (lf 69825364451415) (lf 3195211) (lf 15906218149)) (node (lf 4094074925) (lf 57731273498665) (lf 117659824472116) (lf 4094074925)) (node (lf 1908935) (lf 2056439) (lf 16913358972) (lf 1908935))) (node (node (lf 55528088969221) (lf 135254830145746) (lf 3187075) (lf 55528088969221)) (node (lf 16040452239) (lf 17114587351) (lf 3252619) (lf 16040452239)) (node (lf 12819325111) (lf 1958123) (lf 15772074038) (lf 12819325111)) (node (lf 1925339) (lf 16443416757) (lf 1925339) (lf 1925339)))) (node (node (node (lf 1597587) (lf 7449862223) (lf 8389615675) (lf 1597587)) (node (lf 468400752277372964) (lf 6241869909) (lf 3211559) (lf 468400752277372964)) (node (lf 32988906012708) (lf 106993846205060452603936802) (lf 1335363) (lf 32988906012708)) (node (lf 17181409456) (lf 69826438291535) (lf 125358553464916) (lf 17181409456))) (node (node (lf 14228553874) (lf 15101206733) (lf 9445872513900345131228) (lf 14228553874)) (node (lf 1925307) (lf 139103053717709) (lf 3277119) (lf 1925307)) (node (lf 1107989974220161190) (lf 4353927054535982596134) (lf 14362001448) (lf 1107989974220161190)) (node (lf 15369609413) (lf 1007715) (lf 15772418144) (lf 15369609413))) (node (node (lf 303139) (lf 6174711876) (lf 140204578824383) (lf 303139)) (node (lf 4228259887) (lf 140202833862875) (lf 3342667) (lf 4228259887)) (node (lf 12685107381) (lf 860261) (lf 12080472116) (lf 12685107381)) (node (lf 745551) (lf 2056419) (lf 745551) (lf 745551))) (node (node (lf 125906229502117) (lf 1794139) (lf 3260675) (lf 125906229502117)) (node (lf 26941055115281) (lf 53332690051153) (lf 3342715) (lf 26941055115281)) (node (lf 1564855) (lf 8389501029) (lf 14228676692) (lf 1564855)) (node (lf 6241787981) (lf 974903) (lf 6241787981) (lf 6241787981)))) (node (node (node (lf 2617434119) (lf 14966972615) (lf 17114833147) (lf 2617434119)) (node (lf 385069) (lf 6510321749) (lf 3326247) (lf 385069)) (node (lf 1098981675319574692) (lf 59930162274341) (lf 15033720928) (lf 1098981675319574692)) (node (lf 680003) (lf 1076488969238724782) (lf 138552693194836) (lf 680003))) (node (node (lf 1252047976952643590) (lf 6107603027) (lf 9335178535360133824700) (lf 1252047976952643590)) (node (lf 4094042157) (lf 1135030266232520908) (lf 3227973) (lf 4094042157)) (node (lf 4228341811) (lf 9076870068535266394278) (lf 876584) (lf 4228341811)) (node (lf 56630687948871) (lf 811059) (lf 15301697636) (lf 56630687948871))) (node (node (lf 1351843) (lf 52232641372183) (lf 9445881521099197104318) (lf 1351843)) (node (lf 7449600047) (lf 15101321431) (lf 3318163) (lf 7449600047)) (node (lf 16980091053) (lf 15638257893) (lf 12214362166) (lf 16980091053)) (node (lf 1695949) (lf 1859763) (lf 1695949) (lf 1695949))) (node (node (lf 30239724216359) (lf 8255168603) (lf 3350935) (lf 30239724216359)) (node (lf 11879694508) (lf 53332622934096) (lf 12214255632) (lf 11879694508)) (node (lf 2089151) (lf 8389500973) (lf 15033983072) (lf 2089151)) (node (lf 7315628109) (lf 7986798679) (lf 7315628109) (lf 7315628109)))) (node (node (node (lf 3422740499) (lf 14966972559) (lf 17114816699) (lf 3422740499)) (node (lf 1433773) (lf 8389369941) (lf 3260715) (lf 1433773)) (node (lf 531458844581576742) (lf 9003074085041039229124) (lf 1925283) (lf 531458844581576742)) (node (lf 1728707) (lf 7315529777) (lf 126458199326806) (lf 1728707))) (node (node (lf 6241624091) (lf 14430150867) (lf 69827243532351) (lf 6241624091)) (node (lf 7315365933) (lf 69825498701915) (lf 3227975) (lf 7315365933)) (node (lf 1548349) (lf 9076870067985174806694) (lf 100067638165556) (lf 1548349)) (node (lf 15503909063) (lf 2056437) (lf 15772467302) (lf 15503909063))) (node (node (lf 1351717) (lf 531472590289027094) (lf 17249067261) (lf 1351717)) (node (lf 16040468655) (lf 140202699612375) (lf 3195245) (lf 16040468655)) (node (lf 69823216705591) (lf 909419) (lf 123157516910646) (lf 69823216705591)) (node (lf 1695939) (lf 16980549845) (lf 1695939) (lf 1695939))) (node (node (lf 56627600613383) (lf 14832853203) (lf 3326231) (lf 56627600613383)) (node (lf 3557187603) (lf 141302345474257) (lf 15033171984) (lf 3557187603)) (node (lf 17114325175) (lf 139104127590605) (lf 1925187) (lf 17114325175)) (node (lf 15906480325) (lf 17114783959) (lf 15906480325) (lf 15906480325))))) (node (node (node (node (lf 155655) (lf 7449747535) (lf 2056315) (lf 155655)) (node (lf 100067236438178) (lf 68725987057755) (lf 3309861) (lf 100067236438178)) (node (lf 12550856883) (lf 140752589668560) (lf 1335336) (lf 12550856883)) (node (lf 17181425852) (lf 8523735143) (lf 17047249022) (lf 17181425852))) (node (node (lf 1745043) (lf 6510223377) (lf 68727664771132) (lf 1745043)) (node (lf 1532079) (lf 123709890928845) (lf 3277107) (lf 1532079)) (node (lf 135252682399922) (lf 56631493189671) (lf 548904) (lf 135252682399922)) (node (lf 11953868503918561476612) (lf 1007735) (lf 125359358771296) (lf 11953868503918561476612))) (node (node (lf 14899724430) (lf 50583239802948) (lf 572024230804963390) (lf 14899724430)) (node (lf 15906349229) (lf 69825364418639) (lf 3244363) (lf 15906349229)) (node (lf 68723570810925) (lf 860263) (lf 123157382692916) (lf 68723570810925)) (node (lf 1908933) (lf 2023651) (lf 17046683755) (lf 1908933))) (node (node (lf 55528894275589) (lf 135254360342726) (lf 3195139) (lf 55528894275589)) (node (lf 1450033) (lf 17114587343) (lf 3162491) (lf 1450033)) (node (lf 1564859) (lf 1925347) (lf 138550679928886) (lf 1564859)) (node (lf 1053962173398220994) (lf 1040503) (lf 1053962173398220994) (lf 1053962173398220994)))) (node (node (node (lf 13020446866) (lf 14027448519) (lf 8523833435) (lf 13020446866)) (node (lf 57177356419108) (lf 8389369947) (lf 3227943) (lf 57177356419108)) (node (lf 4026966066) (lf 15504023779) (lf 1597603) (lf 4026966066)) (node (lf 1597507) (lf 140203773452463) (lf 126458065109076) (lf 1597507))) (node (node (lf 47832446984211) (lf 123159329751244) (lf 9445872513900345131196) (lf 47832446984211)) (node (lf 1053944579064430754) (lf 9298167940976811344076) (lf 3326271) (lf 1053944579064430754)) (node (lf 4228358203) (lf 4353900032388126785574) (lf 15033172008) (lf 4228358203)) (node (lf 15369674949) (lf 1007699) (lf 138553498501216) (lf 15369674949))) (node (node (lf 319523) (lf 1098999269653364932) (lf 9445881521099734106334) (lf 319523)) (node (lf 7449485359) (lf 15101321435) (lf 3178833) (lf 7449485359)) (node (lf 16980091067) (lf 7047258153) (lf 15772057652) (lf 16980091067)) (node (lf 876623) (lf 2056403) (lf 876623) (lf 876623))) (node (node (lf 98967590576290) (lf 6376104027) (lf 3293443) (lf 98967590576290)) (node (lf 3288703017) (lf 53332690051105) (lf 1335312) (lf 3288703017)) (node (lf 17114325175) (lf 7315693645) (lf 14362001475) (lf 17114325175)) (node (lf 7315529805) (lf 8523800679) (lf 7315529805) (lf 7315529805)))) (node (node (node (lf 4764917767) (lf 16040714439) (lf 16980599003) (lf 4764917767)) (node (lf 483373) (lf 6510321741) (lf 3162411) (lf 483373)) (node (lf 1499191) (lf 486445941139456068) (lf 15302156388) (lf 1499191)) (node (lf 811075) (lf 1144045712696787118) (lf 139652204838996) (lf 811075))) (node (node (lf 1269787) (lf 5704933395) (lf 9445872510601273245884) (lf 1269787)) (node (lf 7315267629) (lf 1135030266232471756) (lf 3293509) (lf 7315267629)) (node (lf 8254906427) (lf 8781695141208057757862) (lf 1925160) (lf 8254906427)) (node (lf 12027664488512300269574) (lf 679987) (lf 15772450916) (lf 12027664488512300269574))) (node (node (lf 1368227) (lf 531476438915366982) (lf 9445881518900173848766) (lf 1368227)) (node (lf 11879702695) (lf 140202833862863) (lf 3228003) (lf 11879702695)) (node (lf 139100905971885) (lf 15638249700) (lf 13087719478) (lf 139100905971885)) (node (lf 1679555) (lf 1728691) (lf 1679555) (lf 1679555))) (node (node (lf 56628003282983) (lf 8255135771) (lf 3211543) (lf 56628003282983)) (node (lf 1466419) (lf 53332622934048) (lf 1597456) (lf 1466419)) (node (lf 12819325111) (lf 7315497005) (lf 15301640259) (lf 12819325111)) (node (lf 14027432133) (lf 7986798647) (lf 14027432133) (lf 14027432133)))) (node (node (node (lf 369322658980085779) (lf 16040714383) (lf 2072701) (lf 369322658980085779)) (node (lf 1417379) (lf 8389369933) (lf 3309867) (lf 1417379)) (node (lf 531458844581576726) (lf 9003074085041039229092) (lf 16912769148) (lf 531458844581576726)) (node (lf 1859779) (lf 60480388137040) (lf 14362173526) (lf 1859779))) (node (node (lf 6241624097) (lf 14698586323) (lf 69826975227999) (lf 6241624097)) (node (lf 11879686309) (lf 53332690001999) (lf 3293511) (lf 11879686309)) (node (lf 4094124085) (lf 1908841) (lf 12080144436) (lf 4094124085)) (node (lf 1035945575865442498) (lf 2007267) (lf 138553901154406) (lf 1035945575865442498))) (node (node (lf 29140078370853) (lf 531476438915268630) (lf 17249067233) (lf 29140078370853)) (node (lf 11745419407) (lf 14967070935) (lf 3309933) (lf 11745419407)) (node (lf 69823216672815) (lf 876643) (lf 125356540198966) (lf 69823216672815)) (node (lf 1794255) (lf 16980549813) (lf 1794255) (lf 1794255))) (node (node (lf 56628540137479) (lf 16846135515) (lf 3277083) (lf 56628540137479)) (node (lf 3691405331) (lf 1153045214564942032) (lf 15301640208) (lf 3691405331)) (node (lf 17114325167) (lf 139104127590573) (lf 1925315) (lf 17114325167)) (node (lf 15906611405) (lf 17114783927) (lf 15906611405) (lf 15906611405))))) (node (node (node (node (lf 9518817198302440767492) (lf 6375989319) (lf 8523849851) (lf 9518817198302440767492)) (node (lf 126455515504802) (lf 6510321755) (lf 3326245) (lf 126455515504802)) (node (lf 12282388627) (lf 140752589652176) (lf 12080930868) (lf 12282388627)) (node (lf 140750240579760) (lf 8523735119) (lf 117661971955796) (lf 140750240579760))) (node (node (lf 14295670931) (lf 12396644407632502292496) (lf 68726725247036) (lf 14295670931)) (node (lf 1925295) (lf 139103322218709) (lf 3309875) (lf 1925295)) (node (lf 135252212596902) (lf 61029808136231) (lf 1597480) (lf 135252212596902)) (node (lf 11953940561512599404548) (lf 974931) (lf 126458870415456) (lf 11953940561512599404548))) (node (node (lf 6509830161) (lf 6174711890) (lf 572024230268092478) (lf 6509830161)) (node (lf 1433647) (lf 12913288357932669026382) (lf 3260747) (lf 1433647)) (node (lf 8389107765) (lf 7047274537) (lf 125356405981236) (lf 8389107765)) (node (lf 127557309087940) (lf 2023635) (lf 17047576702) (lf 127557309087940))) (node (node (lf 88255274378863047984037892) (lf 135254830145734) (lf 3227907) (lf 88255274378863047984037892)) (node (lf 3288719401) (lf 9371954918371161194702) (lf 3187075) (lf 3288719401)) (node (lf 17114325179) (lf 2056427) (lf 139650191573046) (lf 17114325179)) (node (lf 1679437) (lf 974951) (lf 1679437) (lf 1679437)))) (node (node (node (lf 4630618117) (lf 14966989007) (lf 8523833403) (lf 4630618117)) (node (lf 57177826205734) (lf 53332555767885) (lf 3260711) (lf 57177826205734)) (node (lf 3557179428) (lf 1876069) (lf 14228414548) (lf 3557179428)) (node (lf 565315) (lf 140203773255855) (lf 14227955796) (lf 565315))) (node (node (lf 47832446984199) (lf 1728595) (lf 9445872513900345000124) (lf 47832446984199)) (node (lf 1417261) (lf 1008927827197329612) (lf 3350935) (lf 1417261)) (node (lf 4094124083) (lf 4353927054535982366758) (lf 15301640232) (lf 4094124083)) (node (lf 125908377247941) (lf 1007667) (lf 139653010145376) (lf 125908377247941))) (node (node (lf 417827) (lf 1761367) (lf 9445881521099734106302) (lf 417827)) (node (lf 4228243495) (lf 123710025162959) (lf 3211601) (lf 4228243495)) (node (lf 12685058221) (lf 7047258153) (lf 138550545711156) (lf 12685058221)) (node (lf 876635) (lf 2056371) (lf 876635) (lf 876635))) (node (node (lf 125355869642914) (lf 8255152219) (lf 3318163) (lf 125355869642914)) (node (lf 3288670225) (lf 53332689952801) (lf 327696) (lf 3288670225)) (node (lf 1564847) (lf 7315693613) (lf 14362894422) (lf 1564847)) (node (lf 6241755205) (lf 8523800663) (lf 6241755205) (lf 6241755205)))) (node (node (node (lf 4765048839) (lf 13893165199) (lf 16980598971) (lf 4765048839)) (node (lf 876603) (lf 8389402717) (lf 3195179) (lf 876603)) (node (lf 30239992635415) (lf 486445941139456036) (lf 15436374118) (lf 30239992635415)) (node (lf 1614019) (lf 7449976913) (lf 123159664394326) (lf 1614019))) (node (node (lf 1270064576834265106) (lf 6107619411) (lf 2089087) (lf 1270064576834265106)) (node (lf 4094009381) (lf 1826911) (lf 3342661) (lf 4094009381)) (node (lf 8254873627) (lf 9076843046387410583718) (lf 16912449576) (lf 8254873627)) (node (lf 12027736546106338197510) (lf 549504032302579762) (lf 139653278580836) (lf 12027736546106338197510))) (node (node (lf 1466531) (lf 423386199232135190) (lf 9408965512754617893054) (lf 1466531)) (node (lf 12819243183) (lf 15101321423) (lf 3309923) (lf 12819243183)) (node (lf 1135011022429913260) (lf 1925227) (lf 116560447045686) (lf 1135011022429913260)) (node (lf 1794253) (lf 9224480056518695862450) (lf 1794253) (lf 1794253))) (node (node (lf 30239321546759) (lf 4501428942933745877018) (lf 3277079) (lf 30239321546759)) (node (lf 3691421747) (lf 53332622835744) (lf 14227767312) (lf 3691421747)) (node (lf 17114325179) (lf 68726792429645) (lf 15302418532) (lf 17114325179)) (node (lf 14832771277) (lf 7986667575) (lf 14832771277) (lf 14832771277)))) (node (node (node (lf 1269907) (lf 1712209) (lf 68727732019261) (lf 1269907)) (node (lf 1532077) (lf 123709890978005) (lf 3326251) (lf 1532077)) (node (lf 531454995955236886) (lf 9003056068993060733092) (lf 17046986878) (lf 531454995955236886)) (node (lf 1613893) (lf 60480388137008) (lf 15772336214) (lf 1613893))) (node (node (lf 32987496529932) (lf 14698602707) (lf 69826438225983) (lf 32987496529932)) (node (lf 12685025453) (lf 69825498701911) (lf 3342663) (lf 12685025453)) (node (lf 68723570860085) (lf 7047274597) (lf 13087703092) (lf 68723570860085)) (node (lf 14027382981) (lf 2007251) (lf 139653412798566) (lf 14027382981))) (node (node (lf 29139809902597) (lf 1108007568553951430) (lf 17249050849) (lf 29139809902597)) (node (lf 16040452263) (lf 140202699579599) (lf 3342701) (lf 16040452263)) (node (lf 1432179320012849198) (lf 1007723) (lf 126456051843126) (lf 1432179320012849198)) (node (lf 1925327) (lf 16443547861) (lf 1925327) (lf 1925327))) (node (node (lf 88859811084653856798556166) (lf 14832853147) (lf 3211553) (lf 88859811084653856798556166)) (node (lf 92484965266054652776169490) (lf 123709958095056) (lf 1925136) (lf 92484965266054652776169490)) (node (lf 12819341489) (lf 1067481769849749676) (lf 16912449603) (lf 12819341489)) (node (lf 1695823) (lf 16577781975) (lf 1695823) (lf 1695823))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x952208c35f0821 0x4a22e5c1b3057a 0x492090c1210792 0x101c22241298202) (w 0x173e11882588b9b 0x59e0b381710159 0x17461d383ad0889 0x95a2e9c45d060d)) (q (w 0x10c212bc25d074e 0x97a12ec4350776 0x46a1ddc3fb05be 0x2640ae843180e6) (w 0x11a4240849900ce 0x1c230846708c6 0xf4c199443587e2 0xe1422143c98792))) (q (q (w 0xf1c1e6844c8bab 0xb5c16681e48baf 0xea41da82588bb3 0x177607b811c8bb7) (w 0x177e1ed84130855 0x98a2f0c231048d 0x101c21245e387f6 0x9841e382668bcb)) (q (w 0x99e16781b904c3 0x179e08381050071 0x2b2247c4e1091d 0x10ba0b2c16502de) (w 0xf740b7c41308b6 0x117418045e982a2 0x55421745eb85b2 0xe822f6c4590826)))) (q (q (q (w 0x5ec09045ef868a 0x17ce0bd81248be3 0x6ec19b45f587fa 0x9d409b80368bef) (w 0x4de0dd8264806f 0x43a13ac4070881 0xb4c13145f981ee 0x6a60d4824c8bf7)) (q (w 0x110a2fec4130859 0x11d401845ff87ca 0x180e23a80328c03 0x181629480290a41) (w 0x1652237c46f08f1 0x111223cc5510052 0x134c2644607880a 0x182604c81d1093a))) (q (q (w 0x622305c151085d 0x11cc24f460d82e6 0x8c4124449f8132 0x18460b980448c1f) (w 0x178a309c3b30631 0x11cc23d461585c6 0x185e05e80ac88f7 0x99230cc16b0249)) (q (w 0xda412e461b87aa 0x187e16982608c3b 0x49a310c40d0889 0x102311c3c707aa) (w 0xff40934625803e 0x127624e80988c4f 0x1122314c2d90609 0xf04215462b870a))))) (q (q (q (q (w 0xc241c283288783 0x184616c86108c5b 0x15c2848403024d 0x51c212462f80aa) (w 0xdac2134631852e 0x18d60d6831e8c67 0x119a31bc3b50219 0x18e6003849909c6)) (q (w 0xc6c18f80c30701 0x18f627184c48c77 0x18fe1f782bf04a9 0x11c2320c0f70235) (w 0x564303447188e6 0x181e030808a88e7 0x4140564643869a 0x191e20384208c8b))) (q (q (w 0x952324c293048d 0x2b2325c23107ee 0x89417b441b8836 0x11a423380068c9b) (w 0x11a61da824688cf 0x1914092464f821e 0x44a322c0550106 0x18e404c46518202)) (q (w 0x194e1d7810c8c73 0x108224cc4990131 0xc5232ac247075a 0x13140e846578756) (w 0x52e0a580ac898b 0xc7232cc3ad0849 0xebc222465b86fa 0x118c23080068cbb)))) (q (q (q (w 0x118e0b5818288c3 0x106a32fc16d089d 0x104c227441b86ce 0x198e1b584208cc3) (w 0x1092332c17b08ad 0x492333c10d075e 0xafc29c466981ea 0xa4c2f0466b8a56)) (q (w 0x19be0a3810c8cdb 0x108a338c23b04c5 0x62339c373028a 0x53c0a5467581ba) (w 0x53e1c484408297 0xc7233bc2d305fd 0xc5a33cc31f03f6 0x19f6087867b8766))) (q (q (w 0x44a33fc29b0bc1 0x30421683cf017a 0x1a0e1c284408d03 0x2b2342c29b048d) (w 0xb2412f4687871a 0x9041324689847e 0x170c0a5468b8806 0xb64228468d82a2)) (q (w 0x1a46184832a8d1f 0x1a4e203829b0849 0x27c081806f0225 0x40e10a8394813f) (w 0xc1a34ac3ab0651 0x1a6615486978456 0x176629f854d0bb1 0x108a34dc2d30609)))))) (q (q (q (q (q (w 0x5642e6469d86d6 0x1a8606a81888d3f 0x1732351c0830245 0xf9431546a587ca) (w 0x185e06b86168c57 0x9d22e7c3e90b9d 0xffc19d46a7870a 0x11c623880068d53)) (q (w 0x48a355c0c10641 0x1402091c1690d42 0x100435146a181de 0x1ab620081288d47) (w 0x1abe03881590241 0x112358c385073d 0x1ace0bc812101ba 0x4a206ac0d50241))) (q (q (w 0x113a094c16d07fa 0x3bc27b46b58836 0x1ae607784fc8d6f 0x2b2317c1150c5d) (w 0x55a0a6c153029a 0x198204dc09b014a 0x622052c14d01b6 0x48206ac16901aa)) (q (w 0x18f425946bb82d6 0x18f60d384b383a2 0xc8235ec36b06e2 0x114235fc42b0796) (w 0x106e20d80ad02ee 0x114e22983c308a9 0x6f21c8c3630721 0xd8c1c941bd8332)))) (q (q (q (w 0x21602a80848727 0xe52043c055010d 0xd841bf439586c6 0xe061b0838086ff) (w 0x1b2037c05300dd 0x14c30b406d80a6 0x40e1b1810288ab 0x2021bcc35906f1)) (q (w 0x13403f4081809a 0x13e02780fe80ff 0x6d207fc18f034d 0x6440db41a78322) (w 0x6960c781a4836b 0x19a0dbc35d0615 0x12c03440678096 0xc2e1ee85ec80d3))) (q (q (w 0x196a2f6c3df0c69 0xfb42ea461787b2 0xfce1f985ca8bab 0x1a022e5c3d90d7d) (w 0x1004322415582aa 0x27e054809e8c6b 0x1af2052c1810149 0x12c21a418186b2)) (q (w 0x11b62368006886b 0x1a232c465000d 0x125404c400788d6 0x125624b809888d7) (w 0x13a04cc49b0131 0x129c0274497894a 0x126e26081d0809f 0x742252c4c303a1))))) (q (q (q (q (w 0x13240e844a7898e 0x74626581d08983 0x6da261c4d5036d 0x135c0db44c789b2) (w 0x13262758410836f 0x1222208c4e50821 0x139c235448989ce 0x126e273849a88d7)) (q (w 0x136a208c4e70821 0x13a423244cb89d2 0x1256274849488cb 0x120a252c4e90949) (w 0x138c246448389c6 0x12ee27184ba891b 0x1a261c4e30985 0x138404c400789c2))) (q (q (w 0x129e27084a68133 0x12f225ac4d30969 0x134c23644bd89a6 0x130626984c088db) (w 0x121a256c4af0959 0x12bc2494487895e 0x128e25784a28927 0x32257c57d0019)) (q (w 0x66c00641db83b6 0x65e0cb800c8337 0x320c6c18d0019 0x67400641998332) (w 0x7560ea800c833b 0x320f0c1e10019 0x15dc00644d38a4e 0x135e2b5800c89ab)))) (q (q (q (w 0x3226cc5810019 0x15bc00644db8b0a 0x138e2aa800c89c3 0x32272c5790019) (w 0x14fc00644e78ae6 0x3627a800c89d3 0x792005c00b03c9 0x12ba0f2c51b0a1a)) (q (w 0x142c0c644af8a36 0x67602c819c831b 0x6da263c051098d 0x14426141b780a2) (w 0x130e28284d280a3 0x135a269c51509a9 0x147426c44d58a1e 0x136628f84da89af))) (q (q (w 0x138a26dc51109c1 0x145c27244e18a12 0x139628984e689c7 0x32273c50709d1) (w 0xf740aa400d89da 0x13a631a812082ab 0x602052c17f0149 0x18433e417f831e)) (q (w 0x184309810a8303 0x3ec07c863889d7 0x13b6088810d00be 0x10ba27ac401066d) (w 0x149e1bf850d818a 0x130a29fc0f70219 0xe142a44555804a 0x15be1a5858a8ad7))))))) (q (q (q (q (q (q (w 0x42a293c5270855 0x5c40c4457380c2 0x2960c2814d014a 0x15de34e83af0ae5) (w 0x55406b809f0159 0x69204fc18b030a 0xeac21040d78962 0x88c17c4155862e)) (q (w 0x1d403d86388af3 0x160620984508afb 0x27e0a883dd013d 0xf3c08980c300dd) (w 0x22a2c2c25d085e 0x60a309c05b00e2 0x6ec19d463582b2 0x188615d86208c73))) (q (q (w 0x1916110822303a1 0x10ca13bc40d04ed 0x1e4348465b879e 0x1a0614982f88cfb) (w 0x137626084dd06f1 0x186235ec0fd0239 0xbd230cc4030202 0x20404546bf8576)) (q (w 0xfec2c0408b8622 0x5ac0b985668d83 0x15e614785788d87 0x116c17181730d81) (w 0x1afe14386be8d83 0xcb2037c0bd00dd 0x5cc22946c580f2 0x6a615581a88d8f)))) (q (q (q (w 0x1602364c077023d 0x5cc0c346cb88b6 0x12b4207815e8d9b 0x1b3e0b58188895b) (w 0x12aa368c4090c89 0x58609681610132 0x1092369c2e104c1 0x115a205c1410816)) (q (w 0x33422146d587f6 0x63c12246d78196 0x116c2fe46d98326 0xffc0dd825e8db7) (w 0x1b7e0bd85808dbb 0x232370c35d062d 0x1082025c04d0096 0x1361bb81e90cae))) (q (q (w 0xc5a1bbc0150659 0x82c19446578612 0x4c1bb46e3840e 0x6960f481a486ef) (w 0xc52372c1590235 0x54432846e78612 0xd6c22046e987ba 0xeac22046eb86be)) (q (w 0x1bbe0dd83308ddb 0x1102378c3690855 0x1bce16082f7040a 0x134a370c3590dc1) (w 0xf9c34846f58016 0x54428e868c8def 0x6c415b82608d1b 0x1bee20784428df3))))) (q (q (q (q (w 0xbd237ec00b0331 0xfac33e46ff8522 0x167c00584da8cfb 0x11241d284468e03) (w 0x112611d86dc888f 0x1b7616082bb0981 0x1c0e16082bb0989 0x1c162e3800b09b1)) (q (w 0x44a362c3f50d89 0x1bf2383c05700a6 0x6ec13046fd8372 0xcc406f80848e13) (w 0x9040cd4085866e 0x1c3636c85688e17 0x69a371c6e305ed 0x1f408f470f802e))) (q (q (w 0x814100832880fb 0xac2371c6e30e23 0xc2158c2b503ae 0xc1215ac00708ee) (w 0x1c5616b87138452 0x6f2353c3ed0d4d 0x8c26141bd8426 0x1c5e15b82548427)) (q (w 0x2960b683fd0149 0x29238cc34b0a5d 0x116c33040a588b6 0x188e31182648e37) (w 0x3fa38ec2250745 0x1ac238fc4610962 0x103c3044721868a 0x111c22282090712)))) (q (q (q (w 0x103c222472384aa 0xa5c09d85e48e4b 0x1ca61c384408e4f 0x932341c3ed0d05) (w 0x6b4126472b8476 0xc2419f83168e5b 0x17fe20385fe8e5f 0x9c61368271048d)) (q (w 0x117c2c184070afd 0x1cce180873188ba 0x63236cc2910db1 0x3dc1db401f803e) (w 0x11239ac1950326 0x92239bc45301c6 0x15a439cc18f0326 0x1cf60a3853e8e77))) (q (q (w 0x15a4386c2930e19 0x63c1a583148e7f 0x90c3864741832a 0x64c0c8863e8e1b) (w 0x1d1611d86148e87 0x4da061c0c300d9 0xb44399413787fe 0x1d1e16c84528e67)) (q (w 0x10b23a4c2e508a5 0xdf41ec841302a6 0xedc1f885828e97 0x6540c984050826) (w 0x3940ac81888e9b 0x107e20f83148e9f 0x8ec0d4c3db0351 0x1cd61f587348ea3)))))) (q (q (q (q (q (w 0x64c0c887170601 0x117c180471787d6 0x1d561c285fe8ea7 0xbfa3abc0230319) (w 0x117c30542d785ae 0x83c10884528c17 0x1c5c399856c8eb3 0x10bc09d810c8e2f)) (q (w 0x160c203857f07b6 0x1cd420280f70e2e 0x14f439a873b0e62 0x15fa38bc5530eae) (w 0x1cec38b82a70cde 0x1d5c29e855301ee 0x9341e6842a8cdf 0x7d61ed81f503f2))) (q (q (w 0x185a0c6c0250319 0x90409b4717817a 0x1cce0b980428e63 0x9142b44735856e) (w 0x63c0c98281031a 0x19bc36c85708eaf 0x1b6401485688db3 0x1cf429e46d98afe)) (q (w 0x1b662bf85530db2 0x18fc12a87350b05 0xfac00f81930322 0x7e33785710aa6) (w 0x14fa39ac3690e81 0x1d6e2a987418276 0x1d6c21983db0e75 0x1b6407b874d0eae)))) (q (q (q (w 0x15c22a9c7350aa6 0x1cfa386c66f0e1a 0x15d42a9853d0052 0x15a22a9c66f0ae2) (w 0x6b439545758e1a 0x1b641ec85750cdf 0x1d5c00f856d0aa6 0x154e11f8262803f)) (q (w 0xf4418f80c30635 0x6342b440c3877e 0x6360c781930492 0x1992181c21f0605) (w 0xf54092457587fa 0xa9c1ed824c8ccb 0xa9c22c85de8db3 0x1cae2ed811e8e1b))) (q (q (w 0x1cd62c8800b09a9 0x1c2e1ff870b04c5 0x74206dc0db0729 0x18220f9c1f304da) (w 0x48239dc15b02ba 0xf7c33746758cea 0x18c620386308cdf 0x3dc07d80110569)) (q (w 0x19a15ac10d0222 0x11b4241802f0d92 0x109a241c49d0932 0x8741c9473f8172) (w 0x1cfc08540e381c6 0x5c12d421d828a 0x6d239fc02f023e 0x6c412b474d8402))))) (q (q (q (q (w 0x1d6e1a885028eaf 0x12e3ad804b0a05 0x1bba281c06b0c2d 0xa0417946ef861a) (w 0x1d7615b86828eb7 0x1d7e20382bf0881 0x18723b0c3f908a1 0x83c183461d8276)) (q (w 0x8041d6863e8ec7 0x5b438d46f38de6 0x6540db476587fa 0x1460ca8050836f) (w 0x1d2a0cac195098d 0xd0437b44c788b6 0x1d2e1ef872c8def 0x182a0fac1f703e9))) (q (q (w 0xd640f9460b87ba 0xcfe19f862c83e7 0x1372311c4030c45 0xf742c244dd86b2) (w 0x18b61fb873e8b0b 0xce2395c3f70e55 0x19f219ac335078a 0xfb419f43398686)) (q (w 0x19f61f7875e867f 0x17e2026c1eb0099 0xa3c0e8473f80c2 0x6541db475f8506) (w 0x1d9e032810e832b 0x1b7a38fc04b0e3d 0x4bc08d46df87fa 0x116c3b0412f825a)))) (q (q (q (w 0x16d437a47618826 0x159409485c88deb 0x134416347698a9e 0x1dae2c185c5094a) (w 0x1db601680fd023d 0x159a3b7c0b100d1 0x15623b8c3e507d6 0x1a1a3b9c3e907d6)) (q (w 0xcee1fc833b06c6 0x1a1e27f800b0019 0xe823b1c7630601 0x1ca2068c0c901a2) (w 0x1a3a3bac3ad074e 0x2d426e468f82e6 0xca3bbc39d0742 0xce08e811b0026))) (q (q (w 0xc5c0f8836f0c11 0x1a2218cc04b0632 0x1102344c3ff0376 0x6d23bcc40d0586) (w 0xb14304477b897e 0x1b7a3bec04b0586 0x7ac17a477f88b2 0x12c276478185ee)) (q (w 0x15f6025857c89db 0x1a230c04b08c1 0x12c23240078096 0x11c6025847088cb) (w 0x11b2233c04b08cd 0x12c24e446d8096 0x127e025849e893b 0x11aa24cc04b0931)))))))) (q (q (q (q (q (q (q (w 0x12c24a446b8096 0x2660258098892b 0x582304c04b0c11 0x12c39141618096) (w 0x1cee025873a8e47 0x120a15ac04b0569 0xea432e404b8096 0x120e1a986ee8753)) (q (w 0x19762cc80610a55 0x1bbe033846d0909 0x13923c1c2c5088d 0x7423c2c5ab0016) (w 0xecc195478788e2 0x100c1314789823e 0xf061e783c08f17 0x104c33083b90855))) (q (q (w 0xf541e381248f1b 0x1104101839c8f1f 0x11943004791870e 0x1e4e1f786208c03) (w 0x3ca3cac29b0ccd 0x91a079c0a70142 0xee42fd47978522 0x12ec0da4799877e)) (q (w 0xf74216479b898a 0x16423cec36106ce 0x46a3cfc0290cfe 0x1e404747a180f2) (w 0x1e9601184ae8f47 0xf9c3d0c0f70f41 0x1a0602386808f4f 0xd843d4c1ad0641)))) (q (q (q (w 0x12ba3d5c3df06ca 0x116c3ce47ad804a 0x1ebe05385c30d1a 0x1dea2f3c5e70249) (w 0xffc31c477b88e2 0x29c346879c8c73 0xee418e479d8b86 0x16c03083330b6a)) (q (w 0xd8c047809100e2 0xc723d8c36506c2 0x10ec1db47b380da 0xadc01a80428f6b) (w 0xb411c8259003a 0xb412c47b787e2 0x1eee1fc871a8f73 0x1a4e09d86930d19))) (q (q (w 0x117c1ee82af0865 0x7641b385c30f3a 0x96a3cec36103c6 0xf6c21547bd8c02) (w 0x17ea3dfc36106ce 0x180a3e0c23b0806 0x16c088460388ca 0xd9c1fe865e8f87)) (q (w 0x16c190465f86c6 0x186630c859e8f8b 0x1f1e160838b0881 0x1f26100877504a9) (w 0x119a241c3ff0905 0x10ca3e5c49900ee 0xa9c3df47cd87b2 0xa0409d825c8f7f))))) (q (q (q (q (w 0xe723e7c247021a 0x116c32f47d1816a 0x1e76346879c8cbf 0x1f4e111829505f1) (w 0xe720abc1570305 0x7ae1b8842103d6 0x17561c286950ba9 0x1a5601287950b21)) (q (w 0x1f56088805d09d9 0x1b3a257c695095d 0x1f3a34ac45f01e6 0x1b3e07b83610462) (w 0x1f3e3d2853f0a99 0x1f3c09d87990859 0x1a542b186cf0b3e 0xd9c22f87bf0b22))) (q (q (w 0x1a563d2854d06c2 0x5ac0c1813b095d 0x153434a85c301e6 0x1f3c2b144af8f4a) (w 0x1a542e18147095e 0x12be2d587a50a9a 0x18322d5c071065d 0x1c9c31a469588ba)) (q (w 0xafc25780f30d4a 0x29c014879d095e 0xeac19546358b8e 0x1c9e1c286830d9f) (w 0x48404384010bcd 0x78c053816b0086 0x1edc02f804a8bcf 0x15ec1ab85f90e7e)))) (q (q (q (w 0x56c0ac80f707d2 0x18d42a6814302ba 0x18d42a6853f0b8e 0x16d403083188f33) (w 0xcd42bd835706a6 0x103c2dd81b10412 0x1c4039863f0756 0x111c3c984450f42)) (q (w 0x158c3cc86410ba2 0xb9c1f483630bce 0x93c0f181df05d2 0x153425785c7057e) (w 0x55a0efc5350c6a 0x2840b6865f0252 0x55e0ef80f30156 0x1c408c87570675))) (q (q (w 0xd94055851b0142 0x1eba050c0790b76 0x2ae0ef854d0f3e 0x16c03087ab0b69) (w 0x1e3409d810b055e 0x7641b1845b030e 0xba4079836103c6 0x12ba19dc535095e)) (q (w 0x1b44212451b852e 0xbc238851b05e6 0x15ec1ab876d0e56 0x1ec228dc4af07d2) (w 0x1e404485bb06a6 0x15dc02f85b50a36 0x55c2b180f70216 0x39c047451b8156)))))) (q (q (q (q (q (w 0x10dc1ab80a102c2 0x2860ef81570ac6 0x15de05581470a35 0x34c31ac1610219) (w 0x1e408f8253065e 0x8741fc85bb0f42 0x15dc15b82ed08ae 0xfa41ab836306ce)) (q (w 0x158c05580f7086e 0x87625781df02ae 0x5140508431093d 0xa1411081d1027e) (w 0xbd417b87810a36 0x3dc1f4857b06ae 0x12bc05581570ac6 0x34c33986348143))) (q (q (w 0x94c196832f0756 0x16ec3d08079023e 0x28415b845707f2 0x5cc19d85c3043a) (w 0xfa41ab836306ce 0x2ac29a80f7086e 0x2860ef81570ac6 0x2ae06780d30655)) (q (w 0x12bc3268047095d 0x18e42dd414589fe 0xd941b1807100f2 0x51c3e685c282af) (w 0x78c0ec8367055e 0x4ec25782e906c2 0xbca0ecc0610b6a 0x18404641df8526)))) (q (q (q (w 0xecc19685ba83c7 0x98408d81b10376 0xadc050859f02ae 0x18620abc3eb028a) (w 0xd9c36a421d8142 0xadc050859f06c6 0x1a4c0c140a1828a 0x3cc05380a10b8e)) (q (w 0x2840ac81568143 0x28629a821d0ac6 0x432053c2b70bcd 0x158c07b85f903b2) (w 0x90c050854d014e 0x1642050c535028a 0x14d41a880a10f5a 0x29e10483a08143))) (q (q (w 0x3ce0da8017011d 0x51610582030741 0x1de41db83890115 0x1294249801b081a) (w 0x3cc25c84bf08ca 0x1dfa045c015031e 0x44048415785b2 0x3cc3a680a683b3)) (q (w 0x95400a8471097e 0xb411883e90b9e 0xeda053c18d0b9e 0x25e1af8097092e) (w 0xce43b6835b0f0d 0x1ab42b340f380f2 0x544361816f0b7e 0x4cc027421d87ba))))) (q (q (q (q (w 0x24406480808267 0xb1410e4285811a 0xbb600b808c843b 0xce60a8845f0b09) (w 0x1de219dc1730ec1 0x254027435787d2 0x1014220409580d2 0x24c04043618866)) (q (w 0xa143b78069011e 0x2060a8846280d3 0x110a0c7c18f0e3d 0x159a1b1c40f064e) (w 0x23a1b2c5650bd2 0x15421b3c08d0ede 0x14ec2a7854502ae 0x10c600584e682af))) (q (q (w 0x1822219c3270509 0x64413a86eb0412 0x1ddc249843288c7 0x10ce046819103a2) (w 0x9d435280d308c5 0x124e01184e488c7 0xce424bc02309ad 0x124e1878493095f)) (q (w 0x8241c280a70115 0xfa412a85cf0742 0x10c2045c1a30462 0x3bc04585510596) (w 0xc1c3b1821f09e2 0x153c22f87530d32 0x19fc05084930a8a 0x92412381ef0502)))) (q (q (q (w 0x3cc3bd408b8462 0xedc00d8007012e 0xd7c0e681cf06ba 0x7bc0c681a30116) (w 0x95400a82470492 0x1e2e7823107d2 0x6d41db84bd036d 0x232045c1cb04de)) (q (w 0x1e438f80978022 0x121c1928366814f 0x6c13784b7076e 0x7bc38f863d01fe) (w 0x3bc11341cb802a 0x13340e6c0910866 0x23419383570936 0x540f781cb0022))) (q (q (w 0xfa412a81b30b9e 0x121c03441cb8462 0x3fc25884b70912 0x3b41bc839c80d3) (w 0x12f40da874d0412 0xa1424584910996 0x7bc03480110122 0xfa412a81cb002a)) (q (w 0x1e0a034c5cf0462 0x45c045879b0412 0x1c7c008808d0232 0x5401680a707d2) (w 0xfa412a806903de 0x182a034c5cf0462 0x49c2d785c90786 0x22e1b281010252))))))) (q (q (q (q (q (q (w 0x22c2a885f10a75 0x29e25a80fe8117 0x443b78119890a 0x22c038808f011a) (w 0x62a0e5c1ef0502 0x17220e7c15108be 0x16ba113c1cf0d2a 0x89c2d683658bd2)) (q (w 0x154416c8752844f 0x39411385450a9e 0xb438f80110122 0xa040c680690396) (w 0xfa412a801503de 0x92433f85cf0462 0x1a60038231048e 0x44c0c2841708a9))) (q (q (w 0x544305845f039e 0x3d434285c10397 0x152c2d983b707c2 0x1a41af835d0b52) (w 0xfa41238281000e 0x1822003c0a10462 0xc2034c1b300ea 0x1d7c31e847b0006)) (q (w 0x73e14181ef031a 0x8c41238293000d 0x1c9c357862a800f 0x10bc2398184882f) (w 0xd7c1ae83b68863 0x95400a860086bb 0x6342e7823107d2 0x174059811086bf)))) (q (q (q (w 0x82420681d08867 0x18f2239c447088a 0x121e0d983850ef2 0x17e4244c0610e3d) (w 0xfa412a8015005a 0x91c12481ef0b9e 0x1a0c142448b8462 0x2cc0648499091a)) (q (w 0x24404683af01f2 0x122a249c10f0222 0x612245c5f900be 0x12fe2ae84b782d6) (w 0x1114028812d0931 0x10bc20283b7029e 0x4ec24384bf07b2 0x43c086806100ba))) (q (q (w 0x9540c6835f01f6 0x9240f7828108be 0xfa43758231048e 0x14402f849280a3) (w 0xfa412a80150dd6 0x63424582310b9e 0x53e1c4844680a3 0x10d2249c15b0e49)) (q (w 0x1a21ac0f700ba 0x3ec1af405180a2 0x92403081a3021e 0xdf419044bf8462) (w 0x121c2d3830d09d2 0x63402d805f02d6 0x7bc0cf83e904aa 0x156c11882470492))))) (q (q (q (q (w 0x16a425f85a507b2 0x1abc1d444878142 0x156c243810f011a 0x10d21d4c18d0916) (w 0x1441d4443580c2 0x4fc2314051800e 0x1c4047413f8512 0x5ac0c1812101ca)) (q (w 0x43409d813f0aca 0x7bc1f4825501f6 0x4fe11882470492 0xa261ad82750b81) (w 0x1234142828b00d1 0x3e406484330932 0x1a6087808d0122 0xfa412a801500be))) (q (q (w 0x91c12481ef0b9e 0x17409f43a98462 0xea41af80fb021e 0x122c1f48289031a) (w 0x1460c68051000e 0x4fe207812d0889 0x1222028c66d00a1 0x1a40f7818d00be)) (q (w 0x91c12481ef031a 0x8c41f48255002a 0x6dc1db40698b9e 0x12d40d984110513) (w 0x4f407f863d0962 0x43403086850516 0x1a400180fb021e 0x91c12481ef031a)))) (q (q (q (w 0x1a611883e904aa 0xd741fe80f50be5 0x1c03485610b8a 0x146028823107d2) (w 0x1a61fe816d0cc1 0x91c12481ef0e3d 0x9bc09884c88367 0x9be02f85f88263)) (q (w 0x9bc118873f0365 0xd7e017802d031a 0x16b21d4c3f90d1d 0x10462d785450bd2) (w 0x10821d4c45d0751 0xd7c0034433875e 0x232003c0510b9e 0x146176825b0026))) (q (q (w 0x1b2a176c6750089 0x15741afc3fd02da 0x118c1ec842e88c7 0x15f419544638826) (w 0x1741d980fb01f2 0x444086855f00be 0x4ec1fe83f90706 0x118e23186cb08a6)) (q (w 0x159c3b581ff05d9 0xadc0c686c308c6 0x1a3c1e785f285db 0x17242b285ad07fa) (w 0xbb60f7828105da 0x17142e080a50ac1 0x16ba231c0a10a32 0x16b2243c45b08be)))))) (q (q (q (q (q (w 0xbb424385c908ba 0x8c4123824904e2 0x8c41f4864908c6 0x1540a642ed800e) (w 0x5ac0c280d50242 0xc0c1ce44638142 0xc0e1ac835b0b52 0xadc23187530ab5)) (q (w 0x50c0884463857e 0xdf432d448780ba 0x53420084e9024a 0x48402280dd010e) (w 0x169428983d902d6 0xa04231845f0ab6 0xafc15b8231048e 0xbb605082ed000e))) (q (q (w 0x135a181c45f0605 0x21c2008125020e 0x5ac090804501ba 0x1c15b82ed0aca) (w 0x7cc07d8470810f 0x9240c0810f0346 0x1ef206ec061048e 0x3740d180fb040e)) (q (w 0x6341188249021e 0x21c030805100c2 0x21e003823107d2 0x6cc00ec02d0039) (w 0x434316826f0076 0x376118824701ee 0x47403c843b0329 0x63406e40fb823e)))) (q (q (q (w 0x21e043873f010e 0x3761fe816d08a1 0x21e1188685010d 0x96a0cac079065d) (w 0xfa401882c706c6 0xa1425284d108ea 0x2340c684c10922 0x96c19387768367)) (q (w 0xa140d981cf05d6 0x440278133011a 0x124425880ff0006 0x6341f484c10936) (w 0x91c12481ef04e2 0x123c142404f8462 0xc430084770022 0x82c12d83290036))) (q (q (w 0x6341f4804f040e 0x6e11882490766 0x14405384850129 0x7bc00d80050002) (w 0x8c41f482470492 0x156c37485448037 0x6c003404f8b5a 0xc0c2d4401b810e)) (q (w 0x8c412382810526 0x6c00385c1056e 0x10e41c282888037 0x4c08c8366812b) (w 0x18f4000820704b6 0x7bc31e40a78002 0x91c1f4818d06ba 0x466118824904e2))))) (q (q (q (q (w 0x4401881cd04b5 0x133c23a81190006 0xd740f780a7094a 0x9c412383e9031a) (w 0x21c00d82310492 0x1c40454003800e 0x55c3b4821d065e 0xc103820b058a)) (q (w 0x8c41f482470502 0xe3368087000e 0x6e2a886df0a75 0x6a018c3cb0635) (w 0x151200dc55108b6 0x91c14082b70ea6 0xb435e408b8462 0xadc3a983648233))) (q (q (w 0x3f43da81188267 0x6d408b825a81fb 0xedc2388011011a 0xb1411881b701fa) (w 0x1db404b8470811b 0x440768090812f 0x3f420784710efa 0x1cc03c81b7011a)) (q (w 0x12940e884b9012e 0x63411880a70982 0x3d40e54117858a 0x4cc08b835d0b52) (w 0x9c41f4808b07ba 0x91c12481ef0502 0x1a32045c0a10462 0x5cc308818501b2)))) (q (q (q (w 0x16b42e4845d044e 0x3ac024803e81b3 0x4400780910166 0x103c01b84710efa) (w 0x1e40db808d01fa 0x12e423e809700e6 0x129425381d108fe 0x29c06c82c50982)) (q (w 0x7bc04585c10a9e 0x91c12482710502 0x3e0c6823107d2 0x59a01bc37d00d9) (w 0x284056403f8142 0x22e05081648093 0x18ea046c0a109d1 0x2840a540978142))) (q (q (w 0x2b60508454814f 0x106a075c0a10299 0x28404f40fd8142 0x2e050800a813f) (w 0x1bf2052c0a10149 0xcec2a440a18142 0x6d412d41178aa2 0x52e07180448267)) (q (w 0x3940c1414d88a6 0xc324800e82af 0x21c00382310cfe 0x3e31384e08007) (w 0x1401680f30265 0xf74383809e800b 0x6c2a7409f82a2 0x3ce25785ac8037))))))))) (q (q (q (q (q (q (q (q (w 0x156c027806f0101 0x153a027c0f30672 0x2062a2806f8ea6 0x21c149830f009e) (w 0x19fc0018007056e 0x362027c5e10502 0x1044001830f0672 0x19fc2f082810cda)) (q (w 0x1c15b806f010e 0x1784140866d0822 0x3ca037c0870cfe 0x1784140867f061e) (w 0x44a06cc66d0006 0x18b402880f500b6 0x68c002846680a3 0x131425d80510492))) (q (q (w 0x6341f482310532 0xc02785e104da 0x544003806f058a 0x21c04080d907ba) (w 0x1784140867f056e 0x1382001c0070cda 0x2c27140058016 0x14622c8300809f)) (q (w 0x16a412382810ea5 0xc2e0806f057e 0x8c400382b70cfe 0x1e05381848007) (w 0x139a037c0f70c59 0x15400740818016 0x130a007c00900ae 0xc9403f40878016)))) (q (q (q (w 0xfe40bb814c80ff 0x1cda06cc0fd0092 0x36606c80f382fa 0x36207ec0030a59) (w 0x141429b84590616 0xa6c07e8003056e 0x3f633685e10502 0x3f42f082930a89)) (q (w 0x19fc028854e8267 0x4cc2f08281056e 0x3c052405181fa 0x3f6336852c814b) (w 0x4ce29b835f0a45 0x178414d82b70006 0x1fe03f83b6829b 0x12041db831100cd))) (q (q (w 0x7423884610992 0x4409e803b0286 0xa6c2fc810d0492 0x45403780f7003e) (w 0xfa41188051029a 0x762f0826d0006 0xee0bc81750091 0x74028c0030a71)) (q (w 0xc4409883b6803b 0x43c086876708e2 0x3cc00340678492 0x148422e82d902e6) (w 0x19b400185050a5a 0x148c0528536800f 0x19c37740f38006 0x91c1248011016e))))) (q (q (q (q (w 0x173c01685f9021a 0x19fc07980f700de 0x7400183e90462 0x1e028818d000e) (w 0x148200ec0470dfd 0x1472028c0030426 0x1fa033c0530dd2 0x47408f843b02ba)) (q (w 0x3ce1c4844280ff 0x612098c389073d 0x1acc0b5845f01d6 0x19fc29b85230a0a) (w 0xc15b82bf0a5a 0x33c256414d800e 0x1254254815e82cb 0xe843a7844682cf))) (q (q (w 0x105c3cd82010412 0x1a14145853708be 0x1494003824903de 0xfa412a80150a46) (w 0x53400185cf0462 0x14b20a6c231048e 0x8c40a681758c92 0xc940da414d8006)) (q (w 0x124421d84bd076e 0x94c03f811f023a 0x443c3407f858a 0xb4124810f03de) (w 0xb0c162807f04b6 0x1bc07b800307d2 0x1c08a801f0462 0x11ca03fc14d00a2)))) (q (q (q (w 0x11c4233849902ba 0x43c09f8011016e 0xb412481ef056a 0xfa403f864b0b9e) (w 0x7c118806f01ee 0x5340288007022a 0xc2998231048e 0x1e08183328007)) (q (w 0xc1a028c36b0a8d 0x1be293842b03f2 0x4c203fc0db0661 0x9e415740db8dae) (w 0xa8415480808207 0x11407184568263 0x6ac018842a81c7 0x612018c3d906f6))) (q (q (w 0x17c21a408b8116 0x5de1f78416829b 0x16020bcc4c7007d 0x5f6209844f0432) (w 0x68e088861d0301 0xf6418d8037063d 0xee41de807e806f 0x564202842f030e)) (q (w 0x7fc10487830882 0xa0414782830f36 0x173c0d880150bc2 0xfa411882bf0c7e) (w 0xd4438c407f886e 0x1054150842e830f 0x14b434c8715010e 0x1fc0c383d906a2)))))) (q (q (q (q (q (w 0x1fe001833d031a 0x183c0cf87c3063d 0xf64186807f0276 0x1fe001833d030e) (w 0x1fc0d9c3510a61 0xd4429c407f8006 0x6de1a88504836b 0x9e40058197006d)) (q (w 0x6dc0bc858102fa 0xfe40b785fd03fa 0x61c1ec830d036a 0xe343dd41cb867a) (w 0x6dc0bc80eb039b 0x4240e58187036a 0x1fe001807f0366 0x22a0e5c3510a41))) (q (q (w 0x61c19e830d0a06 0x61c1ec81cb0e0e 0x72a045c07f0006 0x1fc001808b02a2) (w 0x23203fc0030366 0xd4407e408b8076 0x1fe03f800308be 0x1fc00183510a65)) (q (w 0x1fc1a2800280ff 0x54c01f81cc80ff 0xeac341408d81d6 0x7361a1865681fb) (w 0x42a0e7c3930cc1 0x7b426e41ef829a 0x82607c86088403 0x15d20e7c17d039d)))) (q (q (q (w 0x1a3a0a5c17b0296 0xfdc3b6417b88ba 0x4661fb81188417 0x652109c3490f45) (w 0xfb43e3419587ea 0x29608a80a4843b 0x1c9a113c1910f35 0x10f404a423187da)) (q (w 0x92610187c8812b 0x1c8a12dc6e10631 0xfdc025426d87de 0xa0e0a387948097) (w 0x1ba124c3ef0491 0xe7a142c4150542 0x71419042898176 0xdf421683cb0c2e))) (q (q (w 0x6140b1803b015a 0x48a056c3d90316 0x14b20b1c3c507a6 0xb34180418b86a2) (w 0x8a416b41c58542 0xf141e981248517 0x4ac0ac8446851f 0xcdc19a83d30706)) (q (w 0xafc200863f0362 0x14541a085168533 0xb1e1a58514856b 0x68a166c3450a91) (w 0x7d42ec41a380c2 0xa8c155808685af 0xc0e0b6817c85db 0x45e15b82bf022d))))) (q (q (q (q (w 0x177a185c08d02dd 0xc661ed84130a1a 0x49e02b8055024d 0xc7e1b4839706c1) (w 0x1cd20c0c34f0301 0x17b2192c2a10552 0xc82193c30d06a6 0xcbe1ed837b035e)) (q (w 0x5641c183c90255 0xa641d685d10882 0x9da14cc401057e 0x127213bc2c3046e) (w 0x95a161c13d0286 0xfdc017811f002e 0x7940058196802f 0x17402541af835e))) (q (q (w 0x45400f80f700c2 0xa8c1558080803f 0x17611c87b88097 0x4560ae80730c81) (w 0x35409380eb0861 0x13643a9845f056e 0xf6c15380250802 0x94272412787d2)) (q (w 0x10c2093c12704af 0x117c3a9813b056e 0xf6c27084d90a7e 0x94153812707d2) (w 0x1d4c16b8306824f 0x49e09382a708be 0x17407d80cf093d 0x8e4016820b0232)))) (q (q (q (w 0x2dc07b873f029a 0x1b22016c5f90a7e 0x3dc016802f805e 0x9442368094805b) (w 0x4fc08e811900ee 0xb40ad812f0df6 0x3dc2fc873f00be 0x1de0938256805b)) (q (w 0x18404ac67b0ae5 0x466030811081f7 0xc0a08ec0f70ae5 0x8f4126412787fa) (w 0xb9a097c3db0546 0x10602180410436 0x93209fc22509f9 0x1b4190420b879a))) (q (q (w 0xa8c15587848437 0x8f60d6812e8473 0x8e42ef837b0f0a 0xb9406c42518b5e) (w 0xe0c3a440d98a26 0x131c06c825084af 0x66c36c40d98b5e 0xb2c0d781e50016)) (q (w 0x1c341bd82a70ea6 0x7940cb824c835f 0xa141e6802503ea 0xa9c1ed806f060e) (w 0x7d6153876280df 0x1ba128c22905f9 0x78a142c2a70ec6 0x4ec08841e380f2))))))) (q (q (q (q (q (q (w 0x18418b83690db6 0xda404a42d78612 0xf6c21785df0276 0x169a04ac41300c2) (w 0x22437b42e785ae 0xfa43794089839a 0x86e0d6821a839b 0xbc02e815b03dd)) (q (w 0x1c940a641ef81ee 0x1740f7810b005e 0x12ca017c6eb01ee 0xbd417b81a5050e) (w 0xc540328133056e 0xc24397853f0dc6 0x14e4290830b0a62 0x149429785050a66))) (q (q (w 0xfa41ed807f083a 0x79c1b481870276 0x1572032c0c506fe 0x25604a80690a7e) (w 0x2541c186b9073d 0x61c09d80fb0b6e 0xf1c126409586d2 0x141c01f871b0217)) (q (w 0xe7a0a6c55107b6 0x15240a683830112 0x151c28385510616 0x61c1ed8065012a) (w 0x3141bf81fb06d2 0x53602384ee80cb 0x2540d2c04709e1 0x13ba032c065029a)))) (q (q (q (w 0x7be15f80958c9a 0x4ec07d864d09f9 0x13c20fdc187057e 0x7bc0fd83038c9a) (w 0x7be03282bf06d2 0x1574185c0d501d5 0x4ec07d802f0a2a 0x5340d28743057e)) (q (w 0xfa41b4806503de 0x68c2a84065830e 0x21a0f7c5b70a72 0xe5c0fd43158352) (w 0x2020fdc2bf05ee 0x48c07541a98352 0xbc0d1855d0a2a 0xc540d481238276))) (q (q (w 0x10540f782bf0e86 0x10ac1e083c3079a 0xfa41ed80650bbe 0xe140444065830e) (w 0x54403240898e42 0x6a60a6809480cb 0x8942784315857e 0xc540fd8302862f)) (q (w 0x7bc15f83e90882 0x74c29384050826 0x6920fdc18707b6 0x1d0c18a81fb0246) (w 0x61c1f481ef057e 0x149c20983cf0786 0x1940a883db03a6 0x5c41c7874880cb))))) (q (q (q (q (w 0x5c60a682f48247 0xbb407581230cd6 0x48e140824f0a0a 0x1c1416b808d009d) (w 0x7be37a81e50102 0x3ac01f838f08a5 0x47428441fb82a6 0x49c0fd85150a0e)) (q (w 0x31c12d411d8276 0x15cc07583b301f2 0x147c2c1855100c2 0x4ec0f7811d0b6e) (w 0xadc15f82bd0572 0xc5c08c813e823b 0x54409d811d05e6 0xa0415182ab0246))) (q (q (w 0x1960c383db00ca 0xbe408ec22509dd 0xdfc06086cc824f 0x17f40b781fd0183) (w 0x19ac0d4413f87b6 0x5c209fc24f027e 0xa42a841718502 0xf6c0b785b70346)) (q (w 0x7be11285008353 0x7bc16bc0c10bf9 0xce60238500866b 0xf6c19a82f905ae) (w 0x4fc0d482ab0502 0xfa4218413f830e 0x19409f83db057e 0x2bc111826c8353)))) (q (q (q (w 0x1744202842d06fe 0x1bac3a184450c42 0x5640c240af857e 0xafc1f482f3015e) (w 0xf6c0d482810556 0x148a032c065027e 0x442057c0690a7e 0xe7c07880b18162)) (q (w 0x191425180af0706 0xbd417b8287044a 0xda406385330a4a 0x14fc09940af8bbe) (w 0xd1409180af056e 0x54404685210a62 0x1074282853901d6 0x42c33040af8276))) (q (q (w 0x14fc284803f035a 0xf6c1cf838300d2 0x177c1b483190276 0x394306403f86a2) (w 0x6440c9825480d3 0x13c4034803e8217 0x140401482f7044a 0x1b1a01fc2f7044a)) (q (w 0x1a61a8839d0706 0x1a4112853f09e5 0xadc20980dd0276 0x654129878880d3) (w 0x5e403c84530706 0x1a428381170036 0xadc1a883e9083a 0x6e2ef836902a2)))))) (q (q (q (q (q (w 0x154429f80d50acd 0x6c28f815101d6 0x194057803f0276 0x14240fd80048037) (w 0x7ec040403f86be 0xfc3a081510a0e 0x89428082f5056e 0xa0415182ab05f2)) (q (w 0x5412a401b8036 0x3341da85db09da 0xe8c086848706b6 0xfe08582f1073a) (w 0x1d0402380a509e5 0x11c0a884f080d3 0x6e00d833900d2 0x1b340728257073d))) (q (q (w 0x5f41fc8531068a 0x17f40b7836905da 0xf6c282853902f2 0xe7c07286cc80d3) (w 0x2be0b984530706 0x3361a882f5056e 0x2bc02382e50d0d 0xa8c2fe837b06d2)) (q (w 0xd441ed8413085e 0x17f41b48069019a 0x104c217828100ca 0x1402057c01b07b6) (w 0x9741b486a10e3a 0xa040f782f8819b 0xce403481b5019a 0x6e032801b015e)))) (q (q (q (w 0x57a034c0d509e5 0x2be3158683026a 0x19343a1802f00d1 0x1a609d82bf07d2) (w 0x18ac11881650d05 0x1afc28b80cd83a2 0x1a40758053064e 0xbdc3c081cd06a2)) (q (w 0xfa43a186eb005e 0xafc181813b057e 0x1ca2034c151062a 0x121c08684dd075e) (w 0xafc14a803f050e 0x11c279403f8e86 0x142206ac0eb01aa 0x35406ec0550d76))) (q (q (w 0xafc1f48743005e 0x101437840d58276 0xc5406a81a48217 0x19400d806902a2) (w 0x356105842e80d3 0x1bac3a1802d005d 0x352016c3e9057e 0x6b40b8802f87b6)) (q (w 0x89427940d5857e 0x6b4017828105e6 0x35401684b7057e 0xbe1ed8430805b) (w 0x89406ac02909e1 0xbc15f828105e6 0xb615f83e9005a 0x192017c0790461))))) (q (q (q (q (w 0x6e034801b005a 0x12aa016c7070a0d 0xb9c2a240658132 0x14b42898151011a) (w 0x6c0c583db0b4a 0x1a600d85af01b2 0xec34186a30b4d 0x3e41b7855b0efa)) (q (w 0x7c407a83af01ee 0x15c4275857301f6 0x26606385130b52 0x3d6341810b0e41) (w 0xda421583cb0435 0x13ea085c3db0e42 0x169c085811781de 0x169421b810b80ee))) (q (q (w 0x3ac0a885450132 0x4ec03481530a26 0x48e00d852d0316 0xe840f6848709b9) (w 0x4ce1c2872106ae 0x1dc09ac5a7022e 0x264091823903fe 0x54c0a880eb0a8a)) (q (w 0x14b42898571083a 0x10dc09d801b0316 0x1dc2d3406980d2 0x7f406c80c08133) (w 0x16bc209842f0bfa 0x30600d806907b6 0x68c06cc0290a89 0x6c0c585a50a5a)))) (q (q (q (w 0x1d41ab825a8247 0x4f404c83850612 0x10dc2b886430232 0x45c030810903fe) (w 0x1694091823901b2 0x6c060818b0a5a 0x9741be810a8133 0x10dc034801b0a5a)) (q (w 0x6c03b40698182 0x7fc09a80c1086e 0x107408480690472 0x6c0c5852d0ae2) (w 0x26406c830f0182 0x5740a7401b8036 0x14fc3b3846d0586 0xfa407b801700ba))) (q (q (w 0x14e4299852f0a4a 0x19a200bc24f0cd6 0xbdc01e810d02d6 0x14c4200811d05e6) (w 0x14e400b852302ee 0x61c22d824f0cd6 0x1fc30282e90036 0x4ec18f8180802f)) (q (w 0xf6c28080d50232 0x13f422d828107d2 0x5c174801b044a 0x442034c2f705ea) (w 0xe6c0484077807a 0x18403b82f30302 0x1dc02380d480ef 0x13f40c3801700d2)))))))) (q (q (q (q (q (q (q (w 0x822034c069008e 0x3ec2b980c706de 0x184370813b01d6 0x1c4072864280ef) (w 0x159c36181210306 0x63422d851f00ee 0xafc15c82bd0e7e 0x1dc1b6818080ef)) (q (w 0x11e203bc2e90036 0x1dc15f807f08b6 0x6c0348187002e 0x116c2db401785d2) (w 0x6c03482bf002e 0xa54179401785d2 0x1bac2e240698446 0x18ac06780ae80ef))) (q (q (w 0x19ac04a40998462 0xba400d824f08b6 0x6b40148036812b 0x30c1264037861a) (w 0x12ac0178098815f 0xa1c17b8221094e 0x5411340c185ea 0x1cb200ac25504b2)) (q (w 0x14040608015045e 0x894110845b00ee 0xbd417b8281050e 0x3060c683e907b6) (w 0xafc22d802509b1 0x116c28040c18182 0xba4060801a81ab 0x3063e98095002e)))) (q (q (q (w 0x36619e80370365 0x5c04a80c10692 0xf41f4803e812b 0x56401a8040807b) (w 0x54135879304ee 0xba412782f30442 0xb0c086403580ee 0xa426080d309e2)) (q (w 0x8dc3ba85d10882 0x6341f483b5075a 0xd5c066403f80d2 0x1061c2802f07e6) (w 0xd4c2a4803d0069 0xfa439680290186 0xf60d68069061e 0x10401e82810069))) (q (q (w 0x1dc03480d5007e 0x6341f483db083a 0x6c22d8017029a 0xd604a804705d2) (w 0x11c01a82bf01a9 0x6e174801b012a 0x5c00d834501b1 0x6e22d86c6802f)) (q (w 0x19201ac1f5035d 0x26403a840f01da 0xf6118868301ea 0x1a64043823d00dd) (w 0x14b4153845f0ec6 0x3f4388403f802e 0xfa409983a1058a 0x5c2724041870a))))) (q (q (q (q (w 0x117c1424047804a 0x1d8c3824065808e 0x1dc017803c80d3 0xe7410f82fd056e) (w 0xd4034838507d2 0xf6c215836906f6 0xf340d6812f068a 0x19422f82a70e96)) (q (w 0x138a01ac03f008e 0x117c0d18549004e 0x6cc2d882a70a62 0x9e00b80350b4e) (w 0x10ac1bd8763009d 0x6b409783db08be 0xa9c013874b079a 0x5e00b80350b4e))) (q (q (w 0x19400b8353006d 0xd6168825e804f 0x91a01bc66504c5 0x1cc3e5403d8c6e) (w 0xdac1a6839e807f 0x1961508300808f 0xf5a034c3fb02f5 0x150a02bc05700b2)) (q (w 0x1352037c54100fe 0x71203ac02700fe 0xec0c2407788be 0x256374815100d6) (w 0x1b204cc1b904bd 0xdec12e85cb02a6 0x942036c45f0356 0xf942d140c1859e)))) (q (q (q (w 0x26616780988187 0x1c4a036c2a900d9 0xc2c05640cd859e 0x18bc28840d588be) (w 0x1eca06ac07f01aa 0x1040b1858d06a6 0x1adc0a9842901d6 0x150406680ad0b0e)) (q (w 0x165439a850f0a52 0x6340528077083a 0xc3c153845f0d32 0x252020c0d507b2) (w 0x117c20e804100ce 0x197407780908083 0x19e295854309f2 0xae066800b0055))) (q (q (w 0x242033c07f00cd 0x14a42c586b700c2 0x1a64015806f00ce 0x10404f82a700ee) (w 0xd3c2cc404188be 0x1fc2b740678a56 0x1dc04f802b00ce 0x104153845f0d32)) (q (w 0x2961a8852880cf 0xaa056c3510a55 0x1fc056862f012a 0x1dc0208067014a) (w 0xae153845f0d32 0x1fc380840304c9 0x6640cd86d90e6a 0x1d8c0f2800b032e)))))) (q (q (q (q (q (w 0x1dc22f86990056 0x10616480648057 0x202032c20d04c1 0xd4c04f86f500c2) (w 0x24402783ff010a 0xd4434380ef0426 0x140ce80a1010e 0x1a6400581e50056)) (q (w 0x1622f80cd0082 0x13e2ac807f0aad 0x19e24f84df06f1 0x1de03f80270b11) (w 0x1cb41e887c50221 0x1094211828106d2 0xcda048c1ad07be 0x6ec04ac05500b2))) (q (q (w 0x20204fc51107fe 0x1ba052c2df05b6 0x1aa2037c543004e 0x2b60dd805900aa) (w 0x143a06ac3490a09 0x6e436940d98006 0x3d617081e481db 0x164029833d0bd9)) (q (w 0x3f611a803281f7 0x10a085c235048d 0x240ee82e10072 0x11201cc1590152) (w 0xe40f282dd0032 0x182201cc1590146 0x142c1d882330156 0x4b405b86490a32)))) (q (q (q (w 0xfd407b853f021e 0x136c01c81e701aa 0x85c00c40398012 0x28c169804504c2) (w 0x6401c85128033 0x6600484db02b2 0x6401cc7a70a09 0xc8c07d82b48033)) (q (w 0x11616e80f48087 0x11413081c30bd9 0x4340a3851d065e 0x11607b805900a6) (w 0x11426981e30a09 0x6426a80090086 0x147200cc00909b6 0x6419180170e7a))) (q (q (w 0x10e06a8002802f 0x5e00c80170a1e 0xe4c0f2827d0899 0xa9411481e48033) (w 0x1161808305053e 0xb2c0f282a50d2d 0x11622e804505aa 0x2400b86bb09c1)) (q (w 0x3bc109401780aa 0x18bc27084c3001a 0xa4287804309b6 0x1962006c5070012) (w 0x2a601682470276 0x3d605483bf0c29 0x62006c0170019 0xf74016401783ee))))) (q (q (q (q (w 0x141200cc50702a2 0x11041d5832b00f2 0xb041c583ed01ba 0x136a07dc0d5001a) (w 0x143c148804301ea 0x141c00c80290a3a 0x3d600480fb09b2 0x3ec26c800f0e7a)) (q (w 0x56401c41178012 0x116c26d83fb039e 0x3d408b851d00ea 0x136400783230146) (w 0x1bb2007c00901f6 0x1e40ca832b040e 0x374282838b07ce 0xc1201cc0d5001a))) (q (q (w 0xfec1688301002e 0x114287804309b6 0x28c01c84d908ba 0x144c00681ff0646) (w 0xc12006c009001e 0x19e2007c45d05a2 0xc741c0805900a6 0x5e02c8053013a)) (q (w 0xca201cc15b0df5 0x193a021c32b0e1e 0x1cfc00c409d8526 0x130c269862309c2) (w 0x145c04f81bb06a6 0x15403a84db001a 0x36404f40d58012 0x27e0298353064e)))) (q (q (q (w 0x145c04f83510985 0x27e0048515001a 0xa428782910ca9 0x2426181810a0e) (w 0x35428e809f06d6 0x660848018813f 0x5e19e8017058d 0x143c14d81090151)) (q (w 0xe52054c0190a3a 0x28c05681bb006a 0xd61df83b90132 0x2a41f0863309a5) (w 0x6428e850f0536 0x145204cc13b0012 0x1094140869d0cde 0x2b628e84050153))) (q (q (w 0xfec28f84070151 0x6404c851d0276 0x2a405680568153 0x4ec04c83e30476) (w 0xf8400b40578032 0xa426a4099858e 0x6404c80298006 0xd401640198012)) (q (w 0x27c289800d0a2e 0x6426d80570212 0x196434240198012 0x1c04a402d8536) (w 0xd1400b85170772 0x28c02c8055067a 0xda41ef87a8800f 0x14c34e84230a2a))))))) (q (q (q (q (q (q (w 0x147428f840700b2 0x1d4003800309aa 0x6427381470012 0x1e00480750a3a) (w 0x1c04f80450a25 0x143c0db8002800f 0x8ec2fd4007800e 0x5c141850e802f)) (q (w 0x147400484db07fe 0x144c00680050a2e 0x136c00c84e7013e 0x9a2003c009000e) (w 0xfec0cd819905c6 0xbc261400d800e 0xffc27084e3068a 0x66c0cc82650806))) (q (q (w 0x66413082b7000e 0xec41224017800e 0xe5200cc1f10086 0xd619b833101be) (w 0x10a022c4070cc5 0xba029c4c50976 0x25c37a4055868e 0x1bd202bc33d0696)) (q (w 0x15e1a5805707c2 0x3600b800d09b1 0x13540a386530121 0x134c1b58180802f) (w 0x1c041a88003002e 0x7840ea81db001a 0x1c0403a84d7000e 0x7840ea81db001a)))) (q (q (q (w 0xa200bc4c3000e 0x65c0ce807500ae 0x76c0f0800d0e02 0x5c273800703aa) (w 0x5e05e86aa801b 0x5040a480db0c11 0x1e4434e829d051a 0xa61b584070c8e)) (q (w 0x107a02bc02309b5 0x2cc05840598756 0x24636e849c80eb 0x20204ac02509cd) (w 0x26613c820f03ee 0x1294381840d0d05 0x4aa04fc4b90976 0xca403881b10c36))) (q (q (w 0x1b8c02940a38656 0x28413240538af2 0x8ec3a8867105ba 0x2261b580888153) (w 0x1502056c0c10101 0x13c40068025003a 0x6ec19f8548803b 0x5ac01b40b18362)) (q (w 0x27c0214037856e 0x27e1c182748087 0x178a007c00f0a89 0xc2a040a5814a) (w 0x26403240bd8a86 0x69417c406580de 0x1514140821f0183 0xac4032c0650262))))) (q (q (q (q (w 0x8a4344808081ab 0x20411482b281b3 0x154206dc06503ee 0x151417982bf0e66) (w 0x150c06d829f04fe 0x264140821f0892 0x150c06c80d481b7 0x72c06d85410006)) (q (w 0xc6c02840d583ee 0xee41e2864706d2 0x9ec05285530aa2 0x141c05081bf0382) (w 0x153c0fb80990502 0x14604c826100ca 0x1d62052c5d70775 0xbec14f808102e6))) (q (q (w 0x150c001854103ee 0x1cca06cc1cb00a2 0x26406c82b304fe 0x1df204cc06503ee) (w 0x1a0c1b883a101d2 0x2ec2b5840b09e2 0x154420385e50c8e 0x152402885430132)) (q (w 0x1942a781cb01aa 0xa0410f854b0a7a 0x84410680a480a3 0x1f61bb807c80cb) (w 0x26616e82e10101 0x1054215845f0459 0x29602881dd03ae 0x98206ac56b0aa1)))) (q (q (q (w 0x141c04080a1041e 0x1a0427840d980de 0x29406c822b0a8a 0x19bc2a0821f07b2) (w 0x15aa052c06f00a2 0x35206dc3830906 0x1bc1ce86c1026e 0x364037823f0396)) (q (w 0x87c052836903f2 0x10401880ac814b 0x982018c06f08be 0x2b603780998132) (w 0x151427882250d01 0x1bc33785410062 0xc414080c08063 0x1b042a84031862e))) (q (q (w 0x151422f869a8183 0xc603780a50062 0x1b402080cd0101 0x2b2020c06f08be) (w 0x1b60e9806f0372 0x28a052c6c100dd 0x14ec1d581590806 0x1bc0178683088e)) (q (w 0x19ba017c3e70396 0x91a025c06f0096 0x14c3bb83b105d6 0x3bc27840538af2) (w 0x14c17783a10147 0x150401782bb0582 0x152c29e806d0096 0x148418781cb049e)))))) (q (q (q (q (q (w 0xc41a9854907ce 0x154406d80410a8a 0xbe20e806f014a 0xec412f81b10651) (w 0x37c19b4031845e 0xffc0dd830d06a6 0x66a020c391072a 0x12e03782410a0e)) (q (w 0x1542029c00500dd 0x1bc36080990162 0x77a036c02f0a8e 0x15ac02182210582) (w 0x152418486c10aa2 0x79c127854b0a7a 0x150401785470396 0x1514037806d0ea2))) (q (q (w 0x1bc025813700a6 0xbc1f280c0805f 0x144180402f80de 0xb44025c45d060a) (w 0x1b6017854e80a7 0x20614f82a50101 0x30a04cc0e10729 0x16ac09540a587d2)) (q (w 0x98c13083d50362 0x15fc0138568815b 0xc7406286508163 0xd4c1f0830d00d6) (w 0xf5c09c86ac8183 0x40418684010042 0x30402440c387c2 0x2606180090106)))) (q (q (q (w 0x4ac1eb844b0131 0x8541f081010042 0xc34004833309ea 0x261a9800d0802) (w 0xec053806b0ca1 0x1fc295402187c2 0xa94043406b8a52 0x940064099853e)) (q (w 0xc6c0fe8096804b 0x6ca04bc1ad015e 0xa9c19240af868a 0x1761fb805c8183) (w 0xe2061c3f10925 0xb7c032403987e2 0x860b4802080cb 0x652033c35900cd))) (q (q (w 0xfb42ea40c58692 0x1f61fa807c81ab 0xa62018c3a70061 0xd2c01440d987de) (w 0x3761a885368053 0x37e001807f0cfe 0x17da070c07f0b15 0x3a61ff830d06a6)) (q (w 0x166c03f80270b19 0x14dc013852881eb 0x4261a386b081f7 0x1b9a08bc0dd0005) (w 0x11ec01941198682 0x8cc11a81d10e76 0xa5c2a7411d876a 0xeb420480148247))))) (q (q (w 0x88c11081230842 0x153c1f4854b0746 0x12e0258544802b 0x102402c849b01ad) (w 0x554331842700c6 0x154202cc36b069a 0xa0432340638052 0x151402582ff0aa2)) (w 0x1af 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6980034645),(2,16980386007),(3,163),(4,127008962437301),(5,119860593524883),(6,146),(7,9408807865873045651508),(10,41874332968379991617671044524304400432),(11,9003042556542897758381),(12,443747814809176542631485532417283666329677),(13,140204713033950),(14,810716658913755188),(15,17614035657403322253988199937570127876),(16,1031429330310701218),(18,213),(19,16980287575),(20,4686036009553947828290),(21,16980385975),(22,8389304380),(23,16980017204),(24,74357129229002821289697363),(25,84024698282161779601981458),(26,76775866388575340004491462),(27,135254360121439),(28,69826370822199),(29,105015642783906),(30,50583239622709),(31,2150098843603716459575852614696964),(32,1144045712361316558),(33,1416257951662916387425514779833073013145305154),(34,69827377799260),(35,563010433339228201),(36,102266259734690),(37,1148539962850541620),(38,563007134804615245),(39,1139528367697477686),(40,121510062096436),(41,1148541614467481652),(42,572013783833567273),(43,14362779734),(44,2535563674273558828135888997335081),(46,51682885427219),(49,628927946231073339425929314356),(50,1153061706769506511),(51,37480722248663321169739820),(52,140204511600855),(53,139102583947304),(54,12080611380),(55,139102583685172),(58,3557171245),(59,139103254085719),(62,3837386691972967055367),(63,16979255381),(64,8302030245798761365556),(66,9076843046387410583734),(67,119860593524776),(68,572025879065829417),(69,127005875339426),(70,1148557008704086178),(72,2576128492272046993798201285656620),(74,14295662644),(75,76171329691790631067361460),(76,1013431426489106472),(77,138551150149807),(78,53332018634788),(79,1076430138319487070),(80,981902929958592674),(81,98959536562217),(82,17047404663),(83,103915996954786),(84,1139545960085102754),(85,4353900032388126728239),(86,4990022472862527024391017175253095),(87,1884265),(88,68175560081475),(94,963886880570277940),(96,1139534415615606868),(97,69825297080375),(98,495452588557656105),(102,140752589611215),(104,57179973738535),(106,572014334193483838),(107,67103057644863242021634100),(108,70126220757660545743331415),(109,8449577158643429531700),(110,16912449641),(111,712789),(112,1139536064278200407),(113,9408965512754081022142),(116,127008962699430),(117,139100905914530),(118,1761487),(121,572024230804701231),(122,139103657705574),(125,68175560081448),(126,688330328327572896684830023730),(127,1459221259950268420),(129,1008928926910283980),(132,572016533216559145),(133,6174711827),(138,4686004449718382747689),(139,138546787311701),(140,59380540940356),(142,172883050658922936315089959724831226650668),(144,12752183462),(147,53332488290336),(148,17114259637),(155,15503909074),(162,57180980633648),(165,1148555359369806007),(166,6509887521),(171,12752224305),(176,4649056922774018572332),(179,3910993502292410744876),(183,1148557009576755388),(186,123151007236136),(187,6752080345311889571927),(188,1148557008569884834),(191,4612176960270029594628),(195,1867881),(198,67),(199,3689691126247949647876),(202,4058752127206894788649),(211,1468220762757849094),(222,126458804224199),(226,140754468741339),(229,12080455732),(236,468412297619251205),(245,563017031013433421),(249,15053034108739421585474),(256,307042076661112990063823175724),(270,572024229798355023),(292,69824827498575),(304,14899929286),(307,15101255887),(311,30240126869509),(312,6376087637),(314,572025880072536158),(321,8389304373),(324,495453137709432877),(325,15101296847),(327,15235268791),(358,126455917649972),(395,98962556723252),(427,69826371084375),(431,140204712902839),(457,131407076245678),(468,140204511650017),(517,8389361723),(537,68726725247027),(553,1153061708313116862),(562,1769950938648330244),(564,6174711859),(565,1751958533056086060),(567,3318039),(577,130857387729111),(579,3557138473),(586,1769972931565568044),(587,16912916604),(590,1819512527466643500),(591,1842030525603495980),(602,3318085),(609,1196072),(622,307042076661112988414421516332),(627,12080791604),(671,4026982453),(682,1744936),(693,1035926878865449012),(702,2150190453584585897409895756611588),(742,572025880072405054),(744,69825297276990),(745,140202833838288),(750,531458844581601302),(757,17114603740),(759,60480052396080),(762,17114259634),(764,3691421732),(765,135255031472338),(767,69827377872958),(769,3173137230899041058820),(771,3837377660034230853670),(772,262470492037476332793191841836),(777,752191854459879465),(778,17114521810),(783,15101255878),(786,12751888526),(788,140754602959056),(792,69827377766453),(800,531458844581601318),(802,15053020599039849799746),(803,69827377856604),(804,6510256210),(807,50583239565348),(814,1026938368556441637),(819,68725651243061),(826,113262449844367),(827,123709823836368),(830,572025879535558743),(833,69827176489054),(837,118210789040275),(840,4353927054535982620710),(844,140754468741325),(847,860257356205703262),(851,69827377815646),(854,127006345191605),(857,14899667119),(858,633902378211985178799935684770),(859,116553870090281),(861,1499302),(864,17114833111),(865,12818825270),(866,3837386691973973729321),(871,4538430527368699109414),(874,9408965508355497582782),(875,572024230804594735),(877,1148557009576886460),(878,122408425186410819356295234),(882,860252403705200678),(892,14429184071),(893,572022031244574779),(896,981902380337037398),(900,15503966423),(901,127008492937378),(903,1468220762757849127),(906,17181712591),(907,9335097462319832506541),(910,486445940870610961),(912,69826236964912),(920,15503909011),(924,696387),(925,2576128490155799620174094440783916),(926,8389058613),(930,17114521813),(931,1153061708313141438),(938,69827377815614),(940,1153061706366836926),(941,121502545199184),(942,122604070322279),(945,140752589652175),(946,140204713033911),(952,17047142519),(953,14362787959),(965,122060220809399),(966,77380661434355422500454590),(967,14161526967),(968,4686022498755199959119),(970,68725181481013),(971,68725986992210),(992,123709488275639),(1000,495453138984509485),(1002,32038969460250520578236422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0xadc06b82eb00b1 0x87c1b5853d0a96 0x35e1a6806d009a 0xd34026800300b1) (w 0xa042e98062809b 0x35c00a8545009a 0x11c1d18205043e 0x14f42a583e90006)) (q (w 0x1b41b5841d069a 0x25414d8540802b 0xc5c007404780da 0x1b402380450aa2) (w 0xe8c10f80150a86 0x28c036836b069a 0x71c02981bc802b 0xe8c2a2821f0096))) (q (q (w 0x154427880ef0e3a 0xd5408c8089033e 0x1b41b5834d061e 0xab200ac0150646) (w 0x492023c1d303ba 0x1c2c08382b70d3e 0xf94200850709ce 0x136017854f0aa2)) (q (w 0x37c029c0950a81 0x13602680598a86 0x25a031c0150a41 0x1bc0e580bd07be) (w 0x18c2a3830d06a6 0x9a4120800c80c7 0x13420082e30376 0x564056404d80c6)))) (q (q (q (w 0x1be2b5867c80c7 0x72044c78f0f15 0x17d41e7814b056e 0x76026802f0a9e) (w 0x1a9c2a18403006d 0x153c00e855100de 0x760268549005e 0x26c05f83930d69)) (q (w 0x12c0c2818905aa 0x141c1fe816d08ba 0x742a2802b009a 0x15ac0318754806f) (w 0xac2a7854907ce 0x1514201804d059a 0x1542025c2b7003a 0x2f40258037806e))) (q (q (w 0x12e02682cd0486 0x152402586a7006d 0x1514026802b0a9e 0x3f200ec053003a) (w 0x7ac0484037876a 0x191c1b9827502ba 0x17fc01c8291080e 0x152c01780db0a9e)) (q (w 0x150429d83eb0a7a 0x72c00a8547017a 0x12e00e85210a8a 0x5840738073011d) (w 0x152c21284210176 0x153c148801d0a76 0xeb4123404d805e 0x1e4074854880c7))))) (q (q (q (q (w 0x1be00e853b00e2 0x134048c4690235 0x72c29d83eb00c6 0xbc2a78291003a) (w 0x148400a854700de 0x15040e580bd0096 0x151a00ac0950a8a 0xbc2a7804501b6)) (q (w 0x12e20c8068805f 0x144026c5eb0029 0x20416a830480c7 0x1504031845d009a) (w 0x154400a854301be 0x144026855080c7 0x154400a82e9001e 0xa6c017400f80c6))) (q (q (w 0x3c04a854100da 0x141c385402f80b2 0x9d415b8243017a 0xbc036800f0396) (w 0x14c00e853b07d6 0x90c30f80bc805f 0x5401782cd00a6 0x6c40628520802b)) (q (w 0xbc2a4856b002a 0x3e007801d0a76 0x11040a182050e75 0x8cc0f4853f0ba2) (w 0xf94324824b075a 0x1c0200ac29305e6 0x166a00ec699038a 0x29c007402f8752)))) (q (q (q (w 0xa841548700809b 0xfe420c845080a3 0x16601380e080a7 0x18e2d081170b25) (w 0x32034c7310019 0xa011c00f0046 0xf9c2cd406d815e 0xa0c2c3406f87d2)) (q (w 0x168c06f85948103 0x25e0508268812b 0x2a204dc0770b2d 0x1642cc40a18806) (w 0x8ac005800c80b3 0x8ac16480868017 0x28e06683070602 0x1aa053c2830045))) (q (q (w 0x2a6360852b004e 0x2a605482970a6d 0x14e4054814d024d 0x14b416c85388153) (w 0x14e422e83050152 0x21a056c0a90a5a 0x11740fb80650096 0x14b406f852b015a)) (q (w 0x14ac05185390152 0x2a4296845d01be 0x2642f5404b8a72 0x14b422e81730eb2) (w 0x12c29480ad0152 0x37c294404b8a72 0x10410c870880cb 0x10dc0c380af0906)))))) (q (q (q (q (q (w 0x90426140998096 0x86428280970147 0xd419881d303ba 0x14aa01ac04b086e) (w 0x1b5c1d0409781be 0x9c2c740a98712 0x1c5406040ad8b82 0x2e605c8720817b)) (q (w 0x3a05fc113001d 0x40400740c187c2 0x336094800e818b 0x3a06bc6ad001d) (w 0x2400740218042 0x36e24b800e8013 0x142007c057001d 0x72028c45f0e2a))) (q (q (w 0x7622f80510ec6 0x161c00e829b00c5 0x15e040806280a3 0x17e402f80ff0495) (w 0x56c23584b1001e 0x2ec2ac859d02ba 0x1142958407084a 0x161c028864706e2)) (q (w 0x5fa007c01d00c6 0xe1c125827103b2 0x3c22185cd0732 0x101c028864706a2) (w 0x161c3b9801d00c6 0x102c031400f8a56 0xdc1234045803a 0x127423785870ee6)))) (q (q (q (w 0x16742ac852b00e6 0x156404880450176 0xba01bc5870ee6 0x10cc202811b00f2) (w 0x7403180370842 0x25429587730ab2 0x74031829b001e 0xb42c3402f8b0e)) (q (w 0xbe017801d00c6 0x3c04a845d0309 0xb2007c02f02b2 0x74031800f0276) (w 0x7402b400f8b0e 0x14ac0728612805b 0x60c09080af017e 0x144401080090182))) (q (q (w 0x1664359804d018a 0xe143538691056e 0x35c038859b068a 0x29404a816b0242) (w 0x740318511019a 0x2a004c00f005a 0xe94367400b8452 0x9c015804e801f)) (q (w 0x1592010c24f00ee 0x164c2d685a10f82 0xbe0128556805b 0x2842ad402b8056) (w 0xac28985970b12 0x924100402b805a 0x181c1ab839f0742 0x8405880fb01b6))))) (q (q (q (q (w 0xac01080dd0056 0xae03f81168043 0x100c3c785fb00c5 0x90c03185ad0aca) (w 0x76002801c805b 0x742968351011d 0x34c010802d0056 0x24c0ae80cb019e)) (q (w 0xf94079401d82b2 0x47c03e86028043 0x472016c3b5046a 0xde123824b03e2) (w 0x199a016c3b10059 0xe72022c147052e 0x140ba404d8c8a 0x15542948683075a))) (q (q (w 0x1a9c01585370a56 0x13e02585550a52 0xffc01ac1bb0069 0x15541a9830d00d6) (w 0xf9404f848280a3 0x25c02885370096 0x212028c5550a52 0xc3426183ff0d16)) (q (w 0x14c202bc1bb06a6 0x3a027c04f00a2 0xe141f680a901a2 0x155414d852880d7) (w 0x1de044852280e7 0xe8203ec15902ba 0x56433b821f02ae 0x1f424e86dd0a5a)))) (q (q (q (w 0xe140f58755025a 0x4ec15b85250a66 0x191c20384250176 0x15c298804f00e6) (w 0x12e4387800e80e7 0x1bec24a844301aa 0x324007407d87da 0x14b2007c3ed0dae)) (q (w 0x12840788225000a 0x3c03e812d092a 0x1c841ce80b30406 0xe1429b824f0a66) (w 0x12e40f980188103 0x6624a849f00ce 0x14b201cc03900ed 0x87c11280778cee))) (q (q (w 0x1284390839d01e2 0x149401c84950032 0xe1403e8159056e 0x93c1f685550a52) (w 0x56401c40198a66 0xe741d580670886 0x72410382030652 0xe141f682b70032)) (q (w 0x80c3e881448033 0x10c1d882468073 0x19e1c283ed05d6 0x2d42f7821f00ee) (w 0x93c292853306ea 0x155429483850072 0x14b4111806680ef 0x1dc1ce821f0cee))))))) (q (q (q (q (q (q (w 0x93c29285330072 0xe61c285550a52 0x19c139801d0885 0x80c39081ed09ba) (w 0xe400c806b001e 0x93c2928533070a 0xc3c1f685550a52 0x1cc02b8531009e)) (q (w 0x1852007c057015e 0x25c00785390146 0x192007c5550a52 0x4c2ee40198aaa) (w 0x1d7401840138c82 0x12c3248385075a 0x7604c85550a52 0xc618683530069))) (q (q (w 0x76018801d0a61 0x50c16080370101 0x148c011853f002a 0x741ff84030a62) (w 0xa042928533083a 0x14a402583e5001e 0x7629580990aaa 0x87402183b10f2d)) (q (w 0xdc42418531070a 0x11c20386470082 0x14ac04c801d0a6e 0x3c14085250a66) (w 0x12c1f2843705d2 0x1b200ec5550a52 0x12c00e82bf00a2 0x21a00ec5550a52)))) (q (q (q (w 0x3c15482a104ce 0x64295801d0a5a 0x15540538528801f 0x61c007c00f0a6e) (w 0x14b4149824a803b 0x14ac2aa8529000a 0x14bc01485370032 0xf942998525001e)) (q (w 0x2ac01040318096 0x4dc30485310043 0xeb411782330f22 0x4f40a183110626) (w 0x8c01e864f0c92 0x14ac002852d0526 0x7401485370032 0x12c1f285330a4a))) (q (q (w 0x155401885290342 0x1652007c00f0a5e 0x142d1807f004e 0x90c03f80088033) (w 0xc1c0e2800a803b 0x7422f80bd08be 0xa4c2ab400b800a 0x165403f85a2803b)) (q (w 0x13dc03f84f8804f 0xcac1c187648053 0x1f541d9855900f6 0x15b42ce810d0a7e) (w 0x3d407580c70276 0xd44288808d00de 0x3d401f832a8063 0xd7c02983830ab2))))) (q (q (q (q (w 0x7f408182af08a6 0xf640bc86db02de 0x8d402f865d027a 0x193c01e83a70762) (w 0x16741498649090e 0x165c22d85110ada 0x2c01285870062 0xadc3ad403186a2)) (q (w 0xe61a88002806b 0x452015c02b0159 0xfac009403f87e2 0x7e02f801e8027) (w 0x38a010c3e50041 0x1b9436a4041879a 0x65436283830766 0x17e2021c07907ea))) (q (q (w 0x942c440118022 0x26a023c00f0072 0x18404e404b8d82 0xcb40e481a6809f) (w 0xec42be818f0972 0x1924125810b08ca 0x50c09e864f00be 0x1461a483e7007a)) (q (w 0x1562023c0470b2d 0x18a029c5570006 0xa0c2d640578506 0x19606f800880c3) (w 0x3c03f86c10061 0xfec020861480cf 0x15c17184370d86 0xa0c2de404180ce)))) (q (q (q (w 0xf340d8804280d7 0xb8c1fd826304c2 0x1ac020800f06a2 0x17c016404380ce) (w 0xfac39c85f90f2e 0x166c1a8803900f2 0xe4020804300c6 0x182020c067001e)) (q (w 0x192020c0410096 0x1572020c0410086 0x1c240204043809e 0xe4018804185c6) (w 0x8c0208057001e 0x1e3401a801a8063 0xe841b4838302e6 0x13dc35b82250e3a))) (q (q (w 0xc4007858906a2 0x114018859308b6 0x6e01180310b12 0xe0c1d0821f0c51) (w 0xd4422e81730e8e 0x3c35b800f0036 0xc63a2801b8062 0x119201ac2930b29)) (q (w 0xcc23a824b0022 0x42c07b818d0026 0x12408281248023 0x3aa009c0070076) (w 0x1c0454033800e 0x19d4312800c800f 0x2cc144400d82d6 0x10607a85bc8077)))))) (q (q (q (q (q (w 0x11603a80b90221 0x1682024c00b0b25 0xec022400b8016 0xc42b3403b870a) (w 0xc42d040458ab2 0x2dc2fc404b8b92 0x4f408640578a7e 0x2c2cb405f81f2)) (q (w 0x18602485888017 0x2c01880190b5d 0xac2ce400b8096 0x9e00d80268033) (w 0x12d403e81c901fd 0x652015c49d02ce 0x1632025c0550df2 0x142b240558506))) (q (q (w 0xe14025800e80c7 0xdc21f804c8097 0xb0415d8011093e 0x54149805700be) (w 0x46007803f031a 0x169c012858d0b72 0xaa00ac24f0096 0xeb41d880010042)) (q (w 0x14401d805f0496 0x634187801d0c92 0x155c1c28561049e 0x155c021800f004a) (w 0x157c2ad800f004a 0x60188771002a 0x63401a802d048d 0x16541378079049e)))) (q (q (q (w 0x114012800f0062 0x93c00085af0b7e 0x603480310ee2 0x2a00ac0550b79) (w 0x2e127804b0e7a 0x2c0318283005d 0x187c01281bb002a 0x600082e9000a)) (q (w 0x2002c351001d 0x60768005001a 0x30c02e801f021d 0x3dc0008019057e) (w 0x1652005c00f007e 0x1dcc00840158c62 0x161c2ce804700a6 0x4012801b0b46))) (q (q (w 0x1654318800a8023 0x3c02380110072 0x401280530036 0x401280090017) (w 0xe439e80488023 0x94029800b0022 0x161a005c00f0002 0x1aea008c001004a)) (q (w 0x3c077860700e2 0x42402040198016 0x5c190800706d2 0x5ac0c1828f01ca) (w 0xf6409d819f00b6 0x16401e824b0c9e 0x2c023804f0526 0x4412185a1004e))))) (q (q (q (w 0x90c004800f0002 0x161a003c0010022 0x1c0a380250f2a 0x1c5c0c140078002) (w 0x20c019816b0026 0xc34200835301b2 0x18415f817701ea 0x164c005801b0b2a)) (q (w 0x40038003004a 0x162c00c80288013 0x1c00185930012 0x52004c001004a) (w 0x9400380030036 0xa2c006400f8012 0x2c0a384250502 0x6c2ca8009080e))) (w 0x940078001008e 0x8c00280070006 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h14 h15 h28 h44 h56 h58 h60 h64 h75 h76 h79 h92 h96 h100 h108 h120 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u80 := (R u96 (R u79 (R u76 Z809 76) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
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
  have u74 := (R (R (R (R u76 (R Z614 u75 75) 76) u80 80) u92 92) u108 108)
  have u68 := (R (R (R (R u76 (R Z616 u75 75) 76) u80 80) u92 92) u108 108)
  have u211 := (R u212 Z3335 212)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have u4 := (R u68 Z141 68)
  have u67 := (R u100 (R u76 (R u68 Z176 68) 76) 100)
  have u72 := (R u100 (R u76 (R u68 Z185 68) 76) 100)
  have u84 := (R u100 (R u76 (R u68 Z187 68) 76) 100)
  have u10 := (R u74 Z459 74)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u37 Z1959 37),(R u121 Z3040 121),(R u1 Z3 1)⟩,⟨Z962,Z2329,Z3488,Z962⟩,⟨(R u121 Z1265 121),(R (R Z2484 u80 80) u108 108),(R Z3917 u72 72),(R u121 Z1265 121)⟩,⟨(R u96 Z1647 96),(R Z2803 u120 120),Z4100,(R u96 Z1647 96)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R u56 Z2019 56),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 Z1064 85),Z2358,Z3546,(R u85 Z1064 85)⟩,⟨(R (R Z1388 u75 75) u92 92),Z2592,(R Z4017 u84 84),(R (R Z1388 u75 75) u92 92)⟩,⟨Z1729,(R (R (R u56 Z2884 56) u64 64) u184 184),Z4131,Z1729⟩⟩,⟨⟨(R (R u79 (R Z771 u75 75) 79) u80 80),(R u121 Z2106 121),(R (R Z3232 u64 64) u191 191),(R (R u79 (R Z771 u75 75) 79) u80 80)⟩,⟨(R u85 Z1106 85),Z2390,Z3661,(R u85 Z1106 85)⟩,⟨(R u14 Z1510 14),(R u60 Z2649 60),Z4039,(R u14 Z1510 14)⟩,⟨(R u100 Z1850 100),(R u121 Z2934 121),Z4158,(R u100 Z1850 100)⟩⟩,⟨⟨Z898,(R (R Z2218 u75 75) u108 108),Z3317,Z898⟩,⟨(R u85 Z1170 85),(R u79 Z2426 79),Z3823,(R u85 Z1170 85)⟩,⟨(R (R Z1577 u15 15) u32 32),(R u101 (R u85 Z2736 85) 101),Z4059,(R (R Z1577 u15 15) u32 32)⟩,⟨(R u101 Z1898 101),(R u121 Z2981 121),(R u101 Z1898 101),(R u101 Z1898 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 Z1970 37),(R u57 Z3111 57),(R u65 Z31 65)⟩,⟨Z990,Z2335,Z3498,Z990⟩,⟨Z1288,(R u57 Z2490 57),Z3986,Z1288⟩,⟨(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u56 Z2815 56),Z4115,(R u96 (R (R Z1657 u80 80) u92 92) 96)⟩⟩,⟨⟨(R u76 (R u74 Z501 74) 76),(R u100 Z2042 100),Z3204,(R u76 (R u74 Z501 74) 76)⟩,⟨(R u85 Z1069 85),Z2369,Z3608,(R u85 Z1069 85)⟩,⟨(R (R Z1392 u75 75) u92 92),(R Z2615 u179 179),(R Z4023 u84 84),(R (R Z1392 u75 75) u92 92)⟩,⟨(R u100 Z1749 100),(R u57 Z2922 57),Z4135,(R u100 Z1749 100)⟩⟩,⟨⟨(R (R (R Z802 u12 12) u15 15) u32 32),(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R (R Z3236 u64 64) u191 191),(R (R (R Z802 u12 12) u15 15) u32 32)⟩,⟨(R u21 Z1130 21),Z2409,Z3668,(R u21 Z1130 21)⟩,⟨(R u14 Z1520 14),(R u60 Z2656 60),Z4043,(R u14 Z1520 14)⟩,⟨(R u37 Z1873 37),(R u121 Z2938 121),Z4167,(R u37 Z1873 37)⟩⟩,⟨⟨Z908,(R Z2222 u75 75),Z3322,Z908⟩,⟨(R u56 Z1192 56),Z2435,Z3868,(R u56 Z1192 56)⟩,⟨(R u96 Z1584 96),Z2753,Z4081,(R u96 Z1584 96)⟩,⟨(R u37 Z1906 37),(R u60 (R u57 Z3002 57) 60),(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u101 Z1987 101),Z3129,(R u1 Z45 1)⟩,⟨(R (R (R Z1015 u4 4) u28 28) u148 148),Z2341,Z3505,(R (R (R Z1015 u4 4) u28 28) u148 148)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2551,Z3998,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z2853 u120 120),Z4119,(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R (R Z533 u12 12) u15 15),(R u57 Z2067 57),Z3208,(R (R Z533 u12 12) u15 15)⟩,⟨(R u21 Z1077 21),(R Z2378 u78 78),Z3632,(R u21 Z1077 21)⟩,⟨(R u21 Z1456 21),Z2641,(R Z4027 u84 84),(R u21 Z1456 21)⟩,⟨Z1765,(R u57 Z2926 57),Z4141,Z1765⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z2183,Z3260,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1142 21),Z2414,Z3752,(R u21 Z1142 21)⟩,⟨(R u96 Z1539 96),(R u60 (R u56 Z2665 56) 60),Z4049,(R u96 Z1539 96)⟩,⟨(R u37 (R Z1888 u5 5) 37),(R u121 Z2942 121),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩,⟨⟨Z936,(R u37 Z2287 37),Z3327,Z936⟩,⟨(R Z1203 u32 32),Z2450,(R Z3901 u72 72),(R Z1203 u32 32)⟩,⟨(R u96 Z1588 96),(R u56 Z2767 56),Z4085,(R u96 Z1588 96)⟩,⟨(R u37 Z1911 37),(R u57 Z3012 57),(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),(R u101 Z1998 101),(R u121 Z3143 121),(R (R (R Z349 u67 67) u69 69) u72 72)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u14 Z2347 14),Z3521,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1358,(R (R Z2565 u58 58) u178 178),Z4007,Z1358⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u56 Z2863 56),Z4125,(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),(R u57 Z2080 57),Z3225,(R (R Z669 u69 69) u78 78)⟩,⟨(R u21 Z1083 21),Z2383,Z3644,(R u21 Z1083 21)⟩,⟨(R u85 Z1488 85),Z2645,(R Z4033 u84 84),(R u85 Z1488 85)⟩,⟨(R u100 Z1796 100),(R u121 Z2930 121),Z4148,(R u100 Z1796 100)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z2193 u44 44) u171 171),Z3293,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u85 Z1158 85),(R u79 Z2418 79),Z3774,(R u85 Z1158 85)⟩,⟨Z1553,(R u37 (R u21 Z2710 21) 37),Z4055,Z1553⟩,⟨(R u101 Z1892 101),(R u121 Z2977 121),(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z945,(R u101 Z2304 101),Z3428,Z945⟩,⟨(R u57 Z1242 57),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3908 u72 72),(R u57 Z1242 57)⟩,⟨(R u79 Z1596 79),Z2778,Z4090,(R u79 Z1596 79)⟩,⟨(R u101 Z1934 101),(R u121 Z3036 121),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u37 Z1960 37),(R u121 Z3041 121),(R u1 Z5 1)⟩,⟨Z980,Z2330,Z3491,Z980⟩,⟨(R u121 Z1268 121),(R Z2485 u80 80),(R Z3981 u84 84),(R u121 Z1268 121)⟩,⟨(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2806,Z4101,(R u96 (R (R Z1653 u80 80) u92 92) 96)⟩⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R u56 Z2025 56),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u76 (R u74 Z488 74) 76)⟩,⟨(R u85 Z1065 85),Z2361,Z3551,(R u85 Z1065 85)⟩,⟨(R Z1389 u92 92),Z2594,(R Z4018 u84 84),(R Z1389 u92 92)⟩,⟨Z1732,(R (R (R u56 Z2885 56) u64 64) u184 184),Z4132,Z1732⟩⟩,⟨⟨(R (R u79 (R Z773 u75 75) 79) u80 80),Z2117,(R (R Z3233 u64 64) u191 191),(R (R u79 (R Z773 u75 75) 79) u80 80)⟩,⟨(R u85 Z1109 85),Z2394,Z3663,(R u85 Z1109 85)⟩,⟨(R u14 Z1517 14),Z2651,Z4040,(R u14 Z1517 14)⟩,⟨(R u100 (R u68 Z1854 68) 100),(R u121 Z2935 121),Z4159,(R u100 (R u68 Z1854 68) 100)⟩⟩,⟨⟨Z899,(R (R Z2219 u75 75) u108 108),Z3318,Z899⟩,⟨(R u85 Z1171 85),(R u79 Z2427 79),Z3854,(R u85 Z1171 85)⟩,⟨(R u96 Z1580 96),(R u101 (R u85 Z2742 85) 101),Z4060,(R u96 Z1580 96)⟩,⟨(R u101 Z1901 101),(R u121 Z2982 121),(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 Z1972 37),(R u57 Z3112 57),(R u65 Z32 65)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u14 Z2336 14),Z3500,(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2511,Z3991,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2823,Z4116,(R u96 (R (R Z1658 u80 80) u92 92) 96)⟩⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u78 78),(R u100 Z2048 100),Z3205,(R (R u74 (R Z510 u66 66) 74) u78 78)⟩,⟨(R u85 Z1073 85),Z2372,Z3610,(R u85 Z1073 85)⟩,⟨(R Z1393 u75 75),(R Z2616 u179 179),(R Z4024 u84 84),(R Z1393 u75 75)⟩,⟨(R u100 Z1750 100),(R u57 Z2923 57),Z4136,(R u100 Z1750 100)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3252,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1131 21),Z2411,Z3670,(R u21 Z1131 21)⟩,⟨(R u96 Z1527 96),(R u60 (R u56 Z2658 56) 60),Z4044,(R u96 Z1527 96)⟩,⟨(R u37 Z1879 37),(R u121 Z2939 121),(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨Z927,Z2276,Z3323,Z927⟩,⟨Z1194,Z2437,Z3872,Z1194⟩,⟨(R u96 (R u79 Z1585 79) 96),(R u56 Z2764 56),Z4082,(R u96 (R u79 Z1585 79) 96)⟩,⟨(R u37 Z1907 37),(R u60 (R u57 Z3003 57) 60),(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u101 Z1995 101),(R u121 Z3132 121),(R u1 Z102 1)⟩,⟨(R u21 Z1044 21),(R u14 Z2342 14),Z3506,(R u21 Z1044 21)⟩,⟨(R Z1336 u92 92),Z2560,Z4000,(R Z1336 u92 92)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z2855 u120 120),Z4122,(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R u57 Z2070 57),Z3209,(R (R Z534 u12 12) u15 15)⟩,⟨(R u21 Z1078 21),(R Z2379 u78 78),Z3635,(R u21 Z1078 21)⟩,⟨(R u21 Z1458 21),Z2642,(R Z4028 u84 84),(R u21 Z1458 21)⟩,⟨Z1782,(R u57 Z2927 57),Z4142,Z1782⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z2188,Z3261,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u21 Z1144 21),(R u79 Z2415 79),Z3756,(R u21 Z1144 21)⟩,⟨(R u96 Z1541 96),(R u100 Z2676 100),Z4051,(R u96 Z1541 96)⟩,⟨(R u101 Z1889 101),(R u121 Z2943 121),(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨Z941,(R u37 Z2290 37),Z3328,Z941⟩,⟨(R (R (R Z1231 u72 72) u84 84) u120 120),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3902 u72 72),(R (R (R Z1231 u72 72) u84 84) u120 120)⟩,⟨(R u96 (R u79 Z1589 79) 96),(R u56 Z2768 56),Z4086,(R u96 (R u79 Z1589 79) 96)⟩,⟨(R u37 Z1913 37),(R u57 Z3013 57),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩⟩,⟨⟨⟨(R u1 Z420 1),(R u101 Z1999 101),(R u121 Z3144 121),(R u1 Z420 1)⟩,⟨(R u85 Z1060 85),(R u14 Z2348 14),Z3522,(R u85 Z1060 85)⟩,⟨(R (R Z1363 u28 28) u155 155),Z2588,Z4008,(R (R Z1363 u28 28) u155 155)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R u56 Z2875 56),Z4126,(R u101 (R u65 Z1703 65) 101)⟩⟩,⟨⟨(R u14 Z681 14),(R u121 Z2093 121),Z3227,(R u14 Z681 14)⟩,⟨(R u21 Z1085 21),Z2385,Z3645,(R u21 Z1085 21)⟩,⟨Z1500,Z2646,Z4034,Z1500⟩,⟨(R u100 Z1799 100),(R u121 Z2931 121),Z4149,(R u100 Z1799 100)⟩⟩,⟨⟨Z883,(R (R Z2194 u44 44) u171 171),(R u96 Z3294 96),Z883⟩,⟨(R u85 Z1159 85),Z2420,Z3811,(R u85 Z1159 85)⟩,⟨Z1566,(R u37 (R u21 Z2716 21) 37),Z4056,Z1566⟩,⟨(R u101 Z1894 101),(R u121 Z2978 121),(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩,⟨⟨Z946,(R u101 Z2307 101),Z3430,Z946⟩,⟨(R u57 Z1245 57),Z2475,(R Z3909 u72 72),(R u57 Z1245 57)⟩,⟨(R u79 Z1598 79),Z2796,Z4092,(R u79 Z1598 79)⟩,⟨(R u101 Z1937 101),(R u121 Z3037 121),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u37 Z1961 37),Z3105,(R u1 Z9 1)⟩,⟨(R (R Z983 u67 67) u84 84),Z2332,Z3495,(R (R Z983 u67 67) u84 84)⟩,⟨(R u121 Z1274 121),(R (R Z2486 u80 80) u108 108),(R Z3982 u84 84),(R u121 Z1274 121)⟩,⟨(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u56 Z2811 56),Z4102,(R u96 (R (R Z1655 u80 80) u92 92) 96)⟩⟩,⟨⟨(R u76 (R u74 Z489 74) 76),(R u56 Z2031 56),(R (R (R Z3181 u58 58) u64 64) u190 190),(R u76 (R u74 Z489 74) 76)⟩,⟨(R u85 Z1066 85),Z2366,Z3559,(R u85 Z1066 85)⟩,⟨(R (R Z1390 u75 75) u92 92),Z2610,(R Z4020 u84 84),(R (R Z1390 u75 75) u92 92)⟩,⟨(R Z1734 u36 36),(R u57 Z2919 57),Z4133,(R Z1734 u36 36)⟩⟩,⟨⟨(R (R u79 (R Z775 u75 75) 79) u80 80),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3234 u64 64) u191 191),(R (R u79 (R Z775 u75 75) 79) u80 80)⟩,⟨(R u85 Z1111 85),Z2399,Z3665,(R u85 Z1111 85)⟩,⟨Z1518,(R u60 (R u56 Z2652 56) 60),Z4041,Z1518⟩,⟨(R u100 (R u68 Z1860 68) 100),(R u121 Z2936 121),Z4160,(R u100 (R u68 Z1860 68) 100)⟩⟩,⟨⟨Z903,(R (R Z2220 u75 75) u108 108),Z3319,Z903⟩,⟨Z1182,(R u79 Z2428 79),Z3865,Z1182⟩,⟨(R u96 (R u79 Z1582 79) 96),(R u101 (R u85 Z2745 85) 101),Z4063,(R u96 (R u79 Z1582 79) 96)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R u60 (R u57 Z3000 57) 60),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u101 Z1985 101),(R u57 Z3117 57),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R (R Z1013 u4 4) u28 28) u148 148),(R u14 Z2339 14),Z3501,(R (R (R Z1013 u4 4) u28 28) u148 148)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u121 Z2516 121),Z3992,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154)⟩,⟨Z1659,Z2850,Z4117,Z1659⟩⟩,⟨⟨Z528,(R (R Z2061 u72 72) u120 120),Z3206,Z528⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2376,Z3612,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u21 Z1449 21),(R Z2618 u179 179),(R Z4025 u84 84),(R u21 Z1449 21)⟩,⟨(R u100 Z1752 100),(R u57 Z2924 57),Z4139,(R u100 Z1752 100)⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z2164 u108 108),Z3258,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1133 21),(R u79 Z2412 79),Z3689,(R u21 Z1133 21)⟩,⟨(R u96 Z1530 96),(R u56 Z2660 56),Z4045,(R u96 Z1530 96)⟩,⟨(R u37 Z1880 37),(R u121 Z2940 121),(R u37 Z1880 37),(R u37 Z1880 37)⟩⟩,⟨⟨(R (R Z930 u66 66) u84 84),(R u37 Z2278 37),Z3325,(R (R Z930 u66 66) u84 84)⟩,⟨(R u56 Z1195 56),Z2439,(R Z3899 u72 72),(R u56 Z1195 56)⟩,⟨(R u96 Z1586 96),(R u56 Z2765 56),Z4083,(R u96 Z1586 96)⟩,⟨(R u37 Z1908 37),(R u57 Z3010 57),(R u37 Z1908 37),(R u37 Z1908 37)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u101 Z1996 101),(R u121 Z3137 121),(R u1 Z103 1)⟩,⟨(R u21 Z1046 21),(R u14 Z2344 14),Z3517,(R u21 Z1046 21)⟩,⟨Z1341,(R (R Z2562 u58 58) u178 178),Z4002,Z1341⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z2856 u120 120),Z4123,(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z618,(R u57 Z2074 57),Z3210,Z618⟩,⟨(R u21 Z1080 21),(R Z2381 u78 78),Z3639,(R u21 Z1080 21)⟩,⟨(R u21 Z1462 21),Z2643,(R Z4029 u84 84),(R u21 Z1462 21)⟩,⟨(R Z1787 u36 36),(R u57 Z2928 57),Z4143,(R Z1787 u36 36)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z2191 u44 44) u171 171),Z3262,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u85 Z1156 85),Z2416,Z3769,(R u85 Z1156 85)⟩,⟨Z1544,(R (R (R Z2695 u84 84) u120 120) u124 124),Z4052,Z1544⟩,⟨(R u101 Z1890 101),(R u121 Z2944 121),(R u101 Z1890 101),(R u101 Z1890 101)⟩⟩,⟨⟨Z943,(R u37 Z2296 37),Z3424,Z943⟩,⟨Z1235,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3905 u72 72),Z1235⟩,⟨(R u79 Z1591 79),(R u56 Z2769 56),Z4087,(R u79 Z1591 79)⟩,⟨(R u101 Z1932 101),(R u57 Z3014 57),(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩⟩,⟨⟨⟨(R (R Z429 u10 10) u137 137),(R u101 Z2000 101),Z3158,(R (R Z429 u10 10) u137 137)⟩,⟨(R u85 Z1061 85),(R u14 Z2349 14),Z3524,(R u85 Z1061 85)⟩,⟨(R (R Z1364 u28 28) u155 155),Z2589,Z4014,(R (R Z1364 u28 28) u155 155)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4127,(R u101 (R u65 Z1704 65) 101)⟩⟩,⟨⟨(R u14 Z687 14),(R u121 Z2096 121),Z3228,(R u14 Z687 14)⟩,⟨(R u85 Z1103 85),Z2387,Z3649,(R u85 Z1103 85)⟩,⟨(R u14 Z1506 14),Z2647,Z4036,(R u14 Z1506 14)⟩,⟨(R Z1817 u67 67),(R u121 Z2932 121),Z4152,(R Z1817 u67 67)⟩⟩,⟨⟨Z894,(R (R Z2195 u44 44) u171 171),(R u96 Z3300 96),Z894⟩,⟨(R u85 Z1167 85),(R u79 Z2421 79),Z3816,(R u85 Z1167 85)⟩,⟨Z1571,(R u37 (R u21 Z2719 21) 37),Z4057,Z1571⟩,⟨(R u101 Z1895 101),(R u121 Z2979 121),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨Z956,(R u101 Z2310 101),Z3446,Z956⟩,⟨(R u57 Z1251 57),(R Z2482 u108 108),(R Z3910 u72 72),(R u57 Z1251 57)⟩,⟨(R u79 Z1599 79),Z2797,Z4094,(R u79 Z1599 79)⟩,⟨(R u101 Z1939 101),(R u121 Z3038 121),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u37 Z1969 37),(R u57 Z3106 57),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z985 u67 67) u84 84),(R u14 Z2333 14),Z3496,(R (R Z985 u67 67) u84 84)⟩,⟨(R u121 Z1277 121),(R (R Z2487 u80 80) u108 108),Z3984,(R u121 Z1277 121)⟩,⟨(R u96 (R Z1656 u80 80) 96),(R u56 Z2814 56),Z4114,(R u96 (R Z1656 u80 80) 96)⟩⟩,⟨⟨(R u74 Z495 74),(R Z2033 u36 36),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u74 Z495 74)⟩,⟨(R u85 Z1068 85),Z2367,Z3560,(R u85 Z1068 85)⟩,⟨(R (R Z1391 u75 75) u92 92),Z2613,(R Z4021 u84 84),(R (R Z1391 u75 75) u92 92)⟩,⟨(R Z1735 u36 36),(R u57 Z2921 57),Z4134,(R Z1735 u36 36)⟩⟩,⟨⟨(R u14 Z792 14),(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R (R Z3235 u64 64) u191 191),(R u14 Z792 14)⟩,⟨Z1129,(R Z2406 u15 15),Z3666,Z1129⟩,⟨(R u14 Z1519 14),(R u56 Z2654 56),Z4042,(R u14 Z1519 14)⟩,⟨(R (R u100 Z1865 100) u108 108),(R u121 Z2937 121),Z4161,(R (R u100 Z1865 100) u108 108)⟩⟩,⟨⟨Z906,(R (R Z2221 u75 75) u108 108),Z3321,Z906⟩,⟨(R u56 Z1189 56),Z2429,Z3866,(R u56 Z1189 56)⟩,⟨(R u96 Z1583 96),(R u101 (R u85 Z2746 85) 101),Z4064,(R u96 Z1583 96)⟩,⟨Z1905,(R u60 (R u57 Z3001 57) 60),Z1905,Z1905⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u101 Z1986 101),(R u57 Z3118 57),(R u1 Z42 1)⟩,⟨(R (R (R Z1014 u4 4) u28 28) u148 148),Z2340,Z3503,(R (R (R Z1014 u4 4) u28 28) u148 148)⟩,⟨(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2541,Z3996,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z2852,Z4118,(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z532,Z2064,Z3207,Z532⟩,⟨Z1076,(R Z2377 u78 78),Z3613,Z1076⟩,⟨(R u21 Z1452 21),(R Z2619 u179 179),(R Z4026 u84 84),(R u21 Z1452 21)⟩,⟨Z1755,(R u57 Z2925 57),Z4140,Z1755⟩⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z2170,Z3259,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1140 21),Z2413,Z3690,(R u21 Z1140 21)⟩,⟨(R u96 Z1537 96),(R u60 Z2662 60),Z4048,(R u96 Z1537 96)⟩,⟨(R u37 Z1885 37),(R u121 Z2941 121),(R u37 Z1885 37),(R u37 Z1885 37)⟩⟩,⟨⟨(R (R Z932 u66 66) u84 84),(R u37 Z2284 37),Z3326,(R (R Z932 u66 66) u84 84)⟩,⟨(R u56 Z1201 56),Z2444,(R (R Z3900 u72 72) u84 84),(R u56 Z1201 56)⟩,⟨(R u96 (R u79 Z1587 79) 96),(R u56 Z2766 56),Z4084,(R u96 (R u79 Z1587 79) 96)⟩,⟨(R u37 Z1910 37),(R u57 Z3011 57),(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u101 Z1997 101),(R u121 Z3138 121),(R u1 Z104 1)⟩,⟨(R u21 Z1057 21),(R u14 Z2345 14),Z3519,(R u21 Z1057 21)⟩,⟨Z1355,(R (R Z2563 u58 58) u178 178),Z4004,Z1355⟩,⟨(R u101 (R u65 Z1692 65) 101),(R u56 Z2862 56),Z4124,(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨(R (R Z644 u5 5) u15 15),(R u57 Z2076 57),Z3211,(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1081 21),Z2382,Z3641,(R u21 Z1081 21)⟩,⟨(R u21 Z1467 21),Z2644,(R Z4032 u84 84),(R u21 Z1467 21)⟩,⟨(R Z1788 u36 36),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4147,(R Z1788 u36 36)⟩⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R (R Z2192 u44 44) u171 171),Z3263,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u85 Z1157 85),(R u79 Z2417 79),Z3773,(R u85 Z1157 85)⟩,⟨(R Z1551 u78 78),Z2700,Z4054,(R Z1551 u78 78)⟩,⟨(R u101 Z1891 101),(R u121 Z2945 121),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨Z944,(R Z2299 u173 173),Z3427,Z944⟩,⟨(R u57 Z1239 57),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3907 u72 72),(R u57 Z1239 57)⟩,⟨(R u79 Z1595 79),Z2770,Z4088,(R u79 Z1595 79)⟩,⟨(R u101 Z1933 101),(R u57 Z3015 57),(R u101 Z1933 101),(R u101 Z1933 101)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z2011,Z3167,(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1062 85),Z2356,Z3525,(R u85 Z1062 85)⟩,⟨(R (R Z1365 u28 28) u155 155),Z2591,Z4016,(R (R Z1365 u28 28) u155 155)⟩,⟨Z1712,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4128,Z1712⟩⟩,⟨⟨(R (R u14 (R Z692 u10 10) 14) u142 142),(R u121 Z2102 121),Z3231,(R (R u14 (R Z692 u10 10) 14) u142 142)⟩,⟨(R u85 Z1104 85),Z2388,Z3651,(R u85 Z1104 85)⟩,⟨Z1507,(R u56 Z2648 56),Z4037,Z1507⟩,⟨(R u100 Z1845 100),(R u121 Z2933 121),Z4153,(R u100 Z1845 100)⟩⟩,⟨⟨Z897,(R Z2217 u108 108),(R u96 Z3306 96),Z897⟩,⟨(R u85 Z1168 85),Z2425,Z3817,(R u85 Z1168 85)⟩,⟨(R (R Z1574 u15 15) u32 32),(R u37 (R u21 Z2720 21) 37),Z4058,(R (R Z1574 u15 15) u32 32)⟩,⟨(R u101 Z1896 101),(R u121 Z2980 121),(R u101 Z1896 101),(R u101 Z1896 101)⟩⟩,⟨⟨Z959,(R u101 Z2311 101),Z3470,Z959⟩,⟨Z1256,(R (R Z2483 u80 80) u108 108),(R Z3913 u72 72),Z1256⟩,⟨(R u96 Z1634 96),(R Z2802 u120 120),Z4099,(R u96 Z1634 96)⟩,⟨Z1958,(R u121 Z3039 121),Z1958,Z1958⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
