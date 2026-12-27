import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s2742652 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548666662936) (lf 57349) (lf 57349)) (lf 11342766217) (lf 14832738445) (lf 69826438291503)) (node (node (lf 11342520455) (lf 1925315) (lf 11342520455) (lf 11342520455)) (lf 8781505959783715618958) (lf 120960373522580) (lf 2039929)) (node (lf 12147925125) (lf 8254890043) (lf 15101321435) (lf 17248952545)) (node (lf 1319057) (lf 15369543813) (lf 9076870068535266394278) (lf 3342667))) (node (node (node (lf 1597587) (lf 15435874339) (lf 1597587) (lf 1597587)) (lf 1433773) (lf 14027448463) (lf 9372026984762366017710)) (node (node (lf 9731956871) (lf 138552827412566) (lf 9731956871) (lf 9731956871)) (lf 132503030849681) (lf 1108007568553853078) (lf 68727732019261)) (node (lf 14429642899) (lf 8389107757) (lf 53332690051153) (lf 3244301)) (node (lf 29140078370853) (lf 8486466157489704943750) (lf 132506789388457) (lf 3195235))) (node (node (node (lf 13221601413) (lf 123156577386536) (lf 13221601413) (lf 13221601413)) (lf 7315234853) (lf 15101206735) (lf 141303419347153)) (node (node (lf 7674566190327676371080) (lf 139653278580836) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12550840499) (lf 14698569883) (lf 69827243663423)) (node (lf 1270064576834265106) (lf 17114325167) (lf 9445746397716005126304) (lf 3195179)) (node (lf 125906229502117) (lf 876621) (lf 1941613) (lf 3219847))) (node (node (node (lf 11208351879) (lf 15772057652) (lf 11208351879) (lf 11208351879)) (lf 4228259887) (lf 1728595) (lf 2023651)) (node (node (lf 12013756563) (lf 138554572243056) (lf 12013756563) (lf 12013756563)) (lf 4161159190) (lf 139103322218701) (lf 141304359002337)) (node (lf 12819112091) (lf 581699) (lf 1062977070778040484) (lf 3350935)) (node (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 132507057627309) (lf 138548129792016)))) (node (node (node (node (lf 155655) (lf 12080021539) (lf 155655) (lf 155655)) (lf 15637815465) (lf 5436465223) (lf 110621361574202983892762670)) (node (node (lf 10268844169) (lf 16644595832) (lf 10268844169) (lf 10268844169)) (lf 62125695688721) (lf 52232641470487) (lf 8523849851)) (node (lf 47830433718291) (lf 12685107355) (lf 140202833862863) (lf 3195139)) (node (lf 15100813465) (lf 12027664488512300269574) (lf 9076870067985174806694) (lf 3293521))) (node (node (node (lf 2483101701) (lf 1925283) (lf 2483101701) (lf 2483101701)) (lf 1433763) (lf 16040845519) (lf 1974385)) (node (node (lf 113811198713999) (lf 15033262176) (lf 113811198713999) (lf 113811198713999)) (lf 16174686381) (lf 6241869907) (lf 68727664771132)) (node (lf 13745439023113) (lf 12685058221) (lf 53332622934096) (lf 3277079)) (node (lf 55528894308389) (lf 15638077639) (lf 16175145129) (lf 3195245))) (node (node (node (lf 7231862348606289805445) (lf 15771959336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686309) (lf 123709085573265) (lf 8892402629997261095088)) (node (node (lf 7674638256168252833928) (lf 136354877866086) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 33538661720085) (lf 68725987057755) (lf 69827176546366)) (node (lf 4093911067) (lf 1564861) (lf 6913040483) (lf 3326251)) (node (lf 8412490009117514285188) (lf 745539) (lf 68727060930637) (lf 92368640737296))) (node (node (node (lf 13356032135) (lf 139650057355316) (lf 13356032135) (lf 13356032135)) (lf 7449468967) (lf 1761491) (lf 2056403)) (node (node (lf 1677893651) (lf 139654889193596) (lf 1677893651) (lf 1677893651)) (lf 1482905) (lf 53332690034775) (lf 17249067257)) (node (lf 999903581619568790) (lf 1630403) (lf 1892455) (lf 3293509)) (node (lf 1035923583082487970) (lf 7315529805) (lf 139104127393965) (lf 92369177608216)))) (node (node (node (node (lf 1106053) (lf 1335363) (lf 1106053) (lf 1106053)) (lf 483373) (lf 7449731143) (lf 140203907735759)) (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (lf 11215841098488869093392) (lf 47834259308566) (lf 8523833403)) (node (lf 5838659603) (lf 9224227824150620029082) (lf 14967070935) (lf 3293443)) (node (lf 319523) (lf 13893165191) (lf 136905372803303) (lf 3293523))) (node (node (node (lf 4630683653) (lf 16912449571) (lf 4630683653) (lf 4630683653)) (lf 1925307) (lf 1712209) (lf 62129722499121)) (node (node (lf 927837190414786694) (lf 138553498501216) (lf 927837190414786694) (lf 927837190414786694)) (lf 16174686353) (lf 6376087579) (lf 139104127525053)) (node (lf 17593863946260) (lf 1135011022429913260) (lf 53332622835744) (lf 3227941)) (node (lf 55528894275589) (lf 127557309087940) (lf 893035) (lf 3162479))) (node (node (node (lf 4764803079) (lf 139649252048936) (lf 4764803079) (lf 4764803079)) (lf 11611185293) (lf 14027432081) (lf 1007715)) (node (node (lf 5570207763) (lf 16108052592) (lf 5570207763) (lf 5570207763)) (lf 32988905898004) (lf 6510321741) (lf 9445881521099734106334)) (node (lf 4093812749) (lf 1548465) (lf 1876069) (lf 3260721)) (node (lf 3154452519) (lf 1679555) (lf 110016382146554406048989228) (lf 117657408552976))) (node (node (node (lf 22541666164743) (lf 15033983072) (lf 22541666164743) (lf 22541666164743)) (lf 11879702695) (lf 14430134419) (lf 1728691)) (node (lf 3556974613) (lf 1384601) (lf 69825498701903) (lf 141304224751857)) (node (lf 1318945) (lf 1459208065340948484) (lf 60480052543526) (lf 3227975)) (node (lf 22542605918217) (lf 3984911095072614285324) (lf 9298226494919463764140) (lf 117657945423896)))) (node (node (node (node (lf 1204359) (lf 15033172003) (lf 1204359) (lf 1204359)) (lf 876591) (lf 4058707078566841466894) (lf 140203773452463)) (node (node (lf 94567664820356) (lf 14362173526) (lf 94567664820356) (lf 94567664820356)) (lf 97318524493969) (lf 1108007568553951430) (lf 16980598971)) (node (lf 118207768879251) (lf 8389107771) (lf 17114587351) (lf 3211529)) (node (lf 1368227) (lf 127008023109831) (lf 136904835915945) (lf 3277151))) (node (node (node (lf 11074084997) (lf 98967321215016) (lf 11074084997) (lf 11074084997)) (lf 4094042157) (lf 53331750395921) (lf 62129655382064)) (node (node (lf 1771031555610981269512) (lf 15772450916) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 3959857203) (lf 16846135515) (lf 1139548160517701820)) (node (lf 10268893333) (lf 1432213954964701230) (lf 141302345474257) (lf 3227943)) (node (lf 99517145063557) (lf 127557309087880) (lf 1941739) (lf 3309935))) (node (node (node (lf 9597689991) (lf 123157382692916) (lf 9597689991) (lf 9597689991)) (lf 15906218125) (lf 15101206673) (lf 811059)) (node (node (lf 12013707411) (lf 16913358972) (lf 12013707411) (lf 12013707411)) (lf 4228276263) (lf 139103322218715) (lf 9445881518900173848766)) (node (lf 414348759649124364) (lf 2105505) (lf 55531914428452) (lf 3244351)) (node (lf 56627600613383) (lf 1794255) (lf 132507057823949) (lf 9664552976))) (node (node (node (lf 9739988966106397196292) (lf 15436636262) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11745419407) (lf 14832672917) (lf 16712130775)) (node (lf 10268876947) (lf 136351522816152) (lf 12913288357932669026382) (lf 17249050849)) (node (lf 53328528744465) (lf 1613957) (lf 128108608413863) (lf 3195211)) (node (lf 22542538801160) (lf 14832738501) (lf 62129856897071) (lf 10201423896))))) (node (node (node (node (node (lf 155653) (lf 139648178307096) (lf 155653) (lf 155653)) (lf 11879653541) (lf 15906480269) (lf 110621361578709332567834702)) (node (node (lf 9731907717) (lf 16107044931) (lf 9731907717) (lf 9731907717)) (lf 1450033) (lf 14765555860) (lf 17249018089)) (node (lf 810731505810817156) (lf 4228341811) (lf 123710025162959) (lf 9482770506747171700960)) (node (lf 15100813457) (lf 1630279) (lf 8781695141208057757862) (lf 3178833))) (node (node (node (lf 873787397950718084) (lf 15436374118) (lf 873787397950718084) (lf 873787397950718084)) (lf 1417379) (lf 14966972615) (lf 8855513644349823500462)) (node (node (lf 113809185431687) (lf 139652339056726) (lf 113809185431687) (lf 113809185431687)) (lf 11879686313) (lf 9076798001593970114710) (lf 68726792364093)) (node (lf 14429642887) (lf 12685107381) (lf 53332690051105) (lf 3162383)) (node (lf 24741763391493) (lf 14027382981) (lf 16712016101) (lf 3309923))) (node (node (node (lf 11074183301) (lf 125355600674856) (lf 11074183301) (lf 11074183301)) (lf 7315365933) (lf 16174948559) (lf 132507057660081)) (node (node (lf 7674638247921714299016) (lf 15435915366) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12148170899) (lf 16846119067) (lf 69827243532351)) (node (lf 14698111123) (lf 2089151) (lf 1153045214564843680) (lf 3244331)) (node (lf 125905692565637) (lf 647235) (lf 68727060930661) (lf 83572547584016))) (node (node (node (lf 13355835527) (lf 131953475846196) (lf 13355835527) (lf 13355835527)) (lf 7449485359) (lf 6107619411) (lf 2023635)) (node (node (lf 14161240211) (lf 139654083887216) (lf 14161240211) (lf 14161240211)) (lf 3355754518) (lf 16980353229) (lf 17249067261)) (node (lf 14966595735) (lf 680003) (lf 1044961022799544484) (lf 3178821)) (node (lf 127005338443943) (lf 1679437) (lf 139104127590605) (lf 139647641436176)))) (node (node (node (node (lf 286727) (lf 12080930868) (lf 286727) (lf 286727)) (lf 8560081976655523119240) (lf 6376005711) (lf 140203907735783)) (node (node (lf 11342585993) (lf 16912449603) (lf 11342585993) (lf 11342585993)) (lf 26941055115281) (lf 52232641372183) (lf 8389615707)) (node (lf 1677910023) (lf 12819325083) (lf 15101321423) (lf 3227907)) (node (lf 15100813457) (lf 12027736546106338197510) (lf 132506789404901) (lf 3342673))) (node (node (node (lf 4630585349) (lf 16107044899) (lf 4630585349) (lf 4630585349)) (lf 1532079) (lf 14966972559) (lf 62129856946257)) (node (node (lf 11745222791) (lf 15772418144) (lf 11745222791) (lf 11745222791)) (lf 11879653521) (lf 8255152219) (lf 68726725247036)) (node (lf 18143619768329) (lf 16980091061) (lf 436900847076114464) (lf 3244315)) (node (lf 55528088969221) (lf 14027382921) (lf 16712016041) (lf 3244397))) (node (node (node (lf 1105927) (lf 131952670539816) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 132505178595473) (lf 9445818464107209818288)) (node (node (lf 1204243) (lf 138553901154406) (lf 1204243) (lf 1204243)) (lf 32988906012708) (lf 6510321755) (lf 69827176415294)) (node (lf 4093911061) (lf 1564849) (lf 106993846205060452603936802) (lf 3178801)) (node (lf 8412526037914533249156) (lf 876635) (lf 68727060930605) (lf 98965710602256))) (node (node (node (lf 7305658333200028598407) (lf 14362001475) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228243471) (lf 1794259) (lf 2056371)) (node (lf 29138736029715) (lf 2039989) (lf 69825498701915) (lf 141304358904033)) (node (lf 999903581619568782) (lf 1728707) (lf 56631493189671) (lf 3342661)) (node (lf 1035920284480454790) (lf 6241755205) (lf 9298240007368016167084) (lf 98966247473176)))) (node (node (node (node (lf 1204357) (lf 1597603) (lf 1204357) (lf 1204357)) (lf 876589) (lf 5302181903) (lf 140203907735727)) (node (node (lf 3020038157) (lf 123159664394326) (lf 3020038157) (lf 3020038157)) (lf 11216124826914795126824) (lf 51682885550102) (lf 8255135803)) (node (lf 5838659591) (lf 1548349) (lf 17114587355) (lf 3326211)) (node (lf 417827) (lf 15503909063) (lf 16175145191) (lf 3342675))) (node (node (node (lf 4630814725) (lf 16912769148) (lf 4630814725) (lf 4630814725)) (lf 1053944579064430754) (lf 62128917192783) (lf 62129789829200)) (node (node (lf 1187857) (lf 139653010145376) (lf 1187857) (lf 1187857)) (lf 8855234388183685070992) (lf 4501428942933745877018) (lf 1153060609606910172)) (node (lf 13745371906056) (lf 1564735) (lf 53332488618016) (lf 3309861)) (node (lf 88253503491431971867082756) (lf 114362498449544) (lf 909419) (lf 3211631))) (node (node (node (lf 2617434119) (lf 12080144436) (lf 2617434119) (lf 2617434119)) (lf 15906218149) (lf 132506252353741) (lf 1007699)) (node (node (lf 3025491222364862709779) (lf 16643981419) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12148170901) (lf 8389402717) (lf 9445881521099734106302)) (node (lf 6241296397) (lf 1548449) (lf 59930162274341) (lf 3309873)) (node (lf 56628003282983) (lf 1794253) (lf 110016824881924623630434348) (lf 123154966773776))) (node (node (node (lf 22541129293829) (lf 15301640259) (lf 22541129293829) (lf 22541129293829)) (lf 11879702671) (lf 14698569875) (lf 1126035161941164210)) (node (lf 29138736029701) (lf 2039977) (lf 69825364451415) (lf 17249050873)) (node (lf 2214797329) (lf 1679557) (lf 495452590436827174) (lf 3293511)) (node (lf 26940786663433) (lf 14027432133) (lf 1957999) (lf 123155503644696)))) (node (node (node (node (lf 1335431) (lf 15033720928) (lf 1335431) (lf 1335431)) (lf 483363) (lf 14027448519) (lf 131407143362735)) (node (node (lf 112161729912964) (lf 15772336214) (lf 112161729912964) (lf 112161729912964)) (lf 132503030849705) (lf 999917328870719638) (lf 17114816731)) (node (lf 10268893319) (lf 4094074925) (lf 17114587343) (lf 3293449)) (node (lf 1466531) (lf 118211393151111) (lf 15638257833) (lf 3293535))) (node (node (node (lf 13221568645) (lf 11274838056) (lf 13221568645) (lf 13221568645)) (lf 3288702989) (lf 62128917192721) (lf 132507192107217)) (node (node (lf 2951623176328392572936) (lf 131956697071716) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 3557187603) (lf 14832853147) (lf 1153060608667254972)) (node (lf 10805780629) (lf 1564859) (lf 1153045214564942032) (lf 3260711)) (node (lf 125906229469349) (lf 127557309071496) (lf 1958123) (lf 3342703))) (node (node (node (lf 10134560903) (lf 125356405981236) (lf 10134560903) (lf 10134560903)) (lf 8707709976289488437388) (lf 16174948497) (lf 679987)) (node (node (lf 14161191059) (lf 17046683755) (lf 14161191059) (lf 14161191059)) (lf 4228276247) (lf 16980353243) (lf 9408965512754617893054)) (node (lf 414364153214615572) (lf 1153025970829394080) (lf 59380406452260) (lf 3277119)) (node (lf 3154436103) (lf 1925327) (lf 132507057823917) (lf 15771762704))) (node (node (node (lf 9740061023700435124228) (lf 876611) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040452263) (lf 14765670596) (lf 17114783975)) (node (lf 12147925139) (lf 1531963) (lf 12913288357382577635406) (lf 141303956250849)) (node (lf 10805780625) (lf 15369543813) (lf 131407143526599) (lf 3244363)) (node (lf 26391030841352) (lf 15906480325) (lf 69826572574799) (lf 15771828248))))) (node (node (node (node (node (lf 286725) (lf 11274616867) (lf 286725) (lf 286725)) (lf 97318121808009) (lf 8707854109071898083468) (lf 110620845065368920025317422)) (node (node (lf 10268778629) (lf 16107724912) (lf 10268778629) (lf 10268778629)) (lf 26941189333009) (lf 1761367) (lf 140754200477928)) (node (lf 1237015) (lf 8254906427) (lf 140202833862871) (lf 3162371)) (node (lf 1843361) (lf 56630687948871) (lf 9076843046387410583718) (lf 3211601))) (node (node (node (lf 1089541) (lf 1925155) (lf 1089541) (lf 1089541)) (lf 1532077) (lf 16040714439) (lf 9372026984762365821102)) (node (node (lf 11745239183) (lf 125359358771296) (lf 11745239183) (lf 11745239183)) (lf 132503030833321) (lf 1794139) (lf 68727664902236)) (node (lf 963853893275631750) (lf 16980091067) (lf 53332689952801) (lf 3211535)) (node (lf 55528357437477) (lf 15637995717) (lf 15638241449) (lf 3342691))) (node (node (node (lf 13221666949) (lf 126455112319016) (lf 13221666949) (lf 13221666949)) (lf 7315234829) (lf 14027448465) (lf 9445818464107210014928)) (node (node (lf 7674638256168252850316) (lf 15772467302) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 837768498751226002) (lf 9224371956933029675162) (lf 69826438225983)) (node (lf 119859250946194) (lf 17114325179) (lf 1153045214430625952) (lf 3260715)) (node (lf 125906229436549) (lf 745551) (lf 62129722662989) (lf 9663963152))) (node (node (node (lf 11208417415) (lf 136351522422836) (lf 11208417415) (lf 11208417415)) (lf 4228243495) (lf 5839151123) (lf 2023603)) (node (node (lf 7748434236364146507923) (lf 138555109113976) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4161060886) (lf 1135030266232520908) (lf 141304358969585)) (node (lf 855771900466610318) (lf 811075) (lf 1062975421309026468) (lf 3195205)) (node (lf 127005338427527) (lf 5436448837) (lf 139104127590573) (lf 10200834072)))) (node (node (node (node (lf 548871) (lf 548899) (lf 548871) (lf 548871)) (lf 385069) (lf 7449747535) (lf 132507192058063)) (node (node (lf 11342651529) (lf 16913031292) (lf 11342651529) (lf 11342651529)) (lf 62125695672361) (lf 51682885648454) (lf 8389615675)) (node (lf 47830433718279) (lf 12550824091) (lf 17114603743) (lf 3252619)) (node (lf 1335331) (lf 14430101703) (lf 136904835916005) (lf 3162451))) (node (node (node (lf 2483134469) (lf 16107462768) (lf 2483134469) (lf 2483134469)) (lf 1925295) (lf 16040714383) (lf 62129856946225)) (node (node (lf 13892706439) (lf 131956428636256) (lf 13892706439) (lf 13892706439)) (lf 16174686377) (lf 6376087635) (lf 141304224768221)) (node (lf 18143619751945) (lf 16980091053) (lf 53332622934048) (lf 3277083)) (node (lf 29140078338053) (lf 15637995657) (lf 9150666052579048063144) (lf 3309933))) (node (node (node (lf 1543577607) (lf 136350717116456) (lf 1543577607) (lf 1543577607)) (lf 15906250925) (lf 15101206733) (lf 9445818464106941382832)) (node (node (lf 1543675923) (lf 139653412798566) (lf 1543675923) (lf 1543675923)) (lf 32988906012692) (lf 8389369947) (lf 69826371108926)) (node (lf 6241394709) (lf 1564833) (lf 15504023779) (lf 3211569)) (node (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 68726792429645) (lf 9664225296))) (node (node (node (lf 1122313) (lf 14362894422) (lf 1122313) (lf 1122313)) (lf 7449600047) (lf 1728659) (lf 1859795)) (node (lf 3556941843) (lf 16711590057) (lf 53332690001999) (lf 17249067249)) (node (lf 999903581619536014) (lf 1859779) (lf 61029808136231) (lf 3162439)) (node (lf 1384489) (lf 7315497029) (lf 8855504637150434525356) (lf 10201096216)))) (node (node (node (node (lf 1335429) (lf 14362001443) (lf 1335429) (lf 1335429)) (lf 385059) (lf 7449862223) (lf 132507191861423)) (node (node (lf 5167521805) (lf 125358687682646) (lf 5167521805) (lf 5167521805)) (lf 11216124826914795126800) (lf 423386199232135190) (lf 17114833147)) (node (lf 10256777027746147745798) (lf 4094124085) (lf 140202699579599) (lf 3350935)) (node (lf 811043) (lf 14430036103) (lf 132506789404841) (lf 3162463))) (node (node (node (lf 9463472261) (lf 17046683683) (lf 9463472261) (lf 9463472261)) (lf 1417261) (lf 53331750412305) (lf 62129789829168)) (node (node (lf 44531361882121) (lf 126459138850916) (lf 44531361882121) (lf 44531361882121)) (lf 1466419) (lf 14967087323) (lf 1153060609606910140)) (node (lf 17593863946248) (lf 8523341883) (lf 141302345490653) (lf 3326245)) (node (lf 88255274378863047984037892) (lf 1044949476048404616) (lf 876643) (lf 3244399))) (node (node (node (lf 4764917767) (lf 13087703092) (lf 4764917767) (lf 4764917767)) (lf 12684992653) (lf 123709085556881) (lf 1007667)) (node (node (lf 10134659219) (lf 16644923512) (lf 10134659219) (lf 10134659219)) (lf 12148056213) (lf 8389369933) (lf 9445881521099733975230)) (node (lf 6241624085) (lf 2105533) (lf 59380406698052) (lf 3326257)) (node (lf 2751782919) (lf 1925325) (lf 110016824868412175078228012) (lf 125353990062096))) (node (node (node (lf 22541666164741) (lf 15302418532) (lf 22541666164741) (lf 22541666164741)) (lf 16040468655) (lf 14832787605) (lf 17114800375)) (node (lf 3556941829) (lf 2039961) (lf 69825364418639) (lf 141304224686305)) (node (lf 6509830169) (lf 15369609413) (lf 56631426072614) (lf 3342663)) (node (lf 26940786647049) (lf 14832771277) (lf 69826572574823) (lf 125354526933016)))) (node (node (node (node (lf 1597575) (lf 15301640227) (lf 1597575) (lf 1597575)) (lf 876603) (lf 14966989007) (lf 140203773255855)) (node (node (lf 1216014781417381894) (lf 131955757547606) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 11879702673) (lf 1108007568553951382) (lf 17114816699)) (node (lf 14429659287) (lf 68723570810925) (lf 9371954918371161194702) (lf 3178765)) (node (lf 1859747) (lf 127007486173319) (lf 136905372803301) (lf 3318163))) (node (node (node (lf 10000375941) (lf 13087604776) (lf 10000375941) (lf 10000375941)) (lf 7315267629) (lf 12396644407632502292496) (lf 141303419363537)) (node (node (lf 2951695242168969052168) (lf 136354743648356) (lf 2951695242168969052168) (lf 2951695242168969052168)) (lf 483379) (lf 16846151899) (lf 2089087)) (node (lf 720660063086346376) (lf 17114325179) (lf 1013431976714698912) (lf 3309863)) (node (lf 125905424130181) (lf 630851) (lf 1925347) (lf 3252619))) (node (node (node (lf 11208302727) (lf 126455917625396) (lf 11208302727) (lf 11208302727)) (lf 1433647) (lf 132506252353681) (lf 67076786634802)) (node (node (lf 10403111059) (lf 17047576702) (lf 10403111059) (lf 10403111059)) (lf 4228177943) (lf 15101305037) (lf 141304359002361)) (node (lf 414364153214615564) (lf 1597507) (lf 130307497435301) (lf 3309887)) (node (lf 6912598055) (lf 1794243) (lf 139104396091597) (lf 131951059927056))) (node (node (node (lf 9731907719) (lf 1925187) (lf 9731907719) (lf 9731907719)) (lf 16040583343) (lf 14765670548) (lf 17114783959)) (node (lf 10268876933) (lf 4228358203) (lf 123710025195735) (lf 17249018097)) (node (lf 1319065) (lf 15369609413) (lf 127008828350631) (lf 3260747)) (node (lf 26391030824968) (lf 13758931085) (lf 69826572574767) (lf 131951596797976))))) (node (node (node (node (node (lf 548869) (lf 11275624488) (lf 548869) (lf 548869)) (lf 11342749833) (lf 1695823) (lf 110621361578709332567638062)) (node (node (lf 11342520453) (lf 16643981379) (lf 11342520453) (lf 11342520453)) (lf 62125695688745) (lf 52232641470535) (lf 2056315)) (node (lf 1677910035) (lf 12819341499) (lf 15101321431) (lf 3187075)) (node (lf 10805780625) (lf 56630687883271) (lf 9076870068535266164902) (lf 3244369))) (node (node (node (lf 1409359877) (lf 1335403) (lf 1409359877) (lf 1409359877)) (lf 1925293) (lf 13893165199) (lf 9372022478413690945710)) (node (node (lf 13892722831) (lf 126458870415456) (lf 13892722831) (lf 13892722831)) (lf 11879686289) (lf 6376104027) (lf 68727664902204)) (node (lf 1253401) (lf 139100906021045) (lf 53332555735073) (lf 3211543)) (node (lf 29139809902597) (lf 13356277897) (lf 16712081641) (lf 3178861))) (node (node (node (lf 13221798021) (lf 11275165736) (lf 13221798021) (lf 13221798021)) (lf 3984766962290204639244) (lf 132506252353743) (lf 9445818464107210014896)) (node (node (lf 7674638256168252850312) (lf 131956831289446) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1482805) (lf 1810525) (lf 69827176546398)) (node (lf 2214813717) (lf 17114325167) (lf 1859683) (lf 3309867)) (node (lf 6641602578041397330052) (lf 876623) (lf 62129722662957) (lf 10939924496))) (node (node (node (lf 13355901063) (lf 138550545711156) (lf 13355901063) (lf 13355901063)) (lf 3154436111) (lf 12470404365078690807826) (lf 2056419)) (node (node (lf 1220629) (lf 139654620758136) (lf 1220629) (lf 1220629)) (lf 1482921) (lf 1826911) (lf 141304358969569)) (node (lf 999887088542466190) (lf 1614019) (lf 1062977070777794724) (lf 3227973)) (node (lf 783718705347707014) (lf 6241787981) (lf 130307497500845) (lf 10939990040)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597475) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 368675) (lf 6375989319) (lf 132507192058031)) (node (node (lf 6198790635083801870468) (lf 17046683715) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62125695639569) (lf 51682885648406) (lf 8523833435)) (node (lf 5838675991) (lf 16845856923) (lf 140202699612375) (lf 3260675)) (node (lf 303139) (lf 15503843527) (lf 15638257893) (lf 3277139))) (node (node (node (lf 2483200005) (lf 16644333688) (lf 2483200005) (lf 2483200005)) (lf 1532067) (lf 8781650092566125265038) (lf 62129856716849)) (node (node (lf 13892968591) (lf 136354475212896) (lf 13892968591) (lf 13892968591)) (lf 132503030800529) (lf 8255168603) (lf 141304224653533)) (node (lf 144128933447761928) (lf 139100905971885) (lf 436900847076114464) (lf 3178789)) (node (lf 55528894341157) (lf 14027366537) (lf 1925227) (lf 3342701))) (node (node (node (lf 2617319431) (lf 138549740404776) (lf 2617319431) (lf 2617319431)) (lf 12684992677) (lf 16174948557) (lf 9445818463007429755056)) (node (node (lf 3422724115) (lf 16107044971) (lf 3422724115) (lf 3422724115)) (lf 29140413874196) (lf 68725987057741) (lf 141304358985967)) (node (lf 6241624097) (lf 2105535) (lf 8634112179769926238370) (lf 3244337)) (node (lf 1368103) (lf 1695949) (lf 68726792429613) (lf 13087408144))) (node (node (node (lf 22541129293831) (lf 15033172035) (lf 22541129293831) (lf 22541129293831)) (lf 4058562945784431820814) (lf 14698602707) (lf 1859763)) (node (lf 1677893637) (lf 16711590041) (lf 69825498701911) (lf 17249067233)) (node (lf 999903581216882830) (lf 1613893) (lf 60480052543558) (lf 3211591)) (node (lf 26940786663461) (lf 7315628109) (lf 9298240007368015970476) (lf 13087473688)))) (node (node (node (node (lf 1597573) (lf 14362632278) (lf 1597573) (lf 1597573)) (lf 483375) (lf 7449731087) (lf 140203773452495)) (node (node (lf 9887797121270329483268) (lf 126458199326806) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702697) (lf 122609976631495) (lf 16980599003)) (node (lf 10268893331) (lf 68723570860085) (lf 14967038159) (lf 3178761)) (node (lf 1351843) (lf 15503777927) (lf 16712016103) (lf 3211615))) (node (node (node (lf 10000343173) (lf 17046986878) (lf 10000343173) (lf 10000343173)) (lf 3288703013) (lf 62128917192781) (lf 62129789599792)) (node (node (lf 44533509398541) (lf 15301697636) (lf 44533509398541) (lf 44533509398541)) (lf 434227) (lf 14832853203) (lf 1153060609606779068)) (node (lf 17593863929864) (lf 8523341871) (lf 123710025212065) (lf 3211559)) (node (lf 88255274414894044026257412) (lf 127556637982856) (lf 1007723) (lf 3285391))) (node (node (node (lf 4765048839) (lf 117659824472116) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 16175079633) (lf 811091)) (node (node (lf 10403094675) (lf 16912449643) (lf 10403094675) (lf 10403094675)) (lf 846776247694688404) (lf 15101305051) (lf 9445881521099197104318)) (node (lf 270233571573268492) (lf 2105521) (lf 59380406698020) (lf 3211583)) (node (lf 6912548903) (lf 1695939) (lf 139104396091621) (lf 126453501706256))) (node (node (node (lf 22541666230281) (lf 15435874371) (lf 22541666230281) (lf 22541666230281)) (lf 12819226791) (lf 14161584277) (lf 16712130791)) (node (lf 99516071190675) (lf 16711491737) (lf 12913153249393756520526) (lf 17249050865)) (node (lf 6509830161) (lf 1876165) (lf 60480052314150) (lf 3162443)) (node (lf 26391030841380) (lf 15906513101) (lf 62129856897103) (lf 126454038577176)))) (node (node (node (node (lf 1335443) (lf 15302156388) (lf 1335443) (lf 1335443)) (lf 10994736881380318609442) (lf 16040730831) (lf 9372026984762366017742)) (node (node (lf 1216014783430647814) (lf 136353804124246) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16174686383) (lf 1108003719927611542) (lf 2072701)) (node (lf 118207768879239) (lf 8389107765) (lf 1843297) (lf 3195149)) (node (lf 1351717) (lf 127008023044231) (lf 16175145189) (lf 3162467))) (node (node (node (lf 11074117765) (lf 117659019165736) (lf 11074117765) (lf 11074117765)) (lf 4094009381) (lf 12396716465226540220432) (lf 132507057856689)) (node (node (lf 6493974569610265067656) (lf 138553766936676) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 417811) (lf 14967070875) (lf 69827243663455)) (node (lf 1269787) (lf 1564847) (lf 1153045214564941984) (lf 3162411)) (node (lf 99517413499013) (lf 745549) (lf 2056427) (lf 3187075))) (node (node (node (lf 13355786375) (lf 12080472116) (lf 13355786375) (lf 13355786375)) (lf 3288719399) (lf 8855446076609906966672) (lf 2056439)) (node (node (lf 12013723795) (lf 136355548954736) (lf 12013723795) (lf 12013723795)) (lf 4161159206) (lf 16980386013) (lf 141304359002353)) (node (lf 414364153214566412) (lf 565315) (lf 1062977070778040516) (lf 3326271)) (node (lf 6912532487) (lf 1925339) (lf 139104396091565) (lf 136349106503696))) (node (node (node (lf 10268778631) (lf 1597547) (lf 10268778631) (lf 10268778631)) (lf 16040452239) (lf 14094467220) (lf 16577781975)) (node (lf 12147957909) (lf 4094124083) (lf 140202833862875) (lf 17249018081)) (node (lf 15100813465) (lf 13758931077) (lf 9076870068535266394310) (lf 3293515)) (node (lf 128104984289447) (lf 15906611405) (lf 69826438291535) (lf 136349643374616))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23ae1c284ed0919 0x8ca476c6890d95 0x1b2a477c33d0682 0x1bbc2a248f18ca6) (w 0x19f428a849891e7 0x15d432c82e291eb 0x23e60e882de91ef 0x1d0c0da821f066e)) (q (w 0x1c2c383870d0e5e 0x1b2247dc00f0e0a 0x28c06148fd8bea 0xb82051c3e10136) (w 0x240636588ff8caa 0x240e285850107c1 0x11f2482c65b091d 0xb82483c6b30cd2))) (q (q (w 0x1a543594909856e 0x243633e849c9217 0x46c011490f823a 0x198c2504911822e) (w 0x140c1c6849b8936 0x24561bc847e9227 0x246633489178202 0x1cea48dc0f10599)) (q (w 0x1b8c485473b8f6e 0x242a48ec8031002 0x175c42d491f8dba 0x22c2490c86310ce) (w 0x22c2491c6f30dfe 0xcfc1194925830a 0x15242b7433b8676 0x1a5437186b6924f)))) (q (q (q (w 0x24ae07f847c9253 0x23a2496c185115d 0xa02497c6e90de6 0x1f043bc49318c26) (w 0xbd4178884c9267 0x24de34a86b6926b 0x14fa49cc32b1251 0x614286893b8dde)) (q (w 0x24fe36e8684927b 0x5ba4a0c3430da9 0x1b8c47349438686 0x157a4a2c92f11ca) (w 0x16942af49478bae 0x252e1c985849293 0x1ffa4a6c393093d 0x253e49a87e905e6))) (q (q (w 0x1b1a4a8c5070939 0x255624689538ca6 0x255e17482e70fd1 0x1ad24acc37308f5) (w 0xe54250495b8d2a 0x126a250c67d0a32 0x1b8449b495d872a 0x1c9e393811492bf)) (q (w 0x99e135826705bd 0x1512135c3730905 0xadc167496188ae 0x131c2e086b892c7) (w 0x19d433c88a292cb 0x25a6273852e92cf 0x20e24b5c5d70d75 0x25be174896d85e2))))) (q (q (q (q (w 0x218a4b8c0ff10d1 0x1e743bf497381fe 0x25d610f83cd0e8e 0xcb42dd86130465) (w 0x3ec0114977864a 0x104c20b895492f3 0x25561ca8022882f 0x1ada4bdc32b0d6d)) (q (w 0x5640ab84c70626 0x87c38a874882af 0x25f6234847c8e93 0x15624bfc34302d9) (w 0x1a6411949818cb2 0x243e28c890e9307 0x222641788890045 0x21624c2c395093d))) (q (q (w 0xda44aa49878312 0x26262e086ba92ab 0x13124c5c68f0d95 0x1d1c10f498d8d2e) (w 0x5fc28685428e8f 0x26462fa86cc931f 0x189a4c9c4bb0a7d 0xfec3224995884a)) (q (w 0x12d41fc83e0932f 0x26662a185450846 0x25fe0c2850d12fd 0x47440b886d1221) (w 0x79c11582c49223 0x266e0cc82f305d6 0x134c4cec31f0d51 0x26860d482d0933f)))) (q (q (q (w 0xb324bcc10112f1 0x12e433949a3856e 0x14be0bb852e934b 0x269e218806d0775) (w 0x11fa4d4c4c70d51 0x11a424e49ab8702 0x26be34486a8935b 0x14724d8c1a90595)) (q (w 0x5b40b28423097e 0x26d61bb85629367 0x26de0cf81a90fea 0xb2a4dcc0e705a1) (w 0x1fac15b89b7063e 0x20024dbc681129e 0x1aa24dbc9b70de6 0x26dc34249bb8caa))) (q (q (w 0x26f619982de936f 0x15e433b82eb136d 0x13bc246457d8afa 0xf3449987b2936f) (w 0x26da4e0c605137f 0xadc16f49c388c2 0x271e34a86d0938b 0x1d0c4e4c7bd0e15)) (q (w 0x94c2f749cb801e 0x8ca4e6c55f0ac6 0x6a40fb49cf865e 0xc9e19389ce93a3) (w 0xf3400789c90ef5 0x273e0a2816e9393 0x18e24e9c3811399 0xadc16549d58b86)))))) (q (q (q (q (q (w 0x2766328855693af 0x157a4edc3130d4d 0x6a42ac49dd8bc6 0x1c4e38a871293bf) (w 0x49238ac62b0d8d 0xc4c1ad412581ba 0x278e08782e493c3 0x2796326824d0c89)) (q (w 0x279e33b85790d09 0x27a632289e50be1 0x124a34ec69d0465 0xadc17149eb821e) (w 0x27ae27789ea93db 0x4da4f7c5cb0d4d 0x10ec29849f181e2 0x1c34385800e93e7))) (q (q (w 0x9dc138835a8e17 0x1c3603b813484ef 0x4c24fac7490f75 0xfb435249f7820a) (w 0x78e0f1823293f3 0x216c2e186fd10c5 0x272e4e5821e93f7 0xb7a3a1c743043d)) (q (w 0x19442aa49fd8cb2 0x1dee3bd83cc93ff 0x19ca191c3230465 0x384162499b9336) (w 0x280615a82d681c3 0x1b2a501c5e50ac1 0x1c140074a058caa 0x5d429647058e0e)))) (q (q (q (w 0x281e08784908e0f 0x1a72504c1050925 0x139c296469d8b7e 0x283603b87d09417) (w 0x4c2507c10b0269 0x284e0828a1181ce 0xb9250ac6950da5 0x6043e84a178666)) (q (w 0x286e07981369433 0x287607384c708f9 0x279a50fc10f05c5 0x196c17149e78de6) (w 0x288e0878a218922 0x2282512c3810ac5 0x1a244cf4a2793d6 0x279c1c98a271453))) (q (q (w 0xb324f3c3830afa 0xffc23d4a279376 0x28b618f82cc9457 0x28c615b8a2f81e2) (w 0x24be4f3892f0afa 0x14ca4f3c4ef0a51 0x3c40984a33898e 0x28de0738480946b)) (q (w 0x28e641f84ef10a1 0x4960b5812502d9 0x73c4978a2310ad 0x1a14175857d0706) (w 0x15f62bc86770726 0x15f2497c6550599 0x35c0b3457d85ea 0x28f62e186a49477))))) (q (q (q (q (w 0x28fe2e5831d0d4d 0x1e5a520c1050921 0x13ec499c3cd1266 0x9e613c80b09487) (w 0x512522c6530919 0x291e0b6816b022e 0x1b1a191c3290645 0x1dc3e943298bfa)) (q (w 0x292e33b86849493 0x158c526c3fb0ac1 0x29461b78482949f 0x11fa529c0390775) (w 0x19642ab4a5588d2 0x191a52cc2cf14af 0x215a52dc64d07ee 0x195c2b74a5d8932))) (q (q (w 0x31a530c49114bf 0x17d43634a63814a 0x16342a6858494cb 0x18641194a678cee) (w 0x29ae281849894d3 0x29b623784fd0931 0x512537c471093d 0x23641914a7188d6)) (q (w 0x143436a4a738656 0x29de2a4857094eb 0x1e143b2c7c10ec9 0x29ee212862494f3) (w 0x29f62ff860112e9 0x25e253fc6570ae9 0x75c2bb497986d2 0x29da541c5f51503)))) (q (q (q (w 0x17d42b84a858bea 0x2a262268544950f 0x169c4684a8b89c2 0x2a3e2e086b4951b) (w 0x240a548c6890d8d 0x150a481c85510c2 0x140c2a14a938a0e 0x170c3534a95888e)) (q (w 0x2a662638482952f 0x2a6e0e783830b09 0x1aea53fca7f0921 0x175c35a4a9d89be) (w 0x2a8635a88d8953f 0x11fa551c05f0b09 0x17d45484aa581fe 0x2aa633f8588954f))) (q (q (w 0x3a555c4691549 0x19ec2c047138e26 0x2abe27e849a955b 0x1612558c6890d49) (w 0xa3c3f14ab38cfe 0x2840634ab591c6 0x2ae62f986d2956f 0x243255dc5f50c6d)) (q (w 0x17d431a4abd8a0a 0x2b062a48574957f 0x2b0e2e086870d71 0x2b163e1828f0ff9) (w 0x1b4a563c0a7085d 0xa3c3eb4ac98d3a 0x164c1dc4acb918e 0xa3c3ea4acd88ae))))))) (q (q (q (q (q (q (w 0x137c23e4acf9176 0xcb4192823295a3 0x2b5634486c895a7 0x1a7256bc3830765) (w 0x2b6636c86d50c26 0x1a1c17083330da9 0x199c2b24adb8caa 0xd1436a4add8d66)) (q (w 0x1b6256fc69d0466 0x72236bc6d70cbe 0x9e236cc03f04a2 0x65c36c427980c2) (w 0x7ae0cc81ea8db3 0xb120f4c19903d1 0x16ec31342c58336 0x187e2dd861e8c4f))) (q (q (w 0x188a1d0c3690741 0x16ec31046238b76 0x153e1b6854e8c43 0x18920f3c19903cd) (w 0x16e42f646258b76 0x17be2dc85ee8bdb 0x17c22f5c5b90bd5 0x65c0e445f18b72)) (q (w 0x71e0cb81c68393 0x7320e5c1970395 0x16ec4ca41cd832e 0x2b8633c8684932b) (w 0x29ea070c30d01c1 0x16c42ea430d8b76 0x174e2d885d28bab 0x7822e8c5b10ba1)))) (q (q (q (w 0xd8c23341e18322 0xe261b0838888cf 0x6ca1c5c3610715 0x16cc30341b3831e) (w 0xdc61af83708c0f 0x180a304c5b30c11 0x16cc30246038b66 0x152e2da854a8c0b)) (q (w 0x6da0dac18f0369 0x48c25041b7831e 0x26661b389988943 0x29f220bc4f5082d) (w 0x740514a7b8b66 0x23ee0c788fa8147 0x3a388c711001d 0x1c3c00747098e12))) (q (q (w 0x1c3e39f821e801f 0x87a39fc741043d 0x1ddc1e6421f8e8a 0x1d163bc83cc8e83) (w 0xf323bbc77d0799 0x1e041e647798efe 0x1df63c88466879b 0x119a3bfc78f08cd)) (q (w 0x1e3423347818f26 0x1e363d2854a88cf 0x152a3c7c7a10a95 0x1e7c2a547918f46) (w 0x1c8e3df87228a97 0x1e523b6c7bf0ed9 0x1efc3d847938f7e 0x1c3e3df870e8f2b))))) (q (q (q (q (w 0x119a3a0c7bf0e81 0x1efc2a544678f7e 0x1c7e3e0871e8a97 0x1c223cfc7c10f51) (w 0x1f0439f47098f82 0x1d163e087448e7f 0x1cc23c7c7c10f1d 0x1ef439c47318f7a)) (q (w 0x1d9e3de87668e73 0x1d423b8c7bd0ee1 0x1edc00747518f6e 0x87e3db821e801f) (w 0x1c6a3bbc7b70eed 0x1e743b4471b8f3a 0x1dce3ce87728ed3 0x1e6a3c4c79d0f11))) (q (q (w 0x1e74388479b8f3a 0x1de63ce87788e23 0x1d7a3bec79d0ef9 0x1d8439a475f8ec2) (w 0x1d563b087548e6b 0x8a3b0c8810045 0xdac01143d787ae 0xd9e1b3802286d7)) (q (w 0x8a3cec80f0045 0xd7401147a190fe 0xda61b4802286bb 0x8a1b6c36d0045) (w 0xf7401143d187a2 0x1e8e41e802287bb 0x8a3d2c8750045 0x224401147a9911a)))) (q (q (q (w 0x1ede44280228f63 0x8a3dec86d0045 0x1fbc01147bf90f2 0x1fbe43880228f83) (w 0x8a407c8550045 0x841f040238f9e 0x1f3e40983e08043 0xf8200bc01707c1)) (q (w 0x20a43e7401d803a 0x1d86414876087c3 0x3822a7c19d0a9d 0x6343ce40e18336) (w 0x1e7641387a0831b 0xdb21aec81106b9 0x6543c6436d833a 0x1e460ca87908f1b))) (q (q (w 0x1e3a2a5c1950a95 0x201c3d1478f832a 0x1e8e40f87a48f43 0x1ec23d2c8330f51) (w 0x20b43db47a9906e 0x1ede40b87bc8f63 0x1f023dec8230f7d 0x206c3f747bf8fce)) (q (w 0x1f3e405880e8f83 0x28a011c7c70045 0x6a452c40a38022 0x1aac2e085648f8f) (w 0x120c23f84c70cda 0x203e0d4855a8fdf 0x204e0d489810595 0x120c236837906d5)))))) (q (q (q (q (q (w 0x272a41ec4df08fa 0xb340d382bb0572 0xddc1dd485585a2 0x2222436c4570b3e) (w 0x235400b801d0042 0x21d652b82ca90e3 0x21e627f85090039 0x17b443fc2570d6d)) (q (w 0x120c1fd86691103 0x221626f890708fa 0x223607c80fd0f41 0x16c411e83ed12e9) (w 0x2172448c5570ab2 0x1aca46ac8630bea 0x1dc0fe48819102 0xdbc2404907851e))) (q (q (w 0x2a5c32a89b09303 0x2966082849e94af 0x1d040d5876306e1 0x1a9253ec5570aaa) (w 0x14ca571c5570ca2 0x9344c14ae5886e 0x272a4c1c6bb0d6e 0x1b52573c1d303b2)) (q (w 0xa741194ae98d2a 0x1b40644aeb854e 0x7b40cf86d903fa 0x2bbe083870a95db) (w 0x15242fa81d70ae1 0x2bce1c9858895e3 0xcd40fb81a50e8d 0x262a57ac33705ba)))) (q (q (q (w 0x10dc1e6498b89d6 0x17141e64af78866 0x2bdc298863909e2 0x1c4c3888af51316) (w 0x4c403a8071020e 0x1a3c2594af9826e 0x262c3898af695f7 0x2bfe34786c695fb)) (q (w 0x127a580c5c50c65 0x13ac57f4b038cd2 0xf3257fc62f15ee 0x13c427586c51602) (w 0xcd43a48aff0a62 0x1b243488748960b 0x2c1e4c5862f15ee 0x1c2c584c0ef026d))) (q (q (w 0x2c360eb8a769617 0x259629989650c71 0x2c3e09a82dd03f5 0x1b42588c1071391) (w 0x18d429685f309ce 0x256c35b85c1098e 0x14c2589c67d0d2a 0x18d258ac6370d8a)) (q (w 0x7da58bc5b10b66 0x39258cc191031e 0x2c762388b1b8242 0x2bd258fc1810fa9) (w 0x1d403881070e22 0x272257acb0f0262 0x1752590c1ab0b8a 0x1c4a591c7790f5a))))) (q (q (q (q (w 0x1c43894b258216 0x41c1704b2780ea 0x7443a48713057a 0x7ec0d581a503aa) (w 0xafc1704b2983fa 0x2ca2596c1071657 0x1d0a593cb2d164e 0x10541e64b2983a2)) (q (w 0x2cc60b889f6965f 0x2ba2599c4eb0a59 0x2ba259ac67d0a32 0x131c4c44b378cfa) (w 0x256a59cc5330c72 0x21cc44785550b82 0x17b259dc35f06ca 0x2cfe35a8b3d87fe))) (q (q (w 0xb825a0c50f10e1 0x1a6435b4b438cb6 0x2d1e05380c4968b 0x2cda5a4c0a102d9) (w 0x1b8c28c8b4b8686 0x2cce2658b32969b 0x3a43898b4f95ee 0x2be6038807515f2)) (q (w 0xb0c24e812306cd 0x9240e44b518cca 0x139c5a882d715da 0x11fc26383790a5a) (w 0x2bb623481ed08fa 0xecc1fe82a70135 0x2841ca80c1018e 0x2bb407d81010f52)))) (q (q (q (w 0x1dc03687e3106e 0xff404d4b518862 0x3041d9823507fb 0x2841ca81f711f6) (w 0x1e8c08382dd05b6 0x39c07d81010262 0x2be440f87d515da 0x1b42188b51066a)) (q (w 0x2c3c03b807100ea 0xe5407d836696a7 0x126423e847b1232 0x20dc32f86ad09ce) (w 0x2c544b28b390a62 0x1f8a356c46916a6 0x1f525a9c83715da 0x2bdc593881f15da))) (q (q (w 0x10ec2188b531316 0x1d457e8b5096a7 0x39c09881370216 0x1c4a57ecb2d16a6) (w 0x7dc0fe81d500ea 0xf345938b230482 0x14c426584d1082a 0x2bf431c86370a66)) (q (w 0x1ab634f86ad165a 0x60458f8af90fc5 0x2c7a57ecb0f0876 0x10ec4c58af7164e) (w 0x2d440c087e296a3 0x2ce257ec43b15fa 0x1ab63568afd06b2 0x15542ab81ab06e1)))))))) (q (q (q (q (q (q (q (w 0x2ce61c9849895fb 0x5d458b8b190d59 0x1ab43718b128d5b 0x3a40ac46ad82ea) (w 0x41c07481309627 0x2d4e0eb857496a3 0x29640984b558a92 0x39c33f839316af)) (q (w 0x1f342b78aed10ee 0x11a4218843b0c56 0x2d661b083651022 0x17d424c839310ed) (w 0x14c431b865f09ce 0x58c5ac496592ca 0x19fc1c98499093e 0x2594315856f10ee))) (q (q (w 0x58e1b0836508d2 0x58c59d86e3111d 0xd7c1b288730aaa 0x3ec080835c82c7) (w 0x2d66082898492cb 0x58e0ba81630d59 0x2be41e68b0f164d 0x2c6421984371666)) (q (w 0x1ab644a886b162e 0x10542538b270799 0x18e431b8b1507de 0x2c5c58c85330a62) (w 0x21ac0ba88a30d5a 0xd0c36b46ad912a 0x14b42f984e715f3 0x1adc2e084c70c6a)))) (q (q (q (w 0x1ab4371869512b6 0xe441d946ad82ea 0x58e0b186ac962b 0x127c27381051201) (w 0x1ab633f83930932 0x23d2480c3ff0d6d 0x136c4384b27871a 0x1a544ad86b707fe)) (q (w 0x2d76271895896b7 0x2d7e28b851110e1 0x15ba5b0c0e90e21 0x2d962a48b638bea) (w 0x1b1a0b1c32b02c5 0xb7a561c6331586 0x41424e4b678caa 0x2dae0ea82e296d3))) (q (q (w 0x237400b801d0f51 0x2dbe3718ae896db 0x233428c88cd0cfa 0x2dc61c1839316aa) (w 0xd6a5b9c07d156d 0x16cc3194b758686 0x155c40e4b778b62 0x2bba5bcc18f032a)) (q (w 0xc143a44aef8216 0x18bc57f8b070d8e 0x7545854b7b8a62 0x1d2415e82df03e6) (w 0x2c2e26883cd0ef6 0xa341438b05165a 0x14c42788533094e 0x4041ca836696fb))))) (q (q (q (q (w 0x11f424c847b01f6 0x131c2348b7d103e 0x2df629884e70a66 0xdbc09b81f50ab5) (w 0x22d423e847b01ce 0x1ae42e086330bea 0x2dfe234865f0cfe 0x6440c98b6905c5)) (q (w 0x2ddc5be4b6988d2 0x131c2738b7f16d2 0x1d225b4c5330a62 0x2bfe57f8b07066a) (w 0x6ac3b58b250269 0x224457e8b5103ea 0x8741e585b5116e 0x10dc3188b7915fe))) (q (q (w 0xa341438b690866 0xe4c52c81349123 0x156443b81f50cfe 0xd7c1b2887316ca) (w 0x2246234889106c2 0x4c41b3810512b9 0x11ec07380fb0202 0x139c494883708fa)) (q (w 0x11a42998531098e 0xe4c1a188cc94b3 0x2c1e234849916e2 0xe4c3114b69961a) (w 0x2ba41a08499164e 0x2da446086e3138e 0x39c5ab4b6988d2 0x2c34466847d0726)))) (q (q (q (w 0x14b426389291182 0x2d5e2348b6909ce 0x19fc4608b0d1199 0x18bc5abcb570cfa) (w 0x2246314889114b2 0x139c23e8a130939 0x11a42998531098e 0x2c14585853294b3)) (q (w 0x2ccc2788b5115fe 0x2054146828716f6 0x2dd257fc89910d6 0x225457f88a30dc6) (w 0x5d40b182831122 0x2bfc4488a1895ff 0xcac0b1828f02ea 0x2246091895c82c7))) (q (q (w 0x2d4409a80ef1649 0x170c2aa4a19826e 0xd94439888b15ff 0x1a2454b4b0586be) (w 0xc043a48af69617 0x1aac35285330d16 0x2da63458af6964b 0xbf419c821f0eb5)) (q (w 0x19443458a7c843f 0xe4c49388ca94fb 0x2bc44654b718706 0x2dee33e867f11d2) (w 0x4c25bec0e708f9 0x139c082852d143a 0x18bc5b88499093e 0x22fc0ba8b7b14b2)))))) (q (q (q (q (q (w 0xccc1ad4b7f88d2 0x2e0e2db86a49703 0x5d42698b25964a 0xa1c58285c316f2) (w 0x290a5c2cb7f051a 0x2e1e4d786a90d16 0x290c3a382fd0d91 0x18c42994b898ef2)) (q (w 0x2e2e0ba84d3164a 0xa345bf8b85103a 0x2dfe0b18b05050e 0x155a4c2c1231309) (w 0x4d42a4857503e2 0x2dc408288cb0c56 0x126424e83830726 0x2d643d24b7196f6))) (q (q (w 0x39c07d81010262 0x139c29684c708fa 0x2dec0ba8a5916e2 0xdc25acc469117e) (w 0x2dc60fe855b00ea 0x29f45bdc4d30d49 0x170c31c8433086e 0xaf432e4a7d962e)) (q (w 0x2e3628b849a970b 0x2e3e0918395003a 0x13ac3d184a11181 0x2bb45c480fb0202) (w 0x6045c383130d42 0x10c4296881f1632 0x1a343544b918a66 0x2e425cac3191727)))) (q (q (q (w 0x1f5421b8433162e 0x14cc31585cb0876 0x6dc38887329723 0x7dc0fd807500e2) (w 0x2e5e58c8b5103a2 0x2c640ba8b911649 0x19f436d4b2594fa 0x1a2446088ef1723)) (q (w 0x18d435285f30d0e 0x22e440f82350b96 0x2e645cb8b249733 0x29f40ba852d09ce) (w 0x58c5828b7f16b2 0x58c5ac84d3058e 0xa1c1468b8a964b 0x22544508a7d102a))) (q (q (w 0x58e0b18b05164a 0x11fa53ec3430db5 0x12d42724b2581ce 0x17e40e9857096b3) (w 0x484091888896ff 0x98413186c89717 0x98413186cc972f 0x2e6e371895a9733)) (q (w 0xa525cec5f30c95 0x2cda5cfc2130432 0x2e865cd85df11de 0x7e25d1c0e7026d) (w 0x2e96038813500a6 0xa542e9879f0e99 0x174a5d3c23d07d2 0xfa45d4c7410f4e))))) (q (q (q (q (w 0x7e25d5c5b1047a 0x16c45d44bad80ea 0x2ebe19d835a9753 0x2e5a5d8c23d1751) (w 0x2d9e130825f16ce 0x1b1a5d9c6ed16e9 0x2ed632885490c0a 0x2ede14a870f0e95)) (q (w 0x1e0a5dcc0310ab5 0x220c5ddc43f0e82 0xcd416f4bbd919e 0x8dc0f78bb7177f) (w 0xf942aa855b0cb2 0x2f0e4678bbd1783 0x1d943a2836515f9 0xb7a5e2c43f0f0a))) (q (q (w 0x15542ad865903de 0x1e2c3aa8b9e978f 0x2f1c1f2843f178a 0x2f0c37b835b0666) (w 0xa0c5b38ba716f2 0x2f065e08bc4973f 0x2d9c3e287d9174e 0x1f661958b9f0302)) (q (w 0x1f6259cc67f1671 0x174a3ecc40b09d6 0xcac5ab4b9f847a 0x233433f8b0696af) (w 0x15243018b571766 0x1e7c3ca8b9f15fa 0x10fc3c287830eca 0xa52583c2830656)))) (q (q (q (w 0x1e6411b82610ea2 0xfa427d855b178e 0x139c58383bf07ca 0x1bdc5a547518816) (w 0x1d440c087dd0fc6 0x2efa3a8c7d909ce 0x156438781ef057a 0x20341af83650f4e)) (q (w 0x1e662d88ba90ba6 0xc41b887130ed5 0x6ac4e447d986be 0x15542ad85b506ca) (w 0x42c3cc8b790fb2 0x28623ccc4eb019a 0x2e6c3d7888f106a 0x272619585c10ba6))) (q (q (w 0x87c52184b102b9 0x15545e385b506ca 0x1e644e48b790fb2 0x4dc09a80cd0216) (w 0x2dc14582850872 0x14b4205875100ee 0x1b7c4e340b78a66 0x272608289ac8ea3)) (q (w 0x2c1e09a81f305c5 0x13ea5a5c031026d 0x2da5abc7090f2e 0x280205bc17502c6) (w 0x155a500c65d033e 0x1e6409a4bbf8b6a 0x1dc1458439026e 0x2d9c275840b1782))))))) (q (q (q (q (q (q (w 0x2eac41888d70f33 0x2f06445840b09d6 0x232c0f986590ae9 0xe0c1c98135160e) (w 0x11a44d68499020a 0x2dc5e088e90cfa 0x5d4299852d09ce 0x1d541e640b782c6)) (q (w 0x8e42d885cd052a 0x13ac27886a5172e 0xb925e0c689135e 0x19725e1c26104be) (w 0x21ec1b28bb705fe 0x2e5c11c8363101a 0x2f0634489af1782 0x2e0a5e3c26105bd))) (q (q (w 0x152432e4b838b62 0x25d45c482bd0c0a 0x7e25c4c7790f72 0x2e225e4c191031e) (w 0x15625c4c7770efe 0x2e241b183651402 0x3340858bc90fb2 0x1dc09b813501ce)) (q (w 0xc4c11c85cd1782 0x26bc27586a5172e 0x102c5c181630d12 0x8e43554a018a66) (w 0x173421f4b898b9e 0x1d4c34687890d4a 0x2e245c18295176e 0x2c4a5e0c5330816)))) (q (q (q (w 0x1e1438f8709012e 0x1c7e03a8071087e 0x42c3858787087d 0x4d40fc81070356) (w 0x2e0c52184b10e3e 0x6045d94b138816 0x1f3444783231797 0x2c4c408887d1106)) (q (w 0x1704305864a9627 0x15cc2aa86ed10ee 0xd7c1b28883111e 0x2c4c299457386c2) (w 0xf944ff86a49627 0x97c5894bcd8b9a 0x2e241418bc104ba 0x2c4e0ba8533179a))) (q (q (w 0xa541b887690ea5 0x63c0ca82150ab2 0x2f345c48b13000a 0x10fa002c1750a66) (w 0x19fc4d64a7994f2 0x26b25e0c8cd1627 0x2f065e08bcf8cfa 0x19741b184ad1485)) (q (w 0x1aa417f8bc10a92 0x4142738b830d1a 0x3bc085870a9783 0x1d0c3cd84fb0792) (w 0x3345c18bc10e8e 0xa1409b81351792 0x28045e6800500ee 0x58c0ba85330816))))) (q (q (q (q (w 0x1638380b71712 0x2c1a05bc0550ae9 0x1d3415e87090216 0x155a3cdc295176e) (w 0xcac5d04bc18a92 0x103c20a856e9743 0x2d2e03a8b4a97a3 0x4dc09a80cd0e25)) (q (w 0x2da5e9c1f50356 0xc42ac40b780a6 0x19645d3855697ab 0x4d45838bc303ea) (w 0x2f661f2837097af 0x23a25edc3e9173d 0x6045d74bdd8a32 0x2ebe41b88dd0fc6))) (q (q (w 0x2f7e10a8ba716f1 0x23342c983931565 0x182c3264ab391c6 0x2f8e2a4855497c3) (w 0x2eb25dcc1ab1771 0x1e9c3d7870517a6 0x2eb6195895a8f4f 0x2f961e283bf087d)) (q (w 0x2f9e1f583ef0ab5 0x2fa63bd80e90e15 0x2fae44586f71105 0x1c223b2c76517b1) (w 0x1d340858bed820e 0x7d40d58295026a 0x2c1a5f7c18f046e 0x19642da8b4b1622)))) (q (q (q (w 0x2ec45bc85570ab6 0x2ea588cba517ce 0x1c24392809f02a6 0x4d409b810b020e) (w 0x63c0fa81ab17de 0x148425384f11622 0x103430240bb8a46 0x2d2c38586c70f6a)) (q (w 0x156c5d281070ca2 0x2fbc5eb8bc10aae 0x54e5b38ba717be 0x1eec5ed8bb515f9) (w 0x7bc5e987a70ed6 0xb744c54afd87ce 0x41c57e81f91622 0x10d409a8bc90216))) (q (q (w 0x54e298815300ee 0x2fac5b380bb02ea 0xcea21ac00502c6 0x2d9c05d4afd8bbe) (w 0xb5c33586b68177 0x54a5a5c32b1623 0x140b180bb1732 0xcac4c440bb82ea)) (q (w 0xd9444581538aaa 0x131c21a80bb06be 0x16cc36340bb800a 0x1a4436544358b6e) (w 0x235c49c88da9733 0x1b8c37b88e2974f 0x238437688e89763 0x13441e64bb59762)))))) (q (q (q (q (q (w 0x41c08587130996 0x182c36b4bd3826a 0x23a44658bdd17af 0x17cc5864bdb91c2) (w 0x2f741a18bdb0dae 0x4dc0738b4b11d2 0x2ed4263819f03ea 0x2fbe073897c97bf)) (q (w 0x1f642ac4bf18262 0x2c1c0988659057e 0x156a5f9cbe7174a 0x1c2c3d58b9f0fb2) (w 0x2fcc0838be7174a 0x1eae09b80ef026e 0x98419c82110f35 0x2e7c2ab865905be))) (q (q (w 0x7cc00787a70eb6 0x41c3d5807500ee 0x2f7c5d28be717e6 0x2ec2638ba702ea) (w 0x20d2108c163000a 0x223a3adc8311272 0x1d6c108888b1272 0x2ee05d8005098e)) (q (w 0xed2108c3930afd 0x1704359475b88b6 0x1e9e20686c68f37 0x2efa3d5c4f10a62) (w 0x8e43534b9f8b62 0x27fc3534ba58b9e 0x2efe0238366974f 0x2e962e789d91749)))) (q (q (q (w 0x1600284d30175 0x11f41ca80fb0f45 0x2ee234849f122e 0x1c2c5efc0751431) (w 0x1eac085877b079a 0x132c2688bf116a2 0x24a435b88c10d0e 0x207445b832b0dee)) (q (w 0xb5a5f9c4c710e6 0x1c45074bf581ce 0x5d45f988be941f 0x58c00288bb09a6) (w 0x2fde01781f897e7 0x21cc40e8bdf0e25 0xb7a5efc107141e 0x15d42bb86590d8a))) (q (q (w 0x230445a81d70712 0x1dd44d6867d0cfe 0x139c507810517be 0x2f940a04bdf8816) (w 0x8e4395878702ba 0x1dc5db870b0476 0x4d415e82bf00ea 0x14cc5ef8bc3160e)) (q (w 0x207445b8a0f0a5a 0x743d1423b90e6 0x8ea583c0170042 0x140b18bf302ea) (w 0x6ac03a81fc800b 0x2fce08087a48477 0x29ce195883314e5 0x116c1588181156d))))) (q (q (q (q (w 0x2ade47087e117e6 0x10fc21187ab16d9 0x1a5c52c849f135a 0x2966234865f0d0e) (w 0x15543bd86510f55 0x2ec437b85c1119e 0x1e1c52c86b70d72 0x24a4234847b06e6)) (q (w 0x4c408280fb156e 0x2ada52cc97d01ce 0x25f407d8a590656 0x1c2c382876306e2) (w 0x222c5f5815294b3 0x29620a9c35f06ca 0x54c507806d00ee 0x54c5f7813682a7))) (q (q (w 0x134c26584d116a2 0x140b18b190476 0x2efa0a9c175098e 0x139c24d4a59832e) (w 0x156a5d8c105156f 0xc845944bbf833e 0x10fc03b8b8703f6 0x283c5a8870b0f0e)) (q (w 0x2e54299852d0816 0x2fce37686d49653 0x2ade0828383156d 0x238a04fc09f0171) (w 0x29e205cc7e30562 0x13ea53ccbd907ca 0x2fe64d786a90d16 0x13ea5fdc1d103ed)))) (q (q (q (w 0x2c6459483370792 0x2e0c299852d0816 0x2e0c58c8b950e7e 0x14cc2058bf90642) (w 0x11a435643c98a5a 0x180c599874110ee 0x7c456083c904de 0x2e54190873f17f6)) (q (w 0x1e5404e838917f2 0x1e0c391876d0f26 0x1c403b843f0f0a 0x14b4205823b1632) (w 0x2762998bcd1706 0x220c33e834317e5 0x1aa45c3888f0d0e 0xf265c184e7135e))) (q (q (w 0x27a27dc1d10e7d 0x1c943c2843f03a2 0x2e541e4815109f6 0x7f40fd8053034a) (w 0x2c6404e8135026e 0x2f345c1852d0816 0x2e742b9409d8a66 0x156415886ed03e2)) (q (w 0x1d141b287cd111e 0x2f145de87850b82 0x10c403b8a79087e 0x2acc59b8bda813f) (w 0xccc2a38549039e 0x33c170865d05c6 0x12b42578131176a 0x1c243a28bed09d6))))))))) (q (q (q (q (q (q (q (q (w 0x102c21f878509ce 0x41c57a8b56819f 0x7c417182df0252 0xfa42aa855b0cb2) (w 0x1c458c80cf077e 0x8ec205807714f2 0x16c42da8554819f 0x102c03b8a79019e)) (q (w 0x1e7c2e940cf8476 0x156421f81a50f0a 0x33c1b283bd0aaa 0x102c11d807714f2) (w 0x54634886c8819f 0x41416b86651359 0x67c09b80e7026a 0x19fc46543c983fa))) (q (q (w 0xf2419589ad03ae 0x33c09a81fb020a 0x14cc296809d09ce 0x2760a9800502c6) (w 0x1392067c14102b9 0x256a0a9c47f07f2 0xf26197815d8bbe 0x2ea04ec1750139)) (q (w 0x24da05dcbf1020a 0x841b444fb8dbe 0x180e33e80ba8ae7 0x193c24c83a508fd) (w 0x1a943ea85c10562 0x4d456d80e700ee 0x10c43768bdf0262 0x11a429684e70a66)))) (q (q (q (w 0x2e8445f46ad8cfa 0x131c29684e70d5a 0x22e440f86ed0c06 0x14cc5ef852c8c07) (w 0x1742356cbf109a6 0xfa4391c7790f5a 0x26bc35284eb0486 0x1ab426385330a5a)) (q (w 0x21cc45b86890f56 0x180e45d86031182 0x2ea356c7bb0c09 0x22ec37b86b70cbe) (w 0x2c7c57640bb8656 0x4d407380770faa 0x10c440f8bdf0262 0x2ec26385330a5a))) (q (q (w 0x2ee30188bf0656 0x2ea301c7710ef5 0x58c002809d02ea 0xd6c57e864e800b) (w 0x2ee5868896813b 0x1b7c4e385f30c16 0x1e0e36f83c88e4b 0x131c49c84d31141)) (q (w 0x27c258871e8f27 0x2f34205807500ee 0x1d0c1428be4813f 0x283c50c870b0f16) (w 0x4dc06680ef1486 0x20545ca809f026a 0x102c35e889910d6 0x2e242998bcd0a5a))))) (q (q (q (q (w 0x2ca204fc8950f26 0x2f3444c886b102a 0x27c3c9823b0a66 0x17cc05d409f912a) (w 0x2ee39286d70cf6 0x8400b801d0f6d 0x12d428d84b19136 0xf2447780ba8e3f)) (q (w 0x1c7c44d88170dda 0xcac49c8b9b07fe 0x225444e809f1142 0x283c5a8870a813f) (w 0x28045e6877b0476 0x134c296853309d6 0x21ac40a86890f56 0x58c04f88a31132))) (q (q (w 0x2f4a05dc005112a 0x2d2a38fc1371772 0x30c36c809b007a 0x1dc3e884430152) (w 0x1eac14f871f00da 0x1a6434b84b10466 0x17042ee85df0d0e 0x7b426386bb0d6e)) (q (w 0x21ac40a88171136 0x1bdc19588951132 0x20545d587988e3f 0x14cc205889910d6) (w 0x228438f852d09d6 0x27c4518895113a 0x15e456088968e4b 0x193421781cf0706)))) (q (q (q (w 0xcec30a80af0502 0x1a6434b84b10466 0x1aec35b85dd0bbe 0x15e637b88171136) (w 0xcec2c9860d13c9 0x6042a4835b112e 0x10e41f287d10aaa 0x2d44385877b07d2)) (q (w 0x15e427184db0962 0x21ac40a88171136 0x227437b832b1132 0x10c4296840b09ce) (w 0x15e6507823b0a66 0x1dc21c8a190799 0x22742bc82b10fa2 0x102c44c886b102a))) (q (q (w 0x13ac39285330a5a 0x2ec450871f0a5a 0x58c44e809f1146 0x160ba8005112a) (w 0x27e5c58b5f0935 0x2ee37688ef15b1 0xaa414f88ef1591 0x19a423d41638dda)) (q (w 0x1c7e2a485588af3 0x1a92392c4e310e1 0x6041ad479387d2 0x2723cfc2b10f33) (w 0x1bdc158845b0302 0x2c342088574813b 0x296a49bc1d70a92 0x182c0b185930c16)))))) (q (q (q (q (q (w 0x11a459c49e58dda 0x164c1c983b89403 0x110c22788709433 0x2ace1ec84e494f3) (w 0x2962564c6990d69 0x134c2964ad9803a 0x13c4275877895db 0x13c4275877a95eb)) (q (w 0x23740108b6c95fb 0x2ca628c888e963f 0x18d259cc6dd12b5 0x139c2984b578c12) (w 0x2e1e21c853296db 0xa7e154829f0465 0x2ac21e4c3c911dd 0xb6c32e4b89898e))) (q (q (w 0x2e760cf89069717 0x15ce1c683950ae5 0x2344010801d0f61 0x2eae1f285549743) (w 0x1a925e2c469122d 0x145c24c4bd38d16 0x9ec0f34bdb871a 0x153a5efc5850afe)) (q (w 0xec1d8454f8b7a 0x3ec23f4bed8772 0x2fe60eb81f697e3 0x271c5fdc27d0c45) (w 0x240459c4b37966e 0x2ce602d83b29203 0x18d25fec313151d 0x2ffe2ab8a7703de)))) (q (q (q (w 0x1ea2600c47106d5 0x138c4854c038246 0x2940624c058bba 0x30261c18b54980f) (w 0x1b9633a86e50d09 0x2ffa605c47905ad 0x18925ffc5490bea 0x27d43034c0d883e)) (q (w 0x2f4429849f583ba 0x303e02b838897a3 0x2bbc608c1df05c5 0x304e3a387430e22) (w 0x305620684090add 0xd942aa4bd197a2 0xd40624c1786be 0x143c24c4c19818e))) (q (q (w 0x307612081b29837 0x2bb260fc3770391 0x15742404c2182ea 0x31c01a809a8abb) (w 0x26c0644035818a 0x309622085429847 0x100404d4c278a16 0x304063824b007a)) (q (w 0x100621183a0807b 0x1232614c5c30c69 0x137c2414c2b89ce 0x30be2eb86b2985b) (w 0x58e33d860b02c5 0x2542618c3090289 0x1745514951823a 0x30ce2ec864e9547))))) (q (q (q (q (w 0x285261ac5c10aa9 0x10ec31c4c378dc6 0x30ee03f836a9873 0x224261ec43b0a65) (w 0xde460f4c3f89ce 0x17f43488974983f 0x123436686cb0822 0x310e23584809883)) (q (w 0x1602622c5c31561 0x15822bec57f0afa 0x15342af4c478a9a 0x307c2414c498b1a) (w 0x40407d87a09897 0x313e1418634989b 0x19dc2c6854d0af9 0x31462fd86c68afb))) (q (q (w 0x11ea20bc4170831 0x19d4574441988d2 0x315637486d498a7 0x18da62bc37708f5) (w 0x115c3274c598862 0x1324274852c98b7 0x110459c891298bb 0x135c23c84dd003a)) (q (w 0x115c2a14b39872a 0x6440c982de98bf 0xd8c1b08a0698c3 0x223c344888a98c7) (w 0x14fc632c6ef0df2 0x31a637f853e98cf 0x31ae23d804508f9 0x28d2636c1750a65)))) (q (q (q (w 0x318c4354c6f82ea 0x31ce06b835c98e3 0xd941b182b70cb9 0x31de2f9857c98eb) (w 0x1b5a63cc17f0a7d 0x9fc0b64c7b8c26 0x3f46394c7d8dae 0x12ec260847d18e7)) (q (w 0x182c2b7887698ff 0x1a2444786d10be6 0xd8458288830cba 0x320634f836506c6) (w 0x40a641c4570a75 0x11f423d80d7008a 0x2502642c4bb0982 0xb1c64249418cfa))) (q (q (w 0x25044474c7f98fe 0x259423e49418d12 0x31fc42984bb0982 0x175c2aa887298ff) (w 0x32161b2835f0b82 0x1aca643cc1710e5 0x12ec26186f5190a 0x322e2e18c169913)) (q (w 0x1f32646c6890cb9 0xd845204c8f8112 0x15644394a4186c6 0xb0416181449923) (w 0x19ec30586d09927 0xd8c1b089b6992b 0xc061808b84992f 0x14f2487c469121d))))))) (q (q (q (q (q (q (w 0x19fc1084c998862 0x124264ec54d1937 0x1b5a64fc36306c2 0x5c1ae4ca18a12) (w 0x32962238ca38042 0x4f2653c6eb131d 0x32a61ae817d010a 0x277a655c67f093d)) (q (w 0x11fa656c36506be 0x32b44398caf86ee 0x31cc234883b10a6 0x71a658c2f105d2) (w 0xddc3f74cb384a6 0x32a40718cae996b 0x32b42488873020a 0x214c639836306c2))) (q (q (w 0x20ec658886b05d2 0x19fc4a64c7385e2 0xd941b08b52929b 0x319e2828c669953) (w 0x120c1f9841d1945 0x21f40c485450a7e 0x32962298ca49963 0xcac63f8c9305ad)) (q (w 0xd941af85589927 0x2f7a65bc873033e 0x153433f83930b1e 0x318c4358ca910ee) (w 0x324c65b82e71076 0x11fa649cc730fda 0xd740718cb7983e 0x32440e281c10376)))) (q (q (q (w 0x32461b2835f033e 0x21bc1c9845717d9 0x21ac00288770b26 0x2c145038ca91106) (w 0xd841ae82e71076 0xb9c41d4cb986c6 0x253443b4cbb9952 0x3746388cbb197b)) (q (w 0xb5a65cccb901c6 0x32bc33884711862 0x31fc6498c911972 0x1b5a618cc730fda) (w 0x30c46384c918a1a 0x30c64b28c730fda 0x1b5a649c393076d 0x32ee3088cb98a36))) (q (q (w 0x1ad42718c850bd9 0x41465e4cbf8d6e 0x223c0ba813116ca 0x1be43718beb10de) (w 0x21cc1b0869f197e 0x32f6631886b08d2 0x244437817502b1 0xa8c12d86f9098e)) (q (w 0x67c65e86b50d72 0xc4c18f888b12c6 0x197434380f11346 0x32b441d8363056e) (w 0xd7c1b285550b82 0x31cc3f6813f10e6 0x21aa048cc3110a6 0xcb435a425b940e))))) (q (q (q (q (w 0x2cd2151c5e50d2a 0x204437182a311de 0x35c23e4b3590fa 0x11a435b8309028a) (w 0x197265ecc6310d6 0x32fe1b283630d0e 0x1c840f887310369 0x2d43618097138a)) (q (w 0x55c29685330636 0x258c32e8137059a 0x131c26f886f02ea 0xd940038363197a) (w 0x223c2a8813f077a 0x3c4631886b166a 0x21da05ac2b7197e 0x4144a6815796c6))) (q (q (w 0x2fac43781750262 0xd8407880b50df2 0x223c34f846906ca 0x2d6631886b166a) (w 0x24405a8a2f1115 0x31fc6188853056e 0x246a048cc730fda 0x19fc0ab40b5856e)) (q (w 0x318c4358507093a 0x159a0abc36506c2 0x108c24f43bd86ee 0x19e424e4721893a) (w 0x30c62d386e4966b 0x292a629c6dd18a5 0xfe423f4c738b2e 0x54c23e4c7f88fa)))) (q (q (q (w 0x32f6654883a82a7 0x17cc2b74cc190ee 0x329643e8ca49987 0xc3e187830b0da9) (w 0x1a12662c46912a1 0x331e33b85918b22 0x21aa525c58d1495 0x141c4354cc98726)) (q (w 0x333626e84829997 0x1262667c1830a85 0x19c24e4cd188d2 0x19e44c24cd38932) (w 0x17b266ac09108d2 0xe6c24d4cd787f6 0x138400e812319b3 0x19e42348cd299b7))) (q (q (w 0x1a86350855499bb 0x2d8e4418b63111d 0x51266fc41d0039 0x19dc373830f0032) (w 0x1b540b0853e861f 0x19dc18784c30976 0x58628680910dce 0x157c2b185e7038d)) (q (w 0x19cc260801d06fa 0x1fb417b82ef01c2 0x15f430b86cf18c6 0x4443e8b050a9a) (w 0x19dc66a886b0122 0x58636e816110de 0x5842c68c8b10e5 0x1b9444186dd1116)))))) (q (q (q (q (q (w 0x58633b85970d0a 0x223c64b86ff10dd 0x3354435816118e6 0xd8c1b0848c82c3) (w 0x15f6285853a861f 0x114c00e45e7803a 0x14fc2a284bf083a 0x1b9663187ec8d9f)) (q (w 0x2fee3688bfb0da9 0xb8224ac4e70929 0xddc2af4ce1821e 0xabe157864c99c7) (w 0x1fba372c2f70dc9 0xb2c166819f01ce 0x339607382cc8fdf 0x58443b86e51979))) (q (q (w 0x56a0b0ccd510d6 0x1f34269831f02ee 0xba405080e710a6 0xd0c0be816d027a) (w 0x327c246810509ce 0x1fb403f836306c2 0x223c371888b18c6 0x56e048813f192e)) (q (w 0x11f42638c3f0a59 0x145c00e46e588d2 0x33562348b5c997b 0x72673c17913e5) (w 0x21f425f851719aa 0x12843814ce99122 0x1c0e28f862919d2 0xb644a6857510ed)))) (q (q (q (w 0x11a4344865d0246 0x220c5f586ed111e 0xd941b183610e06 0x33a661f88ec8e07) (w 0x128667484a1111d 0x223c47f8c3f0d95 0x1c0c250888b0dc6 0x5840ad886b0122)) (q (w 0x1a245c58ce882c3 0x145c00e8cd51116 0xd8c43e8891097e 0x2ca45e744a186ca) (w 0x128608284a1111e 0x130e34c84c30289 0x21ac04884a102c1 0x12fc65e415b82b6))) (q (q (w 0x21f41ca8cd50936 0xd6409e4161823e 0x31d417488528943 0x223c0b0888b0d12) (w 0x720b0c091121e 0x5b425d84e3015a 0xc7c44583430d6e 0x31d416686870626)) (q (w 0x39c07f8853056e 0x5f408d887d027a 0x139c4db888f00fe 0x1c0e1b18361091a) (w 0x2ca626084bb08f9 0x2440b0870310d5 0x318c002415b82b6 0x318c20c886a82c3))))) (q (q (q (q (w 0xddc0ba852d098e 0x1c0e173883b02c2 0x22425c5c10308fd 0x2ca45c74bcf8a2e) (w 0x21f45c583730206 0x1c0c631886b08d2 0x1c0e00c80110fda 0xe543728a130935)) (q (w 0x1c0c63884e702ea 0xad433946e58fda 0x2440ad86e48e07 0x1b961cb83b682b7) (w 0x12fc0c28a4102d9 0x2b4c0a2833f0156 0x137c37c86b70612 0x56c437887d1022))) (q (q (w 0x290604880190986 0xd8c1b08c2b0a7d 0x14fc1fd8cde9717 0x336a5c7c6b30a8a) (w 0x321a615c5070976 0xe6c2e0801d0bc6 0x48c184849b0d72 0x6428384c3028a)) (q (w 0x220a184c87d1856 0x2af44478c8902ae 0x48c3f683090982 0x56c4378a4110d6) (w 0x1bd436741578122 0xc243708b628613 0xd840bf8cdb0a7e 0xe7c43b836510fa)))) (q (q (q (w 0x31e2184c11f0936 0xc2425d839b8df2 0x290443581570a0e 0x55e0ad886f0122) (w 0x2242184c0e7195d 0x46c09e44c18a0e 0x290615b8a2c8d9f 0x2af607380ff10a6)) (q (w 0x1b3a4c9c4bf1325 0x1b3e03f8189157a 0x14f255ec4c118e1 0x2af43f64b63889a) (w 0x21bc0ab888b0d9e 0x193a048c09102b6 0x17c1b54157855a 0x26d401c83b108da))) (q (q (w 0x115c436837718ae 0x1c042a2415b9022 0x2af600e8ca48d9f 0x3fc615c3770905) (w 0x56c3368c5698e3 0x162c2d08cc082b7 0x1b3a0adc15b18f3 0x11c40724c8782fe)) (q (w 0x322608c80f70586 0xd84503817f0fd9 0x115c3678ca586c6 0x1c3c17d8232997b) (w 0x192439782a50536 0x9042f982690366 0x15542b785750b82 0x32a441d85a90ab2)))))))) (q (q (q (q (q (q (q (w 0x32f44358a1910ee 0x203443e881106c2 0xd941af800710f6 0x11f265ec457058e) (w 0x336e1ae896508da 0x21cc65e803b0102 0x11a44a64cdf82b6 0x281c082886b19d3)) (q (w 0x321c43b87ed026a 0x1b466f883b1952 0x21cc1b18361197a 0x115c367817102b6) (w 0x1fb45038cc882b7 0x21dc2c9817f0762 0xd8c1b0883b1952 0x21c66d4c8788ae))) (q (q (w 0x321c2d483bb0102 0x56e22b86cf02b6 0x328a367ca0110ed 0x175c5644c87803a) (w 0x111c43e8abc9593 0x2a546434abd87ea 0x150c273848d10d6 0x1c0426b84dd157a)) (q (w 0xd8c43e8361030a 0x21f4643415b82b6 0x2af62858542952b 0x321e2c785a51981) (w 0xddc54a84411629 0x1fc63884d709ba 0x32f612c85ee9947 0xdac0e280490aca)))) (q (q (q (w 0x137c552866d08da 0x31c426e837701fe 0x33260ad8ca31022 0x3dc66dc46d195d) (w 0x328c664808506ba 0x11a459c847a81ef 0x21f41b0896504b6 0x321c4e6425b86c6)) (q (w 0x32bc61684dd0cda 0x1fb41bb825b0906 0x3de0ad887d01ee 0x5fc59cc50b0a79) (w 0x7463184410fda 0x137c616883d06e6 0x11ac4358c8b1116 0x220c43e881108d2))) (q (q (w 0x322c4454ca390e6 0x21cc4418ca315a2 0x332627e898c9947 0x28044478b6510ed) (w 0x332400e8503164e 0x318c645886b1116 0x96c1b9847908ee 0x328c07f89650fda)) (q (w 0x21cc048887d06c2 0x3de0ad888301ee 0x13120adc6f912f5 0x1b5a12dc4ff0d36) (w 0x96a23bc41d083e 0x11ac568425b88d6 0xb3423b80e7152a 0x95c1fb831311de))))) (q (q (q (q (w 0x21f4408890b12be 0x2e2c633886a9947 0xb3407887ed0312 0xadc651888b063e) (w 0x6245c78cb09717 0x120c56887ed08d6 0xc4c16680e701e2 0x223c344888b0d6e)) (q (w 0x1a1c15b887d1716 0x32946654b8b98ea 0x31945c585450a76 0x2e2e07b885318ea) (w 0x1bac4418cb51609 0x1fb40bf84410a86 0x39c078819f0a12 0x1a2416682cb111e))) (q (q (w 0x13744458a95063e 0x31d45c584df09ae 0x3de07b8853056e 0x2e2e1b283631919) (w 0x268c1898cbf0d71 0x19a43594b8f856e 0xfcc1fb847b18cb 0x319e0c4854287e7)) (q (w 0x333a646c17f0a89 0x95c2f74ca38a1a 0xfce1fa83f2994b 0x192a658c4711299) (w 0x170441d85f3055a 0xd842aa8ca90ade 0x193a664c36506be 0x31e42eb8ac9053e)))) (q (q (q (w 0x280443b8cc910e6 0x14cc296843109ce 0x21f440884c702ea 0x3dc4378c6310d6) (w 0x1aec61a88729993 0xd941af8cc912d6 0x332e20f86469993 0xc4c19580b510a5)) (q (w 0x18a44458beb1992 0x1a1c27389409993 0x134c0ba86a90a5a 0x3dc4378c6310d6) (w 0x54a667ccc91283 0xd0c36a8cdf8d36 0x139c234869f19d7 0x19f40ba84d30a5a))) (q (q (w 0x21bc631886b111e 0x250a676ccc901ee 0x4c408284a300c6 0x139c67680e712ca) (w 0xc7c0ba852d10a6 0x11a40488ccf09a6 0x318c435888f0cfa 0x250e66480f710de)) (q (w 0x5d407b8aed10dd 0x333e07b886f09ce 0x33b607b817510dd 0x20ec65b81c102c1) (w 0x250418982d705ce 0xad4631886b08d2 0x214c1b283630cba 0x33244a1868918ea)))))) (q (q (q (q (q (w 0x20ea0b0c0f710de 0x19141568c79000a 0x17cc21885c10c96 0x134c56a85330d4a) (w 0x584073813105b6 0x31d432e885319da 0xd941b189430d12 0x332407b886f18c6)) (q (w 0x2c6c5e2835c82c3 0x214c15a889112ca 0x1a246678c750cba 0x11a40b086ed111e) (w 0xd8c6648c6310d6 0x268a0b0c09106ca 0x269c299494181ce 0x131c4a1c175026e))) (q (q (w 0x11a4657847b01ce 0x318c643886b06ee 0x2db24d3c0f710de 0x41403d849b0876) (w 0x1ccc09881370e36 0x25940d9839502ea 0x39c5c78853000a 0x171c2e0800d000e)) (q (w 0x2c14631886b182e 0xd9407b886f0ab2 0x21cc0b0888306be 0x25f44354007934e) (w 0x1b3a003c00718c6 0x223c2968b6509ce 0x136c54a8b2702ea 0x1c2638cd508d2)))) (q (q (q (w 0x21cc6318b0510d6 0xd840b08883134e 0x2f6a003c0f710de 0x2d9443b800d8cfe) (w 0x586593888f06c2 0xf5c03f8c87076d 0xddc65780fd01f2 0x20441c6816110e6)) (q (w 0x58623480070fda 0x167c367c3770761 0x19124b2c38d0886 0x259444149a797d6) (w 0x138c26d8a9502c2 0x106c64289a6960b 0x269e441869f084a 0x214c5f68c8906b9))) (q (q (w 0x1fc046883b195a 0x2444d384430772 0x269e44180070fda 0x269c2d485931981) (w 0x5844418b0510e6 0x58627184db152a 0xd0c0b7842d0dad 0x139c08286e30122)) (q (w 0x26dc2468c9f111e 0x3dc437836306c2 0x136c54a816110d6 0x10741d9416189c6) (w 0x5be08f849b00fe 0x269e08f811906b9 0x2b042b781af13e9 0x2e2c32e85590d1a))))) (q (q (q (q (w 0x20341b183c306c2 0x322c1b2835f10f6 0x1bb464043c3856e 0x154434382b709ce) (w 0x220c1e188770cf6 0x31d4344888f1916 0x1234487886a8787 0xd8c1b083c3101b)) (q (w 0x1a2444780070fda 0x21de0b0888b18ea 0x1fb41b183611019 0x3f44d5480d800e) (w 0x11a433e849d134e 0x26ae2738bf290f7 0xc7c33183090599 0xadc40683431356))) (q (q (w 0x31d4344888f0d0e 0x21dc43981611116 0x14cc21d87cc8613 0xd0c0b4817102f6) (w 0x21ec4358c9f020a 0x3dc437809109ce 0x1a2444780070fda 0x323c1dd47cd98ea)) (q (w 0x1f3429484310876 0xc244418c8706ee 0x3dc437887710e6 0x222c26380070fda) (w 0x47409e416182c2 0xd72184c0070fda 0x2aac184803b00fe 0x14b443581711912)))) (q (q (q (w 0x2441b18361091a 0x1fb407f80f710de 0x1fc09e403b800e 0x269c4ae835c8613) (w 0x2442348c89122e 0xec27380070fda 0x1c0be87ec8f9b 0x20341a18168901b)) (q (w 0x26dc64f888f020a 0xd8c1b087cd10d6 0x139c07b886f0122 0x584429803b8076) (w 0x134c01d4161898e 0xee44580f710de 0x1f36234816108f9 0x214c406c0e71481))) (q (q (w 0x123243bc88b0076 0x21cc3e6886b0786 0x120c1b1836106ee 0xec429887702c2) (w 0x5f40b4403b9116 0x223c08284e70686 0xd844db8c9f091a 0x1c3f6809106c6)) (q (w 0x305a048c0f710de 0x2fbc4d140f78b82 0x584048886b0626 0xadc65f81610d72) (w 0x25f201dc0f70076 0xec42980f781fe 0x58400387ed10e6 0x1062003c09110d6))))))) (q (q (q (q (q (q (w 0x21ac003803b86ee 0x1272003c1610122 0x19b42af409188de 0x158c659855e82c3) (w 0xeea3e6c66d0787 0x3e466d47ed88ae 0x175c36f86b290ef 0x9a4303487b8d2a)) (q (w 0x269e26f847a92bb 0x26ae26f86e11215 0x71a4fac5050da1 0x6040644a9584a2) (w 0x2c6e04183b2960b 0x30025b6c90505c5 0x19fc24d849d073e 0x109402f83a09717))) (q (q (w 0xf325c7c3b10776 0x161a5f5c3ef094e 0x25d25f7c60b0cf6 0x71a5f9c335066e) (w 0x157c1278c01808e 0x2b1e2228ac6982f 0x5c00e80210f7d 0x35451d4c638ff6)) (q (w 0xc2e18581449477 0x31d6220844d0039 0x43c63cc90505c1 0x95c18382329903) (w 0x2e82183c6b70d66 0xb125d0c8d1002e 0x2faa169c0d905a6 0xb34353802f0e26)))) (q (q (q (w 0x306a642c2cb0d52 0x59a60dc67d08de 0x13744ac430b8616 0x44c5b581b492b3) (w 0x1d1c3a187110e62 0x322612086aa990f 0x188e13f842d0c45 0x322618e8c890595)) (q (w 0x44c17180570921 0x323e204838a9917 0x327e0c9819105c5 0xe0c2494cad820a) (w 0x6540c88a869967 0x20742e18b78996f 0x2a1e5438820903b 0x6442cf858f1056))) (q (q (w 0xa3c58c4b79832a 0x33062e18ae2997f 0x123a664c1790a61 0x1dc09b495392a6) (w 0x33b626f86b2999f 0x179a677c4e71401 0x2d7407d818d18ea 0x19a434b891915a2)) (q (w 0x1be441284df12f6 0x64c0c88a1e8bcf 0x280a50fc7e51233 0x1e643e24a038382) (w 0x7e458c80770506 0xb9c402818f0322 0x31843f283330656 0x33ce2348cae99e3))))) (q (q (q (q (w 0x33d6305867b1429 0x1ae2678c2e919e1 0x33c267bc5c10626 0x2de42c24cf98dc6) (w 0x1894402800504f6 0xba437b82e70fca 0x20d467885e71032 0x33ee33f848519f2)) (q (w 0x201224bc66d092e 0xba417387e5000a 0x179c40c8cfb0a9a 0x31fc00b4cfb890a) (w 0xb0c16082d3031a 0x33ec1cf857b0ce6 0x2c4c2888517092e 0x287a0c6c8250cfe))) (q (q (w 0x139c36342d385d2 0x20d40c68b130d0e 0x33e42f982d3102a 0x8462a68210831b) (w 0x327c082818d1939 0x20640028b79102a 0xb9c40282d30bce 0x33e441a82e90fca)) (q (w 0x64437b882b150e 0x33e441a8cf1032a 0x125e27386d6831b 0x2074418457b8be6) (w 0x19a424e45e7831a 0x1a242778a64903b 0x1a2427786c6904b 0x20d633d86d49063)))) (q (q (q (w 0x3fc07b8c7f16b1 0xe4c24c851f031a 0x19fc4a888190cfe 0x146460640f788d2) (w 0x1f140c080c702da 0x2c6465f83330506 0x194551806118c2 0x16142bf8bdf04f6)) (q (w 0x20ac2f3854d0b1e 0xb9c40283930cfe 0x2f7c0328ce8831b 0xb9c1c9867f0b0a) (w 0x2f222f3c18d0b26 0x206456687c580da 0x6342f3854d000a 0x1f941c982e7100a))) (q (q (w 0x205207bc48501ee 0x4da07bc0f705a6 0x32dc14a418d82e6 0x1dd43af87550672) (w 0x15d403b84110712 0x318458c8bc90ae2 0x83c0ca800b0322 0x1f9448c821b042a)) (q (w 0x2084173880505d2 0x3c4167400b81ee 0x6460bc852c81ef 0x6560c7819301ed) (w 0x1f92107c3770901 0x1ba43424195832a 0xfdc2af42158cea 0xa560878b6c8437)))))) (q (q (q (q (q (w 0x17b2169c3131311 0xb3a2f3c40304b2 0x2c404818f0326 0x64e0738a50831f) (w 0x2b4a3afc3130595 0xa6453147e58c26 0x2056046813c8533 0x26da40cc41d0a89)) (q (w 0x20863d584090ca6 0x189a415c1191961 0x2466323864f083e 0x39c0be87c50279) (w 0x63e1788805031e 0x63a3e2c4691229 0x2c4048195195a 0x63e22e85428017))) (q (q (w 0x31aa0cac76d0ec5 0x39c4b1476d898e 0x1e461b28790900b 0x152a3c6c3650f19) (w 0xd943c7454b86ca 0x1e3e2018cbc86cb 0xa8a404c4691669 0x1b7c67a42a38dc6)) (q (w 0x26261588bca92a3 0x2faa50fc67518a9 0x1a544804a878b62 0x2b362d88b229203) (w 0x2cda4f2c67b13c9 0x1bb41e44b138cfa 0x2c6611b8ba48793 0x161a559c3cf1565)))) (q (q (q (w 0x24022c1c5830cc2 0xf544f245878dba 0x27961f38bcc9203 0x2c8e42680811111) (w 0x258a537c0d514dd 0x15244ef4b358352 0x2c0778b6093bf 0x2c44334855c966f)) (q (w 0x2b622aec6b70d76 0x2dc4e54ad98042 0xb2c13082fd019a 0x271417181f7059e) (w 0x272e00581d7056e 0x272c0fb82390595 0xb3a4e5c1d7056e 0x1c15b89cb004e))) (q (q (w 0x15240eb89cb83f2 0x2c342d98b598352 0x2de63b3837096c3 0x1e3432e4ba58ef6) (w 0x2f2e0d882ce9793 0x2f360ec807103f1 0xb8a5f5c6e1138d 0xfec35d4c5583ae)) (q (w 0x32760eb8b6c98c3 0x124264fc4590a89 0x304a656c4650212 0xb8c17081dd05fa) (w 0xbfc16f4cb18016 0x27f42b84cb785fa 0x32f6131826113fb 0x32fe4538b0d1081))))) (q (q (q (w 0x20d2678c10f0265 0x2c1a41ac6950dc6 0xcbc35d4b079172 0x1e5c27c432f8bbe) (w 0x25e423e44f98e8a 0x44415f82e28f2f 0x33e611b81b699eb 0x1aaa67dc1770a65)) (q (w 0x170c5e04cfd89a6 0x170c4ec8a9699ff 0x16242dd8a6893b3 0x840114a698cf6) (w 0x34063ed801d002e 0x271a40cc8190a7d 0x12b42944d038dba 0x9a431b4d058952))) (q (w 0x194c628425f84be 0x29d61a18a749a0f 0x18cc31b823d1599 0x342e256877e9a13) (w 0xb8416f80530229 0x22b 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8412530502476195242009),(3,67),(5,35),(6,127008023134415),(7,14794586003383372529668),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(26,62871669684270893737582734),(29,15369732311),(30,66800826099900788803485832),(72,1108007568822427798),(78,76473450475238692075356305),(79,9150553446643296927864),(81,4746623651983288989274405549965447),(90,4026966041),(91,56631425687559),(92,1144011620587798544),(93,77078097884013042943230114),(103,698225990771489792647470661644),(112,12081062043),(123,29140413874201),(138,10256777048638680662034),(146,67103279050847367216611462),(168,69826370846779),(169,1135030266031128724),(171,9445818463007429755049),(173,1139548159779504309),(174,9445881522748665594029),(176,1062977070777917636),(177,9408924973760431661218),(183,7933032305682778628231),(198,13745237663752),(199,9445818456959444320401),(200,436900847075663889),(201,14764515349),(202,2679109),(217,10773132750418941878276),(218,10773348923201055662084),(219,10773348927599370608644),(227,810742502202318980),(228,1026915284316102788),(229,1026919682362613892),(230,1026919682631049348),(240,10847144907794660253702),(241,70730683680981960566825122),(243,95668787273862),(244,126455515512999),(245,126455112851590),(263,125908847050900),(264,9076870068535266418903),(266,17114800360),(269,8560320698774741164228),(271,38085074311364760144543778),(285,454889953395154949),(301,1148541614803345562),(303,62127776063527),(307,3355828239),(309,14765629588),(315,1153024870445277344),(316,113260906021007),(330,51682885287961),(332,7674633757517434462344),(335,1085496165540438178),(337,140204712960173),(343,77380144857964063808102545),(354,102266662445202),(361,1153060607592603709),(384,53881573187643),(387,633901773896631326170330546338),(388,720660063086346375),(389,67103426629303556386209934),(390,1144046262788087982),(391,6308945987),(401,1053946228801650850),(403,9335106447525834768546),(404,572024230469419055),(407,9445872508950931742893),(413,128655679652002),(430,80273342496835),(434,216060880781411),(435,887298196832829572),(436,896305396087570564),(437,950348591616016516),(438,124804368744580),(440,178125984538628),(452,1468220762757849094),(453,1468229558850871302),(461,1139534415682830489),(464,1035945575865442438),(478,129757943210148),(481,70126147164355531113824388),(484,77078356138430072796651682),(486,15053020595190753755202),(488,923326993851793540),(491,932334193106534532),(494,986377388634980484),(496,119860593524899),(505,140754468610253),(510,108313439215748),(512,1035950524204638342),(523,38387453479846891496267846),(524,14765711556),(538,8523702366),(563,1751949738842415122),(571,1153061706366836926),(586,1004350551162929174),(587,1153061708312854623),(589,122060220711062),(592,1157509226941284488),(600,981902380337037398),(608,15101255815),(609,139105066508434),(636,311992929976338370547801489474),(637,1148557009375428796),(663,436900847076114449),(677,213861857525859),(679,15436906723),(686,77380587539282837779161236),(697,70730204196258027511496836),(700,16846127300),(701,1153061705090981983),(702,1153045214430625999),(705,1071984270166769830),(707,1148557009912176828),(712,1153058410315260135),(744,13429734148748914294828),(745,13429788193594314162220),(746,13429788191944442740780),(755,131957302001805),(757,1135039063399366828),(758,1080994217999302828),(759,1135039063399170220),(760,1135037413527748780),(769,12064648055249806393410),(770,13503521126143398363182),(771,13503584177088541343790),(772,13503584176538181550126),(783,1144046262788341966),(784,1144046262788341934),(785,131957436235919),(786,1144046262788145326),(787,1144045712428351662),(846,1148555905367113890),(848,4612240016713468903485),(854,15053047628335000698926),(871,127558718456006),(875,1153061708313116862),(876,125355601207437),(882,1044962120297414791),(897,1126035161941164083),(898,14351864145614343290884),(899,53332622934041),(900,14499438098204019703812),(901,14647012050793696116740),(902,184665178586136593),(903,14352044302795457003554),(904,14942159955973048942596),(905,15089733908562725355524),(906,4686022496006487916625),(909,3318025),(911,56631627382820),(912,1108003719927685270),(913,2271899778577775274351287710793772),(914,9335169515515287289976),(915,14462634676551925514246),(920,3252517),(922,3350821),(924,3252519),(925,3285287),(927,14499618255385133416482),(928,14352044320389790793794),(929,14610298719827390726178),(930,14499618272979467206722),(931,14905446625006743552034),(932,15089914065743839068194),(936,9408979023553701462238),(938,3350833),(941,8892375587506359509128),(943,103907406004260),(944,129202415255684),(946,216059471241220),(947,3252549),(948,3318085),(950,14093951069),(952,3252551),(953,3318087),(955,14794766178158820032578),(956,14942340130748496445506),(957,14610298737421724516418),(958,1824007332880343058),(959,1801489334743490578),(960,1837518131762454546),(961,1148557009375109293),(964,3318097),(966,224307217989731),(967,138554573168781),(968,222108194734179),(969,563017029805285453),(970,3187055),(971,8117513257767505510534),(972,1153025970829394065),(973,1153060609606778989),(974,80273342496875),(975,1153054008510218385),(976,756685010740740136),(977,1026900988382969956),(978,1134987379439861884),(979,572024229194244175),(980,1143994578694602878),(981,572024229395554336),(984,1080944183911415920),(987,963850593599782998),(990,1035908187637710950),(991,684627416702812184),(992,1008886589873487968),(994,14429618309),(995,486444288650321940),(998,70126147096801536703266948),(999,810728206269186100),(1004,2804215866271247515654),(1010,77078356138432824461467810),(1014,1085495068646211720),(1015,8449491560009442959410),(1026,9999654948),(1028,136904097587350),(1030,10000244789),(1031,486444289657053225),(1033,454900949786730537),(1034,761196308224721044),(1036,1153045214430617760),(1038,1130538761300140182),(1040,4685909891720273322016),(1042,4686036006804967399511),(1045,127008022667411),(1048,572025879535558743),(1050,1148557008704356542),(1054,1139534411655708806),(1066,17613609731752801004877586598912491526),(1078,132506520920200),(1080,1117012568181407864),(1082,486444289120182308),(1083,15369183379),(1084,9408893443614701092999),(1085,1148557009375502556),(1087,9445872513899875238061),(1088,77380587633869427754893516),(1090,9445872508401713160340),(1092,1116972980930379896),(1094,756688860038086696),(1096,14899929223),(1130,8855473082259450224692),(1141,463924093772251215),(1142,69827377741886),(1143,1148546560659128482),(1144,69825297276990),(1145,1148541614803255456),(1146,1148536116574019782),(1147,56629546762262),(1148,34088216289321),(1149,172881056695185275556332245608118544809988),(1150,572024230469492798),(1151,8254898198),(1152,1148550411634450594),(1153,1013432525396541492),(1154,51682885394454),(1155,508929300297359377),(1156,4161183766),(1157,1153061709319864540),(1158,1148539965200285846),(1159,17114521753),(1160,84122774044758),(1161,123709488226454),(1162,14094073989),(1163,14094344325),(1164,633902075796053850299794063534),(1165,32988906012697),(1166,8707854078280270315544),(1167,1148557009912430812),(1168,8744567407048492089396),(1169,141303955292256),(1170,138549270642784),(1171,60480052568134),(1172,140204712886460),(1173,120960373399705),(1174,136350247354464),(1175,67623992074260),(1176,77077913186856835860447374),(1177,12950091770787864870978),(1178,10268639272),(1179,56631627472937),(1180,140204712886453),(1181,1148541614937571488),(1182,17114603740),(1183,1148557009912512744),(1184,9999712309),(1185,8560172009060684734484),(1186,141295700902008),(1187,9335137996365948010692),(1188,1062975421309026473),(1189,9076843046387410722982),(1190,127008023134358),(1191,8053391384),(1192,1148557009375518910),(1193,572017632124526614),(1194,968383332164452484),(1195,12147032088),(1196,15101214925),(1197,1153061709319864508),(1198,13503584177088541343783),(1199,1148557008301686972),(1200,1153054010859290784),(1201,3557064724),(1202,132506520838351),(1203,136905774579798),(1204,1004356049392238624),(1205,9445872508951536042172),(1206,98966314582056),(1207,10268082216),(1208,1143998427991883828),(1209,1080948033208582196),(1210,2150158270771006118241827568320546),(1211,9408979020804787773602),(1212,896315842521899142),(1213,1153060609606779061),(1214,14765711508),(1215,140202833264782),(1216,120960373129285),(1217,633901773306272447823716139170),(1218,135254360342663),(1219,810736453881167924),(1220,140203907317905),(1221,69825498669118),(1222,9335052421375286984858),(1223,1153061707440586905),(1224,572019281996005438),(1225,1153045214363123867),(1226,1144045712428294318),(1227,77380144857964063808397509),(1228,77379886544987041975279776),(1229,619045284351777161356501991558),(1230,68727664771125),(1231,68727664812085),(1232,454896551270359060),(1233,4026966036),(1234,9076816019291618558130),(1235,139103322128580),(1236,121504424476732),(1237,140204713017569),(1238,135254830145686),(1239,69827377725500),(1240,454896551270432809),(1241,628941247698974383220416757902),(1242,127558718603428),(1243,572010484829143110),(1244,81917643235364),(1245,68725651243059),(1246,12818202662),(1247,13540387581146570522690),(1248,2271904730338006202848682145497134),(1249,950329346873811014),(1250,4161183782),(1251,9445881522749001547998),(1252,135254830145559),(1253,32040334690448760589565988),(1254,623994323983129723818510745796),(1255,67103426624814250410000526),(1256,454892702644117542),(1257,623994323983129723818510745733),(1258,563012082606932016),(1259,4026966052),(1260,563012082606768164),(1261,103912238432364),(1262,9335097462319832735940),(1263,463926291520200745),(1264,1153025970023956541),(1265,47832916869145),(1266,68726255394893),(1267,572010485164728400),(1268,5192920853161189796119410466488524),(1269,572010484829044761),(1270,3557081110),(1271,563017031214399533),(1272,29139205824520),(1273,508960090515308561),(1274,77380661420849021799112919),(1275,83015275585556),(1276,563017029805252677),(1277,77682671415708311308050484),(1278,60480052248614),(1279,67627213692996),(1280,15503966423),(1281,9335097462319832539309),(1282,69825297104947),(1283,47834259308569),(1284,83019436843078),(1285,122602056810528),(1286,7895855029175781105673),(1287,22542136057863),(1288,81915763957782),(1289,83023127379993),(1290,9445881522749001547966),(1291,12818104342),(1292,1085494518219407496),(1293,238708374114467845),(1294,14093623317),(1295,1148555360644874430),(1296,47833453740054),(1297,47833453740057),(1298,1044961022799282309),(1299,563000534983155732),(1300,69827377766453),(1301,130306222432452),(1302,68723033915412),(1303,68723033915417),(1304,8389042201),(1305,121502545084448),(1306,29139205824534),(1307,120960373522453),(1308,9371909852130196578344),(1309,999887088206897294),(1310,563017031214735452),(1311,563017031214342189),(1312,8389042196),(1313,311992929939422362203222278210),(1314,67626274054214),(1315,67103426624814251081146510),(1316,8264789916147530276873),(1317,140754200355045),(1318,8560320698774472663204),(1319,1044961022799618212),(1320,14765162565),(1321,1044949475913932933),(1322,14430011540),(1323,4612194980714644938793),(1324,108312969494662),(1325,9445818464106941358256),(1326,74357129206533206764601396),(1327,60480052420678),(1328,495452589698629654),(1329,7674638264415596716168),(1330,572024230469492830),(1331,1121523316177813670),(1332,631419243840446821342454792354),(1333,9076811512392852299974),(1334,1108009218089869510),(1335,1108003719121903763),(1336,116010960248978),(1337,103915996954748),(1338,1153061709118619873),(1339,60480052568102),(1340,1117025213370474616),(1341,2576140873485644109582156943425570),(1342,1148555360443678942),(1343,463918595072901142),(1344,60480052314153),(1345,572019281995808809),(1346,572019281996062758),(1347,15053034108739421585474),(1348,1153045214430601376),(1349,1153060607928934560),(1350,136904970150000),(1351,1153060609606516845),(1352,69827377872990),(1353,1153045214095081632),(1354,810740302977540228),(1355,563017031214735420),(1356,13154549853),(1357,9076843046387409543207),(1358,1153060608667295932),(1359,9445872513900143747260),(1360,9445858995404277252220),(1361,9076843046387410083975),(1362,115461875736729),(1363,572025879736934494),(1364,8781690634858913120422),(1365,118210654806169),(1366,9408911461862038323366),(1367,1013430327111630998),(1368,69827377856604),(1369,138553499295951),(1370,9372026932528314458153),(1371,118203875909655),(1372,9445881521099733713007),(1373,572019281995890736),(1374,1153045213625311392),(1375,572019282331623472),(1376,56631627399206),(1377,626464157735029014700822872144),(1378,8855121781692070961176),(1379,1071978770998018193),(1380,9445872508951535780027),(1381,8855473062466562695209),(1382,307042076661112988414421516332),(1383,8855464055267173736489),(1384,139103322128532),(1385,1139539361270186146),(1386,69827377872958),(1387,114362363740231),(1388,8634058124478226407589),(1389,9445881518899099295766),(1390,77380587570812985120686244),(1391,633902378211967181993612247202),(1392,140754200363223),(1393,563009333827960868),(1394,508960090381459488),(1395,17614360195764927671581866039235985412),(1396,9445881522749001416894),(1397,1053944579265675409),(1398,68725987065888),(1399,14647012050794166018052),(1400,572019281996062761),(1401,9076870067985174945958),(1402,122408425186410819356295234),(1403,123314603042287727034376258),(1404,140754603065566),(1405,4685896383670841393178),(1406,119688342092277903713206338),(1407,563012082607079492),(1408,508967237811044429),(1409,1130538760830238870),(1410,936845489248239752),(1411,1026940575633997924),(1412,17593863831557),(1413,572025879736918076),(1414,60480052568105),(1415,2324505948611653345288),(1416,77380587498732848476881044),(1417,633902378470248625024578281678),(1418,936862535100989575),(1419,7584178224),(1420,68726255132717),(1421,936857587298738309),(1422,968371786755506323),(1423,1144034165945630846),(1424,1260140484443277427039725808427555305501638662),(1425,9150242661430939549736),(1426,14094467093),(1427,140202162667727),(1428,14698111124),(1429,4160929811),(1430,4160954387),(1431,123314529255310332684501058),(1432,88520819679252),(1433,69825498669088),(1434,55528894308372),(1435,1823994134646661126),(1436,1013430876397756576),(1437,9445872501801958228035),(1438,1080994217999442092),(1439,633901773896658352168154661036),(1440,77078171589914098054824056),(1441,5570543638),(1442,1153060607593251003),(1443,7674777876553801015436),(1444,8191210140627239051399),(1445,9445872497403442266260),(1446,17114833111),(1447,1010197459621084664344592531488),(1448,2147688467),(1449,56631426072617),(1450,56631627399209),(1451,906210194089666827543604756526),(1452,477438192128532521),(1453,77380661434360918045065336),(1454,16980263117),(1455,1117015317564457080),(1456,56631627259945),(1457,1013431976714674336),(1458,572019281996062790),(1459,8523227183),(1460,1010196855527141268650463993922),(1461,27490542338055),(1462,51682885287958),(1463,1148557009710989502),(1464,802217790180640615974389973017),(1465,936845490254913671),(1466,1153061704957296800),(1467,7584178256),(1468,218258158952452),(1469,68727664902241),(1470,14765670421),(1471,508963389318750249),(1472,1153024870512328767),(1473,8389484636),(1474,67076786634811),(1475,436899746557460497),(1476,121504558719084),(1477,8523395679379461947524),(1478,118211393142934),(1479,8818588628804915822788),(1480,9408965508355497582782),(1481,68725651243067),(1482,8389361723),(1483,69827176046639),(1484,69825297104955),(1485,140204713017532),(1486,743156063674769425),(1487,7181475876),(1488,1080983771162443888),(1489,81915763957768),(1490,32039854985043497856811012),(1491,563009333827764284),(1492,307042983687519092713074475052),(1493,486444291670548557),(1494,1153061709319864501),(1495,77380624248099210146070544),(1496,118210788319255),(1497,1148550408748531872),(1498,141295700902000),(1499,277330607474187983474303189008),(1500,486444287844851717),(1501,277330608654923736974124138512),(1502,72539681652918763341316112),(1503,90716957876292),(1504,59380540940324),(1505,3288719382),(1506,14429888645),(1507,27491079413798),(1508,15053092659383337893938),(1509,454892702778163205),(1510,463893304023654407),(1511,14430101639),(1512,463924644199129120),(1513,68726725247067),(1514,454917440850272261),(1515,9445881516150925017278),(1516,178126320082948),(1517,135254360342735),(1518,1135029716073300092),(1519,74357498236005667501834374),(1520,77380661380308928101482672),(1521,59380540940356),(1522,1513271053555212304),(1523,55531578957860),(1524,17614096554156082120528953502209196036),(1525,9408979023553500029150),(1526,127557309087877),(1527,9408924972660920205478),(1528,115461875736723),(1529,2576128490155799620174094440693794),(1530,846776247694688277),(1531,184668476852469765),(1532,56628070391844),(1533,633902378359595187678180262094),(1534,1153060609605869629),(1535,4685981960860659916841),(1536,887308094182588581),(1537,9371914346387263750270),(1538,1153061709319905485),(1539,7674638264415596716172),(1540,109408320004137),(1541,8154348193072454975652),(1542,1144046262788169902),(1543,1468220762757849127),(1544,56628204453895),(1545,144296838723706289299171865974100656799748),(1546,56631426162767),(1547,584377824689863841435209760933),(1548,7674638256168252850309),(1549,140202431144134),(1550,10773389459995748507652),(1551,108313439436965),(1552,68725987065881),(1553,515044718053547161498277707908),(1554,1153045214564835488),(1555,140752589545632),(1556,563012083211083824),(1557,15369732244),(1558,139103322013844),(1559,9445872513900143747292),(1560,17114800369),(1561,77380144830940816776732848),(1562,130298906689604),(1563,1148557009711120574),(1564,508966138030718993),(1565,7785255666367503343748),(1566,508960090381090833),(1567,14429511775),(1568,1416251145350720547181386362184430319680454690),(1569,120960977502356),(1570,572025879736918108),(1571,1062977070912282788),(1572,1121526065091354820),(1573,990886487297138836),(1574,815243901531111464),(1575,97314363261036),(1576,572024230469419087),(1577,1148557009912316094),(1578,56628204609558),(1579,15369732306),(1580,114906549305392),(1581,9445818463007429894320),(1582,563003285842878496),(1583,1153054010859307168),(1584,9445872497405053149372),(1585,981897982155882520),(1586,1153060608667254995),(1587,1153045214564843673),(1588,1121520017173348512),(1589,14765670533),(1590,53332488618009),(1591,53329870921750),(1592,125908846813337),(1593,17181909223),(1594,1053966022494265479),(1595,1121523316177100897),(1596,51682885484566),(1597,9445881516150320775343),(1598,77380661294717441678770326),(1599,14094540948),(1600,51682885484569),(1601,1153054010859307228),(1602,1393962650317419330517230361905639215713107974),(1603,1182075622925584638697737373518146427347419140),(1604,563000534513369133),(1605,47834259144711),(1606,1153045214430625945),(1607,1468229559052197894),(1608,1153061708313141438),(1609,1044962121572974728),(1610,9445881521099398504670),(1611,69825498636355),(1612,1013431976714305617),(1613,1071984270166999255),(1614,463922444504473622),(1615,1153045214430232721),(1616,9445881514501254799550),(1617,1153061707440586897),(1618,1135039063399170237),(1619,1148550411231821977),(1620,6912761897),(1621,1040449725517054102),(1622,47833453633555),(1623,15369650324),(1624,17614360195765834587321008997127045124),(1625,109407715909654),(1626,1031414484554457148),(1627,4094124070),(1628,1153061708312993982),(1629,1153061708514320574),(1630,56628137549862),(1631,8486511172589284270176),(1632,563012082607030308),(1633,131398552535110),(1634,135255031472281),(1635,140754200436967),(1636,436900846270357521),(1637,77380144848956864620781744),(1638,123708817047700),(1639,184665178586120209),(1640,135254830145734),(1641,1108007568553951367),(1642,16980304077),(1643,1080994217999245484),(1644,999917328668999815),(1645,15369142419),(1646,136904097587335),(1647,9408974522701712081044),(1648,47832916967449),(1649,129757943210210),(1650,81917643235378),(1651,508960090515251217),(1652,15503909014),(1653,633902378433382155176388477076),(1654,1153060609606910177),(1655,15503908959),(1656,47830433693704),(1657,15369691284),(1658,5838782483),(1659,1139548159443050557),(1660,10773348927599706152964),(1661,53332488618001),(1662,68726725287996),(1663,563012082741321764),(1664,981897982155816976),(1665,9408979025203304448222),(1666,53332421533776),(1667,572019281391935567),(1668,2515298598550835422096582739853378),(1669,1801492083522560018)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2742652,get4 s2742652 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2742652 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x343602d805f0935 0x4c28381211715 0x171c4ba4013803e 0x2c2ac855707da) (w 0x19fc1c98a6c9a1f 0x2c6e1bc8b1a9a23 0x344e34784f30d8d 0xe2a68ac8ff0d91)) (q (w 0x13d44ba4d178eea 0x120268cc00b09e6 0xf9c2964d1b8cda 0x1bc43424d1d8a62) (w 0x2c53d4d1f8cf2 0x2156005885494f7 0x2c82573c00b15cd 0x2c3824b218016))) (q (q (w 0x3e005800e8e0b 0x1c4a384c00b0e11 0x2c38547138016 0x1c4600587108e17) (w 0x1d223a3c00b0e8d 0x2c3a147498016 0x1c3e005870e8e87 0x25d239fc00b0e7d)) (q (w 0x2c5db49758016 0x1f6600587d8976f 0x87a5f4c00b17d1 0x2c577421f8016) (w 0x304e0058c1295df 0x2fca620c00b1881 0x2c6424bf38016 0x2e0058c86990b)))) (q (q (q (w 0x782643cae1107d 0x842690c7110e7a 0x1c443a342118b1e 0x1ed638587b49a47) (w 0x349644a81a9107d 0x92612982490c91 0x1ec693c7050e2d 0x34ae38887329a53)) (q (w 0x19d46814d2d836a 0x34be27a86cc9a07 0x8400b801d0f81 0x1c4c1e64d319156) (w 0x1fcc5ec852a9a67 0x1c1427385370ec6 0x15d42f983870dae 0x19f43f88cf5161a))) (q (q (w 0x5c42a484c7000e 0x10a4631452b83ae 0x2ec61b8537896a 0xcac5cd893907fe) (w 0x1e0c3fd87e70792 0x18fc32183b09a6b 0x15d4295838306b6 0x6ac16b84790aaa)) (q (w 0x19940eb8bc1033e 0x255c3fb85491a6a 0x1f9c3fd83c912a2 0x2e6c2e089390dc6) (w 0x318a295c7f50656 0x30dc5748617096a 0x24e41ff86e30cf6 0x2ba231fc32b1736))))) (q (q (q (q (w 0xffc3718c370a6e 0x14de1958b9b1272 0x1a543718a9f0a55 0x19642b8452b8656) (w 0x17046274d3585c6 0x122c1714d378ffa 0x15c42bb852d0cb2 0xd6c4ab817103ae)) (q (w 0x17cc26f87f31a6e 0xcac5cd84c70dc6 0x14ac49c867d0fe2 0x14ae31f87f70a6e) (w 0x1b5c25a851b18c5 0x24e41ff86e30a56 0x14ae1a1832b1736 0x318229bc5a90c8d))) (q (q (w 0x6a416743f987f2 0x1f963f28c368c7f 0x29c20f1c19903c5 0xbc69640e381c6) (w 0xd6a538c2cb059a 0x18ca630c257049a 0x34b62fd86c70816 0x34de27684e90ef5)) (q (w 0x34e61bc80fd0905 0xde424180370765 0x23f634488fc9a77 0x1912670c2b719c1) (w 0x34f62dc85bb08ae 0x34fe2dc85bf0d69 0x16f42dc858f19c5 0x1f6c15888d09a83)))) (q (q (q (w 0x35160828ce89a87 0x2f64134870f0ec5 0x156c31c86350056 0xc7418b89d103fa) (w 0x351e0d485c314ae 0x1a42bf4aa19542 0x16f42dd8d498b02 0x1dec3b8838a9a97)) (q (w 0xadc0eb82de9a9b 0x354669f88d89a9f 0x1b226a9c5611171 0x16e46714d5594f6) (w 0x75c0fd4ce38b7a 0x35662cf855e9aaf 0x356e1bb85bd0b72 0x67c6aec3770ac9))) (q (q (w 0x357e2de85b903ee 0x35726b0c4eb17e5 0x2fe26b1c5bd0b72 0x22e41418d63033e) (w 0x172c4ba4bf99092 0x359e0eb89ec9acb 0xba44304d69821e 0xa0c0fb81a91ad7)) (q (w 0x75c14a87fb1adb 0x1b5c33e84e71136 0x16ec1a588490da6 0xa526b7cbf90b7e) (w 0xd5c6b74d7183ae 0x35ce07587d89adf 0x34fa6bac1d713a1 0x35de11688d914e6)))))) (q (q (q (q (q (w 0x75c6bcc07703f5 0x35f636282e49af7 0x35d23b6c76d135d 0x35fe5fc88490506) (w 0x35ec0eb8a851a85 0x35fc43082e918c6 0x21245fc8d6f11ba 0xf7c1ed83d50506)) (q (w 0x2fe62e18d50950b 0x2afc5fc89b51171 0x15b431a4bf98b7a 0x43c2e18b6d0926) (w 0x158444d88d9160e 0x1b5c33e84e70d6a 0x318c5fc88dd0da6 0xd5c104820306a2))) (q (q (w 0x16ec2df828305e2 0xf6c1a585bd0b72 0xab446883d507be 0x1b8c69f4203950a) (w 0x82611688d914e6 0x268a542c5a519c5 0x39c1074bf9862e 0x350e21d863699c7)) (q (w 0x15120c9c4c70325 0x31642a14d6f8316 0x139c17081850d8a 0x43c50384930cb6) (w 0x35ee33d86d298b3 0x79c15580b10249 0x4961a583db045a 0x494030806502d9)))) (q (q (q (w 0x73c5b684e7030a 0x43c62c83830b06 0x16f464d889b0506 0x80c4628d7b11ba) (w 0x23442df85bb0696 0xf6c1ef8c631a7a 0xe0c2c1412587aa 0x2db424981cf1a7b)) (q (w 0x49469884ef021e 0x318c2de8c9b1136 0x23741ea83db07be 0xd2c10188c51af6) (w 0xa52092c5bf0b76 0x164c1594c9b89de 0x1443042b38b36 0x139c4e882951aff))) (q (q (w 0x6042c7816d160e 0x19403080770fb6 0x7fc42481e703f6 0xf541168283039e) (w 0x23141a583df07b6 0x1c4c68b40618406 0x137c55888d880cb 0x2c8468741ff898e)) (q (w 0x118c2328d0703fe 0x15c0e883350cae 0x316414a8c81091e 0x139c283889b021e) (w 0x62c22c85430a8a 0xacc42488d1160e 0xa0c2cd85930b1e 0xf6c1ea822d044e))))) (q (q (q (q (w 0x237443e85af07be 0xd2c10188c51af6 0x318c09285bf0b76 0xace1ea83db07be) (w 0x16ec579c67f15e5 0x2c8610188c50b7a 0x2c1c3b7823b0e11 0x166c2c7838b1092)) (q (w 0x254c23280570822 0x13bc247849316da 0x184590889b021e 0x21f414182b31a62) (w 0x80c4628d7b11ba 0x318c2df85bb0696 0x4941ea83db07be 0x196c503406186ae))) (q (q (w 0xe0c511412585c6 0xace2c0857f039e 0x354a590cd411171 0x7f462cc19f0352) (w 0x157a68bc5bd0b72 0x89c600c5611802 0x19126a9c5bd0b72 0x16e42dd83a306ae)) (q (w 0x7c44b180e708fe 0x2c1c6b682ad1092 0x16042c186631aa6 0x16f40308d17058e) (w 0x16ec1ea83db07be 0x80c46282ad1092 0x31640fb4d6d8506 0x16e41418d6d039e)))) (q (q (q (w 0x31662de82ad1092 0x1826a0cd411189 0xd5c5504d6d85e2 0xadc0d482cb0626) (w 0x35b44248d53160e 0x16fc1418c5911a2 0x16bc1ef83db07aa 0x3542550c2c70b72)) (q (w 0x316642485af1a8e 0x231462c858f1171 0x164c4684c598506 0x23141ab835118b2) (w 0x197262ccaa10406 0x4fc0b44d478d86 0x119424780d309ce 0xe042b24d518222))) (q (q (w 0x3606088848e9adb 0x31626c1c67b186d 0x80c4628aa10b36 0x19c03189ce8407) (w 0x80c6b54aa18032 0x2df4166406180c2 0x35c1b4420388c2 0x281416f4045808a)) (q (w 0x43c5a18a06940b 0x2df623489a69687 0x316626f846918d5 0x16ec2df85050db5) (w 0x361624582e49ad7 0x155a0d9c02f0365 0x27d26c3c23f0486 0x27d62dd85bf0cfa))))))) (q (q (q (q (q (q (w 0x1e2393c7090e4d 0x44c53f40799a4e 0x1d943c24a7f870e 0x47424d4765887a) (w 0x36260eb82e49a4f 0x1eea6c5c59f1171 0x17e44ba4d8d8e92 0x16046a581e69b1f)) (q (w 0x3c44d04d4b8cee 0x354c42487fb1172 0x35dc17982f510c2 0x268646c8d3f0626) (w 0x352a6bbc1a91781 0x352e2de822d0b76 0x22e46c8c5c31aed 0x21246a588c51aa6))) (q (q (w 0x352e17582f310c2 0x18432388d11342 0x1a9a4d0c5b90b76 0x352c4684d538d12) (w 0x268437988d90dfa 0x352e0ba81369343 0x22e2546ca8d1341 0x17144ba4d938b46)) (q (w 0x64c5714d958b8e 0x6a42e182cf101e 0x1a0c3af8d3e8327 0x21240d482b71342) (w 0x1d7e175886105e6 0x2a343af819311b1 0x218415b82f31092 0x64e4d08d9305d6)))) (q (q (q (w 0x1bb42df83431af5 0xc4c48d475f8b76 0x268626985329237 0x1842dc85bb0a6d) (w 0x43c6bf45378dda 0x5e40fc81350352 0x116c45c87db00ee 0x184323864b0b3e)) (q (w 0x21240eb85b90b76 0x1d7c46286ed0a6e 0x14dc22b88aa8a6f 0x16e42dd86ed0c96) (w 0x126c44d453780c2 0x14c408284e709de 0x1f6c03b8179026a 0x16a41d4845b1092))) (q (q (w 0x16ec32584310c8e 0x237445580610b72 0x15923afc8d10a6e 0x2bbc3a14a8d833e) (w 0x35fe02181c69a7f 0x16ec32584570ebd 0x1fec46880610b72 0x1f6c0bc89a08ebf)) (q (w 0x14a24d0c43108b6 0x2bf43bd8d938992 0x19226cbc87d0b5e 0x16e42dd80611342) (w 0x1bdc46c87011156 0x30742aa49a191a2 0x2843b04c1d8ab2 0xae41654d998196))))) (q (q (q (q (w 0x3676082848e9b37 0x367e27885ff0d8d 0x368616780f306e1 0x8ec0bc8b97176d) (w 0xaec38580751436 0x16bc3b38da10572 0x234429b88dd10fa 0x13240c84da18352)) (q (w 0x365c57e877b087e 0x17342e78da10f0e 0x6a44ef8bc1179a 0x1a246cf887d0b5e) (w 0x646468853711ba 0x218400284ef1ae1 0x22e442488c50322 0x26842cf85a90b26))) (q (q (w 0x1c0437b88ab11b2 0x1fec29b88dd0ebe 0x141c29e419191a2 0x31c6cc8712887f) (w 0x21f4036807500e2 0xe1c560453780c2 0x9a43a4475f83b2 0x1024683848c9343)) (q (w 0x16fc37c8cec9b2f 0x53c54b4ced8b72 0x170c6ccc6890d4a 0x6444558ced11b2) (w 0x29dc0f78bc09b43 0x23146d08b209b47 0x1e2c01f85369b4b 0x1dc3ed843d0192)))) (q (q (q (w 0x358c0cf81fd00da 0x18dc2e484310816 0x36942fa8abf14ca 0x33b446c868900c2) (w 0x1fec42481911156 0x14de6d088b902e2 0x226c108c67f0421 0x22e26d2c5bb09ea)) (q (w 0x129c5f94d419a82 0x369e43e85af135e 0x1dd40eb83890aed 0x369c17e87491a32) (w 0x67c5e6887d0b5e 0x103c5404bcd9092 0x18cc2e48d63179a 0x35042fa8a6511fa))) (q (q (w 0x22ac67688d90d12 0xa1c6d088b90ff6 0x6444248537051a 0x1a940a786a6979b) (w 0x1a2429b8bcd0c62 0x6444558ced11b2 0x2f3603b843c8a6f 0x350620585fb0c6d)) (q (w 0x36860c885c31641 0x21f42d784cd12e9 0x18e417e83e70642 0x17ec6d086a50d4e) (w 0x299436388c50bfa 0x33b446c868911da 0x36844624da98322 0x36ae0c885f51b43)))))) (q (q (q (q (q (w 0x7f401780f1036d 0x1cd43c28bcd026e 0x16bc2538a870e8a 0x2f3458741b790fa) (w 0x2a1e2d787490f16 0xbf454382651abd 0x2b5431b81b7135e 0x172c2e488b91b56)) (q (w 0x350467688d90b86 0x1fec45585371b52 0x25d20dbc1911092 0x17f41f383190642) (w 0x1a9c31a8639094e 0x36a46a081b70d4a 0x2364344887d0b5e 0x6de0c888ab19da))) (q (q (w 0x2b542e4828d1b4d 0x1a240db862d0d8e 0x21244558ced11b2 0x1d43884a878322) (w 0x283c59b8b51026e 0x16bc54382fd0e8e 0xa34143853710fa 0x23640db862d15aa)) (q (w 0x21240c888ab19da 0x7cc5d14a878ff6 0x23142348577195e 0x13d42078da51136) (w 0x18b445c86c7150e 0x33b446c86890b86 0x6dc3fd81911156 0xbe229bc8490a6e)))) (q (q (q (w 0x13343524a87858e 0x2c3e67688d90d12 0x1d1c58784d50ef1 0x21f42d788ed05fa) (w 0x1a94696828d050e 0x33b446c86890d4e 0x14f2587c8490322 0x7fc58784e708b2)) (q (w 0xa3c3ed818b0a6e 0x22ac0c88849036e 0x1d0c0ea870a836f 0x195448d886083ff) (w 0x18ac35c86c714e6 0x16fc2968531098e 0x5d40c885b9045a 0x231229bc7fb11b2))) (q (q (w 0x1d9c1b88a0113be 0x17140028afd10c2 0x21f42d785510476 0x226c27381910ff6) (w 0x131c01d4b0f89de 0x39c0af4b518a66 0x2b3465782450486 0x22e45a884370a42)) (q (w 0x13ac0ba887d161e 0x13bc44d846909e2 0x57e0c887fb0a6e 0x54443083031235) (w 0xfbc35c897514e6 0x18b43188533098e 0x13c40af8287051a 0x16fc0ba853709d6))))) (q (q (q (q (w 0x21f42dc85af045a 0x64442487fb036e 0x844462415f91b2 0x6442dd86330bea) (w 0xca40d08748848b 0x195415c8af705a2 0x218448d8b3301e2 0x131c35c831314e6)) (q (w 0x8b42df852d0a62 0x64443e85b90b5e 0xc0e3fd88d902ea 0x14de55f8a011189) (w 0x218433f87031235 0x131c00288c50d72 0x18cc29982450bea 0x1fec2de85b90b7e))) (q (q (w 0x542122c89b0322 0x18bc4ba8b0f866a 0xa1c1468245086e 0x13bc44d84690a6e) (w 0xc0c27384eb09e2 0x16bc46c815f02ea 0x21243fd81b710fa 0x29946d0415f8322)) (q (w 0x2b52122c6890322 0x21f42d78dab17e6 0x13ac0c885c90b96 0x1a245bd824509e2) (w 0x57e0db815f048b 0x23120dbc67d1ad5 0x2db419981d71af6 0x27d444d810f1902)))) (q (q (q (w 0x21242dd85bf0dde 0xc0e0af88dd0ff6 0x14de17281d71189 0x1b5a181c3031155) (w 0x16ec1998b518dde 0xc0c273815f11ba 0x129c3524b7b9156 0x43c29b4d418d16)) (q (w 0x1b4444d85378cf6 0x16fc5bd86ef13ea 0x139c0af88dd0b76 0x22ac42487fb0606) (w 0x27d63fd81750607 0x14b429884c915ed 0x237410482f896f7 0x1c4a0c9c19302be))) (q (q (w 0x2bb26afc109021a 0x27d6181819313ea 0x18e413682410e8d 0x196415e8af70ae2) (w 0x33d417187110e26 0x75c03a807103ee 0x2314274810f1aae 0x1b6c33e867b1136)) (q (w 0x16bc2dd85bf0666 0x1fec0af88dd10fa 0x139c0c883031092 0x14dc36d4aed93ea) (w 0x139c2dd85bf0686 0x226c33e8a7c8a6f 0x139c57685371ad7 0x23742dd85bf13ea)))))))) (q (q (q (q (q (q (q (w 0x2bb642487fb02be 0x368634683170d4d 0xaf435484cf12e9 0x43c0eb82e30caa) (w 0xccc36d867b118a 0x13b42748537043e 0x21f42d785bb0b7e 0x64c6b584e711ba)) (q (w 0xa1c14689f509ce 0x57c46e830315da 0x1fec2dd85bf1092 0x33b4455415f8322) (w 0x8e44ba419391b2 0x23142cd85828607 0x57c0c885bb14ca 0x32c229bc653039e))) (q (q (w 0x155c31a82390066 0x22e42e18a9715fe 0x29a44628a850ada 0x195c232853711ba) (w 0x24140e783830ca6 0x43c5b68493091e 0x16bc1188829044e 0x64c0af887d0b7a)) (q (w 0x218229bc7fb0322 0x1d843b682e7063e 0x57c234801319a6 0x2994462867f0a0e) (w 0x14dc44d88ab0d12 0x6dc46e81930322 0x14dc44d88ab0666 0x41438182e08027)))) (q (q (q (w 0x16f42df8469135a 0x2374381c67d0a0a 0x226c0c988ab11da 0x2fa2009c0130a6e) (w 0x4d42318433004e 0x15c2988d1d0262 0x2db40ba8493091e 0x4c0c8887d0b5e)) (q (w 0x26a29bc7fb021e 0x22c0c080c918d6 0x27cc26384310fb6 0x5d4234852d0a62) (w 0xf5411385371136 0x4c0c8815f00c2 0x2bbc17040138ff6 0x21f42d78afd17e6))) (q (q (w 0x14de00984f10ff6 0x43c028804f0249 0x13bc10488dc824b 0x308a104c1930026) (w 0x1f6c04589170302 0x131c29984310876 0x226c2348a730d72 0x8b42df82270412)) (q (w 0x57c03085b907aa 0x64c46c81750322 0xa429b42098ff6 0x4dc4b184370636) (w 0x3c427585331346 0x2e6c35c88dd098e 0x82443082b71236 0x16e42df819302ea))))) (q (q (q (q (w 0x236400981910ff6 0x82639f87368327 0x21821eac2e702bd 0x18ca0afc15f05ce) (w 0xf9e2e486a507ce 0x1b141f38a3f17e5 0x16bc34484f509e6 0x6440c9801310fa)) (q (w 0x237229bc7fb19c2 0x3384199853716a2 0x1fec2dd889b02be 0x57e455801309ce) (w 0xb32104c20903c1 0xc7c0c986a9143a 0x64c3448469056e 0x14de1ea886102be))) (q (q (w 0x23740db83330e05 0x57e455815f0a6e 0x32120dbca290325 0x28fc10f89a301d6) (w 0x994276887d0b5e 0x43c15b82e303be 0x19ec462867d1136 0x4c27383330db6)) (q (w 0x6dc46e85bb0b7e 0x64c3fd83d510c2 0x32220c8c15f0322 0x1d5c3a2873f099e) (w 0x9940c8868d0672 0x43c27684e905c6 0x1b6c33e889b056e 0x16fc19981b711ba)))) (q (q (q (w 0x139c43e85af0b76 0x64c3fd815f0026 0x64a0c8c3d510c2 0x35aa0afc15f048a) (w 0x6440af88dd19c2 0x16ec2df83d510c2 0x4e00984e70ff6 0x7ec08980290e15)) (q (w 0x4a0afccf503ee 0x30ac45c419185d2 0x64e07384c70352 0xb2c0c982f11091) (w 0x1a2400986a91346 0x218467688d9056e 0x33b446c831f0322 0x4a0c9c19110c2))) (q (q (w 0x64c45541b7823a 0x9160e782e48327 0x192a1eac8ff0d51 0xd0c648453788ba) (w 0x22ac37785bb0e07 0x15c20c9c19311ba 0x17d4532876d8ca2 0xb2c0d48b208fb7)) (q (w 0x69c00547fb856e 0x52c4b18b351aa2 0xccc15b887d0b5e 0x14c2455c337066a) (w 0xc6c3a488ab169e 0x64c277887d0b5e 0xcdc19a819110c2 0x75c67a48ab91ba)))))) (q (q (q (q (q (w 0x6a40d088c50016 0x268c16587fb005e 0x1fee15b887d0b5e 0x75423280251a45) (w 0xb8c24787610636 0x22ac08281170236 0x64c277887d0b5e 0x218415b801302fa)) (q (w 0x237419b83350322 0xcdc19a87fa8ec3 0x9e455085828ff7 0x164c324845b0162) (w 0xf6c118822d0b76 0x2c603085b907be 0x8b65b08d5b1171 0x2c42088a0902d9))) (q (q (w 0x147411688c50c0a 0x12141ef83db0a3e 0x1eec0c9883109de 0x1bdc46c831d0e92) (w 0xc4c1ad876111a2 0xccc009817d00c2 0x16bc0c888610ff6 0x2c646e8335066e)) (q (w 0x234445c81a91a1d 0x21f42d785930b1e 0x23141c184110b06 0x7444db86510d22) (w 0x262c3658d4f039e 0x2c44e288f10d9a 0x64c46e84ef0b76 0x2c6424819110c2)))) (q (q (q (w 0x2c4116c2f10025 0xb746598a688163 0x8c44148227039e 0x22406342318b7a) (w 0xf6e2678b8684f3 0x8c60eb82311189 0x22e21efc19110c1 0x67c0d487619ac6)) (q (w 0x1b8c1ad83130596 0x1c2a3fdc84900c2 0x10ec03c48298226 0x4c093887d0c6e) (w 0x134c0c948ab8326 0x14a45b486a891bb 0x2db4089871311ba 0x64c43e85af19ea))) (q (q (w 0x23142c78d1691bb 0x23740eb81f103de 0xb2c52b81a71172 0x22aa46ec3df056e) (w 0x44c0fd81f7034e 0x33d45b6828704da 0x1af42d78231043e 0x2372118c0b107be)) (q (w 0x3212455c3df063e 0x1944136891b843e 0xb8c24585750aee 0x353c0eb8a7f19ea) (w 0x1b6c644867b118a 0x22ac27384ed0a46 0x21f42d785bb0b7e 0x2c41ef82b70d7a))))) (q (q (q (q (w 0x23e43a448ab8326 0xf3418b831d0462 0x347446e84c90866 0x21f42d7852d0a62) (w 0x8c60c983df056e 0x19441368a3f1235 0xb8c24585750aee 0x353c0eb8a7f19ea)) (q (w 0x13b436d867b118a 0x2364455823109ce 0x23441a1817d0ff6 0x21f42d785bb0b7e) (w 0x212415b86bd0026 0x64e058819307be 0xc4c16581a91b15 0x5f43768bb30c8e))) (q (q (w 0x4c03085b90b76 0x2c41ef8849056e 0x29fa030c22d0326 0x9b42b840b183be) (w 0x3c394419384ca 0xe0c5604115822a 0x75c57988c48463 0xf7e2de85bb039e)) (q (w 0x1d822dcc4310765 0x39c07e8b35038e 0x21244308013044e 0x6a42a489ca8027) (w 0xf7c0098caf1172 0x11a42d7894d118a 0x218442480611136 0x18444d81b70322)))) (q (q (q (w 0x18c0b34013845a 0x1c4086813280c3 0x14402b81fa8323 0x102c31b41b78716) (w 0x44c3894227882a 0x1c4c1c38490845b 0x12ac32e43df9abe 0x16be2088a908957)) (q (w 0x12322ddc4f5091a 0x15c0fc45bd991e 0x1ca63ab83388b7f 0x1b1a3b0c3431069) (w 0x1a9a3fdc6b90d0e 0x18cc46748358d1a 0x7e467c81fa9093 0x21f622b83b090c3))) (q (q (w 0x11345d0489b8b26 0x22e615e87469157 0x25d2462c5690b59 0x200a468c38503a6) (w 0x23663f588010a56 0x1aec58885c1177d 0x23e60138bf691bb 0x246e013802f03f9)) (q (w 0x272e2db85b50cb9 0x18ca4fac59317dd 0x235a50ec4090822 0x174a534c5b11562) (w 0x6a43e382d10486 0x29fe2fe86cc8ba7 0x6a415b81a111f5 0x1a4417e86ca950b))))))) (q (q (q (q (q (q (w 0x1e463c8865c9543 0x2bb614682870e85 0x2bce2eb859f0acd 0x24a2588c3171b35) (w 0x4c3f3880115a6 0x2d3e35885649643 0x1a925a8c3050cb9 0x1a5c58f4b698caa)) (q (w 0x16fe02885be970f 0x1244029804d03f1 0xfc54a45bf8b7e 0x22ca5dfc565152b) (w 0xb425f7c6e30df2 0x34a5fbc1a10636 0x1b0c5e440d38222 0x2f2617182e103ae))) (q (q (w 0x308e42c86f510c5 0x1afe35f85f50f21 0x157a3c8c6670abd 0x4445954c8f8b16) (w 0xcc01581f89657 0x71a658ccf50e26 0x75c1c54cb38bca 0x33e62e08a8c99db)) (q (w 0x218c647c54d191d 0x248642d885d1242 0x8ca477c01311dd 0x4c05142338026) (w 0x266600989988147 0x274a19dc0130675 0x4c4e649d38026 0xc8e0098322939b)))) (q (q (q (w 0x2b4a4f4c01313d1 0x4c1934ad38026 0x2b7e0098ade864f 0x260a00bc013002d) (w 0x4c57549838026 0x76009801c95d7 0x21e2010c0130041 0x4c04e48798026)) (q (w 0x2ee00980ba813b 0xf2214fc013053d 0x4c0b143c98026 0x15ce009857282c7) (w 0x31d2183c013060d 0x4c56c4c758026 0x78e00981e295b3 0x2172009c0130fc9))) (q (q (w 0x19723b0c8690ec2 0x2e0c46b42d985b2 0x182414386388fcb 0x1a345c24d178c66) (w 0x67c14181f6970b 0x5f40c287f29aa3 0x358e57686369ab7 0x13e26b5c0170f9d)) (q (w 0x843d244f997e6 0x11342208c75002e 0x8400e87bc9b17 0x22c1d94d9b802e) (w 0x1bbc37688ac9b4b 0x63e0c5818e9b4f 0x35aa6d4c2b71915 0x1e826b5c021003a))))) (q (q (q (q (w 0x31ea6d5c0170042 0x36be1938dad868e 0x46c056830b02d9 0x1aa432a82ca8617) (w 0x1b5c311816c9b63 0x2b7c119867b068a 0x31f61a38c7c95bf 0x2b7a6d9c5f30dad)) (q (w 0x16a462d4adf98fa 0x1b7c6d784fa98b7 0x36be2e1855a89f7 0x82c14d82a50465) (w 0x1b42dc429b8b52 0x16e609b8531054b 0x19326dac3f70769 0x36aa6dbc4570b52))) (q (q (w 0x17e431b4dab803a 0x36ee13281e09b73 0x36da6deccf51656 0x36de15685a9171e) (w 0x1b226dfc33302d9 0x111c2a04dc18bfa 0x17f431a45418dea 0x16842eb87909b87)) (q (w 0x110c3134791985e 0x371e2d283b49b8b 0xd6a6e4c3350e85 0xadc4e54dcb853e) (w 0x373e311816a9b9b 0x21726e8c5c310b5 0x31de53286c718ee 0x374e08b811b1111)))) (q (q (q (w 0x21c26eac10f0261 0x142c2a04dd78a16 0x376630a864a8a83 0x28f26edc5130dad) (w 0x1c2c69b49ff93fe 0x1acc1fb8c8c9bbb 0x2e5c6e14c8d9102 0x378611b86349bbf)) (q (w 0x124a6aacbf31aa9 0x15c26f1c4ed070a 0x379e2fc8de583ba 0x1f3a6b2c5c91ac9) (w 0xd0c50f4de9822e 0x18603380609bd7 0x37b631c840d0c69 0x1b2402b856d00c9))) (q (q (w 0x19ec5f54def940e 0xdd42b34beb8c2e 0x139c6f54df18bb2 0x37d61c8801c9be7) (w 0x37de26c84e11ad5 0xe826fcc3830919 0x37ee1db83bb0836 0x158a6fec5f30b05)) (q (w 0x99410f4dff8cc2 0x3384701c2e31c03 0x30f60bc8c3c9c0b 0x373a2dec5bd0a51) (w 0x114c2a24dcf8cf6 0x3826227864e9c0f 0x1a6c4c98dcf14e9 0x150c1fa847710e2)))))) (q (q (q (q (q (w 0x143436b81850a7e 0xc747004dcf8686 0xe1c1c28d329c03 0x37f61c18dfc9a67) (w 0x260a705c0a7018d 0xccc4f04297852e 0x383633280e493c3 0x7f2542c1a71509)) (q (w 0x17044074e0f8506 0xa8c4774e118d76 0x1b4c2148ae89c27 0x5e43864e158d2a) (w 0x1a6459f89828e1b 0xd6c575829d054e 0x333e0bc8cce967f 0x240c6138df718d1))) (q (q (w 0x385e0c286f31516 0x1f1a70ccbf710a9 0x1a1270dc2d105a6 0x11141da4e1d8b46) (w 0x38860c2853e9c3f 0x23ba711c60d0b05 0x22c14c4e258bbe 0x93e12781c69c4f)) (q (w 0x158a714c60d0c99 0x191a659c55f1966 0x58c30589511c4a 0xdec0e285629c4b) (w 0x2b64221864e9c57 0x157c34b829f06ea 0x2a7c56486670ac2 0x18646c14e2d8bae)))) (q (q (q (w 0x360e17887e68c33 0x1862712c5931c49 0x1866569832d11de 0x38b2717c0770319) (w 0x1b41d94e2d8b3e 0x38ce3288a649c63 0x38d64568e2d1149 0xd6a6e5c33b1b95)) (q (w 0x38b44604297852e 0x2e060b88b809c6f 0x388a564cac9053d 0xdd44ee4e23871e) (w 0x38a62218e2893bb 0x38e6305860d163d 0x8ca71dc5df0465 0xa845314345868a))) (q (q (w 0x298e0e78dfc8543 0x302623c58b188d 0x11042be4dfd888a 0x1acc3338c008afb) (w 0x38fe54282ca9c7b 0x240a720c0710269 0x309c6fb853f1516 0x1acc1fb88809c87)) (q (w 0x363e2fb8d8e9c8b 0x158a723c1a10595 0x2141bd813d0086 0x10602083fc86f7) (w 0x388a1fec59f1be1 0xfac3ec4df18b26 0x29d63778a749c47 0x1e262fc6fb18bd))))) (q (q (q (q (w 0x1a7c4904079800e 0x1961b080649243 0x3532069c2bf01a5 0x641854d4d86c2) (w 0x35962d88d648617 0x34ca6cac5b11b29 0x1bbc6e74d3386c2 0x363e2d98d8e9b9f)) (q (w 0x36f265ec1dd1979 0xd844684dbd8012 0x23462058d9686c3 0x34a687cb9f1a1d) (w 0xf6418540d388ca 0x146c2898c628617 0x39260bf8c269b2f 0x1adc35d86991c75))) (q (q (w 0x392e1998d4e9c77 0x393634b84d91919 0x251a6ebc5011bad 0x17d403249478b3e) (w 0x7546a64e4f8bf6 0x273e1a389ce9ca3 0xb3a729cd8d0c11 0x9c40f34e55834e)) (q (w 0x9c62c98df11c52 0x35aa6f8c0a71bf9 0x116c7134dfd8a36 0x24fe33a893e9c4f) (w 0x26dc5028a630d99 0x140429f4e5789de 0x110459c4e5989b2 0x153460b8c469673)))) (q (q (q (w 0x396e1cb8368982f 0xc9e1938b450465 0x67441b860b1559 0x5c1b64aad8332) (w 0x1ada5a2c01d0042 0x1dcc1c54e5d8cce 0x37a608d8de89cbf 0x22f2730c4ff1741)) (q (w 0x10446a64e638c7e 0x2ccc2048bba9ccb 0x386a733cd1d0a62 0x4240984e1b8352) (w 0x39a668989748213 0x2202735c3f31205 0x10c6164e6d8d2e 0x163c1bb89b51966))) (q (q (w 0x112429e4e6f8a9a 0x136c2718daa9ce3 0x165c37986849ce7 0x13bc3b04e758cee) (w 0x5dc3e14e7789ce 0x39ee30c89289cf3 0xac4569860f0c99 0x10c2414e7d813a)) (q (w 0x3a061c08a251cff 0x24b45458dd70a7d 0x260a741c8af0df2 0x3a0a4c1c35b053a) (w 0x242a742c8af09be 0x39f243fc69510fe 0x20dc471845b0b26 0x39ec4344e7d8fc6))))))))) (q (q (q (q (q (q (q (q (w 0x118c3898af69d0f 0x10cc03289b706c6 0xd8e27784350a62 0x2bda744c8210a61) (w 0x16f629485bd08c6 0x1fee2e0862b0ff5 0x3a2e26d84e318c5 0x3a3628580a702d9)) (q (w 0x3a3e2a6858f1369 0x3a462f1837d0ac9 0x390a749ce8f1149 0x136c3924e958df2) (w 0x303420d85888e4b 0x15340de8a249d2f 0x13cc2318afa9d33 0xc5418d874695f7))) (q (q (w 0x17cc69e8b429d37 0x43c122810f1a2a 0x34f62328d20848b 0x1cdc23289cb0e7d) (w 0x8fc17e81e11a42 0x268c1328029024a 0x258c67082e319e2 0x3a760878007056e)) (q (w 0x2db4531ca6312a5 0x216473b8e9f93d6 0x15a409881711d2a 0x11b40814ea1821e) (w 0xddc26f8c570906 0x3a742cd8ea09d47 0x3852750c56903da 0x136c2718d6b0686)))) (q (q (q (w 0x21a4371867b1cf6 0x7b474e880b1d42 0xcdc69e4ea18ad2 0x1c6408b6d091e) (w 0x43c74f4d3d821e 0x3a8417c4e9f89de 0x28412c80be9d43 0x39d47504ea58676)) (q (w 0x1fd45e58d209d43 0x1b242f2805304d2 0xcec4e282e11656 0x1a1c0f682970666) (w 0xc4c35b86bb05f2 0x1f9c00389a31ab6 0x318a14bc7eb056e 0x356c6138e591516))) (q (q (w 0x3aa637c8ea78a3e 0x137c73d82971005 0x1f9c2b4851f0df2 0x17a463142979d42) (w 0x15fc2c0838f03c6 0x1a6434b86c70be6 0x1aec72e865f0d0e 0x382a2f4c59b0d6e)) (q (w 0x10c43e182ab0116 0x14a4631817102ee 0x131c26d84e30a5a 0x17a63f984ef0bd2) (w 0x2cd4755ce8f0fe9 0x258c0cf85e90fd2 0x1fac14b89a30626 0x38547454ead9d42))))) (q (q (q (q (w 0x19ec745c3431cf6 0x3a843f38ead1006 0x13bc4788e569d5b 0x3abe02b84929caf) (w 0x36f2758c11305c6 0x1d1c3a187110e72 0x1fa42cd8e57066e 0x1fd45e58eb1166a)) (q (w 0x200c2778aa11d1e 0x268c11f8ead0dc6 0xa5c3f98963033e 0xadc3fc80070ad2) (w 0x1fd214bcea10fd6 0x1fa415b863f1496 0xa5c37987eb05e6 0x6a443a42979d42))) (q (q (w 0x74010836690eb 0x36f61c0837d07c2 0x19272bc3e90c69 0x11842474ea180a2) (w 0x39060868e409d5b 0x254c20884631775 0x13bc249870d091e 0x6a40d0800a8823)) (q (w 0x3ace07882968017 0x43c5b68eaf1a79 0x3a560c28e949a7b 0x3a5442c859b1d3d) (w 0x3abe73a8eb305f2 0x2e00382b70015 0x123c24884ed1d41 0x1c0928d289d43)))) (q (q (q (w 0x340e28d8d029d6b 0x3acc4058eaf1d0d 0x35ac28d87609d0f 0x15a474384db09c6) (w 0x1d867598eaf10d2 0x3a1e26d84e31ad5 0x13cc75bc463091d 0x1d8475487f29d73)) (q (w 0x67c0d48eaa9d77 0x36062328d809d57 0xd8c3b7814d0b79 0x360407a87090e26) (w 0x1c2b482b71d62 0x3aec3fe84ef0ff2 0x1d8414b87eb1006 0x160c1d5829a852f))) (q (q (w 0x78c307819f0c9a 0xcb41928ad30596 0x1f9c15685e90626 0xadc17c86f70b26) (w 0x200c75d851f052e 0x78e73a87610fd6 0x271214bc14b1361 0x25d214dc33703a2)) (q (w 0x1b8c745436389a2 0x1d842f4c67b0fce 0x3f43e0460f83c6 0xca40054e8b81f2) (w 0x1adc0d38d810d0e 0xc4c18a87a109ce 0x268c37c82f10736 0x1ec43d4879d12c6)))))) (q (q (q (q (q (w 0x3aee178860e8653 0xfcc00e8e6f1c99 0x3aec37c85451032 0x39c26f813b0652) (w 0xca630780fd01f2 0x1be444288191b79 0x2b442358c2d09be 0xca6307832902fe)) (q (w 0x1be41cd8e6b0a89 0xca430784df130e 0x2f2413287488653 0x44467a8b2b1b02) (w 0xadc59a8a8508ca 0x39ae4b189a3047e 0xc5473582f11081 0x39c74589a30096))) (q (q (w 0x2daa745c8a9000e 0xadc73581138226 0x122438886be96d7 0x2a841708b2b03aa) (w 0x2dac19a8cb702a2 0xadc4b18b35034e 0x1b2c24486be9cd7 0xcd4348815105c2)) (q (w 0xadc0898a850e22 0xa3c04487d282a3 0x1c73582c903fa 0x1b417888411152) (w 0x3a4a244c17d027a 0x122416589b1033e 0x3a2c15b82f11082 0x397c2484489915a)))) (q (q (q (w 0x118474d84071b52 0x136c271847f1a62 0xcdc4548d3906f2 0x360235fc2b705c2) (w 0x2c3a484651792 0xbc442089b10342 0xcd401286bf0596 0x45c17087c1066e)) (q (w 0x22a42b48489020a 0xc22244ce8b056e 0x5f474584890236 0x183c19488591166) (w 0xca61b389a68613 0x5c01083e106d6 0x137c4b04489803a 0x5fe0bf86bf8dea))) (q (q (w 0x26026d4c60f0612 0x386c4098e5f81ce 0x1ab63a486ac9d17 0x1aec34c85df1b95) (w 0x3d43884dcb8d6e 0x3a6c5b58e9381da 0xadc08988a9062a 0x175c6234b6b8536)) (q (w 0xb2c4d8819f114a 0xadc178884116d6 0x22cc5b5c60f000e 0x183a623c3091b52) (w 0xc24623885902fe 0x3a4e7498e9a988f 0x11f275dc2b71361 0x5846574ebd88d6))))) (q (q (q (q (w 0x5862eb83770b3e 0x220275fc0f51795 0xaec3ec4ec189b6 0xc4c1658ec385a2) (w 0x1d7c2e083ed1736 0x3b164ef81a91782 0x3b1e26d846b08f5 0x2e8427185e31215)) (q (w 0xb8c0828adf0a36 0x3b1c0be82b703ae 0x3b1445d82a306ee 0x3e43d84ec9905a) (w 0x3b3618d821e9d97 0x5d4767c0f11ba9 0x6d2769c7fd1da3 0x294498402d805a))) (q (q (w 0x318c26d89289263 0x1f9c309861115a6 0x3b546cb86d69dab 0x365e60283431da2) (w 0x144c49489770dad 0x30146d58e7312ef 0x2c1a76ac3431976 0x1a544948a9f09b6)) (q (w 0x5845834ed7980a 0x268c63e80e70a26 0x3b1476b831315a6 0x4141a18cbb180a) (w 0x31f615b81d705c6 0x31f46cd84db12ed 0x5f460282f11daa 0x201a4bbc3431976)))) (q (q (q (w 0x207c4ef8c7d9b06 0x136c763887b06de 0x32ec4bb83e11046 0x30146cb81270686) (w 0x25de2c98aac90f7 0x21ec6cbc6bd1c4a 0x59425f81449db3 0x3e41b380ab02da)) (q (w 0x3b6e23d8c6b08fa 0x5a40b2842b0a39 0x175c2c58c169dbb 0x3b7e0718164982f) (w 0x73c17181051db6 0x80c2474ee18502 0x43470c4203920a 0x3b8e078813101e2))) (q (q (w 0xd6c5608ac91181 0x353c17183330916 0x200c0be82b703ae 0x214441b88cd1d9e) (w 0x3b9e0ba8dd49dcb 0x2b4c12e81751dc5 0x223c46d88370626 0x397e72f880e9dc7)) (q (w 0x36b2774c2e91015 0x202c6b582330a26 0x32ec195832d064a 0x2f644b44eeb8686) (w 0x32c42f9876b0dae 0x6ac2aa80b1161a 0x152400381d71782 0x5dc1738ed50ed7))))))) (q (q (q (q (q (q (w 0x34046cd8d6b07c2 0x3b5c26384db0b82 0x3bac4948b9b1312 0xd0c6028d971976) (w 0x5c43b5884a92d3 0x15442f68c6105ce 0x231c2e08939098e 0x5f4295476b8cf6)) (q (w 0x34d4082810f15be 0xa8c173884b03ae 0x17cc463876b1176 0x146c70a86d70cf6) (w 0x2e6c26d84e31742 0x218c416832b1272 0x21a23b5c34312d2 0x43c3864cb185d2))) (q (q (w 0x1f8c65888031daf 0xcac173879f10a2 0x32c446c4eeb90d2 0x2b046c2869f1ae2) (w 0xccc173885103ae 0x15926c2c8691dd6 0x361471b4c0b9816 0x3616434832b106e)) (q (w 0x200c087870d1cf9 0x3614466885105d2 0x36163b5886905ce 0x4e19688ef0025) (w 0x1f5271bced10fd1 0x40c2404e7d8876 0x8400b801d06d6 0x3bae2f18dbd07c2)))) (q (q (q (w 0xd1e34a8347060d 0x1c2a776c5a70d09 0xcd43a18bb700e6 0x33d4089829b047a) (w 0x35d46bb89c503f2 0x6a400382b703ae 0x3bc6078863e9ddf 0xadc6bb8bfd1361)) (q (w 0x1e4434b8dbc97fb 0x1a5c5d04791985e 0x22041fd84829de7 0x314a77ac6951216) (w 0x386250bc1d7142e 0x229a0c8c0f10322 0x210445288a91dde 0x44c7494eef90b2))) (q (q (w 0x3bde15b829b12c6 0x2b4c0c8c25d0321 0x21cc40f88b70626 0x175c2cf8e3c9df3) (w 0x110c3254e3d865a 0x136c2718d310c2a 0x175c1a88ad31c7a 0x15443148e351036)) (q (w 0x35fc24046159036 0xa7c6ec4d7f8aca 0x1fca14fc32515a6 0x1b5c27382e91ae2) (w 0x136c4538d310c22 0x206c49c83c91b2e 0x1e7a1e4cc051082 0x206c0b987d30676))))) (q (q (q (q (w 0x18a41958e349b2f 0x36b26ecc5511036 0x356c2a04dad8a36 0x25ec34b82e918c6) (w 0x137c1958a9d0bba 0x28460b88a108a83 0x38d626f896115a2 0x19a4195898111b9)) (q (w 0x43c71a48dd92f6 0x137c4bd86690a82 0x26065698e3a8a83 0x19a435b83130169) (w 0xbc43f9885908fa 0xc4c6cb81309c6b 0x2604110810f1346 0x38d407388591036))) (q (q (w 0x38d617382f10fe6 0x4c271dc3431975 0x2e060878ce11702 0x38f626d84e31a61) (w 0xd046504efb8f22 0x152469082e29943 0x12041b785550cb2 0x39c07780e9024a)) (q (w 0x3bf60878131026a 0x2c46f382bd1a45 0x2f040d582e319ea 0x31e277fc1d70a92) (w 0xddc7634f0189ce 0x242c2f18d311e07 0x2b7a782c8b31c7a 0xb8c0828d5b0a36)))) (q (q (q (w 0x75c40d82b71ad2 0x3c262f98cb89e0f 0xba43f9810f1a6a 0x229c0eb8f0710b2) (w 0x3c144208e150cf6 0x22cc151881b1c26 0x3c1e0c488f29e0b 0x2d43f48d770fe9)) (q (w 0x17a43fb4f0b8626 0x26ac2e08f0b016a 0x17a626f895f0626 0x69477fc10f1dfd) (w 0x236473d885d1782 0x214c41c885b10c6 0x1a7c2f4885f1016 0x24e44d585c10d7a))) (q (q (w 0x137c34a8e451e0e 0x212c43a88ba8bd3 0x841b589a69e0f 0x21e46de83e1002e) (w 0x178c26f839b09fe 0x75c51148799356 0x3c362358c569e17 0x24e44d588791dd6)) (q (w 0xd9c23d487989be 0xfcc1f0801d1e1f 0x393433480fd01f2 0x62464688850a8a) (w 0x3bcc4404c8d89be 0x22ec0788e1a9c9b 0x25ec1fc85789de7 0x393477988630656)))))) (q (q (q (q (q (w 0x3bce26f884b0ffa 0x2e825c3cb871101 0x6242a283f31e1a 0x6444314f1189be) (w 0x1adc0ad831315a6 0x220c42584df0d2e 0x35fa789c82d119e 0xcb419586670cd2)) (q (w 0x36f42f18a9d0d66 0x137c3fe8f131742 0x2b4c0c88868953b 0x137c35b815b0626) (w 0x64641b888f11b6 0x15f2789c1891031 0x18746504f1589be 0x202c6b488229943))) (q (q (w 0x32845698b21100e 0x257c34f89391e26 0x2c862848beb09be 0x5b40b580dd0289) (w 0x614285833b015e 0xf64196832515a6 0xe742c440af905a 0x315a0f2c61b03ca)) (q (w 0x2bc1cec6b70cd2 0x3b43ec40af89be 0x15242aa89a30162 0x236473d87f717d7) (w 0x1af434f87f50fce 0xf8c4af83130b82 0x26ac34a84df1102 0x2a2c5088ef492bf)))) (q (q (q (w 0x1a5426f8881021e 0x39144c7495f92be 0x36ca4c7c4df0d2a 0x43c5a18a610666) (w 0x2846220853a9357 0x40a650c6630901 0x3c4c6464ef581aa 0x113429d4f1789be)) (q (w 0x11f41898ce49e33 0x31944d34ce58d6e 0x319626f8dbd1dd6 0x2af2775c3e106d5) (w 0x139c2494abd888e 0x21624d5c10f1356 0x36b41a243c98792 0xccc2bd43459976))) (q (q (w 0x32ee0038ef68af7 0x5b26d6cc47114d 0x25d225fc165097e 0x18a46c24f1b84d2) (w 0x2db416d8ee09b0b 0xa0614081cf140a 0xd216dc1750fed 0xac4053864b0bbe)) (q (w 0x3b8663187c30c1a 0x357a78ec4d10a65 0x3b544284f1f81de 0x11b461d4ed5900e) (w 0x414790c47d027a 0xc4c4d1820301ce 0x80e0be8d391b96 0x3c8e15880891c15))))) (q (q (q (q (w 0x14b422181770f92 0x5f410184c71ce6 0x3c9627788071c6e 0x20e2793c1750fd1) (w 0x3482792ced51e4a 0x15c19b80ef0ada 0x32040988b6d12a6 0x1fa408789eb02ea)) (q (w 0x13bc7928d8105d2 0x3842792c83b1daa 0x347429687d9098e 0xc4c59a8d810296) (w 0x2c7c18582708fb3 0x5f46e584db09c6 0x3b6441b88cd03c6 0x44c18987d909ce))) (q (q (w 0x2e7c15b8b591362 0x9c67928d850352 0x9c4185c2c71b09 0xadc65d89b084e3) (w 0x1f660d484ef086a 0x10425accd391e41 0x36162778435021e 0x120c08d811706cd)) (q (w 0x3b7a708cd3916b2 0x4e43e78edb0156 0x8ac19f8e1101f2 0x5f469c880b1302) (w 0x2f043fb40ab85d2 0x318c5f981e5034a 0x17743d586cb0f7e 0x3ec0808b330b82)))) (q (q (q (w 0x397432f86870d2e 0x25ec46e83270d76 0x1fac3f3832b065e 0x14b42638d850156) (w 0x325c3148d1d0a62 0x1f2a09cc4ef086a 0x35ac21881771e46 0x131c26d84e30a52)) (q (w 0x2ae0b882e90156 0x1fac0f18d7110b9 0x26060ba87e6865f 0x1e7c0eb83331409) (w 0x5dc77087c305b6 0x14a4218817502e2 0x372c26384db09c6 0x2ac197832b1302))) (q (q (w 0x13bc35e813902e2 0x333a055cf250fb2 0x5d43f541399e3e 0x2ae0558270865f) (w 0x23044b48e2510f5 0x80c3fa4271903e 0x21cc40f86291b0a 0x14b426385311a3a)) (q (w 0x29c5834d8589de 0x22426d84e3018e 0x1f5410182b108b6 0x207c0ba81770fea) (w 0x210c6c2817109de 0x399c4f5420384e2 0x1fd408784ef0e1a 0x210c43988b705d2)))))))) (q (q (q (q (q (q (q (w 0xba43fa4d858c52 0x80c42d8d8502ea 0x229a055c0ab04e2 0x38941e482039d8a) (w 0x9c645288411036 0x18a41638b6b1ddd 0xf2605582711166 0xac422d81811c15)) (q (w 0x1dc46e87d31c7a 0x4c409a80e700da 0xccc2f98d1496d7 0x177c22d879f0c96) (w 0x5cc6cb87d30552 0xba43f9810f16d6 0x21041e488590656 0x2ac13888b3114a))) (q (q (w 0x9c62f98dda8157 0x35fa154c5931c51 0xcb419583c986ee 0x30bc4b586670cd2) (w 0x112c13c45df8bae 0x1fa43e482b1014e 0x14b40b8817502ee 0x13bc2ef84c71ce6)) (q (w 0x3b924b5c0ab1daa 0xa7c564864f0b16 0x175c76c8837163e 0x2dae2ef84e309b6) (w 0x10c45b5876b10d1 0x131c314852d0a66 0x305c43d4b6b8bbe 0x233243dc5d712b6)))) (q (q (q (w 0xa7c71c835b1c96 0x1f8c05c844b0c96 0x21ec41b8b1f02ee 0x138c26d85d70c52) (w 0x112e5b581710bbe 0xc2c225896910d1 0x360419a8e3e8617 0x2a12225c2b70226)) (q (w 0x112c16581131732 0x112e21a82b71b02 0x325c277887b8626 0x6c0bb802292d3) (w 0xac4564801f002a 0x1a1c36385f30c96 0x13bc2eb8969153e 0x31412a803496d7))) (q (q (w 0x202c14f8d6a84ab 0x302c405429f8656 0x17cc3258ac9032e 0x199c33586870d8e) (w 0x136c2eb829f153e 0x14a42188b6b09c6 0x13bc2ef84c70a5a 0xa7e055896b0616)) (q (w 0xa7c0558dd90c29 0x39ec5f588448157 0x210c40388511072 0x17b41f185c10626) (w 0x39c650429f84ae 0xc2e47789a3186e 0x18d456780890185 0x17cc31182750fea))))) (q (q (q (q (w 0xc2c77c8ad31cf6 0x3c1c43a881f1182 0x100c1fb85c10626 0x9d612b85ed07f6) (w 0x30dc185c66308f5 0x177e434880b11de 0x177c2f98da30c69 0x202c4348e7b10ba)) (q (w 0xa7c13a886310b6 0x95c2f683fb0b82 0xa7e5758c0684eb 0xc9456981770f92) (w 0x1f2a2efc171100e 0xc945698177053e 0x604062429f9016 0x1f2430acaeb014a))) (q (q (w 0x212c4f9832515a6 0x1f2a4b5c4ef100e 0x27cc1928ad30c2a 0x25ac4b488631016) (w 0x95c2f6840307ee 0xa7a30ac27509de 0x18540b885df12d2 0x17b41fb840304ea)) (q (w 0x3a2c434425784ae 0x36aa13ac8c110a2 0x2d746b5429f96ba 0x13bc64b829f10f6) (w 0x1acc334869704ea 0x95e18982571216 0x283c09880ef17d1 0xcac12b429f821e)))) (q (q (q (w 0x61c01a42578156 0x10c4201caeb0152 0xf3c4f985310f92 0x111401a45df900e) (w 0x1f2430acaeb0152 0x78c2ef817102ee 0x29941968ad3108a 0x13bc1e788071096)) (q (w 0x78c20187ca8bbf 0x10c421d832d15a6 0x14c4431880b11aa 0x13bc36385df12d2) (w 0x1a54189866904ea 0xf3c44086870d32 0x5dc30a87ca8807 0x21ec405832d15a6))) (q (q (w 0x325c2ef840302e2 0x19a4189827509de 0x220434a86990d0e 0x2ac12b832b079e) (w 0xd0430e8cb884af 0x2bac054803484eb 0x5dc21887c90683 0x28e4296852902e2)) (q (w 0xc941968ad304ea 0x131c24288071ce6 0x18646cd427589c6 0xf846b58b1f1d8a) (w 0x187436b4403960e 0x177e1968ad311de 0x177c40f8ebb1015 0x97468746158626)))))) (q (q (q (q (q (w 0x26c456986590572 0x223c43488e30352 0x100c30a88c1106e 0x13bc27684e90626) (w 0x146c30a487b89ce 0x230475d88688c2b 0x100e18984030c2a 0x26c443a86550e29)) (q (w 0x18565838ba11ad6 0xcb4192834115a5 0x10ec3e5880b0683 0x1854225843110c6) (w 0x14a40b88403192e 0xcac189887b0a5a 0x131c26d84e304ea 0x2dd212bc0ab04ae))) (q (q (w 0x6045a3440382e2 0x14cc218843b0f92 0x17b412682590806 0x24a41ff84c71ce6) (w 0x260a30ac84b12b6 0x5dc4f94715830e 0x212c40387150f92 0x1fa40ba8efc90f7)) (q (w 0x1b1c199826d10f6 0x170433486870d96 0x210c41d86bb0d6e 0x121430a8a3910a2) (w 0x25ae1a580c690f7 0x2b2659f80a70112 0x10c40ba87c90fd2 0x14b4294817102ee)))) (q (q (q (w 0x28e443d84c71ce6 0x185624288070c2a 0x236243dce5f1c35 0x23740738ee705d2) (w 0x1704334887b10d2 0x24a435d86b71182 0xd0c6304b478d3e 0x5c44ad85ed16d7)) (q (w 0x1f8c564880296eb 0x238c58f843b02ea 0x5c42188b75106e 0x2f62564c52d0a52) (w 0x2ee41f28d370ece 0x6a43e3880f173e 0xd0c0be835a96eb 0x9345f5c2f91733))) (q (q (w 0x301e340895b0bda 0x7f459f806d12d5 0x1f8c31880a70302 0x21a40d4843b16ea) (w 0x230441b88e3163e 0x25ae59d8431180e 0x2cd259dc24d1731 0x230443482b7052e)) (q (w 0x2b244b58533180e 0x2d1c27184db098e 0x5d446c42978c2a 0x1a7c296896b85d2) (w 0x2e3a564c2c7098e 0x19ec16b85ad08f2 0x121436b8b6f0cca 0x256c2f682530d02))))) (q (q (q (q (w 0x14cc218834309c6 0x2daa5c7c4e7098e 0x256c2f68b8f02e2 0x2d1c14b8ac909c6) (w 0x3bc3854b6b8c2a 0x34dc5958a0f1dce 0x60459f84370666 0x30f40ba87e30a66)) (q (w 0x223c47182e911b2 0x131c5b588db106e 0xa5c34f8ac9058e 0x14ca14bc615168e) (w 0x1f1c0a5852d16ea 0x1c540f14a0f90ea 0x29944f988b50faa 0x13bc35e881f1176))) (q (q (w 0x1f2a564c6b70d0e 0x23544f981e30e2a 0x2b2443d88631016 0x19a435d85c10d7a) (w 0x13bc36583330d8e 0x11ea38ac6b70d0e 0x5c463085ed07f2 0x13bc36583330e2a)) (q (w 0x1adc34386690d76 0x1ff44f987c28e2b 0x1f9a564c4ef1baa 0x2b240c089831dce) (w 0x12041298c1e9593 0x14740b54b479696 0x8cc2f68273079e 0x5c44c08c6106b6)))) (q (q (q (w 0x39c07d8ac9028a 0xba43658333168e 0x1a1c34c86970e2a 0x121435d86b70cd2) (w 0xa5c27786bd0c2a 0x17b2139c0ab04ae 0x2cfc3e5451d98c2 0x1c56431880b0876)) (q (w 0x207c45d8b3f1cf9 0x1c560b887150fb2 0x6a41f28c4110c5 0x1f6647885570aaa) (w 0x1f6445d84371881 0x1ad42e085ed046a 0x262c47886870ca2 0x13bc21a8c970d96))) (q (q (w 0x2b260ba87fc8fb3 0x14a43ec83330e29 0x39e238ac4ef0a5a 0x5d463147d982ea) (w 0x1ad412c80c5014e 0xd2c19d86cb0d0e 0x26043ec8b3f0666 0x14a40b8843105d2)) (q (w 0x136c27187150a5a 0x13bc30a8273098e 0x95e0558257052e 0x155c2aa81ab17b1) (w 0x1dc40db89b70cae 0x2ccc317877b0ece 0x2ffc27785311a3a 0x9ce6fc83b2836f))))))) (q (q (w 0xa5e5ae808908c2 0x28543318a371345 0x8dc4dc84808c2b 0x18d46d5829108d6) (w 0x1d5430a85f30c3a 0x132c21d8af706ee 0x211c41d852d0a62 0x170412e88071c26)) (w 0x12ec90b0bc6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8412530502476195242009),(3,67),(5,2150150837085292667578302660231172),(6,127008023134415),(7,1805979735667294212),(9,9408979023553701060770),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(22,10773348923201055662093),(26,62871669684270893737582734),(29,15369732311),(30,66800826099900788803485832),(32,13221855373),(34,7342691439533838475398),(48,999908529421893767),(50,3763487110841554223108),(60,885524789128048197636),(72,1108007568822427798),(78,9335137996363196022929),(79,9150553446643296927864),(81,539804728798110070748749037703),(85,9445872508951200071767),(87,77380587588827383965802608),(88,6912925703),(90,4026966041),(91,56631425687559),(92,1144011620587798544),(93,9408947495606255190178),(103,698225990771489792647470661644),(105,47830500802579),(112,12081062043),(113,14161494171),(123,29140413874201),(132,391830761445163027),(137,47832111587335),(138,212945636320730506980732485636),(146,47830433603591),(156,1012664271796597448567504953361),(168,172882219891460233667604993392690105303044),(169,1135030266031128724),(171,9445818463007429755049),(173,1139548159779504309),(174,9445881522748665594029),(175,119989097627484737488863255),(176,139104396026004),(177,1148550411634221218),(183,7933032305682778628231),(191,139104395993241),(198,13745237663752),(199,1153054010859307153),(200,5192925808548567077751486390018073),(201,56631426015279),(202,2679109),(217,10773132750418941878293),(218,10773348923201055662084),(219,1416251146181772037899722957087933397282922528),(227,810742502202318980),(228,1026915284316102788),(229,1026919682362613892),(230,1026919682631049348),(240,10847144907794660253702),(241,9372085527155850805335),(242,9076838540037728886919),(243,95668787273862),(244,126455515512999),(245,126455112851590),(255,2150098843603384418182525842767876),(257,5172640916112553584628192220979241),(260,262474118076930293647676858374),(263,125908847050900),(264,130857387729111),(266,17114800360),(269,8560320698774741164228),(271,4649056922774018572332),(275,62128782958640),(278,15089828501747421822980),(280,109408320004134),(281,102266259734690),(285,454889953395154949),(290,8560329651539981877273),(292,8892402627796626940069),(295,851279296895164548),(298,62871669742819887916654734),(299,633901773084929522338835996759),(301,1148541614803345562),(302,191585238111937071379595378405445356905885607393558560),(303,62127776063527),(307,3355828239),(309,14765629588),(312,1153061707037786223),(313,7674728314963237724242),(314,633901772826517479318333612072),(315,1153024870445277344),(316,7674638256168789745806),(320,21742290195914526257778030565717635735259401928791),(330,51682885287961),(331,626460531585070239686293438551),(332,7674633757517434462344),(333,69822545518633),(335,2150158273491163044391432034189337),(336,8892267488468502978696),(337,140204712960173),(338,108864805150729),(340,1153054011261837488),(343,77380144857964063808102545),(345,74357719601440902301278233),(354,102266662445202),(361,1153060607592603709),(364,549493036112404519),(365,1035911484024823841),(384,53881573187643),(385,2150158270771006118243477641109550),(387,77380587633858430155210914),(388,76776124679021165869269079),(389,16577691844),(390,1144046262788087982),(391,6308945987),(401,103915996954786),(403,77380587498728999716487330),(404,76472860071303456587038852),(407,810731502320386081),(413,12819202210),(416,626460531658893264570501300369),(418,9445881516149313994914),(419,9445881522747256332450),(430,80273342496835),(432,17614360255194815450199064448174727207),(433,2150175606465544500002193808932908),(434,216060880781411),(435,887298196832829572),(436,896305396087570564),(437,950348591616016516),(438,124804368744580),(440,178125984538628),(445,70126147164335738092437637),(452,1468220762757849094),(453,1468229558850871302),(461,1139534415682830489),(462,1153060608197492924),(464,1035945575865442438),(478,129757943210148),(481,70126147164355531113824388),(484,584376917884791655968179323048),(486,15053020595190753755202),(488,923326993851793540),(490,563000535117430806),(491,932334193106534532),(493,563003284902903825),(494,986377388634980484),(495,1012666085185398941849200246788),(496,119860593524899),(499,563017031214809165),(505,140754468610253),(508,1153060606586691772),(510,132506520756388),(512,1035950524204638342),(513,1153061704957296673),(520,172882053737953332913438674053905055424534),(523,38387453479846891496267846),(524,14765711556),(538,8523702366),(543,1013430876867526816),(549,38386863152499789184540713),(563,1751949738842415122),(571,1153061706366836926),(580,1139534415414280396),(586,1004350551162929174),(587,1153061708312854623),(589,122060220711062),(592,1157509226941284488),(597,441403896880578610),(600,981902380337037398),(607,986392782737424526),(608,15101255815),(609,139105066508434),(636,2150173131189928839054456693186604),(637,77078356138423477673042082),(654,77380107959970117470109856),(661,1148557005348339736),(663,436900847076114449),(667,77380144857966263972266129),(672,77380587593328781616218199),(677,213861857525859),(679,15436906723),(686,77380587539282837779161236),(697,8043748802220791185540),(700,16846127300),(701,1153061699789250623),(702,140752589652175),(705,1071984270166769830),(707,1148557009912176828),(712,1153058410315260135),(727,572025878461669447),(732,59849059631501881341321236),(733,572025877991931983),(734,555394991147974567026202939902962109530118),(735,391858250309730311),(744,13429734148748914294828),(745,901257829432690471489281269780),(746,13429788191944442740780),(751,77380661434346624461021346),(755,131957302001805),(756,633902378470248623925267595351),(757,1135039063399366828),(758,1080994217999302828),(759,1135039063399170220),(760,1135037413527748780),(769,12064648055249806393410),(770,13503521126143398363182),(771,13503584177088541343790),(772,13503584176538181550126),(775,1139537711398584407),(780,1148557008704086178),(783,1144046262788341966),(784,1144046262788341934),(785,131957436235919),(786,1144046262788145326),(787,1144045712428351662),(799,454892702778335252),(846,1148555905367113890),(848,4612240016713468903485),(854,277332120402588641210264829996),(863,139104395993248),(871,127558718456006),(875,1153061708313116862),(876,125355601207437),(882,1044962120297414791),(897,140754603065569),(898,1751936540138848260),(899,53332622934041),(900,1769950938648330244),(901,1787965337157812228),(902,436871705521209361),(903,1751958533056086060),(904,1823994134176776196),(905,1842008532686258180),(909,3318025),(911,56631627382820),(912,1108003719927685270),(913,2271899778577775274351287710793772),(914,1139547059999326328),(915,25994340200031293565616132),(916,1765480327390117934),(920,3252517),(922,3350821),(924,3252519),(925,3285287),(927,1769972931565568044),(928,14352044320389790793794),(929,1783483730447679532),(930,14499618272979467206722),(931,1819512527466643500),(932,1842030525603495980),(936,9408979023553701462238),(938,3350833),(941,8892375587506359509128),(943,463926292795170823),(944,9335092931777203462169),(946,29017208394613598147706884),(947,3252549),(948,3318085),(949,77380661434286143938682932),(950,67627347927078),(952,3252551),(953,3318087),(955,14794766178158820032578),(956,14942340130748496445506),(957,14610298737421724516418),(958,1824007332880343058),(959,1801489334743490578),(960,1837518131762454546),(961,1148557009375109293),(964,3318097),(966,224307217989731),(967,138554573168781),(968,77380587593330983257620649),(969,563017029805285453),(970,3187055),(971,8117513257767505510534),(972,1153025970829394065),(973,1153060609606778989),(974,80273342496875),(975,1153054008510218385),(976,756685010740740136),(977,1026900988382969956),(978,1134987379439861884),(979,572024229194244175),(980,1143994578694602878),(981,572024229395554336),(984,1080944183911415920),(986,1652857348336697348),(987,963850593599782998),(990,1035908187637710950),(991,684627416702812184),(992,1008886589873487968),(994,14429618309),(995,486444288650321940),(998,70126147096801536703266948),(999,810728206269186100),(1004,83572548182049),(1005,572019281996005414),(1010,16912310364),(1014,1085495068646211720),(1015,8449491560009442959410),(1021,626464157735029014700755763281),(1026,9999654948),(1028,136904097587350),(1030,10000244789),(1031,486444289657053225),(1033,454900949786730537),(1034,761196308224721044),(1036,1153045214430617760),(1038,1130538761300140182),(1040,4685909891720273322016),(1042,4686036006804967399511),(1044,14647106643978392584196),(1045,127008022667411),(1048,572025879535558743),(1050,68726724984891),(1054,1139534411655708806),(1060,1080924390957080656),(1066,2150098844208105591415721020260358),(1072,88255274414892394825711620),(1078,132506520920200),(1080,1117012568181407864),(1082,486444289120182313),(1083,15369183379),(1084,1148557008570163406),(1085,633901772789718533778008612905),(1086,1085495068646228164),(1087,1153061709319733421),(1088,77380587633869427754893516),(1090,9445872508401713160340),(1092,1116972980930379896),(1094,756688860038086696),(1096,14899929223),(1101,1085494518890414276),(1109,8855450585157538005104),(1116,1819512526996881452),(1122,9150666052578913353831),(1128,572019280922157135),(1130,8855473082259450224692),(1132,684616420914790424),(1134,9445872497403442135141),(1141,463924093772251215),(1142,69827377741886),(1143,140200551743650),(1144,69825297276990),(1145,1148541614803255456),(1146,1148536116574019782),(1147,56629546762262),(1148,22542538678277),(1149,172881056695185275556332245608118544809988),(1150,572025879736934462),(1151,8254898198),(1152,1148550411634450594),(1153,1013432525396541492),(1154,51682885394454),(1155,508929300297359377),(1156,4161183766),(1157,1153061709319864540),(1158,1148539965200285846),(1159,17114521753),(1160,84122774044758),(1161,123709488226454),(1162,14094073989),(1163,14094344325),(1164,633902075796053850299794063534),(1165,26391030702085),(1166,8707854078280270315544),(1167,1148557009912430812),(1168,76471790025011701868167220),(1169,141303955292256),(1170,138549270642784),(1171,60480052568134),(1172,140204712886460),(1173,120960373399705),(1174,136350247354464),(1175,67623992074260),(1176,77077913186856835860447377),(1177,12950091770787864870978),(1178,10268639272),(1179,56631627472937),(1180,140204712886453),(1181,1148541614937571488),(1182,17114603740),(1183,140204713124072),(1184,9999712309),(1185,8560172009060684734484),(1186,141295700902008),(1187,1139543212245663940),(1188,1062975421309026473),(1189,9076843046387410722982),(1190,127008023134358),(1191,8053391384),(1192,1148557009375518910),(1193,572017632124526614),(1194,968383332164452484),(1195,12147032088),(1196,15101214925),(1197,1153061709319864508),(1198,13503584177088541343783),(1199,633902378470248623925267464279),(1200,1153054010859290784),(1201,3557064724),(1202,132506520838351),(1203,136905774579798),(1204,6973441270347039416361),(1205,6678288876412137275425),(1206,98966314582056),(1207,10268082216),(1208,1143998427991883828),(1209,1080948033208582196),(1210,262470492037476332793191841836),(1211,132506654630014),(1212,896315842521899142),(1213,1153060609606779061),(1214,14765711508),(1215,140202833264782),(1216,89620399005729),(1217,633901772789628505770020831377),(1218,135254360342663),(1219,810736453881167924),(1220,140203907317905),(1221,69825498669118),(1222,9335052421375286984858),(1223,77380661434356521475252377),(1224,572019281996005438),(1225,1153045214363123867),(1226,1144045712428294318),(1227,77380144857964063808397509),(1228,9445746390018014355616),(1229,619045284351777161356501991558),(1230,68727664771125),(1231,68727664812085),(1232,15089936610131060293671),(1233,4026966036),(1234,9076816019291618558130),(1235,139103322128580),(1236,121504424476732),(1237,9445881440274957778969),(1238,135254830145686),(1239,69827377725500),(1240,454896551270432809),(1241,628941247698974383220416757902),(1242,127558718603428),(1243,572010484829143110),(1245,68725651243059),(1246,12818202662),(1247,13540387581146570522690),(1248,2271904730338006202848682145497134),(1249,950329346873811014),(1250,4161183782),(1251,9445881522749001547998),(1252,135254830145559),(1253,7181320242),(1254,76171182117838041390874820),(1255,631416523462150734003139920014),(1256,454892702644117542),(1257,76171182117838041390874757),(1258,563012082606932016),(1259,4026966052),(1260,563012082606768164),(1261,103912238432364),(1262,1139538264443338957),(1263,463926291520200745),(1264,1153018272368025661),(1265,47832916869145),(1266,68726255394893),(1267,572010485164728400),(1268,633901471333153050184327495884),(1269,572010484829044761),(1270,3557081110),(1271,563017031214399533),(1272,29139205824520),(1273,508960090515308561),(1274,1148550411634393254),(1275,83015275585556),(1276,563017029805252677),(1277,77682671415708311308050484),(1278,60480052248614),(1279,4612194984565687418948),(1280,15503966423),(1281,9335097462319832539309),(1282,69825297104934),(1283,47834259308569),(1284,83019436843078),(1285,122602056810528),(1286,7895855029175781105673),(1287,267425577441670138063428689961),(1288,1153045214564942031),(1289,83023127379993),(1290,9445881522749001547966),(1291,77078356174452266839121942),(1292,1085494518219407496),(1293,238708374114467845),(1294,62129655373895),(1295,1148555360644874430),(1296,47833453740054),(1297,47833453740057),(1298,1044961022799282309),(1299,563000534983155732),(1300,69827377766453),(1301,130306222432452),(1302,68723033915412),(1303,68723033915417),(1304,8389042201),(1305,121502545084448),(1306,29139205824534),(1308,9371909852130196578344),(1309,999887088206897294),(1310,563017031214735452),(1311,563017031214342189),(1312,8389042196),(1313,311992929939422362203222278210),(1314,67626274054214),(1315,67103426624814251081146510),(1316,8264789916147530276873),(1317,140754200355045),(1318,8560320698774472663204),(1319,1044961022799618212),(1320,14765162565),(1321,1044949475913932933),(1322,14430011540),(1323,4612194980714644938793),(1324,108312969494662),(1325,9445818464106941358256),(1326,74357129206533206764601396),(1327,60480052420678),(1328,495452589698629654),(1329,574473998380395573308752715798),(1330,572024230469492830),(1331,1121523316177813670),(1332,138546988802140),(1333,9076811512392852299974),(1334,1108009218089869510),(1335,1108003719121903763),(1336,2028404386586195586886435954900998),(1337,103915996954748),(1338,140204511772897),(1339,60480052568102),(1340,1117025213370474616),(1341,314470321470415540720478142508),(1342,1148555360443678942),(1343,572019281391763503),(1344,60480052314153),(1345,572019281995808809),(1346,2576128482901506729126833940480006),(1347,136350717378613),(1348,1153045214430601376),(1349,1153060607928934560),(1350,1062975421309026341),(1351,1153060609606516845),(1352,69827377872990),(1353,1153045214095081632),(1354,98967322140813),(1355,563017031214735420),(1356,13154549853),(1357,9076843046387409543207),(1358,42540427909027469967657221117092692055),(1359,9445872513900143747260),(1360,69825297096763),(1361,9076843046387410083975),(1362,115461875736729),(1363,572025879736934494),(1364,8781690634858913120422),(1365,118210654806169),(1366,1085495069048594558),(1367,1013430327111630998),(1368,69827377856604),(1369,138553499295951),(1370,9372026932528314458153),(1371,118203875909655),(1372,9445881521099733713007),(1373,572019281995890736),(1374,1153054010859184288),(1375,572019282331623472),(1376,56631627399206),(1377,626464157735029014700822872144),(1378,8855121781692070961176),(1379,1071978770998018193),(1380,1080947480969617441),(1381,8855473062466562695209),(1382,307042076661112988414421516332),(1383,8855464055267173736489),(1384,139103322128532),(1385,139100905914530),(1386,69827377872958),(1387,114362363740231),(1388,981897982156251301),(1389,9445881518899099295766),(1390,77380587570812985120686244),(1391,633902377990552182424973082774),(1392,140754200363223),(1393,563009333827960868),(1394,508960090381459488),(1395,2150190453584585897409895756611588),(1396,9445881522749001416894),(1397,102266460979345),(1398,14610330271413866733609),(1399,1787965337627713540),(1400,572019281996062761),(1401,1139543212245418148),(1402,122408425186410819356295234),(1403,123314603042287727034376258),(1404,140754603065566),(1405,572007736318550042),(1406,119688342092277903713206338),(1407,563012082607079492),(1408,508967237811044429),(1409,1130538760830238870),(1410,936845489248239752),(1411,1026940575633997924),(1412,17593863831557),(1413,572025879736918076),(1414,60480052568105),(1415,8523726907),(1416,68723436593188),(1417,633902378470248625024578281678),(1418,936862535100989575),(1419,7584178224),(1420,68726255132717),(1421,114362498031749),(1422,968371786755506323),(1423,1144034165945630846),(1424,77380661434348273728290903),(1425,9150242661430939549736),(1426,14094467093),(1427,140202162667727),(1428,14698111124),(1429,5838979091),(1430,4160954387),(1431,123314529255310332684501058),(1432,88520819679252),(1433,69825498669088),(1434,55528894308372),(1435,1823994134646661126),(1436,123709823770784),(1437,9445881513949015679129),(1438,1080994217999442092),(1439,5192923328738667778912251490336913),(1440,77078171589914098054824056),(1441,47833453936665),(1442,124809201172684),(1443,633901773416952924360869740692),(1444,8191210140627239051399),(1445,9445872497403442266260),(1446,17114833111),(1447,76473007717346079250292900),(1448,441397847687389234),(1449,56631426072617),(1450,56631627399209),(1451,906210194089666827543604756526),(1452,8117297063543035838612),(1453,77380661434360918045065336),(1454,16980263117),(1455,1117015317564457080),(1456,56631627259945),(1457,1013431976714674336),(1458,572019281996062790),(1459,8523227183),(1460,68726725247027),(1462,51682885287958),(1463,1148557009710989502),(1464,802217790180640615974389973017),(1465,936845490254913671),(1467,7584178256),(1468,218258158952452),(1469,1010196855158174857030877593632),(1470,139103322169540),(1471,508963389318750249),(1472,77378189223789348702593044),(1473,8389484636),(1474,68726054076475),(1475,5192925808548198156432496114892926),(1476,121504558719084),(1477,8523395679379461947524),(1478,118211393142934),(1480,9408965508355497582782),(1481,68725651243067),(1482,8389361723),(1483,69827176046639),(1484,1153061704957296793),(1485,140204713017532),(1486,743156063674769425),(1487,7181475876),(1488,1080983771162443888),(1489,81915763957768),(1490,32039854985043497856811012),(1491,563009333827764284),(1492,307042983687519092713074475052),(1493,486444291670548557),(1494,1153061709319864501),(1495,77380624248099210146070544),(1496,118210788319255),(1497,1148550408748531872),(1498,141295700902000),(1499,33853833920188962826453008),(1500,486444287844851717),(1501,277330608654923736974124138512),(1502,72539681652918763341316112),(1503,71335072983970160288530573),(1504,59380540940324),(1505,3288719382),(1506,14429888645),(1507,27491079413798),(1508,1010197459141419770583825326102),(1509,454892702778163205),(1510,831924723608170158328480210953),(1511,14430101639),(1512,463924644199129120),(1513,68726725247067),(1514,454917440850272261),(1515,9445881516150925017278),(1516,178126320082948),(1517,135254360342735),(1518,1135029716073300092),(1519,74357498236005667501834374),(1520,77380661380308928101482672),(1521,59380540940356),(1522,1513271053555212304),(1523,55531578957860),(1524,2150158270771006118223683948429316),(1525,77380661411809932814450856),(1526,127557309087877),(1527,141304223744096),(1528,115461875736723),(1529,314468809833471633322033012780),(1530,846776247694688277),(1531,29140078370836),(1532,68723436593172),(1533,633902378359595187678180262094),(1534,77380587633794102684196905),(1535,4685981960860659916841),(1536,71335183677961894102401192),(1537,9371914346387263750270),(1538,1153061709319905485),(1540,109408320004137),(1541,584376917884796147473245946020),(1542,1144046262788169902),(1543,1468220762757849127),(1544,56628204453895),(1545,17614360195764927892965315670062546948),(1546,56631426162767),(1548,7674638256168252850309),(1549,140202431144134),(1550,88255311515560969450618884),(1551,108313439436965),(1552,68725987065881),(1553,9482765963555997745204),(1554,1153045214564835488),(1555,140752589545632),(1556,563012083211083824),(1557,15369732244),(1558,139103322013844),(1560,17114800369),(1561,77380144830940816776732848),(1562,130298906689604),(1564,508966138030718993),(1565,7785255666367503343748),(1566,508960090381033489),(1567,14429511775),(1569,120960977502356),(1570,572025879736918108),(1571,9372085527155850346583),(1572,1121526065091354820),(1573,990886487297138836),(1574,815243901531111464),(1575,97314363261036),(1576,572024230469419087),(1577,1148557009912316094),(1578,56628204609558),(1579,15369732306),(1580,139103322169477),(1581,9445818463006959730857),(1582,563003285842878496),(1583,1121528813467713696),(1585,981897982155882520),(1586,633901773121827541579378098328),(1587,1153045214564843673),(1588,1121520017173348512),(1589,14765670533),(1590,53332488618009),(1591,53329870921750),(1592,125908846813337),(1593,17181909223),(1594,123709689569415),(1595,5050887022253606544883087913500724),(1596,51682885484566),(1597,9445881516150320775343),(1598,10939072536),(1599,14094540948),(1600,51682885484569),(1601,1153054010859307228),(1602,170161456337575601869779096912309474443270),(1603,9445854489601129496616),(1604,563000534513369133),(1605,47834259144711),(1606,77380587588826834209980569),(1607,1085497268072390852),(1608,1153061708313141438),(1609,1044962121572974728),(1610,9445881521099398504670),(1611,69825498636355),(1612,1013431976714305617),(1613,572010484828782617),(1614,463922444504473622),(1615,1153045214430232721),(1617,1153061707440586897),(1618,1135039063399170237),(1619,1148550411231821977),(1620,6912761897),(1621,1040449725517054102),(1622,47833453633555),(1623,15369650324),(1624,139648245415988),(1625,626467786025566774630070681732),(1626,1031414484554457148),(1627,4094124070),(1629,38387305874354808964849700),(1630,6912614447),(1631,8486511172589284270176),(1632,563012082607030308),(1633,131398552535110),(1634,135255031472281),(1635,140754200436967),(1636,436900846270357521),(1637,77380144848956864620781744),(1638,123708817047700),(1639,436871705521192977),(1640,135254830145734),(1641,1108007568553951367),(1642,16980304077),(1643,1080994217999245484),(1644,999917328668999815),(1645,15369142419),(1646,136904097587335),(1647,9408974522701712081044),(1648,47832916992025),(1649,125908847050773),(1650,77380587633858431429287986),(1651,508960090515251217),(1652,15503909014),(1653,633902378433382155176388477076),(1654,12027628455864977121286),(1655,15503908959),(1656,47830433693704),(1657,15369691284),(1658,5838782483),(1659,1139548159443050557),(1660,1031448572636012581),(1661,53332488618001),(1662,68726725287996),(1663,563012082741321764),(1664,981897982155816976),(1665,1148557009912447183),(1666,53332421533776),(1667,572019281391935567),(1668,2515298598550835422096582739853378),(1669,1801492083522560018),(1670,122060220211335),(1671,2292162378722577750530310229311524),(1672,127008694296791),(1673,69826371084375),(1674,69826370846742),(1675,906210194089666827543739220009),(1676,2576128491667288936085707345477676),(1677,124809335308436),(1678,53332622811168),(1679,1139547611097530583),(1680,252559716987521837668862312452),(1681,262463237744553761983627837444),(1682,8412679160296561352741),(1683,122060220711065),(1684,19948751844240868136501252),(1685,1319590975911280644),(1686,572024230469533775),(1687,572017631654699070),(1688,1008926177124515936),(1689,262474421489161483201370275844),(1690,60480052051990),(1691,119687567288493311217205314),(1692,14765203589),(1693,120960239321221),(1694,38387158331941709458644996),(1695,262463237744553761984097738756),(1696,68726725271643),(1697,508967237542346769),(1698,15503908887),(1699,4685914399718014181426),(1700,9076870068535266394247),(1701,53327991832584),(1702,32040297760945562395926534),(1703,56629010014249),(1704,97317852356646),(1705,69827377856572),(1706,21103969149531606475260609450996088876),(1707,56628070391816),(1708,1085497267938148548),(1709,10805313560),(1710,129757741858980),(1711,15089828501747556081668),(1712,2576128492272047002810898635546668),(1713,119687825601463185150787625),(1714,309519165997544756919495245870),(1715,56628405936150),(1716,463918593932075033),(1717,981897982156111924),(1718,1062975421308764293),(1719,1153045214430625937),(1720,463922444504473625),(1721,2804215876716876439558),(1722,463926290513526825),(1723,486445391383273513),(1724,216195324652494865),(1725,9445881521099197178046),(1726,572018181947047958),(1728,6308945939),(1729,11342733336),(1731,55531914371117),(1732,56629009915926),(1733,1135030815786934396),(1734,1652879341253935148),(1735,279808000370424893023302664236),(1736,4612194981816908029993),(1737,563003286044237904),(1738,279807395833728110513388732462),(1740,4686036006805302976545),(1741,1035947774888738918),(1742,83019436843090),(1743,572024229798355023),(1744,68726724976693),(1745,4058770141607484596265),(1746,936857587298934929),(1747,141304357847136),(1748,76776124638485470688051287),(1749,981897982156013608),(1750,76776124606935529050341463),(1751,563012082606833700),(1752,563000534983155748),(1753,1153061707239112815),(1754,8744801638765108428936),(1755,633898146381262183640384176297),(1756,508963388110798895),(1757,10847144917140509089798),(1758,125908712800453),(1759,999887088273965119),(1760,572024230469156911),(1761,572019282331172911),(1762,9372031488361724780718),(1763,8449545643346273575048),(1764,14610393321808985440300),(1766,7181320245),(1767,1148554260529291384),(1768,8412526014271543156788),(1769,1116976830361927800),(1770,47830903496724),(1771,1117016417612955768),(1774,2150175607069896720337864199553028),(1775,572024230469533743),(1776,508967238280519717),(1777,463924093772226582),(1778,60480052543535),(1779,62129319985199),(1780,810732055700734004),(1781,140204511797470),(1782,62129655373872),(1783,172883714887545140667082944829119464095748),(1784,932333093527847048),(1785,140204511797343),(1786,119860459266183),(1787,9335065932723052249140),(1789,8560325195776425787526),(1790,9408843900169234055220),(1791,1112516666678870180),(1792,38085775481295445602770983),(1793,38085074311364760412979222),(1794,2555846079644826292149080385855510),(1795,9445818456959310471328),(1796,9445818463007429730480),(1797,7674777876553801015432),(1798,9113637413006729183379),(1799,97309530816520),(1800,990880989202030740),(1801,1148557008569884834),(1802,9445881522749001294014),(1803,1139547610023362612),(1804,262463237818372264576912883718),(1805,77380587498685011130130452),(1806,140754200477925),(1807,8560221604188903317640),(1808,140752589668572),(1809,418872699906048006),(1811,1085463728806428817),(1813,1044961022799421573),(1814,9445872508951535780002),(1815,22541666254865),(1816,114362498449417),(1817,572019281996046430),(1818,633901773564544896845807878231),(1819,6198790609241922510888),(1820,8892407130847169839230),(1821,140754603090127),(1822,1139533865859792992),(1824,391835709717291015),(1825,9445872500152154193972),(1826,77380587633869427754893521),(1827,270245118056177705),(1828,140752589545625),(1829,105010273099817),(1830,633901773527669423099382169712),(1831,38387564236863727164506116),(1832,262474119257666047147430453287),(1833,311994441502579288907440308268),(1834,238718270792957957),(1835,508967236468842544),(1836,1153060607929049248),(1837,1040440926202380420),(1838,1153060608063275196),(1840,77077876451020516003250288),(1841,74961813071865716085694484),(1842,33551602663466231138934790),(1844,21103725760611526509206193100902744108),(1845,2576145826152384890311040775299092),(1846,77380587588826833874542796),(1847,9335092958720138051752),(1848,8302034753246746378385),(1849,1139532215585407016),(1850,16980582631),(1851,76471199377912325420539956),(1852,684626314707345432),(1853,1148557008704340130),(1855,120959433744517),(1856,1044961022799741061),(1857,1139547059931512928),(1858,139104864895072),(1859,1139532215585505332),(1860,4685909895568966672416),(1862,8301967182756507205777),(1863,15504023716),(1864,1139536614974398628),(1865,32038969464754120205443078),(1866,139103321882676),(1867,5152341178370925285346085134778534),(1868,1044962122512277637),(1869,1819512527668027438),(1870,3763527633344072458260),(1871,8560329651540653170713),(1872,252569087675446006927650267140),(1873,9335083949318839926916),(1874,586841311323140433901335412871),(1875,1153060607928500248),(1876,139103321653272),(1877,8523080338336983064600),(1878,116004785676310),(1879,76473081297118853446950937),(1880,51682885386247),(1881,76473081297118850762317849),(1882,26295612428743968676716548),(1883,51683154124822),(1884,69825095983126),(1885,55529364168745),(1886,14765744276),(1887,55528894382085),(1888,77380587633869427754885324),(1889,22972136493605244360753158),(1891,16980336836),(1892,42540468506036440181667375671564214313),(1893,8855126288046182400112),(1894,4649056922774018629678),(1895,47832312840217),(1896,53332152852505),(1897,8855121764103106519093),(1899,436896995362414609),(1900,77380661434357062438674485),(1902,628941247846615889804503761046),(1905,5152358494113796683296500263231513),(1907,53332152623124),(1908,10939998260),(1909,65894242622850078675615876),(1910,140754200477937),(1912,454892702778335257),(1913,5192923328738667936548134455541872),(1914,810731505945059460),(1915,314468809722737117437037453348),(1917,633901773564567417045451612256),(1919,18777536203173552980161908353209278489),(1920,122601385476118),(1921,16980418779),(1922,5192923328738704825511788707315799),(1924,1153061706232479855),(1925,463918595072925721),(1926,15369732315),(1927,8117513237424191357060),(1928,633901773527673929447788191856),(1929,1153045214430617753),(1930,140754468741327),(1931,9445872508401713160345),(1932,1153045214564942029),(1933,2251609936497372893390938084573223),(1934,53331683287072),(1939,756688306791841825)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2742652 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2c0768de114e1 0xadc4d180b10be6 0x170412e84e70dae 0x20e442282751216) (w 0x2b4c1958e130c32 0x20ec403884b10a2 0x231a12ec3130aa2 0x18644318ed31d92)) (q (w 0x2ac41688e30656 0x44c07a87128c2b 0x1c566c082b71346 0x83a185c30b1429) (w 0x39c57b8dcd08c2 0x1c5600389a30e2a 0x14b426585310626 0x28de0c082549373))) (q (q (w 0x1864575830b0c46 0x1f2c19283771c26 0x10ec21889b91016 0xcac48585e30a62) (w 0x21a426587148617 0x14b4298830b0656 0x17cc57c430b8626 0x87406749b98c66)) (q (w 0x1c743968af7012e 0x684382800f0e26 0xb2c08980f501da 0x10ec21b82b71346) (w 0x25e5758a36801f 0xc4c4dc8521001d 0x33e273800709d2 0x17cc540848b1a69)))) (q (q (q (w 0x39dc70981d70dae 0xcac27380cf1016 0x3842067c90b0b82 0x20dc10ec9a301ce) (w 0x3b8c401871d82fa 0xc4c067832b10d2 0x95c12e86150616 0x1c00740cf8156)) (q (w 0x14b427485330626 0x202c2ef8d6a801f 0x139c007830b8656 0x29c04b400f8a5a) (w 0x20dc58f87e3064a 0x14cc218843b001e 0x33c26384db09c6 0x95c055825d0c2a))) (q (q (w 0x1fa413a821c801f 0x201c195883902ea 0x25e00781710626 0x1a4c6a781930e8d) (w 0x118c25985bd0ca2 0x53429487150796 0x1c440d089a3028e 0x3604384876f0e26)) (q (w 0x44c16581a7000e 0x392c36b40cf856e 0x18e42f982630c12 0x13b429287b90c66) (w 0x3b4067871109ce 0x69c08989a3000e 0x170418982b70596 0x15424641479216))))) (q (q (q (q (w 0x98c32d890510aa 0x18e41668bf70b66 0xc3c293814d0c66 0x98e7868d6a84bb) (w 0x2bac052803508ee 0x202c3e58e1315a6 0x178c43f83250656 0x5c40a381771216)) (q (w 0x38c2618ce4828f 0x139c0b6816b022e 0x29419d82b7019e 0x5d40bb88030fc6) (w 0xcb41958ad310d2 0xc4c0a38837064a 0xdb45a740cf82e2 0x7400b8dbd0042))) (q (q (w 0x357208bc4e309b6 0x1ac428d85df033a 0xadc165819f022e 0xc2a08bc2570626) (w 0x136c08b832b1bfa 0x1074523411789c6 0x1f8c0528341067e 0x2b4c0ba81771006)) (q (w 0x45c41b8b1f064a 0x95c06784db09c6 0x25c30a800f02e2 0x17cc627835a801f) (w 0x139c3e486d70302 0x25e299852d0876 0x100c1418f090c69 0x17042638e73012e)))) (q (q (q (w 0x2144709895b1252 0x34d204bc8071096 0x5f40b681d7020a 0x1ff42f9842d118e) (w 0x385476786d70cf6 0x33e4168ba11c26 0x17cc31a828317d5 0x1a0408bc3430dae)) (q (w 0x33c29684e7058e 0x3152067c52d09ce 0x2b7c15b88c7020a 0x384c70a867b0a36) (w 0x51e0b8882d1742 0x318c04483690765 0x5c6de80211a02 0x10c428d83e1003a))) (q (q (w 0x5d426384e70a52 0x178c2e0811702ee 0x1a5435b84db12b6 0xb1c06781470617) (w 0x170405580970d02 0x95c4ad85e30bca 0x1a5435b84db098e 0x34d2067c76b001e)) (q (w 0x60456581d7021e 0x18d4295828306b6 0x1b5c33d85f305d2 0x139c1a1811715d2) (w 0x256c2e086810a5a 0x33c34a86b7098e 0x2ac12b800f012e 0xba40ba852a822f)))))) (q (q (q (q (q (w 0x3c06786810616 0x1f8a067c11704ae 0x45e4718ab51872 0xcec08b81811305) (w 0x20dc35d85c10bca 0x15d40ec870a822f 0x2334012865708ca 0xe3c1c883690922)) (q (w 0x18d42f9842f0706 0x37434c86b50b82 0x5ac1418aeb020a 0x20dc19d8baf02da) (w 0x1f8c0538181111e 0x199c1288564828f 0x179415386b5018a 0xddc0c080a7028e))) (q (q (w 0x10ec2738d370fc6 0x14b458f8431086e 0x131c26d84e30a66 0x238c44788db022e) (w 0x28244d94147812e 0xddc04483b30706 0x170431c84310a4a 0xa0c57586990d6a)) (q (w 0x20dc242833b175e 0x29c0ba880302e2 0x138c58f81770fc6 0x3a5c13c425189b6) (w 0x353c4e288cd039e 0xd6c32f86670666 0x8842f282a70d6a 0x200c3f180a704a2)))) (q (q (q (w 0x138c58f817502ee 0x5c4471811709b6 0x1a7c4b58868822f 0x25c0678147022e) (w 0x3e12b80ab001e 0x2b7204bc0890775 0x95460c85e3038e 0x33e14e80a50302)) (q (w 0x27cc21887c906ee 0x201c56984ef0a62 0x45e1958275065a 0x5c40ba821d0fd1) (w 0xcac41c8275022e 0x45e18988071096 0x1f2a0a3c37d052d 0x27cc2638431019e))) (q (q (w 0x2b4c1bb852d0a62 0x13bc4b488631016 0x33e195832d022e 0xb34566865518a1) (w 0x53412e84cb17ee 0x94664b84ef09a2 0x1e6a12ec0a50501 0x17cc36386330d0e)) (q (w 0x13bc29484c704ba 0x10c40a3825484bb 0xa74052833f04ba 0x5dc56987eb0f96) (w 0x25a4431880b02ea 0xcac192811709de 0x95c00780cf02e2 0x11846ce40cf8156))))) (q (q (q (q (w 0x51e2bc86b6822f 0x13bc1bb852d098e 0x27cc0138eb484bb 0x13bc09a8ee71b02) (w 0x97213ac84b021e 0x97612b800f019e 0x112c73582c91975 0x9e62778435192e)) (q (w 0x36045508a851975 0x13bc22582b71d62 0x212c46788830503 0xc2e1748862854f) (w 0x32ba153cac9054e 0xf41c183419386 0xf2e04480a70766 0x14a4218843b0f92))) (q (q (w 0xddc0a384c71ce6 0x100e13c817109de 0x35ac3e583770795 0x136c0b882e90797) (w 0x14a421d843109c6 0x100c1ce84ef098e 0x5e44c187d6873b 0x1b2c3fb88230666)) (q (w 0x5c435b868714ca 0x130e0eb87da8807 0x13bc35e81e305b6 0xda40f2801c8a4b) (w 0x3ec08085f30b12 0xc9c5a386c704ee 0x197c33486870d2e 0x397420185e50bc6)))) (q (q (q (w 0x5c427786bb0d6e 0xe7479385251302 0x3c06780ab054e 0x383a13bc25d04ae) (w 0x7041da803500da 0x3a3c2c7838f033e 0xd66318377014e 0xb6c01a858f1d3d)) (q (w 0xd60b884ef0986 0x138c3ec85290862 0x149413b84c709b6 0x2ac153839d1e4e) (w 0x33c00784ef04ae 0x75c69a400f84ba 0xecc1c88daa819f 0x22414b8ec70f42))) (q (q (w 0x10c41bb88771a72 0x95e2968531098e 0xcac30c820310b1 0x3c45288411036) (w 0x2ac00788b31e0a 0x199c33483c88407 0x97655f85c10d66 0x5ac16680e319c5)) (q (w 0x1f6c2b884e70cb2 0x2940c089d703de 0x97414787d30676 0x1af462388a70bea) (w 0x216475d88a5064a 0xcb440d8ad30656 0x2ac45683130406 0x1c4a13bc00f1082))))))) (q (q (q (q (q (q (w 0x7dc07680f503b2 0xf3456681a117ee 0x2afc689863707d2 0x111412a41d98bea) (w 0xa3c3e980a90302 0x311c45381d90506 0x9dc2718e3d080e 0xcac56988591d76)) (q (w 0x206c454886f0d3e 0x2ac00788ad1082 0x2a610186bd0626 0x9340788b990fe5) (w 0x170445285ed0f8e 0xffc05588411e0a 0x22cc34a86b712b6 0x3c02101c00f0152))) (q (q (w 0x185c6bd89c70666 0x43c77f88a70cf6 0x22a443782e90fe6 0x17b411a88590d2a) (w 0x2ac4568841114a 0x38f44ad83ff0b82 0x3c05486950d6e 0x9de1c883b6846b)) (q (w 0x2ac1018f050469 0x3a92101c00f1166 0x5c43e98b3f15d6 0x33c4098806d00ee) (w 0x4043f987c1021e 0x237417480e701f6 0x19a434c887b10b2 0x206c35d86b70b82)))) (q (q (q (w 0x3c45280a91082 0x2b9c6d642358156 0x171c15c82bb0062 0x21d44d8881305a2) (w 0x274416388a910de 0x344c68742a78352 0x36b42fa854903a6 0x21bc4e882a7062a)) (q (w 0x6a416384070d7a 0x18b415c8e68854f 0xa1c43a89b10b8a 0x6a41538ef7051a) (w 0xa9e20388a910de 0x5c40c08a490269 0x23fc32d8dee8577 0xccc59582e105ca))) (q (q (w 0x21bc08782bb0a3a 0xe3c2c4439d9082 0xa521e4c6670cbe 0x14760e784039afa) (w 0xf2608785f30792 0x1b242e285c717e5 0x229c1e48d130c6a 0x2104454886f15e2)) (q (w 0x1a1c20388a5115a 0xf241ce86b48793 0x101c45288410476 0xe0c2f98ac68477) (w 0x31e45a18d1509ce 0xa3c1ad87d30666 0x43c15d823b0506 0xa9c42c82e90fe6))))) (q (q (q (q (w 0x229411a84e31c7a 0x2a405588ad1082 0x1f4a11ac00f0406 0xa0c14783330f32) (w 0x229c2fa825d0d92 0x1adc2f28687188e 0x3c45688410d76 0x80c35e80a90156)) (q (w 0x1af40078c468477 0x392c1ad425d8406 0x35a43f942a7830e 0xa0c14787d3054e) (w 0x101c12e88a703b2 0x1a7c163823b1c7a 0x22b442088a910de 0x80c05480ab001e))) (q (q (w 0x2afc453423b8aa2 0xc9c69887c103ca 0x197c34b80fb0202 0x15742e085e50bc6) (w 0x206c35d86b71cba 0x9762fa80ce83cb 0xe0c153c58f0b05 0x43c5b68493039e)) (q (w 0x1b142c78244864f 0x170431a85f3064e 0xc9e087825d114e 0x1dc1ad829d0fa5) (w 0x7040fe833b0466 0x19ac34c8c0b033e 0x229c2a683270d6a 0x206c08782bb04ba)))) (q (q (q (w 0x21640f282e90fe6 0xad460586ba83cb 0xcec17085e50382 0xaec2a6835b0666) (w 0x206c087825d114e 0x79414182e90fe6 0x210411a823b10b2 0x80c05480ab115a)) (q (w 0x201c10e400f801e 0x3a6c19b8a7e8153 0x38440738bcb0e22 0x360471b817d0152) (w 0x210c41d82b71d62 0x28e44288847100e 0x19545e540a9890a 0x29dc532804f1a52))) (q (q (w 0x27cc09b81090bea 0x3abc0ba80f1108a 0x2ae41c883b0fd2 0x2240f2c357018d) (w 0x5c43e48203814e 0x14a429684310876 0x2ac05484c71ce6 0x28e44288843058e)) (q (w 0x1bdc42584850dc6 0x9d2054c51f001e 0x2a441c895702ea 0x3c37b86e310a2) (w 0x43c4a940a98a3e 0x10dc78e40ab8bea 0x8d607a8bd8843b 0x2ea211dc5d31026)))))) (q (q (q (q (q (w 0x1f1c32a83e90f4e 0x2eea193c31b0c7e 0x20841e684110272 0x5d45998d1d0a62) (w 0x1bdc007413989de 0x38421e4c51f073b 0x1046416897302fa 0x10442e981550475)) (q (w 0x1de43bd87ad0ece 0x233c45d8bb51042 0x132c26380070d3e 0x204c11a82d08477) (w 0x55459a42358352 0x1dec3b38cb1046a 0x2d62208c00711b6 0x79208bc47d022e))) (q (q (w 0x3e43e785258142 0x1f2c4058089022e 0x1f2a295c2e91a72 0x1576295818705d2) (w 0xc4c0aa87fb0f8d 0x1dec3b3855d046a 0x131c0038411086a 0x14aa0aac6e30862)) (q (w 0x23043ea818704f2 0x8ec219843b02aa 0x2a428f800f0dc6 0x14b426584c71a3a) (w 0x5561e485310862 0x5242948afb064d 0xc2c225814f0296 0x3c34f88bb176a)))) (q (q (q (w 0x1c1e480a90a3e 0x534168423582aa 0x3b0c409423b829e 0x2cd2185c1a91362) (w 0x7f4027830b0296 0x283c21b863113a2 0x1c0d4823b0a52 0xc9e77481168477)) (q (w 0x46c6b5834f097d 0x1f3c22884450142 0x3fc07e80f90f96 0x147c007855d064e) (w 0x8d411d817702e2 0x14a426380a902aa 0x104605381e4864f 0xba43e582031ad5))) (q (q (w 0x10c42ae84db09c6 0x147c007823b064e 0x5540bb81710152 0xba442d4155846a) (w 0x55437188c104f2 0x2a428f800f046a 0x3d4089870a82ab 0x1dec59a82b701da)) (q (w 0x13b400381a9173e 0x1b8c658420389d2 0x874101823589de 0x9e634f84ef176a) (w 0x1c10185c5141d 0x148c34f84ef176a 0x8d428f800f04f2 0x147c00781550152))))) (q (q (q (q (w 0x80c37188c08407 0x147c007815509de 0x2ed409c87fc82ab 0x132c6af8af68273) (w 0x14c409881370056 0x5d407889df0a5a 0x2e7c1878803119a 0xbf41b042038352)) (q (w 0x1f6c4c885c70616 0x2ccc5ff8b650ebe 0x2e7c11d87f71a3a 0x1d46af423b8352) (w 0x4c409b8af704f3 0x5d407885311666 0x2e7c09c82030476 0x1a7c16381a903c6))) (q (q (w 0x233c09c4203861e 0x132c219829e8273 0x5d468e852d0a62 0xc3c34f88d911b6) (w 0xa1c14689748477 0x6dc36386350d22 0x2ccc26388210ff6 0xc3c68e852d0a62)) (q (w 0x360411641b7886a 0x2414758422d861e 0x36041878713045a 0x23c419a8d0e845b) (w 0x6ac6a689b70cae 0xf34578822d0002 0x17ec185c435061e 0x131c56143278bfa)))) (q (q (q (w 0xcdc18584330a52 0x14a2185c3270d9a 0x7da193c43709a2 0x154727862f0356) (w 0x26dc24782dd0a52 0x118c4c58d130996 0x1fac1958d810616 0xd540db430b864e)) (q (w 0x80c11d830b02ea 0x1a7c18781390dc6 0x80e03a8b08836f 0x14c45998821053d) (w 0x1fd437181751182 0x4e419381b7116e 0xa7a0dbc69f061e 0x200c46d8175043a))) (q (q (w 0x1a7c5da86e3111e 0x13bc27684e90477 0x123a0dbc1b70617 0x5540db4361821e) (w 0x147c00780a90792 0x55621a88da8153 0x1f2412b82750fd1 0x28e442880a913e6)) (q (w 0x1bdc42584850dc6 0x32ca0dbc51f001e 0x95e1bb8c711a72 0x181213ac2dd12a5) (w 0x9ca225c6c704da 0x11ec3d8846100fe 0x131c1bb8d3910ee 0x9ce29884310a5a)))))))) (q (q (q (q (q (q (q (w 0x3b1c3d48df50765 0x34e443b8089052e 0x353214bc7e306ee 0x12fe246848f00aa) (w 0x130c25f846118ad 0x10cc3718155052e 0x132c21882730876 0x9ce2968531098e)) (q (w 0x345c304820d1599 0x8d474d871c841b 0x131c2fc84ef0dc6 0x13bc5da85331a12) (w 0x13a43bc869f0aa2 0x8d613984ed000e 0xe8421383571831 0x22429283b30f52))) (q (q (w 0x1f8c0be837710ee 0x10c421d82978dc6 0x2ed42428569046a 0x8d6139869f09de) (w 0x25a106c20d1a11 0xa5c3f1858f06ee 0x10c421d80978dc6 0x1d143d98235041a)) (q (w 0x13b42748bb5090a 0x1544003827309de 0x1b8c46d420d8d3e 0x83613984ef041a) (w 0x8d629684cb0475 0x83c74782d50c1d 0x12fc230829f0fee 0x10cc11a84350986)))) (q (q (q (w 0x14c409c84c70996 0x83434f830f0a5a 0x1c41ef80648273 0x1244098813501d2) (w 0x4e211ac2031abe 0x3c1e4820d0616 0x4e60db80a90a3e 0x3474277821d1769)) (q (w 0x147c007869f0272 0x6de0a782508273 0x25ca106c6f71095 0x10d400381170502) (w 0x45e4168bb509de 0x14a45d084310821 0x22408b84c709c6 0x13bc0b881770fba))) (q (q (w 0x3b1c37b869f176a 0x147c007820d06ee 0x36aa08bc1390152 0xd02106c451088a) (w 0xecc2928383111a 0x5dc3e48089041a 0x2144763837702e2 0x147c00786e306ee)) (q (w 0x11442228b1e841b 0x3f408284a08477 0x14941c183690926 0x224763823b0766) (w 0x20dc3f1837710ee 0x4fc76e42518dc6 0x12944c58afb0666 0x12142948433097e))))) (q (q (q (q (w 0x123c08281550a3e 0xf2c74d82cc827f 0x131c07385290862 0x11fc552877904da) (w 0x23c43638c5716ba 0x194c23084631a0e 0x3b1c19380070cb6 0x6dc09f427386ee)) (q (w 0x31c43e6858f10ba 0x5c42a88d3918ae 0x4fa0dbc377064e 0x9cc26181b7098e) (w 0x1a7c0aa832704a2 0x2a4106811702e2 0x5dc28f800f0dc6 0x3b1c11d41178272))) (q (q (w 0x13bc04b87e306ee 0x2a42428177022e 0x147c00786e30272 0x45e3368564812f) (w 0x318a09fc4ef0985 0xd673c8035088a 0xb5401a86af1885 0x163c307855f13ba)) (q (w 0x4fc3fb854d1d1e 0x1ff43f4880306ee 0x2a437b86e302ea 0x4e404b851f001e) (w 0x14b42658af6806b 0x2d9c6e140978a62 0x268c0d68e9b159a 0x8b407a8ebf12c6)))) (q (q (q (w 0x10d459980970ef2 0x2a668e8e89056e 0x3b2a09cc0fd0f9d 0xbc401a41ad81fa) (w 0x55e37b8156836f 0xddc04685a50775 0x107c5198790841b 0xab40ab86470862)) (q (w 0x8ee2eb85a10dee 0x2122088c1111051 0x2be2128c5b10b66 0x19b44ee42738dc6) (w 0x2ed476c8ed28503 0x2b4a14bc6bd0d3e 0x24a40c0808b0532 0x10ec26387e70f86))) (q (q (w 0xa7e298852d0862 0x18cc26385c11239 0x22c063430b8a66 0x10ec3e181810556) (w 0x17cc311830b0862 0x3b3c14f84e704e6 0x183c35e80350d3e 0x6dc14b8629058e)) (q (w 0x10426d8c4284e7 0x114422280bf18c6 0x268c14c80a501ce 0xd6c189832d15a6) (w 0x1b8c1a182ab0116 0x5c40ba89811cf2 0x3cc07587128083 0xd40208272852f)))))) (q (q (q (q (q (w 0xb9c42f4041836e 0x10242658be884e7 0x14c42968d1d0926 0x34dc21c8f1c8533) (w 0x1c2438c807b0532 0xa7e01380e90e16 0x4c409a812504e6 0x5d4087800703da)) (q (w 0xd434f804111b2 0x382a020c6bd036e 0x3afc3fa4273888a 0xf343fe822d0476) (w 0xd434f8b330152 0x347474487f9000e 0x6dc020880309de 0x255c3f540a9856e))) (q (q (w 0xd40f680a9045b 0x55414c40a9836e 0x13bc46d829e82ab 0x4d4092802702aa) (w 0x7b4054810f0262 0x2a60208007006a 0x39e47138ad30139 0x2763f381710b52)) (q (w 0x1f6c2fa82751321 0x78c3fb809d0ffa 0x200c2778035058e 0x7b411681b70082) (w 0x5d40db80a9006a 0x121c2b740358152 0x16944da40418cae 0x2a630787f6813b)))) (q (q (q (w 0x21dc1bb8e5b076d 0x3a3c0cb8e99011a 0x741408b5c82ab 0x3b1c1db841b0742) (w 0x6de1bb808d041a 0x11fa0f1c01706d5 0x67404e422d874e 0x6ec307423b832e)) (q (w 0x258213ace8f02aa 0xd42a04281830a 0x1bd414042998dea 0xc2e1ce829f89be) (w 0x2a72187cb2110f1 0x39646cd4327815e 0x624789854507e6 0x3f43e6434189be))) (q (q (w 0xfe01f81c6873b 0x2a2c6d58f031919 0x137c37c81891e26 0xe9e01a88410616) (w 0x214405584e71c41 0x1be426f884b0bd2 0x31921e4c0351082 0x3b1c0a3832b0afa)) (q (w 0x137c37c83c906ee 0xe9c3f480351082 0x17d465f43a78616 0xd400788ad17de) (w 0xf2601a88a50616 0x18dc27a8e331829 0x28a0ecc5f503b2 0x178c2f286330862))))) (q (q (q (q (w 0x386418986b90b82 0xa0c14782870fa6 0x21bc34f85f503b2 0x2fbc02585511152) (w 0x2164073866900fe 0x31c46158c570f82 0x3b1c43b80351a72 0x109c06340a386ee)) (q (w 0x2240c384450766 0x764141828f0fa6 0x1a7c5f782e910b2 0x38f401a88a910de) (w 0xf242a883770146 0x22b400783a70fe6 0x7f2051c0350616 0x1d141208785179a))) (q (q (w 0x18dc1f488d1159a 0x7662fa8d13157e 0xd45f7810f04b9 0x28c01a88ad001e) (w 0x3c5a051c3a70616 0x3c5c75343c98df2 0xfce0c58c9e8797 0xc2c05186f90795)) (q (w 0x104678a8ef28797 0x72213c1851c85 0x51c1fc84a18afa 0x1ea40c8832b0d2e) (w 0x3ec0808af109be 0xe9c70d85e9084e 0x104444280e709be 0xc2c05183cb024e)))) (q (q (q (w 0x7641f98ace884f 0x21cc45b85e91182 0xd434f8411084e 0xf2c09384df074e) (w 0x28c37c830b0146 0xeec02f83b083b3 0x1be40578f108797 0x3c4c58f40af8ffa)) (q (w 0x139c26143f39006 0x17d431984310a76 0x178c18783f30823 0xddc76386b30b82) (w 0x2bc26f8c570cd2 0x10440c840af8df2 0x1acc2e08327061e 0x49c26f8c570cd2))) (q (q (w 0x200a057c6f9015e 0x93c35c419192e2 0xe4400e85e31d22 0x1f3c03f8c750766) (w 0xddc7638d3918e2 0x315c236866d0cd2 0x2bc0ec430f89be 0x28e18583a70146)) (q (w 0xfe434b84a10f79 0x56c08080fb028e 0x39c70d885d0656 0x137c42286f9110a) (w 0x28c453830b116a 0x15f46cd40af806a 0x3b1c37c86b30bc6 0x2bc62b866906ee))))))) (q (q (q (q (q (q (w 0xd405188a709be 0xd417887f28147 0xf2414f80af8146 0x2be0578ea9015e) (w 0x110c32786b11701 0xb9c42c80f10b52 0x28c1568e351c7a 0xa7c01a86f7015e)) (q (w 0x2ac0208d4683b3 0x3b344d1429f8bea 0xd445486bd01e2 0xa7c459430b99c2) (w 0xd415b8ce10616 0xb6214fc5491bce 0xb9c42c42d98d86 0x28c01a829f064f))) (q (q (w 0x2bc01a88a5115a 0xb6468a429f83b2 0xe9e0b987d285b3 0x393427380ab170d) (w 0x614545853f1032 0x1be4093895f09be 0x2ae0ec80af053e 0x5a057c1010f7d)) (q (w 0x124a0ecc443089e 0x6da086c10d070e 0xb742bb429f8b4a 0xa7c3f943c994c2) (w 0x2ac0518035090a 0x2ac242829e87e7 0xa7e1f98ea90146 0xfce62b866d0139)))) (q (q (q (w 0xab40ab8ccb1df5 0x55e2d085d70dee 0x254c2b584871a8d 0xc2c45985f50792) (w 0x338415b82e303ba 0x55c4568035021e 0x55e01a8327006a 0x6f675181bd07e5)) (q (w 0x1062b5804105b1 0x298416cc6c50925 0x6f2185c10f1686 0x55c26f812705ce) (w 0x2ae05180ab053e 0xeea0abc5091cc1 0x1be41a041bd840e 0x2ac3fb8035114e))) (q (q (w 0xa7e370898e840f 0x7b4193c0f11d39 0xd04173885c8683 0x28e10380ab0146) (w 0x1bdc05182c70611 0x2162103c035001e 0x1fcc01a820705d2 0xf8c6a64207806a)) (q (w 0x13d427985ed0b7e 0x123c2488253033e 0x19c423086b905ae 0x93405f43098cd2) (w 0x1a5c35c85ed04b2 0x79422284511a62 0x5cc03687d30142 0x40409881330f82))))) (q (q (q (q (w 0x1bdc19580e701f6 0x11f205fc8410576 0x15a408780bf0612 0x3c37b832b1152) (w 0x210405181270ec2 0x111406240bf806a 0xd5c48387d3014e 0x210416b819f0db2)) (q (w 0x10b4214816a818b 0x5140e783330b12 0xb0c16082e305c2 0x79633282b50cde) (w 0x1b43e984450765 0x11e4098813302e6 0xe3c0f280c501ce 0x2fc15d84db1c7a))) (q (q (w 0x49c3b0832b021e 0x2fbc37188ad040e 0x28c00788410dee 0x1fcc17880bf806a) (w 0xb9c3b040c5806a 0x28c05f80c5024e 0x5fc14f8da8817f 0x2fc051860f006a)) (q (w 0x24ac334815a818b 0x5fe05f80c509be 0x19a42f683f90901 0x2d2c0ad86bb04a6) (w 0x56e26f86f90656 0x79605f82990189 0x5cc5458c9f1a01 0x137c37c8b391cb2)))) (q (q (q (w 0x56c0738dd502e2 0x31475481e5017e 0x35b205fc0bf02fe 0x1abc00740c5838a) (w 0x183c737815b84ae 0x9d42a683770abe 0x5fe05f80a30b1e 0xddc2af830f02b5)) (q (w 0x28c2c782750a9a 0x56e0bf82c7017e 0x2a8c69883971c3d 0x198c236846b06d6) (w 0x79416a820e83cb 0x1fcc35789070fa6 0xd40078841115a 0x277413a819f032e))) (q (q (w 0x163c1bb855f0bae 0x3a3c0bf81c50a9a 0x3e0ad80bf0146 0xdac63a83970761) (w 0x312c62b8ec701f6 0x5fc0e2800f09be 0x65c2af82750bca 0x153474783770b1e)) (q (w 0x26c2007c0a3017e 0x1d2a01ac63f1d26 0xcd436540a38e1e 0x6a45cf40bf8d22) (w 0x16cc2b8415b916e 0x189c124417f8b6a 0x79611083cf089e 0x27140ffc1d103fd)))))) (q (q (q (q (q (w 0x53435542078d1a 0x9d626b847c84af 0xa6628084d70a79 0xa7e241839d08f5) (w 0x22fa15ac50b1ce1 0x79a15dc8b110da 0xb062c0857f00d2 0x1a5c22b8c571c89)) (q (w 0x136429d846b09b2 0xc3e33e8a748613 0xd060cd819d0ce5 0x205a184c4fd0611) (w 0x40c568439d801e 0xfa1f9c46918b2 0x101435d8add065a 0x1be422683750bc6))) (q (q (w 0xcb62818a10807f 0xfa1fcc6f91e29 0x140c612403f89c2 0xd9c2b9889a8823) (w 0x8400b8ba11b36 0x2a2c2444427803a 0x1be40c484110612 0x7426f832c8913)) (q (w 0xca637c83090652 0xf84250c1850821 0x1364234832889b3 0x2c0a194c6f90612) (w 0x335419444d98cbe 0x104459889128653 0x1496190821e89c3 0x14ae2e585c314e1)))) (q (q (q (w 0x9e09a80270261 0xe1e0ef83871445 0x31a2a0cb17119d 0x2243e5455d8316) (w 0x36f426e847a8ad7 0x160618e8e468af3 0x16861b4836b0931 0x17522dec0e71dcd)) (q (w 0x2c022dfc7490f5e 0x16342b145d3886e 0x1aa43458d648bbf 0x2a422f2c4d3172a) (w 0x2a3416845e989ce 0x30ac62b80e70cda 0x1aa435384c70b82 0x1441f460586ee))) (q (q (w 0x6640ce85848c13 0x185640b867f0726 0x18b628a850f1ad5 0xf0a317c00f10ad) (w 0x1dc43a143c38b3a 0x287411b86678712 0x7da335cbc1157e 0x1a4e0d28bc1047a)) (q (w 0x1a660ce81991551 0x1abe34a84690681 0x1a6227bc93309ed 0x131c35546998726) (w 0x154e1b785530906 0x1aba359c51707c1 0x1b7c54f46af8cfa 0x175c2b246bb8d2a))))) (q (q (q (q (w 0x1aca370c19d032e 0x167c4da46b38a22 0x1ec437ac19d032e 0x7c1c18a810bea) (w 0x159238ac01b002a 0x145c3598dbd1456 0x1e8438a849b0a22 0x11a40ce819705e2)) (q (w 0x543f3890f106e 0x201a38ac01b003e 0x1c543d18b6105e2 0x6c00f80150fce) (w 0x5400f87b71222 0x28b238ac7e70036 0x2d8463e471981ce 0x19440c982068e3b))) (q (q (w 0x2e543548a710e8e 0xadc41384d31912 0x268c07680f50e22 0x20da103c811063e) (w 0xd6c3a386ef066a 0x355c1998283197a 0x1e840368d4f0b02 0x81c40d82f1027a)) (q (w 0x268c07680f50e22 0x7c1118331063e 0x2044117801b002a 0x1c640be82c7104e) (w 0x1c743f382b71066 0x2ae2b480ab0162 0x20bc103c2f50fcd 0x31543d040ab8156)))) (q (q (q (w 0x6c00a801f05e2 0x1c540558105056e 0x11041f040ab8fce 0x14fc2a184d709ba) (w 0xcc626e8a88845f 0x8bc28484ff07c2 0x168c4da422f8dde 0x3ba43f34715903e)) (q (w 0x1f9c0558ee88e33 0x6740cb8a4e8157 0x65c11185610bde 0xc7c52b471d833a) (w 0x28e05182908e5b 0x1a6634c84291401 0x1e8c27585c517d1 0x4c401385310c66))) (q (q (w 0x201c21d81790476 0x34d412e802303be 0x1acc24d8105158e 0x1ef431080ab0bea) (w 0x18a4203838d0d32 0x335441388110452 0x3c3db86af106e 0x8ee00d801f002a)) (q (w 0xc4c53989a30f9d 0xec07385ed0d72 0xf8426d869712fa 0x88c3148cd50476) (w 0x3c3db869f0452 0x6c00f80151112 0x180e30183888477 0x18862b88c0f0add))))))))) (q (q (q (q (q (q (q (q (w 0x1f3a34cc1971d1d 0x8ec41982e9063e 0x6c00a801f0fce 0x1acc52b8ee88d67) (w 0xbc43d086990f46 0x543f380ab1046 0x8ec419801b003e 0x20cc2e18cfc8d67)) (q (w 0xc4c16b474b8476 0x65c0cd880b0e96 0x131c528474b81ce 0x2e9a3b0cae30ab6) (w 0x1d2c3b082c90aa6 0x39c11d88330b86 0x1d862648bd28e97 0x118447583df079a))) (q (q (w 0x17bc1f183ff041e 0x205c3de85650b82 0x3ac6798e8f06ee 0x5400f822301e6) (w 0x20440ce81970036 0xf7e0738833104e 0xddc2b285c119f9 0xb5c1898833033a)) (q (w 0xf7c40581970336 0x39c359874b103e 0x205a1efc23b0c52 0xec2198af7046a) (w 0xffc29986530d16 0x17bc26981750d4a 0x1e841bb85650b82 0x88c314871d0b4a)))) (q (q (q (w 0x209c408819d032e 0x7c00a823b1066 0x208a11ac81f0036 0x207c11a80ab0d32) (w 0x1e843e38ee8846b 0x5400f87e705e2 0xc4c67e46998036 0x16f40cb819b05ae)) (q (w 0x1e843e3880b000a 0x8d42e186990aa2 0x5411d883307be 0x1d1a359c01b003e) (w 0x6bc18b871d9bce 0x1ef44b189a30a92 0x82c173859b0f9e 0x8c03d82ab0e36))) (q (q (w 0x20cc4138199032e 0x5411a83df0476 0x1acc0f6801b003e 0x5e4098471b80da) (w 0x1a6408380090e36 0x20cc1ef82350b86 0x1a6408381330476 0x20cc1ef82350b86)) (q (w 0x166c41140098476 0x13c028820b1582 0x1b40118d290556 0x7c098813302f2) (w 0x6640cb801b002a 0x2cba3a5c1ed1022 0x30f429886330992 0x1c4c38d843b07b6))))) (q (q (q (q (w 0x209c408804d0256 0x1a6435980090e96 0x8d411d88330b86 0x6bc38e412b87be) (w 0x1ef46d089630a92 0x1c44173859b0f9e 0x22c155810b0416 0x4ac09b81790046)) (q (w 0x20440cc81970e96 0x8d42e18699104e 0x5411d883307be 0x24359801b003e) (w 0x1f3c15b8bca8013 0x8d4359800905ce 0x6c00a801f07be 0x6740cb87148013))) (q (q (w 0x3de15b80f68257 0x1e8409582358352 0x7c17587cf05e6 0x24095c01b002a) (w 0x81a004c009040e 0x614549412b8256 0x24194881a840f 0x4ac444800f0f6e)) (q (w 0x8ee00d801f002a 0x131c54b803b103d 0x135c29f43df8d52 0x20cc34383de8a63) (w 0x20dc34483de8d33 0x8ec41983130cfa 0xf7c34c834087bf 0xd0611d831308d2)))) (q (q (q (w 0x139c411867b15b5 0xb8c247883703ae 0xf7e32a86530d12 0x1a9c40f85c11ab9) (w 0x1e8408783df152e 0x6740cb82e706aa 0x205c17487bf0626 0x5411d88330682)) (q (w 0x207a1efc01b003e 0x6740cb8a971aba 0x20da34cc6a70b82 0x3a3c3de822f04ba) (w 0xb9c0c287a1021e 0x3fc3df80091036 0x540cb819b05ae 0x20da359c01b003e))) (q (q (w 0x37542e1822f1b32 0x1efc0c286b30f46 0xf7c16b80e701fe 0x2440d81970336) (w 0x7c00a823b1066 0xc3c41b43df8036 0x170c51e8ab10d0e 0x315a187c0091036)) (q (w 0x20dc55885c11816 0x65c0cd8469045e 0x207c0b88833033a 0xd04004881b061e) (w 0x8ec41983df0f6e 0x8ee00a801f0036 0x8ec2638459087d 0x206c0b881730046)))))) (q (q (q (q (q (w 0x541ef87b70012 0x20da11dc01b003e 0xe4c37787bd1506 0x141c24d8a930706) (w 0x41401184590316 0x206c09b813100ee 0x6c00f80150012 0x65c0cd8bf4861f)) (q (w 0x1e8411d830e8d67 0x1edc1a086b305ce 0x6c00f801507be 0x8ec17487e68477) (w 0x20dc34486988477 0x4ac444800f1066 0xc7c00d801f002a 0x3c419823b0f9e))) (q (q (w 0x7c00a812b1112 0x135c1f0412b8036 0x614117430f89ba 0x4ae09580091036) (w 0x2ac411867f1989 0x1edc004881b0fce 0x6c00f80150256 0xd060278132845f)) (q (w 0x8ec3e78a31045d 0xf7e00d801f002a 0x206c1ef83f31065 0x8ec11781270012) (w 0x7c00a812b0f6e 0x19e424c40098036 0x73c2c487bc8257 0x345417285f30bea)))) (q (q (q (w 0xda41b684a3020a 0x1682117c00906d6 0x11646d2423b89ce 0x26445d88d1487bf) (w 0x121448846998bea 0x130c17887a08d67 0xda424f867f0f7a 0x139c359800906d6)) (q (w 0x241b486b30936 0x2d942078d948d67 0x169421887a30c66 0xd9c1ae83b70766) (w 0x1c562fa800906d2 0x1c540368b250265 0xdac1b3825d0f42 0xda424d81050012))) (q (q (w 0x2f2238ac4e70012 0x169431087a10cb2 0x1d1c3a4855f0ee6 0x28f42e085cb160e) (w 0x34c44d387a50d4a 0xf1425684eb094e 0x1b0c24d81050e2a 0xd9c3ce836d09ce)) (q (w 0xf5c242836b06d2 0xcd400483d107ba 0x17d435987bf066e 0xa421e2c67f0f7a) (w 0x1cfc31b81790e9a 0x36542e3843317a2 0xdb42e089490f46 0x241b3835d0f3a))))) (q (q (q (q (w 0x10dc30144ad8f42 0x34c42568633143a 0x194434783290ade 0x2a9c53281df0f4a) (w 0xd743ce87db0986 0xcd435987bf090a 0x19fc3de85f5066e 0xf441eb83dd078a)) (q (w 0x141c66843298012 0xf741eb83691a62 0xf16194800907a2 0x1892301cd650d49) (w 0x1b0e2c2857f04f6 0xf5c35e83290b36 0x18a41b6800906d2 0x1c5635982c705f2))) (q (q (w 0x1c542cc8ef10f41 0x1e8c35987bf056e 0xca41b486c30b1e 0x241eb86bd06da) (w 0x166c3d045998c52 0x16643e78485000a 0xda435e86c30b1e 0x1efc194862906da)) (q (w 0xf1400483d70d66 0x1e942f48498878b 0xdac1b48367134e 0x1ef42fa83290012) (w 0x8f45f94599878a 0x18dc25383ef09e2 0x17d461e89f30c66 0x18821f7c43b02f2)))) (q (q (q (w 0xca42d044a78ee2 0x371c58343298012 0x12b4319866b0862 0x97401187a10116) (w 0x15bc02b83ef05ba 0x99432883050d1e 0xca427387db14ca 0xd743ce85991a62)) (q (w 0xf5c1b4836707ba 0x1efc242800907a2 0xf143de85f50d66 0x1a1c4cd85888653) (w 0x1b3436587bd0be6 0xdac1b4836d1322 0x8ec33c83290012 0x8ba11dc0090cf2))) (q (q (w 0x139c2fa87bd0cfe 0xf1619486cb0d92 0x1ef40eb82e70f41 0x139c117867f05be) (w 0xf161e286550652 0x19fc2c481cf1409 0x264436687bd0be6 0xca41b4836d078a)) (q (w 0x41424d43c58012 0x1b2432a82e107df 0x17d44c884e706d2 0xca433f87bd0012) (w 0x16240e789c4895b 0x1b343e787bd0be6 0xdb427383c51322 0x2419484ad06d2))))))) (q (q (q (q (q (q (w 0x8be19484ad045e 0x1ea2095c5050255 0xda424c822f0a32 0x1ea433e800906d6) (w 0x165c5ef422f845e 0xc7c49786048653 0x2a621e2ccaf01ce 0x6a43e38ae301ce)) (q (w 0xd9c1e287a30b86 0x27321e2c00906d6 0x116401144ad8b46 0x166614786388b13) (w 0xbd408145e98876 0xb1c1b5836708fe 0xf143d246058012 0x12c43028889001e))) (q (q (w 0xf741e883d7045e 0x13546c743c58012 0x1aac31981af0d16 0x170c5e08da1152e) (w 0xdac7874605863e 0x22c22f466b8012 0x1392359c3b1076e 0x1acc2d58889001e)) (q (w 0x12c41b483670c52 0xf441eb83dd045e 0x19ac1e287a10012 0x169430287a28cd7) (w 0x2341d983b70862 0x19ac4d387a50206 0xda41b3835d08fe 0xf143d082c706d6)))) (q (q (q (w 0x23408146058012 0x1ef42cd83b708fe 0xdac1b483670c0a 0xf143d082c70012) (w 0xf1417687ce878b 0x8c0b98dd48c0b 0x1efc07384e507be 0x3c552847b08fe)) (q (w 0xda41b386051112 0xf7411784b106d6 0x1f3c00483d107ae 0x16241d943df878a) (w 0x33c4272806d00ee 0x11ec23f87bf01ce 0x1e8434f8369154a 0x12c41e287cf07be))) (q (q (w 0xf5c1e8836b045e 0xf7e00483dd06ce 0x34c2194c6770651 0x269c07387bf1dce) (w 0xf7c3d2847f154a 0x8bc258836b06ce 0x241e883d707ba 0x289a117c3c50f9e)) (q (w 0x25d21e2c31f01e2 0x133418c83211bbe 0x140c66943df89aa 0x162627e8cd2899b) (w 0x1242302c1891275 0x86c4e6466b8ca6 0x71c01c83b48437 0x27342af825307ee))))) (q (q (q (q (w 0x359419086a68d67 0x11746b746c38e92 0x3f423f445d8e02 0x34b41ef8a968e2b) (w 0xf7e2e186891562 0x1c6e5d08017045d 0x1c762268c750042 0x14fc40c854509fe)) (q (w 0x26ec4d8474b8dce 0x1dae26785328ecf 0x9223c8c71f1199 0x1e6656c8e390886) (w 0x1dc1dd845b0fc5 0xbac434479b80da 0x33fc47447a791ce 0x30ac02381ca8f67))) (q (q (w 0x1f3462b47b98906 0x10c0e585a306ee 0x61461347b98f72 0x135c58f86ff0fab) (w 0x1f5e16387b909ba 0x1f66078831f05a1 0x1fee40187db833e 0x228c4b3846917b5)) (q (w 0x136c2718b1f1da2 0x22cc40187fb11d2 0x39fa3ebc8e70fae 0xddc3e647fb808e) (w 0xb1c3eb87b89023 0x17642af47b991ce 0x204465747d78b3a 0x206628880909023)))) (q (q (q (w 0x1ee647382f50f71 0x1ee240fc19f12c5 0x300a3dcc8e705e6 0x10c23f48218242) (w 0x11a4414c047104f 0x1e9e3dc87a69093 0x1ee647189d91181 0x244a439c4dd1399)) (q (w 0x256426b8b1f1042 0x2ec4098487588d2 0x6422dcc1750b72 0x33cc073819f12c6) (w 0x21ee1ca85b890f3 0x201443480fb0f52 0x67c43c88751166 0x10c073803b06ee))) (q (q (w 0x10a424d487599e6 0xe645354879884a 0x20a441048858cfe 0x25343c8482988d2) (w 0x200c555836f11a3 0x12140cf81cb000a 0x20a442888c108d2 0x209a46cc84910ea)) (q (w 0x140c66c482788d2 0x135c07d8b1f0f52 0x72c23d847f09ba 0x1e420e5c469104e) (w 0x67c28388371716 0x72c023836f1182 0x21d441488d91166 0x9d623482748397)))))) (q (q (q (q (q (w 0xe5433280e50f51 0x12d425d849b093a 0x11a40cf88d081cb 0x11c410836f1182) (w 0x394241404790ea 0x4d409b810501ce 0x113c58f88b302f2 0x11a41d8844308ae)) (q (w 0x8844ca824881cb 0x1e445f881cc8f23 0x1ea407283930756 0x22c04088030fc6) (w 0x11a40368039011a 0x388c29940e58b52 0x200c0bc896303be 0x32c5f8886905e2))) (q (q (w 0x22cc466819f0f52 0x1da474d8db0839b 0x1fec1b88869098e 0x9a40e680250372) (w 0x155c2ba892707da 0x152476388e90ab2 0x113c46687e3163e 0xe4c1ca843108b6)) (q (w 0xeec3f68383071a 0x236c2d480e5076e 0x11c4608469033e 0x11fa012c8750396) (w 0xedc04087a914de 0x11a433f83930b36 0x6e63d988e281cb 0x15cc40285b90321)))) (q (q (q (w 0x2df47638b5d1166 0x233423f80e70372 0x20dc012882701ca 0x11c4608469033e) (w 0x2cb2012c8750396 0x381a023c7570672 0x11b45f840e589ba 0xb8c70089d68323)) (q (w 0xb9c43482b719c2 0x3c474819f11b6 0x1e9c01288a3021e 0x3cc18b81fe8373) (w 0x258c4eb858101d6 0x21a40e5c2b705c6 0x23a40cf888f11b6 0x736428810f001e))) (q (q (w 0x4d4678814b04ad 0x43c00788e90f36 0xe5c03e83b484af 0x1da61bb81908b73) (w 0x1d4303c7b50c0d 0x7dc0fc8d351786 0x3c2c0eb838519ea 0x116c2dc4791821e)) (q (w 0x323c2e082568f37 0x1ea40258791119a 0x7142cf83770ed2 0x18a4451819f111e) (w 0x1c3444d88b284af 0xe5c2c9879b0fc6 0x1e6e2078d4c8ed3 0x12943d9c48f0922))))) (q (q (q (q (w 0x156c3cc86570b9a 0x1da41b783730ab2 0x236c008804b0392 0x15a44608851033e) (w 0x44c3d947698b26 0x196432b85cd094a 0xdcc2ac855b0f32 0x15a40cf836f183e)) (q (w 0x6443d444a58b26 0x116c58241bf837e 0x2e631487e30172 0x2e438687ed1165) (w 0x12940df81c90072 0x23a446d85930ed2 0x1b64460810f001e 0x214445181cd04ae))) (q (q (w 0x23343af87908173 0x223c12b88c10172 0x228c0e68851033e 0x2e543a340b98c52) (w 0xa340ea8b37029a 0x33c40fe81f91786 0x23a444788db026a 0x2144471800f021e)) (q (w 0x33d438541bf833e 0x1aaa0e4c1f315da 0x7fa0e6c3210b96 0x7440e6873f008e) (w 0x1c45ca81c903ee 0x3ab462b404780ea 0x53c29e87b909ce 0x22cc22c8047098e)))) (q (q (q (w 0x23a444788db1dce 0x241c3f1800f021e 0x2144096817111c6 0x2302096c1bf033e) (w 0x11fc657836f0ab2 0x23120a7c4610cae 0xecc1dc806506ee 0x123c2488383081e)) (q (w 0x11a032c459029e 0x3a403288b309a6 0x1d4096813101ce 0x1f8c0df806d00e2) (w 0x214405c88e3120e 0x223c46d810f0372 0x3c4748681033e 0x11e3d380251146))) (q (q (w 0x200a032ce0305c1 0x11e023886905d2 0x23a40cf831f13ad 0x9402388a3001e) (w 0x13f404840258f4e 0x2e62a685de808f 0x1a82096c3790e29 0x3ec23e414f8ca2)) (q (w 0x197c26241b988da 0x9d402384fd01ae 0x169c68f41bf88d2 0x3bd40df81028393) (w 0x11bc26b847d18d6 0x7ce2f08e08837f 0x1f3a12bcd4b0fd5 0xdc12b80f900fe)))))))) (q (q (q (q (q (w 0x1aa212bc06d01ce 0x1b3a13ac4b30292 0xe3400b44a58b46 0x15ce76384b38ae6) (w 0x12d420e83f51ad5 0xa5454d84928bbf 0xdf466645e1821e 0x1a8626b8d6a86fb)) (q (w 0x112622a84491ad5 0x19844ac83770959 0x13746b544558cc6 0x1f3a367c503095b) (w 0x217236cc11f0232 0x2c9c6b5470d96ca 0xd2443f858709b6 0x219c36e880b11de))) (q (q (w 0x33546b5434988d2 0xd246298e150a1e 0xd2643386dd0cea 0x217417a8d710fd5) (w 0x24fc2d588390b2e 0x139c1a4885710ce 0x1faa38ac86718a6 0x219c17a8a17021e)) (q (w 0x185c42e82f31072 0x3a1c1a488570852 0x219c7438d0310ce 0x1b744058715068e) (w 0x384c70a434790ce 0x2bf43478a648693 0x185e3b787710e8a 0x127a253c4a70e85)))) (q (q (q (w 0x33544d685110966 0x1bc4776449f88d2 0x1da67438c6a8e2b 0x26145ed81210476) (w 0x11a40e48863093e 0x21a4433880b0cf2 0x326c42c423b868e 0x75c1a388691c2e)) (q (w 0x20e43798c7310ba 0x1fac11d885710ce 0x1faa11dc2f305ea 0x16821a3c4c70e0e) (w 0x127e5c581230242 0x35aa2d0c0110205 0x38823c8c44708a6 0x1e662738a3d098e))) (q (q (w 0x1e9e33c86ff1c39 0x287c3348c090255 0x20e4639885d0686 0x141437f885b05e6) (w 0x1e64553412b8f4e 0x218c34486ff10b6 0x168c11d885d0b4e 0x240c1ba87d68f33)) (q (w 0x3874330818518be 0x1a7c70e84550dfe 0x317a3d3c6ff0476 0x218c4ac8903030a) (w 0x1a1442d866315e2 0x1e6417988390f4e 0x2ffa3ccc85d0dfe 0x276c1ad47a78b86))))) (q (q (w 0x1060208d348f67 0x1ed626f832d1ad5 0x171c55f82371781 0x171e07e8de8846f) (w 0x1c361c183930e19 0x43c6398c9d10b9 0x20e443286e90f73 0x219417a87eb05e6)) (q (w 0xd0c55c8b0c8faf 0x20a62d38ae0904f 0x14b427389f71011 0x54c1d28c1a90eb) (w 0x11a411d869f14aa 0x8c595c2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8412530502476195242009),(3,67),(4,1335409),(5,2150150837085292667578302660231172),(6,127008023134415),(7,16979533911),(9,9408979023553701060770),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(18,17047003262),(19,17593863946245),(22,10773348923201055662093),(26,262473816140654823666065154054),(29,15369732311),(30,66800826099900788803485832),(31,9335083949320517877928),(32,38387453520383686658809878),(34,7342691439533838475398),(35,1108009218089869462),(48,999908529421893767),(50,4649056921673768730646),(60,885524789128048197636),(72,1108007568822427798),(75,123314603042287727302688800),(78,125909249368228),(79,9150553446643296927864),(81,32038674262801896899411984),(84,9334863232799689334808),(85,10939588632),(87,6678405983749633261592),(88,6912925703),(90,4026966041),(91,56631425687559),(92,1121523316177797284),(93,9408947495606255190178),(95,8523595835),(98,1062975421308903557),(103,60480052076566),(105,47830500802579),(112,12081062043),(113,14161494171),(114,1153054010859167904),(123,3557064729),(132,391830761445163027),(134,463922444504342535),(136,1787976885251268612),(137,47832111587335),(138,212945636320730506980732485636),(139,1062975420302393508),(146,47830433603591),(149,9408960997608574582836),(150,14094114949),(156,6641516999201841528884),(159,4685981958111478079529),(163,1153060607593316540),(167,563017580164972605),(168,172882219891460233667604993392690105303044),(169,1135030266031128724),(170,1044962122512277657),(171,9408920465212465315952),(173,125351506649129),(174,9445881522748665594029),(175,119989097627484737488863255),(176,139104396026004),(177,1148550411634221218),(183,7933032305682778628231),(191,7181492262),(198,13745237663752),(199,1153054010859307153),(200,13154820243),(201,56631426015279),(202,2679109),(214,1080948033208762480),(217,10773132750418941878293),(218,10773348923201055662084),(219,76473118415829319271391385),(220,14765432979),(222,1044949475913965733),(223,1013430327111483544),(227,810742502202318980),(228,139104932995287),(229,309517048790773787450226712598),(230,68727060791341),(236,132505782591621),(240,10847144907794660253702),(241,65894242622850079749456006),(242,76775681921134051743604901),(243,95668787273862),(244,126455515512999),(245,126455112851590),(249,9445818460806594298029),(255,262463237744544753136515039236),(257,22542136057861),(259,140752589611216),(260,262474118076930293647676858374),(262,125908041408665),(263,125908847050900),(264,130857387729111),(266,17114800360),(269,76171182117838041390915780),(270,62128917159968),(271,4649056922774018572332),(275,62128782958640),(278,115462076792969),(279,80273342496881),(280,109408320004134),(281,102266259734690),(282,55528894308377),(283,572019281996062765),(285,136901278269492),(290,8560329651539981877273),(292,8892402627796626940069),(295,851279296895164548),(296,16107003984),(298,62871669742819887916654734),(299,810729855737667636),(301,1148541614803345562),(302,572019281995571222),(303,62127776063527),(305,8449599690940385493044),(307,3355828239),(309,14765629588),(312,1153061707037786223),(313,932341890627543176),(314,37783433291900095455445025),(315,1044948926157881479),(316,123615875086324775648419849),(320,140753663434972),(330,51682885287961),(331,15089733919008555704326),(332,123709756670112),(333,69822545518633),(335,70126147137333933349601433),(336,8892267488468502978696),(337,140204712960173),(338,108864805150729),(339,1071983720276738214),(340,1153054011261837488),(343,77380144857964063808102545),(345,74357719601440902301278233),(346,1013430876330262673),(349,9298244455434923311200),(352,74357719601440902301991080),(354,102266662445202),(361,1153060607592603709),(364,4685972942114318180374),(365,1035911484024823841),(384,53881573187643),(385,2150158270771006118243477641109550),(387,77380587633858430155210914),(388,1153060607929049303),(389,572013783363928089),(390,1144046262788087982),(391,123709890871459),(401,103915996954786),(403,459414994304696345),(404,9187519004479382159494),(406,1153045214430683343),(407,810731502320386081),(408,140752589529248),(413,12819202210),(416,175654130839355399),(418,9445881516149313994914),(419,8154271612081942544436),(420,77380661434359820077097122),(430,80273342496835),(432,51682885648409),(433,2150175606465544500002193808932908),(434,216060880781411),(435,887298196832829572),(436,896305396087570564),(437,950348591616016516),(438,124804368744580),(440,178125984538628),(445,70126147164335738092437637),(446,125909182554260),(451,56630687506439),(452,1468220762757849094),(453,1468229558850871302),(461,1139534415682830489),(462,139102583545977),(464,1035945575865442438),(467,1008885487810912281),(478,129757943210148),(481,616566985794377865346520776836),(482,68725651185689),(484,495452589698629695),(485,127557309071495),(486,15053020595190753755202),(488,923326993851793540),(490,563000535117430806),(491,932334193106534532),(493,563003284902903825),(494,986377388634980484),(495,4686036006805168758850),(496,119860593524899),(499,563017031214809165),(503,122060220710935),(505,9335065929422772306066),(508,16980385999),(510,132506520756388),(512,1035950524204638342),(513,4685972942112170385430),(520,1153045214095073440),(523,38387453479846891496267846),(524,14765711556),(531,557138912068617926374031491174),(538,8523702366),(543,1013430876867526816),(548,8302016732799110881332),(549,906210496653181138927253831743),(554,9298280545262623301857),(558,132506252443793),(563,1751949738842415122),(571,1153061706366836926),(580,139103322169497),(586,1004350551162929174),(587,1153061708312854623),(589,122060220711062),(591,9076838537839242395780),(592,140752589611215),(594,136904567292102),(595,2231327530823468051520077376634924),(597,441403896880578610),(598,8302030248547540434996),(600,981902380337037398),(601,981902929958592674),(607,262474119405294048980687765580),(608,15101255815),(609,572019281996005417),(614,9076811512392852299911),(620,138003139313814),(624,9445746393866840514580),(635,262472306053458114634320543810),(636,2150173131189928839054456693186604),(637,77078356138423477673042082),(654,6161784538800400310294),(658,4649142514806572949550),(661,20771479616315401206964439781539463174),(663,436900847076114449),(664,1153045214564933792),(667,77380144857966263972266129),(672,16107003952),(677,213861857525859),(679,15436906723),(681,5460799251301416796197),(686,8301971678658546483336),(693,810732054760554512),(697,9335020887380460077218),(700,8449622215535994978509),(701,1153061699789250623),(702,140752589652175),(704,562979093835259945),(705,1071984270166769830),(707,1148557009912176828),(708,9076811514592211124359),(712,1153058410315260135),(716,508966136889810961),(720,810731505810817159),(727,572025878461669447),(732,8560329696077518348423),(733,572025877991931983),(734,81920126541849),(735,307042076882518952194490089516),(739,810732055700873268),(744,13429734148748914294828),(745,508967237811183693),(746,13429788191944442740780),(751,1004424226965717044),(752,74357498236005660521848857),(754,309519165997576282116886855726),(755,131957302001805),(756,508966138030661649),(757,1135039063399366828),(758,1080994217999302828),(759,1135039063399170220),(760,1135037413527748780),(769,2535603291981593446170170386497582),(770,1148541614937571481),(771,2555860942179479882243254735912964),(772,68916667739741308687400985),(775,1139537711398584407),(778,127558852304982),(779,6632662411320140293001569326694466),(780,1148557008704086178),(783,1144046262788341966),(784,12027772588649064611918),(785,131957436235919),(786,1144046262788145326),(787,1144045712428351662),(790,9408843898519966613556),(791,1139528365549494324),(799,454892702778335252),(819,262469283111634195767028449286),(821,67625804152854),(841,463926289976598566),(844,7932991734247899062334),(846,1148555905367113890),(848,8302030241950336450612),(854,277332120402588641210264829996),(855,140204712845475),(857,41875550220003123967781196619742249125),(861,1148557009375502524),(863,139104395993248),(865,67959316887795806112162140191086559278),(871,68010305596595144383430708),(875,1153061708313116862),(876,7932910683750807928884),(880,1139543212245418147),(882,1044962120297414791),(890,16175112355),(897,140754603065569),(898,1751936540138848260),(899,53332622934041),(900,1769950938648330244),(901,1787965337157812228),(902,64987105419145414041182260),(903,1751958533056086060),(904,1823994134176776196),(905,1842008532686258180),(906,139104933036273),(908,10939170840),(909,8855419053362740609158),(910,1080987620258488526),(911,56631627382820),(912,1108003719927685270),(913,2271899778577775274351287710793772),(914,1139547059999326328),(915,25994340200031293565616132),(916,1765480327390117934),(918,563012082606710825),(920,3252517),(922,3350821),(924,3252519),(925,3285287),(927,1769972931565568044),(928,14352044320389790793794),(929,1783483730447679532),(930,14499618272979467206722),(931,1819512527466643500),(932,1842030525603495980),(933,9408961005855583207584),(936,9408979023553701462238),(938,3350833),(941,8892375587506359509128),(943,463926292795170823),(944,68726725288027),(946,29017208394613598147706884),(947,4612140932571314167849),(948,9334998370480559267892),(949,563003285104599072),(950,67627347927078),(952,3252551),(953,3318087),(955,14794766178158820032578),(956,14942340130748496445506),(957,14610298737421724516418),(958,1824007332880343058),(959,1801489334743490578),(960,1837518131762454546),(961,1148557009375109293),(964,3318097),(966,224307217989731),(967,138554573168781),(968,8892344073304956895284),(969,563017029805285453),(970,3187055),(971,8117513257767505510534),(972,9187514500328790679604),(973,32040297783470157602545670),(974,80273342496875),(975,1153054008510218385),(976,756685010740740136),(977,1026900988382969956),(978,1134987379439861884),(979,4686036006804967432233),(980,1143994578694602878),(981,572024229395554336),(984,1080944183911415920),(985,77378263010805780547846252),(986,633901772974222062142908432436),(987,963850593599782998),(988,633900562387636964147134275609),(990,1035908187637710950),(991,684627416702812184),(992,1008886589873487968),(994,14429618309),(995,486444288650321940),(998,70126147096801536703266948),(999,810728206269186100),(1002,17181712591),(1003,9408650191501804625972),(1004,68723033800729),(1005,90718098333721),(1010,16912310364),(1014,1085495068646211720),(1015,8449491560009442959410),(1021,14765301893),(1026,9999654948),(1028,136904097587350),(1030,10000244789),(1031,486444289657053225),(1032,8560320673483221794948),(1033,454900949786730537),(1034,761196308224721044),(1036,135254628819094),(1038,1130538761300140182),(1039,11073396756),(1040,1144032512986611838),(1042,4686036006804967399511),(1043,77380661420849012738400297),(1044,140754200436951),(1045,127008022667411),(1048,572025879535558743),(1050,68726724984891),(1054,1139534411655708806),(1060,14429757573),(1066,2150098844208105591415721020260358),(1072,88255274414892394825711620),(1078,132506520920200),(1080,1117012568181407864),(1081,623994323909329235075456016580),(1082,75263564807862104770158612),(1083,15369183379),(1084,131406069620886),(1085,7932982731445616451604),(1086,1085495068646228164),(1087,1153061709319733421),(1088,77380587633869427754893516),(1090,1040455223410835663),(1092,1116972980930379896),(1094,756688860038086696),(1096,14899929223),(1101,1085494518890414276),(1109,8855450585157538005104),(1116,1819512526996881452),(1122,633902378322602606591707611188),(1130,8855473082259450224692),(1141,463924093772251215),(1142,69827377741886),(1145,1148541614803255456),(1146,1148536116574019782),(1147,56629546762262),(1148,22542538678277),(1149,172881056695185275556332245608118544809988),(1150,572025879736934462),(1151,8254898198),(1152,1148550411634450594),(1154,51682885394454),(1155,508929300297359377),(1156,4161183766),(1157,1153061709319864540),(1158,1148539965200285846),(1159,17114521753),(1161,123709488226454),(1162,14094073989),(1163,14094344325),(1164,633902075796053850299794063534),(1165,26391030702085),(1167,1148557009912430812),(1168,76471790025011701868167220),(1169,141303955292256),(1170,138549270642784),(1171,60480052568134),(1172,140204712886460),(1174,136350247354464),(1176,77077913186856835860447377),(1178,10268639272),(1179,56631627472937),(1180,140204712886453),(1182,17114603740),(1183,140204713124072),(1184,9999712309),(1185,8560172009060684734484),(1186,141295700902008),(1187,1139543212245663940),(1188,1062975421309026473),(1189,9076843046387410722982),(1190,127008023134358),(1191,8053391384),(1192,1148557009375518910),(1193,572017632124526614),(1194,968383332164452484),(1195,12147032088),(1196,15101214925),(1198,13503584177088541343783),(1200,1153054010859290784),(1201,3557064724),(1202,132506520838351),(1203,136905774579798),(1206,98966314582056),(1207,10268082216),(1210,262470492037476332793191841836),(1211,132506654630014),(1212,896315842521899142),(1213,1153060609606779061),(1214,14765711508),(1215,140202833264782),(1218,135254360342663),(1219,810736453881167924),(1220,140203907317905),(1221,69825498669118),(1222,9335052421375286984858),(1225,1153045214363123867),(1227,77380144857964063808397509),(1228,9445746390018014355616),(1230,68727664771125),(1231,68727664812085),(1232,15089936610131060293671),(1233,4026966036),(1234,9076816019291618558130),(1236,121504424476732),(1237,9445881440274957778969),(1238,135254830145686),(1239,69827377725500),(1242,127558718603428),(1245,68725651243059),(1246,12818202662),(1247,13540387581146570522690),(1248,2271904730338006202848682145497134),(1250,4161183782),(1251,9445881522749001547998),(1252,135254830145559),(1253,7181320242),(1254,76171182117838041390874820),(1255,631416523462150734003139920014),(1256,454892702644117542),(1257,76171182117838041390874757),(1258,563012082606932016),(1259,4026966052),(1260,563012082606768164),(1262,1139538264443338957),(1263,463926291520200745),(1264,1153018272368025661),(1265,47832916869145),(1266,68726255394893),(1267,572010485164728400),(1268,633901471333153050184327495884),(1269,572010484829044761),(1270,3557081110),(1271,563017031214399533),(1272,29139205824520),(1274,1148550411634393254),(1276,563017029805252677),(1277,77682671415708311308050484),(1278,60480052248614),(1279,4612194984565687418948),(1280,15503966423),(1281,9335097462319832539309),(1283,47834259308569),(1285,122602056810528),(1286,7895855029175781105673),(1289,83023127379993),(1290,9445881522749001547966),(1292,1085494518219407496),(1293,238708374114467845),(1294,62129655373895),(1296,47833453740054),(1298,1044961022799282309),(1299,563000534983155732),(1300,69827377766453),(1303,68723033915417),(1304,8389042201),(1306,29139205824534),(1308,9371909852130196578344),(1309,999887088206897294),(1310,563017031214735452),(1311,563017031214342189),(1312,8389042196),(1313,311992929939422362203222278210),(1314,67626274054214),(1317,140754200355045),(1318,8560320698774472663204),(1321,1044949475913932933),(1322,14430011540),(1323,4612194980714644938793),(1324,108312969494662),(1325,9445818464106941358256),(1326,74357129206533206764601396),(1327,60480052420678),(1328,495452589698629654),(1329,574473998380395573308752715798),(1330,572024230469492830),(1331,1121523316177813670),(1332,138546988802140),(1334,1108009218089869510),(1335,1108003719121903763),(1336,2028404386586195586886435954900998),(1339,60480052568102),(1340,1117025213370474616),(1341,314470321470415540720478142508),(1342,1148555360443678942),(1344,60480052314153),(1345,572019281995808809),(1346,2576128482901506729126833940480006),(1347,136350717378613),(1349,1153060607928934560),(1350,1062975421309026341),(1351,1153060609606516845),(1352,69827377872990),(1354,98967322140813),(1355,563017031214735420),(1359,9445872513900143747260),(1360,69825297096763),(1362,115461875736729),(1363,572025879736934494),(1366,1085495069048594558),(1367,1013430327111630998),(1368,69827377856604),(1369,138553499295951),(1371,118203875909655),(1373,572019281995890736),(1374,1153054010859184288),(1375,572019282331623472),(1376,56631627399206),(1378,8855121781692070961176),(1379,1071978770998018193),(1382,307042076661112988414421516332),(1385,139100905914530),(1386,69827377872958),(1387,114362363740231),(1392,140754200363223),(1393,563009333827960868),(1394,508960090381459488),(1398,14610330271413866733609),(1399,1787965337627713540),(1400,572019281996062761),(1401,1139543212245418148),(1402,122408425186410819356295234),(1403,123314603042287727034376258),(1404,140754603065566),(1405,572007736318550042),(1406,119688342092277903713206338),(1407,563012082607079492),(1411,1026940575633997924),(1413,572025879736918076),(1414,60480052568105),(1415,8523726907),(1416,68723436593188),(1417,633902378470248625024578281678),(1418,936862535100989575),(1419,7584178224),(1420,68726255132717),(1421,114362498031749),(1422,968371786755506323),(1423,1144034165945630846),(1425,9150242661430939549736),(1427,140202162667727),(1428,14698111124),(1429,5838979091),(1430,4160954387),(1433,69825498669088),(1434,55528894308372),(1435,1823994134646661126),(1436,123709823770784),(1437,9445881513949015679129),(1438,1080994217999442092),(1440,77078171589914098054824056),(1441,47833453936665),(1442,124809201172684),(1444,8191210140627239051399),(1446,17114833111),(1448,441397847687389234),(1449,56631426072617),(1450,56631627399209),(1451,906210194089666827543604756526),(1453,77380661434360918045065336),(1455,1117015317564457080),(1456,56631627259945),(1457,1013431976714674336),(1459,8523227183),(1460,68726725247027),(1462,51682885287958),(1463,1148557009710989502),(1464,802217790180640615974389973017),(1465,936845490254913671),(1467,7584178256),(1468,218258158952452),(1469,1010196855158174857030877593632),(1471,508963389318750249),(1473,8389484636),(1474,68726054076475),(1476,121504558719084),(1478,118211393142934),(1480,9408965508355497582782),(1481,68725651243067),(1482,8389361723),(1483,69827176046639),(1485,140204713017532),(1486,743156063674769425),(1487,7181475876),(1488,1080983771162443888),(1489,81915763957768),(1490,32039854985043497856811012),(1491,563009333827764284),(1493,486444291670548557),(1494,1153061709319864501),(1497,1148550408748531872),(1498,141295700902000),(1499,33853833920188962826453008),(1500,486444287844851717),(1501,277330608654923736974124138512),(1502,72539681652918763341316112),(1503,71335072983970160288530573),(1504,59380540940324),(1506,14429888645),(1507,27491079413798),(1509,454892702778163205),(1511,14430101639),(1514,454917440850272261),(1515,9445881516150925017278),(1517,135254360342735),(1518,1135029716073300092),(1520,77380661380308928101482672),(1521,59380540940356),(1522,1513271053555212304),(1523,55531578957860),(1524,2150158270771006118223683948429316),(1526,127557309087877),(1529,314468809833471633322033012780),(1531,29140078370836),(1532,68723436593172),(1533,633902378359595187678180262094),(1534,77380587633794102684196905),(1536,71335183677961894102401192),(1538,1153061709319905485),(1542,1144046262788169902),(1544,56628204453895),(1545,17614360195764927892965315670062546948),(1546,56631426162767),(1548,7674638256168252850309),(1550,88255311515560969450618884),(1552,68725987065881),(1553,9482765963555997745204),(1554,1153045214564835488),(1555,140752589545632),(1556,563012083211083824),(1557,15369732244),(1558,139103322013844),(1560,17114800369),(1561,77380144830940816776732848),(1562,130298906689604),(1564,508966138030718993),(1565,7785255666367503343748),(1566,508960090381033489),(1567,14429511775),(1569,120960977502356),(1570,572025879736918108),(1572,1121526065091354820),(1574,815243901531111464),(1578,56628204609558),(1579,15369732306),(1581,9445818463006959730857),(1582,563003285842878496),(1583,1121528813467713696),(1585,981897982155882520),(1586,633901773121827541579378098328),(1587,1153045214564843673),(1588,1121520017173348512),(1589,14765670533),(1590,53332488618009),(1591,53329870921750),(1593,17181909223),(1594,123709689569415),(1595,5050887022253606544883087913500724),(1596,51682885484566),(1597,9445881516150320775343),(1599,14094540948),(1600,51682885484569),(1601,1153054010859307228),(1602,170161456337575601869779096912309474443270),(1603,9445854489601129496616),(1604,563000534513369133),(1605,47834259144711),(1607,1085497268072390852),(1608,1153061708313141438),(1609,1044962121572974728),(1610,9445881521099398504670),(1612,1013431976714305617),(1614,463922444504473622),(1617,1153061707440586897),(1618,1135039063399170237),(1619,1148550411231821977),(1620,6912761897),(1621,1040449725517054102),(1622,47833453633555),(1623,15369650324),(1625,626467786025566774630070681732),(1626,1031414484554457148),(1627,4094124070),(1630,6912614447),(1632,563012082607030308),(1633,131398552535110),(1635,140754200436967),(1636,436900846270357521),(1639,436871705521192977),(1640,135254830145734),(1641,1108007568553951367),(1642,16980304077),(1643,1080994217999245484),(1645,15369142419),(1646,136904097587335),(1647,9408974522701712081044),(1648,47832916992025),(1651,508960090515251217),(1652,15503909014),(1653,633902378433382155176388477076),(1654,12027628455864977121286),(1655,15503908959),(1656,47830433693704),(1657,15369691284),(1658,5838782483),(1659,1139548159443050557),(1660,1031448572636012581),(1661,53332488618001),(1662,68726725287996),(1663,563012082741321764),(1666,53332421533776),(1669,1801492083522560018),(1670,122060220211335),(1671,2292162378722577750530310229311524),(1672,127008694296791),(1673,69826371084375),(1674,69826370846742),(1676,2576128491667288936085707345477676),(1677,124809335308436),(1678,53332622811168),(1680,252559716987521837668862312452),(1681,262463237744553761983627837444),(1682,8412679160296561352741),(1683,122060220711065),(1684,19948751844240868136501252),(1685,1319590975911280644),(1686,572024230469533775),(1687,572017631654699070),(1688,1008926177124515936),(1689,262474421489161483201370275844),(1690,60480052051990),(1691,119687567288493311217205314),(1692,14765203589),(1693,120960239321221),(1694,38387158331941709458644996),(1695,262463237744553761984097738756),(1696,68726725271643),(1697,508967237542346769),(1698,15503908887),(1700,9076870068535266394247),(1703,56629010014249),(1704,97317852356646),(1705,69827377856572),(1706,21103969149531606475260609450996088876),(1707,56628070391816),(1708,1085497267938148548),(1709,10805313560),(1712,2576128492272047002810898635546668),(1713,119687825601463185150787625),(1714,309519165997544756919495245870),(1715,56628405936150),(1716,463918593932075033),(1717,981897982156111924),(1720,463922444504473625),(1721,2804215876716876439558),(1722,463926290513526825),(1723,486445391383273513),(1724,216195324652494865),(1726,572018181947047958),(1728,6308945939),(1729,11342733336),(1731,55531914371117),(1732,56629009915926),(1733,1135030815786934396),(1734,1652879341253935148),(1735,279808000370424893023302664236),(1736,4612194981816908029993),(1737,563003286044237904),(1738,279807395833728110513388732462),(1741,1035947774888738918),(1743,572024229798355023),(1744,68726724976693),(1745,4058770141607484596265),(1747,141304357847136),(1749,981897982156013608),(1751,563012082606833700),(1753,1153061707239112815),(1754,8744801638765108428936),(1755,633898146381262183640384176297),(1756,508963388110798895),(1757,10847144917140509089798),(1758,125908712800453),(1759,999887088273965119),(1760,572024230469156911),(1761,572019282331172911),(1762,9372031488361724780718),(1764,14610393321808985440300),(1767,1148554260529291384),(1768,8412526014271543156788),(1769,1116976830361927800),(1770,47830903496724),(1771,1117016417612955768),(1774,2150175607069896720337864199553028),(1777,463924093772226582),(1778,60480052543535),(1779,62129319985199),(1780,810732055700734004),(1781,140204511797470),(1782,62129655373872),(1784,932333093527847048),(1785,140204511797343),(1787,9335065932723052249140),(1789,8560325195776425787526),(1791,1112516666678870180),(1794,2555846079644826292149080385855510),(1798,9113637413006729183379),(1800,990880989202030740),(1801,1148557008569884834),(1802,9445881522749001294014),(1806,140754200477925),(1809,418872699906048006),(1813,1044961022799421573),(1814,9445872508951535780002),(1815,22541666254865),(1816,114362498449417),(1821,140754603090127),(1822,1139533865859792992),(1824,391835709717291015),(1828,140752589545625),(1831,38387564236863727164506116),(1832,262474119257666047147430453287),(1833,311994441502579288907440308268),(1834,238718270792957957),(1835,508967236468842544),(1836,1153060607929049248),(1841,74961813071865716085694484),(1842,33551602663466231138934790),(1846,77380587588826833874542796),(1849,1139532215585407016),(1850,16980582631),(1852,684626314707345432),(1853,1148557008704340130),(1856,1044961022799741061),(1857,1139547059931512928),(1858,139104864895072),(1859,1139532215585505332),(1862,8301967182756507205777),(1863,15504023716),(1865,32038969464754120205443078),(1866,139103321882676),(1869,1819512527668027438),(1871,8560329651540653170713),(1872,252569087675446006927650267140),(1877,8523080338336983064600),(1881,76473081297118850762317849),(1883,51683154124822),(1884,69825095983126),(1885,55529364168745),(1886,14765744276),(1887,55528894382085),(1888,77380587633869427754885324),(1891,16980336836),(1895,47832312840217),(1896,53332152852505),(1899,436896995362414609),(1907,53332152623124),(1908,10939998260),(1909,65894242622850078675615876),(1910,140754200477937),(1912,454892702778335257),(1914,810731505945059460),(1925,463918595072925721),(1929,1153045214430617753),(1932,1153045214564942029),(1933,2251609936497372893390938084573223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2742652 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ba446280e710e9 0x1fac0ba823b09a6 0x2194095885905ea 0x21d661888648257) (w 0x12d426e85091ad5 0x62c22c874b0a86 0xa3c6bc474b8dd2 0x218c3a587cb118b)) (q (w 0x31cc42e81d710ea 0x20e417a87eb0dd2 0x1d2e42c886505e6 0x19a434d85bd02a5) (w 0xbd43f587d71be6 0x4ac42b874b0a3e 0x4ae432823b0d3e 0x13bc17987b91071))) (q (q (w 0xbd43f5812b10d2 0x3a7c42e474b90ca 0x20e43a58683193a 0x4ac43484ef05e6) (w 0x219417a87eb021e 0x1bf42ce86848d07 0x1d2e37e8cc68b3b 0x215c3dcc6fd1051)) (q (w 0x218a3ebc8650d06 0x8ec34487d7147a 0x1f5e095886910ca 0x216c2ce8c7710c5) (w 0x21a411d86890fae 0x1a0c42b86790256 0x2b0442d47d790ca 0x134c11d48298706)))) (q (q (q (w 0x218c4fd8cc690eb 0x8ec2a88a3d0d4a 0x216c1c080b891a3 0x202c24f884911a2) (w 0x139c33c823b0d12 0x1a0c42b88750fae 0x127e095886910ca 0x15242ba838319a1)) (q (w 0x127c42e81d70cf2 0x215c43a87d709ce 0x219417988390d06 0xcd419b86029093) (w 0x167443188d50d92 0x13c424f884910b6 0x19e443a87d709d6 0x1a24429868310ae))) (q (q (w 0x219411d812b10d2 0x139c2778a5c893f 0x185e30b86208c07 0x2e242a284310c71) (w 0x216c66388630b86 0x1bfc0c2823b1496 0x219409588690f32 0x1eca341c49f10b2)) (q (w 0xccc0c286830506 0x216c43185c311da 0x8ec3448a4b198e 0x127c42c87990dfe) (w 0x1a0e095886910ca 0x216c3d9c4c71889 0x139c11d8a4b18d2 0x1bfc4318683030a))))) (q (q (q (q (w 0x21a424f88590f32 0x19dc2c888650256 0x127c42c86ff0f32 0x4ae432812b10d2) (w 0x35aa24fc44f1865 0x12f433945798af2 0x36606a80d9093a 0x4da25ec5d9191d)) (q (w 0x5e409a459182f2 0x1b6669c86d88d07 0x71c26380430901 0x219c2e085db1562) (w 0x15444908c8f0ac6 0x162c314854d0ad2 0x18b6316890c8903 0x1faa3ccc1210f9d))) (q (q (w 0x349a3ebc1791a4e 0x212631785df0836 0x1faa43ac4df10b1 0x137c42c8c6d1092) (w 0x212674384c70862 0x23462208d111ad5 0xfd46b5844109c9 0x32bc6e848d99092)) (q (w 0x5a42f985c70c66 0x21a433d83430db6 0x5d43f5852909de 0x12ec42c853302e2) (w 0x236423584d70972 0x131c2188a0110ae 0x218c42488670bbe 0x1e4626b879091b3)))) (q (q (q (w 0x1bb464a48dd91b2 0x1fac08e809091df 0x3342478c67f02ea 0x240e33f85df0836) (w 0x240c6b588f10a65 0xfd42ef84c70862 0x23ba478c8dd10b2 0x13bc43484e50972)) (q (w 0x10c447888570a52 0x23641fa85df098e 0x236642488dd10b2 0x216c56081d712d9) (w 0x198455885c10abe 0x474316809110d2 0x12cc1d183a9096e 0x177c263880b0706))) (q (q (w 0x2174424886707ea 0xea62ef8d2711b2 0x1fac263843118d9 0x110435043a98752) (w 0xea61fa83a910b2 0x11da316c0a102cd 0x14e426b8d6b0686 0x171c48a453987ea)) (q (w 0x1fac1a181691bd2 0x31b425d84b702e2 0x14e442c84e50a66 0xfd42ef84c70862) (w 0xa2468c44b79092 0x1f2c53285c90c6e 0x112443188d5172a 0x279c42c84d70f22)))))) (q (q (q (q (q (w 0x1a244d78ab10486 0xea442b84b710d2 0x212443388d910ba 0x131c218885f10a6) (w 0x19e466843a98256 0x14e62ed8c8e896f 0x21622e3c0e714a9 0x10ec29745df89a6)) (q (w 0xdcc2888d6a8a5f 0x1b6424d841d08f6 0x3042350c4690752 0x145c6b540b7816e) (w 0x308c18446d98a22 0x8ec432862f10b2 0xea401d47918d3e 0x1a7c11d88650c5e))) (q (q (w 0x219401d862e9093 0xd2246cc69f0476 0x29412a43498cfa 0x2362052c29d0302) (w 0x12cc1d8425589b6 0x202c12a8cd506ee 0x1a7c11d88650c5e 0x12846b542559092)) (q (w 0x18bc37c803f0612 0x169434f823b10ca 0x95c1d9403f84aa 0x2164679837704ab) (w 0x2194317838d007e 0xfe424869f0476 0xea12bc6e30691 0x8ec432862f1d0e)))) (q (q (q (w 0x161201fc03f0d3e 0xe4c2a6858f04f6 0xa7630f86250cfe 0x18ba1a4c3770765) (w 0x128601f885b0e1a 0x30ea2c2c4591945 0x11a4317461f810a 0x189634f823b10ca)) (q (w 0x8ec4328cd50c5d 0x174c6b0470d8d3e 0x131c34c82370a5a 0x19fc440885d11aa) (w 0x217c4298bdb0cbe 0x2164314803f10b6 0x101c40584b31d2a 0x18bc6b58b2710d2))) (q (q (w 0x1a7c11d88650c4a 0x47436c849a846f 0x2162424c7eb0d33 0x212411b8e9502ea) (w 0x2194317880b0966 0x3b0211bc69f0476 0x18a401f82370d2e 0x8ec432862f19aa)) (q (w 0x128443442378d3e 0x8ec43282370dc6 0x101c3b444a18d3e 0x15242e98617045e) (w 0x224442e88d50242 0x335436c8a010936 0x8dc37188690942 0x18bc242885f10a6))))) (q (q (q (q (w 0x1894314803f10b6 0x8ec4328e9510b2 0x19f43a842378d3e 0x115c6fb853a8943) (w 0x8dc43188591846 0x12cc022898c8c2f 0x202c2348cd508f6 0x8ec432862f072a)) (q (w 0x2194317897d0d3e 0x3a1c312c69f0476 0x2194317838d09ce 0x18923a8c69f0476) (w 0x185c0bb852d098e 0x8ec432862f071a 0x335436c46178d3e 0x219431787510c2e))) (q (q (w 0x185e3e5869f0476 0x19342ee83a50ae5 0x202c37b82b10c96 0x218c2f9861708b6) (w 0xfc42d8927046e 0x18bc1c9885d0706 0xe9634f823b10ca 0xabe22d85a9055d)) (q (w 0x308c3c8870d0f69 0x21943178859046e 0x1e622b9c69f0476 0x139c2eec49b1122) (w 0xe9428885dc8c2f 0x1a7c11d88650c5e 0x2194317846f18d6 0x35ac743869f0476)))) (q (q (q (w 0x5dc3e546258e1a 0x2c340eb8d7c8e1b 0x4142d4885d1072 0x180c24d8bed0cfe) (w 0x216c31784e70c2e 0x218c3128443074a 0x219401f8573046e 0x128201fc69f0476)) (q (w 0xfc43446038c22 0x8dc43186250c06 0x1a7c11d88650c5e 0x131c69d85dc807f) (w 0x2b1c3e587d70a5a 0x218c3128443074a 0x8ec432862f046e 0x347230bc5730d3e))) (q (q (w 0x18843b7874502ea 0x1b1c42e86510d1e 0x214c30b85f30c1a 0x21a4203848510be) (w 0x8dc43186250c06 0x1a7c11d88650c5e 0x219431788490ae6 0xf3c1d2869f0476)) (q (w 0x18bc28b803f0c4a 0x189434f823b10ca 0x184428a84a0807f 0x18bc234803e846f) (w 0xfe34f823b10ca 0x30121d2c44b0d95 0xea429f444b8dbe 0x1bb431344a18a86))))))) (q (q (q (q (q (q (w 0x2ea2b9c6490c9e 0x4c0ae46038cfa 0x57637b867d0c06 0x32aa301c3431691) (w 0x1c0429b439f873e 0x40c63f45378562 0x4400c849b0db2 0x18460918469072a)) (q (w 0x126c1d983730db1 0x184403f811f0d42 0x31fc34c4611872a 0x216c2a485750706) (w 0x217443b80f903ae 0x2144a688390f9e 0x4742348611011a 0x128637784a08c2f))) (q (q (w 0x184409c46258a0a 0x185c0be813d01f2 0x18c6df4139823a 0x3e432c87cf05be) (w 0x75c09e857501fa 0x15d61c1896f02fa 0x337440480d506d1 0x48c1cf44b7896e)) (q (w 0x185e340812a873f 0xd1e2738139068d 0x12d41a386cf10b1 0x189e0918798868f) (w 0x25f234cc23f0ab5 0x12ec7064347868e 0x177431384b3093a 0x202c30883790f9e)))) (q (q (q (w 0x11a423e834708d2 0xb9415e8f1a868f 0x13ac5f98ad505c2 0xd1c23f45dd8e0e) (w 0xd1e2348c7f08d2 0x217c42981050bb9 0x19fc6aa885c8c23 0x2ccc2738611093a)) (q (w 0xc64190852d0f56 0x219c3448175135e 0x131c26e84e310b2 0x1fac234885f10a6) (w 0x2e12308c3e30272 0x17d453d85d10a92 0x19fc56a877f10ba 0x1ddc5f987ad020e))) (q (q (w 0x13ac57a85dd093a 0x2ac4383824309ce 0x11a4242885f10a6 0x134c4d781390fd6) (w 0xf8e42c83e30bbb 0x1a241f181750f55 0xf8e42c81390fd6 0xf8c313c03f10cd)) (q (w 0x3921f1c46912b2 0x114c21f46a18e02 0x217c42983df10c6 0xfcc433885b0c22) (w 0xf4c23483cf0af2 0xd1c1f180d50272 0xfcc0b8813087e7 0x41407381390fd6))))) (q (q (q (q (w 0xcba1f9c34707c6 0x2164098832f8272 0x1fac1f1810507e6 0xf8e1a380e70272) (w 0x12ca1f9c0190b41 0xfa42ee44539016 0x31b443384f11562 0xf642638e870a5a)) (q (w 0x4c4082849b08a6 0xf8c0ba834701ce 0x13122bcc1390fd6 0x15e4022c47b008a) (w 0x126c24e865f08a6 0x4141f184691016 0x39c3f581750262 0x1b6409c834707e6))) (q (q (w 0xf421f445387c6 0x1b43e58449014e 0x4c4099817102e6 0x10fe07381390fd6) (w 0x35ac21f81051225 0xf8c2298859068e 0xd1c09c81be868f 0x2c720dfc45310b2)) (q (w 0x134c31343478286 0x10fe34d8bfa87c7 0x113446884571ad6 0x1bbc668853b0836) (w 0x6fc434867d0a0a 0x14ee3768bd688a7 0x131c22983e310b1 0xc1c13e89c687c7)))) (q (q (q (w 0x1b7c183c6950daa 0x12b626b84ac88a7 0x1aac32880b70a55 0xadc4d180ed0d52) (w 0xa44b1452b863e 0x10122bcca1b01e6 0x3c43f845a1977e 0x3632308c8570bbb)) (q (w 0x23b41d28aa104da 0x1b2e34484f31a26 0x222a015c02b06e1 0x11cc4d246cf801e) (w 0x1b6607d82d688e7 0x1bd600486f51059 0x158e2b18a2506cd 0x7143a8c22f0f61))) (q (q (w 0x2441645638ac6 0x1dde27186b88ed3 0x11fa3bfcdbd0abd 0xf5a3c8c46b07e6) (w 0x36aa3ccc0f901fa 0x2ba3d6c4d709ba 0xddc29c40af81f6 0x1ec622783ba8a73)) (q (w 0x13e028804f1441 0x1c2a028c0f10319 0x20b20c6c2031c82 0x15823dac00912ee) (w 0x6740cb85d70b3e 0x249a004c009105a 0xb8a0cecac112ba 0x1b6a2b0c2e11b76)))))) (q (q (q (q (q (w 0x1f5e34386511986 0x20b6476826d1521 0x212626b84dd10e1 0x1da2440caad0ed1) (w 0x1bb471d46e18dc2 0x236626f8e3c91a3 0x3a32057c0ff015d 0x137478c40ff8306)) (q (w 0x5562d281548307 0x127a237c46f0b11 0x1bdc716449f8b3e 0x16fe2d885be8b13) (w 0x6da356c5b30d59 0xf84213415582aa 0x109e1ba84bc836f 0x354a25ec99713d1))) (q (q (w 0x68c0fb823d0472 0x354c12089d68347 0x1a243614239863a 0xc846a946c3879a) (w 0x23be5e381f691bb 0x9b4315840d0d59 0x23b4548852914f6 0xbfc17e82e08d5b)) (q (w 0x15342c7894a85ff 0x1e6c24748f18cfe 0x16ba3cdc10f140e 0x5344d745af881e) (w 0x102c548414b8296 0x3c427414d881a 0x99413685769207 0x14c628085309223)))) (q (q (q (w 0x24561e683870e25 0x5aa48ec2f3109d 0xbac11d40dd81ba 0x24740eb89ed02d7) (w 0x11c6c582069243 0x41408788a10cf2 0x248c17a88011242 0x8d445f40478a3e)) (q (w 0x147c4918a4b02d6 0x200448e80471196 0x75c47b404785ea 0x3445a88b2c923b) (w 0x1cbc3878705057a 0x2f8c0178241183a 0x315a068c5490e3e 0x254a120c46b09ae))) (q (q (w 0x43c18584ef0ada 0x1a6c28986d48adb 0x24862c983a08e0b 0x258a491c04d009d) (w 0x2f82495c9d71d26 0xddc359492f8dda 0x157a359c54d1d1e 0x25a499c3751b6a)) (q (w 0x24ee38587131a6e 0x4da4a5c14302a5 0x1daa13cc13104f2 0x13b427483cd15ee) (w 0x134c433476b96f6 0x257622b8ca692b7 0xea41dd89210765 0x37a41bc80851a72))))) (q (q (q (q (w 0x20a2490c1390236 0x20a61dd83b30b3e 0x216c00e82711619 0x75c414837706e6) (w 0x164c0b1892e84e3 0x1bb4405827110ba 0x14ca138c34311a2 0x9c4218845b0e1a)) (q (w 0x134c07e80f90f9e 0xbc441c817d027a 0xfc433895d10b2 0x11f2138c8d11242) (w 0x8b44fa470d8752 0x355c0fd885d039e 0x6ac303422d80da 0x7e43af8b0d126e))) (q (q (w 0x164c497460783ae 0xa0c142860710ba 0x18a409c885710a6 0x216c386822d0d7a) (w 0x32c23680f910ee 0x1fc2b588390f9e 0x8b6036808d010a 0xa162e78d871aa5)) (q (w 0x2bec2968149135d 0x20b2303c4ef0992 0x4e442b470d89de 0x26b45098cf28ebf) (w 0xbfc4d087ba8f9f 0x6744938ac10486 0x216c51e86a90d4a 0x217c1a187cf0fae)))) (q (q (q (w 0x41409c87eb07c6 0x11a424c8383135a 0x21740df88690cfa 0x14b4299840b1402) (w 0x6fc43483e30a32 0x12fa197c627065e 0x256c35286530d16 0x217c31c84370866)) (q (w 0x98a1f1c86710c6 0xecc22283a908a2 0x1282044c3770112 0x18ba131c859130e) (w 0xcbc42c44a1865e 0x19f437188268f9f 0x18bc0df88690d2a 0x1f5e11d886510ce))) (q (q (w 0x202c19788751cf5 0x1f5c42e81bf10d2 0x219c11d88650c5e 0x1a2c5d2814e8477) (w 0x2b8c51e86ab0356 0xf7c434414f8b86 0x209e269823a8faf 0x20b6095868105f1)) (q (w 0x217c1ef487583da 0x21a2490c23b10a6 0x261c131853d1712 0x14840a7495b90b2) (w 0x214c42f84e712b6 0x279421888750b86 0x27940a745218476 0x131c47987d6829f)))))))) (q (q (q (q (q (q (q (w 0xf8c42c8987029e 0x18e420684310a42 0x18a4429885f1852 0x21d411d85c30d3e) (w 0xb8a0a7c8750ebe 0x7bc3468aed0222 0x2b8c51e8b690356 0x53c2e1885310be)) (q (w 0x8ec43a813910ae 0x11221f1c8270273 0x61c479860509fe 0x112449088688893) (w 0x4e426383e310b2 0x21d40a7828f0f96 0x131c22485de8273 0x8ec09c87a710d2))) (q (q (w 0x170c6d18c28829f 0x7bc11883b687c7 0x363c4f286390ad6 0x53c51e868b0d1a) (w 0x1a042d688530166 0x18a42a8856903da 0x2f040d28be306de 0x4e409583e30b86)) (q (w 0x17c20040b38476 0xec41dd89870c4a 0x18e442c843104c6 0x2cc3e5828f1872) (w 0x2f8c3d3836f10d2 0x154409586810b5a 0x8ec2e1862903da 0x31b2059c1390ad2)))) (q (q (q (w 0x2be2095c3e5099e 0x2e920a7c6ef0a0a 0x217c09585c30ec2 0x125c6b8412b90a6) (w 0x1bbc0a788570686 0x17cc2fb812b10b2 0x21a45e083e30356 0x4e42e18be30f4e)) (q (w 0x2ce11d80b30fd6 0x120a095c1bf10ad 0xe44da413986fe 0x2d4a0a7c66d0f9a) (w 0x1c0414042318cb2 0x98e69588608477 0x2732140c4d318d9 0xddc14f855f07fe))) (q (q (w 0xdfe30b88650c5e 0x34ca1f1c8d51061 0x1e4c2944449804e 0x11b41074497899e) (w 0x148654b885a8a0b 0x15a6158845b16e5 0x16b66b584ad16c5 0x24bc0e383a90ff5)) (q (w 0x202c29c8e8f02c6 0x8b413845398b3e 0x9c637689ab0fd6 0xedc1d4814f08f5) (w 0x9c41c183770762 0x9c62cf853910ba 0xdfa29cc58f0d65 0x9521bfc58f0a9a))))) (q (q (q (q (w 0x32bc5a983a90706 0x20e4336854718ae 0x33e40fb425586ee 0x177e21d828f0c72) (w 0x195c24684e70ae9 0xe0c48e8b53020a 0x177c3e5856b0112 0xdfc42e81d704aa)) (q (w 0xddc1388863105a 0x215c434883910b6 0x1c146b54089865e 0x1bb4405867b1202) (w 0x20a212ac34311a2 0x1fac2278373045a 0x139c2898d711ad6 0x75c58685f30dae))) (q (q (w 0x23441a1825510ba 0x218c376832f10ae 0x20e442c80890166 0x75c349408990d2) (w 0x279a116cbf31382 0x2cc116840d09a6 0x20c4386885310be 0x215c277849711da)) (q (w 0x2172116c689037e 0x16ec6cf84610902 0x9560df88570d12 0x75c05881a30e25) (w 0x9545f989c1079a 0x20c4386885310c6 0x13bc24b88ed1b02 0x8b442d83770d12)))) (q (q (q (w 0x217c0df88570c0e 0xdfc41641a39072 0x216c0d1862907c6 0x6fc42b8607045a) (w 0x22642c80891072 0x68e30b84a110c9 0x21640d1808910cd 0xbc474f87ea8113)) (q (w 0x21640df88570112 0x8b604485a90347 0x43c12ac56d16d9 0x217417887eb04e3) (w 0x215c2778089045a 0x68a116c859037e 0x219c11683e30b36 0x6fc42b8859007e))) (q (q (w 0xbc4044403f8112 0x10cc27685288347 0x153417f8520845b 0x1d6443185e10672) (w 0x1ce44fa859b0cf6 0xe14329856110ba 0x73c13280570706 0xa54249848f120a)) (q (w 0x68c3f5810f1902 0x21a404481ed09da 0x12143178867007e 0xfe42c861710ca) (w 0x7b442980e91a51 0x248c01381310112 0x2263f5810f026a 0x248c044843917d1)))))) (q (q (q (q (q (w 0x317409a8131004e 0x43c01f885310be 0x18bc43388590fd6 0x5d430b8865090a) (w 0x1fac63688590fd6 0x18bc43384d310b2 0x216430b8865090a 0x1f3c42b403f8346)) (q (w 0x6fc317403f807e 0x68e3808c828113 0x12b217fc23b007d 0xbfc01f87010faa) (w 0xcbe49e803e85ff 0x6142a1437f8752 0xcbc25685090753 0x21a401f837f0dde))) (q (q (w 0xdfe1ec843e865f 0x18cc31b823d0145 0x22604488668147 0x25b21f1c1bf065d) (w 0x2ce17f88630166 0xbfc34f82f10a71 0x17cc153440d8c4e 0x10343f5810f0a3a)) (q (w 0xa9e19783e310ae 0x216a1f1c10f0805 0x217c153840387be 0x218c197862710a6) (w 0x172c46e42a785fe 0x6fe0df88571a32 0xf9c19a83371522 0x214c42f82a715aa)))) (q (q (q (w 0x189c34482ff10c6 0x217c0df42a7865e 0x1a241f381bf90a6 0x2a4456a8337066a) (w 0xcbc17f88d510c6 0x100a153c627054e 0x217c1c785ad0482 0xbfc431832f10a6)) (q (w 0xfc0c2803f054e 0x100e19788ed09ce 0x1fac62b80b310b5 0x124c246810f08c2) (w 0xe4c1c78857095a 0x1b141538383007e 0x2a4201fc32f0806 0xcbc17f8863037e))) (q (q (w 0x2b541f38335066e 0x218c1978689007e 0x2194197808905fe 0xf24095403f8c2e) (w 0x23542b786510d92 0xa9c1c1803f10ba 0x23ba01fc2ff065e 0xba401f408983a2)) (q (w 0xff46a8849e8167 0xac45068d568257 0xc8c01f41bf8506 0xbfe22b8db6854f) (w 0x6941458093048d 0xfa049c5cf1b0e 0xfac4fc42478656 0xfc30889a28517))))) (q (q (q (q (w 0xc4c09388170646 0xcbe03483b68657 0x278c19c82bd05c5 0x123c75084ef03ae) (w 0x1d742438075021e 0x721e4cb37052a 0xf22201c46f099a 0x4d4098826d01d2)) (q (w 0x75c78589e31a6a 0x10360188ba48793 0x10e62428cf30009 0x1c8a21fc6ef0b09) (w 0x1b2420a89751b82 0x14545a0446f91da 0x4e626e81388903 0x121e27785bb097d))) (q (q (w 0x22b2177c2ef007d 0x28a4470449f9452 0x12b63338b528943 0x231a25fc2eb007d) (w 0x1ff46b484cd98e6 0x212c37f82f5097e 0x30945d0451d85e6 0x13745d0452182ae)) (q (w 0x14e637f841109ae 0x22aa2b0c6ff18e5 0x104429f854509fa 0x1bfc28e889d0a72) (w 0x146440e8dea8823 0xadc0eb82e3020a 0x14e6425851d8cf2 0xa6c2b5c077176d)))) (q (q (q (w 0x35d465b824303f2 0x238c0eb8d771d76 0x212c0d488cf0a72 0x387445d82f3099a) (w 0x315442545398cf2 0x2274266810f056e 0x133617987fd0a72 0x2384374849f11c5)) (q (w 0xbd420884cd0de6 0x35a44284411897e 0xf0a24fc8a3119a 0xddc65789b50086) (w 0x35a445a43c38b4e 0x198433183c318e6 0x133616386fd1dda 0x12fc20882f3046a))) (q (q (w 0x4cc0bc807a8a73 0x304c38b80eb0212 0x3dc0d781b10e1e 0x211c6708337066a) (w 0x2114086810f056e 0x1c27785391086 0x169c6398215093e 0x3bb433086630786)) (q (w 0xb1c20882f30dfa 0x278475d407b897e 0x75c6ba89c50506 0x1ec44a883f112e) (w 0x3bb433086630786 0xbcc37e82c718e6 0x15aa03dc4bf0822 0x16c411e829b196e))))))) (q (q (q (q (q (q (w 0x35dc6ba8ebb03f2 0x3712084c1d70352 0xd2c323864f04fa 0x4ce28c8dea821b) (w 0x1bf42d38ae100f5 0x176c48c407b8822 0x8f61a5833b067e 0xd6a13ecaef15f9)) (q (w 0x17041418313021a 0x1fdc6bb8d751d76 0x1fa437e8c73042a 0xf0a086c5a705e6) (w 0xcee2ce86610cc6 0xbcc25f82c70fea 0x43420882f500f6 0x104425f82f500f6))) (q (q (w 0x198c1e187f480f7 0xb1c776810d0cc2 0x1fb2086c2f30dfa 0x115c4cc840100be) (w 0x854570849e867f 0x1bf42d382f318e6 0xbd425f8411021a 0x2c1c0848d9a8697)) (q (w 0x129425e84291b56 0x31cc26f833f0762 0x115c2a284b50b4e 0x137417986fd18be) (w 0x2b8437e84570a8a 0x210219fc5a70dfa 0x229a252c10f1ace 0x1ee444984a518e6)))) (q (q (q (w 0x434179833f0dfa 0xbd425f841100f6 0x133444a407b8696 0x321a086c1c9046a) (w 0x1bf40b8810d1d9e 0xd4c2c4410d8b4e 0xcea086c10d0012 0x42446541c9858e)) (q (w 0x127c518884f117e 0x724639821515c2 0x169c37e807b021a 0xc7c75d410d85e6) (w 0x198c1e187f50393 0xb1c37e8eed0cc2 0xbd408682f30fd2 0x197c5478d76846b))) (q (q (w 0x2a42c48eed0fea 0xb1c37e82351002 0xbcc1a987e90fce 0x2a617a810d00f6) (w 0x169c0548ae10fe1 0x12fc37e82f5021a 0x1ff4767803e8153 0x1ec17a82eb02e2)) (q (w 0xd6470e410d8152 0xd6463942358cf2 0x147408488e28677 0x8d445d833b118e) (w 0xbcc425810d113a 0x2a43fe82eb007e 0x238203dc2f500f6 0x4a40fc4109945e))))) (q (q (q (q (w 0x41c0858a8512c6 0x75c4e28d67066a 0x33541968ba0821b 0x8d637c830909be) (w 0x2382138c4ef04e1 0x32f4137433b9462 0xcdc133860103ba 0xd2e00788de867f)) (q (w 0x31bc1e1c57915dd 0x13845d0441182ea 0x1be418481851516 0xc542088742893f) (w 0xd2c44e849f115a 0x3dc05a823f0592 0xadc44188cf067e 0x2d9c137434b918e))) (q (q (w 0x238c1a5833a84df 0x2d3444e434b80f6 0x129619d800f093f 0xd2a25ec3171725) (w 0xd2e03d88df094a 0x127a0e5c1a90395 0x49c163833b1d66 0x8d444e433b8696)) (q (w 0x42409382c71d66 0x5d40984109856e 0x2d444e82c91a8a 0x49c1638eb301ee) (w 0x238c08488ad0942 0x22ea07bc34b0676 0x2054679884b1d76 0x212c26387668213)))) (q (q (q (w 0x33cc1788d391176 0x46408f81ad0ea2 0xb26178884a846b 0x22ec26988e10ece) (w 0xb340cf80e7196a 0x3dc3fe82b713ae 0xcee470831f11c2 0x4640d687c50ea1)) (q (w 0x277c164434b823e 0x33cc52a88bb06de 0xb261a58ce9118e 0x22ec5f18cf71345) (w 0x231c1b7837708f2 0x10745d0449f81ce 0x136424f8ec70766 0x6b403f83950936))) (q (q (w 0x33541a58ce90592 0xcec3fe800f113a 0xb2607b807b11be 0xc7c0d682350211) (w 0x624244839511c2 0x25042414109915a 0x135c14c83a3046b 0x26a459c433b863e)) (q (w 0xdcc11a434b8312 0xcec1a58ba109ba 0x6244718689063e 0x181211ac00f11c2) (w 0xcc40ab852109ae 0x42444e82351b4e 0x3842084c8ad0312 0xe6c4708769101a)))))) (q (q (q (q (q (w 0x1ff428084d70312 0x369c198852082af 0x131c4ce4235915a 0x23840c4833b9672) (w 0x392437c88e10d12 0x120c03f81ac8697 0x113426e83730766 0x8d4471834b1742)) (q (w 0x22b40c4810902ae 0x237c07b87fd0592 0x137413540f780f6 0x281c01c8ad68213) (w 0x1a24354831305ae 0x8d4263844111c6 0x118423584831742 0x245c1bc81390ce2))) (q (q (w 0x3c470851f0202 0x195c645879a8273 0x1c7c2ac86cb0cb2 0xb5c558819f0b9a) (w 0x1a2435483130642 0x8d45d088e3080e 0x135c26e836f1176 0x6e40c88cdb098e)) (q (w 0x4e43a880fb0586 0xfc467800f11c2 0x3dc05987fd0a3e 0x244a09cc07b11be) (w 0x135c5d081578242 0x6b623881b912b2 0x22740d68bc50ea1 0x4e607b803f0272)))) (q (q (q (w 0x8d44c984d704b5 0x22ea0d6c51f1b4e 0x5b42e6805b0692 0x1b24689833317e6) (w 0x1aa455885f30642 0x142c05684c7085e 0x31d420383911672 0x1a2444188cf1742)) (q (w 0x4c2056c00f11c2 0x116407387dd02e6 0x2b426b829908fa 0x14f211ac10f12b2) (w 0x31d405684e709ba 0x8d4230846b091e 0x227408781ad11c6 0x2cc3fe81390982))) (q (q (w 0x2b603d88df01ee 0x2b209cc3910761 0x99429240ad830a 0x2da435588ff05c6) (w 0x2ef40d6c3e90d4a 0x14cc62e84ed09de 0x233c26981751842 0x3c47087fd021e)) (q (w 0x22b403d88df113a 0x3a46ee4235815a 0x9c0928c2104b7 0x5e41ed81350262) (w 0x43c44188cf046a 0x227400788e10ffa 0x2b4456807b11be 0x9e07b803f05d2))))) (q (q (q (q (w 0xe5409b82a50a65 0x131c3a88175046b 0xddc01d80e701f6 0x212c0028bc50872) (w 0xba43fe848505ce 0x22b401380f7007e 0x1a741884027815a 0x26ea056c2330686)) (q (w 0x3de517831f09a6 0x81a135c00f11c1 0x354a103c4570e02 0xe3c44d42a5863e) (w 0xc462c986148593 0x20021a4c5c10549 0x125c356434b85d2 0xc8418c86071562))) (q (q (w 0xc862698689135e 0x225a1cdc03707ad 0x3c44943a3801e 0x10e61f68d72885f) (w 0x3c44a8d251781 0x3c44a44718746 0x1c7c1f6802a8913 0xffc624402b9782)) (q (w 0x153474089d30702 0x17bc60043818b1a 0x94c1c081c687db 0x11c45843819892) (w 0x127e13c876a808f 0x2c2a002c005007d 0x18a403d44a1863e 0x18341cc8582894b)))) (q (q (q (w 0xee431e8c0c8733 0x299c194827b00ba 0xde4410405d8a9a 0x9ee67485971926) (w 0x11f463f84b5163d 0x1ea42c18a6f0852 0x9ec04080870402 0x165c50084690726)) (q (w 0x28bc47442018cee 0xadc10088a30c1e 0xbb417b803f1006 0x9ee0738b348403) (w 0x1ec4a2872d007d 0x2304639868105d6 0x80442880251d1e 0xbb616186d88403))) (q (q (w 0x3ada0f7c1ef05c5 0x170c4ff42f789d2 0x7b4340894e8653 0xb04186805c8773) (w 0x292c2c6854d0cee 0x224089803480bb 0xd60d482b7000e 0x3a3a160c11d1719)) (q (w 0x1cb43fa83770702 0x39d440082eb007e 0xbd43f4807b0c52 0x154c4ec430d8772) (w 0x2e21c0c5c3174e 0x31d40f140b9949a 0x3baa0f1c44d0882 0x92c04d43b9802e))))))))) (q (q (q (q (q (q (q (q (w 0x1c6a125c0c70182 0x1824449444d803a 0x1136010844c899b 0x2e62c6854d0171) (w 0x364a26ccb2d0e15 0x741dc44e189d2 0x1adc25a844c8773 0x140634a86dd0b0e)) (q (w 0x147626d84e30899 0x292a290cafd017d 0x294c0e345398dd2 0x30041ba80b907ee) (w 0xbcc02e822107da 0x39d425f82c70a72 0x1763a5854d0b2e 0x229205cca2f1141))) (q (q (w 0xfb642082218e5a 0x31ac26280d706cd 0x806374820081af 0x12fa06bc0d708f5) (w 0x12fc1f68689133e 0x31cc03d82f30402 0x3bc4427420180ba 0x39d418684bf056e)) (q (w 0x17473a88bf05e6 0x202202ec5610402 0x4c2100c10517ba 0x11b40f1430d81d6) (w 0xddc1208c570776 0xdd40de83fc87db 0x19f41bf41bd889e 0x136c022847c898b)))) (q (q (q (w 0x39cc35b45398d2e 0x15864cf803e8aa7 0x14c43508abd1b55 0x36f423d456b830a) (w 0x1841d0456d8f5a 0x14c41988daa80c3 0x15be37f8185184e 0xdfa1e9c3d31cd9)) (q (w 0xdfe02e867509fe 0x170c2bac5a31085 0x19d4342884b0d4a 0x1a1c5058dea8b07) (w 0x12942b788410b06 0x378c48a45838dd2 0x3ac4be883f021e 0xb2c166802f01ce))) (q (q (w 0x17442288471076 0x10cc3194585856e 0xc5c6c78de512ea 0x20ec2c286a3063a) (w 0x131c02e8845108e 0x15d22c2c4cf0992 0x161402e88450a92 0x212c2b788410b06)) (q (w 0x1a14340894f094a 0xbac01f86750dd2 0x2104340894f02ea 0x5d44a745758ade) (w 0x160e2b788410d02 0x4841178bc50ac1 0x202433c846919a6 0x134c29684e71472))))) (q (q (q (q (w 0x160c42886891082 0x1294425856f0aea 0xf4e26d83d28ac3 0x33541e98bdb1b55) (w 0x1bcc33c84a508d2 0x38722bac561109e 0x213c37985750cf2 0x3b444a745618ac2)) (q (w 0xfc2b788410d02 0xbae2b0883f05d6 0x145447a8425138d 0x36f466b45618cfa) (w 0x21fc23d80130a1e 0x39cc2a9890b060e 0x20fc33e84690ac2 0x201c3718695001e))) (q (q (w 0x2142183c2eb109a 0xccc1ea45538a32 0x54c23e84b90daa 0x3dc18f87e9111a) (w 0x12740828cd30a3e 0x213c269867d08d2 0xfc6268cea87ab 0x334c183851f07aa)) (q (w 0x31a1eac4690cfa 0x1f242188a010c46 0x4d40368c3d0a66 0x255c1ab835902ea) (w 0xd3c36d884b09a6 0x31340a9847d0972 0x334c183884f0a3e 0x11a433e849d020a)))) (q (q (q (w 0x1fa2063c3d50dda 0x31c01f80f7121e 0x21442a98307109e 0x29c42e6877a818f) (w 0x3b407a8c8b0e16 0x268c35586530d16 0xadc18f8c890d52 0x3bc0278d2886b3)) (q (w 0x5d409a8c3d01d2 0xd62027c4d3021e 0x13c4ab803f045a 0x134c423883b1096) (w 0x23aa027c307109e 0xc7c1ac86a90ca6 0x1c7c42143d589a6 0xb5c056819f0382))) (q (q (w 0xdbc1ea803f0646 0x19940a9847f1652 0x31ec36a88450cc6 0x20ec02786ed192a) (w 0x213c28f8807108e 0x337a027c0e7060e 0x147c073804f0cd2 0xfa027c3070686)) (q (w 0x290477380ad92ae 0x13e183884f009e 0xd6435484091489 0x1fa44b781c1863e) (w 0x139c191cc210a52 0x134c063883f009e 0x211c41d8307109e 0x20ec191404f90a2)))))) (q (q (q (q (q (w 0x2142063c4d3108e 0x150c02788410a1a 0x13c42088510dde 0x11dc3d6893c860f) (w 0x13c42086ef0686 0x21040c28851060e 0x1c042b5404f809e 0xb061c682c0860f)) (q (w 0x20fc51c83211205 0x210435e883b0582 0x13c175884d060e 0x20ec13889c08647) (w 0x13bc3448497108e 0x2134481870d1062 0xbda138c04f05d6 0x1e82138c271021e))) (q (q (w 0x22441eac49b0242 0x20fc28b838d178a 0x101c19187e904e2 0x102631483071082) (w 0x102401f83ef18dd 0x9c441f8517071a 0x210420383230fd2 0x25d2138c629060e)) (q (w 0x28e438684971542 0x1af4423883b107e 0x1a2435286a90486 0x2fcc4764323809e) (w 0x188418c8a7a87df 0x139c50088450a92 0x1c8c3a2876f07de 0x13c31488471076)))) (q (q (q (w 0x26b21f7c4850486 0x313433080431dea 0x33cc2af8567111a 0x210c44883770b3e) (w 0xfbc24b85cd09ce 0x1a942e086a90646 0x13c34483071082 0x1e140bb8be48647)) (q (w 0x14a4550826d0e7e 0x13ac4c58a910a5a 0x1aa41218629108e 0x1a2418388410d4a) (w 0x13c429443ef809e 0x21041f78323029a 0x2104269804f060e 0x224406b4307860e))) (q (q (w 0x25f46d586970a22 0x39cc41f846919aa 0xc8e403884f1206 0xbac4268271060e) (w 0x33a4295884484e3 0x212c41d811d12de 0x28e4063430784e2 0x13c35e8307107e)) (q (w 0x21ec62640c789a6 0xddc67982f901ce 0x9c44258c451086 0xbac06387e9009e) (w 0x15c73242f989a6 0x20c4553849705ee 0x28e4087829513d6 0x212c35e8847107e))))) (q (q (q (q (w 0xbe4027868904e2 0x210a063c0c70fd2 0x212c423883b07be 0x3bd448942f9809e) (w 0xddc679856d0322 0x9c43d082f90482 0x49c23480c71082 0x2f14518803e85f3)) (q (w 0x130442042f985f2 0x12844214307818e 0x22341748cf3007e 0x13c18382f90fd2) (w 0x36aa17cc2711096 0x223408487ad1d7a 0xfa183c0c71082 0x210402786890676))) (q (q (w 0x62418382e9018e 0x25ba174c0c71082 0x1fc08d813d101a 0x31c420818905d2) (w 0x2994020830a818f 0x1b0a020c10f0bea 0x2c3c1f384f5066e 0x1a246898a9115aa)) (q (w 0xe2c16c8b4285d3 0xf8c0f0873d0ee6 0x10417485fd0bf6 0x2d0a16cc10f0d12) (w 0x402b8d3d0d8a 0x10417482d907c6 0xbe441f80c70fd2 0x13c423883b0d12)))) (q (q (q (w 0x36aa020c2711096 0x137c37c832d0612 0x2134481883f19aa 0x31e020884f05d6) (w 0xbac42680410645 0x240c5e7883e85b3 0xbe6175884d0082 0x87459984110ef5)) (q (w 0x31343f4803f02ea 0xb6420382f9111a 0x212c423883b12fa 0x240c41f804f04e2) (w 0x2104175884d0082 0x48424d404f818e 0x2c6c27383d485b3 0x10c421d87c90a5a))) (q (q (w 0x9c442581750a66 0xe3426380c71082 0x2134481883f1ce6 0x104427804f05d6) (w 0x31c16087e8818f 0xbac4268903107e 0x104427804f1ce6 0x5be1c6816e818f)) (q (w 0x13c73982f9018d 0xa7a020c041109e 0xb0c01f404f86ee 0x9c6264852c818f) (w 0x343a14fc00f11ad 0x82a161ce4f0356 0xb1c16242eb85aa 0xb5e16b803e858b))))))) (q (q (q (q (q (q (w 0xfa081c2c70205 0x40401f40fb81f6 0xb5616a803e8203 0xfa173c2e7007d) (w 0x71401f41bb8376 0x71e16381c6838b 0xfa070c2c701c1 0x1e0c01f42f9954a)) (q (w 0xc2648b803e860f 0xfa185c939007d 0xb1c3e6432392f6 0xcee5e2803e865b) (w 0xfa1c5c797007d 0x13ec01f43d592f2 0x10261638cb287df 0xfa208ca03007d))) (q (q (w 0xb1c75944b99c56 0x154e1638c6489f7 0x183a062c0c5007d 0xb1c77a456b858e) (w 0x6e60dc803e8adb 0xfa127c2c7049d 0xb1c54a41918322 0x158e2b1803e8adf)) (q (w 0x1e422bac2c70b41 0x2bc01f4583858e 0xfce16383f2815f 0xfa0a7c2c7029d) (w 0xbb401f434b8696 0x16165d6803e85db 0xfa2c6c2c71021 0xb1c02744cd899a)))) (q (q (q (w 0xfe175803e809f 0xb1e2a485f50c41 0xadc44e86bf0171 0x20fc17887f105ce) (w 0x52c09a42eb830a 0x385428e891e8297 0x167668d85648b2f 0xadc171829b1a7d)) (q (w 0x2a7c28086d48b43 0x259c34a8e131c2a 0x140637988171146 0x20fc25f82b71ca9) (w 0xc542d045a785e6 0x225c0eb886b1132 0x22542808bf700ba 0x20fc25f82b70c7e))) (q (q (w 0x165a280c5a705e6 0x38c339854f0bc6 0x4c13f816501c2 0x161c1a98ad3064a) (w 0x385450a87050962 0x205c1718343020a 0x20fc0eb84bf056e 0x1bcc02e889705e6)) (q (w 0x4e451869512ce 0x177416883130a01 0x271419a8a85024e 0x21ac44c81070026) (w 0x12fc15b82e30216 0x225c179883f03ae 0x12fc15b80b900ba 0x271419a85a08027))))) (q (q (q (q (w 0xc0a070c1a70342 0x18d46a082fd172e 0x2a4456a8d531a5a 0xd62071c68907ce) (w 0x70429441a189a6 0x1aa42db81a109da 0x68618f800709a6 0x70603e8b1b1111)) (q (w 0x113428484410751 0x373c08486e706fe 0xb46220871c84ff 0x163c1d883970ac5) (w 0x32ba17ec1910a9a 0x17c1ea85630cda 0xc0e0c883b10776 0x11fc08bc78f022d))) (q (q (w 0x22240e281010092 0x29415343258322 0xd660d78cfe814b 0x227c2348c7f16bd) (w 0x167c29788de86ff 0x2c8c0e080050fbe 0x22241ca83b30762 0x239451880fb0676)) (q (w 0x139c44f8cd507ea 0x227c5af8479098e 0x21c21bfc37f07cf 0x2c9a280c4b507ea) (w 0x93c2b2452f88d2 0x11ec241866d01fa 0xfcc01b8368849f 0x30ac23681e30762)))) (q (q (q (w 0x90462b837707da 0x6dc314844c8b0f 0x68e27e81a2836f 0xa9446686ef0989) (w 0x232c0d188c70b86 0x100c536838b0a72 0x208c01d88b508d2 0x35a0d1cd1109fa)) (q (w 0x68c32f847d0982 0x11a468884fd1046 0x35426087bc81af 0x22141c68d3b08fa) (w 0x68e23489130882 0x25640d180d7036d 0x11a44ac40d788d2 0x6de635856c8347))) (q (q (w 0x126c00f80450041 0x31ac2b681031226 0x1160d184690cbe 0x72201c23b0ea1) (w 0x11061ca8913155e 0x8427e80450121 0x640dc80d51226 0x31ac20140458346)) (q (w 0x11602284c108d2 0x11ec1b3811f0881 0x49c69c80f90156 0x1140d180d708d2) (w 0x289a022c46908fa 0xab462d4091863e 0xd4c2a140d78e02 0x55c01041a38e02)))))) (q (q (q (q (q (w 0x55e02284dd09ae 0x11e41d98d0d0735 0xde426087508373 0x12cc28181b908fe) (w 0x11a43b4844d05a2 0x55c02284dd09ae 0x298c2494045840e 0xf8c69a415796da)) (q (w 0x1b140ab41b983ae 0xb7a1a9c10f048a 0x143c36842318462 0x8421cdc67d0d36) (w 0x5dc1ed429d853a 0x8c60eb82308807 0x8c41998db31501 0xdd42ec8d588883))) (q (q (w 0x1fc08f813c88f3 0x10c12981c68983 0x198c6ff855f08fe 0xbd43f844c58cc2) (w 0x6ec2b340138026 0x7641dd44fd8b4a 0x4c44f41d98b3e 0x9a413689c48027)) (q (w 0x140e143863704db 0x22522cbc6b10bdd 0xc4c52d858b1d76 0x182c2898bb30962) (w 0x1bb440b853b02c6 0x12c22c5c8d10686 0x15422085130256 0x268c47c80cd0e4e)))) (q (q (q (w 0x49c376886b0626 0x22540eb89ed11a2 0x2cc2c5889716c2 0x4ae0be82f1107e) (w 0x1bc39380cd1481 0xa0c4508d5700e6 0x26245d986bb0fa2 0x27b45b088950256)) (q (w 0x21ac2c5889703ae 0x2cc178883f024e 0x1c9a039c89d02fa 0x34fa066c9a311f2) (w 0x1c7a095c3150636 0x15242ab89630872 0x104c0b980bc8507 0x1dd41498621182a))) (q (q (w 0x32c38887130ea6 0x22c04087d10f6e 0x6c4105806d010e 0xb9c141819f035e) (w 0x73c0ee81df0b52 0x21ac2a48a77124e 0xab40f680730fe2 0x227430588970be6)) (q (w 0x77e19587f0817b 0x22740ef86bb0171 0xb9c05cc2b70fe2 0x1cc30980bd112a) (w 0x10c466440bd913a 0x16a4157864d0fa2 0xa0e28984b083bf 0xd0c36b84e703bd))))) (q (q (q (q (w 0xab405e82eb1126 0x1fc444e86ed03da 0x1a0454340bd80e6 0x147c2cf84cc83bf) (w 0x1bb432687f103be 0x224c3768c9083bf 0xa0a0efc34303be 0xd0c36b8477089e)) (q (w 0x6fc44b42838dda 0x6fe41f881702c6 0x1fc40df828303bd 0x80c03b826283bf) (w 0xd6c4c481710fa2 0x2c3444a80b9054e 0x34d408581070686 0x182c309889703ae))) (q (q (w 0x20fc0df81df0be6 0x1bb44358817017a 0x1ce03987f1113a 0x227403980a9113d) (w 0x225c1c48a8280e7 0x14747478773080e 0x2284025819f1d36 0x20343db82cf1346)) (q (w 0x32bc62b812d01ce 0x18a443b82b71132 0x1dc42188d628153 0xe0c02a83890766) (w 0x2c3c2bb89ed09e2 0x2e62fa81d70986 0xeec1fa838f0961 0x225c2c7804f076e)))) (q (q (q (w 0x2a4235861f0172 0x20fc40b88990536 0x122054c87706ee 0x1260e1856504b2) (w 0x24aa05cca831191 0xadc4f6808903aa 0x139205ec00714d2 0x2f4082813d0312)) (q (w 0x17bc2b2819f004a 0x19b402484c708d6 0x10bc05488a2817b 0x4fc45740a9801e) (w 0x2a444f88c911ce 0x10401380bd107a 0x198c334846914fa 0xe443cc83691856))) (q (q (w 0xf3c1d984250846 0xeec2d1859f0b1e 0xddc43b861f041a 0x165c16b40a98dea) (w 0x12405481c5018a 0xe443cc83691856 0xecc3368671079e 0x1bd430f83bb0b3e)) (q (w 0x4f2024c37710ee 0xe84033847502fa 0xecc1dd858f08d2 0x12437a861f06ee) (w 0x244400540a990ee 0x75c118831519ea 0x20340d388a11196 0x10415b89631396)))))))) (q (q (q (q (q (q (w 0x268c23480e708c2 0x30ac2ba85e301ce 0x1241dc80b30152 0xeec1d9858f0706) (w 0x11ac3368377041a 0x12643b86f50c3e 0x1392054c4d30121 0x106c00b40bd87ea)) (q (w 0x1240f180bc818b 0x4f643b846b0dea 0xb3442a865916fd 0x22a418f813f97ee) (w 0x6fe42088a7115a 0x6fa0e1c2871b71 0x46c30141df8152 0x5dc27388e90fc2))) (q (q (w 0x14cc29489e702e2 0x8c426583628463 0x23ac09f81c3062a 0x213c46588b117ee) (w 0x77c46b88a111c2 0x39c2cf858f0096 0x34e4615804f06d6 0x11a42308007027a)) (q (w 0x1bd402481e30862 0xee2027c87708d6 0x25241db83f70836 0x11ac33683770b4a) (w 0x12443b86f50c3e 0xcb44ee80c4827b 0x1dda062c66d076e 0xee428e83f7049e)))) (q (q (q (w 0x920efc46b0cd2 0xa3c31b86e30bea 0xe8c41f889d0fa2 0x29f447341e3801e) (w 0x23243ef828f1576 0x198c0f1884d11be 0x19a4336856508d2 0x8c61478aba83c7)) (q (w 0x237c464824f8fbe 0x8c43e84259909a 0x3c1d1883f113a 0x78c4e3802504b2) (w 0x11a433686630aca 0x22742cc87d0804b 0x1f7a0f1c00f107e 0x78c42688df0b32))) (q (q (w 0x111420e80250b82 0x167c2c781df083e 0xddc02780c50b46 0x124218861f08d2) (w 0x4f443b846b0dea 0x17d445140258166 0xa3c18986371736 0x22743e885c1027e)) (q (w 0x3c1d181e3107e 0xfd4128845f1566 0x10ec67d40498862 0x13e05488e10fc2) (w 0x147402781bf1161 0x131c02483b30722 0x2c5422640498096 0xddc12084dd18ea))))) (q (q (q (q (w 0x21dc3a8807f18ae 0x2c52027c025025a 0x18c01e40c5888a 0x46c316413d8766) (w 0x4f405e84b50976 0x124062851d02f6 0x12603f80e7000e 0x2f2062c58f0dc9)) (q (w 0x126c1d9851d096a 0x1fc08f839502de 0x59a024c0490237 0x4ee25a84bb0276) (w 0xedc05e806700c6 0x1242d28155041a 0x1fc0628caf05f2 0x21dc3a8804f0236))) (q (q (w 0xddc0128c57025a 0x18c09d844c8093 0x1d44657841b00ce 0x315c1fa812d10ee) (w 0x61c3164063804a 0x113428084bb1ba6 0x273a033c3f508be 0x374c03581e90456)) (q (w 0x1074210825911ce 0x168c03383d9088a 0x3142188063076e 0x1d44027804900fe) (w 0x9462b812d10ee 0x2a2031c2f106ee 0x1474472806781ce 0xecc2d18391115e)))) (q (q (q (w 0x13c02480630776 0xbe443b875100fe 0x315c657812d06ee 0x1fc1b44049804a) (w 0x182027c3bb0762 0xaea030c53302e2 0x136c1ca80610122 0x3141db84b50976)) (q (w 0x39c2a8807f003a 0xfd421884c7195e 0x167c027844318ae 0x12437a8877025a) (w 0x18e1bb802505f2 0xedc272808d0811 0x18c1b483dd06da 0x167c02783f508ae))) (q (q (w 0xbe462b812d0092 0xddc37a8877004a 0x2d142eb877e804b 0x144400404989ca) (w 0x1443f9404f8fc2 0x39e429940518fa6 0x13c01280f700c7 0x136c028806d004a)) (q (w 0x115c22d84430092 0xec4036843107ea 0x167c0128377076e 0x2014657404f898e) (w 0x109c0cf84e508d6 0x3c55983a11d1e 0x14628f804f090a 0xddc66a8ec70091)))))) (q (q (q (q (w 0x2002035c9650b3e 0x39c033806b1286 0x167c012837719e6 0x1fc2033c51f098e) (w 0x14403385dd1286 0x131c2cf802506ee 0x19e26f842e80a3 0x2acc1d087db1d1d)) (q (w 0x13c01288b10fe6 0xbfa033c05100ce 0xdc047407f8e02 0x150c0a7818b195e) (w 0x941bb840100fe 0x1c0443684570b3e 0xdc0a78cae80ff 0x1fa047c377010e))) (q (q (w 0x23c1b480210592 0x19c436824109ba 0x13c2cf83770dea 0x22cc1a4855e80cf) (w 0xddc4d6890d0cc2 0x71a048c04508d2 0x1f6c1fe40a9840a 0x244062c4b509ca)) (q (w 0x33cc2cf808f0ada 0x943f9806b1162 0x23e0288067008a 0x24667980d50121) (w 0x19041cd82a51165 0x10c2b385c10c76 0x2f425a809107ba 0x1ac458808f0776)))) (w 0x1440338cf3008a 0x1462cf83770dea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,8412152194057900466201),(3,67),(4,16980418723),(5,2150150837085292667578302660231172),(6,127008023134415),(7,16979533911),(9,14362280022),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(18,1876121),(19,1966192),(21,1459222910895161353),(22,10773348923201055662093),(26,477437091677380649),(29,15369732311),(30,66800826099900788803485832),(31,70124191552762044386181172),(32,1376296),(34,1843415),(35,138555176222816),(36,596757225082708654579682754764),(39,1085493419110350901),(40,8892362089347700170805),(46,2040039),(48,4665503918902459210591946941366352),(49,5608458770086533660696),(50,4649056921673768730646),(53,9335137994716344983767),(57,140202094755926),(60,885524789128048197636),(61,2039920),(63,596756620619803347015156416565),(68,27490945146916),(73,4612140935868842319889),(75,123314603042287727302688800),(78,125909249368228),(79,9150553446643296927864),(81,279807698249605407915045617680),(82,7674764372901878702132),(84,6530922111947993284661),(85,10939588632),(86,3489988632),(87,81922609283096),(88,6912925703),(89,1253428),(90,4026966041),(91,56631425908743),(92,74961886890404046183120937),(93,9408947495606255190178),(94,1135030266232520913),(95,8523595835),(98,5111763976438424818833972160536601),(99,12013690932),(102,14290539742290511138123597266764840966),(103,60480052076566),(104,144296839433615389063690686815651437387782),(105,47830500802579),(107,132506990682281),(108,74357276821027540949966995),(110,8191210140627306176654),(112,314468808947915308549957525529),(113,38388006967750141965844546),(114,1153054010859167904),(123,68725986730009),(125,10000425012),(127,1013423728363749521),(128,10000310324),(129,684629066775560245),(132,15101173908),(134,38387305946415151781847065),(136,1787976885251268612),(137,47832111587335),(138,212945636320730506980732485636),(139,76171182104317344890519693),(146,47830433603591),(149,262463237855265752723258269700),(150,14094114949),(153,140204511797463),(156,1044949476652384391),(163,1153060607593316540),(165,4686035958421019336712),(166,69827377635407),(168,172882219891460233667604993392690105303044),(169,1135030266031128724),(171,8560329651540451844118),(173,125351506649129),(174,9408979020803647135906),(175,119989097627484737488863255),(176,139104396026004),(177,1148550411634221218),(181,16711122996),(191,7181492262),(193,140752589668557),(198,119989097627480888594079762),(199,1153054010859307153),(200,13154541620),(201,56631426015279),(202,2679109),(206,110621361578704934185582662),(208,563003285574164520),(209,1085491220154286269),(214,38085775481311389863747606),(217,10773132750418941878293),(218,10773348923201055662084),(219,8117513231926968885301),(220,4685936913315352748054),(221,125905424130100),(222,1085495068914720937),(224,74961075553434672305348728),(225,508963388110790697),(226,125905155432500),(227,774711505958502453),(228,68726255165481),(229,309517050082104426002456453142),(230,68727060791341),(236,8892362087702593601669),(240,10847144907794660253702),(242,76775681921134051743604901),(243,95668787273862),(245,126455112851590),(247,225206922155171862),(249,9445818460806594298029),(255,262463237744544753136515039236),(256,9298280527662785986583),(257,22542136057861),(259,16175079639),(260,262474118076930293647676858374),(263,125908847050900),(264,130857387729111),(266,17114800360),(269,76171182117838041390915780),(270,62128917159968),(271,4649056922774018572332),(272,68917036422390967108542505),(275,62128782958640),(278,508960090381541455),(279,80273342496881),(281,102266259734690),(282,532373459238932434681300459540),(283,1148557009375387855),(284,69827377405997),(285,16175079644),(286,633902075796035834801705967778),(288,15369773275),(290,8560329651539981877273),(291,16980090932),(292,8892402627796626940069),(293,62871669612198455084646532),(295,614061785501068231807085445161),(296,16107003984),(298,38387195238944507204673558),(299,9408979014206107541666),(301,17614238573116593933007787372035751940),(302,572019281995571222),(303,62127776063527),(307,3355828239),(309,1080932088410931287),(310,7449518127),(311,4685968424769251753998),(312,563003286044237856),(313,932341890627543176),(314,37783433291900095455445025),(315,1044948926157881479),(316,123615875086324776118198292),(317,81920394698793),(318,2576128492272046993798199070875652),(319,1148549861475516536),(320,68725986951193),(322,572025878931587117),(325,68727664648261),(330,51682885287961),(331,15089733919008555704326),(332,123709756670112),(333,69822545518633),(334,9372026980363983839438),(335,68177841971287),(336,8892267488468502978696),(337,140204712960173),(338,69827377856565),(339,103915527094324),(340,1153054011261837488),(345,74357719601440902301278233),(346,1013430876330262673),(352,14430101657),(353,95043005558947129734690417950801303751046268369125382),(354,102266595065909),(355,98532140280550389485060174),(360,131956496613585),(361,1153060607592603709),(362,11074183220),(363,846774597487591476),(364,122060220711059),(365,1035911484024823841),(371,1384500),(372,38388006967750141831471170),(374,103365100068916),(375,16711360564),(379,53332421566486),(382,72544072604078481327013940),(384,53881573187643),(385,72544109497566628746117172),(387,1148557009375043636),(388,14093951028),(389,140204712886324),(390,238708374114582547),(391,123709890871459),(392,132506654629974),(400,4686035998008270315586),(401,1153060609606778932),(402,5111781310923705163894869495578676),(403,459414994304696345),(404,563012082607030340),(407,1044942876897771655),(408,140752589529248),(413,14429495348),(415,69825900986415),(416,175654130839355399),(418,9445881516149313994914),(419,986406527840714899),(421,138546787024920),(425,8560329651541592694809),(428,4612194981816908029997),(430,80273342496835),(432,51682885648409),(434,216060880781411),(435,887298196832829572),(436,896305396087570564),(437,950348591616016516),(438,124804368744580),(440,178125984538628),(445,70126147164335738092437637),(446,125909182554260),(447,74961629059325378148614169),(448,666601471911698492),(451,56630687506439),(452,1468220762757849094),(453,8117513257766230212660),(460,8892375605649576943782),(461,1153061708313092311),(462,139102583545977),(463,127008023134343),(464,1035945575865442438),(465,1139537163924217958),(466,110621398517234025747955790),(467,1008885487810912281),(468,140752589668560),(476,981900731069595794),(478,129757943210148),(481,14647012061239996260375),(482,68725651185689),(484,2089328375840315148940990109368326),(485,127557309071495),(486,15053020595190753755202),(488,923326993851793540),(489,1153060608935755995),(490,896305396288897076),(491,932334193106534532),(493,563003284902903825),(494,986377388634980484),(495,4686036006805168758850),(496,119860593524899),(497,572018181410177049),(499,614085665254124114827763433497),(502,8560320698225723195528),(503,77078356138423477672886324),(505,83572884037685),(508,16980385999),(510,132506520756388),(513,68725986926609),(518,32039854985043497856811029),(520,9335097462319832473652),(523,38387453479846891496267846),(524,14765711556),(535,1139533865389334624),(538,8523702366),(543,17114603665),(544,9445881505696973373481),(548,17614360255194815450199050153248342034),(549,140204713058509),(550,131956026753228),(553,77078356160951921304895650),(554,9298280545262623301857),(558,132506252443793),(563,1751949738842415122),(567,1416267481563093019559529686223381894827294764),(568,626467181525709420575413076021),(569,9076816019291618295955),(571,1153061706366836926),(572,132506520928461),(576,9408956492909435781240),(579,2576175536713881281387383289954380),(580,1139536064412590180),(586,1004350551162929174),(587,563017030140936269),(589,122060220711062),(591,20771479608897131142536893335381155860),(592,572025879736918069),(594,2040049),(595,2231327530823468051520077376634924),(597,441403896880578610),(598,17614360275001553921038668091879661574),(600,981902380337037398),(601,981902929958592674),(603,9187478466033005797508),(604,1044961022799028276),(606,68725651234869),(607,2039860),(608,968361891083747463),(609,572019281996005417),(610,9113736533433304547381),(620,14647012066187328667652),(624,563003285842878544),(635,262472306053458114634320543810),(636,2150173131189928839054456693186604),(637,9335092916379678318617),(638,1062975419295539252),(641,508950741915131945),(642,125908846542995),(654,139104328851662),(656,119688342092277902438055995),(658,4649142514806572949550),(661,37783101291039163651891240),(663,17114521807),(664,140752589643936),(667,1085498367919530129),(668,76472749431397802812129414),(669,1148550411634589886),(672,16107003952),(677,213861857525859),(679,15436906723),(681,633901773121827541579377868853),(686,8301971678658546483336),(688,9445881522746920943823),(689,594281345004146868788713799732),(692,132501889753223),(693,1139537709519003701),(694,684630166488514613),(695,92370050850869),(697,596758434119235748101247860910),(700,29139205824517),(701,1153061699789250623),(702,140752589652175),(704,562979093835259945),(705,986396080735313973),(706,1153061709319864372),(707,70126147159865124417896501),(708,1139543212245352610),(710,8560320666884809719861),(712,436862909092601864),(718,8707894648065009942676),(727,69827377619015),(732,8560329696077518348423),(733,572025877991931983),(734,81920126541849),(735,37480722248663321169739820),(739,14430011413),(744,13429734148748914294828),(745,508967237811183693),(746,13429788191944442740780),(750,963853888912793621),(754,309519165997576282116886855726),(755,131957302001805),(756,508966138030661649),(757,1135039063399366828),(758,1080994217999302828),(759,1135039063399170220),(760,1135037413527748780),(780,1148557008704086178),(783,950348592085876873),(784,12027772588649064611918),(785,131957436235919),(799,454892702778335252),(821,67625804152854),(833,436862909226819592),(844,486444289657118765),(848,132506252320928),(855,140204712845475),(863,139104395993248),(869,21104030011616605038841566175724806188),(871,68177841807427),(875,1153061708313116862),(880,139103590449315),(890,1876131),(897,140754603065569),(899,53332622934041),(900,1769950938648330244),(901,1787965337157812228),(903,1751958533056086060),(905,1842008532686258180),(906,139104933036273),(908,10939170840),(911,56631627382820),(912,1108003719927685270),(914,1139547059999326328),(915,25994340200031293565616132),(916,1765480327390117934),(918,563012082606710825),(920,3252517),(922,3350821),(925,3285287),(927,1769972931565568044),(928,14352044320389790793794),(929,1783483730447679532),(931,1819512527466643500),(932,1842030525603495980),(936,131951194325124),(938,3350833),(941,8892375587506359509128),(944,68726725288027),(946,29017208394613598147706884),(948,1966243),(950,67627347927078),(952,3252551),(955,1139548160517578940),(956,14942340130748496445506),(957,14610298737421724516418),(958,1824007332880343058),(960,1837518131762454546),(964,3318097),(966,224307217989731),(970,3187055),(974,80273342496875),(975,1153054008510218385),(977,1026900988382969956),(978,1134987379439861884),(980,1143994578694602878),(981,572024229395554336),(984,1085495067304034440),(985,995365345026777189),(986,15503483006),(987,963850593599782998),(990,1035908187637710950),(991,684627416702812184),(992,1008886589873487968),(995,486444288650321940),(1004,68723033800729),(1010,16912310364),(1015,8449491560009442959410),(1026,9999654948),(1031,486444289657053225),(1033,454900949786730537),(1036,135254628819094),(1039,11073396756),(1042,4686036006804967399511),(1045,127008022667411),(1048,572025879535558743),(1050,68726724984891),(1060,1117016417478754424),(1078,132506520920200),(1080,1117012568181407864),(1081,623994323909329235075456016580),(1084,131406069620886),(1086,1085495068646228164),(1088,127558852305022),(1092,1116972980930379896),(1096,14899929223),(1116,1819512526996881452),(1122,508929300431577105),(1132,139103053660256),(1144,127008962699430),(1147,56629546762262),(1149,172881056695185275556332245608118544809988),(1150,572025879736934462),(1152,1148550411634450594),(1155,508929300297359377),(1156,4161183766),(1157,1153061709319864540),(1158,1148539965200285846),(1159,17114521753),(1164,633902075796053850299794063534),(1165,26391030702085),(1170,138549270642784),(1172,140204712886460),(1173,3911007010341976834054),(1174,136350247354464),(1175,9408924972660920287408),(1176,77077913186856835860447377),(1177,8560320698774472671368),(1178,10268639272),(1179,56631627472937),(1181,18777495616066588343973959022728495108),(1182,17114603740),(1183,140204713124072),(1184,9999712309),(1186,141295700902008),(1187,1139543212245663940),(1189,9298167934925269008531),(1190,127008023134358),(1191,8053391384),(1192,1148557009375518910),(1193,572017632124526614),(1194,968383332164452484),(1200,1153054010859290784),(1201,3557064724),(1210,262470492037476332793191841836),(1214,14765711508),(1215,140202833264782),(1218,135254360342663),(1220,140203907317905),(1231,68727664812085),(1233,4026966036),(1238,135254830145686),(1242,127558718603428),(1246,12818202662),(1247,13540387581146570522690),(1250,4161183782),(1251,9445881522749001547998),(1252,135254830145559),(1254,76171182117838041390874820),(1256,454892702644117542),(1258,563012082606932016),(1259,4026966052),(1262,1139538264443338957),(1263,463926291520200745),(1266,68726255394893),(1269,572010484829044761),(1270,3557081110),(1271,563017031214399533),(1272,29139205824520),(1278,60480052248614),(1280,15503966423),(1283,47834259308569),(1292,1085494518219407496),(1294,62129655373895),(1300,69827377766453),(1303,68723033915417),(1304,8389042201),(1306,29139205824534),(1309,999887088206897294),(1311,563017031214342189),(1312,8389042196),(1313,311992929939422362203222278210),(1322,14430011540),(1323,4612194980714644938793),(1324,108312969494662),(1325,9445818464106941358256),(1327,60480052420678),(1328,495452589698629654),(1339,60480052568102),(1340,1117025213370474616),(1344,60480052314153),(1345,572019281995808809),(1347,136350717378613),(1349,1153060607928934560),(1350,1062975421309026341),(1352,69827377872990),(1363,572025879736934494),(1368,69827377856604),(1369,138553499295951),(1371,118203875909655),(1375,572019282331623472),(1376,56631627399206),(1378,8855121781692070961176),(1379,1071978770998018193),(1382,307042076661112988414421516332),(1392,140754200363223),(1394,508960090381459488),(1398,14610330271413866733609),(1399,1787965337627713540),(1400,572019281996062761),(1401,1139543212245418148),(1402,122408425186410819356295234),(1403,123314603042287727034376258),(1406,119688342092277903713206338),(1407,563012082607079492),(1414,60480052568105),(1415,8523726907),(1416,68723436593188),(1417,633902378470248625024578281678),(1419,7584178224),(1420,68726255132717),(1422,968371786755506323),(1429,5838979091),(1430,4160954387),(1433,69825498669088),(1434,55528894308372),(1437,9445881513949015679129),(1438,1080994217999442092),(1441,47833453936665),(1446,17114833111),(1449,56631426072617),(1450,56631627399209),(1451,906210194089666827543604756526),(1453,77380661434360918045065336),(1455,1117015317564457080),(1456,56631627259945),(1459,8523227183),(1460,68726725247027),(1463,1148557009710989502),(1464,802217790180640615974389973017),(1467,7584178256),(1468,218258158952452),(1473,8389484636),(1480,9408965508355497582782),(1482,8389361723),(1485,140204713017532),(1486,743156063674769425),(1487,7181475876),(1489,81915763957768),(1490,32039854985043497856811012),(1491,563009333827764284),(1493,486444291670548557),(1498,141295700902000),(1499,33853833920188962826453008),(1500,486444287844851717),(1501,277330608654923736974124138512),(1504,59380540940324),(1509,454892702778163205),(1511,14430101639),(1514,454917440850272261),(1517,135254360342735),(1521,59380540940356),(1523,55531578957860),(1526,127557309087877),(1529,314468809833471633322033012780),(1532,68723436593172),(1534,77380587633794102684196905),(1548,7674638256168252850309),(1550,88255311515560969450618884),(1552,68725987065881),(1555,140752589545632),(1556,563012083211083824),(1557,15369732244),(1558,139103322013844),(1560,17114800369),(1562,130298906689604),(1567,14429511775),(1569,120960977502356),(1579,15369732306),(1585,981897982155882520),(1587,1153045214564843673),(1589,14765670533),(1590,53332488618009),(1591,53329870921750),(1596,51682885484566),(1599,14094540948),(1602,170161456337575601869779096912309474443270),(1612,1013431976714305617),(1618,1135039063399170237),(1620,6912761897),(1622,47833453633555),(1623,15369650324),(1630,6912614447),(1632,563012082607030308),(1639,436871705521192977),(1641,1108007568553951367),(1642,16980304077),(1645,15369142419),(1651,508960090515251217),(1652,15503909014),(1654,12027628455864977121286),(1655,15503908959),(1656,47830433693704),(1657,15369691284),(1658,5838782483),(1662,68726725287996),(1666,53332421533776),(1669,1801492083522560018),(1670,122060220211335),(1673,69826371084375),(1674,69826370846742),(1676,2576128491667288936085707345477676),(1677,124809335308436),(1680,252559716987521837668862312452),(1681,262463237744553761983627837444),(1684,19948751844240868136501252),(1687,572017631654699070),(1688,1008926177124515936),(1691,119687567288493311217205314),(1693,120960239321221),(1696,68726725271643),(1697,508967237542346769),(1700,9076870068535266394247),(1703,56629010014249),(1707,56628070391816),(1709,10805313560),(1714,309519165997544756919495245870),(1715,56628405936150),(1720,463922444504473625),(1723,486445391383273513),(1728,6308945939),(1729,11342733336),(1732,56629009915926),(1735,279808000370424893023302664236),(1736,4612194981816908029993),(1738,279807395833728110513388732462),(1743,572024229798355023),(1744,68726724976693),(1747,141304357847136),(1751,563012082606833700),(1760,572024230469156911),(1761,572019282331172911),(1764,14610393321808985440300),(1767,1148554260529291384),(1770,47830903496724),(1771,1117016417612955768),(1778,60480052543535),(1779,62129319985199),(1782,62129655373872),(1784,932333093527847048),(1789,8560325195776425787526),(1791,1112516666678870180),(1794,2555846079644826292149080385855510),(1801,1148557008569884834),(1802,9445881522749001294014),(1806,140754200477925),(1809,418872699906048006),(1815,22541666254865),(1816,114362498449417),(1824,391835709717291015),(1832,262474119257666047147430453287),(1833,311994441502579288907440308268),(1835,508967236468842544),(1836,1153060607929049248),(1841,74961813071865716085694484),(1856,1044961022799741061),(1857,1139547059931512928),(1858,139104864895072),(1863,15504023716),(1865,32038969464754120205443078),(1871,8560329651540653170713),(1877,8523080338336983064600),(1884,69825095983126),(1885,55529364168745),(1887,55528894382085),(1891,16980336836),(1895,47832312840217),(1896,53332152852505),(1899,436896995362414609),(1907,53332152623124),(1908,10939998260),(1910,140754200477937),(1929,1153045214430617753)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2742652 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6c47282a511cd 0x170431d864115c2 0x10c0ec83bb0ace 0x33cc2cf8377006e) (w 0x22bc51488e680cf 0x15b425b890d11ca 0x33cc01286f500ce 0x312033c469008a)) (q (w 0x71a047c04500d6 0x167c61881e5037a 0x23c472409187fa 0xeec01c80910ffe) (w 0x12d427280bd07fa 0x1141c9806b00ce 0x13c2cf802506ee 0x1f643ff403980a2))) (q (q (w 0x144472819f004a 0x924054864880cf 0x29e402184251bf6 0x5842eb872509f6) (w 0x167c1bb80671d8e 0x227c01287ff009e 0x2aca021c03900a2 0x3a3c57983a100fe)) (q (w 0xe402783770086 0x1bec2628eec8087 0x1462cf837705e6 0x2acc2eb86f10c89) (w 0xe841d5842500a2 0xe4021805d1bf6 0xe62cf8377009e 0x20423c886d09c9)))) (q (q (q (w 0x32bc0b0858d0cda 0xe400883f30b06 0xe62cf802506ee 0x19b42368e810205) (w 0xddc01c847b0906 0x4e201cc59f004a 0x122021c01d0886 0xdac1d8847b08ae)) (q (w 0x1bd41b483d107ae 0xddc01c81910b3e 0x10c22783ca8093 0x12e433683088087) (w 0xddc0218048809f 0x10e2cf8039009e 0x2102024c0630fe5 0x12403087d31c5e))) (q (q (w 0x9041ec80250862 0x12ec2638caf01ce 0x334c2a683cb08b6 0x167c02783dd0cc2) (w 0x11ec25a81910dea 0x10c23583770072 0x1ffc63688ae80a3 0x190c01f4061804a)) (q (w 0x17c034805109fa 0x1bd402783dd0796 0x10c2358caf0322 0x1461bb859f0072) (w 0x12409b817102cd 0x1b402d80590862 0x9040128051076e 0x12d42638caf01ce))))) (q (q (q (q (w 0x116c235847b0976 0x13c02183dd0796 0x167c01c81910dea 0xb544da404986ee) (w 0x10c2358caf0092 0xee201cc59f0072 0x19ca021c46d08d6 0x43c0dc4049818e)) (q (w 0x14603988a2809f 0x17e3df85910045 0x21341d983831505 0xbf4173807d1192) (w 0xddc37a81031112 0x90416888df004a 0x18e01c8dcf11ce 0x3a0469d858f0741))) (q (q (w 0x19b423680630022 0xddc23d8483056a 0x904168804502e2 0x5cc3ef8039115e) (w 0x45a031c0250ffe 0x3041558caf0ade 0x20c60c8325007a 0x3a140b883770022)) (q (w 0x29c01c824105a2 0x1f7c45780631092 0xf601287ff02e6 0x1f43a88a3b19b5) (w 0x375c053803d0496 0x1f7c03184dd1092 0x22bc12082d102e6 0x5c401287ff0072)))) (q (q (q (w 0xf601287ff02ea 0x4ba031c5c10b39 0xf44f84067821e 0x1a601287ff00da) (w 0x221c10e8e411275 0xe446f803d11a6 0x943ff80ef01d2 0x1ffc036803d026e)) (q (w 0xb9c020406b804a 0x1ae034806b00ff 0x239c3928a2911c9 0xf9c24d890d071a) (w 0x64406a889f08d2 0xec01287ff06ee 0x23e035889f19e6 0x23c3a8837f1a19))) (q (q (w 0x227c679803b006e 0x943ff803900d6 0x1ffc0738066806f 0x227c036803d004a) (w 0x19e01b88af008a 0x2e742b285c1157d 0x21340e087df051e 0x163c2d283ad1192)) (q (w 0x32bc473866d139a 0x19c1be8c2d04fe 0x943ff88df06ee 0x22bc01c824105a2) (w 0x1a40c84037806e 0x1d4201bc377006e 0xe4679833b01f6 0x1a61c383c880cf)))))) (q (q (q (q (q (w 0x137c42483910649 0xe412082d10766 0x239a035c03706ee 0x23e0c186ef0172) (w 0x24603383e71121 0xfc080832f1111 0x329412682d705da 0x222201fc3ff0bde)) (q (w 0xb5c176810104ee 0x19bc01f86b10e4a 0x16940dd84fd013a 0xfe01b803906ee) (w 0x1bd4181843100c1 0x1ac263803906ee 0x221c087806880c3 0x9e2034c7ff109a))) (q (q (w 0x1a2054c18d01d2 0x22bc034c03d004a 0x163c464803f00d6 0x244679403f80c2) (w 0x1ac457803f113e 0x1ffa01fc0250ffe 0x227c01280e71dce 0x227a030c03f0076)) (q (w 0x232401f803b00d2 0x24cc20f804280d3 0x158c1cb8d49076a 0xe41bb86f50b1e) (w 0x272035c46d0cc6 0x346c03580690376 0xdc1bb8061041e 0x43c24a4061807e)))) (q (q (q (w 0xe444268043011e 0x11842d2838307aa 0x30ac1f683b305fa 0x22bc12082d118ae) (w 0xfc01d889f00c2 0xe446f83770dea 0xfe01b80250ffe 0x1861e783f30741)) (q (w 0x10c211892d0a79 0x9462b8c2b00c2 0x163c1d98045007e 0x22bc12082d10776) (w 0x10e1bb80370072 0x131c26f83c511c9 0x943ff88af0086 0x3dc4724043807e))) (q (q (w 0x10c01f80250ffe 0xe1452f848c8087 0x1ffa030c4ed0bee 0x9401e803f1d9e) (w 0x2324127884c807b 0x163c2d28431088a 0xe3447383b70766 0xddc01d87250a5e)) (q (w 0x10c01b803911be 0x1a62778952806f 0xde01b803d113d 0x9c201ec4ef0641) (w 0x9b4364406b89d6 0xcdc0ed89c4811f 0x271402989088123 0x194461a86b880a7))))) (q (q (q (q (w 0x90c34c409d8d0e 0x1afc1e9844c8173 0x2a2c26f80251e26 0x1132060c6f90312) (w 0x356c72c8c271516 0x3c3ff807b0c52 0x1be428f80c10fe2 0x147c74140c1808a)) (q (w 0x31626f869f02d6 0x314007857d0961 0xdcc1918697008a 0x1be426f8247028e) (w 0x3561208552818b 0xf4c16881850a89 0x35411d84df0df2 0x30409386f907f2))) (q (q (w 0x102060c0c509be 0x14c69040c585e2 0x1ad459e86b681ab 0x23e19b808e81ef) (w 0x5342ff84f5082d 0x1f0c5628d42822f 0x146c220411b8ffa 0x3b406680550a3a)) (q (w 0x268c0eb82e301e2 0x18a4371886b056e 0x18641d1831300e6 0x39c6154055902e) (w 0x4be18989a2819b 0x242c2e080cd08e1 0x205c30c8055025e 0x17b202ac6e303da)))) (q (q (q (w 0xffc37180251676 0x18a402a89291736 0x1a040f68a8700e6 0x1ce0dd804080ab) (w 0x1d42055c0ab1045 0x47c44440cd8622 0x8b42f241198232 0x229208fc4d30d56)) (q (w 0xc7c67e412f804a 0x24bc23b8d308273 0x1a6c40d816314b6 0x182c33d83430da6) (w 0x34c209dc5930dda 0x12ca09ec5170a22 0xe542348cd50a72 0x51e19b8dc0827f))) (q (q (w 0x5362e6828b17c5 0x11320a7c0451165 0xf320aac50f0a2a 0xfa42768d370152) (w 0x1aa434586ab0a5a 0x134c0ba80410a66 0xdac13d847e8153 0x58602087a306ce)) (q (w 0xc3a0b1c9df0009 0x258432581678852 0xb5c1aa83510346 0x4d4678817101ce) (w 0x5ae22b810f0336 0x14dc0c7816708b9 0x5ac03b80230e02 0xdcc3d185f10396))))))) (q (q (q (q (q (q (w 0xd743ce87510dea 0xd9c1118a590082 0x59e3db810f0d3e 0x1c620b5c6f506cd) (w 0x35c0208167006a 0x1e940b587a30be2 0x88c3ce87510182 0xdcc02287b706ce)) (q (w 0x59e156875081af 0x1d440b385a91231 0x1ef45f185c10452 0x1bdc3d1836f06ce) (w 0x1041b388330ea2 0x1e8c1b787bd02c6 0x35c3e087b70d5e 0x1d4418883671066))) (q (q (w 0x3341b3416786ce 0x41c0178712819b 0x1ac09a8137079a 0x5e437684070f52) (w 0x2dc011864f0ae6 0xadc036808b075e 0x1e7417382ad0416 0x8a40cc8a5906ba)) (q (w 0x16a406b87c10f7a 0x17042e683670ea2 0x1c7c0b18be30082 0x59c06687bd0a92) (w 0x1e8c06b87c106de 0x1ac18880aa80d7 0x204a035c3670ea2 0x1e8c6c18041063e)))) (q (q (q (w 0x3c3d28ee906de 0x1f9c03582f51112 0x16ec36540cd86ce 0x173432b87b5090e) (w 0x203c2ac88230486 0x58e0d489df1026 0x16f416b83130151 0x222400787a502c6)) (q (w 0xd743ce822f00f6 0xd9c0cd8a5906de 0x35c3e080cd0f46 0x8a054c1ed00d6) (w 0x1b4045810f0d06 0x1d4415685a90416 0x3341b3819914b2 0x1f0403580a90082))) (q (q (w 0x17a035c16b01ae 0x82c03685c70116 0xab40cc819700d6 0x22246c1839d024e) (w 0x3043e0875105e6 0x17e3d287510b52 0x1ef4007810d0009 0x1d4403d85931112)) (q (w 0x1b841ae879d045e 0x10406087c100d6 0xe744028a548153 0x3ba417a81a91112) (w 0x1b843d180a90fce 0xf82054c04100d6 0x22241ce83991d8e 0x1d443f380ab05ea))))) (q (q (q (q (w 0x2952066c19900d6 0xe7400280d78206 0x1f0403586e1001e 0x58e09380410182) (w 0x8bc0b1807b105d 0xe720b3c7bf02c7 0x33444484e30832 0x2a40b3812705ea)) (q (w 0x17e3d2806b00be 0x1d44055834312a1 0x20bc17981628153 0x20dc05486af073a) (w 0x35a02fc7a500be 0x12054c12700d6 0xdb41738041128e 0x3043e0875100d6))) (q (q (w 0x3c3db80a90f4a 0x1ec43840a98f4a 0xf741eb822f0152 0x582054c05f07a2) (w 0x2ae059805f05e2 0x2ac2eb881f0ac9 0x3c3db8a5501ce 0x318c05982f51112)) (q (w 0x1ac1b687510152 0x17c1e883dd07ae 0x16a4020405f8f4a 0x2ae22b82d08153) (w 0x4f2066c6e30b09 0x242c440d78a0e 0x4f60c085688013 0x394a0b0c03908a9)))) (q (q (q (w 0x36c06c41638b66 0x36e1af8ba481b3 0x45a0b3c35f0819 0x69c0054117870a) (w 0x5ae00387268017 0x1020b7c2ad0081 0x1694020417b8b56 0x61e2ca80408307)) (q (w 0x1020c7c59b0081 0x22c020419785e6 0x23604680408117 0x102040c0810081) (w 0x82c0204087810e 0x6660f681ea8083 0x71a0cdc1ed03cd 0x41c18641a383da))) (q (q (w 0x6ee2d8846e8373 0x1d420dec0ab0761 0x2341db41bf8072 0x1ac5d18a54811b) (w 0x2a4045875a8383 0xedc03681c08117 0x1efc045802302f2 0x2a40de8d31011a)) (q (w 0xf441b4875100d6 0x3792046c3d707ba 0x72402f41bd84da 0x6fc3d141c1818a) (w 0x15fa0dfc0b30382 0x1d44305888106d2 0x1d440c387a906da 0x1efc518805e8383)))))) (q (q (q (q (q (w 0x19ec0e041c7837e 0x7260e3807e8383 0x1d440e480390009 0x1f0424281bf0f7e) (w 0x1ea20e4c1c7008a 0x1c041d441c18382 0x55c3e084e708ae 0x1edc3a8810f1d3e)) (q (w 0x61c0df87bf0392 0x30720c3c1c10ea2 0xa467841c181b6 0x6fc3df81c70366) (w 0x33c20d9c1c90f6e 0x6cc38f802b02ce 0x1d0439987630382 0x71c3ce835d0ef2))) (q (q (w 0x1a240a68549050a 0x17c0c387bd022e 0x6fc3df81c90f6e 0x118c27983608057) (w 0x1edc0df87bf0056 0x21f43e0402b8392 0x43c50382f70706 0x7243db806b08c6)) (q (w 0x1d4405481bf0f7e 0x5e40a68448822f 0x22c011887d0f82 0x196c15f8a070706) (w 0x2a4035879d0caa 0x61c3de81170ea2 0x7243db810f00be 0x3420d9c1bf0f7e)))) (q (q (q (w 0x5e46ea83db02ce 0x22c43e80230f82 0x1e741ae8383070a 0x1d4405481c700d6) (w 0xb8c0ee80b1022e 0x61c3de810f0366 0x1edc02f81bf0f7e 0x26fc0ce40238392)) (q (w 0x19ac2498415029a 0xd74087802314c2 0xac08b822f0f3a 0x6fc3df81870f7a) (w 0x8e0e487b700be 0x2c346b8857b05c9 0xaca015c10f03ae 0x1ef4305867b0b26))) (q (q (w 0x8c1b687510056 0x6fc3df81c90f6e 0x912015c7510dda 0x13c3de87510b26) (w 0x7243db802b0f52 0x1ae0df87bf0046 0x1edc3a8859306a5 0x1ef40df87bf0392)) (q (w 0x34626a8ab08117 0x1d8c5b841178b9a 0x1d042e78b19034a 0x2a4427a81171a32) (w 0xcdc19a808b1a26 0xac3d4804f00d6 0x17c3ce835d0046 0x6fc3df81c90f6e))))) (q (q (q (q (w 0x8e3a880390f46 0xae02e82f50fed 0x6d202fc00f1001 0x2d34023402f805e) (w 0x38744528d770b86 0x1ec3748197097e 0x1ae02e88a70cea 0x1b8c494856111b1)) (q (w 0x11a4189831f1162 0x19644de8b908117 0x75c5408b530be6 0x268c0738380822f) (w 0x3c404589a2829b 0x7940d1408b8fe6 0xdd42cf87b082cf 0x4be5b0812e82f3))) (q (q (w 0xe920c3c0b3018a 0x1a242e685c31a32 0x22a415287490f76 0x23c11c8025114a) (w 0x22c40c3886f0d12 0x121417a88af085e 0x2f2c0d88bd4830f 0x16bc32b84930222)) (q (w 0x1d0c0c385bb09ea 0x8e401288a51152 0x21bc344808f056e 0xbd4457842f1162) (w 0x14c6424187890a 0xcd418b84f51656 0x21bc15b8187017e 0x10bc45886891152)))) (q (q (q (w 0x2cc17a88af090a 0x30a413489d0830f 0xc44b1419d850e 0x1cfc39440318066) (w 0x1244207848e8067 0x2cc01282208347 0x22bc242842f1162 0x22cc09d88ad05ea)) (q (w 0x2ca0c3c0c5030e 0x3140c388a7025e 0x61e5a6842e825f 0x27440fc806f176d) (w 0xc5449580ed03fe 0x6a431f80890636 0x1be15b8ebf1d76 0x10120d9c1d713f9))) (q (q (w 0x740e340998132 0x1fda0e0c0170042 0x8a0e3c8cb1462 0x5e010801d002e) (w 0x39429f844709ae 0x5a00ec18918ce 0x394010c5310a16 0x2aa00ec189003a)) (q (w 0x3962a1853f09ae 0x39428484ff002d 0x842a141c98662 0x4bc44941cb8d42) (w 0x76e25484aa83b3 0x4d20eecb4d1001 0xf0c09841df82e6 0x5d410e41e3800e)))))))) (q (q (q (q (q (q (q (w 0x79e0ec87f283cb 0x126c3348383022d 0x359c082867d093a 0x7a60f88962822f) (w 0x7ae2a6858f13b9 0x2b920f6cded0879 0x2244954205899e 0x69c03c420b856e)) (q (w 0x1e603c81fa834f 0xb9417182bd0065 0x57e16e815e841b 0x88603a891b19e1) (w 0x5aa111c9e50879 0x1602094c04d0252 0x90c352416b856e 0x2cc3fa42298d52))) (q (q (w 0x8be5b482de8457 0xfec4d183130eed 0x138c63f847b01ce 0x55409f84988463) (w 0x1da4234867d19aa 0x1d4404083b282ab 0x11ec0c880bd12aa 0xdcc3b484690676)) (q (w 0x136c00b40bd889a 0x5400d80228323 0x1b8c5894015803e 0x7e0828c6e8037) (w 0x19cc25180df0589 0x271c2a7833d084a 0x1a5412b86e316de 0x37e00a84690cfa)))) (q (q (q (w 0x8e63fb84d30a55 0x9a0eecc6f03b9 0x77463780070472 0x26b4082890f0116) (w 0x122045c0450cfa 0x19c4aa869b0a9e 0x1264045833b017a 0x114297815519a6)) (q (w 0x12600a84690cfa 0x22e00382391001 0x2422024ca010091 0x12cc34d86d50666) (w 0x26b40f98499020a 0x5bc37680bb0152 0x5402484690cfa 0x2ee57789ec8093))) (q (q (w 0x1fa05ec47302a5 0x37c00d40498092 0x37e08b81c68037 0x2804024890f02aa) (w 0x45c0ae80de822f 0x280448780150092 0x4fc002834a81bf 0x1214669849900ce)) (q (w 0x37c02484690cfa 0x153c05e4049802a 0x19c1ea838b018e 0xcec669849912aa) (w 0x54234867d1402 0x37c024869f017b 0x11406f80bd030e 0x2f607e81be8093))))) (q (q (q (q (w 0x2002024c5190091 0x15b423e40df99aa 0xedc1d8808707ea 0xdcc234839319d2) (w 0xcdc13686cc81fb 0x114c2258480822f 0x27a0aec0150cfa 0x33546358b5f027e)) (q (w 0x5c2a780d8830f 0x6fe288801681b3 0x1c8401d837301b1 0x25f4635856d0206) (w 0x19e402e84690832 0x40e0db847c81b3 0x6de6bb82d31d75 0x1b5a0e3c2890c6d))) (q (q (w 0xdc73141dd8c46 0x11a40c341f3856e 0x9445e4187802a 0x99c12f826e8473) (w 0x28bc472423b866e 0x92651888e48487 0x6a125c7ff030e 0x379c253401b8a2a)) (q (w 0x3c4166831b062a 0x22f42a485f5056e 0x121400d88e7006e 0x101c46f88c911a6) (w 0x6e12587ff0a3a 0x6c28e84690019 0x363ff82490496 0x4fc53c8bed013d)))) (q (q (q (w 0x2a40c38b5f09b6 0xadc121801519aa 0x1d0a006c00d0ffe 0x57200dc317063a) (w 0x7ca04fc2370e4a 0x3600687ff01e2 0x8ca0aec819002d 0x541534187802a)) (q (w 0x8ce00a890083e7 0xfba11bc0150965 0x547094243802a 0x92e00a861e8493) (w 0x161a11ec0150479 0x54181424f802a 0x29600a80a484af 0x4fa12cc0150689))) (q (q (w 0x54046413f802a 0x23649a800c802b 0x4644a68af11191 0x55409688bd11ce) (w 0x3446f8469006e 0x1cb411c4119811a 0x239446f800d011a 0x3d408a41198232)) (q (w 0x1c9208ac2b701da 0xe445e81b70582 0x46437b8119001a 0x22f2096c08d1192) (w 0x239418f8ebb0072 0x2360468119025a 0x5e41fe808502cd 0x92c50c40858b3e)))))) (q (q (q (q (q (w 0x47440c894d14f2 0x464046882b0cfe 0x147406c400d801a 0x236234867917b6) (w 0x7e206cc1970019 0x139c4e441198252 0x232c094c4c31ace 0x234474867900ba)) (q (w 0x23606c800d004e 0x232096c10b0711 0x19e4094408d9462 0x234401805d0fee) (w 0x23606c8027001a 0x17446582011acd 0x4cc343899e8253 0x4a60aa86bd0252))) (q (q (w 0x234094804500d5 0x3417a800d01b2 0x227a006c00d094a 0x304457800d1da2) (w 0x2363ff806b91ca 0x22f206cc69f0085 0x13d454841298942 0x36409441338bf6)) (q (w 0x23646f808d11ce 0x36608782b71c09 0x15ac4728a310ffd 0x4a6006889f1192) (w 0x148c1e682970261 0x133c264810f09da 0xc5c6c74155870e 0x149c32986330d4e)))) (q (q (q (w 0x170c0878131091e 0xd640aa84cf0992 0x3ac711855482ab 0x15242e1838702aa) (w 0x1bbc49681c882ab 0x22f40aa88af02cf 0x237c46988870086 0x227c094806b0d3e)) (q (w 0x5563ff808d001a 0x170c46980d90d55 0x22f4006889f06b2 0x1ac35e869f0086) (w 0x1ffc046812911be 0x6140e4404382aa 0x3b443ff406b8dde 0x72a046c00d113e))) (q (q (w 0x10c06cc70108ae 0x10e04688af125a 0xdc45e88d30069 0x34021889f126a) (w 0x10e07c80bc806f 0xb3a046c6ef0391 0x4a05ec2cb1d26 0xbd440140f9801a)) (q (w 0x5562778ecf0253 0x4a20bcc02b006d 0xdc0bc894f0986 0x3e4768803702aa) (w 0xbd44004155804e 0x13bc261894e82f3 0x5d401580270252 0x55601b80f902aa))))) (q (q (q (q (w 0x2ff40dbc2f50fe9 0x387434a893f02f6 0x19d401586e902f2 0x200401288be82f3) (w 0x3b440bc803682f7 0x4a20aac0f902aa 0x4a6768802b104a 0x6da0bcc5a30429)) (q (w 0x3b444a7817914ae 0xc7c01b80270252 0x65a07cc0f902aa 0x43c02e88a71ace) (w 0x3407c81e71126 0xd0c0ee400d806e 0x176082897f0a1a 0xdc28f80c1008d))) (q (q (w 0x65c01b40f9801a 0x6dc0b08e1c8253 0xac34f86ff1b22 0x9c01b81291462) (w 0x5a006c0f9001a 0x204011402b888a 0x1cb444a4081810e 0x3e62778254810f)) (q (w 0x32094c0391181 0x1fd2006c037094a 0x82405d40378072 0x13da05dc0070e86) (w 0x12bc1138dc30b8a 0x2ec0a3811716ce 0x2ee11f8007062a 0x55615b826d0475)))) (q (q (q (w 0x152c32e8d0508cd 0x1b1a0b0c1b50e5e 0x1dd20bcc5fb09e2 0x232a0cbc2910eaa) (w 0x3c02a41b78746 0x22820e5c00d0092 0x3c47441dd8182 0x806377870283f3)) (q (w 0x225a10ac0c11001 0x228211cc8cd0092 0x22a211dc8e90092 0x22ca125c5b31062) (w 0x236a12ac8930092 0x22c212fc8990092 0x5fc0864263801e 0x32f4019426783ae))) (q (q (w 0x1972134cd4f1aae 0x8fc4b1426f9a16 0x28a4401423f9346 0x138c0c842718092) (w 0x275c01789a28323 0xadc0ed8706805f 0x339c148863915ee 0x1e343a385bf15ea)) (q (w 0x79439f874d0e92 0xd943be830083b7 0x14c0f087370e7a 0x2d42758b2d138a) (w 0x2d60ed80bf066a 0x76e2df81ed0c71 0x19743608e570145 0x27140ed83bf0f02))))))) (q (q (q (q (q (q (w 0xc00082910412 0x258c0f181b502e6 0x1e343c582b701e2 0x1cc439f874d0e92) (w 0x9ba000c0b50e86 0x78439b873b06ca 0xcd459689c500a6 0x434882b9017e)) (q (w 0x18d421b8acc8003 0x2d9c0aa868f09e2 0x42fe808f022e 0x89c1f484f68007) (w 0x17f45b381550c6a 0x51c19b868f0d9a 0x42fe800300a7 0x3afc09589a28003))) (q (q (w 0xe15b80f118de 0xb32051c0d51389 0x205ac2b9062a 0xd044f640d58006) (w 0x258c4d180bb0216 0x2ee15b80f11d7e 0x3c451a804d026d 0x4ae0ee8892809b)) (q (w 0x2ee00080d50175 0x2445e584d915f9 0x35615b8117066e 0x3520a3c43b038d) (w 0x35607885fd0ba6 0x5562e28bab0c65 0x2ec2fe80d500a5 0x105404b40018002)))) (q (q (q (w 0x5d405a874902c6 0x1d3421d829080a7 0x16fc39f86330c6a 0x14c0f280b5012f) (w 0xa442ea8b5680a7 0x10dc3ca87af0e9e 0x1cd4398843b0866 0xbc4eb81610e5e)) (q (w 0x28c019821f060a 0xadc02980f301d6 0x304459402f8006 0x14e11d812b0092) (w 0x28e09b85791a51 0x194085810702ea 0xadc13689a3028e 0x3c40068053005e))) (q (q (w 0x12444a40018002 0x114450402f9182 0x15e40dc88fa8177 0x5d400180b5009a) (w 0x56206ac963056e 0x2bf40a084d1012a 0x5d40f180a30e56 0xcdc048868f165a)) (q (w 0x35410b808f022e 0x81c453408f81e2 0x280466a80d68123 0x22c2048c091012b) (w 0x23c0958091040e 0x40a047c001004e 0xaa42348ce90322 0x1445da823b02de))))) (q (q (q (q (w 0x34013808f0472 0x33bc36340018002 0x16cc461889904be 0x600680010b6e) (w 0x145c28880fd002d 0x1c000408f9402 0x3c411f4001864e 0x28e0c7808e8123)) (q (w 0x229a000c0910001 0x7c4060813702ea 0x8e4078896301c2 0x1c00684851186) (w 0x33a400f80948123 0xaa00fc0010122 0x145c0b6402b88a2 0x246108829d085a))) (q (q (w 0x1140828c6f1161 0x7e00f88cb19d2 0x258c44a819f1d1d 0x42b585dd166a) (w 0x256006801f036e 0x33c202ac0551145 0x3c408789ed03d2 0x163c12740d59142)) (q (w 0x7c04a80d481c3 0x24940e440018002 0x17e40a3401f8dde 0x41c2bc8d290e86) (w 0x2d411f813703c6 0x3c46378175009a 0x10ec0cb404d800e 0x16d412885410c42)))) (q (q (q (w 0xf1c10982190b66 0x348a04ac629009a 0x8fc08581070af2 0x3c46378175016a) (w 0x2d615b833f000e 0x4a42a481bd0005 0x1882001c007016a 0x2f8c0d88371032a)) (q (w 0x16cc2da88b71782 0xc2d883c70782 0x12404a80270072 0x2d2001c001001a) (w 0x13402840959132 0xc0008899012a 0x1f8a001c00d001e 0x8dc28b8879158e))) (q (q (w 0x39c26d8191199e 0xbc66a8cf30076 0x32a408282671146 0x340078d6716c2) (w 0xe00180010396 0x28d2026c29f1131 0xecc763802b074e 0x484040801506f2)) (q (w 0x4fc448849b020a 0x560228cd501ae 0x5404ac00f0255 0x22a40864015801a) (w 0x3400a8095008a 0x2542428053000e 0x17fc1c44015801a 0x3ae024814e81ab)))))) (q (q (q (q (q (w 0xe00080030029 0xc00088d70169 0x74c3b686c6802b 0x34c69440b58c02) (w 0x2c40a481730052 0x258c4d18dd519e2 0x114450888b01e2 0xcc401040299162)) (q (w 0x222c133402181ca 0xc00a80010052 0x34768823a8003 0x22c200ac0030002) (w 0x44748015003e 0x145c0df40018006 0x560c183bc8007 0x228a00fc1850041))) (q (q (w 0xa6075889300d6 0x21ca000ca310001 0x2c62a680e106ee 0x3684263819f00c5) (w 0x2de2031c4bd1622 0x195451f40d387d6 0xe401340e18b02 0x4138800c81cb)) (q (w 0x3c600080450fe6 0x3722079c0010fe2 0xcfc3858115035e 0x3d407680b713ae) (w 0x23c3fb85491346 0x200c3fc8007006e 0x2a400687f10092 0x43fe82b70002)))) (q (q (q (w 0x29dc06a8ac081fb 0x32c0408041039e 0x1d0c0cf876f0e16 0x3afc19f80bd0e7e) (w 0x23c3fb8549016e 0x12440187f9000e 0x5bc054800d0fe2 0xc5415b80010fea)) (q (w 0xc4c3fe80090636 0x4079880101fa 0x413887f08013 0xb640114041801a) (w 0xde411b8517179e 0x25f423f84db0322 0x37c4a0808188d2 0x1143f980411002))) (q (q (w 0x272020c0010fe2 0xdc42038d9f0322 0x3afc2a48155058e 0x17041f8408f8bea) (w 0x5421b84d10062 0x1fd404b81b5005a 0x1cbc3b1876f011e 0x17d419f870f0e7e)) (q (w 0x258c0cf80a30fee 0x37c04080e7056e 0x1fc402488030ff2 0x1fcc4008009001a) (w 0xc5418d8001042a 0x260208313063e 0x43f98d5b01b1 0x540d0805e802b))))) (q (q (q (q (w 0xb600680090002 0x34004800f0161 0xc7c0a64031831e 0x1ff401880418fea) (w 0x24006805f005a 0x93c3fa40318002 0xc7c295814d098e 0x1fdc006805f000e)) (q (w 0xb43fe87f30062 0x102018c0010012 0x2402f80310306 0x401687fd001a) (w 0x157c2e081388063 0xc4020c54d06ee 0x170c09c408f831e 0xb43fe808f0fea))) (q (q (w 0x22a047c0310002 0x1ff4018808f0d3e 0x2402f8001005a 0x2a02004c00d0002) (w 0x130c6b3802d956e 0x402287f28063 0xadc18f87ee8117 0x1ff439687f506ee)) (q (w 0x22c3f8805f002a 0x5600680090002 0x243fc800700dd 0xe400087f50002) (w 0x202045c0010ffa 0x3c4400808199aa 0x2cd407380010fe2 0xccc048408f8012)))) (q (q (q (w 0x66c4e281810246 0x17cc30d81cf0236 0x1fd410888f1053a 0x1243148015011e) (w 0x24006808b0fe2 0x2adc2bb408f8002 0x75c6b385f50986 0x124401808f0fee)) (q (w 0x3404580010fe2 0x2ee4069408f8012 0x674660801b0f8e 0x1fe452b85c31b5e) (w 0x22c047800100be 0x10200dc009001a 0x3aac00d87f50b1e 0x23c02f8009002a))) (q (q (w 0x18a00dc00d0002 0xddc02f8bf901ce 0x106000800d011e 0x18e2a38a8d03ed) (w 0x9b40448147034d 0x33d402082690066 0x75c4128d4f0fea 0x44c00d87f71b22)) (q (w 0x23c02f80e1056e 0x1fe400480150116 0x72000c00d0002 0x5600080098e02) (w 0x57200dc0c50001 0x6a00ec11d0582 0x5ea018c5f50062 0x39c0e0863f0462))))))))) (q (q (q (q (q (q (q (w 0x2244260865f0a22 0x5f400d8127130a 0x11a415b80010582 0x232c5b088be8083) (w 0x10402180810036 0x1065148001004a 0x50c0b4834f0479 0x14441bd88910046)) (q (w 0x167c00e80170cc2 0x34024801b010a 0x4160817d023a 0x229c5b088a4803b) (w 0x7600d801d0082 0x9c0188041114d 0x94017401d803a 0x121400e88cd16c2))) (q (q (w 0x34024801b0002 0x114000811d19d2 0x360400580bc803b 0x1c08984ef017e) (w 0xadc006801d009a 0x27b2017c01b0536 0x2f407681d50232 0x12240d48b351d7e)) (q (w 0x6c0008007004a 0x228415b801d001a 0x13400d829b005e 0x5ea017c00d003a) (w 0x49c4508031806a 0x34000804d0036 0x3c02a4041803a 0x7400d802f0082)))) (q (q (q (w 0x49c018402f801a 0x4ac04a8001009a 0xbc006801b003a 0x40128086801b) (w 0x144017c01d0036 0x1e2018c01d1452 0x27142e882610806 0x2c38981ff0f5e)) (q (w 0x82c07680f5097a 0xd452084d30272 0x5ac0008127000e 0x6c15b80310226) (w 0x10ec67a81a68017 0x140c0e8808903f6 0x44c0008127050e 0x47a01ac01b056e))) (q (q (w 0x2c01a8007063e 0x940ad400b8062 0x2e00d80010016 0x94017806f1129) (w 0x2264000801b000e 0x24013402f803a 0x7400581d90002 0x3d40a840098002)) (q (w 0x1c520820b01da 0x1cb400d82b70226 0x139c64c40318036 0x2e0c21a8b77098e) (w 0x7640c480090062 0xbc000801d0016 0x319c20f80168013 0x80437784dd09ae))))) (q (q (q (q (w 0x54471893d0a1a 0x400581d90002 0x5600e800d0012 0x62404680251181) (w 0x6c00a872d0012 0x400e800b03b2 0x260598001801a 0xddc2c7821b04ad)) (q (w 0x2612005c0010a9a 0xddc03381831bfe 0x2284000807308d2 0x97401684c2801b) (w 0x6e47080158bea 0x11401d8ab30539 0xe400d88cb003b 0x3445080490476))) (q (q (w 0x13c00581b6801b 0x34242807f0072 0x6e00080091002 0xa343ab82210e11) (w 0x17e415e820d0672 0x33c67a82e305ca 0x235c445838703ae 0x4400807f021e)) (q (w 0x16e42368022804b 0x241c1ff87e1041e 0x7142af821b139a 0x3a3c2c7819f05aa) (w 0x6c01281b70a9a 0x1fc01c88e106ee 0x24400800d090a 0x403f400d8002)))) (q (q (q (w 0x19c5e781908037 0x96000800d0076 0x1c12e827d0985 0x2bbc2908aec805b) (w 0x310a017c13503fa 0x37c40c8801705aa 0x1f440c0802f00da 0x67c0e289070136)) (q (w 0x3a3c2c781eb0822 0x80c01681b70a9a 0x21ac0268175043a 0x1fc400d8039113a) (w 0x24006800f004a 0x2bb2016c00106ee 0x18d40c38aef05f6 0x6dc2f9861d019e))) (q (q (w 0x3854273867b0dae 0x6440ba82030a5a 0x92415185c1098e 0x13406686e30616) (w 0x6c01c889d10d6 0xb445180090fe2 0x4012800d001e 0x3400780250256)) (q (w 0x425f8001007e 0x405987f0801b 0x2cc2a88036804b 0x743fb402d8002) (w 0x1fc401687fd002a 0x2cc35e800d0d3e 0x1c01e40158002 0x1c2fa82e8803b)))))) (q (q (q (q (q (w 0xb400587f6805b 0x1fe400a80390ffa 0x3434f801b0166 0x425c40158002) (w 0xbe00080ac805b 0x70c6b28033045d 0xc60eb800709c2 0xa1c067815f0365)) (q (w 0x1c4ba8d8f0ef6 0x1a2c13a852c806b 0x10dc01a846309d2 0x134c5ca81cd0062) (w 0x1243f887f900c2 0x14143df40319006 0x17a43e185b9015e 0x157c4e685c107fe))) (q (q (w 0x15342c7802d0436 0xddc3fe80310fee 0xbc34f8551006e 0x243ff80150fe6) (w 0x355a016c001001a 0x23dc56283831c62 0x1bbc046805d0316 0x9043fb80ab03ae)) (q (w 0x154401b83770016 0xc6401800d0d3e 0xb9417081d11171 0xbc018802c806b) (w 0x24ea00ac0150012 0x4d43f280e9024a 0x134c0f28ee701de 0x43c003869f02ea)))) (q (q (q (w 0x32b40d18cec805b 0x1dc4385846519ea 0x6ea017c10f000e 0x1f941148b9517e6) (w 0x8142698b331562 0x1c34f85510f56 0xc6072800d0d12 0xde0338c3f154d)) (q (w 0x114000800d114e 0xc607280310073 0x1cfc171876f0259 0x15c42e585af0cb2) (w 0xcd419b80e30aee 0x225c0eb88fd0bea 0xb6a01ec0071132 0x40068127006e))) (q (q (w 0x39401e80310072 0x131c11a4031801a 0x33cc01d806701ce 0xde000837701d6) (w 0x18ac31880630ae1 0x10cc5218d410b82 0x1c1028c210502 0x340eb837704be)) (q (w 0xe421f82548073 0x231401b88a30fa2 0x5d4075403783ae 0x2340ba82548073) (w 0xdc0b880391146 0xc607280310472 0x394314869f0015 0x5400d8031001a))))) (q (q (q (q (w 0x43c0a58cf08063 0xf8c24b8e50806f 0x1a44f584ef0496 0xe6344810f0a3e) (w 0x2dda01dc5c901a1 0x1e1c01d877b087a 0x1dc0388075005e 0x13c0038039006e)) (q (w 0x394099810f1d72 0x54018801b001a 0x33c2bd82948073 0xc201ec1d71b12) (w 0x3940068015005a 0x14944f7820c8083 0xb9417185f90caa 0x43c0eb80cf02fe))) (q (q (w 0x233403588a68087 0x1a7c02080430016 0xe400680150062 0x2e00d80e50c52) (w 0x1c3bc84f90069 0x4005803e801b 0x390412d849e8017 0x5d461081e50406)) (q (w 0xc600487fe802b 0x2a01ac001097d 0x8a005c001097e 0x3ea01cc07d0106) (w 0x4080403f8002 0x14600080c68083 0x7ca02ac001048d 0x4183405d8002)))) (q (q (q (w 0x16000800480c3 0x90a031c0010675 0x405740678002 0x1ce000834a80df) (w 0x33203cc00105d9 0x4177407f8002 0x21600080a48107 0x2392000c0010455)) (q (w 0xa1c3a34047808e 0x9544574087851a 0x22e3f9812f0113 0xc03188910045) (w 0xe0408cd5007e 0x10601f80410045 0x8c0a98051068d 0x2c72037c46900de))) (q (q (w 0x8c028803f1296 0x152405a84ac8047 0xe7c27387f7126e 0x18c037804b1122) (w 0x2e542e784690ff2 0x1cc34484d30d4a 0x1400080090006 0x31fa01fc01b0016)) (q (w 0x35c03b81731746 0x11a409e88910fa6 0x22b401180090fe6 0x18c00188b107be) (w 0x229423488a910de 0xe00d803f0016 0x9444980050035 0x1ffa001c00b0006))))))) (q (q (q (q (q (q (w 0x13c465402380be 0x3c07c88c8807f 0x24011810f007e 0xfc2c98156807f) (w 0x2401184ef021e 0xfe00180270036 0xa025c26b11bd 0xfe03d803f003a)) (q (w 0x2c45e8489117d 0x27ac0bc82c280a3 0x195c231846500d2 0x75413283350ca6) (w 0x14414a8c79091e 0x13bc0878007090a 0x6c01f80090046 0xc00e80350006))) (q (q (w 0x98c01a88ae803b 0x8a2011c01d0006 0x1d0c3bd81a517ce 0xbe03a802e807f) (w 0x13d401f803700e2 0x9140ab8b0f066e 0x22a4437859306a6 0x8c75c88ad0d12)) (q (w 0x13c45388a5021e 0x74001848503ce 0xf7a001c01b0016 0x8c00188a910de) (w 0xe005801d114a 0x1c0400f401d808a 0x1fe201fc0030047 0x30402340458012)))) (q (q (q (w 0xfe01f8026808f 0x13e00180c10175 0x17e003804507bd 0xf7a031caf1007d) (w 0x7444a889910d6 0x76005804f007e 0x7401f85fb1a5d 0x196415e82c2809f)) (q (w 0xb8402780570bfa 0x2cb45a18d1505ca 0xfc75c801b0d9e 0x1cc087868100a2) (w 0xc28f8485012a 0x195c161404f803a 0x7546c0848f0926 0xfc2fd83e30d8a))) (q (q (w 0xcd400e810f1d72 0x156c32c81ee80af 0x13d400683e50aaa 0x18d44a98633051a) (w 0x3ae401f80030a3e 0x1b3c02b400d803a 0x14404a80730036 0xcdc340801d090a)) (q (w 0x15e001851f009e 0x254c00684f51b29 0x13c19b833500ae 0x1cc00d810f1d72) (w 0x1b3c001851f012a 0x742428051053e 0xf7c006c03f0d02 0xbc3bd404f807e))))) (q (q (q (q (w 0xf8c0ea803b006e 0x43c09982e91d72 0x6c00388b70002 0x2c006801d007e) (w 0xfc02f800c805f 0x2c5c0fa80368077 0xec003804f173e 0x6c006803f005e)) (q (w 0x147c023400d803a 0x157200ec00d0006 0xbe22c80a100fa 0x3fc05380dd0071) (w 0x4246eb844d04e6 0x116414c802f0082 0xc006803f0c52 0x14f42638328805f))) (q (q (w 0x22f41b783731bae 0x2c001803f001a 0x8942f58098806f 0x5b40a28dd70a6a) (w 0xecc02c805b02ca 0x1a7c3148299006e 0xfc00680030042 0x4600580110032)) (q (w 0x4200cc9d5007d 0x1ecc29e4011872e 0x4402081091bae 0x1f7c14780190862) (w 0x841a78357005e 0x3445e8003007e 0x232428f892d0016 0x22f4001801b00c6)))) (q (q (q (w 0x36005800d003a 0xc00686ff003d 0x1fc402488028007 0x237c04f88e6801b) (w 0x32008c0030026 0x144c033400d8006 0x18412c8191002e 0x24ea009c44b0dbe)) (q (w 0x1964032401781d2 0x170c5d38aff0172 0xc6441a40198006 0xc0048802803b) (w 0x121402480108043 0xbe009889c8023 0x4401780130095 0x1ff2008c02100e6))) (q (q (w 0x1cc33a87150106 0x832008c0210022 0xc0eb82e50326 0x2d54049848b0036) (w 0x1fda009c01b0a92 0x14b427380130a76 0x34000804502ee 0x3600584d30012)) (q (w 0x17411981991261 0x116c3cf8085027a 0xd0c00687c30562 0x2401380310dda) (w 0x6c04580210022 0x7a006c07b0006 0x243fe80118dd6 0x34da004c00d0042)))))) (q (q (q (q (q (w 0x634610828113ca 0x3c09888e901d2 0x43c460888f11b6 0xc00d8175000a) (w 0x1ec473400d8016 0x360018009001a 0x22cc001802311c5 0x172006c003001a)) (q (w 0x4e4c481810542 0x5d422d813500da 0x1476b810f0fc2 0x2eea00fc00b0036) (w 0x30843f2840b035a 0xbdc00f84d30502 0x3c003810f1dae 0xc004800d000a))) (q (q (w 0xf200fc00b0036 0x43c09d88a71b4e 0x34024801f1126 0x7e013801b0012) (w 0x8e00d800b0009 0x1f7c036845b0025 0x5d40878ed7026a 0x6c004800d1862)) (q (w 0x7c01380090046 0x22bc61888ac8013 0x26006801f0012 0x240068011004d) (w 0xc00280888013 0x2752002c01b0016 0x19421b811115da 0x1aac5b481ab01b6)))) (q (q (q (w 0x33041168329039a 0x170c3b084d3003a 0x1c001801b0012 0x3c03980450002) (w 0xc40108049004a 0x600580030116 0x58c3c482230c65 0x170c143828f010e)) (q (w 0x2006c01b0006 0x5a000c02100d6 0x3b9c10181e51c82 0x24026826302ea) (w 0x40028485000e 0xd3436b40118036 0x30c064842b085a 0x3b5c3ef802b0072))) (q (q (w 0x179c129824d00f2 0x1fc34a8b5b01ee 0x251447283d300aa 0x1400888e7115e) (w 0x2c00080090c52 0x2292008c0030036 0x2400388b7002a 0x6c0058001000a)) (q (w 0x6c03b81de800f 0xcc50e8b428027 0x170c1468287001a 0x3600d80030012) (w 0x18e411089e50ec9 0x4c00c800d1bda 0x10c00e88a9001b 0x2400385c3005a))))) (q (q (w 0x4002810f0022 0x1f82002c0030036 0x7e40878013087e 0x147c0008053001e) (w 0xa2003c003000a 0x3e00180050a3e 0x2c002806b1181 0x10c006400b8006)) (q (w 0x1428f88db021e 0x170c0078001003a 0x6c00380090016 0x6002806b0006) (w 0x14473851f02cd 0x1a80030002 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h27 h28 h44 h52 h58 h59 h64 h78 h79 h92 h96 h100 h106 h108 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2742652 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3938,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u92 Z1023 92),(R u101 Z1940 101),Z2824⟩,⟨⟨(R u100 Z177 100),Z4094,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1180,(R (R u106 Z2168 106) u122 122),Z3052⟩,⟨(R u106 Z505 106),(R u21 Z1456 21),(R u79 Z2412 79),(R u96 Z3310 96)⟩,⟨(R u96 (R u79 Z811 79) 96),(R u106 Z1758 106),Z2642,Z3670⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4003,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1060 85),(R u101 Z1988 101),Z2854⟩,⟨⟨(R u79 Z331 79),Z4131,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1218,(R Z2221 u108 108),Z3167⟩,⟨(R u79 Z551 79),(R u14 Z1520 14),Z2437,Z3375⟩,⟨Z894,Z1817,Z2686,Z3767⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4025,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1083 21),(R u100 Z2042 100),Z2899⟩,⟨⟨Z401,Z4147,Z401,Z401⟩,(R u121 Z1268 121),(R u101 Z2320 101),Z3226⟩,⟨(R (R Z644 u5 5) u15 15),(R u96 Z1588 96),Z2485,Z3519⟩,⟨Z927,(R u37 Z1876 37),Z2753,Z3868⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4045,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1131 21),Z2064,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z449 65),Z4163,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2369,Z3293⟩,⟨(R u79 Z753 79),(R u37 (R u1 Z1672 1) 37),(R Z2589 u122 122),Z3613⟩,⟨Z959,(R u101 (R Z1904 u69 69) 101),Z2795,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3983,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u92 Z1033 92),(R u37 Z1959 37),Z2832⟩,⟨⟨(R u100 Z185 100),Z4098,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1192,Z2183,(R u57 Z3106 57)⟩,⟨Z516,(R u85 Z1481 85),Z2416,Z3319⟩,⟨(R u96 Z822 96),(R Z1787 u36 36),Z2646,Z3694⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4008,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1065 85),(R u101 Z1998 101),Z2859⟩,⟨⟨Z336,Z4135,Z336,Z336⟩,(R u96 Z1223 96),(R u37 Z2281 37),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z567,(R u96 Z1537 96),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3427⟩,⟨Z898,(R u100 Z1850 100),(R u100 Z2692 100),Z3811⟩⟩,⟨⟨⟨Z87,Z4029,Z87,Z87⟩,(R u85 Z1103 85),Z2046,Z2908⟩,⟨⟨Z405,Z4151,Z405,Z405⟩,Z1305,Z2332,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z674 14),(R u96 (R u92 Z1633 92) 96),(R u57 Z2490 57),Z3525⟩,⟨Z932,(R u37 Z1882 37),Z2767,Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4049,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1142 21),(R u121 (R u106 Z2093 106) 121),(R u121 Z2940 121)⟩,⟨⟨(R u14 Z460 14),Z4167,(R u14 Z460 14),(R u14 Z460 14)⟩,(R u96 (R u92 Z1432 92) 96),Z2383,(R u96 Z3297 96)⟩,⟨(R u79 Z773 79),(R u101 (R u65 Z1698 65) 101),Z2594,Z3639⟩,⟨(R Z984 u91 91),(R u37 Z1908 37),Z2799,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3991,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1046 21),(R u37 Z1970 37),Z2840⟩,⟨⟨Z247,Z4102,Z247,Z247⟩,(R Z1203 u32 32),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R u27 Z528 27),Z1496,(R u79 Z2421 79),Z3325⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1798 100),Z2678,Z3704⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4013,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1073 85),Z2011,Z2875⟩,⟨⟨(R Z349 u69 69),Z4139,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u96 Z1228 96),(R u37 Z2291 37),Z3204⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1551 u78 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3491⟩,⟨Z903,(R (R u100 Z1865 100) u108 108),(R u37 (R u21 Z2710 21) 37),Z3818⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4033,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1108 85),(R u100 Z2050 100),(R u57 Z2923 57)⟩,⟨⟨(R u1 Z415 1),Z4155,(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u14 Z2344 14),Z3258⟩,⟨(R u14 Z688 14),(R u96 (R u92 Z1643 92) 96),Z2541,Z3548⟩,⟨(R u27 Z941 27),(R u101 Z1890 101),Z2776,Z3908⟩⟩,⟨⟨⟨Z149,Z4086,Z149,Z149⟩,(R u85 Z1156 85),(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨(R u14 Z471 14),(R u96 (R u92 Z1437 92) 96),Z2390,Z3301⟩,⟨Z777,(R (R Z1734 u36 36) u42 42),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3645⟩,⟨Z992,(R Z1931 u166 166),Z2804,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3999,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1052 21),(R Z1983 u167 167),Z2850⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z4127,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1214,(R Z2217 u108 108),(R u121 Z3138 121)⟩,⟨Z542,(R u14 Z1510 14),(R u79 Z2427 79),Z3352⟩,⟨(R u85 (R u65 Z868 65) 85),Z1808,Z2682,Z3754⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1078 21),Z2026,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R Z374 u136 136),Z4143,(R Z374 u136 136),(R Z374 u136 136)⟩,(R u57 Z1242 57),(R u101 Z2310 101),(R Z3209 u122 122)⟩,⟨(R u92 Z594 92),(R (R Z1577 u15 15) u32 32),Z2475,Z3501⟩,⟨Z923,(R (R u100 Z1869 100) u108 108),(R u101 (R u85 Z2736 85) 101),Z3824⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4041,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1112 85),(R u100 Z2055 100),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z440 65),Z4159,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u27 Z1352 27),Z2358,Z3262⟩,⟨(R (R u14 Z693 14) u142 142),(R u96 (R u92 Z1651 92) 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3609⟩,⟨Z946,(R u101 Z1895 101),Z2791,Z3912⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4090,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1167 85),(R u106 Z2161 106),(R u121 Z3028 121)⟩,⟨(R u106 Z489 106),(R u92 (R Z1444 u91 91) 92),(R Z2406 u15 15),(R u96 Z3306 96)⟩,⟨Z795,(R u106 (R u100 Z1753 100) 106),Z2630,Z3663⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1936 101),Z2813,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3939,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u92 Z1026 92),(R u101 Z1941 101),Z2827⟩,⟨⟨(R u100 Z180 100),Z4095,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1182,(R (R (R u106 Z2169 106) u108 108) u122 122),(R u92 Z3096 92)⟩,⟨(R Z506 u78 78),(R u21 Z1458 21),Z2413,Z3311⟩,⟨(R u79 Z812 79),Z1765,Z2643,Z3689⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4004,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1061 85),(R u101 Z1995 101),Z2855⟩,⟨⟨Z333,Z4132,Z333,Z333⟩,(R u96 Z1219 96),Z2222,Z3178⟩,⟨(R u79 Z556 79),(R u96 Z1527 96),Z2439,Z3382⟩,⟨Z895,(R u100 Z1845 100),(R u100 Z2687 100),Z3773⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4026,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1085 21),(R u100 Z2043 100),Z2901⟩,⟨⟨Z402,Z4148,Z402,Z402⟩,(R u121 Z1271 121),(R u101 Z2322 101),Z3227⟩,⟨(R u79 Z657 79),(R u96 (R u79 Z1589 79) 96),(R Z2486 u108 108),Z3521⟩,⟨Z928,(R u37 Z1878 37),Z2764,Z3895⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4046,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1133 21),(R u57 Z2076 57),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z450 65),Z4164,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u106 Z2372 106),(R u96 Z3294 96)⟩,⟨(R u79 Z757 79),(R u37 (R u1 Z1677 1) 37),(R Z2591 u122 122),Z3632⟩,⟨Z969,Z1905,Z2796,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3984,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1038,(R u37 Z1960 37),Z2837⟩,⟨⟨(R u100 Z186 100),Z4099,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1194,Z2188,(R u57 Z3111 57)⟩,⟨(R u27 Z520 27),(R u85 Z1487 85),(R u79 Z2417 79),Z3321⟩,⟨(R u96 Z823 96),(R Z1788 u36 36),Z2674,Z3696⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4009,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1066 85),(R u101 Z1999 101),Z2862⟩,⟨⟨(R u79 Z343 79),Z4136,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u96 Z1225 96),(R u37 Z2284 37),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z570,(R u96 Z1539 96),(R (R Z2457 u44 44) u176 176),Z3445⟩,⟨Z899,(R u100 Z1851 100),(R u100 Z2693 100),Z3813⟩⟩,⟨⟨⟨Z88,Z4030,Z88,Z88⟩,(R u85 Z1105 85),Z2047,Z2909⟩,⟨⟨Z406,Z4152,Z406,Z406⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u14 Z2333 14),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z683 14),(R u96 (R u92 Z1637 92) 96),Z2511,Z3545⟩,⟨Z933,(R u37 Z1885 37),Z2768,Z3901⟩⟩,⟨⟨⟨Z139,Z4083,Z139,Z139⟩,(R u21 Z1143 21),(R u121 (R u106 Z2096 106) 121),(R u121 Z2941 121)⟩,⟨Z462,(R u96 (R u92 Z1433 92) 96),Z2385,Z3298⟩,⟨(R u79 Z774 79),(R u101 (R u65 Z1703 65) 101),Z2610,Z3641⟩,⟨(R Z986 u91 91),(R u37 Z1910 37),Z2801,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3992,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1048 21),(R u37 Z1971 37),Z2841⟩,⟨⟨(R u14 Z261 14),Z4124,(R u14 Z261 14),(R u14 Z261 14)⟩,(R Z1204 u32 32),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨(R u27 Z532 27),Z1500,(R u79 Z2424 79),Z3327⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1799 100),(R u100 Z2679 100),Z3706⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4014,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2019,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨Z353,Z4140,Z353,Z353⟩,Z1231,(R Z2299 u173 173),(R Z3205 u122 122)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1553,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3495⟩,⟨Z904,(R (R u100 Z1866 100) u108 108),(R u37 (R u21 Z2716 21) 37),Z3820⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4036,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1109 85),Z2051,(R u57 Z2924 57)⟩,⟨⟨(R Z429 u137 137),Z4156,(R Z429 u137 137),(R Z429 u137 137)⟩,(R u92 Z1317 92),(R u14 Z2345 14),Z3259⟩,⟨(R u14 Z689 14),(R u96 (R u92 Z1644 92) 96),Z2560,Z3550⟩,⟨Z943,(R u101 Z1891 101),Z2777,Z3909⟩⟩,⟨⟨⟨Z153,Z4087,Z153,Z153⟩,(R u85 Z1158 85),(R u121 Z2109 121),(R (R u121 Z2945 121) u122 122)⟩,⟨Z473,(R u96 (R u92 Z1438 92) 96),Z2394,(R u96 Z3303 96)⟩,⟨(R u14 Z788 14),(R u106 (R u100 Z1749 100) 106),(R (R Z2617 u52 52) u179 179),Z3649⟩,⟨Z995,(R u101 Z1932 101),Z2806,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4000,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1053 21),(R u101 Z1985 101),Z2851⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4128,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1215,(R Z2218 u108 108),(R u121 Z3143 121)⟩,⟨(R u79 Z543 79),(R u14 Z1517 14),(R u79 Z2428 79),Z3357⟩,⟨(R u85 (R u65 Z873 65) 85),Z1809,(R u100 Z2683 100),Z3755⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4020,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1079 21),Z2031,Z2888⟩,⟨⟨(R Z375 u136 136),Z4144,(R Z375 u136 136),(R Z375 u136 136)⟩,(R u57 Z1245 57),(R u101 Z2311 101),(R Z3210 u122 122)⟩,⟨(R u92 Z603 92),(R u96 (R u79 Z1582 79) 96),(R Z2482 u108 108),Z3503⟩,⟨Z924,(R (R u100 Z1870 100) u108 108),(R u101 (R u85 Z2742 85) 101),Z3825⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4042,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1128,(R u100 Z2056 100),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z441 65),Z4160,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u27 Z1353 27),(R u106 Z2361 106),Z3263⟩,⟨(R (R u14 Z694 14) u142 142),(R u96 Z1656 96),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3610⟩,⟨(R u27 Z953 27),(R u101 Z1896 101),Z2792,Z3913⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4091,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1168 85),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u121 Z3036 121)⟩,⟨(R u106 Z495 106),Z1447,(R Z2408 u15 15),Z3307⟩,⟨(R u79 Z808 79),(R u100 Z1754 100),Z2632,Z3665⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z2814,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3981,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1027,Z1957,Z2829⟩,⟨⟨(R u100 Z182 100),Z4096,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1188,Z2170,(R (R Z3099 u108 108) u122 122)⟩,⟨Z512,(R u21 Z1462 21),Z2414,Z3317⟩,⟨(R u96 (R u79 Z813 79) 96),Z1782,Z2644,Z3690⟩⟩,⟨⟨⟨Z35,Z4006,Z35,Z35⟩,(R u85 Z1062 85),(R u101 Z1996 101),Z2856⟩,⟨⟨(R u79 Z334 79),Z4133,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1221,Z2276,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z562 u91 91),(R u96 Z1530 96),Z2444,Z3384⟩,⟨Z896,(R u100 Z1847 100),(R u100 Z2689 100),Z3774⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4027,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1086 21),(R u100 Z2044 100),Z2906⟩,⟨⟨Z403,Z4149,Z403,Z403⟩,(R Z1282 u91 91),Z2325,Z3231⟩,⟨(R (R Z669 u69 69) u78 78),(R u79 Z1595 79),(R Z2487 u108 108),Z3522⟩,⟨Z929,(R u37 Z1879 37),Z2765,Z3898⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4047,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1140 21),(R u57 Z2080 57),(R u121 Z2938 121)⟩,⟨⟨Z455,Z4165,Z455,Z455⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2379 u78 78),Z3295⟩,⟨(R u79 Z771 79),(R u37 (R u1 Z1678 1) 37),(R Z2592 u122 122),Z3633⟩,⟨Z981,(R u37 Z1906 37),Z2797,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3989,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u21 Z1044 21),(R u37 Z1961 37),Z2838⟩,⟨⟨(R u100 Z187 100),Z4100,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1195,(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3112 57)⟩,⟨Z521,(R u85 Z1490 85),(R u79 Z2418 79),Z3322⟩,⟨Z830,(R u100 Z1796 100),Z2675,Z3697⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4010,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1068 85),(R u101 Z2000 101),Z2863⟩,⟨⟨(R u79 Z344 79),Z4137,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u96 Z1226 96),(R u37 Z2287 37),Z3187⟩,⟨Z576,(R u96 Z1541 96),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3446⟩,⟨Z900,(R u100 Z1854 100),Z2695,Z3816⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4031,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1106 85),(R u100 Z2048 100),Z2910⟩,⟨⟨(R u1 Z408 1),Z4153,(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u14 Z2339 14),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z684 14),(R u96 (R u92 Z1638 92) 96),(R u121 Z2516 121),Z3546⟩,⟨Z934,(R u37 (R Z1888 u5 5) 37),Z2770,Z3904⟩⟩,⟨⟨⟨Z141,Z4084,Z141,Z141⟩,(R u21 Z1144 21),(R u121 (R u106 Z2100 106) 121),(R u121 Z2942 121)⟩,⟨(R u14 Z465 14),(R u92 Z1435 92),Z2387,(R u96 Z3299 96)⟩,⟨(R u79 Z775 79),(R u101 (R u65 Z1704 65) 101),Z2613,Z3642⟩,⟨Z989,(R u37 Z1911 37),Z2802,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3997,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1049 21),(R u37 Z1972 37),Z2842⟩,⟨⟨(R u14 Z262 14),Z4125,(R u14 Z262 14),(R u14 Z262 14)⟩,(R Z1206 u32 32),(R (R Z2196 u59 59) u171 171),(R u121 Z3132 121)⟩,⟨(R Z534 u15 15),(R u14 Z1506 14),Z2425,Z3328⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1800 100),Z2680,Z3750⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4015,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1076,Z2020,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨Z366,Z4141,Z366,Z366⟩,Z1235,(R u101 Z2304 101),(R Z3206 u122 122)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u27 Z1566 27),Z2464,Z3496⟩,⟨Z906,(R u100 Z1867 100),(R u37 (R u21 Z2719 21) 37),Z3821⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4037,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1110 85),Z2052,(R u57 Z2925 57)⟩,⟨⟨(R u65 Z434 65),Z4157,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1328 92),(R u14 Z2349 14),Z3260⟩,⟨(R u14 Z690 14),(R u96 (R u92 Z1645 92) 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3551⟩,⟨(R u27 Z944 27),(R u101 Z1892 101),Z2778,Z3910⟩⟩,⟨⟨⟨Z155,Z4088,Z155,Z155⟩,(R u85 Z1159 85),(R u106 Z2150 106),(R u121 Z3026 121)⟩,⟨(R u14 Z476 14),(R u96 (R u92 Z1439 92) 96),Z2399,Z3304⟩,⟨(R u14 Z790 14),(R u100 Z1750 100),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3651⟩,⟨Z1001,(R u101 Z1933 101),Z2811,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4001,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1057 21),(R u101 Z1986 101),Z2852⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4129,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u96 Z1216 96),(R Z2219 u108 108),(R u121 Z3144 121)⟩,⟨(R u79 Z545 79),Z1518,Z2429,Z3372⟩,⟨(R u85 (R u65 Z875 65) 85),Z1810,Z2684,Z3756⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4021,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1080 21),(R Z2033 u36 36),Z2893⟩,⟨⟨(R Z378 u136 136),Z4145,(R Z378 u136 136),(R Z378 u136 136)⟩,(R u57 (R u27 Z1248 27) 57),(R u101 Z2316 101),Z3211⟩,⟨(R Z613 u108 108),(R u96 Z1583 96),(R Z2483 u108 108),Z3505⟩,⟨Z925,(R u37 Z1874 37),(R u101 (R u85 Z2745 85) 101),Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4043,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1129,Z2057,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u65 Z443 65),Z4161,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 Z1358 27),(R u106 Z2366 106),Z3291⟩,⟨(R (R u14 Z695 14) u142 142),Z1659,Z2586,Z3611⟩,⟨(R u27 Z954 27),(R u101 Z1898 101),Z2793,Z3914⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4092,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1170 85),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u121 Z3037 121)⟩,⟨(R u106 Z500 106),(R u21 Z1449 21),Z2409,(R u96 Z3308 96)⟩,⟨(R u96 (R u79 Z809 79) 96),(R u106 Z1755 106),Z2636,Z3666⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1938 101),Z2815,Z3936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3982,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u92 Z1029 92),Z1958,Z2830⟩,⟨⟨(R u100 Z183 100),Z4097,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1189,Z2181,Z3105⟩,⟨(R u27 Z515 27),(R u85 Z1475 85),(R u79 Z2415 79),Z3318⟩,⟨(R u96 Z820 96),Z1785,Z2645,Z3691⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4007,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1064 85),(R u101 Z1997 101),Z2858⟩,⟨⟨(R u79 Z335 79),Z4134,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u96 Z1222 96),(R u37 Z2278 37),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z565,Z1533,Z2450,Z3424⟩,⟨Z897,(R u100 Z1848 100),(R u100 Z2690 100),Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4028,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1102 u150 150),Z2045,Z2907⟩,⟨⟨Z404,Z4150,Z404,Z404⟩,Z1288,Z2329,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z672 14),(R u79 Z1599 79),Z2488,Z3524⟩,⟨Z930,(R u37 Z1880 37),Z2766,Z3899⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1141 21),(R Z2086 u42 42),(R u121 Z2939 121)⟩,⟨⟨Z459,Z4166,Z459,Z459⟩,(R u96 (R u92 Z1431 92) 96),Z2382,Z3296⟩,⟨(R u79 Z772 79),(R u101 (R u65 Z1692 65) 101),(R Z2593 u122 122),Z3635⟩,⟨(R Z983 u91 91),(R u37 Z1907 37),Z2798,Z3921⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3990,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1045 21),(R u37 Z1969 37),Z2839⟩,⟨⟨Z188,Z4101,Z188,Z188⟩,Z1201,(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R u27 Z522 27),(R u85 Z1493 85),Z2420,Z3323⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1797 100),(R u100 Z2676 100),Z3703⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4012,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1069 85),Z2009,Z2869⟩,⟨⟨(R u79 Z346 79),Z4138,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1227,(R u37 Z2290 37),Z3198⟩,⟨(R (R Z586 u28 28) u140 140),Z1544,(R (R Z2459 u64 64) u176 176),Z3488⟩,⟨Z901,(R u100 Z1857 100),Z2700,Z3817⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1107 85),(R u100 Z2049 100),Z2911⟩,⟨⟨(R u1 Z414 1),Z4154,(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2343,Z3239⟩,⟨(R u14 Z687 14),(R u96 (R u92 Z1639 92) 96),Z2537,Z3547⟩,⟨Z936,(R u101 Z1889 101),Z2771,Z3905⟩⟩,⟨⟨⟨Z147,Z4085,Z147,Z147⟩,(R Z1154 u151 151),(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨(R u14 Z470 14),(R u92 Z1436 92),Z2388,(R u96 Z3300 96)⟩,⟨(R u79 Z776 79),Z1712,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3644⟩,⟨Z990,(R u37 Z1913 37),Z2803,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3998,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1050 21),(R u37 Z1974 37),Z2849⟩,⟨⟨(R Z270 u5 5),Z4126,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u96 Z1213 96),Z2207,(R u121 Z3137 121)⟩,⟨(R u79 Z539 79),Z1507,(R u79 Z2426 79),Z3351⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1801 100),(R u100 Z2681 100),Z3752⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4016,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1077 21),Z2025,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z369,Z4142,Z369,Z369⟩,(R u57 (R u27 Z1239 27) 57),(R u101 Z2307 101),(R Z3207 u122 122)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u27 Z1571 27),Z2465,Z3500⟩,⟨Z908,(R (R u100 Z1868 100) u108 108),(R u37 (R u21 Z2720 21) 37),Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4040,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1111 85),(R u100 Z2054 100),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z437 65),Z4158,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1339 u122 122),(R u106 Z2356 106),Z3261⟩,⟨(R (R u14 Z692 14) u142 142),(R u96 (R u92 Z1650 92) 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3608⟩,⟨(R u27 Z945 27),(R u101 Z1894 101),Z2790,Z3911⟩⟩,⟨⟨⟨Z158,Z4089,Z158,Z158⟩,(R u85 Z1166 85),(R u106 Z2152 106),(R u121 Z3027 121)⟩,⟨Z488,(R u92 Z1440 92),(R Z2404 u15 15),(R u96 Z3305 96)⟩,⟨(R u14 Z792 14),(R u106 (R u100 Z1752 100) 106),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3661⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1934 101),Z2812,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1987 101),Z2853⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4130,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u96 Z1217 96),(R Z2220 u108 108),Z3158⟩,⟨Z547,(R u14 Z1519 14),Z2435,Z3373⟩,⟨Z883,Z1811,(R u100 Z2685 100),Z3765⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4024,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1081 21),(R Z2034 u36 36),Z2898⟩,⟨⟨Z400,Z4146,Z400,Z400⟩,(R u57 (R u27 Z1251 27) 57),(R u101 Z2317 101),Z3225⟩,⟨Z618,(R u96 (R u79 Z1587 79) 96),(R Z2484 u108 108),Z3517⟩,⟨Z926,(R u37 Z1875 37),(R u101 (R u85 Z2746 85) 101),Z3866⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4044,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1130 21),Z2061,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z446 65),Z4162,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u106 Z2367 106),Z3292⟩,⟨(R (R u14 Z697 14) u142 142),(R u37 (R u1 Z1666 1) 37),(R Z2588 u122 122),Z3612⟩,⟨(R u27 Z956 27),(R u101 Z1901 101),Z2794,Z3915⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4093,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1171 85),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u121 Z3039 121)⟩,⟨(R u106 Z501 106),(R u21 Z1452 21),Z2411,(R u96 Z3309 96)⟩,⟨(R u79 Z810 79),(R u106 Z1756 106),Z2641,Z3668⟩,⟨Z1022,(R u101 Z1939 101),Z2823,Z3937⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
