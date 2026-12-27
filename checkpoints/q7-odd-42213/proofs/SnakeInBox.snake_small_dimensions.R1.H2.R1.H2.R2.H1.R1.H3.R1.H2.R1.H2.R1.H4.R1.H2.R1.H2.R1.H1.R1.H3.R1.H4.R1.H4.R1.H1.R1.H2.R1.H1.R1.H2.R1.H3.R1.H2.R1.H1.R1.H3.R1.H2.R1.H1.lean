import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659019165736) (lf 57349) (lf 57349)) (lf 1925293) (lf 110514274869385) (lf 57731139051561)) (node (node (lf 9731907717) (lf 125358553464916) (lf 9731907717) (lf 9731907717)) (lf 106114751766697) (lf 8781650092566125265038) (lf 1007715)) (node (lf 5838659603) (lf 68723570810925) (lf 1108007568553853078) (lf 69827176546398)) (node (lf 55528357437477) (lf 1614019) (lf 141302345375905) (lf 3228003))) (node (node (node (lf 2483101701) (lf 126455917625396) (lf 2483101701) (lf 2483101701)) (lf 11879686285) (lf 1695939) (lf 876643)) (node (node (lf 113261375783055) (lf 1925344) (lf 113261375783055) (lf 113261375783055)) (lf 1482805) (lf 1008921229322190992) (lf 1728691)) (node (lf 10738647176) (lf 69823350956091) (lf 14698569883) (lf 141304358772929)) (node (lf 125905692565637) (lf 125907840344261) (lf 59930162274341) (lf 10939924496))) (node (node (node (lf 7231862348606289805445) (lf 139650862661696) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 7449600047) (lf 14027432133) (lf 139104127590605)) (node (node (lf 1543675923) (lf 139654889193596) (lf 1543675923) (lf 1543675923)) (lf 4228177943) (lf 51132995624981) (lf 8523849851)) (node (lf 4093812749) (lf 105565935583406) (lf 139103322218701) (lf 3211529)) (node (lf 127004935774343) (lf 43435608825863) (lf 1892455) (lf 12080021539))) (node (node (node (lf 13356032135) (lf 1925315) (lf 13356032135) (lf 13356032135)) (lf 3288719401) (lf 7449731143) (lf 140203773255855)) (node (lf 46732801122323) (lf 16845856923) (lf 52232641470487) (lf 563017031416119356)) (node (lf 12953329809) (lf 141300197744801) (lf 123710025195735) (lf 3195205)) (node (lf 97318121808009) (lf 118211393151111) (lf 9076870067985174806694) (lf 15302156388)))) (node (node (node (node (lf 1106053) (lf 11275165736) (lf 1106053) (lf 1106053)) (lf 1532067) (lf 936859236700815496) (lf 7047028777)) (node (node (lf 11342585993) (lf 138552693194836) (lf 11342585993) (lf 11342585993)) (lf 797232803100295312) (lf 5436448841) (lf 811059)) (node (lf 5838659591) (lf 106115557187765) (lf 6241869907) (lf 572024230268092478)) (node (lf 29140078338053) (lf 1613893) (lf 9445746397716005126304) (lf 3309933))) (node (node (node (lf 4630814725) (lf 139650057355316) (lf 4630814725) (lf 4630814725)) (lf 15906218149) (lf 1925339) (lf 1925347)) (node (node (lf 44532435656713) (lf 15301697636) (lf 44532435656713) (lf 44532435656713)) (lf 522450545680990228) (lf 5704933395) (lf 958549)) (node (lf 745499) (lf 4362592303) (lf 68725718605909) (lf 141304291655872)) (node (lf 8412526040113556504708) (lf 125907571875973) (lf 4280131069392286416932) (lf 9664225296))) (node (node (node (lf 4764803079) (lf 14228676692) (lf 4764803079) (lf 4764803079)) (lf 11879702671) (lf 14832738501) (lf 1135037413930401964)) (node (lf 10134659219) (lf 4161060886) (lf 522468140014780436) (lf 8523833403)) (node (lf 4228128795) (lf 35738221944865) (lf 1135030266232520916) (lf 3309861)) (node (lf 1384489) (lf 56630687948871) (lf 495453140528414790) (lf 1597475))) (node (node (node (lf 40134925950983) (lf 17047249022) (lf 40134925950983) (lf 40134925950983)) (lf 35737416605737) (lf 7449731087) (lf 7449976913)) (node (lf 46732801122309) (lf 4362575931) (lf 47834259308566) (lf 563013732344234044)) (node (lf 123158188531856) (lf 141300197630113) (lf 140202833862863) (lf 3211591)) (node (lf 792726454291169416) (lf 8486430125394151096454) (lf 57731273498697) (lf 1335403)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 1044949476249731208) (lf 128108474212521)) (node (node (lf 5167521805) (lf 126458199326806) (lf 5167521805) (lf 5167521805)) (lf 3959857203) (lf 114912858284177) (lf 2023651)) (node (lf 10805764245) (lf 139101174472885) (lf 4501428942933745877018) (lf 9445881521099734106334)) (node (lf 88255274378863047984037892) (lf 46734143692805) (lf 6913040483) (lf 3342703))) (node (node (node (lf 11074084997) (lf 116561118134336) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 6241787981) (lf 7315693645)) (node (node (lf 114910844690577) (lf 15435915366) (lf 114910844690577) (lf 114910844690577)) (lf 99517816152213) (lf 14430150867) (lf 8389566517)) (node (lf 14631256219) (lf 8523341883) (lf 6241820749) (lf 3195139)) (node (lf 2751782919) (lf 125908377182341) (lf 130307766132901) (lf 15033565200))) (node (node (node (lf 10134560903) (lf 1835203) (lf 10134560903) (lf 10134560903)) (lf 16040452263) (lf 14832738445) (lf 7449927727)) (node (lf 10403111059) (lf 4094124083) (lf 121510330785941) (lf 16980598971)) (node (lf 6375858209) (lf 292768064666468384) (lf 1826911) (lf 3162411)) (node (lf 26940786647049) (lf 98531217821735768159698950) (lf 131407277777095) (lf 13423108168))) (node (node (node (lf 40134926016521) (lf 125357748158536) (lf 40134926016521) (lf 40134926016521)) (lf 3288702993) (lf 16040730831) (lf 60480388137040)) (node (lf 12147925125) (lf 8389107771) (lf 122609976631447) (lf 1153060609606910172)) (node (lf 417827) (lf 9445602264933595480224) (lf 1144037465621479630) (lf 3244363)) (node (lf 1044931881915957384) (lf 40136939708425) (lf 7047274537) (lf 17046683683)))) (node (node (node (node (lf 1597587) (lf 116560312827956) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 1695949) (lf 128108407095464)) (node (node (lf 1140973575) (lf 139652339056726) (lf 1140973575) (lf 1140973575)) (lf 12550840499) (lf 123709085556881) (lf 2056403)) (node (lf 87970997764232) (lf 1135012671898730668) (lf 14832853147) (lf 9445881518900173848766)) (node (lf 99517145063557) (lf 97926090784102505085681668) (lf 1876069) (lf 3277179))) (node (node (node (lf 13221601413) (lf 126456722931776) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 7315497029) (lf 7315497005)) (node (node (lf 7674638256168252850316) (lf 16912449643) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 99517749035156) (lf 14430134419) (lf 17114783975)) (node (lf 6241624091) (lf 1040447) (lf 139103322218715) (lf 3293443)) (node (lf 6912532487) (lf 8412670172895966150788) (lf 1062977070778040484) (lf 138548129792016))) (node (node (node (lf 11208351879) (lf 15436636262) (lf 11208351879) (lf 11208351879)) (lf 8781505959783715618958) (lf 5436465223) (lf 110621361574202983892762670)) (node (lf 7748434236364146507923) (lf 12685107355) (lf 117112082825364) (lf 68727731888189)) (node (lf 270353) (lf 106115691421857) (lf 69825364418639) (lf 3326251)) (node (lf 468400752277356552) (lf 127008023060679) (lf 9076870068535266394278) (lf 14362632278))) (node (node (node (lf 110510650499207) (lf 138551887888456) (lf 110510650499207) (lf 110510650499207)) (lf 4362477585) (lf 13893165199) (lf 1007733)) (node (lf 954862087049461892) (lf 4362575917) (lf 1108007568553951430) (lf 1153060608667254972)) (node (lf 1466531) (lf 565315) (lf 141302345490593) (lf 3293521)) (node (lf 10994736881380318609442) (lf 468418346611163144) (lf 7047258185) (lf 11274838056))))) (node (node (node (node (node (lf 155653) (lf 15033761832) (lf 155653) (lf 155653)) (lf 1433763) (lf 128107132035271) (lf 860233)) (node (node (lf 11342520453) (lf 126458065109076) (lf 11342520453) (lf 11342520453)) (lf 106114751766673) (lf 1712209) (lf 1007699)) (node (lf 188423) (lf 8389107765) (lf 9076798001593970114710) (lf 69827176546366)) (node (lf 29139809902597) (lf 1630403) (lf 1153045214564942032) (lf 3309923))) (node (node (node (lf 4630585349) (lf 12080472116) (lf 4630585349) (lf 4630585349)) (lf 15906250925) (lf 1794255) (lf 1007723)) (node (node (lf 113261375774854) (lf 16913268860) (lf 113261375774854) (lf 113261375774854)) (lf 33538661720085) (lf 1728595) (lf 1126035161941164210)) (node (lf 10738630792) (lf 4362592303) (lf 16846119067) (lf 141304224555201)) (node (lf 125906229436549) (lf 112713432342661) (lf 4280131071041755430980) (lf 92368640737296))) (node (node (node (lf 1105927) (lf 13422362691) (lf 1105927) (lf 1105927)) (lf 4058562945784431820814) (lf 14832771277) (lf 139104127590573)) (node (lf 3422724115) (lf 4161159206) (lf 46734814781461) (lf 8389615707)) (node (lf 6241624085) (lf 139650796044462) (lf 139103053717709) (lf 3178789)) (node (lf 127005338427527) (lf 56630687899719) (lf 61029808365607) (lf 12080930868))) (node (node (node (lf 7305658333200028598407) (lf 16912449603) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416622097) (lf 5302181903) (lf 1144045712696983758)) (node (lf 3556941829) (lf 9224227824150620029082) (lf 52232641372183) (lf 563017031415988284)) (node (lf 15100813457) (lf 106115557105825) (lf 140202833862875) (lf 3227973)) (node (lf 128104984289445) (lf 127007486173319) (lf 1908841) (lf 15435874339)))) (node (node (node (node (lf 1204357) (lf 15771959336) (lf 1204357) (lf 1204357)) (lf 1925307) (lf 8560226109437932765320) (lf 128108608659657)) (node (node (lf 13490069641) (lf 139652204838996) (lf 13490069641) (lf 13490069641)) (lf 864788446912544912) (lf 5436416017) (lf 679987)) (node (lf 14429642899) (lf 139101174472891) (lf 8255152219) (lf 141304358887647)) (node (lf 55528894341157) (lf 46734412161093) (lf 1153045214564843680) (lf 3342701))) (node (node (node (lf 2508919334607006007301) (lf 12885450816) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 12684992653) (lf 1053962173398220994) (lf 2056427)) (node (node (lf 2951623176328392572936) (lf 15772450916) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 522446697188851732) (lf 6107619411) (lf 958517)) (node (lf 120409073868947) (lf 69823350956079) (lf 6241869909) (lf 141304157438144)) (node (lf 1368103) (lf 125908377247941) (lf 4280131071041755185188) (lf 13087408144))) (node (node (node (lf 2617434119) (lf 14362001475) (lf 2617434119) (lf 2617434119)) (lf 16040468655) (lf 15906480325) (lf 1957999)) (node (lf 10403094675) (lf 34088216215574) (lf 522464291522641940) (lf 114248139091603012690067514)) (node (lf 6375612443) (lf 292768064666468384) (lf 1135030266232520908) (lf 3326245)) (node (lf 26940786663461) (lf 56630687883271) (lf 495453140528414758) (lf 1335363))) (node (node (node (lf 22541129293829) (lf 116561655005256) (lf 22541129293829) (lf 22541129293829)) (lf 26941055115281) (lf 4058707078566841466894) (lf 7449976881)) (node (lf 12147925139) (lf 68723839311931) (lf 51682885550102) (lf 141304224653533)) (node (lf 1335331) (lf 869299194305052832) (lf 140202699612375) (lf 3227975)) (node (lf 1044931881915957412) (lf 8486466157489704943750) (lf 57731273498665) (lf 1925283)))) (node (node (node (node (lf 1335431) (lf 12080144436) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 647245) (lf 128108541542600)) (node (node (lf 95117487743109) (lf 14362173526) (lf 95117487743109) (lf 95117487743109)) (lf 3557187603) (lf 123709085573265) (lf 2023635)) (node (lf 10134659209) (lf 139101174472877) (lf 14967087323) (lf 9445881521099734106302)) (node (lf 88255274414894044026257412) (lf 55530236715013) (lf 106993846205060452603936802) (lf 3252619))) (node (node (node (lf 13221568645) (lf 117660629778496) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 7315529805) (lf 7315693613)) (node (node (lf 6493974569610265067656) (lf 15772467302) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 103915996881045) (lf 14698586323) (lf 7852564565)) (node (lf 119859250946194) (lf 8523341883) (lf 8389369941) (lf 3227907)) (node (lf 6912548903) (lf 8412670172896167502018) (lf 128108474179749) (lf 125353990062096))) (node (node (node (lf 11208302727) (lf 15301640259) (lf 11208302727) (lf 11208302727)) (lf 12819226767) (lf 15906480269) (lf 8523735119)) (node (lf 12013723795) (lf 4228341787) (lf 121510330671253) (lf 17114816731)) (node (lf 6375858191) (lf 35738289045536) (lf 69825364451415) (lf 3195179)) (node (lf 468400752277372964) (lf 118211393167559) (lf 131407277777063) (lf 14227767331))) (node (node (node (lf 9740061023700435124228) (lf 126457259802696) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 35737416572945) (lf 14027448463) (lf 60480388137008)) (node (lf 14295408773) (lf 35738221977645) (lf 118211661586583) (lf 1153060609606910140)) (node (lf 811043) (lf 1153027620231053472) (lf 1144036915530088654) (lf 3293515)) (node (lf 1044931881915941000) (lf 468418346611163204) (lf 7047274569) (lf 17046986878)))) (node (node (node (node (lf 873787397950718084) (lf 117659824472116) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365933) (lf 1679555) (lf 1925227)) (node (node (lf 96216999387271) (lf 15302656100) (lf 96216999387271) (lf 96216999387271)) (lf 12148170899) (lf 123709085524113) (lf 2056371)) (node (lf 87970997764232) (lf 1135011022429913260) (lf 14967070931) (lf 9408965512754617893054)) (node (lf 125906229469349) (lf 97926681079912863791333380) (lf 59930162520133) (lf 3309947))) (node (node (node (lf 11074183301) (lf 12885778496) (lf 11074183301) (lf 11074183301)) (lf 3154436111) (lf 5167947789) (lf 68726792429645)) (node (node (lf 7674638256168252850312) (lf 16913358972) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 846776247694688404) (lf 14698569875) (lf 17114783959)) (node (lf 4093911061) (lf 8523341871) (lf 139103053766869) (lf 3326211)) (node (lf 88859811084653856798556166) (lf 1630279) (lf 1044961022799544484) (lf 139647641436176))) (node (node (node (lf 13355835527) (lf 876611) (lf 13355835527) (lf 13355835527)) (lf 1450033) (lf 6376005711) (lf 140203773452495)) (node (lf 1220629) (lf 16845873339) (lf 990909030104334484) (lf 68727329366077)) (node (lf 532513) (lf 141300197744829) (lf 6376054863) (lf 3178813)) (node (lf 97318121824421) (lf 118210990497927) (lf 8781695141208057757862) (lf 1835043))) (node (node (node (lf 11342520455) (lf 139651399532616) (lf 11342520455) (lf 11342520455)) (lf 106114751783081) (lf 16040845519) (lf 958563)) (node (lf 1237015) (lf 68723839311917) (lf 999917328870719638) (lf 2089087)) (node (lf 1859747) (lf 581699) (lf 141302345474257) (lf 3277139)) (node (lf 1433773) (lf 468418346611146760) (lf 7047258153) (lf 13087604776))))) (node (node (node (node (node (lf 155655) (lf 125355600674856) (lf 155655) (lf 155655)) (lf 1532079) (lf 114912455614601) (lf 860201)) (node (node (lf 13490004101) (lf 14227955796) (lf 13490004101) (lf 13490004101)) (lf 106114751733905) (lf 5436465225) (lf 1007667)) (node (lf 5838659591) (lf 8389107757) (lf 1794139) (lf 69827176415294)) (node (lf 55528894308389) (lf 1728707) (lf 1013431976714698912) (lf 3342691))) (node (node (node (lf 2483200005) (lf 15772057652) (lf 2483200005) (lf 2483200005)) (lf 12684992677) (lf 1925327) (lf 1941739)) (node (node (lf 1187857) (lf 17047486590) (lf 1187857) (lf 1187857)) (lf 270245118056103956) (lf 5839167571) (lf 1024117)) (node (lf 221203) (lf 532543) (lf 9224371956933029675162) (lf 141304291885280)) (node (lf 6641602578041397330052) (lf 125908377215173) (lf 4280131071041755430948) (lf 98965710602256))) (node (node (node (lf 1543577607) (lf 13423370312) (lf 1543577607) (lf 1543577607)) (lf 11879702695) (lf 15906513101) (lf 139104127393965)) (node (lf 3422740499) (lf 4161159190) (lf 51132995510293) (lf 8389615675)) (node (lf 414364153214615564) (lf 1581121) (lf 9298167940976811344076) (lf 3195173)) (node (lf 783718705347707014) (lf 47833655336967) (lf 56631493189671) (lf 12885426211))) (node (node (node (lf 1122313) (lf 16913031292) (lf 1122313) (lf 1122313)) (lf 4362477615) (lf 7449862223) (lf 1076488969238724782)) (node (lf 5704425477) (lf 1548349) (lf 51682885648454) (lf 563017030879117372)) (node (lf 15101075617) (lf 141300197728433) (lf 123710025162959) (lf 3293509)) (node (lf 128104447385737) (lf 127008023044231) (lf 7047274597) (lf 15436374118)))) (node (node (node (node (lf 1335429) (lf 138549740404776) (lf 1335429) (lf 1335429)) (lf 1053944579064430754) (lf 1044945627757707400) (lf 128108608659625)) (node (node (lf 13490266249) (lf 15034138710) (lf 13490266249) (lf 13490266249)) (lf 1466419) (lf 12396576851988690042896) (lf 549502932790951986)) (node (lf 14429642887) (lf 139100906021045) (lf 6376087635) (lf 141304358756543)) (node (lf 55528894275589) (lf 55530505183301) (lf 1153045214430625952) (lf 3211631))) (node (node (node (lf 9463472261) (lf 13087801408) (lf 9463472261) (lf 9463472261)) (lf 15906349229) (lf 1679437) (lf 1941613)) (node (node (lf 2951695233922430500872) (lf 138553766936676) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 522450545680875540) (lf 5839151123) (lf 8389566565)) (node (lf 12483518610) (lf 8523358271) (lf 8389369947) (lf 3162371)) (node (lf 3154452519) (lf 117111747289221) (lf 130307497681061) (lf 116557896908816))) (node (node (node (lf 4764917767) (lf 14362894422) (lf 4764917767) (lf 4764917767)) (lf 12819226791) (lf 13758931085) (lf 8523735143)) (node (lf 12013707411) (lf 1531963) (lf 4280059003001081724948) (lf 17114833147)) (node (lf 4228128791) (lf 35738289143856) (lf 1135028616763703500) (lf 3211559)) (node (lf 22542605918217) (lf 98530627489893313900199942) (lf 468430992672604198) (lf 1597603))) (node (node (node (lf 40133315338245) (lf 117661166649416) (lf 40133315338245) (lf 40133315338245)) (lf 3288703017) (lf 14027448519) (lf 7449747505)) (node (lf 14295408787) (lf 4094124085) (lf 423386199232135190) (lf 141304224653501)) (node (lf 303139) (lf 1153027620231151792) (lf 140202699579599) (lf 3342663)) (node (lf 8560081976655523119240) (lf 1646665) (lf 860263) (lf 16912449571)))) (node (node (node (node (lf 1597575) (lf 13087703092) (lf 1597575) (lf 1597575)) (lf 7315267629) (lf 876621) (lf 128108541542568)) (node (node (lf 112161729937549) (lf 15772336214) (lf 112161729937549) (lf 112161729937549)) (lf 483379) (lf 123709085556937) (lf 2023603)) (node (lf 10805764233) (lf 139100905971885) (lf 14832853203) (lf 9445881521099733975230)) (node (lf 99517413531813) (lf 55531042086981) (lf 15504023779) (lf 3187075))) (node (node (node (lf 10000375941) (lf 15033958464) (lf 10000375941) (lf 10000375941)) (lf 4228259887) (lf 5436448781) (lf 8389501005)) (node (node (lf 7674566190327676371080) (lf 138553901154406) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 103366241173668) (lf 14295916691) (lf 7852564533)) (node (lf 6241345557) (lf 516143) (lf 8389369933) (lf 3252619)) (node (lf 56627600613383) (lf 7822338331541218279556) (lf 130307497435301) (lf 126453501706256))) (node (node (node (lf 13355786375) (lf 15302418532) (lf 13355786375) (lf 13355786375)) (lf 16040583343) (lf 8707854109071898083468) (lf 8523735087)) (node (lf 12013756563) (lf 4501284810151336230938) (lf 120960574963908) (lf 17114816699)) (node (lf 423372451980984334) (lf 35738154827808) (lf 6376087639) (lf 3244331)) (node (lf 468396903785332744) (lf 127007486189767) (lf 131407143297191) (lf 14228414548))) (node (node (node (lf 9740205138888510980100) (lf 13422649416) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 4362477609) (lf 14966972615) (lf 60480119504944)) (node (lf 14295670933) (lf 4362575925) (lf 122609976533143) (lf 1153060609606779068)) (node (lf 1351843) (lf 1153027620096835744) (lf 123710025212113) (lf 3342667)) (node (lf 385069) (lf 3837283095438648967176) (lf 7047274537) (lf 98967321215016)))) (node (node (node (node (lf 1089541) (lf 15033860148) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 1794253) (lf 893035)) (node (node (lf 113809185431687) (lf 15436873830) (lf 113809185431687) (lf 113809185431687)) (lf 12550824083) (lf 1008921229322191048) (lf 1859795)) (node (lf 10738647188) (lf 1564735) (lf 16846151899) (lf 141304359002337)) (node (lf 125905424130181) (lf 97926681115943859833552900) (lf 59930162520101) (lf 3342715))) (node (node (node (lf 13221666949) (lf 15772155968) (lf 13221666949) (lf 13221666949)) (lf 7449468967) (lf 7315628109) (lf 68726792429613)) (node (node (lf 7674638256168252833928) (lf 17046683755) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 103366241058964) (lf 8043744303020015894674) (lf 16577781975)) (node (lf 6241394709) (lf 140200686117051) (lf 123709890928845) (lf 3350935)) (node (lf 96218610196615) (lf 47834058006599) (lf 1062975421309026468) (lf 11274616867))) (node (node (node (lf 11208417415) (lf 1925187) (lf 11208417415) (lf 11208417415)) (lf 35737416622121) (lf 7449747535) (lf 140203773452463)) (node (lf 3556941843) (lf 16845889723) (lf 120960574849172) (lf 68726792364093)) (node (lf 4362346513) (lf 106115691323553) (lf 8523604055) (lf 3350935)) (node (lf 97318121824393) (lf 127007083520135) (lf 9076843046387410583718) (lf 1835171))) (node (node (node (lf 13490004103) (lf 117661971955796) (lf 13490004103) (lf 13490004103)) (lf 97318524493969) (lf 14966972559) (lf 958547)) (node (lf 188435) (lf 8389140541) (lf 1108007568553951382) (lf 69827243663455)) (node (lf 1351717) (lf 680003) (lf 123709890896033) (lf 3318163)) (node (lf 1417379) (lf 114912455614661) (lf 7047258185) (lf 109962437656616))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126455112319016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 1044949476249747652) (lf 7047028777)) (node (node (lf 110512261111941) (lf 15772319828) (lf 110512261111941) (lf 110512261111941)) (lf 864788446912544936) (lf 44535523123217) (lf 811091)) (node (lf 712727) (lf 95509714830349899919687724) (lf 6376104027) (lf 69826371108926)) (node (lf 55528088969221) (lf 1859779) (lf 1153045214564941984) (lf 3244397))) (node (node (node (lf 4630683653) (lf 138550545711156) (lf 4630683653) (lf 4630683653)) (lf 11611185293) (lf 1794243) (lf 1958123)) (node (node (lf 26940249612297) (lf 126459138850916) (lf 26940249612297) (lf 26940249612297)) (lf 522450545680990244) (lf 6107603027) (lf 958565)) (node (lf 483355) (lf 8523358271) (lf 1810525) (lf 141304291885248)) (node (lf 8412490009117514285188) (lf 117111478853765) (lf 4280113054993776934948) (lf 105562780467216))) (node (node (node (lf 2617319431) (lf 14227767363) (lf 2617319431) (lf 2617319431)) (lf 12819243183) (lf 14027432077) (lf 1067481769849749676)) (node (lf 3025491222364862709779) (lf 3355754518) (lf 522468140014780484) (lf 8523833435)) (node (lf 2214813719) (lf 35738356260897) (lf 1008927827197329612) (lf 3227941)) (node (lf 1035923583015338118) (lf 56629748359175) (lf 61029808136231) (lf 12886237248))) (node (node (node (lf 40133315338247) (lf 17046683715) (lf 40133315338247) (lf 40133315338247)) (lf 3288719377) (lf 6375989263) (lf 1144045712696787118)) (node (lf 5704687637) (lf 35738222026805) (lf 51682885648406) (lf 4612235521360850026556)) (node (lf 123708011454609) (lf 141300197728417) (lf 140202833862871) (lf 3342661)) (node (lf 128104984289417) (lf 7896134315035445444742) (lf 7047274597) (lf 1925155)))) (node (node (node (node (lf 1597573) (lf 139649252048936) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 1044949476249747592) (lf 128108608430249)) (node (node (lf 7379454313395251101828) (lf 125358687682646) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 434227) (lf 123709085573321) (lf 2056439)) (node (lf 117657878806662) (lf 106115557138605) (lf 8255168603) (lf 140204310257855)) (node (lf 88253503491431971867082756) (lf 55531042054213) (lf 1859683) (lf 3285391))) (node (node (node (lf 10000343173) (lf 109964048269376) (lf 10000343173) (lf 10000343173)) (lf 15906218125) (lf 5436448837) (lf 8389501029)) (node (node (lf 2951695242168969052172) (lf 139653278580836) (lf 2951695242168969052172) (lf 2951695242168969052172)) (lf 103915996995733) (lf 102157552558725185994768402) (lf 8389566549)) (node (lf 14631002258) (lf 516155) (lf 68725718556749) (lf 3187075)) (node (lf 56628003282983) (lf 125907840311429) (lf 130307766132933) (lf 117657408552976))) (node (node (node (lf 4765048839) (lf 1835075) (lf 4765048839) (lf 4765048839)) (lf 11745419407) (lf 15906611405) (lf 7449927759)) (node (lf 14161191059) (lf 4228358203) (lf 522468140014665748) (lf 16980599003)) (node (lf 6375612439) (lf 35738289143840) (lf 1135030266232471756) (lf 3309863)) (node (lf 26940786663433) (lf 98531217785703672605851654) (lf 495453140528185382) (lf 13422362659))) (node (node (node (lf 40134925950981) (lf 15034024008) (lf 40134925950981) (lf 40134925950981)) (lf 4362477613) (lf 14966989007) (lf 7315529777)) (node (lf 117110136283283) (lf 68723570860085) (lf 122609976631495) (lf 141304224522429)) (node (lf 319523) (lf 1153027620231151776) (lf 1008928926708973774) (lf 3195211)) (node (lf 1044928033423917192) (lf 44535120453701) (lf 7047274569) (lf 16912769148)))) (node (node (node (node (lf 1335443) (lf 109963242962996) (lf 1335443) (lf 1335443)) (lf 4094009381) (lf 12175328519692063703106) (lf 128108541313192)) (node (node (lf 112161729912964) (lf 138552827412566) (lf 112161729912964) (lf 112161729912964)) (lf 417811) (lf 114912724066449) (lf 2056419)) (node (lf 10805747849) (lf 864795044787683500) (lf 16846135515) (lf 9445881521099197104318)) (node (lf 125905692598437) (lf 55531042021381) (lf 8634112179769926238370) (lf 3219847))) (node (node (node (lf 11074117765) (lf 125357211287616) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 6241755205) (lf 8389500973)) (node (node (lf 7674638247921714299016) (lf 139653412798566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 103366241173652) (lf 14698602707) (lf 7852433461)) (node (lf 6241345549) (lf 8523341871) (lf 123709890978005) (lf 3260675)) (node (lf 6912598055) (lf 8412634141899923931268) (lf 1062977070778040516) (lf 15771762704))) (node (node (node (lf 10134610055) (lf 15435874371) (lf 10134610055) (lf 10134610055)) (lf 16040452239) (lf 1695823) (lf 69826438291535)) (node (lf 14161240211) (lf 12819341499) (lf 120960574963860) (lf 2072701)) (node (lf 1318945) (lf 106115691421873) (lf 8523604059) (lf 3309867)) (node (lf 468400752277372936) (lf 113812943986823) (lf 9076870068535266394310) (lf 14362001443))) (node (node (node (lf 9731907719) (lf 15772221512) (lf 9731907719) (lf 9731907719)) (lf 3288670225) (lf 16040714439) (lf 59380607877168)) (node (lf 117110136283269) (lf 68723839311925) (lf 135804116066455) (lf 1139548160517701820)) (node (lf 1368227) (lf 1597507) (lf 123710025212065) (lf 3211601)) (node (lf 483373) (lf 468414498119122952) (lf 860261) (lf 105564391079976)))) (node (node (node (node (lf 1409359877) (lf 125356405981236) (lf 1409359877) (lf 1409359877)) (lf 12685025453) (lf 1925325) (lf 909419)) (node (node (lf 113811198713999) (lf 1835115) (lf 113811198713999) (lf 113811198713999)) (lf 837768498751226002) (lf 941365585509941392) (lf 1859763)) (node (lf 10067542152) (lf 4362592315) (lf 14967070875) (lf 141304359002305)) (node (lf 125906229502117) (lf 117111747322053) (lf 55531981545509) (lf 9663963152))) (node (node (node (lf 13221798021) (lf 138551351017536) (lf 13221798021) (lf 13221798021)) (lf 4228243471) (lf 3984911095072614285324) (lf 110016824868412175078228012)) (node (node (lf 1204243) (lf 17047576702) (lf 1204243) (lf 1204243)) (lf 4228276247) (lf 1744981) (lf 2056315)) (node (lf 6241624097) (lf 140200686117039) (lf 139103322218709) (lf 3178761)) (node (lf 127005338443943) (lf 56630151028807) (lf 1062977070777794724) (lf 11275624488))) (node (node (node (lf 13355901063) (lf 1597547) (lf 13355901063) (lf 13355901063)) (lf 26941189333009) (lf 6375989319) (lf 131407143362735)) (node (lf 5704425491) (lf 12550824091) (lf 1761367) (lf 563017031416119388)) (node (lf 4362346513) (lf 141300197744817) (lf 8523604047) (lf 3178821)) (node (lf 128104984289447) (lf 127008023109831) (lf 9076870068535266164902) (lf 15301640227))) (node (node (node (lf 110512261111943) (lf 15034122324) (lf 110512261111943) (lf 110512261111943)) (lf 106114751783057) (lf 16040714383) (lf 958515)) (node (lf 5838659603) (lf 4094074925) (lf 1108003719927611542) (lf 69826438225983)) (node (lf 29140078370853) (lf 811075) (lf 141302345474209) (lf 3195235)) (node (lf 1532077) (lf 128106595147973) (lf 7047258153) (lf 116559507521576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xd3a365c6230d95 0x23160ad88c3864a 0x1c12463c3c309c9 0x232e19c88c98d82) (w 0x131a466c4a509cd 0x832467c6df0d06 0x1c12468c33d067e 0x1c842c648d38d06)) (q (w 0x1aec2b684f891ab 0x173434482c691af 0x236e1e184ea91b3 0x7e419b81ad0585) (w 0x1cd43a187550322 0x1c39687330e5e 0x237e326870291bb 0x10ac04b809d016d))) (q (q (w 0x1a4c34c871091c3 0x2396065812c91c7 0x1c14473c6850589 0x23ae34584e691d3) (w 0x23b6378869909ad 0x41c477c28f0589 0x23ce36686f091e3 0x13f247ac4a50991)) (q (w 0x1b0437148f78d76 0x23ee08384e891f3 0x1a4c28048fd894a 0x15941e984fb89f6) (w 0x3dc1d384d88a03 0x240634786f091ff 0x1bd2481c5910b91 0x135a482c6cd0e3e)))) (q (q (q (w 0x1b3437a490781ea 0x242e18889049213 0x1bd2486c7210b0d 0x243e38e86cd062a) (w 0x18a488c5ed0ce9 0x1a1c2d3491387b6 0x245e30885b6922b 0x13fa48cc3d90bb9)) (q (w 0x1b04380491b87b2 0x247e14782aa923b 0x248627286830e01 0x1352267c6a9099d) (w 0x1aa42654923873e 0x249e36686f2924b 0x6540cd88ab0419 0xf6c27d492982ea))) (q (q (w 0x24b619387049257 0x2422497c5671255 0x179c44d49098e3a 0x133635484cc9263) (w 0xada499c1950419 0xa0410649358d2a 0x221c468888a926f 0x1aac48f49398faa)) (q (w 0x8fc11d82c29277 0x8fe1cf84dc8477 0xa96156867f0549 0xab63ff80f50fe9) (w 0x24f643580f5102d 0x222a49fc1ab0585 0x1c124a0c82901ea 0x1df43b949438d7e))))) (q (q (q (q (w 0x25160fc84170eae 0x251e077829b056d 0x11a623184691241 0x1bd2490c3db0035) (w 0x1cf43ac49498622 0x12c426b475983f2 0x253646984e49297 0xdb24a7c4a50995)) (q (w 0x2546188819511a2 0x8324a9c6890b4d 0x110420749558da2 0x8741064957881a) (w 0x256e193835292b3 0x20424aec8d30995 0x24824afc81d02ca 0x59441849218706))) (q (q (w 0x594419496190fe 0x1a8427f4963911a 0x259e2c885a692cb 0x1bd24b4c1650fb9) (w 0x5dc0f745798af2 0x18b437c496b82ea 0x253e354894e92db 0x1492495c5611255)) (q (w 0x1a2c265496f8d9e 0x1d5e3ab81f892e3 0x24224b9c5270b19 0x193438349758a7e) (w 0x183c0e081f092ef 0x25ee32685c892f3 0x6540f9497d8b22 0x234c273497f8502)))) (q (q (q (w 0x17413d81f09303 0x34c14c810f041a 0x1b8a4c1c97f12d6 0x18bc37449858606) (w 0x262628b86a2930f 0x48a4c5c15706a9 0xec426c498d80ca 0x264619382c2931f)) (q (w 0x264e126824506d5 0x16ea4cac27906a9 0x1a2c1544997874a 0x266e0be81d29333) (w 0x1cca4cec6cd0e21 0x1c3aa899f8f26 0x16ec11486489343 0x8a40f949a38b6e))) (q (q (w 0x8324d2c6490446 0x1dc24d3c30d062a 0x267e20b8007133e 0xa9a499c9330571) (w 0x1e4c3b849a9851e 0x26b634085a49357 0x16da4d7c2990419 0x19042dc49b18c82)) (q (w 0xa7436886a29367 0x26de17282b6936b 0x1cea4dcc28f0585 0x1a1c2d1473b8e7a) (w 0x250a4ddc4c70e7b 0x6140e94943863a 0x129427249bd8bf6 0x270636086de937f)))))) (q (q (q (q (q (w 0x1a8a4e1c3271371 0x39c26449c58d9e 0x61430085a6938f 0x20dc1c7882e9393) (w 0x273613a83529397 0x1b824e7c6d50419 0x96c1aa49d18c6e 0x275633586e093a7)) (q (w 0x1a4ebc38f098d 0x1b8a399c7350e66 0x1a2c26447358d5e 0xe3c40f49d98556) (w 0x10e436f49db902e 0x277e0df820c93bb 0x27861b5831d0e05 0xaa24d0c9a103f1))) (q (q (w 0x1d540fc49e38d0a 0x279634482c28eab 0x279e26486830dbd 0x105a4f4c6810b45) (w 0xc2410647718ee2 0x1a6c16d893293d7 0x1a0c37142db8c56 0xfca4f6c4c71267)) (q (w 0x27c61c789ef8bf2 0x26f24dac4b91369 0x89415b49bd84ea 0x25762a8895c93e7) (w 0x16e24fac0d5053d 0x1a1438249f78c86 0x1cbc396800693f3 0x1cbe31589ce8e5b)))) (q (q (q (w 0xb224e7c389098d 0x1b3438949fb864a 0x27fe14782c693fb 0x280606d852709ad) (w 0x13a2501c3b10b75 0x18bc36f4a058d16 0x154427e4a078d5a 0x282e34286e29413)) (q (w 0xec426e4a0d8552 0x284607382a8941f 0x26e2509c6b10606 0x2244074a15864a) (w 0x132250bc1230f76 0x12c427e4a1981b6 0x18dc18086e09437 0x287e0468122943b))) (q (q (w 0x261a4f5c30f13d5 0x112c2dc49878d5a 0xe2426e4a218b76 0x289623685849447) (w 0xd3a513c4b109b1 0x15744964a2982ae 0x28b634485a49457 0x14cc47a4a2f8556)) (q (w 0x1722518c6b101ce 0x27aa519c4e90d0e 0x28d61b9836f04fe 0x28de37985b10569) (w 0x1bcc1b7864311a1 0x234251cc6cd0622 0x28ee1b783750506 0x1bcc34d821d0569))))) (q (q (q (q (w 0x19343804a3d8446 0x290629984c8947f 0x290e09381291289 0xa22522c65d0419) (w 0xdcc1b7824b043e 0x29262b284f8948f 0x292e25b856109f1 0x1acc1c789150995)) (q (w 0xdd410e82bc949b 0xc4445d89ea949f 0x294e35984ca94a3 0x172a52ac8371396) (w 0x1e5c3b04a578b22 0x1b0429986e28ec3 0xad252dc6af14b3 0x29760ff8299034e))) (q (q (w 0x160a52fc17d0579 0x11dc3334a618a9a 0x299634385cc94c7 0xae2533c0530241) (w 0x29a607881230062 0x1622535c55d1195 0x1a042e44a6d82ce 0x29c624a858c94df)) (q (w 0x120c4b94a738a82 0x29d61818a5892e7 0x178253bc62f0dc1 0x18bc2d54a798776) (w 0x225c2ae88c094f7 0x484017811c94fb 0x2a0629384dc94ff 0x1c4541c48b07f5)))) (q (q (q (w 0x2a1e1228372950b 0x36c37a869b056d 0x2a2626384cb0a4e 0x1644545c3c30b99) (w 0x2a3e35288f8951b 0x1022532ca6509d1 0x15744644a918712 0xbc01882bc9527)) (q (w 0x129435284c8952b 0x17d44394a978a66 0x1740e24a998c12 0xf0c2744a9b849a) (w 0x25661238958953b 0x256254fc0550bb9 0xdd415b82bd0532 0x2a8e3548a409543))) (q (q (w 0x2472552c0f509b1 0x15342c24aa78c9a 0x2aae2ae88cc9553 0x1ae42f086970e25) (w 0x2abe34f82b4955b 0x2ab2558c6b90bb9 0x1a7c15c4aad8cba 0x2ad635e85e09567)) (q (w 0x1c4a55bc4b11549 0x11142c64ab98496 0x2af622980969577 0x176239dc73b000d) (w 0x13ea55fc5950d72 0x159c27d4ac18ac2 0x2b162ca8ab49587 0xdba563c07107f5))))))) (q (q (q (q (q (q (w 0x2b2e1728ac9863a 0x2a4a566c48b0ced 0x9dc3dd4acf863a 0x2b4e102831895a3) (w 0x23d256ac1a30571 0xf742074ad78a4e 0x27ce4f982b895b3 0x43a56dc56711ed)) (q (w 0xd4256ec00b0012 0x19343394adf865a 0x297e1728a5e95c3 0x28aa571c5910b99) (w 0x8a437c4ae58d82 0x13641d281a695cf 0x9dc3dc4ae98572 0x2bb613b87ac95d7))) (q (q (w 0x16602980590165 0x161a577c53f09ad 0xc2c1064af18aa2 0x39c5204af38626) (w 0x1ac453a4a418d6e 0x2bd632585e094eb 0x1bc257bc03309b1 0xeec2044af98b5e)) (q (w 0xbf445a4afb89d2 0x105c4d5876295fb 0x18bc31a87638736 0x1bc434b85bc9357) (w 0x1a6c31286f295ff 0xc441b782b71542 0x1c5c34787189543 0x1c6614d810e8e2f)))) (q (q (q (w 0xa7a54dc1771535 0x189c331429f82f2 0xfae1c183ea8cc7 0xfa2332c6270cc9) (w 0xe1c2cb43e98706 0xf9e1c183e68b2f 0x12f21d9c3810765 0xe041dc44bd870a)) (q (w 0xed61c083b48773 0x7121dbc381076d 0x5dc0e341c582ee 0x199e3138666838f) (w 0x1922323c6250c8d 0x5d40d346498c4a 0x6960ba81a4834f 0x27d20d4c1750351))) (q (q (w 0x5d44ac49f585be 0x298e3138a6292b3 0x6ea31fc61d0c7d 0xdf425741bb82de) (w 0xe761bc839c895f 0xf321cdc3790735 0xdec1e843cd86f6 0xf3e1bd83ce87a3)) (q (w 0xe620c7c16d031d 0x187c32c439986f2 0x164e31085928cb3 0x64a0c8c16d0321) (w 0x1fc4bc419382da 0x2a362f48a8c92f3 0x27ea4e4c6b51391 0xc5451e49fb820e))))) (q (q (q (q (w 0x269631289a4947b 0x11a2104c20914b9 0x1abc36f44698ab2 0x26ae30e89aa94bb) (w 0x23824a8c17512a1 0x5b446e48e1802a 0x1ce639c800691bb 0x1a398c731000d)) (q (w 0x1d440fc40078e6e 0x7e63a981f88e6f 0x105a3a8c76f082d 0x1dd420b47538ee6) (w 0x12be3bd84ae882f 0x164a3b7c7810b25 0x1dfc2c947738f0a 0x164e3c185928eeb))) (q (q (w 0x1b2a3bdc7990d95 0x1e6c365477f8f3a 0x1cde3ca87368d97 0x1cc23a2c7970e89) (w 0x1e5c0fc47318f2e 0x1d463cb875083f3 0x1d1a3bac7970ee9 0x1e4c3b547478f26)) (q (w 0x1dbe3c9876e8ed7 0x1d92003c78f000d 0x1df43bc47658efa 0x1ce63be87388ef3) (w 0x1d2a3a9c77d0ea5 0x218400d474b8eba 0x1086210801a8ebb 0x6a1c2c3850035)))) (q (q (q (w 0x1f2400d43818702 0x1e0642f801a8efb 0x6a1bbc3770035 0xe1c00d43838706) (w 0x106e20d801a870f 0x6a213c4270035 0x215400d47838ff6 0x1e3e422801a8f0b)) (q (w 0x6a3c9c8490035 0x219400d4795905a 0x1e66434801a8f2f 0x6a3cdc84d0035) (w 0x214400d479d90b2 0x1fee40a801a8f93 0x10aa00dc7ab0035 0x1f3421540198032))) (q (q (w 0x3e007842a8f57 0x1eaa00ac0150855 0x1fac3ae442b8fd6 0x165e0bd85968ebb) (w 0x1df23d5c17913e9 0x1fa43c0477d82d6 0xdde3e583768f03 0x1dca1c3c17b070d)) (q (w 0x5cc2c9477382e6 0x1dd60b987748b27 0x1e0a3b7c1730edd 0x1f843c247838f7e) (w 0x1e3e3e8878e8f0b 0x1e523c9c7d50f25 0x1fbc3cb47958f8e 0x1e663f987988f2f)))))) (q (q (q (q (q (w 0x1e723cdc7d90f35 0x1f743e4479d8fca 0x1f363e187fa8f93 0x2a1200dc7a10035) (w 0xde44d547a18c0e 0x205638f8a388ff7 0xaaa416c00911c1 0x61451748458d12)) (q (w 0x1ba431685bc9093 0x1364293869d109b 0xc94478485189ba 0x21660c285aa90ab) (w 0x217e0c28953054d 0x137425a83a70709 0x2682430c53f09ae 0x60c432c2930522))) (q (q (w 0x69a434c2a50552 0x238615c89f30062 0xd5242fc6b510bd 0x1ac453b495385ea) (w 0xc9408382c49357 0x28be3568a7693eb 0x28e62b185690029 0x191c53bc22d0de9)) (q (w 0x13742258699150b 0x23b629f88ed09ae 0xada580c33911e1 0x1a6c36a89f30632) (w 0x2c0e14782a88dab 0x66c582c29b0571 0x2c26196834e960f 0x2c2e07680f30f05)))) (q (q (q (w 0x2202586c2f51611 0x2512587c6a90d4e 0x169c30e82150872 0xf0c4104b118b4a) (w 0x9541a04b13902e 0x2c56366899d0e2a 0x13ac25683c50e65 0x15543a94b1789ce)) (q (w 0x19344104b198ab6 0x22bc1c7887a9637 0x2c7e13c8352963b 0x207a590c1990571) (w 0x17dc4574b238bee 0x17dc3018870964b 0x2ca62fb88ac964f 0x1bc2595c5f71101))) (q (q (w 0x1a9c4564a85950a 0x12d41c04b2d8d4a 0x207a597c4dd120e 0x2a12598c6a70d56) (w 0x1b34599c4d50896 0x231259ac53f11e6 0x180c5664b3785fa 0x2ce617a88c4959b)) (q (w 0x2cee0c286b5054d 0x2cea59ec38909b5 0xb124d5c9ab0d0a 0x3ec27f4b3f851a) (w 0x2d0e17283549683 0x2d1612382530165 0xa645a3c03b0569 0x28f4123820d0412))))) (q (q (q (q (w 0x826550837506de 0x1ab42d286810dbd 0x12a4253899e9693 0x2d2e0be85a6933f) (w 0x131c06d8687057a 0x191a5a6c6b3099e 0xad45a7c44f0452 0x1a3c34a86f30dea)) (q (w 0x1bd4111895496a3 0x6d44d049558df2 0x1b3438a4b53835e 0x826188820896ab) (w 0xadc01d8229034d 0x1be437a869b056a 0xa0c13f820c96af 0x2d6e18e836a96b3))) (q (q (w 0x172a5aec3390589 0x2d7e2c8864d0366 0x295a5b0c69909fd 0x9d41aa4b638366) (w 0x187430f867296cb 0x1d4c3c4863e96cf 0x2da625384c88f13 0x132a5b5c2970589)) (q (w 0x1aec5aa4b6d81b6 0x2dc6293896c96df 0x13225b9c44f0c8d 0x1a2c1624b7591a6) (w 0x2de636886f496ef 0x25a5bdc21d034d 0xc941a94b7d889a 0x2e0617c835496ff)))) (q (q (q (w 0x112c15d803f076d 0x2e162a887049707 0x16445c3c1b30b99 0x2e2e1eb84089713) (w 0x13fc2a880fb11d1 0x113c37a4b8d89f2 0x2e461e988d6971f 0x1e525c9c5431245)) (q (w 0x2e5600780150032 0xb1a5cbc6850585 0x543cc4b998362 0x2d525cdc8bf001e) (w 0xccc3824b9d8e3e 0x187430f8670973f 0x5cc2d287de9743 0x130c3464ba382da))) (q (q (w 0x2e9632686708987 0x168a5d3c6a70b55 0x1b8445c4ba98c5e 0x135a5d5c61d0c46) (w 0x188c36f4bad81b6 0x2ec614a868c975f 0xd4a5d9c3350591 0x1b143714bb58652)) (q (w 0x1aec38d4bb785e2 0x19440d785ca9773 0x8d411b87029777 0xdf41bc84c6977b) (w 0x2f0638f8926977f 0x2ef25e1cb1d098d 0x2f1611a8233172e 0x2f1e35e83d909f1)))))))) (q (q (q (q (q (q (q (w 0x9c1cc873b0ecd 0x18842d2476786f2 0x2f2e34485cc9793 0x2f3611a82330591) (w 0x2eba5e7c2350585 0x5b40ea4baf8c3a 0xe544dd4bd182de 0x27a436f4bd38c76)) (q (w 0x2f5e31d842f17ab 0x295a5ecc04d0b99 0x16925edc2370466 0x11942e44bdd8b22) (w 0x2f660258bd897bf 0xe625f0c6890589 0xc741614be3885e 0x2f9e2c885a297cb))) (q (q (w 0x16aa5f4c9a70575 0x1c025f5c437087a 0x1c025f6c6230c3e 0x1b243824bef8d02) (w 0x242c45e4bf18642 0x168a5f9c8b91076 0xf642eb4bf5887a 0x2fe631686f097ef)) (q (w 0x1b825e4c61d1791 0xc841a74bfb8426 0x2ffe4f486e097fb 0x1a32600c03f0701) (w 0x940ea4c038982 0x6400a8784980b 0x1cac38a4c07801e 0x302e258891a9813)))) (q (q (q (w 0x2942606c17d03b1 0x3002528c3110fde 0x154427d4c0182ea 0x2e52608c0fb181f) (w 0xeec6074b95907a 0x187431085a29827 0x305e3648702982b 0x306626c84490a95)) (q (w 0x2ff260dc0190705 0x9a43ab4bfd85d6 0x543cd4c1d84ba 0x307e44a8019001e) (w 0xa6c07789f315d1 0x129c2634ae991fe 0xb14342892c9843 0x30960d981d49847))) (q (q (w 0x1732613c2950589 0x16442f58b6308c2 0x12c45e34c298366 0x30ae1ec840e978f) (w 0x135c26c8449076d 0x30be00580ef185b 0xeda618c38907ed 0x135c26c8449001e)) (q (w 0x22fc00c8b9a9867 0x30d61dd8b409737 0x22fa61bc6590ce5 0xad261cc62b0e22) (w 0x30e261dc17902ea 0x1a6c15c4c398c4e 0x3ec1dd8502987b 0xafe15f868c987f))))) (q (q (q (q (w 0x31065a682e513d9 0x306e1e983db1835 0x23fa621c0ef0705 0x1e42074c458962) (w 0x255c1dc840c80f3 0x308e1938c22988f 0x17742eb82510389 0x165e31485969893)) (q (w 0x312e2078033080d 0x1362626c3b9080d 0x2d1c15b40ef81de 0x313e0d981d2968f) (w 0x2674628c2550cc9 0x3ec1644c5396de 0x12e41c24c5589f6 0x316626982ba98af))) (q (q (w 0xd4a131c2631769 0xb1a5dac325179a 0xd4a5e6c16f02e2 0xefc5ef4bdb97b6) (w 0xe3431d85a297bf 0x112c1db463b8d5a 0xf3602783cc98b7 0x317619181b70585)) (q (w 0x172262fc1b9058d 0x2f6a630c45d08b2 0xfcc4214bdb8652 0x3102631c37b06f2) (w 0x15ac27c4c418d5a 0x319e10c818e98cb 0xfa2634c2f70dc1 0x13d41f34c6b88ee)))) (q (q (q (w 0x1522636c05f08ea 0x69a2a4c54f083a 0xb404b454f874a 0x231a016c0b90176) (w 0x123c2c54c6f8d06 0x11f402b80a298e3 0xd4228809698e7 0xd605a80bb0442)) (q (w 0x48a110cadd01f1 0x31de0428c7581e2 0x1c84468830f149d 0x31e63918aa0949f) (w 0x1bda2bbc5770af1 0x14fc26e457995ae 0x31061c78c4095af 0x2ffa63dc62f17fd))) (q (q (w 0xe3c3178bff8d5a 0x31fe1c783f698fb 0x13fc2b2805507d1 0x14c54f4c8189fa) (w 0x2bd657a8706953f 0x31ea641c053023d 0x168a63dc6b505ee 0x17dc4024c858c5a)) (q (w 0x322638f89fc990f 0xe12645c0810245 0x2043c14c8d80fa 0x3246464880c991f) (w 0x201a649c1071199 0x69a64ac7fd0be6 0x48a64bc03f0b66 0xaf264cc11d00a2)))))) (q (q (q (q (q (w 0xcc01f812306ce 0x153e1d3854e9937 0xe6a64ecab30b75 0x69a64fc72d0ebe) (w 0x328e15c8ca193e6 0x329635480db11e9 0x2512653c5ed15c1 0x1c1423086550d92)) (q (w 0x2d32654c4e50e0e 0x1acc4eb4cab871e 0x31062fe8c40995b 0x1c02657c4b109fd) (w 0x11a42354cb18ca6 0x2ea2234c653077a 0xe2426a446b8d5a 0x32ce25884d49753))) (q (q (w 0x135265ac90b1019 0x14fc37c4cb7874a 0x16442f285a49973 0x32f636087029977) (w 0x32fe283850d0991 0x33060b781710585 0x1c8c43386c110c5 0x33162c38cc38e42)) (q (w 0x135a663c32710cd 0x3002664c4d5007a 0x332e15e82b70536 0xdda666c55d09d9) (w 0x27543814ccf8196 0x3346147868c93ab 0x2efa669c37f06fa 0xaa266ac6af0a66)))) (q (q (q (w 0x2eb6355828f175a 0x135c667c0f3199d 0xde41be84ca99af 0x1a3266dc0e719b3) (w 0x1aac1bf837d198a 0x14644278165051e 0x180c1f94cdd8a3e 0x337e421837906f6)) (q (w 0x59428c851f0b0d 0x241c66a884699c3 0x204c670872310c6 0x1464290884f19ba) (w 0x331e663834e99ab 0x168a66ec2e51185 0xdfc1bc86a70bee 0x204c07882ba99c3))) (q (q (w 0x4ac1bb82f5033a 0x66c15d412b85be 0x4b440980cb01aa 0x1c7466342df85ea) (w 0x331e37b86f105ca 0x23ee1be837b11f5 0x338e241849b19bd 0x9d43fc812b05bd)) (q (w 0x219c1938353069e 0x33844298cdd1212 0x14642918cc70c5a 0x1612095c863109e) (w 0x55c0ae87a919c6 0x213c09585190a3e 0x3382095ccd51056 0x2cdc09542df8c5e))))) (q (q (q (q (w 0x23ba095ccd51056 0x331e07d8523864a 0x175a66ac8fb1095 0x338635c865b07aa) (w 0xaf2671c5ff0b4d 0xbdc4624ce58336 0x335e2588cd699cf 0x219c42b85f312f5)) (q (w 0xdfc1bd86bb0d7a 0x1594512497b9086 0x1a8c2ca8852944b 0x1c141fb86bf0bfa) (w 0x13f408d855100ca 0xfa409780d101aa 0xde41bd8b8d144a 0x3440974a259086))) (q (q (w 0x28944334b8d95b6 0x28964bd8325171a 0x344431857709f9 0x4bc59b82d905c2) (w 0xb864bd8a250262 0x2db417084b9025d 0x211c354837906fa 0x1af45fb42e199ae)) (q (w 0x9cc0ae895a944b 0x22c3fc87a9171b 0x2b6c08d8867011a 0x4bc06580d701a2) (w 0xc9458f40d785c2 0x58c66bc7a905c3 0x333206bc0d702ae 0x3336083837d06f6)))) (q (q (q (w 0x20ac42780d719a9 0x76c2ec40d78256 0x33ae2b4871699d3 0x33b600c800f06ed) (w 0x39c677c2f50551 0x33ce354828f19e3 0x1aa45dfc527177d 0xea42044cf5908e)) (q (w 0x14fc59b886299ef 0x213c06b8bbf108e 0x14fc4234bbf9056 0x2efc35286a910c6) (w 0x4ca06bc84f01ae 0x1a9c671413385b2 0x68c0cc88530ff2 0xddc09982bd02fa))) (q (q (w 0x4ce667837f06f2 0x35415b82d90261 0x213a06acccf0266 0x4bc068811d02ca) (w 0x35c67a8ccf0267 0x1af427f4bbf8256 0xde40c28ce299eb 0x3122671c6ab06fe)) (q (w 0x33e635e83d90b2a 0x212a67dc2290349 0x23ee66788fb1296 0x246a667c08d023d) (w 0xdec5c3491b8d7a 0x159c6624cfd86fe 0x35c0958132998b 0xdf447d884716da))))))) (q (q (q (q (q (q (w 0x33b206bcbbf06f2 0x161c26e844108de 0x4ce42e81650b1a 0x1aac42380d51025) (w 0x35609580d70d52 0x136206bc5b509b5 0x182c624412b874a 0x2db66258c4c91f7)) (q (w 0x190c36683130de5 0x313618182a8977f 0x162a67fc66d0e0d 0x11d427f4d018926) (w 0x59408e4d0389fa 0x135c22484d89a0b 0x306660c84d69a0f 0xd4a684c3df11ad))) (q (q (w 0x1b044964d0b84e6 0x343e29e84dc9a1b 0x344627c805f09f9 0x13ea689c44b0c8d) (w 0x4409743e187c2 0x345e23780149a2b 0x346624185510b05 0x346e3888c510e29)) (q (w 0xaa268ec3a50b6d 0x214268fc28f0d62 0xa9c154817d01b6 0x1a8437782b690a3) (w 0x348607a8aa509ba 0x2e4a691c28f19dd 0xb640964d258962 0x349e1ee840c825b)))) (q (q (q (w 0x333638e8ccd10cd 0xdf41bd8af109c9 0x16540e08ab09a53 0x112c68b4ab187ba) (w 0x345e378858d0b0e 0x3442695c6990de9 0x1be2696c68f0d32 0x5942c34abb9576)) (q (w 0x1aac6914d2f8e46 0x2b041ed897a9a63 0xb824bdc10d1a22 0x25ec66a4d3382ba) (w 0x35468a851f0a42 0xa3c62640d5909e 0x12541d084088a43 0x34563268cbc92f7))) (q (q (w 0x253a69ac19b0571 0xe9426e4d3781b6 0x1fe269dc0f51a73 0x36267ec85719fa) (w 0x42c075829b0972 0x140449580149a7b 0x34fe59b882a9257 0x546764d4182ca)) (q (w 0x7ac126837299db 0x35160af83549a87 0xf82676c85d19d9 0x25ec49543e1821a) (w 0x24ae03e810d07b6 0x178c305861119f9 0x21744958cd492f7 0x351e117864899fb))))) (q (q (q (q (w 0xe140d180410b7a 0x14fc552869d096a 0x34ec29e83a501ea 0x351c4bd85be9a93) (w 0x35364bd84109a97 0x14e42924d4f891e 0x1042dd8d4b0d2e 0x15841bb80f10346)) (q (w 0x33b406a8d3d096e 0x352e4bd8cfd1a9e 0x1ae407d8aab10cd 0xa6c25d86a301b2) (w 0x68c367837701d6 0xfac2ca85bb1346 0x25ec2068d4b1096 0x353c06a885d19da))) (q (q (w 0x1f2c67e8d49108e 0x36424a8d4c81b3 0xddc69e8cd481b3 0x35406c83a912f7) (w 0x12d409540d999fa 0x364042897a99ab 0x16ea06ac0d519fa 0x333447640d98b2a)) (q (w 0x12c442582df10c6 0xb7c431497b90a6 0xb7e429897b15de 0xb7a4b7c56112dd) (w 0x336216fc0d501ea 0x211c06a88530d4e 0x20aa16fc0db05be 0x55c0b2816319ae)))) (q (q (q (w 0x214582837692f7 0x169c0be812300fa 0x17dc353837f06f2 0xb7c06a885312f6) (w 0x1ea40b1812281ab 0x318c1fb848b00ca 0x210c301837906f6 0x1c8c4a440d581aa)) (q (w 0x3d4492884685bf 0xde41be80d501b6 0x1ea6193834c81ab 0x211c40986ab19b5) (w 0x1b4c292485381aa 0x11c438b49258ac6 0x3314425494988de 0x4ca4bdc1651a52))) (q (q (w 0x2bbc25981651a2e 0xb9415480db09ba 0x219c36088630dea 0x1aac147885d12f6) (w 0x2ce441541338d7e 0x1aac66981331057 0x4cc661882a8267 0x204c3558cd310a6)) (q (w 0x123c66f413381aa 0x330c69f482b8906 0x15a46a0882b0b16 0x218c67686c110ce) (w 0x4cc29f85370a7a 0x204c355885319a6 0x3ec16240d581aa 0x135434c86f08267)))))) (q (q (q (q (q (w 0x1482415c441088a 0x214204452181b6 0x25ee0b2858a90a7 0xb124e8c2fb13a1) (w 0x330e1478c63864e 0x331613c848b0ce9 0x3442666c22d0c91 0x9d433a4cd3896e)) (q (w 0x336617b82a699af 0x213a66dc4b91235 0xf5420740d581aa 0x1f4237840899bf) (w 0x263a676c10d09f6 0xcc091498f81e6 0x345e1f484f899fb 0x341c2a584230a26))) (q (q (w 0x34fe0e081ee9a53 0xb1a290c6a50a41 0x55c4614d4181f6 0x252e07a894a9a93) (w 0x13f2659c3a51965 0x33ec2db4d4b896e 0x335267dc69d0b76 0x1f40904cd581da)) (q (w 0x353e17a834c9a9b 0x18b433b4d5184ea 0xc741a64d538dee 0x9d40ad83549aab) (w 0x154424185889aaf 0x356e29f84d49ab3 0x14fc6aec71d11e5 0x358607a82b89abf)))) (q (q (q (w 0xf408f4d639696 0xb5c37c4d658066 0x35a620e85709acf 0x2c326b5c5510b09) (w 0x3ac15c4b0d82b6 0x2340904d6d8336 0x35c62b387109adf 0xb1a6b9c2270349)) (q (w 0x643c94d7591d6 0x35de4438015001e 0x35e607580f10f25 0x13ec27e83e518ad) (w 0x3044d04c578d7a 0xb0c62e82c7063e 0x35f612586669af7 0x35fe0cd82990569))) (q (q (w 0x13a249bc27b126d 0x134c1dc4d81894a 0x1ae42eb4d83807a 0x176c35e83e69b0b) (w 0x141c20b4d878bb2 0x1af46054d89887a 0xcc419b89449817 0x363601f81a49b17)) (q (w 0x363e07080e90e75 0x25be29c84b712dd 0x364624784950029 0x8326c9c8eb0589) (w 0x1bd4378822d05ae 0x9439d8d889b2b 0xa9c37182a90dc2 0xec01781e89b2f))))) (q (q (q (q (w 0x219643282a89b33 0x319635d84b718c9 0x642491c53d1245 0x1ce43a381091732) (w 0x1ba26cdc7570eaa 0x367618082a70432 0x424163804f09d1 0x368622c83ce9b3f)) (q (w 0x1df26d1c1570235 0x369603d8083160e 0x2a2a6d3c4a51539 0x2e8a545c17302de) (w 0x3dc5904ba38c5e 0xbf40ad834e9643 0x36ae1728b089b53 0x1df26d6c15b1611))) (q (q (w 0x2d226d7c0eb01e2 0x36ce3ef8db18c5e 0x36d65478527120d 0x36de38d855109cd) (w 0x2ea47ac6a911e9 0x1dc1444db982c6 0x91c086812100f6 0xdd41b78daf147a)) (q (w 0xc4439181651542 0x5bc4c84dbb82d6 0x8143324dbd82e2 0x2c544ce8c5708ee) (w 0x1aec38e85671586 0x36f43f8800902d6 0x36f66dd87c5021a 0x1f3c3f18cf90fbd)))) (q (q (q (w 0x33e630485f50bfe 0x1ef26dfc9910fe1 0x231267cc5e319f2 0x14fc4a54dc185ca) (w 0xadc11489ae9b87 0x9544d38927057a 0x1c742b3899d16aa 0x5bc6df87e702d6)) (q (w 0x1aec6df49af82e2 0x1f140b8816f135e 0x26be6de8daf1b76 0xb1a6ddc6a10571) (w 0x5c40b78dbd820e 0x26be4d78dbf8fae 0x37162a086470de5 0x23a26e3c19f13ed))) (q (q (w 0x12c409548e98672 0x372e1928cc09b93 0xb2a4d7c9af0fb5 0x16545fb42cb8672) (w 0x330619c8cc097ef 0x1c5a6e6c32711bd 0xed26e7c64b0aa2 0x5941b94dd18896)) (q (w 0x42c041877c9ba7 0x1f6c0b2811d0246 0xf946e587c51b5e 0x4640b0879e9bab) (w 0x2f4407d806500e2 0x1f140b8816f058e 0x1ef467c879f9b96 0xf943e78daf1baa))))))))) (q (q (q (q (q (q (q (q (w 0x2d041634cf987b2 0x1af467c817102de 0x159c46587f09683 0x26bc3f684f90aa2) (w 0x36966d78da499f3 0x13ec4ab847b0029 0xadc6d7810d00fa 0x175c2ee825113d6)) (q (w 0x1f1435e87e702d6 0x12dc34e86a11b96 0x36ca6eac3d91682 0x5b46ea85e30c16) (w 0x2d0425887d30a66 0x1ef26d9c9af0fda 0x36c15c879f0336 0x14cc62087df1546))) (q (q (w 0x1f3c30189af0fda 0x128c25887d31b66 0x1e7e6df8b410d42 0x5945a0c0f5143d) (w 0x2ba625a8ae89b67 0x7ca6dfc3091afd 0x24dc0cd8611011a 0x5ac6e587c51b7e)) (q (w 0x33e43ed4dd58fce 0x17343eb83bb19f3 0x17b40b9816f1516 0x1a54350879f0fc6) (w 0x66c0de8daf0572 0x3692545cdd50f9e 0x2a2c0f44da580f6 0x36fc49b819b1b4a)))) (q (q (q (w 0x1f9c0b58dcb0f8a 0x2a5c67c87d69517 0x3d434a86a10fa6 0x339415a806101b6) (w 0x7a454589eb038e 0x36fc49b819b1b4a 0x1f9c0b58dcb0f8a 0x5ae3cf89af0fda)) (q (w 0x17d45e88065023d 0x1f6a545c79f0fc6 0x133c1f887cf1256 0x3d46d787d30a66) (w 0x41c3eb8a8b01b6 0x2f3407d8bd10b9a 0x1fb40b987e702de 0x5ac3de85f5135e))) (q (q (w 0x1a320b5c79f0fc6 0x1a945d14173894e 0x1f7c2f389af0fda 0x5ae3cf87e302d6) (w 0xa9c0b583030f81 0x1f04358816d02e2 0x20c091479f82d6 0x7041ee85dc8f7b)) (q (w 0x1f5e07d811c8f9f 0x25b23efc4450b6d 0x39c15547e385ca 0x1f0435b817102da) (w 0x36c51149af82d6 0x14fc6958aee9447 0x2e8e237858c9517 0x1f1400a81651a5e))))) (q (q (q (q (w 0x1df46ad82f50896 0x3cc07686990d9e 0xb945458cb90dea 0x14fc0b587c10fce) (w 0x1f9e1dd840c8efb 0x1f4a5e6c5670b0d 0x179c57147d3935e 0x2b8e1728b70935f)) (q (w 0x1f4a5b8c10b19b5 0x1aac0b682a70efa 0x1f6c0b8816b0f82 0x5c62a08aba82db) (w 0x1fb23bec4b115dd 0x24ea0b6c79f02da 0x28543e247d381b6 0x1fc40b6816f0e3e))) (q (q (w 0x5ae0b587c11982 0x5ae0b5879f0fd9 0x1dba0b6c37f0b25 0xdfc3b9416f86fe) (w 0xdfe1bf87748b27 0x360a3b7c4531a8d 0x1c7c5df47738892 0x1e7e07a8d788eeb)) (q (w 0x20aa3e0c5e714ad 0x18746c447c58886 0x1fb62f88b5e8fb7 0x21623f8c5e512f9) (w 0x1b3436a482b8d6a 0x216600b8ae88dab 0x2542131c15d04c5 0x1c7459a49518e3e)))) (q (q (q (w 0x2aee07a8b2e92fb 0x1e224f6c6af13d9 0x1acc4dd47898c3a 0x2ba63578bd29377) (w 0x314a499c67d1265 0xf464d4b2f8d76 0x2d7e13d8d42966b 0x2122235c5f708d5)) (q (w 0x1ab45eb48498d6a 0x11a62ac8468977f 0x177a5e8c6b91811 0x35b22edc5db0d22) (w 0x17ac5b145df8536 0x2f4e25a8c2e96c7 0x2ba2581c6ab1605 0x10c45df4ae98a5e))) (q (q (w 0x11a62428468977f 0x2f5e206803d188d 0x169a604c1851275 0x30be2c881850d6a) (w 0x30ba54cca991929 0x2b8c4154c2f8bce 0x2b8e2fe885f195a 0xb3c0608bd91341)) (q (w 0x74c15582a7046a 0x6cc14789b9058e 0x84c15349a182d6 0x6cc14789a103a6) (w 0x268400f82aa9343 0x26860ea80d5051e 0x16440d985eb0d6a 0x314e5b1861f030a)))))) (q (q (q (q (q (w 0x5ac30f86330ea9 0x326e0c682aa992b 0x267264fc16b193d 0x6cc1634cb98e3a) (w 0x1ce432a87569983 0x1a1414982910e02 0x5ac31985a10556 0xb3c16882c28527)) (q (w 0x27964f285ca99b7 0xeda11bc237046a 0x2a94683803f0b66 0xf0c2e445b381ea) (w 0x22745b1880299f3 0x350e2c88cf89a57 0x2112603c8ab180d 0x1114323467b8cf6))) (q (q (w 0x4340858798908b 0x4400480f89a8f 0x35e631885a29adb 0x19f6343867d071a) (w 0x135c621c0f71885 0x1aec25b85029b07 0x40414b82c69b13 0x14bc4ee84c69b4b)) (q (w 0x36be108819293bb 0x472645c0f11915 0x35826e5c10b01d6 0x48a650c0f51942) (w 0x6fc6944dd582ca 0x10a456e81e913d6 0x332408f8c1906c6 0x20c004800d0246)))) (q (q (q (w 0x66415e83110d2a 0x2c8435088ff01ea 0x1dbe3b780409a53 0x32ea6ebc65d0bb5) (w 0xce44c04dd98c5e 0x376e083855d1303 0x2f4a4d6c9ad145d 0x287c3e48ddd8bbe)) (q (w 0x29ea6efc0f51932 0xe2445186a50bee 0x136444d817d0622 0x12d42ef8d61056e) (w 0x226a6f0c0f50536 0x5f40cd889d1bb2 0x9640f486a50cba 0x27ac1ac83631146))) (q (q (w 0x37663ee88a10622 0x228c2c8862f0b51 0xe244bc8951113a 0x1a9c26c85b3126e) (w 0x1a8414c898302fa 0x339415b82bd1136 0x377c3ee88a11bb2 0x47c086805d00ae)) (q (w 0x37843e480f500f6 0x259c44e45a99a52 0x24dc2f1838912f2 0x5f435384d90b66) (w 0x226c35082991306 0x228467282b7057a 0x1ec08f810d0fba 0x34a46f087c901ea))))) (q (q (q (q (w 0xc4453588a28b67 0x22342d488a50b66 0x3d403d811f021a 0x16a66948de10f92) (w 0x7861b181e10245 0x1ae42f086271489 0x3c00c801a8b67 0x161a4bcc7b7002a)) (q (w 0xe444cf49839746 0x1b7431a84c9099e 0x8f433a4a4582d6 0x1a0c6584ba38466) (w 0x19d410a87889963 0x14342574d298ce2 0x17403084fa895f 0x14402a84fa9bb3))) (q (q (w 0x10e431989449bbf 0x37860b585a70b4a 0x378e35e83d91495 0x379619c81070591) (w 0x379e36385530e01 0xf3a6f4c8e70e05 0x15644a24deb8eda 0x3a6f6c16b0aa6)) (q (w 0x1bc26f7c4990926 0x290a6f8ca850c86 0x5ac4344a4382d6 0x2d4e0b58b5290d3) (w 0x1cb2588c16b1621 0x5ac003472d82d6 0x1cc60b58730800f 0x1cea4cfc16b133d)))) (q (q (q (w 0x5ac399473b82d6 0x1ce60b587388e67 0x1d623abc16b0ead 0x5ac3aa475982d6) (w 0x1cde0b587368eab 0x2c5a0fcc16b03f1 0x5ac4a24b1782d6 0x30760b58c1c928b)) (q (w 0x32a23b3c16b0ecd 0x5ac6bd4ca982d6 0x362e0b58d8a9af7 0x365a432c16b10c9) (w 0x5ac6c74d9782d6 0x5ae0b58d9a9b1f 0x168a6cdc5130add 0x6ea1c6c945071a))) (q (q (w 0x15c23a7c7390e9e 0x182c5fb4df38a26 0x37d639c875697ef 0x20026fbc10509cd) (w 0x7a26fcc88f030a 0x6ac0f44dfb8112 0x1cfe396873e9bfb 0x37fe0c887390e91)) (q (w 0x6400780150f91 0x1cec20b4e019142 0xd5418f8c1c9c07 0x1a242e54e05869e) (w 0xaaa703c1b3058e 0xc40f54e09830a 0x5942c64e0b83e2 0x277e0bb89de9c1b))))))) (q (q (q (q (q (q (w 0x377c08d4e0f8bb6 0x377c4894e11821a 0x13ea709c10d1bb2 0x37fa70acc5707d2) (w 0x37fe15382a9004a 0x2045ac80930165 0x6860d085be9c2f 0x251465e823d1371)) (q (w 0xbbc29785291b16 0x116c3384e198602 0x16aa70dc6530e02 0xe3c2fe84cb0546) (w 0x81418b4e1d8d56 0x62c1534e1f83f6 0xf942ee4e218d56 0x2832711c6bd0382))) (q (q (w 0x1612506c53301ce 0x252712c44f088a 0x1adc6784e27845e 0x38a61c58e0299e3) (w 0x2a5c26380e501be 0xf141de84a50d4a 0xe9c07984dc9c57 0x137401784089c5b)) (q (w 0x6ac53c4e2f874e 0x189431586f294f3 0x233406d87d69c63 0x3ec0904e3391ea) (w 0x18943058d1c9c6b 0xc744784e378c52 0x38ee1818b029c73 0xb1407d85210239)))) (q (q (q (w 0x22ec1ae831d051e 0x38f61af83571c62 0x22ac71b860310ed 0x1f4c08c4e3f8bee) (w 0xb144dc80fb039a 0x7623e9c065051e 0x1a845524e41830a 0x326415b8ccb1c87)) (q (w 0x78c6744e4581ea 0x175a674c6290c4e 0x325c723c5d900c2 0xa6c26c8c0119d2) (w 0xaf415b86950d42 0x325e31486270402 0x33a631486271c8d 0x20941ab835d1c89))) (q (q (w 0x5f415a4e499c7a 0x6ac0ef880b03a6 0x392e2f1882504b6 0x17841f284bd0d45) (w 0x18ac0088ce91c96 0x33a631484290c4e 0xadc35180cf0eb9 0x33e314862b168e)) (q (w 0x33a725c0db152d 0x20941ab8e4919d2 0x1dac1e740cf9c7a 0x392c45d4ce98ee2) (w 0x1af437982b7112a 0xd7c312862b019e 0x221c71e882506ae 0x1bec1a140cf9c92))))) (q (q (q (q (w 0x1782726c20b040e 0x18a431383e5127e 0x393e6498894927f 0x393461c8551127e) (w 0xa347248887063a 0x24fe067869506be 0xd5c61cca9518e9 0x33c14d893f0eba)) (q (w 0x33e1ae8e3d104a 0x221a49fc1b31519 0xb0a63ac0f51c96 0x34c3ae4e498366) (w 0x31d464c811d056e 0xd7c71888bb1872 0x75a725c35d06ae 0x202c54c8e4d8366))) (q (q (w 0x484032807d00f6 0x307c6e5875d021a 0x107c12d8c391c96 0xd5c1ae8429084a) (w 0x3922067c0cf1166 0x12944e34357851e 0x36c626435d8d56 0x33c71e8824989b)) (q (w 0x4840648122819f 0x18a43128d1c9c7b 0x484086875c9a3b 0x253c60f8e499c7a) (w 0x1942148425083e 0x39c15e88249c97 0xea44438e4b01b6 0xe242e08617074a)))) (q (q (q (w 0x75c0be85b90b7a 0x17c4314862503a6 0x22ac12d81b31016 0x392e1b483651016) (w 0x1c5c35d85511c9d 0x39460738b029c9f 0x394e1728311104a 0x1aec2a88e331129)) (q (w 0x1b0445f87130e2e 0x189c31585270dc6 0xdbc17288870d52 0x393c3894e339176) (w 0x1c02727c6270c56 0x193436086751ab2 0x22ec7198e4f117e 0x22840b3836f1ca6))) (q (q (w 0x33c12d88870be2 0x202c10382010512 0xe9430b4d599c96 0x18a431285b90b7a) (w 0x5f42f88c4e9c67 0x170412d8d591c66 0x2512627c80b1156 0x31d45284d598c6e)) (q (w 0x61441282b50572 0x81c12d81d302fa 0x392e076875c9c67 0x1aec44a81b31c65) (w 0x202c2f587130d2a 0x313c3158627019e 0x394e3908e009c67 0x3956214841f084a)))))) (q (q (q (q (q (w 0xce41644e339c66 0x39662f58e4c9caf 0x3c44128185123d 0x5940918e4901b6) (w 0x313c353880b00ca 0x202c12d88a11cb2 0x107c2128429183e 0x6cc6f2491f989e)) (q (w 0x202c48f8e33117e 0x313e47f8ca0923f 0x38026f2c0f31ba9 0x107c07388870a7e) (w 0xb945818429084a 0x189438f88f30de6 0xc6c1b74e338c56 0x38cc450872102ca))) (q (q (w 0xa84067820b0402 0x109420f8e009c67 0x7846b04e598852 0x41c466888701ea) (w 0x225472c816506de 0x1c5c34a86bb0aa2 0x33c48f8e550e26 0x38cc412862b0c4e)) (q (w 0x294438f8e3083c3 0x3802719c2071176 0x36c5814e558e46 0x122c43b8a1f1cb3) (w 0xd8c52888251222 0x18ac12d86f305ca 0xa144bc8625040e 0x193420f8429084a)))) (q (q (q (w 0x78445f891f1176 0x107c21484251caa 0x34745304e5b9176 0x120c45588a10c22) (w 0x2b8448885510c5e 0x1934214841f147e 0x16a268ec6c10dae 0x17b468e4db39b66)) (q (w 0x96c48f81e1117e 0x122c4884d1d9cb6 0x25e412d8d1d10ee 0x107c2148425050a) (w 0x78445f891f0c9a 0x17c01e875c9a3b 0x103c71e81210822 0x21dc308808d143e))) (q (q (w 0x18bc241848b1156 0x10944bc8ae11222 0x22fc326841f0852 0x247c142825b0bda) (w 0x34741b48e5b03c2 0x247e35c871283c3 0x37aa68ec60f0511 0xf41da4deb8e76)) (q (w 0x189420f82bd0b7a 0x18942db4e5b8c52 0x5947004e5d8c52 0x132c06d81231cbf) (w 0x1aa40468e5d0712 0x7844598e37110e 0x398620f84250852 0x22ec1038a511c61))))) (q (q (q (q (w 0x6142dc88aa9c63 0x18a431281d902fa 0x16e46c685b69cc7 0x18a431282011b1b) (w 0x1ae46ed88be9ccb 0x399e51288950bb2 0x289473084a51129 0x21dc455880b110e)) (q (w 0x180c2fb86051c7e 0x189c31481e11166 0x225425288869c7f 0x189c5128e371cc2) (w 0x38de0f088b30c52 0xeec2ed81db0b71 0x38dc43b848b07e6 0x18943138e5d0712))) (q (q (w 0x25e40f088b30c52 0x107c2148425050a 0x1af4083889483b7 0x289a71bc28f058e) (w 0xe24149888701b6 0x27c437f806700da 0xf9c45f83f907e6 0x38dc2eb8c890776)) (q (w 0x6ac0e0828f0586 0x1aac067885d0c36 0x189c31481e11166 0x19dc31788bb0cea) (w 0xa144bc88770916 0x38fc0ed8c0704b6 0x1b6212841f0852 0x15400481a903dd)))) (q (q (q (w 0x80403685db1b0e 0x22cc31484250c4e 0xa8471f81db03c2 0x189c3148e6680db) (w 0xa4e1478dbc83b7 0x22540ed8dbd8356 0x784459806d144a 0x2632036c6270c52)) (q (w 0x39946038c0901b6 0x202c14481611cc6 0x80412d8e3f00da 0x10a4212841f040e) (w 0x1544465406d8542 0xb1c0328e3483b7 0x263614785e303ae 0xa240b083390fa5))) (q (q (w 0x1f4e10382011016 0x484512c0fb16b9 0xe2c1fb4e35851e 0x143425783d10ee2) (w 0x1c14329868d09c2 0xcc460b86c9058a 0x1c46e816d0eda 0x12be39987390e76)) (q (w 0x38d403b80810eb9 0x182c43b84af017e 0x6140bf81831156 0x26340d887d303b2) (w 0x217430d825b0d56 0xa3c2f181e11166 0x1b4405828902c2 0x1c4a257c2070402)))))))) (q (q (q (q (q (q (q (w 0x12bc45f86b91ca6 0x109420f86270c56 0x78445980cf0852 0x36c2d082aa895f) (w 0x3ec1dd811907e6 0x189c71b82c70bc2 0xdba286c28f0c52 0x1aac15382e51caa)) (q (w 0x40427347d3851e 0x22542568553131b 0x1d3435e87310ea2 0x19c1dd81bb0bc2) (w 0x6342d083fb13de 0x1954329850d0fa6 0x10a4212841f0c4e 0x22cc42e86290c36))) (q (q (w 0x22ec318848b0d56 0x1ae4644450d8c5e 0x72472f850c8fa7 0x22fc33a81e703be) (w 0x19dc31788bb0fa6 0x25e430788770916 0x301c12d85e3050a 0x10a403684af0c1a)) (q (w 0x7844598425083e 0x48a036c627019e 0x1c842b744af82c2 0x22fc35c87130e36) (w 0x1094313862b1bb6 0x33c44a84df0852 0x27be0f088b30a1b 0xd94636854d0b0d)))) (q (q (q (w 0xe0c61c8a7f0622 0x107c3f581651b96 0x22cc4f783d90852 0x2284036882503c2) (w 0x247c45f4c39897e 0x29441b28a8f18db 0x252c64b852705ca 0x209461c88870f3e)) (q (w 0x81c313862b00da 0x78445989ef019e 0x27bc1f2850c93df 0x320a286c1e11166) (w 0x175c0ef81c500ba 0x18a410386270bc2 0x3d428681e11166 0x29424f7c06d104a))) (q (q (w 0xadc45f82e51b6a 0x27bc34986950d72 0x81c036882501ea 0x29424f7c1e11166) (w 0x22ea61cc2e514b2 0x132454b85270dee 0x129461c82b701b6 0x1af445f88950d52)) (q (w 0x81c31586950d72 0x151c37b4c838c4a 0x18ac45d8e310e46 0x325e3128429083e) (w 0x21dc72d838f1155 0x225426784a31236 0x325c63a85331546 0x5f410381c500ba))))) (q (q (q (q (w 0x202c12d85e303a6 0x17840d585d703be 0x22cc4f788871906 0x1434314862703c2) (w 0x21de036882501b6 0x21dc1b28c3918d9 0x1aa406782070c56 0x22cc313806d104a)) (q (w 0x33e4f7888703c2 0x33c08c83630579 0x178c40581d302fa 0x77c0e2805d00a6) (w 0x320c2f085d70356 0x81c313806d104a 0x784459825b0c52 0x1b64f788870a1a))) (q (q (w 0xa1a067c05d14cd 0x1b410382010c1e 0x14360ad895a83c3 0x21de08580ed023d) (w 0x308a4f7c10709d5 0x32c1c14a67820e 0x8041434c39807a 0x1bc2636c06d040e)) (q (w 0x16e263ac6250c56 0x82c10388ab1252 0xb0a494c6290c4a 0xbf41a64c8393f2) (w 0x22fc35c871a992f 0x189c315831d064e 0x38d60ad83529b6b 0x1b441e8db504b6)))) (q (q (q (w 0x38de2588d5a9b6b 0x38fe29f84b11991 0x20f4272868b13e9 0x36d41dd855100da) (w 0x2532729c3e5112a 0x253635c88bf064e 0x37843a6821703f1 0x195434086c70376)) (q (w 0x1c1c496804b0ca6 0x320c61187a917e2 0x96c42e861b064e 0x36d42a881c90b82) (w 0x183445586a70bc6 0x3956636806d107a 0x22fc72dc5671141 0x36d272ecdb51caa))) (q (q (w 0xc9c6414e5b9cb6 0x20f472d8e5f917e 0x6ac6da855100da 0x1af431386290bb2) (w 0x109472983e71cba 0x16cc72a88be9ca7 0x1fac31382010bb6 0x397a72ac6290416)) (q (w 0x39540d581df1b0a 0x1b441e86290c4e 0x77e6da855118da 0x221c08f80f31c95) (w 0x15446ba89bf01f6 0x6ac0ee88950776 0x394c6da83d907ba 0x17620eecc6d03be)))))) (q (q (q (q (q (w 0xf6444a81dd129a 0x77c1dd8e5303c2 0x18a43138db50aa2 0x38820eec06d107a) (w 0x31744a241df85e6 0x1b1c219821b18c2 0x19d460b86850d02 0x17b432688df15c2)) (q (w 0x22cc12d885d0c36 0x1b441e832703ba 0x253612d87a903c3 0x22ea4dfc06d107a) (w 0x3d417e88870af2 0x189431582b701b6 0xc9441e457985ca 0x15e41a64ae180da))) (q (q (w 0x96c49486a715c2 0x22fc35d88950d2a 0x2b86036883d137e 0x1b4636c8551079) (w 0x1aec44a8ae1104a 0x26a24dfc9bf117e 0x189417a85b902fa 0x1b441e86ab0c52)) (q (w 0x1b417a883c95c3 0x388624186769b6b 0x1c6a725c2a3099d 0x394e313862b0ace) (w 0x2284729832d117d 0x96c6da834d063a 0x36d6036883d137e 0x3956036832d1079)))) (q (q (q (w 0xd54341814d09cd 0x154445d82f7145e 0x22fc389871b0e3a 0x189c315831d1caa) (w 0x353c036883d04b6 0x2284036883d04b6 0x2b844558db5112a 0x3fc39d414d937e)) (q (w 0x11746db8df7082e 0x1a0c3618029086e 0x32ec37486770ce6 0x22ec317846b145e) (w 0x1c6c2a8856f0e3a 0x1094313862b0e26 0x96c42e861b0852 0x179c2c88895137e))) (q (q (w 0x35540ee88b30d4e 0x3fe036883d04b6 0x96c07f87a9117d 0x20f207fc06d107a) (w 0x138c1644ae195ca 0x24a4353857895cb 0x27d22bcc06d107a 0x3fc2bc8d4f851a)) (q (w 0x24a4036883d112a 0x169207fc14d104a 0x22820a6c2170436 0x81c45f83411ca6) (w 0xd340f0806d0416 0x1b441e825b064a 0x1eda07fc0ff137e 0x1aec6b841e18112))))) (q (q (q (q (w 0x7ba2bcc6270c56 0x2642313c0830332 0x1d2494c1b31796 0x42453240758e7e) (w 0x3fc143473f8796 0x3fe103820100da 0x63c4dfc7470ea9 0x1b0c29486de94cb)) (q (w 0x1ddc3b0875117c6 0xa42178c61091a 0x186c2d285a30cee 0x22cc2c8825b10ba) (w 0x1844455862f03ba 0x1a9405285e307da 0x3d464c461b9176 0x322c20f83b50eba))) (q (q (w 0x18942de81630bbe 0x396409147618c52 0x209417b835502ae 0x78c30d86130ec2) (w 0xa2c14388bb03ce 0x96c10382010e3a 0x3fc0ee806d107a 0xbdc58140ff9142)) (q (w 0xc9412d8c9683bb 0x1bca0f3c06d107a 0x1894315834d05ca 0x1b441e832504b6) (w 0x3fe0f388bb01fe 0x320a0f3c6950569 0x253445f42878aa2 0x1b6036883d01fe)))) (q (q (q (w 0xc9c4948ae51905 0x1d643c840ff8366 0x18960be82a68c37 0x1b823b0c6511289) (w 0x5f4152485d8d82 0x1d7403b8e489157 0x25360b08dcb1916 0x6cc2e78c35058d)) (q (w 0x1a84377890695cb 0x18c44a24bcb857a 0x122433b4be38c66 0x325e172834c986b) (w 0xfa26aac0770241 0x5f42de4d7180b6 0x37de01d81a49b6b 0x168a729c2e50551))) (q (q (w 0x169a633c5a718ce 0x26ba72ac187072e 0x305a4d7c1b50796 0x32c427243218642) (w 0xa5c3464e5b88b2 0x397e32986749cbb 0x1cca730c49b0b09 0x39963aa8e638362)) (q (w 0x35d2733c2750699 0x141c36f4e698366 0xbbc3704e6b8d86 0x14fc63a4e6d8d8a) (w 0x39be32a875498eb 0x15e264bcc970ded 0x84c4a24e718e3a 0x39d61c7846a9ce7))))))) (q (q (q (q (q (q (w 0x3ec162828d0d45 0x18a431584b11436 0x39d62c88e749cef 0xbec73cc26f0699) (w 0x39f61c4894e9cf7 0x1d3273fc04f0e75 0x10c43384e8183f2 0xfca741c6350dbe)) (q (w 0x6ea742c45b08be 0x29bc46f4e819d02 0x1c8c7184a6f8c9a 0x15745334e319176) (w 0x3a1e718883d14cf 0x58c0448c8b1c91 0x2c7c13a87b71016 0x3a1c44a815b06a6))) (q (q (w 0x38c6718883d064e 0x12944ee4ae195c2 0x1af473b854c9c93 0x345439388b30b0e) (w 0x1b5c37d8429083e 0x20f46868551064e 0x22ce7188ae1112a 0x22cc0ab82fd1611)) (q (w 0xaf2459ce31107a 0x29ac7184ae185ca 0x29fc6ef875c9cef 0x127c5544e878242) (w 0xdcc63b8b35156e 0x3a1c08683430eba 0x22544a68dcb03b6 0x1b5c45981651cee)))) (q (q (q (w 0x107c10582071c62 0x1bec0368429084a 0x3cc67e84dc8ebb 0x1edc13c895a9167) (w 0x237a3dbc15702c6 0x78408d494d8d92 0x2c0c3d480db04f2 0xa3c19382c501f6)) (q (w 0x1edc3ae882505ea 0x9d417a87a883c3 0x209441e81e11016 0x46a0f0c8a10eba) (w 0x4f41a747b780ee 0x1d7458188249017 0xb941a183709553 0x31d444380e71552))) (q (q (w 0x1b410582070e46 0x5943ae88250df6 0x2b3c18d836a9553 0x594036820b0402) (w 0x8063ae8aa91176 0x101424f80811c29 0x36c2c28e110236 0x1fac3718b030a4e)) (q (w 0x5943558425083e 0x76c512830309f6 0x1b041478201112a 0x20940f08aa91176) (w 0x393a0f0c8a10eba 0x1c7463a88870682 0x22ea100c20b040e 0x20f41008207966e))))) (q (q (q (q (w 0x82e0d989fa8403 0x22840f08201117d 0x1a8c38785868403 0x3d415784bd0a9a) (w 0x10a420f862b01d6 0x153457842af8c52 0x10a420f84bf119a 0x1a9447386e2883f)) (q (w 0x107c4438abb0a4e 0xdcc18e86d70fd6 0x594036837505ca 0xabc64c811d15ba) (w 0x1b5c1b98375020e 0x80471981650e42 0x78445f88a100da 0x31b4412420189be))) (q (q (w 0x38e41b942af8402 0x209415781650e42 0x22fc450806d0402 0x39c4103406d83c2) (w 0x22542bc8721107a 0x22840f088bf00da 0x78634085ca80db 0x1cca100c64d147e)) (q (w 0x6e439f42078212 0x8e412085ca855f 0x1096079811e883f 0xd344dc81cb054d) (w 0x1946184429851e 0x15e607d88ee897b 0x2722314c32506ad 0x18ae0c2838f0cf6)))) (q (q (q (w 0x268233dc391099d 0x2452387c1850b22 0x1a84281475d871e 0x209607487328fd7) (w 0x20f63a981810ead 0xf3c024804f03ad 0x119422d8674910f 0x228601481d8912b)) (q (w 0x22ee1a9813b0699 0x168a45fc71d16a9 0x131a466c4c70fb6 0x1a3248ac39517ea) (w 0x187c70149a18a16 0x2aa60d98b631b4a 0x2d5a567c04f03a9 0x1b825abc3110e46))) (q (q (w 0x96c1b84b638d8a 0x1b2e365868c97eb 0x6cc7268daf03a9 0x1ce46f587491863) (w 0x7546d781d698db 0x8c1f88c9e98eb 0x165435c88fa87e3 0xf2c2a98807101e)) (q (w 0x1ff464f87630086 0xeec40288090ff2 0x9e433b48fb88be 0x61417a82a499fb) (w 0x3c00c87cc9c63 0x118466b4e339b22 0x39c614a87569c9f 0x34aa73bc07d0f2d)))))) (q (q (q (q (q (w 0xbac5b14d2b8c9a 0x327c01481d49d0f 0x3a261f883c30366 0x3a2e1c883bd1c05) (w 0x3a36188872306e9 0x2512747c27516cd 0x2282748c3c9035e 0x250c1b740238046)) (q (w 0x14c470148a18dea 0x30124a1c0e50a56 0x940ec4c05803e 0x18843464e93803e) (w 0x16542d94e958c46 0x116423086709d2f 0x97e12f87549d33 0xa9274dc1651d19))) (q (q (w 0x2e7a74ec17f05e6 0x19543834b9f8d92 0x2be05780749d3f 0x2372571c38f15c5) (w 0x3a860c2828f02fe 0x74a751c0db0239 0xca41a64ea58426 0xf0c3a9816c9d4f)) (q (w 0x1d4c3654ea9877a 0x1a32365c3bd1d52 0x3a3c41d4ea982da 0x9b413087549d57) (w 0x97e135825e9d5b 0x97c119807503a9 0x3abe06a87330eaa 0x3ac636282f10dcd)))) (q (q (q (w 0x74a759c0af03ad 0x2d4e06a8b531d5e 0x3aca134c2691701 0x5b44d04b8181aa) (w 0x132c0c284371d16 0xa3c74a893b0992 0x26861e186a9094a 0x3ace0e981ad0ea9)) (q (w 0x327a75ac23b0485 0x3ade26484cb086e 0x3ae607481831275 0x229440e890b1145) (w 0x2fce5f988229d77 0x336c16182d30289 0x1d4053825f052a 0x10ec6f58c6d0366))) (q (q (w 0x1ccc2628c9f0826 0x1a1436f40a781aa 0x20fa12fc2c3028b 0x1b440887c717d2) (w 0x104e52882bc85a7 0x2fa61c583c51d15 0x105c27481051b1d 0x384252838b17d2)) (q (w 0x3afe2ad85551d7b 0x2b3a760c6cf1735 0x2b3e08284e90092 0x1d8c21784390ced) (w 0x155407488951d7e 0x16f401b8d729d87 0x35ce39188a4806f 0x3b1638f871d1069))))) (q (q (q (q (w 0x35ce7628d731081 0xa92763c06503ad 0x31a764c17f05fe 0x173c0b640c78202) (w 0x105c0d6868d08ca 0x3a840b5877b1342 0x1c39c8eb70e76 0x3ae41768139018e)) (q (w 0xaa465f8d9f1d2a 0x13242658437051e 0x24ec0bf84a50d52 0x1e06a8c9301ce) (w 0x1c0c280e71275 0xf1403483f6800f 0x1294520800682db 0x1dee0d985ce800f))) (q (q (w 0x3aa2092c125018d 0x76237ec6fd0c9a 0x1d943a449a18432 0x12c1fc8c750736) (w 0x117c22d84e9008a 0x12c27440458002 0x1d241e2806918ea 0x402287530ec6)) (q (w 0x13a41e58886808b 0x2b3c0b681051b5e 0x1da406f80e51286 0x12943a987510e92) (w 0x380a082c531098a 0x5b62aa855b008a 0x33a21cdc0df1285 0x13a40d982971d16)))) (q (q (q (w 0x41c2ad89fb13ea 0x4fc1a94daf894a 0x492745c7a9027f 0x36ba754c16d052e) (w 0x32fc4fd81b11d1e 0x1aa426484cb086e 0x3a241e74eb7894a 0x3aa43b480030722)) (q (w 0x3adc5f980450ea2 0x41c2ae855b09d2 0x132c21b8527197e 0xe25286a90992) (w 0x269c35c865d1971 0x2dae0808b6a808b 0x24243e380451071 0xa022c06d1216))) (q (q (w 0x9d445d400381aa 0x9c5f48dea9d13 0x3a261928e889bd7 0x205c2c5848f1c65) (w 0x150429c80df17d2 0x38ce03688231a5e 0x38cc082c105098d 0x2074411881112be)) (q (w 0x38ce6b980d5094a 0x29c0a88153015d 0x10bc21d82c918da 0x5b45f481b30796) (w 0x242c41a80df008a 0x13a47448e3301aa 0x156c2aa84a5020e 0x9c35485510aba)))))))))) (q (q (q (q (q (w 0x59455040af8006 0x35cc3f988a51082 0x2dac19786ca8797 0x15740b687630186) (w 0x41c27485550ab6 0x293c1b746cb804e 0x39323b1c06d02ca 0x1943d3883904ee)) (q (w 0x101c20481630c16 0x2e54417848f0b16 0x30ec3b14ea9906e 0x35cc29c8ea90622) (w 0x1a545ce4ea98796 0x1dd418888d1056e 0x1b444d87dd106a 0x15041c58ea89d6f))) (q (q (w 0xeec06a80af0d96 0x13a471983cb1d6e 0x3a2435484a5020e 0x36c2ae855b0aaa) (w 0x2be1c485510006 0x1fa441d83110ec5 0x3aa405781049d53 0x35cc71983cb1d6e)) (q (w 0x154406a86a91d12 0x156c2ae800301b6 0x129408384e90aaa 0x31b404c80ac815f) (w 0x1943dc8aeb017e 0x3264091849b0f2e 0x10ec43c8c770b16 0x9c365842f0716)))) (q (q (q (w 0x156c06d85510d52 0x22e4252810709d2 0x137c53e872102ca 0x3a2441f8105104e) (w 0x155405788b91146 0x35425286a90ab6 0x12463a40998006 0x13a2057c1b1015b)) (q (w 0x1cc408481b1015a 0x190c0d240ad8e8a 0x1b2e13a8676820b 0x20a2405c1431015) (w 0x1b446843cb8796 0x836036820c91a3 0x2542416c06d1059 0x1b44d1495180da))) (q (q (w 0x27ae03689ea9347 0x256240ac06d1029 0x1b4579495980da 0x269e03689a694fb) (w 0x3a51ac06d1469 0x1b4104400f80da 0x28ee0368a3a8413 0x2d624aac06d12a9)) (q (w 0x1b400a4aeb80da 0x660368018802b 0x30ca51cc06d1471 0x1b45274af380da) (w 0x2d660368c1a949f 0x3652495c06d1255 0x1b449b4c1b80da 0x30ce0368d90926f))))) (q (q (q (q (w 0x383a636c06d1bdd 0x1b470b4c7580da 0x1b603689de9b23 0x221c14a87471d59) (w 0x2fa43b48d9f015e 0x9c25280ad1bd6 0x2be10c8192815b 0x27aa4efc533098d)) (q (w 0x5943b183730496 0x37ae38b8d958e42 0xa344db4def8e42 0x208c74a86e7136f) (w 0x2b2707c61d0c46 0x15542ad80d501be 0x264707810709d2 0x1c06d84c51926))) (q (q (w 0x2ec2056c4a50d52 0x14cc04c4bb18d8a 0x129405684c7000e 0x37aa056cc930d52) (w 0x29c5c04deb949e 0x10bc21d815102a6 0x5b41648a9d09d2 0x301464984a5020e)) (q (w 0x369439f800701aa 0x129429984c70366 0x383a053c0ad0d52 0x1aa425280a70a66) (w 0x324c04c80db000e 0x29e54b8099800e 0xa056c00f0f99 0x2640038c93014e)))) (w 0x26619187568007 0x18bc5a48a5f0dd1 0x54633683fa814f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,468429342667087913),(3,468422195707027497),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(17,468412297619251205),(22,62871669684270893737582734),(26,66800826099900788803485832),(27,71335072983970160288530573),(34,631425892895669318738854592576),(44,6494006103054195196039),(54,1040433780048076967),(58,21763099804354644795244548),(60,8560226109437932347527),(76,14905446628856175214636),(83,54709354136821520258605148),(86,65894058146388948185825332),(87,10773389486384832880644),(99,3210102791484442050579),(103,11208491143),(106,67),(107,71637304411861567680061588),(108,1044962122512498852),(119,959382182505652371),(127,4685941425714160476201),(130,76473302878739515617616004),(146,391858250913579027),(149,1031441426750709908),(150,12684845202),(153,10133946418),(159,418870503634608176),(162,563013732344234035),(166,4280113054993776877613),(168,4095645598861505208328),(181,144296340689158281091032394228289358675972),(183,218259904036963),(184,9445872500153832145056),(185,4501528025424082935858),(199,10773132750418941878276),(200,10773348923201055662084),(201,10773348927599370608644),(208,8707908163811694452869),(210,810742502202318980),(211,1026915284316102788),(212,1026919682631049348),(221,10847144907794660253702),(226,95668787273862),(227,126455515504774),(237,14966317181),(238,68723839246356),(239,454899300049502253),(240,554003234286264358),(243,135802303979684),(252,1769972931565568044),(256,572014334193680422),(259,14647106643978392584196),(260,633901773084789917900367741088),(261,56630687834153),(262,102266259734690),(272,7896161325634871795858),(283,468430989384081446),(285,3355828239),(287,990909029768831124),(303,4612208495363965304870),(305,4362461201),(308,35737148137504),(323,122604069830694),(329,5838905382),(335,102266662445202),(338,32988905898004),(342,756686656652083240),(343,57181517570055),(351,4501528025423478775831),(357,69822344118294),(361,475422778704764485921533329460),(365,75867068865325044331724948),(367,9335178524913699397813),(368,4362338321),(400,69826370871355),(427,56629010014249),(430,50583374045237),(443,80273342496835),(447,216060880781411),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(454,10597091255186772397815503801025967503148503646252),(460,11953868503918762827780),(461,32039965697034236815646726),(462,11953940565911115702276),(473,1026937276964864197),(474,954875284611965060),(475,1026932878649892996),(476,1026937276964839556),(485,9372085481522493653044),(486,12027664488512367419431),(487,12027736546106405347334),(488,12027736550504854511622),(496,122060220784775),(499,963883583378350214),(500,1035941177416278150),(501,1035945575865442438),(504,247610980067397176060280905734),(521,7121258459652959666300),(523,15053020595190753755202),(525,923326993851793540),(527,468430992672546863),(528,932334193106534532),(530,117108055801989),(531,986377388634980484),(532,4279937393165282484265),(533,119860593524899),(564,69824827482185),(565,68726255534148),(599,106112805380232),(606,887284450118410310),(609,36876517584270787801923605),(614,414377900465750036),(615,50583239688212),(637,122060220711062),(640,1013428127551529110),(646,8523358256),(656,10000244789),(657,4362510358),(676,138553499295956),(679,7859218307238809895077),(699,9335178524913900683425),(700,10133946421),(713,224307217989731),(715,15436906723),(724,1008923427472842921),(729,631419243840446821342454792354),(749,1071984270166769830),(751,125906229469331),(781,1652879341253935148),(786,743157714217508914),(787,1044934630695026821),(788,56629211340841),(789,3726625148993387438100),(797,4612154448320548937801),(799,13429788191944442740780),(803,130307430383788),(804,138554371571884),(812,13503584176538181550126),(817,139654017630414),(818,131407076245678),(819,139654017433774),(829,414377899861377029),(830,468429892154400841),(869,486445939729899561),(874,1148555906575147156),(894,1000293939417504606236000796722),(903,287234129485814705071826739238),(907,1153061708313116862),(908,963869838073323654),(918,1751936540138848260),(919,1148555905367113890),(920,1769950938648330244),(921,1787965337157812228),(922,563017029805318204),(923,1751958533056086060),(924,1823994134176776196),(925,1842008532686258180),(926,4280131071041755308100),(930,3219749),(931,3252517),(933,3350821),(935,252559716987521837668862312452),(936,14499618272979467206722),(937,14942340130748496445506),(938,1783483730447679532),(939,1819512527466643500),(940,1842030525603495980),(942,35062686146501874832449572),(944,2251609940426824538008949281472556),(945,633902377437019264621860896916),(946,3318085),(947,25390246441303524251942918),(949,3252551),(951,76171071275208273185276037),(952,14610298737421724516418),(953,125359158239381),(954,1148557008569901229),(956,3318097),(957,495453140528185385),(958,1139534415213011092),(959,15053110685878018850874),(960,80273342496875),(961,756685010740740136),(962,1026900988382969956),(964,307042076661112988414421516332),(967,900800198816596040),(969,954843394345042004),(970,864771401797632064),(971,1134987379439861884),(972,1143994578694602878),(973,963850593599782998),(974,1035908187637710950),(975,99515802632276),(976,40136738152465),(980,69823350931504),(981,12081062043),(987,720658413684662407),(990,92919471177861),(992,60480052568102),(994,1153060607123661005),(996,123155101302916),(998,810728206269186100),(999,74357498236005667703169159),(1001,9408979019154983493822),(1003,10738630679),(1005,15053034108739421585474),(1007,8560320698774741164228),(1009,1153060607592603709),(1011,1044945627622998087),(1013,9076798001593164652694),(1014,69825901404201),(1016,69825901404230),(1021,37782953658532082641051652),(1029,51131653275669),(1034,77078356084364336608592032),(1042,119989023840511190087385094),(1045,3984965149812410720297),(1046,539804728798110070748749037703),(1054,17614319690372888063741565640026431525),(1058,130307430424748),(1060,3984965149811403989012),(1062,567044849533374728412464906300),(1064,567040920524285335530618921010),(1065,936859236700815493),(1066,5839003701),(1068,959377233696587923),(1070,572025879938302012),(1071,3837377668281373466665),(1072,76472860084835697019748486),(1074,19275956037725488262696618093675855876),(1076,19275956037725488262696618095085256710),(1083,118211795378312),(1091,807168341448865030987638505513),(1098,57180980633648),(1104,633901772789642016568768454750),(1109,90713736257556),(1113,120960574554245),(1117,35738289045525),(1119,9408979023552627589310),(1121,4362567712),(1122,532540),(1123,463922444504809545),(1124,69827377741886),(1125,8523849822),(1126,555360098730531145942281680220536676319298),(1127,4612208495363965493316),(1128,1148524020670759074),(1129,69825297276990),(1130,9408852908468268966048),(1131,1148536116574019782),(1132,468430990793293846),(1133,463922444504735766),(1134,172881056695185275556332245608118544809988),(1135,69827176489022),(1136,8412530547011919970441),(1137,1153061708313116883),(1138,12483518613),(1139,8254898198),(1140,8523595798),(1141,51682885394454),(1142,9445872501804441968788),(1143,4161183766),(1144,5838979125),(1145,1153061709319864540),(1146,50583374045204),(1147,1148539965200285846),(1148,572025879938170940),(1149,228686367847862295781790603843300936007684),(1150,5839167558),(1151,959382182841196677),(1152,1153060609405583580),(1153,495453140528439366),(1154,1148557007965921468),(1155,120960574963893),(1156,1148557008301686972),(1157,1148557007965921461),(1158,9408852909568585900192),(1159,9408979012007419617453),(1160,60480052396080),(1161,64987179143083960426365063),(1162,35062686146509021792321613),(1163,8707894651363880632489),(1164,74357498236005668642955430),(1165,1040449725517078678),(1166,69827377872990),(1167,9445881521099197178046),(1168,7933005284632488460420),(1169,1013427028241260745),(1170,9408852908469007302810),(1171,1153061709319864508),(1172,4685941425713019625513),(1173,1031448024156020871),(1174,69827176415297),(1175,9408852905719019782279),(1176,125359358812263),(1177,68725651431484),(1178,135802303979668),(1179,869296994543542434),(1180,7822288786995836600404),(1181,3557064724),(1182,900801844728102964),(1183,463926292795433001),(1184,1143996227424780340),(1185,262471398990104467993778077702),(1186,262470492037476332793191841836),(1187,117110606307475),(1188,1153061706366836926),(1189,120960709206197),(1190,69825901084731),(1191,47834460618772),(1192,77078355922228152618000549),(1193,35737685065760),(1194,77380587498732848208527522),(1195,1044947826982305928),(1196,105015844151461),(1197,69823350833184),(1198,67402300438974589299048468),(1199,98966851551284),(1200,116559037759552),(1201,117658549403712),(1202,1108003719122149526),(1203,4280113056093489889316),(1204,12953346209),(1205,127554691555464),(1206,1153060607593250925),(1207,1139534415481462938),(1208,522464290582978580),(1209,1153045210403151953),(1210,1148557008301629628),(1211,69825901346878),(1212,981897982155816976),(1213,1153045214564843713),(1214,9408979013657022865618),(1215,8560158544446727987336),(1216,69825297309718),(1217,1153045214430617760),(1218,563017031415988277),(1219,68726255484988),(1220,9076816019291618558130),(1221,88515048603696),(1222,51682885648403),(1223,125908377288837),(1224,69823350849574),(1225,869298093920936096),(1226,35738154696721),(1227,8560320698775009566884),(1228,522463190534496276),(1229,743151116342337574),(1230,9445881522749001547998),(1231,262468981064678267941168398340),(1232,4021858608821228085256),(1233,9298203974172413624516),(1234,9298226493818341236872),(1235,1139514621721690274),(1236,63775701377060),(1237,563005482785480745),(1238,37783211994028203464687652),(1239,463926292795170823),(1240,9335097462319832735940),(1241,9335097462319832735908),(1242,9335160511064610136211),(1243,99515734925363),(1244,4161183782),(1245,3984965149814021595204),(1246,454899300049428518),(1247,1319612968828518444),(1248,572025879938302044),(1249,69823350874150),(1250,9335160511064878760114),(1251,522468140014780469),(1252,3726683695789549985833),(1253,8412616123095850721344),(1254,35738288988192),(1255,887272904441110610),(1256,563017031415767085),(1257,97311141625888),(1258,38388007008285834059677745),(1259,4280099539246220197961),(1260,4280059002999135305748),(1261,8412616116498780954676),(1262,4612235521359306440781),(1263,563013730800648260),(1264,58337607564899076342235246),(1265,554006529867948052),(1266,495453140528119846),(1267,4612208495363965493268),(1268,4538421519069932724292),(1269,869298644079460514),(1270,563000536661000252),(1271,6308945990),(1272,454910296977907782),(1273,99517749108884),(1274,5839003698),(1275,9335097462319832473764),(1276,69825297104947),(1277,5839003686),(1278,9445881522749001547966),(1279,3557081110),(1280,117112081981461),(1281,8560320698775009263749),(1282,47833453846550),(1283,68727664844892),(1284,1108003719927218271),(1285,563013731270230067),(1286,563013730800468021),(1287,1031445275242299525),(1288,522464290046124082),(1289,68725181423666),(1290,4362510374),(1291,9371666646757148000272),(1292,671100122327326802),(1293,1108007568553975958),(1294,563017031415668781),(1295,110512261300372),(1296,1044961022799618212),(1297,120960573808661),(1298,10134478898),(1299,118211795779732),(1300,88515048620092),(1301,69827176357953),(1302,4280131071041755045924),(1303,68727664844860),(1304,68725315903541),(1305,4058752127208035762198),(1306,77378373754332164943773841),(1307,633901773896626827518304231602),(1308,1148541615004549255),(1309,77380661164111952100982929),(1310,1153060604975915181),(1311,69827176489054),(1312,68725181661237),(1313,32039412254173030471008283),(1314,170160459477453228790756673432216603361286),(1315,77380070868302693309612176),(1316,9076811512392852299974),(1317,1108009218089869510),(1318,3837377677628094578708),(1319,631417429234200762587020525716),(1320,869298644079460476),(1321,454910297112084500),(1322,68916151280401209981665300),(1323,495453140528439334),(1324,572025879938113596),(1325,69827377668156),(1326,563017030879117397),(1328,633901470742785174533928779980),(1329,139654017376430),(1330,262460819671553603842240454660),(1331,8523538497),(1332,99517749002373),(1333,8523849815),(1334,77379554490089513994952849),(1335,572014334193483838),(1336,9445746396615486808224),(1337,9445872500153832251552),(1338,69827377668149),(1339,9445872513899875238061),(1340,9076870067985173766183),(1341,4612208493165546078244),(1342,1139516821281816738),(1343,10738647173),(1344,117111142907997),(1345,468414497984487432),(1346,9445872513899271258316),(1347,9445602264932722991264),(1348,633901771608996313068376571972),(1349,9445872500154369015956),(1350,463926292795432998),(1351,69827377725500),(1352,936859236700323909),(1353,69827377684542),(1354,103366240837765),(1355,68725315903508),(1356,126457260343401),(1357,105014636109975),(1358,463918595878494230),(1359,9076843046387410083975),(1360,77380587377131808972079252),(1361,68725181661204),(1362,117112082825397),(1363,69827377815646),(1364,17115859191956264768328787596886982660),(1365,69824827531286),(1366,77380661335254237378371750),(1367,124807187701924),(1368,77077581330140232613699719),(1369,124806717800596),(1370,8781690634858913120422),(1371,118211795779765),(1372,77380661420849018577494191),(1373,8117526758669507674244),(1374,130303671771268),(1375,9408911461862038347942),(1376,1013430327111630998),(1377,1148541614467629206),(1378,8781690636508180562086),(1379,3837283095438514528273),(1380,1153027620096704575),(1381,1153027618216861757),(1382,59378527240209),(1383,3837314625581896466439),(1384,1143993478645424169),(1385,1135012671898640556),(1386,1031423832416747653),(1387,1139534415078654100),(1388,8560329696077853819015),(1389,1148541614467727510),(1390,14362534021),(1391,571992890830880800),(1392,99516809379901),(1393,633901768398830479986183807017),(1394,609131486839339345667049275433),(1395,9445872497403912102053),(1396,563007134804648013),(1397,869296994543485073),(1398,954842291477291049),(1399,1139534415078768788),(1400,1153045214430232671),(1401,68916815457832183499653268),(1402,609136323133309965396133789758),(1403,959382179284066437),(1404,77380587633865579531305157),(1405,62871559093858647918919702),(1406,1135033556780195901),(1407,77380587570812985120686244),(1408,8523538485),(1409,4026966036),(1410,99516809379987),(1411,1031423831812767891),(1412,69823350931488),(1413,959359089606967336),(1414,8523358261),(1415,15302557813),(1416,157908300264026684373581145366796356141092),(1417,8486403092793753395252),(1418,77380661434359819607212218),(1419,119989355976491107170304004),(1420,14942340133497879494722),(1421,1035926878865449012),(1422,9371972920119111884869),(1423,35738288914449),(1424,959366238378991749),(1425,125356406022196),(1426,139653278580841),(1427,15302459497),(1428,138553766936681),(1429,125358553505876),(1430,16913301621),(1431,77380661434351023514378446),(1432,15302295669),(1433,633901773896644841369205645522),(1434,1157533419083047045),(1435,1024065),(1436,532533),(1437,454896551270432809),(1438,990909030103941189),(1439,12012994582),(1440,959377233696596128),(1441,103908211294240),(1442,7047444454062500708488),(1443,103366241173637),(1444,4612172464368527310884),(1445,6087948019062310453316),(1446,56826191711672146827321412),(1447,130307430523045),(1448,9445872512250003554485),(1449,144297005627689582487645614026992335765508),(1450,9445881522749001416894),(1451,76472970819353782246613160),(1452,65894390187793823386845316),(1453,869298093987987519),(1454,8523235350),(1455,77379812613877415105822880),(1456,1130538760830238870),(1457,563013732343971899),(1458,35738154770464),(1459,7181500464),(1460,522468140417458196),(1461,5838979091),(1462,70126110207823587592184006),(1463,9445881522747390746814),(1464,127008023060627),(1465,130307430523052),(1466,38387674840778525125361684),(1467,5570543638),(1468,1153060607593251003),(1469,1026918033095172228),(1470,108313439215748),(1471,4362469408),(1472,1159747652645032722915952963726920701702094852),(1473,586852494772573226141796941972),(1474,122604070322238),(1475,468430992672604201),(1476,468430992873930793),(1477,7674777890300112208007),(1478,69823350775825),(1479,9445872513899875115196),(1480,1148536116574019785),(1481,1139527817807634633),(1482,981897982156210240),(1483,8254898214),(1484,27490542338055),(1485,1144034165945630846),(1486,9408979023552426025150),(1487,8523595835),(1488,7181500496),(1489,57179973738535),(1490,572016533284118608),(1491,486445941139210276),(1492,120960574963781),(1493,138546250604604),(1494,990909030103220277),(1495,68727262240860),(1496,563013731673063483),(1497,3154427926),(1498,35737282281494),(1499,68727262117947),(1500,9408965508355497582782),(1501,468430992672415785),(1502,69827176046639),(1503,563007134804615245),(1504,1148557009039663292),(1505,628942456107956360326431809618),(1506,8523227183),(1507,1040453574143418569),(1508,522476387627212836),(1509,77682818922107459954049172),(1510,9445881507354093740192),(1511,27491079413798),(1512,631425591586592153365460287678),(1513,1026937826452086931),(1514,37783211994028203464949828),(1515,70126110207819738898407560),(1516,468430992672219143),(1517,3837386693622905561120),(1518,4280131071041889673252),(1519,3837386691975651647561),(1520,6644285462),(1521,269902968825080357342314709038),(1522,12818202662),(1523,4280131071041889673284),(1524,2150158273491421285300415744196626),(1525,4280113054993441464356),(1526,8523702366),(1527,69826371149918),(1528,69825297129531),(1529,8117134914162153488436),(1530,9445602264933595349041),(1531,9076870067985376272585),(1532,1153060609606778989),(1533,4612235521360849674285),(1534,572025876515348512),(1535,4612172464368527114300),(1536,108312969494662),(1537,36876517584275186922176533),(1538,468396903785209861),(1539,1026940575633997924),(1540,55528894308372),(1541,1040449725718405270),(1542,743151116342337544),(1543,118210788769887),(1544,118210788319255),(1545,118207567093831),(1546,522476387627212868),(1547,69826370846779),(1548,9298167939327208341652),(1549,77380587633858430155210914),(1550,14905446628855839596585),(1551,981902380337037398),(1552,522468140417458244),(1553,69825297129494),(1554,468430988847120392),(1555,4161232918),(1556,56631627472937),(1557,8560329699926614810760),(1558,8412674679794329354372),(1559,463926291520200745),(1560,722988418814451728636589441028),(1561,1013429776953188487),(1562,486445939528638512),(1563,906210193905181372407999758382),(1564,7342691439533838475398),(1565,12617949347),(1566,138000857333908),(1567,9076798001593969074199),(1568,6678284360167790911561),(1569,7859209291242790887558),(1570,968391031363379333),(1571,70126110207819738898301060),(1572,74357498236005667501834374),(1573,1044949476249747589),(1574,671105071740002354),(1575,68916630976875698041798824),(1576,131407076245695),(1577,56631627259945),(1578,999917328064299046),(1579,8523395679379461947524),(1580,66801010733996155004666020),(1581,1067478469435760772),(1582,56629211316271),(1583,56628204453895),(1584,468430992672694351),(1585,69823350849558),(1586,140202431144134),(1587,5922750837791199965689772211765252),(1588,4612235521360849805365),(1589,1076486768202145926),(1590,1013429776952729733),(1591,553999385324347465),(1592,9445746397715132653728),(1593,122607224676495),(1594,71939646596761015184359593),(1595,110513066606725),(1596,76472859994752709356159124),(1597,4612154448318535573557),(1598,4612154448319676489788),(1599,3837377677628094857224),(1600,609136020865038158979241525385),(1601,69825297104934),(1602,8744279165676485886020),(1603,125355600715816),(1604,9408979023553499766974),(1605,99516540919941),(1606,7785431311700773118084),(1607,6198763614035793461288),(1608,9297915687712309362728),(1609,6308946005),(1610,14610321265866765189166),(1611,76473782525632612777050160),(1612,10738630791),(1613,4280099517803394138117),(1614,8560320682280187363476),(1615,247610980104290664207699984388),(1616,8412674663849934520452),(1617,8412530547011919970436),(1618,81919790997589),(1619,69826236964912),(1620,21103644601263457986108502108830941228),(1621,56826191711672146827321417),(1622,454914145604223049),(1623,1108003720128938134),(1624,69825297277007),(1625,1031445275377049801),(1626,77077138437119287250354216),(1627,1031445275242807497),(1628,9408979023553500029150),(1629,522476937315917860),(1630,69827377872958),(1631,522469789684899860),(1632,56628204609558),(1633,69823350874134),(1634,495453138514878481),(1635,10133970997),(1636,120960574963845),(1637,887312492832915590),(1638,138554371571901),(1639,110512261218452),(1640,549502932790951989),(1641,1108007568822427783),(1642,125908377215123),(1643,495453138984640553),(1644,4612208471721847963684),(1645,4094124070),(1646,12684107808),(1647,8560329696078257004680),(1648,9408884439714182586569),(1649,55529833930793),(1650,1031427680908943508),(1651,8389140533),(1652,2150187984958800258232302042628102),(1653,9445881514501254799550),(1654,7933032307332180639879),(1655,522453294460059668),(1656,46733606690866),(1657,5704785973),(1658,1040449725517054102),(1659,8449545644995674964101),(1660,4058752127208774099017),(1661,70126147096801536703266948),(1662,486445939729899537),(1663,572008835158884401),(1664,9445746397715132317841),(1665,1108003719927685270),(1666,123708011364500),(1667,117112082899092),(1668,1148544913002610895),(1669,292768063391268881),(1670,69827377741889),(1671,1013427027905642644),(1672,1108007568553951367),(1673,130307430326444),(1674,69827377815614),(1675,609136020754357694537387278470),(1676,1153045214429700177),(1677,77380661420849021262217422),(1678,70428452293635046798360720),(1679,68723503702036),(1680,1157564206750924981),(1681,63776036921364),(1682,1139528917520589001),(1683,8560329692229227577479),(1684,2515291169097210980392989583048770),(1685,8486511172590425137253),(1686,138003609215111),(1687,1139534415682830529),(1688,4362510356),(1689,532497),(1690,1031423832416919700),(1691,81919455436868),(1692,1031445275242733716),(1693,1031445275242733749),(1694,118209647952019),(1695,8560329674634894049415),(1696,10133848102),(1697,4058752127208975425609),(1698,35738154827793),(1699,1144032512986611838),(1700,10805059644),(1701,1108007568822427798),(1702,110511657238663),(1703,12013199425),(1704,35738289086505),(1705,76473782453557429170470960),(1706,87970997739655),(1707,4362567721),(1708,2535571103424878000936832075251758),(1709,1139534415078768836),(1710,1148557009039925468),(1711,1148557009039925461),(1712,117110136520868),(1713,527417167196472924055941169220),(1714,13221675141),(1715,9445872506202152755387),(1716,1144037465621381325),(1717,1013430876397371487),(1718,116560313360519),(1719,110512261300374),(1720,1035941177416278159),(1721,141304223744064),(1722,51682885287958),(1723,981901280825409620),(1724,4280113054993777008708),(1725,17614360195767043513140630773060124676),(1726,139654017433777),(1727,1031427681311695017),(1728,47834460635158),(1729,66498779337645340180627590),(1730,9408911461862038323398),(1731,589329584920792348176835461254),(1732,9408839397120100843670),(1733,314468809833471633322033012780),(1734,71335183677961894102401192),(1735,15089819494550180372486),(1736,477901076598071986981486837893),(1737,51682885484566),(1738,631421661655170046654875451540),(1739,1393962651979177473847603705964290427169423366),(1740,792726454291046533),(1741,1008928926910300366),(1742,4612208486565254938669),(1743,47834259144711),(1744,12027736547755672788998),(1745,82473305309217),(1746,5838782483),(1747,463918596079820822),(1748,8389140542),(1749,103912372183072),(1750,8523358268),(1751,144295509982560145972425443277731963150342),(1752,563007134804705316),(1753,959377234502000809),(1754,1062975421309026341),(1755,631424986976139899957829845014),(1756,8301971678658546483336),(1757,116010624778388),(1758,11207893045),(1759,1031430430090764457),(1760,1548353),(1761,1139534415213011125),(1762,633901773896604307323358773420),(1763,9335097462319832539309),(1764,1031442526463664276),(1765,118209648001171),(1766,69827176489025),(1767,1153061705090981983),(1768,1067469673342738564),(1769,1153045212618539184),(1770,123708011348104),(1771,9408884439712303276198),(1772,122060220457095),(1773,1040471),(1774,959376683940782227),(1775,122060220211335),(1776,157908632631880289472034510006674132418596),(1777,1040455223679312073),(1778,1013427027099844741),(1779,69826371084375),(1780,69826370846742),(1781,5192928275965131749456557758480532),(1782,2576128491667288936085707345477676),(1783,631417430304120931010506670228),(1784,9445872513898734256301),(1785,1144037465621504206),(1786,262463237744553761983627837444),(1787,810742502202318997),(1788,8412679160296561352741),(1789,792726454291169425),(1790,792726454156722215),(1791,19275834343267866352692088810019897350),(1792,123159933731020),(1793,262470492037476332790507159556),(1794,14905446628855973748768),(1795,495453140527947798),(1796,4280099517803394310164),(1797,1044931881915957381),(1798,1153045214430625985),(1800,999917325514866823),(1801,999917328266281095),(1802,549710364806472495737670254724),(1804,2576175536713549185944262510354485),(1805,572024230133956687),(1806,32644723754748930249170997),(1807,105565801316527),(1808,114906213711920),(1809,8560329705974398263431),(1810,1067476821644779680),(1811,130305819279501),(1812,17614096571487847391846150224063021060),(1813,2535563671553401960541325487562818),(1814,120960574890117),(1815,8117526773515532419205),(1816,454899300049428500),(1818,4362584112),(1819,1139534415213011140),(1820,12818505781),(1821,8389042196),(1822,10738622600),(1823,1139534415213011077),(1824,3837377660034230853640),(1825,117111143178419),(1826,117110606307488),(1827,9076870068535266394247),(1828,4612235521359440683085),(1829,3394583752918373408805),(1830,468430989316923400),(1831,3837283098737250934825),(1832,5704745013),(1833,851244104804614164),(1834,35062686146509021791985669),(1835,8523137046),(1836,9999712309),(1837,572008835561693263),(1838,549502932790951955),(1839,572014332650053680),(1840,8302034753246343725201),(1841,14647012054643396198404),(1842,2150098843603384418182525842767876),(1843,35738289143849),(1844,463922444504473622),(1845,563013732344258651),(1846,563013732343963701),(1847,14610393324560650289196),(1848,1819512526996881452),(1849,2150158270771006118243477641109550),(1850,563006585048834121),(1851,9298064316948259307644),(1852,35738289143853),(1853,68723839320109),(1854,108307734503444),(1855,15089756444154457636868),(1856,262474118076930293647676858374),(1857,4612235521360984342605),(1858,468426593351049284),(1859,563013732344012859),(1861,572008284329328688),(1862,9335065917328211706016),(1863,58830851940393),(1864,144296839210555928168030771995941166981159),(1865,468400752277233669),(1867,631419243951127285784712102050),(1868,59380607868999),(1869,1139534413736353968),(1870,292763115857453076),(1871,69825297104943),(1872,21103644531929143125007023640412209156),(1873,10738647061),(1874,3837197511650619736100),(1875,35738154827823),(1877,105560297766953),(1878,1783483730447704105),(1879,144297004998900219733260746104014727331844),(1880,563013732344234043),(1881,980480551485424967894442516516),(1882,4058562946884010631206),(1884,46732801286149),(1885,8265132243051229446196),(1886,17614096576441723353657453712809304085),(1887,2150170652891814139102065022378005),(1888,9372085538152712339582),(1889,144297005566899307684722681585186231418901),(1890,141304359002176),(1891,617050326775963686),(1892,29140078370836)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33a20a9c533175d 0xcbc4a2416d8aaa 0x19b67578eb28877 0x1ccc2cd863d1762) (w 0x1ccc336459b81aa 0xc14373466d81aa 0x3ac42d2866d0d02 0x1dc22cdcacf0b36)) (q (w 0x324c57485a11cd6 0x3942cd80d50e66 0x32b42638aa301be 0xc25286a90a66) (w 0x1aa429986e88cdb 0x2e0411a825e8e7f 0x119c39f813b0282 0x1d540d6866d08b6))) (q (q (w 0x60464980d50e66 0x166c2d0859f1762 0x32b455180df01ca 0xc29984a5098e) (w 0x5146cf41418d52 0x3942cd85a10282 0x2a8c65684c701be 0xc35484a50a66)) (q (w 0x1b9c06d8ae08283 0x2f240be85331546 0x50430e86231046 0xc00386a9094a) (w 0x6cc22f816c8283 0x140808da509d2 0x8220b6c0d5094a 0x1dc212fc3111876)))) (q (q (q (w 0xe5406a855b0aaa 0x166e2aa843a88cf 0x60422f8887046a 0x2b3c4d784e90592) (w 0x1dac39981090362 0x3541cb816d08ce 0x1aa465684c7072a 0x5b66498003094a)) (q (w 0x230211acebb1069 0x16642a88b57121a 0x8d40b280031926 0x1c0a0816d0a4e) (w 0x34bc41344678392 0x8d4649855108ce 0x1c0a0816d0a4e 0x245472a8aa888cf))) (q (q (w 0x12942c88c29135e 0x19b600180d50d52 0x204441f80451081 0x1544003823508ce) (w 0x141c33685270282 0x324c2ae8c9302da 0x1bc424a864688cf 0x1c74366890f0b06)) (q (w 0x4fe09f834c8cdb 0x2e6a373c0190f2d 0x1e72443c495091e 0x24560078019002a) (w 0x14c44a18daf0995 0xc944fd8b6b0362 0x35435484a50ab6 0x324c0b6850708ce))))) (q (q (q (q (w 0x8240b2889e82db 0x22f475587e90e3e 0x1c41180030b32 0x5040b688b90392) (w 0x37ba001cc930aba 0x1e3df8803149e 0x13a20a0c28f1b3d 0x32b443d416d8212)) (q (w 0x203c25280db143e 0x1a104c8f50006 0x129440181651432 0x1e3a003c0030d52) (w 0x1aa40534467995a 0x37aa554c0db14bf 0x228c39081650fde 0x2342554c0db1552))) (q (q (w 0xdcc1ba8acf861e 0x27ac468836e95c3 0x2b86570827b0502 0x1fd2554caa911e9) (w 0xc252880d1482 0x28c6518895e95d3 0x26ec37482a313b5 0x36c50f862f1692)) (q (w 0x28c447a85990d52 0x287c65688789463 0x228c0b284c901b6 0x2ba435484a51462) (w 0x822518c5511552 0x82651888a502ca 0x28c66528a5f107d 0x824518835d1021)))) (q (q (q (w 0x6400a80ac8413 0xdd414088d086bb 0x15440034a3186de 0x19e03383f8800f) (w 0x1c52fc0e70fe9 0x1aa4252880f0992 0x5d415c40078006 0x5946f54aa982f2)) (q (w 0xe244264ae98e42 0x339455982e5098e 0x129444d88a30336 0x36c5548ae90d52) (w 0x39c4af4ae98aa2 0x143c71588fc96af 0x28c440b82e50dc6 0x1f0c40e8721143e))) (q (q (w 0x143e06a86a9104e 0x1ba41728e3906d5 0x3af476187fb04b6 0x3a435484a5098e) (w 0x131a5c0c5550ab6 0x2e0450f88791d7a 0x1aa4252855b0aaa 0x2ba45ab850f01aa)) (q (w 0x143e00380db0412 0x339455982e51099 0x3afc414484d8336 0x59450f887b109a) (w 0x22bc2638389114a 0x129406d850f1182 0x1c06a82090d52 0x39c408400791ea)))))) (q (q (q (q (q (w 0x131c1c4884d0a1f 0x20fc41b80db094a 0x1c35480030fee 0x10fa003c8f50412) (w 0xa6449b40918122 0x30ec15e82b712a2 0xc2c49b42098622 0x3c00c8782887f)) (q (w 0x14e42478c33109b 0x1ff46978a730b16 0x12944018165195a 0x24dc1b949518006) (w 0x28c4189830b11a2 0x287c2334ae98e3e 0x2ba400b800d0026 0x119e06d820916ae))) (q (q (w 0x25fc33285d303d1 0x1c440fd8281032a 0x151c2118b510c8e 0x28c42278165022e) (w 0x242c1048c3b1782 0x174e38f86cd0622 0x2d5e3e1895f15d1 0x13225c0c16515d1)) (q (w 0x1aa4252895108ce 0x119e2a880070e3e 0x132406d8d9514bd 0x200c3ba88d10e2e) (w 0x1aa425287bf100a 0xdb24a8c71f0006 0x30ec3ba893711a2 0x1c7c18885d31b7e)))) (q (q (q (w 0x13240738b568ba7 0x12fc23389510ba6 0x1c2a886a9094a 0x36c07383ca88cf) (w 0x36fc3688dc492a3 0x9ec51e893712aa 0x132252fc3111d1a 0x1aa4252846712a2)) (q (w 0xa6458a4467800e 0xee457d4b578d2a 0x23433685410afa 0x1ae441c8da7105e) (w 0x66c0cc830d162a 0x41c5ab82b9056e 0x20d42a884a5097e 0xada57dc0030fee))) (q (q (w 0x369c41c4c2996ae 0xc3458a81070d72 0x2bec50f882f1852 0x36c00187f70aa2) (w 0x35cc42088f50a1e 0x1ba2003c467000e 0x184464e446785ee 0x143e45688790336)) (q (w 0x1a57dc685054d 0x39fc2744c9d966e 0xc9408389fb16d6 0x156c2aa8ca5882e) (w 0x9c06a80071b3f 0x23d435484a5098e 0x392434289f49b5f 0x36c2878dc58d52))))) (q (q (q (q (w 0x131c1c583950712 0x2032287c6a9094a 0xc6d7850f1b8a 0x362287c8f5000e) (w 0x5437340d98c1a 0xbcc3ab46e7801e 0x21544134daf85ce 0x143e003850f193a)) (q (w 0x13a264ecafb0dc5 0x12946cf4dc5878a 0xe541cb80d5000e 0x37ae35484a5098e) (w 0x2d5e0cd8b570571 0x5b647d816d193d 0x1e8c0b1849b0b15 0x10bc21c867704f2))) (q (q (w 0x3542a887fd02da 0x9bc31f416d8e3a 0x32e432586710cea 0x1ccc40387870d72) (w 0x1b5c1f783c50786 0xe2c00180d511fa 0x203c40180df02da 0x9c2a88003094a)) (q (w 0x2acc37685bc82db 0x1e1e0cd8ce516ae 0x226c38e8dc11851 0xae23c3c3450f0e) (w 0x1e1c457819b1a9e 0xe2406d855102da 0x12946f584c9098e 0x5b628780070d52)))) (q (q (q (w 0x58c287c2e10f49 0x2074003878782ae 0x192c38b48fb82da 0x37160848dc49bd7) (w 0x287c40b838b1b3d 0x35400187f511f6 0x1324263802701b6 0x1294354800702da)) (q (w 0x48a003c00710aa 0x32d43fb416d8112 0x66c30881ee91f7 0xe5c437889b011a) (w 0x6ac07284cb17d2 0x27ec6cf8b6b09d2 0x14cc2988235064a 0x1aa42528803020e))) (q (q (w 0x1c28385270006 0x66c06c4cb581aa 0x383e3908ae09bdf 0x252270bc533000d) (w 0x5f44b34e2b848e 0x23ec6e089089c67 0x1c2938003101a 0x369c336882e91f7)) (q (w 0x11638e804516ae 0x11145ca8e2b03d1 0x1e542c18925037a 0x3c4159811711ca) (w 0x2c54349804501d6 0x2424378830d134e 0x20fc3e386cd0e3a 0xbe4462404582ca))))))) (q (q (q (q (q (q (w 0x2fa467481b7128a 0x13c14a80e50996 0x27d45b58d9f09d2 0x114336c32513f6) (w 0x154435484a50a62 0x156c00385070a4e 0x11606a88fb020e 0x2d5e48587ef1c1d)) (q (w 0x2d5c41f871d0b0d 0x23ec02285310cda 0x156c65a8e17020e 0x154435484a501aa) (w 0x11600385070a4e 0x2072336c0fb1b01 0x143c4af48fb808a 0x132a287c15702c6))) (q (q (w 0x1aa4652839b0722 0x14c42528dc50a0e 0x1c7428785868737 0x154470b882711f6) (w 0x11602280070a4e 0x642287c7430321 0x1dfc3a1868d0b3e 0xbfc063873b0e5a)) (q (w 0x132c01482ed0272 0x39c299893b0552 0x1140a0828f01aa 0x141c00186a9094a) (w 0xb843dd4045800e 0x55c0b281631082 0x297a063c045114a 0x22943f988411ae6)))) (q (q (q (w 0x120c1cb8d288273 0xf3c2c284cb0b8e 0x367c274804f1286 0xc944fd839b16d6) (w 0x12943b8876b020e 0x219c28385510d52 0x1c29388a50a62 0x385c46080c70272)) (q (w 0x156c0228003101e 0x2544729836e800f 0x27d418e88411ae6 0x1c414828f11e2) (w 0x11470b88c1018e 0x11dc38840078d52 0x27f423d856e808b 0x5f42d240c796aa))) (q (q (w 0xe6e36185108273 0x103420486111089 0x1c649459f811a 0x1dfe00a884c800f) (w 0xd4a422ce1d17fd 0x297a426c32304ca 0x41c55548678e46 0x184449b81f291f7)) (q (w 0x16aa4a1c19b1b7e 0x23ec00349518c5a 0x297e61d8866800f 0x2aae0de807b03d1) (w 0x1c0a5abc3911c51 0x8641534be98caa 0x32965de834c9927 0xfca65ac6550ce5))))) (q (q (q (q (w 0x157438044318862 0x33a6003861f0c46 0x22c41c78def1151 0x2024310861f19f2) (w 0x34a61c48003000e 0x367e00386a902a5 0x132c45480db1a69 0x4e464f4d35982a)) (q (w 0x4e606d80270572 0x1c74487859f0de1 0x4e447a8527113e 0x34d41c48d2910ea) (w 0x18746cf88b90d9a 0xc404885b082a 0xa3467488bd1046 0x1884311868d052e))) (q (q (w 0x1aa427483bb000e 0x27ea09cc107094a 0x4e408484e9009e 0x28641044139894a) (w 0x54c5f988b90a4e 0x1aa425281391076 0x22f441180031012 0x3342001c00719d2)) (q (w 0x188435484a50c46 0x1762001c0070006 0x1dbc2df400794c6 0x12541d184088273) (w 0x65e0cb89f682a7 0x34fa20ac9f70419 0x594433459f8c1e 0x183c1ee8bd68c43)))) (q (q (q (w 0x35fc55784148edf 0x7bc0f98245134e 0x66c0468611082b 0x20c03d879690b7) (w 0xc341888b1490cf 0xc3615c8695057a 0x107422285730b05 0x23d654286f10832)) (q (w 0x10560cd896b0829 0x3742487cbbd1969 0x27de2dd85b9007a 0x8322cfc07f0b3d) (w 0xadc15e8299032a 0x2f5e0db85ca94c7 0x18d46ac4bf38ca2 0x33a60b187a4993f))) (q (q (w 0x3592694c2790f49 0x1ae465c4d3595ba 0x144c2a34d3f8cb6 0x27da6bfc44f1ab3) (w 0x526cfcce5155e 0x15041ae4da787ae 0xcac6524dc58a72 0x32d61328cb4994b)) (q (w 0xf9a6e8c3c30fe1 0xea42df4e178cb6 0x71a70ec611033a 0x194c4a24e29848a) (w 0x14bc29489449c57 0x2d6e1728b5a8a53 0x3926142860d03e5 0x2ac2729c1b91be9)))))) (q (q (q (q (q (w 0x26fc0c84ab18c22 0x3a263a287409cff 0x26274ac48307e5 0xcb44bb4099863e) (w 0x3aae03983fa9d53 0x2552750c1831d41 0x96c0ec4955848e 0x3ac61ea85dc9d5f)) (q (w 0x1c54759c77511a1 0x1c4c23d8b549d6f 0xa6451b4ebb8d9a 0x30ec51e820d0da2) (w 0xde61bc8b568da3 0x59c746827f0da1 0x3b2443446d18622 0xa943f18848946f))) (q (q (w 0x2d5e12886648fc7 0x692668c6b719a1 0x4142dd4e8d844a 0x1742ee41058b6e) (w 0x200c2ff889a9d7b 0x321e3028c869d7f 0x16ea761c6050ff9 0x22ae4a783891156)) (q (w 0x8866b78e3d0441 0x3b2e4b5893703e1 0x2272766c605100d 0x18144074ecf82ca) (w 0x3b4e30287be9da3 0x6400783810209 0x2d5475d8513002a 0x249c2278ed31d66)))) (q (q (q (w 0x165476886b9120a 0x1f4a76ac5e3190e 0x3acc53e87d38cba 0x3b546438ed11da6) (w 0x3b5e2fb889a9dab 0x3b665928ae902ca 0x24145aa8513018d 0x287a76dc6b91d66)) (q (w 0x23445281650442 0x2ba40b28eda8443 0x3b6c110887a9db7 0xa8426f84bf1db2) (w 0x1f44046896a8443 0x3b6632e85d892d7 0x2342ca887b0d72 0x382c0f581f10352))) (q (q (w 0xc2c53e893700da 0x3b544b582210626 0x2ba2110c2a10bc6 0x1f9430288071d9e) (w 0xc47d8221116e 0x382e30287f48443 0x65c49b806d03d5 0x3b3e2ca8dbf0336)) (q (w 0x2d5475d81651b35 0x3acc35c890b102a 0x3b5461d8c871da2 0x366e7668ed50622) (w 0x3b564148edb1645 0x242c2e98d7f124d 0x3b543108ecf164a 0x174e2f184df097e))))) (q (q (q (q (w 0x208442d85f7114d 0x2340f84d7f90e6 0xc4449b806d102e 0x35fc2e983130616) (w 0x88447d8d9b12d6 0x180c00185e309be 0x181440142218006 0xea40ce80d88ba7)) (q (w 0x35fe47d8d7281b3 0x8826cdc06d1d95 0x2346cd42219afe 0x366e12586649aff) (w 0x884765c5ed0005 0x3b564b587be8443 0x1f4a003c0070bb9 0x1f4e53e831311a2))) (q (q (w 0x1e3a76dc681147d 0x3b7600c800f002a 0x367a76fc5ed114d 0x17dc0014d9f8336) (w 0x8340368ed89dc3 0xe844d84ed98d72 0x1a8c25d8b951363 0x65c6708ed9053a)) (q (w 0x1ae42ca80d90f2a 0x17b441b88391562 0x23ec42086cd0bee 0x18143fb8603105e) (w 0x88400185e30f8e 0xa7603f876e8443 0x27f22f5c5eb17b9 0x1ce46d7476f8cca)))) (q (q (q (w 0x1bc434b8d8c9563 0x368e07d8da297bb 0x2a1276cc4330f11 0x3aec3b74ee3888a) (w 0x3b9616b83168edf 0x1ce2771cee30de1 0x193c3b04ee78722 0x3ba60bf82a68ec3)) (q (w 0x2df2775c06903ad 0x114c7134b7d8072 0x36262b58d8888a7 0x19f25fbc6bd17ed) (w 0x1a944e0467d8bf2 0x389e3028e8e9383 0x267a730c1631cc1 0x1ad464d499f86fa))) (q (q (w 0x39362fa8e4c9937 0xfc203ac0d500e9 0x1acc72a43f186f6 0x28763588a1c9cab) (w 0x29ea092c4ad0249 0x1ac46344a7b8d5a 0x119e358846698d3 0x298a6bfc60f1afd)) (q (w 0x1ac46ce4a639876 0x277635789dc9b3b 0x2762747c5ff03a5 0x346c849d98d6e) (w 0x28363588a0c9b23 0x327a3b1c7210ec5 0x18745f14c9f8c3a 0x3b3e3068ece97c7)))))))) (q (q (q (q (q (q (q (w 0x1b8a3b0c61f0ec1 0x6dc11b4eed8d4a 0x3bbe35985a6846f 0x396a748c37b1d21) (w 0x1a9c053445b88b6 0x37865e48de0814f 0x365a36dc6db1489 0x17a46a14a458d62)) (q (w 0xfc602483f08bd3 0x364252fc31114bd 0xc0c5064d4382c2 0x1b4639186d0941b) (w 0x30a2053c5f7014d 0x187436d42098412 0x294e1c78a528db7 0x30a61c483bb080d))) (q (q (w 0x175a6c8c15715e1 0x1bc7014d9788da 0x3aa272dc4891c07 0x14e447a4ef18aba) (w 0x11243784ef38d9e 0x3bde03e840e9deb 0x3be624a848f001d 0x181c1f98e5b07ed)) (q (w 0x2e3e5c789269cb7 0x196277dc5f103a5 0xde4265461b8c36 0x48c3b984088cb3) (w 0x3bf62b48c708ee7 0x191a6fec25b1bf9 0x1b1c4a24eff8502 0x1dbc16b83409e03)))) (q (q (q (w 0x59412f4f039c3e 0x28e400c80ac9e0b 0x269c53140ad8ac6 0x3b0e3018ec294c7) (w 0xed2783c6bf1455 0x1c1a784c3fd0882 0xbd44554f0b865a 0x22ae00185e301ce)) (q (w 0xeec2ee81ab13f5 0x41c00185e31b02 0x16547688f0d8d72 0x88464385ed1d9a) (w 0x3c461ee83829e1f 0x3c3e47d8f0f0005 0x832498c9311139 0x1f925bcc9a716f2))) (q (q (w 0x3b7a789c7e10bce 0x21545914edf8bee 0x1f9a78ac2210006 0x178c4a78d810712) (w 0x2c9c04681070006 0x1f823f3cf0f0006 0xeec47e494f8bee 0x6fc0f8824b18ea)) (q (w 0x3c5453181fb040a 0x2343f380db129e 0xc2f18b271dbe 0x17b441047e79e1e) (w 0x7dc1738dfe91fb 0x31d642a88fc83ef 0x8843f385951155 0x23ec78688289157))))) (q (q (q (q (w 0x8843f385951156 0x886110800318ea 0x1f9c1108e7d1bdd 0x1ec1c048ab9e1e) (w 0x177c20a8aa90106 0x178c6f788ab01b6 0x8843f38f0f0006 0x23ee2f688729157)) (q (w 0x22ac301896b10b6 0x1f9c78780030bc6 0x6143f142218442 0x1f9e3678a848fc7) (w 0x2b5a42dc6cf0de1 0xe944cb81050076 0x1dfa455c5950c16 0x2e5263ac53b0a86))) (q (q (w 0x1f4c4824f0d873e 0x3c5601d84dc9e1f 0x29de3668a7711e5 0x35da78bc5ff1091) (w 0x265a78cc5390a82 0x16f278dc5950c16 0x19da78ec6410756 0xdd278fc2190422)) (q (w 0x10424aac36f12aa 0x6745014f21892a 0x112c26a4f238b2a 0xba417c87569e4b) (w 0xbb417f87569e4f 0xb941a48d529e53 0x354e14882a88693 0x1782704c6b51c11)))) (q (q (q (w 0x9cc0ec4f2b88e2 0x5400c83809e5b 0x3cbe1d883ab0856 0x3cc60c2817f02d5) (w 0x3cc26dbc65d1b6d 0x15ba798c0d5051e 0xc5a2b7c419083a 0xcc05a431785b2)) (q (w 0x122c0334f338072 0x19d431c8e6e80cf 0x1dc475684890cee 0x2636256898c8c73) (w 0x163431684830d95 0x1b1c6544e6f8de2 0xd1c244870511a6 0x1e8a1a3c6030692))) (q (q (w 0x254c1a4c27504f2 0xd1a654c15702c6 0x256c1a686bf05e6 0xd1e2ae832d1456) (w 0xf8c2f0847f00c5 0x34bc2ae88409e6b 0x3ce62738f378aa2 0x3cee07680f30f91)) (q (w 0x143279ec2750a19 0x2c044204d299a52 0x2ce04d80b29e7f 0x34bc17285511141) (w 0x1e5458181650e46 0x1bfc4c648a18f32 0x122c750867516d6 0x1fdc41782ed04ee)))))) (q (q (q (q (q (w 0x25527a0c83b0f4e 0xb947a08f438e46 0x3d06761893b1606 0xb946b989551081) (w 0x1ec03e8b031e82 0x4c06a812100ee 0x59479f4f418086 0x215429f88a11e82)) (q (w 0x228607980ed01b6 0x5947a0cddb1081 0x228642a88a1023a 0x22864508ddb1051) (w 0x3d1622084710029 0xaa41728f431e81 0x4c79b86ab11d6 0x36c0768111021e))) (q (q (w 0x23ae07d853f09be 0x23ac57784a31e71 0x228407d853f10aa 0x2d1413f837291d7) (w 0x29f404b8113093e 0x1bd46f88aef196e 0x1b3c2598ef315ba 0x16344c187c506ba)) (q (w 0x299c408895f0e46 0x228447587c31052 0x34c2450c4df0a7e 0x4245cc48eb81b6) (w 0x1bf639c86fc9733 0x228440e8b011149 0xb9478386f49143 0x2cea698c1571612)))) (q (q (q (w 0x37c60c28a2d945a 0x1f8c42f80db1679 0x217c51182a49e0f 0x38c39c4a23830a) (w 0xedc6ad4f3981ba 0x3ca679c8f289e83 0x222c1108b011031 0x2cea79cc2211142)) (q (w 0x93453e4f47851e 0x313a7a4c37306ea 0x326a627c6930d2a 0x12cc26a4f4b81c6) (w 0xa3c6604f4d8a76 0x39a60838e689e9f 0xad27a8c0db0fc5 0x31642de4f53832a))) (q (q (w 0x7ec0ff834298b3 0x10ac25986a29eab 0xd027abc17902f6 0x13727acc1fb03fe) (w 0x1b344798a850896 0x20ae1c4882a9eb7 0x136a7aec69909a9 0x26027afc5bd1bee)) (q (w 0x3d415b4981820e 0x61c1c985a69ec3 0x1a6448341878c02 0xa54588834a9ec7) (w 0x27d4172817d0d12 0x15442aa8209061a 0x298c11886a71b26 0x3802104c325020e))))) (q (q (q (q (w 0x33aa1a5c53b0a86 0xc4415a4b11867e 0xeda7b2c17502f2 0x3d456b86a11642) (w 0x3d021dbc53f120e 0x3222590c53f1992 0x36c32584db0d26 0xf0c14782a91206)) (q (w 0x226c3538ed710de 0xb944688f0f113a 0x2e4a644c7dd120a 0x234464480c70d26) (w 0x23cc53b841d0896 0x137c36b8a85046a 0x20d445286cd0fba 0x104e07a8412818f))) (q (q (w 0x32265e08eff06d9 0x36c3278b3d1cb5 0x2e64581877b1b4a 0x213c1e1828f0366) (w 0x1f74787889d113e 0x2cf641a890505ca 0x21bc77fc3a51e99 0x38042598505167a)) (q (w 0xd2c11a88f30c82 0x8d640188a50dae 0x3d8259ec1b30525 0x1a5459e881d0622) (w 0x200c75d86b9113a 0x1f7475985d3046a 0x135a11ac835114a 0x16d45558f419e76)))) (q (q (q (w 0x380413d84b31e9a 0x23cc482864114fa 0x20d445287dd0696 0x11f412c4f67846a) (w 0x29f41b186610e2e 0x27bc6e78a3284b3 0x33544378dcf8786 0xdb449b82e3025e)) (q (w 0x41c16381ab04b2 0x1a5421186cd15d2 0x3acc75d86b9113a 0x229441a828f0fba) (w 0x3dae0b288d49ed3 0x3db629f86cd1dc6 0x3dbe29f80f51eb5 0x647b8c3851ab5))) (q (q (w 0x28e4797842b001e 0x190429f8d2f0ac6 0x241c18b4a399abe 0x14fc48484b3124a) (w 0x24961c084d4862f 0x3b43e2842b002a 0x1634779869901e6 0x14fc0b288f511da)) (q (w 0x109c03b80b291eb 0x3dce0b289828167 0x3dca588c6611621 0x241c7724f758a7e) (w 0x160c238894911c6 0xf8c2f04f778ad2 0x3b8a1f1c65f0386 0x1b3429f8f6b1472))))))) (q (q (q (q (q (q (w 0x23ee30188fa8cbf 0x3c0c0e0828b03d1 0xe140b18e1f0352 0x3cc07681170d26) (w 0x24247ad897d0b1a 0x14fc3668ee314ee 0x1f1c42a87c29e07 0x23d2781cf6f1e06)) (q (w 0x22727adc53f1ee6 0x1c43d84f798366 0x3b1e12d8ec69ef7 0x1e8a590c6991641) (w 0x1f1459040b7816e 0x3d32590c53f1dc6 0xe1257cc6cf15f2 0x387c3b74f7d8856))) (q (q (w 0x14fc4848a771dca 0x34fe2b48d3e9eff 0x41c4fa868b1539 0x1c3e0d9870e9f03) (w 0x17a4546823d1929 0xa4401387670e66 0xb9459d82a50186 0x169421c862d1782)) (q (w 0x16440c289af185e 0x30e355822119c6 0x10e60c28bc90e1d 0xd4a387cf271c09) (w 0x1d9e387832304ba 0xd525e4c0711e59 0x18b45164c959e4e 0x61437a88f305ca)))) (q (q (q (w 0x30c44e4a2d8d9a 0x17ac0e587c08187 0x307464a47c18d4e 0x2e4115802c983b) (w 0x338e07a84dc992b 0x1f06653864d0f81 0x1392702c09f0059 0x1bd21bdc37b06fa)) (q (w 0x1afc5fc44e59eba 0x3d766378a3e9e5b 0x19da721ce431ec1 0x30ec3e14f8384ee) (w 0x3740718f309f0b 0x1f4c061881c9f0f 0x30e40187dd0622 0x226c0618d571069))) (q (q (w 0x30e17285d31006 0x9d47c4c15b1685 0x229406182351006 0x28fc7968ca68187) (w 0x185c1d28f5e9e5b 0x1bc45ee86970d32 0x2f762e08ca70c5a 0x30c18886fb1141)) (q (w 0x38c0da873a8187 0x5fc76481d301ba 0x19d421984170f12 0x3d7e3268ca71bce) (w 0x3d7a6abcd571005 0x3e2e36b8f2d0ab2 0xb940618d571069 0x37c434c8bf88187))))) (q (q (q (q (w 0x38e475d4bf99e0e 0x6142f5889d0d72 0x254a2f5c62d1136 0x8d413a895382b6) (w 0x249c40186ab0bd6 0x229436686f50696 0x104c41a45eb8186 0xaea209c81d0dae)) (q (w 0xc7475d869501ea 0x104c13a815b06a6 0x200c32381fb0452 0x1bd41a58927089e) (w 0x8a640e80c30d9a 0x74c3a380210325 0x19440d98e4d0eaa 0x247c18e8e348827))) (q (q (w 0xbe41748413113a 0x227c339864b118a 0x166411a82750d9a 0x174c40185eb0452) (w 0x30c45289270c5a 0x6bc6f38de08187 0x381a0d7c64d0b22 0x376c06142298c9a)) (q (w 0xd3c13780988187 0x36ac15b423586aa 0x193c1e489028827 0x17ae5f688bc8793) (w 0xe9469d8e2d0209 0x240e6d38408820b 0x16f42df85950c2d 0x7641c4862d02fa)))) (q (q (q (w 0x9dc0388ac70cee 0x2ea41fb4bed87da 0x2ea646383c30946 0x355e24b84910efd) (w 0x29f26d3c64d1bcd 0x2ec1ba837304a6 0x36ae142808902c2 0x1d4c11a884d1e4d)) (q (w 0xbd40718b029be3 0x23430884109c73 0x37ec00d4f07874a 0x34009817502ee) (w 0x4041034dfb802e 0xc8c18f8e80840f 0x26c27c6c8ef058e 0x260445b4f8f8d3a))) (q (q (w 0xe94788840c9303 0x3c46791808d19aa 0x20ba7c8c60310f5 0x17dc30188371e22) (w 0x3c427c9c7c70bc6 0x20da788cf1b02ea 0x2e4a7cac8390bce 0x11b41f580151f1e)) (q (w 0x2347838f4d081a 0x3b7c47d8b93874a 0x17cc4174f8f8bc6 0x3c1c24f979072) (w 0x3e6e2f688389f33 0x31ba7cec5f7106d 0x3d72515ca2b0aba 0x30c6b98c6f8aba)))))) (q (q (q (q (q (w 0x2274401820b10de 0x3db46e8880e8417 0x3d727cfc723100a 0x28e42c3880f0aa2) (w 0x1c8c29f81651ee6 0x201c3fe87f71f3e 0x3db47ad4f9f8416 0x21027b6c4df1eb7)) (q (w 0x20dc4088dd1145a 0x3746598853f1eda 0x137c6e88f5b105d 0x3d6c41c4dd19d86) (w 0x3e7c10584df1ba2 0xe242518d5a9ba3 0x120c2a883f3118e 0x14fc0b2858d0b0e))) (q (q (w 0x3dd451c4f9f8786 0x3b74316885a9473 0x163424187c50ce2 0x21ec32681651ee6) (w 0x28e429f8ec31f3e 0x3ddc18b8b9490b7 0x357c4848a770c82 0x3cdc7ae4f9f8a7e)) (q (w 0x14fc7cf88411e6f 0x216e42d882f1f43 0x5942c385511301 0x20e451c89818a7e) (w 0x216e1058dd110b6 0x35cc41c8c6f105d 0x216e105885b0e46 0x82c29f8f6305bd)))) (q (q (q (w 0x3e8441b485b90b6 0x1fdc41c882f127e 0x1dea42dc20b10b6 0x20e4417864d0786) (w 0x216c3918d730fee 0x1fd242dc20b1d86 0x3072637c85b10aa 0x1bc167841f0e72)) (q (w 0xd4c34384ad17b2 0x231c46d8ba906aa 0x160c0ab855104ea 0x389c29f8b210b1a) (w 0x6bc43d4c1d81aa 0x2fe451683c905ce 0x205c43889bd030a 0x2cc429f80d5183a))) (q (q (w 0x216c1058ec318de 0x2fe607a88ec835f 0x1dfa0d7c20b035e 0x29dc3208f77062e) (w 0x307629f8d5f1212 0x203c7ae8d3115e1 0x2bc61a2853f183a 0x242473782e51315)) (q (w 0x3b0260ec2750d9a 0x260c2c68e6f0f8a 0x20a46548c6f8a7e 0x37461078ed89a63) (w 0x2f746538cd71bce 0x3074698864d08d2 0x166429f86d704ea 0x3742698c0d515e2))))) (q (q (q (q (w 0x329c66b8de70ab2 0x21ec3268f2d17ba 0x34c43fe8275183a 0x14fc76186d701aa) (w 0x6bc42d820b0b32 0xb944c58c6e97bb 0x14fc07a8a8b183a 0x86c4c54c6f84ea)) (q (w 0x10cc24187890b12 0x329c66b8de70aa2 0x31bc32684691eba 0x1b5c06a8af104ea) (w 0x2b7a2c4c5990a7e 0x3ddc4c1887b02ae 0x12cc17283151e5e 0x3d44838a8b15ae))) (q (q (w 0x1ff413a83450a7e 0x3b0c0d78bdd0b12 0x203a0d7c85b0416 0x22ba18ac8050fe2) (w 0x1c741e18315127e 0xc5407f820b035e 0x1c7442d8ec30786 0x3a4207fc20b035e)) (q (w 0x172c6f383158642 0x1f0431986310fe2 0x21c443d85910c9a 0x3b0c07f87fd10ea) (w 0x82c0d7871d10b6 0x33e43408dcc81ff 0x1f0640785898c9a 0x120c0b18d6b118d)))) (q (q (q (w 0x33e466b87bb0d0e 0x1a746ad498b998a 0xfcc31683890b6e 0x2f6470146cb8d96) (w 0x2ea434384ab095a 0x16142a888c711b6 0x122424587bb02c6 0x262c32786cb0906)) (q (w 0x1612365c3c30a7e 0x389c365498b82c6 0x3cc67d46cb81aa 0x1f0451586ca9517) (w 0x762365c71d1d86 0x86424683550152 0x1d443c487770436 0x329c66b843308b6))) (q (q (w 0x21ec32682751bce 0x1b2c3fe884310ea 0x6bc38e80ff0b32 0x82c30b8ec30dae) (w 0x31bc41040a990b6 0x14fc45b871d145a 0x23b47a8882081ff 0x6be453853f17f2)) (q (w 0x22c442b853f068d 0x229c35380ff04ea 0x2e0c37b443390e6 0x1a6435087a905ca) (w 0x208407a890715ae 0x3fc13a853f0866 0x2a440388a70d4e 0x3fe761820b10b6))))))))) (q (q (q (q (q (q (q (q (w 0x10ce29f871d1839 0x215c29f83471041 0x10cc45b82751162 0x3b0c42d880710e6) (w 0x2d21a3c20b0152 0x1dc0b18493012e 0x1e8455d87b5013a 0xeac1d88dc71e5e)) (q (w 0x2b5c34e84b30712 0x185c1a380f5120e 0x21cc3f288070a7e 0x2a607f820b0152) (w 0x197c3bf8eff11e9 0x1c8c0b28f7314e6 0x1a4c7bf40ff8a7e 0x82e38e897d1ede))) (q (q (w 0x1fdc1058ef1101d 0x137c054880301fe 0x34e447587f4868f 0x3fc3fb83471a76) (w 0x2a4401853f09be 0x30c6958d7281ff 0x1ce40af870e868f 0x36940e9802100ea)) (q (w 0x9d40d98e4d17e6 0x226c2c889af068e 0x227c42785ed07da 0x31821a3c0a901fe) (w 0x3d7c33a85591db6 0x120c41644338c9a 0x18b432086430ce2 0x1ec451b82e50dee)))) (q (q (q (w 0x10cc12d827704c2 0x227c42786d70c9a 0x116e35580430b32 0x28dc20fc689083d) (w 0x9d417a82a9069a 0x1f4355845b1ae6 0x207406d86990086 0x34ec69c8cb70f92)) (q (w 0x335444f884f1c5a 0x2ea22dc3a51e9a 0x584248840908f2 0x96c13b87b10116) (w 0x35cc721881d0866 0x227c42786d7106a 0x1b2e4a9881c8cbf 0x1a8434e899b18b1))) (q (q (w 0x9d43658aa50366 0xd2c37586ef0cbe 0xd1c2cc83a508b6 0x30c07f85ed0152) (w 0x116e3918f5a868f 0x197e26f8f5b106d 0x1f8c7b68bf91021 0x17b447680db0cbe)) (q (w 0x1fb441b465f8a7e 0x197e32f87231ae6 0xeec365cc331ded 0x3b477987f10f9a) (w 0x137c7168bf91282 0x3074476853f0442 0x14fc47680db0fc6 0x207c7c588ae8e1f))))) (q (q (q (q (w 0x1c3c4548bf90416 0x185429f85ed04ea 0xd1c32f834501aa 0xfaa387c0a901fe) (w 0x1044206848f1866 0x7641c480651e9a 0xc523bbc185185e 0x295c6f386330c62)) (q (w 0x20a458d8ca70fe2 0x1bda18ace2704ea 0xe245f3862d1f12 0x3d44838ad70d32) (w 0x1ddc18a82750a7e 0x17b405484df0d4e 0x3fc13a83470e3a 0x22a413a8432862b))) (q (q (w 0x3bdc1eb8c068eef 0x2b5c2598c33073e 0x207c07a89071576 0x1f844578e2d0eee) (w 0x197c387871d062a 0x3fc2f686d701aa 0x185405483470a7e 0x3cb468c8674862b)) (q (w 0x28e47cf465f8c9a 0x21047b98b9a8e1f 0x10d4217802a8eef 0x494630894516a6) (w 0x73c34286810d92 0x80451f81b50396 0x120c2c185510bd6 0x193406a8de70ce2)))) (q (q (q (w 0x1ddc32f826104da 0x1bc431686410e1e 0xe947a685ed07da 0x34e406d8cb70d32) (w 0x36e43d3402b8a7e 0x102412d827700b6 0x204403e8c330866 0x20ec7168d3b0f2a)) (q (w 0x35401587231ae6 0x3d342cc85ed0dae 0x14fc65b84b5074a 0xd141508f7e8057) (w 0x34ec7bb835c80b7 0xd143498f4d00b6 0x19041d284e5045a 0x14fc65b86990de2))) (q (q (w 0x2504654858c80b7 0x9d432f805b110e 0x3d3469c85ed0442 0x2a407f802b074a) (w 0x16e18a83470a7e 0xd34154841f10d1 0x38b43cc82f50086 0x37da092ce9d01aa)) (q (w 0x18b42de86f7044a 0x1aac7138125194e 0x36c1d285ed0542 0x3a3437b412584ea) (w 0xf5c00a86411e3a 0x1f3403e8c330812 0xe947a68e2d1a76 0x32dc25a869d0d32)))))) (q (q (q (q (q (w 0x34e409281b58a7e 0x32dc25a869d0d32 0x16c38e802b0a7e 0x2a407f8347062a) (w 0x201c39181ae8057 0x16e015889d1d9a 0x30cc77b83d71229 0x2b5c43084b3073e)) (q (w 0x208207fc7e515de 0x3fc06d8e3101ea 0x1854453805b1072 0xac44e88070152) (w 0x19047b9891480b7 0xe947a687230de2 0x14fc02d8cb70d32 0x3fe054802b113a))) (q (q (w 0x20e413a89530369 0x2274403805b01fe 0x31a015c0a90056 0x20d42d4881d1602) (w 0x2a65808d7280b7 0x20d42d4881d00b6 0x6ac12c8c8880b7 0xa3c16282c7063a)) (q (w 0x229457481070fba 0x16a440e87dd1602 0x16c054834b0a86 0x16e41a85a9103a) (w 0x116c79f40a98056 0xe246b140c789be 0x20444838ce30d42 0x82c3538591018e)))) (q (q (q (w 0x14fc26f845b106e 0x1f0a054cedf0152 0x2ddc54e40c79eca 0x15bc47184da81ff) (w 0x1b343788a8518b6 0x23141728926824b 0x7ec09285430c8e 0x207407a862714c6)) (q (w 0x2a3432581ab10aa 0x137c309886f0bd2 0x2a444d802b0fba 0x8d46d182c4824b) (w 0x2c0c06e87390132 0xa3c0ef82f51c72 0x82204cc89f11d6 0x207407a8a1f02ae))) (q (q (w 0x1f74092808d0132 0xac05480d50792 0x266498889b055e 0x1c1c092c4e31bd1) (w 0x229432687f1064e 0x26644d80a90132 0x169c0be8bcb1ac1 0x207407a8d210712)) (q (w 0x226c353859110aa 0x26605489310132 0x47a0d7c55113dd 0x3fc56b80fb097a) (w 0x88443d89410786 0x1fc409289768403 0x49619282010c9a 0x55c0b18b1f0f75))))) (q (q (q (q (w 0xc9453388291682 0xac1058855024a 0x49604c80a9068a 0x1c1c34084e30b91) (w 0x19341938de90e06 0xd14092820b115e 0x329a04cc0a90132 0x3b7c04c40a984de)) (q (w 0x35cc7b48f668133 0x171c0d78716824b 0x10fc1b942018c96 0x21040b287f31e86) (w 0x35cc092853f0e1e 0x20d475988a4824b 0x16d437842098fba 0x1b3c57c8f4d16be))) (q (q (w 0x34bc7a1857314fa 0x21043f981651ee6 0x494104853f0e1e 0x2e4a092c4df1ae6) (w 0x2ce409242098c22 0x2b5a105c02b0132 0x1c747bb83171e5e 0x357c321853f1212)) (q (w 0x3cbc2158f7084b3 0xc5c07680f3002a 0x242438e82591eee 0x357c32186410a7e) (w 0x137c7c7820a84b3 0xb042e7420b8056 0xce410542c19466 0xc542ae8976862b)))) (q (q (q (w 0x370441a420b8416 0x66c2d480f5057a 0xac04c820b103a 0x1c3c4a083ca862b) (w 0x20ba18bc2211ae6 0x3cdc40b87d10c42 0x14fc10583170df6 0xac04c8209062a)) (q (w 0x66c6dd431789be 0xd1e4a0882915de 0x24f40cd8dbb120d 0x9641a38589102e) (w 0x8841048317068a 0x14fc26f8f8f0416 0x2660158099062a 0x26020fbc29103ed))) (q (q (w 0xac41c8b810e46 0x82604c87e5113a 0x22dc105c71d1e05 0xd1404c889d0056) (w 0x2c3410443158412 0x96c3d44317862a 0x1ec0de82e503e2 0x1a841d6841b056e)) (q (w 0xedc5e98ad714c6 0xc5c41080f5120e 0x1f9401583ed0c26 0x264104889d0a7e) (w 0x55c2094347862a 0x3d44838b410d42 0xd1c43983171042 0x227429f802b062a))))))) (q (q (q (q (q (q (w 0x22da18ac2090132 0xd1444e8259161a 0x82604c83150412 0x66c48386a11ac1) (w 0xac18a82091042 0xae04c889d0a7e 0x82634a869f1891 0x30c18acddb1ae5)) (q (w 0x38d202dc05b062f 0xede13a8347864a 0xf2640e8b3900b5 0x3d44fa89b71189) (w 0x16e1e4805b0797 0x20444508ec51459 0x137c22d87f7106e 0xf26598805b0a7e))) (q (q (w 0x55c0b1834906a9 0x24241728ee30b1a 0x14fc45086cd0e3a 0x22821e4c3c900b6) (w 0x16c26f845b0416 0x183c3e7420b8792 0x2fe21e4c69d0d26 0xc5602d820b062a)) (q (w 0x104e4d38ae716f1 0x82e18a83cb0415 0x218218ac2e51451 0x3d457783c91552) (w 0x5dc7588f56883f 0x1a741e4839f10c2 0x2bbc56b86930d32 0x2c9c10543c98c1e)))) (q (q (q (w 0x116c6918f928867 0x321c1e480db1646 0x82c01584df1662 0x321a1e4c05b0866) (w 0x10cc10583c9083e 0x1bda02dc02b00b6 0xaf434d86a101ae 0xaea06bc3111ec2)) (q (w 0xc5a105c6f70b6a 0x49218bc803076e 0x207445086030df6 0x16c01588351d9e) (w 0x215440e41258fba 0x107e03d87c88793 0x4941e485df082a 0x21bc18b860d1e46))) (q (q (w 0x1c3a092c02b00b6 0xc5e02d88a11d8a 0x269c16985b50ded 0xec43ca8b9507c6) (w 0x12d425987c70756 0x2b5c34986990d42 0x1b5c07a890701ae 0xc5c150853f0b2a)) (q (w 0x35e015805b024a 0x96602d82591141 0x2aa41c083e3134d 0x12cc1d88f2f0416) (w 0x1a4c34c86a1096a 0x165407a890715ae 0x35c1a282590a7e 0x35e092805b0056))))) (q (q (q (q (w 0x30e08286eb0185 0x16541d285b71156 0x16c015860b1e22 0x6d4061410581ae) (w 0x3c442ca83a50b6e 0x35c02d802b0c16 0x203a015c1050542 0x159c27c405b864e)) (q (w 0xf6430785dc8187 0x4161c78eee81af 0x1e0207bc0f715a9 0x49600a800f0032) (w 0x20ea0dac4b109f1 0x3052105c82318d2 0x49212cc6a7071e 0x1322092c5390a82))) (q (q (w 0x6b473242d39332 0x1ccc2968770862f 0x49c16a43c981aa 0xa3c79882a687c7) (w 0x137454584d4882b 0x18bc2fd86728867 0x9361268a86886b 0x4b221fc71d165d)) (q (w 0x127a068c6f501a2 0x3b8a096c41d0846 0x14e4367812d196e 0x2d0c37a412d8966) (w 0xb64472811e88b7 0x34427d84050dea 0x14e42c186cf12de 0x1b3c13c845a81a3)))) (q (q (q (w 0xb6629c858702ae 0x14e42c380d112c5 0x1eba16cc22105b2 0x160c24d82d901a2) (w 0x127a068c2210a72 0x160c20e842302c6 0x34416cc5390b0e 0x20c4015883281a3)) (q (w 0x55c4ca8830880b 0x4b42c38d2f0f5a 0x160c16c80d10936 0x1b3c29c86f505ca) (w 0x4b6301886a81a3 0xb660bc817b0d45 0x1be222dc56101a1 0x88440d44bd8626))) (q (q (w 0x8843c944e59032 0xf4c27c456f8056 0xcec5f445738aca 0x169e2b28c708b13) (w 0x35da2f4c01901f1 0x1782313cc1f0442 0x1af427c86438d3a 0x197e34e84f88c8f)) (q (w 0xfa2375c6bb1971 0xb2a387c46d002a 0x1dfc48a828f0366 0x14e42a08dc51736) (w 0x2d7445b42cb81f6 0x37a23bbc28f1e9e 0x203c403864d0672 0x8a441047778eee)))))) (q (q (q (q (q (w 0x2a643bb88290fea 0x162c38784fb01f6 0x150429c81650e46 0xcfc23886648453) (w 0x8a43918b6f0dd6 0x1dde0b287230b16 0x3c165808f0241 0x1ddc2b28567002a)) (q (w 0x1dde29c854102ca 0x3ec2b38b5d1735 0xe14147812109f2 0x64007808f0706) (w 0x15040b28dc5002a 0x1e063bb86bd0a72 0x6ac4ff8e571051 0x13ec23880fb0c8e))) (q (q (w 0x15941ef8d3f0b16 0x59439187770f02 0x22046068afe8eef 0x1c457686071c82) (w 0x1eb440c84450882 0x38344358d770ffe 0x5942c385611306 0xb9472847818e46)) (q (w 0x1e840b8849e8f43 0x59470687231306 0x3c023d0c7810e46 0x2e7c38286530432) (w 0x9dc566870703b2 0xce40388a7d0462 0x1e94304842d02e2 0x20a43fa881706ba)))) (q (q (q (w 0x15842b387a11046 0x1ddc2c389830aa2 0x1dde391816501aa 0x38343e1835d0932) (w 0x5942c385611306 0x1af457a47c18e46 0xd5c64189150356 0x10ac1c183870672)) (q (w 0x5400c877f1736 0x1f043d0849918da 0x260c2a885610ace 0x1c8c0b28e0d0b0e) (w 0x1af416547a1897e 0xe1470a84f90d76 0x5400c842b0706 0x1504249857518da))) (q (q (w 0xbb446e42cb8a72 0xb1458181b101fa 0x60c0c2817f1372 0xa3c073833913b2) (w 0x159c092877f1736 0x59406a858b0aca 0x14e42a085270e46 0x1bac3238228824b)) (q (w 0x5dc215846d08e2 0x12fc2ba82cb0eee 0x8a63d085390a82 0x162c09285651b89) (w 0x59439187a10452 0x15946808776824b 0x1c8c29f8f190faa 0x38da114c12502ca))))) (q (q (q (q (w 0x5400c842b0702 0xb2e24c8c6d1aee 0xb2c3c087c5093d 0x38342c389830ac2) (w 0x59439181250452 0x8a62b28d00824b 0x361c0e981b31229 0x543bf8ec3038a)) (q (w 0x5f42d682291afa 0xa6436886f3056a 0x14e4106828905ba 0x5c44aa8815048e) (w 0x3e1412d8a3d06de 0xa8474d8f050622 0x4963918165024a 0x2d1424c8d99012d))) (q (q (w 0xc4c53e8dab1e92 0xdd41b98dfb0246 0x1c8c05282850112 0x14e42f440a582ca) (w 0x297c24f8e0d0a7e 0x1c8c09280a502ca 0x20644ed83f48597 0x178c3068b03102e)) (q (w 0x93452f86970bb2 0xdcc12a837505ca 0x120c0b2872304f6 0x13fc64083bb0de2) (w 0x38f425c80651202 0x1f1422280f90216 0x36c16585411c1a 0x594092872314be)))) (q (q (q (w 0x42c47787cc8597 0xb2c08e8c9901f6 0x9ec1b9831d14be 0xb2e0b281250e46) (w 0x9341658d990f79 0x4940b2872304f6 0x3c53e81708597 0x1f52189c723001a)) (q (w 0x29f43e287c31ca2 0x15040b88e0d05ca 0xfd60b28a5f0e46 0x149c2a880e716e9) (w 0x1e4c24f8e0d0b16 0x1e641c083391ab6 0x545c086ab070a 0xfd4215835d0032))) (q (q (w 0x1c8c22d82cb0626 0x494052816514be 0xc742bc84fa8597 0x205c56687a48627) (w 0xdbc0528a5f0626 0x18b4092837504b6 0x5942c5846d0de6 0xb7439182cb0aca)) (q (w 0x29f41ba836f126e 0x2960b28723024a 0x1fcc189c33911dd 0xfd627d80fb0f86) (w 0xec13d824d03d1 0x108405280830f7a 0x1bac086810b07ea 0x162c236847109f6)))))))) (q (q (q (q (q (q (w 0x49452f82cb0aca 0x7a2052c72302ca 0xb2e046812584f6 0x24542a8864b0c8d) (w 0x9dc0d989f90cea 0xce44bc82c9058a 0x102407d84830936 0x541c08b590242)) (q (w 0xfd62158019001e 0x97c603818506b9 0x245435e8c490c16 0x25e413b8e4d03b2) (w 0x18141fa80650116 0x2d6412682cb0efe 0x5400c842b070e 0x169c22d8a73001e))) (q (q (w 0x97e3918165014a 0x1947268ab51229 0x1dfc0e2860507ea 0x5400c838716b2) (w 0x29f41ba825b001e 0x2942d38a730856 0xb2e0b2872308b6 0xfd650f8a5f01f1)) (q (w 0xe046ad86670596 0x5400c842b070a 0x116c5398b9b001e 0x1c8c0b280a50b4e) (w 0xfd60b283f48597 0x3a6c188895906dd 0x81412f83f5034a 0x356c5cd82cb03f6)))) (q (q (q (w 0x6421583850702 0x169c22d800f002a 0x59439180a514e6 0x30e35d80c2840b) (w 0x10ac1c28b59040a 0x29cc00780150032 0x59405285a708b6 0x1aac40c40a58e46)) (q (w 0x1a3c5b042058d52 0x51633f814484bf 0xb2e37286790dd1 0x13ec27f851b0ae1) (w 0x196c1ef8d8487eb 0x18dc3178dfe8a37 0x28623e80a08aeb 0x11f635d8567117d))) (q (q (w 0x15e6797853d09a9 0x13f22d6c3011dd1 0x1a3c34c86bf170a 0x19fe3508d068bd3) (w 0x139a34bc62d0595 0x1d54284816f057e 0x2e7c3298241193e 0x1a9448e88c9147e)) (q (w 0xb1215fc6370d82 0x1d5c14a8bb109c2 0x1d4c5f48d1502de 0x15642838d8b0ee2) (w 0x10f435286c1057e 0x1a8427c42bf8c6e 0xe1427c44e18d2a 0x23143ca45098706))))) (q (q (q (q (w 0x1b9600188328da3 0x122c5f64777880a 0x1d643c5863e8f03 0x1b143618c9e8c7f) (w 0x1e8631d89448f17 0x21fa20fc083083d 0x33623e0c2210056 0x36d415247cf8d4a)) (q (w 0x34e465b80db0d3a 0x1b8c37085270c5a 0x36fc30942a5874a 0x20560f481ef126e) (w 0xf640bb817b0bb9 0xd72416c7d90d7a 0x1392421c56d0ad6 0xb62272c81b0056))) (q (q (w 0x10dc21848578962 0x215e36688568863 0x161242dc5670dd5 0xc9c6f448618932) (w 0x161c221842a910f 0x1b4c7ab48a18b16 0x22fe4b58ed29157 0x237626e85270595)) (q (w 0x23960ba81791ac1 0x1f52475c5f51da9 0x168446e48f58006 0x265c3e848dd8712) (w 0x5ec0ba85e30be6 0x245659c87949203 0x1b42493c5f51251 0xb9400680170026)))) (q (q (q (w 0x249c6098c828da3 0x3e12493c1b3064e 0x17cc47546d18da2 0x39c51b49318bc6) (w 0x25ae32085bc92a7 0x1b4221fc567087d 0x5c009800d122a 0x209607088248da3)) (q (w 0x132248ac3c70e65 0x17cc1fc49798952 0x17044808f1292fb 0x24c649880029203) (w 0x1940448a830035 0x2606009800d002e 0x28cc1e18ccf0fa1 0x6cc1008c4d0f7e))) (q (q (w 0x1e64163831d0fde 0x376c08388f10132 0xa3c2e087d9021e 0x5c00687931202) (w 0x1f7204cc6ab0026 0x1efc04682019baa 0x1f446e487850872 0x1b44009800d002e)) (q (w 0x1b4221cc9010d56 0xe2426c42018402 0x80425889011302 0x2b6c28e8c188403) (w 0x192c07d87170e26 0xd5c57282c7063a 0x5c10087830366 0x12c41478013001a)))))) (q (q (q (q (q (w 0x240435d88570872 0x1aec42b87ef189a 0x1e4c04c86ab051e 0x8060098017001a) (w 0x1fbc21cc0a50fb9 0x25ea42bc6d11196 0x13ec3ee83e908da 0x4c1f688570aa2)) (q (w 0x25a46b748578da2 0x1efc07d88570fa2 0x1fcc19c8357058a 0x170436880990402) (w 0xda40f44099851e 0x1efc07d808d1ade 0x5dc0ba8357058a 0x1f72100c28f0da2))) (q (q (w 0x26436888578e42 0x29468a87ee9203 0x24043f983390fba 0x215c3cc49018da2) (w 0x24043ec8ddb10af 0x5c00686d10132 0xce442b49018026 0x5c00686d10402)) (q (w 0x284c3f742018026 0xce43cc86bb0ede 0xa3c2e08203063a 0x3448089310f36) (w 0x8061008013002e 0x1efc07d80f9199d 0xa841008357058a 0x3448084bf051e)))) (q (q (q (w 0x142c4e34201802e 0xde42e2899f19a2 0x26044be83910716 0x37ec0f4848b00ca) (w 0x24043f4817702ea 0xb1408180fd1372 0x17cc1ab87bf051e 0x3435582010f1e)) (q (w 0x1b42285c013002e 0x130c36d44398872 0x171c2ba878b07e6 0x1fbc33a8acd0b86) (w 0xa1400d848b0872 0x40c0db850b04b6 0xb144dc87bf01fa 0xa3c36887cb06ae))) (q (q (w 0x17cc48089310f36 0x3435582010f1e 0x240200dc013002e 0x1c7c3b74201941a) (w 0x1e6435d82010fde 0x1e6c00d831d0672 0x3400b89011262 0x170436882030026)) (q (w 0x8062f188ea8037 0x1c4221cc46d07d1 0x130e332842b0a2e 0x14dc29e848f0855) (w 0x29c2285c5870b16 0x158c21585c38a7a 0x142e390850b0ad2 0x15322e2c3391a29))))) (q (q (q (q (w 0x161c221843918ca 0x59439085670b16 0x5d43688d610026 0xb94499454d82f2) (w 0x36c7c284c910af 0x15343ee48eb9552 0x1f0a2a6c7c307da 0x130a475c6a911d6)) (q (w 0x169c2c384c38886 0x59439085670b16 0x1aec2a687d10fba 0x80c3f785c50f32) (w 0x1f54498879b0b82 0x6c3e186d11ac2 0x5c006817902ea 0x1b4400d80c70026))) (q (q (w 0x31c2e287ee8037 0x117c5f7454d8da2 0x195c0d9877b0b96 0x1efc5128d6e8b8b) (w 0x6c2a6828f0b8a 0x1f4436887dd02ca 0x130c2c542018402 0x1e6c35d85670b0e)) (q (w 0x1c8428587d51262 0x80c3e882010f32 0x59400d84570b82 0x5c00686d10fba) (w 0x319445042018026 0x2643e642038ace 0x1f6449887931ac2 0x5d40bc87210406)))) (q (w 0x3436887dd02ca 0x8041f683e9002e 0x1704009801b08ae 0x5e648e87ee8133) (w 0x3400b856f0ab2 0x2018026 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,6980034645),(3,76775866388575340004229286),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,10939588686),(17,468412297619251205),(21,16980287575),(22,62871669684270893737582734),(26,66800826099900788803485832),(27,71335072983970160288530573),(34,77380661420849020725223623),(44,6494006103054195196039),(45,1144006668691431464),(51,468414498118705159),(54,1040433780048076967),(58,2656412220204165152772),(60,8560226109437932347527),(72,3984911095072614285329),(76,17114095719),(80,122607224619151),(82,139103322169537),(83,815232904803950684),(84,572016533216698413),(86,77077323039681759478710324),(87,10773389486384832880644),(89,4442283510990026350577335271522436),(91,515036255277526834930159779856),(97,1148541614467727558),(99,139101174259764),(103,11208491143),(104,1153060607929073883),(106,67),(107,74357461319993474833260710),(108,1040457421494231173),(119,959382182505652371),(123,1031441424804364421),(127,463918595274424342),(130,3837377684775725768740),(146,7121231435306550722696),(149,1031441426750709908),(150,116561655177300),(153,10133946418),(156,623991905946860888497117528197),(159,51131653275696),(160,47834259169287),(162,68726725247027),(166,4280113054993776877613),(168,4095645598861505208328),(169,8301958181607116439685),(181,144296340689158281091032394228289358675972),(182,92919471177873),(183,218259904036963),(184,9445872500153832145056),(185,4501528025424082935858),(188,1134996724818755678),(195,4280099542543949438981),(199,10773132750418941878276),(200,10773348923201055662084),(201,10773348927599370608644),(203,9335097462319832473769),(208,8707908163811694452869),(210,810742502202318980),(211,1026915284316102788),(212,1026919682631049348),(215,14965989446),(218,1108007568553976006),(221,10847144907794660253702),(226,95668787273862),(227,126455515504774),(237,14966317181),(238,68723839246356),(239,454899300049502253),(240,554003234286264358),(243,135802303979684),(251,2353007121981125211345342355881990),(252,1769972931565568044),(256,734156565632442447),(258,14228553845),(259,1787976885251268612),(260,8560329690578819547270),(261,7084360440965059412075),(262,102266259734690),(272,16979255381),(276,9445746393866841620625),(282,1819512527936520224),(283,57181517258799),(285,3355828239),(287,990909029768831124),(294,1153027619224346784),(300,481942341511979081),(303,138003139313814),(305,4362461201),(308,35737148137504),(323,122604069830694),(329,5838905382),(334,69823878752916079658573959),(335,102266662445202),(338,567040920708752779570007474229),(342,756686656652083240),(343,57181517570055),(351,314474552932217191597093871682),(352,4058752127208035762239),(357,68726725247036),(361,4280059002999605207060),(364,137455463973027),(365,75867068865325044331724948),(367,9335178524913699397813),(368,4362338321),(390,77380661434346622715986068),(393,8523259926),(394,103914653884478),(395,262463237744544753136515039236),(400,69826370871355),(419,532528),(420,92368640942129),(421,1139533865859850446),(427,56629010014249),(430,981897982156111924),(443,80273342496835),(444,262470492295739760873408970758),(445,6308945987),(447,216060880781411),(448,887298196832829572),(449,896305396087570564),(450,950348591616016516),(451,124804368744580),(454,10597091255186772397815503801025967503148503646252),(460,11953868503918762827780),(461,4612109407376003186714),(462,11953940565911115702276),(473,1026937276964864197),(474,954875284611965060),(475,532521),(476,1026937276964839556),(484,309517049787010576661472133124),(485,117110135775297),(486,12027664488512367419431),(487,12027736546106405347334),(488,12027736550504854511622),(496,122060220784775),(497,549473243426676786),(499,963883583378350214),(500,1035941177416278150),(501,1035945575865442438),(504,3689691127350883926025),(506,76775866352537745550262422),(514,1139528366354497600),(521,77380587498728999716429986),(522,19275956089718970097181556674847195140),(523,15053020595190753755202),(525,923326993851793540),(527,123156644905097),(528,932334193106534532),(530,117108055801989),(531,986377388634980484),(532,4279937393165282484265),(533,119860593524899),(536,468425493705203782),(537,70126147137343280272277672),(538,563010433339228201),(540,1035942826683719814),(541,262470492037476332793527386156),(543,9408979014756534509774),(553,15905980557),(557,1153060607929049303),(563,563009333223759925),(564,69824827482185),(565,68726255534148),(574,1148557008301646014),(599,106112805380232),(606,9445872506202152771757),(614,414377900465750036),(615,50583239688212),(624,122060220711091),(626,139102583685172),(637,122060220711062),(640,1013428127551529110),(644,74357129229031411410845828),(645,77077322994643013687599264),(646,8523358256),(647,14315123785353289572356),(653,9408884439714182652111),(656,10000244789),(657,4362510358),(660,2535563671855448907461402672087084),(676,138553499295956),(679,7859218307238809895077),(695,1139490979067232343),(697,9076811512392852299977),(698,20771540463544212161975711623293321222),(699,9335178524913900683425),(700,69219305189672520399831245),(708,8523825199),(713,224307217989731),(715,15436906723),(717,2150170652891555898194182501941292),(719,1040442026183917703),(723,9445746393866841956512),(724,1008923427472842921),(726,4612208465124576829481),(729,631419243840446821342454792354),(737,9445746392767196111008),(745,15033761897),(749,1071984270166769830),(751,125906229469331),(756,1130521714037350462),(757,17046528094),(781,311994441502579288907440308268),(784,9335065917328211648674),(786,743157714217508914),(787,9335034403677772824780),(788,56629211340841),(789,3726625148993387438100),(796,65799361919847723191458143597205340201),(797,4612154448320548937801),(799,307042076882518952194490089516),(801,9076870067984168173734),(803,8781690632659889864870),(804,138554371571884),(812,19275956097154167004822750127324282886),(815,1108010317802823878),(817,139654017630414),(818,131407076245678),(819,139654017433774),(822,83018967064646),(829,414377899861377029),(830,55530907869257),(831,117111747141780),(843,130300517253180),(869,8560302679977648242823),(872,1573027),(874,1148555906575147156),(877,2535571097077574703578763847958534),(882,963875880353570880),(883,1135026966690889852),(885,9408979019154581078231),(894,172882718453370703447757678031432704901124),(903,8486484173537817460935),(907,1153061708313116862),(908,963869838073323654),(918,1751936540138848260),(919,1148555905367113890),(920,1769950938648330244),(921,1787965337157812228),(922,563017029805318204),(923,1751958533056086060),(924,1823994134176776196),(925,1842008532686258180),(926,4280131071041755308100),(927,68726725189692),(930,3219749),(931,3252517),(933,3350821),(935,252559716987521837668862312452),(936,14499618272979467206722),(937,14942340130748496445506),(938,1783483730447679532),(939,1819512527466643500),(940,1842030525603495980),(942,35062686146501874832449572),(944,33551491928950896100589612),(945,77077322904563873509294228),(946,3318085),(947,1819512527936364576),(949,3252551),(951,77380661434359820144066734),(952,14610298737421724516418),(953,68916926115773679280586888),(954,1148557008569901229),(955,1139528366354661440),(956,3318097),(957,495453140528185385),(958,1139534415213011092),(959,981897982156013608),(960,8449365447675876810769),(961,756685010740740136),(962,1026900988382969956),(963,1013408883009921076),(964,307042076661112988414421516332),(965,4612240021110173220910),(967,900800198816596040),(969,954843394345042004),(970,864771401797632064),(971,1134987379439861884),(972,1143994578694602878),(973,963850593599782998),(974,1035908187637710950),(975,99515802632276),(976,1393940871913751135491817438233121715793543212),(980,69823350931504),(981,12081062043),(987,720658413684662407),(990,92919471177861),(992,16980377687),(994,1153060607123661005),(996,123155101302916),(998,810728206269186100),(999,562985691106394148),(1001,9408979015304142626978),(1003,10738630679),(1005,15053034108739421585474),(1007,8560320698774741164228),(1009,633901772789241148365995319316),(1011,9445872501804106473676),(1013,9076798001593164652694),(1014,69825901404201),(1016,69825901404230),(1021,37782953658532082641051652),(1029,51131653275669),(1034,4665449443192947628577975480631432),(1042,14647097636781151133702),(1045,7268503610982702424105),(1046,1044962120633180246),(1054,17614319690372888063741565640026431525),(1057,9408843898519966613556),(1058,2535568626940742380267085696106549),(1060,3984965149811403989012),(1062,4362461216),(1064,567040920524285335530618921010),(1065,936859236700815493),(1066,5839003701),(1067,103912238186579),(1068,959377233696587923),(1069,1148557009174143191),(1070,572025879938302012),(1071,3837377668281373466665),(1072,8302034753246612160657),(1074,19275956037725488262696618093675855876),(1075,1135000024628928636),(1076,19275956037725488262696618095085256710),(1083,118211795378312),(1091,69826370871318),(1098,57180980633648),(1109,77078097784922305195507875),(1113,120960574554245),(1117,35738289045525),(1119,127554288427080),(1121,4362567712),(1122,532540),(1123,463922444504809545),(1124,69827377741886),(1125,8523849822),(1126,555360098730531145942281680220536676319298),(1127,4612208495363965493316),(1128,1148524020670759074),(1129,69825297276990),(1130,9408852908468268966048),(1131,1148536116574019782),(1132,468430990793293846),(1133,463922444504735766),(1134,64380760693730304969900069),(1135,69827176489022),(1136,8412530547011919970441),(1137,1153061708313116883),(1138,14295670947),(1139,8254898198),(1140,8523595798),(1141,734155464912838708),(1142,9445872501804441968788),(1143,4161183766),(1144,5838979125),(1145,1153061709319864540),(1146,116559172141143),(1147,1148539965200285846),(1148,572025879938170940),(1149,15436677225),(1150,126455917649972),(1151,959382182841196677),(1153,65894131933376791251583111),(1154,1148557007965921468),(1155,120960574963893),(1156,1148557008301686972),(1157,1148557007965921461),(1158,9408852909568585900192),(1159,572024230133956655),(1160,60480052396080),(1161,64987179143083960426365063),(1162,119989687954832939647385604),(1163,8707894651363880632489),(1164,74357498236005668642955430),(1165,1040449725517078678),(1166,69827377872990),(1167,9445881521099197178046),(1168,7933005284632488460420),(1169,1013427028241260745),(1170,66498779337624996866474116),(1171,7932775561465113878569),(1172,4685941425713019625513),(1173,1031448024156020871),(1174,69827176415297),(1175,9408852905719019782279),(1177,68725651431484),(1178,135802303979668),(1179,869296994543542434),(1180,7822288786995836600404),(1181,3557064724),(1182,900801844728102964),(1183,463926292795433001),(1184,1143996227424780340),(1185,69218419633349396719222920),(1186,262470492037476332793191841836),(1187,117110606307475),(1188,1153061706366836926),(1189,120960709206197),(1190,69825901084731),(1191,15302156393),(1192,8744279165676485640228),(1193,2353021983004031177069877174542342),(1194,77380587498735597725696160),(1195,1044947826982305928),(1196,105015844151461),(1197,69823350833184),(1198,67402300438974589299048468),(1199,98966851551284),(1200,116559037759552),(1201,117658549403712),(1202,1108003719122149526),(1203,4280113056093489889316),(1205,9335083949870273822884),(1206,1153060607593250925),(1207,1139534415481462938),(1208,522464290582978580),(1209,1153045210403151953),(1210,1148557008301629628),(1211,69825901346878),(1212,522468140014272531),(1213,1153045214564843713),(1215,8560158544446727987336),(1217,1153045214430617760),(1218,563017031415988277),(1219,68726255484988),(1220,9076816019291618558130),(1221,1013431976714698897),(1222,6308945939),(1223,125908377288837),(1224,69823350849574),(1225,869298093920936096),(1230,9445881522749001547998),(1231,32039670540121858879045636),(1232,4021858608821228085256),(1233,9298203974172413624516),(1234,9298226493818341236872),(1235,1139514621721690274),(1236,63775701377060),(1237,563005482785480745),(1238,37783211994028203464687652),(1240,9335097462319832735945),(1241,9335097462319832735908),(1242,9335160511064610136211),(1244,4161183782),(1245,3984965149814021595204),(1246,454899300049428518),(1247,1319612968828518444),(1248,69827377856604),(1249,69823350874150),(1250,9335160511064878760114),(1251,522468140014780469),(1252,3726683695789549985833),(1253,8412616123095850721344),(1254,35738288988192),(1255,887272904441110610),(1256,563017031415767085),(1257,97311141625888),(1258,38388007008285834059677745),(1259,4280099539246220197961),(1261,8412616116498780954676),(1262,563017029335531597),(1263,563013730800648260),(1264,58337607564899076342235246),(1265,554006529867948052),(1266,495453140528119846),(1267,4612208495363965493268),(1268,4538421519069932724292),(1269,869298644079460514),(1270,563000536661000252),(1271,6308945990),(1272,454910296977907782),(1273,99517749108884),(1274,5839003698),(1275,70126147164364328548991125),(1277,5839003686),(1278,9445881522749001547966),(1279,3557081110),(1280,117112081981461),(1281,8560320698775009263749),(1282,47833453846550),(1283,68727664844892),(1284,1108003719927218271),(1285,563013731270230067),(1286,8389304373),(1287,1031445275242299525),(1288,522464290046124082),(1289,68725181423666),(1290,4362510374),(1291,9371666646757148000272),(1292,671100122327326802),(1293,1108007568553975958),(1294,68727664451629),(1295,110512261300372),(1296,1044961022799618212),(1297,66498778860209895488528425),(1298,10134478898),(1299,118211795779732),(1303,68727664844860),(1304,77380661164111952570761376),(1306,77378373754332164943773841),(1309,77380661164111952100982929),(1310,1153060604975915181),(1311,69827176489054),(1312,68725181661237),(1313,32039412254173030471008283),(1314,170161456337575601869779096912309474443270),(1315,77380070868302693309612176),(1316,9076811512392852299974),(1317,1108009218089869510),(1318,3837377677628094578708),(1319,631417429234200762587020525716),(1320,869298644079460476),(1321,454910297112125460),(1322,68916151280401209981665300),(1323,495453140528439334),(1324,572025879938113596),(1325,69827377668156),(1326,563017030879117397),(1327,9335065917328211648672),(1328,633901470742785174533928779980),(1330,262460819671553603842240454660),(1331,8523538497),(1332,99517749002373),(1333,8523849815),(1334,77379554490089513994952849),(1335,572014334193483838),(1337,9445872500153832251552),(1338,69827377668149),(1339,1153061709319733421),(1340,9076870067985173766183),(1341,563007134804508708),(1342,1139516821281816738),(1343,10738647173),(1344,117111142907997),(1345,468414497984487432),(1346,9445872513899271258316),(1348,633901771608996313068376571972),(1351,69827377725500),(1352,936859236700323909),(1353,69827377684542),(1354,103366240837765),(1355,68725315903508),(1357,105014636109975),(1358,463918595878494230),(1359,9076843046387410083975),(1360,77380587377131808972079252),(1361,68725181661204),(1362,117112082825397),(1363,69827377815646),(1365,792729753027379335),(1366,77380661335254237378371750),(1367,124807187701924),(1368,2150098845719558045365482201071620),(1369,124806717800596),(1371,118211795779765),(1372,77380661420849018577494191),(1373,8117526758669507674244),(1374,130303671771268),(1375,9408911461862038347942),(1376,1013430327111630998),(1377,1148541614467629206),(1378,8781690636508180562086),(1379,3837283095438514528273),(1380,1153027620096704575),(1381,1153027618216861757),(1382,59378527240209),(1383,9408708777335999340706),(1384,1143993478645424169),(1385,1135012671898640556),(1386,1031423832416747653),(1387,1139534415078654100),(1388,8560329696077853819015),(1389,1148541614467727510),(1390,14362534021),(1392,77380661164108104280064160),(1393,633901768398830479986183807017),(1396,9408978994411810865312),(1397,869296994543485073),(1398,954842291477291049),(1399,1139534415078768788),(1401,68916815457832183499653268),(1403,959382179284066437),(1405,554006529867948068),(1406,1135033556780195901),(1408,8523538485),(1409,4026966036),(1410,99516809379987),(1411,1031423831812767891),(1412,69823350931488),(1413,959359089606967336),(1414,8523358261),(1415,15302557813),(1416,9445881507353221144751),(1417,8486403092793753395252),(1418,77380661434359819607212218),(1419,119989355976491107170304004),(1420,14942340133497879494722),(1421,1035926878865449012),(1422,9371972920119111884869),(1423,35738288914449),(1424,77380587534781988608811208),(1425,125356406022196),(1426,139653278580841),(1427,15302459497),(1428,138553766936681),(1429,125358553505876),(1430,16913301621),(1432,15302295669),(1433,633901773896644841369205645522),(1434,1157533419083047045),(1435,1024065),(1436,532533),(1437,454896551270432809),(1438,56630687735849),(1439,12012994582),(1440,959377233696596128),(1442,7047444454062500708488),(1443,103366241173637),(1444,4612172464368527310884),(1445,6087948019062310453316),(1446,56826191711672146827321412),(1447,130307430523045),(1448,9445872512250003554485),(1450,9445881522749001416894),(1451,131407076245671),(1452,65894390187793823386845316),(1453,869291495843684413),(1457,563013732343971899),(1458,35738154770464),(1459,7181500464),(1460,522468140417458196),(1461,5838979091),(1462,70126110207823587592184006),(1464,127008023060627),(1465,130307430523052),(1469,1026918033095172228),(1470,13221855373),(1471,4362469408),(1472,9408979012005607579810),(1474,122604070322238),(1475,468430992672604201),(1476,468430992873930793),(1477,7674777890300112208007),(1478,69823350775825),(1479,9445881522749269713084),(1480,1148536116574019785),(1481,626467786062473783474191409321),(1482,981897982156210240),(1483,8254898214),(1484,47832111587335),(1485,1144034165945630846),(1486,9408979023552426025150),(1487,8523595835),(1488,7181500496),(1489,57179973738535),(1490,572016533284118608),(1491,486445941139210276),(1493,138546250604604),(1494,990909030103220277),(1495,68727262240860),(1496,563013731673063483),(1497,3154427926),(1498,35737282281494),(1499,68727262117947),(1500,9408965508355497582782),(1501,468430992672415785),(1502,69827176046639),(1503,563007134804615245),(1504,1148557009039663292),(1505,628942456107956360326431809618),(1506,8523227183),(1507,1040453574143418569),(1508,3837251565841264443409),(1510,9445881507354093740192),(1511,27491079413798),(1512,631425591586592153365460287678),(1513,1026937826452086931),(1514,37783211994028203464949828),(1515,495453140528414767),(1516,468430992672219143),(1517,3837386693622905561120),(1519,3837386691975651647561),(1520,6644285462),(1521,32946955232168386186657838),(1522,12818202662),(1523,4280131071041889673284),(1524,69827176153135),(1525,4280113054993441464356),(1526,69217201747364633272197137),(1528,69825297129531),(1529,57181517660207),(1530,9445602264933595349041),(1531,1071983720276877513),(1533,4612235521360849674285),(1534,572025876515348512),(1535,4612172464368527114300),(1536,108312969494662),(1537,36876517584275186922176533),(1538,468396903785209861),(1539,1026940575633997924),(1540,55528894308372),(1541,1040449725718405270),(1543,118210788769887),(1544,118210788319255),(1545,118207567093831),(1547,69826370846779),(1548,9298167939327208341652),(1549,77380587633858430155210914),(1551,981902380337037398),(1552,522468140417458244),(1553,69825297129494),(1554,468430988847120392),(1555,4161232918),(1556,1044949476248707141),(1557,8560329699926614810760),(1558,8412674679794329354372),(1560,722988418814451728636589441028),(1561,1013429776953188487),(1562,486445939528638512),(1563,906210193905181372407999758382),(1564,7342691439533838475398),(1565,12617949347),(1566,138000857333908),(1567,9076798001593969074199),(1568,6678284360167790911561),(1569,7859209291242790887558),(1570,968391031363379333),(1571,70126110207819738898301060),(1572,74357498236005667501834374),(1573,1044949476249747589),(1575,9113718510239037694120),(1576,131407076245695),(1577,56631627259945),(1578,999917328064299046),(1579,8523395679379461947524),(1581,1067478469435760772),(1582,56629211316271),(1583,56628204453895),(1585,69823350849558),(1586,140202431144134),(1587,5922750837791199965689772211765252),(1588,563017030878896181),(1589,1076486768202145926),(1593,122607224676495),(1594,9335047913926496157736),(1595,110513066606725),(1596,76472859994752709356159124),(1597,4612154448318535573557),(1598,4612154448319676489788),(1599,3837377677628094857224),(1601,69825297104934),(1602,8744279165676485886020),(1603,15302197353),(1605,99516540919941),(1606,7785431311700773118084),(1607,6198763614035793461288),(1608,9297915687712309362728),(1609,4280135550448905371693),(1610,62871669742819887916654734),(1611,76473782525632612777050160),(1612,10738630791),(1613,454892702778163205),(1614,4612208486565724725284),(1615,37782953658532082238308398),(1616,8412674663849934520452),(1617,8412530547011919970436),(1618,572024227247915055),(1619,69826236964912),(1621,56826191711672146827321417),(1622,454914145604223049),(1623,1108003720128938134),(1624,69825297277007),(1625,1031445275377049801),(1626,572016533283807279),(1627,1031445275242807497),(1628,9408979023553500029150),(1629,522476937315917860),(1630,69827377872958),(1631,522469789684899860),(1632,56628204609558),(1633,69823350874134),(1634,495453138514878481),(1635,10133970997),(1636,120960574963845),(1637,887312492832915590),(1638,138554371571901),(1639,110512261218452),(1640,549493036313886773),(1641,1108007568822427783),(1642,125908377215123),(1645,4094124070),(1646,12684107808),(1647,8560329696078257004680),(1648,9408884439714182586569),(1650,1031427680908943508),(1651,8389140533),(1652,1013408883009814544),(1653,9445881514501254799550),(1654,7933032307332180639879),(1655,522453294460059668),(1656,46733606690866),(1657,5704785973),(1658,1040449725517054102),(1659,8449545644995674964101),(1660,4058752127208774099017),(1661,70126147096801536703266948),(1662,486445939729899537),(1663,572008835158884401),(1665,1108003719927685270),(1666,123708011364500),(1667,117112082899092),(1668,1148544913002610895),(1669,292768063391268881),(1670,69827377741889),(1671,1013427027905642644),(1672,1108007568553951367),(1673,130307430326444),(1674,69827377815614),(1675,609136020754357694537387278470),(1677,77380661420849021262217422),(1678,70428452293635046798360720),(1679,68723503702036),(1682,1139528917520589001),(1683,8560329692229227577479),(1684,810727106287247412),(1686,138003609215111),(1689,532497),(1690,14362910853),(1691,81919455436868),(1692,1031445275242733716),(1693,1031445275242733749),(1694,118209647952019),(1695,1148557008704381135),(1696,10133848102),(1697,7121280977100065587333),(1698,35738154827793),(1699,1144032512986611838),(1700,10805059644),(1701,1108007568822427798),(1702,110511657238663),(1703,12013199425),(1704,35738289086505),(1705,522450546083667988),(1706,87970997739655),(1707,8043721778971679006760),(1708,1008928926910283980),(1709,1139534415078768836),(1710,1148557009039925468),(1711,1148557009039925461),(1712,117110136520868),(1714,13221675141),(1715,9445872506202152755387),(1716,1144037465621381325),(1718,116560313360519),(1720,1035941177416278159),(1721,141304223744064),(1722,51682885287958),(1724,4280113054993777008708),(1725,17614360195767043513140630773060124676),(1726,139654017433777),(1727,8523301091694270054569),(1728,47834460635158),(1729,66498779337645340180627590),(1730,9408911461862038323398),(1732,1148538315932745878),(1733,314468809833471633322033012780),(1734,71335183677961894102401192),(1735,15089819494550180372486),(1736,1153045214429700129),(1737,51682885484566),(1738,631421661655170046654875451540),(1739,74357719601440902302277839),(1741,131407076245681),(1742,563000534513369133),(1743,70126147101307335890870441),(1744,12027736547755672788998),(1746,5838782483),(1747,69825901322327),(1748,8389140542),(1750,8523358268),(1751,14905446628856040955950),(1752,563007134804705316),(1753,959377234502000809),(1755,5172633493308279806085889004290070),(1757,116010624778388),(1758,11207893045),(1759,1031430430090764457),(1760,1548353),(1761,1139534415213011125),(1762,9335065932723052249140),(1764,1031442526463664276),(1765,118209648001171),(1767,633902376145346312359803166742),(1769,1153045212618539184),(1770,123708011348104),(1771,9408884439712303276198),(1772,122060220457095),(1773,1040471),(1774,959376683940782227),(1775,122060220211335),(1776,19275915559573569869821917159032733732),(1777,1040455223679312073),(1778,1013427027099844741),(1780,69826370846742),(1781,1153061707239112815),(1782,2576128491667288936085707345477676),(1783,1040457421158785193),(1784,32039854985043497655476256),(1785,1144037465621504206),(1786,262463237744553761983627837444),(1788,8412679160296561352741),(1790,761198506106298407),(1791,19275834343267866352692088810019897350),(1792,123159933731020),(1794,515045625780947563244552454289),(1795,495453140527947798),(1796,454892702778335252),(1797,98967321649204),(1799,77077322904560024413290656),(1800,999917325514866823),(1801,999917328266281095),(1802,549710364806472495737670254724),(1803,77077839584549018143350918),(1804,2576175536713549185944262510354485),(1805,572024230133956687),(1806,1062975419631083653),(1807,105565801316527),(1808,114906213711920),(1809,8560329705974398263431),(1810,1067476821644779680),(1811,7181180969),(1812,126455716831366),(1813,2576140874392338474293128824471596),(1814,120960574890117),(1815,8117526773515532419205),(1817,6087948019062444695620),(1821,8389042196),(1822,10738622600),(1823,1139534415213011077),(1825,117111143235765),(1826,117110606307488),(1827,9076870068535266394247),(1828,69823915560818241636016264),(1829,3394583752918373408805),(1830,56628070391816),(1831,3837283098737250934825),(1832,5704745013),(1833,2150190453584585906418744278794244),(1834,3837377684775725506565),(1835,8523137046),(1836,9999712309),(1837,17614096554155175573891340048665821190),(1838,549502932790951955),(1839,572014332650053680),(1840,1013431976714641553),(1841,14647012054643396198404),(1843,35738289143849),(1844,56631157776425),(1845,563013732344258651),(1846,563013732343963701),(1848,1819512526996881452),(1849,2150158270771006118243477641109550),(1850,563006585048834121),(1851,9298064316948259307644),(1852,35738289143853),(1853,68723839320109),(1854,108307734503444),(1855,262473513614020486333089488900),(1856,262474118076930293647676858374),(1857,4612235521360984342605),(1858,468426593351049284),(1859,563013732344012859),(1860,2400521),(1861,572008284329328688),(1863,454889953395261476),(1865,468400752277233669),(1866,941309501624598596),(1867,631419243951127285784712102050),(1868,59380607868999),(1869,1139534413736353968),(1871,69825297104943),(1872,2576128482901506729126833940480006),(1873,10738647061),(1874,3837197511650619736100),(1875,35738154827823),(1876,69825901346881),(1877,5354813651073422274213364413546500),(1878,1783483730447704105),(1879,797194311400980488),(1881,9408979014204631015586),(1882,4058562946884010631206),(1883,5192928284428645743144262272819362),(1884,46732801286149),(1885,9445881522749001294014),(1886,74357498236005667501695111),(1887,125359359328361),(1889,13423149161),(1890,141304359002176),(1891,797212457570738214),(1892,29140078370836),(1893,6912925781),(1894,126455112343654),(1895,76473081517817778801025186),(1896,139649252049001),(1899,15302656105),(1900,307042076661112990063823175724),(1902,981897982156275784),(1903,15436906601),(1904,6778708053),(1906,864796144500637868),(1907,122406875511274444941312006),(1909,3837251556495415623687),(1910,68727664771132),(1914,9445872513899808006341),(1916,1013429776953188485),(1917,463897152650002468),(1918,9445881507353221210272),(1923,1031441426616492201),(1924,954878033323925636),(1925,69826371108929),(1926,65894316409824727669407808),(1927,9408979015305954599074),(1928,8560329707623531749545),(1930,990909029164556421),(1931,486444288650321940),(1932,9335065932723455115348),(1933,1040457422299799716),(1935,57179973722149),(1936,8560302672830822645896),(1937,8560329707623531487365),(1938,1067474072261771469),(1939,1819512527936528430),(1940,32038969464754120205443078),(1941,74357461319990176701268134),(1943,1031444175731146949),(1944,2150150837085292667578302660231172),(1945,7674732831760427630725),(1946,609136323133350497794323972231),(1948,139654956744791),(1949,123159597719686),(1950,8523358249),(1952,1008927277105954950),(1953,76472860116356498109776032),(1954,1076480171736342663),(1955,55529364168745),(1957,55528894382085),(1959,56628405936150),(1961,846776247694762153),(1962,17047216301),(1964,12886466733),(1968,117110606307506),(1970,139101174407331),(1973,1148541614803255489),(1977,1153045214430617793),(1978,9445872500154369171649),(1980,126458869915687),(1981,1008885486267473929),(1982,65894242622850078675615876),(1984,56630687899713),(1985,486445939729702929),(1987,262469584605138265085242023957),(1990,2150187977402091431328198667976710),(1992,139651399532649),(1994,1035953271506542656),(1995,1035937878343753792),(1996,65894242622850079749456006),(1997,126456722956352),(1998,125357211328576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6c052855f02f1 0x2643f986570402 0x4c00680170fba 0x162a00dc01b0da2) (w 0x288204cc7210ace 0x16e4324817b02ea 0x806742894482f3 0x5e2101c3450da1)) (q (w 0x5e60bd817503fa 0x196c3168f2f0b79 0x107445541fd8ce2 0x192c0fe44c38846) (w 0x1e720fec17b02ea 0xcc460b454d8036 0xe2c31a88ce8b8b 0x172c1e685c88caf))) (q (q (w 0x3c6c47a882c879b 0x279a416c1750c16 0x159c50d48a18d4a 0x80c06387c69157) (w 0x5e44a742038542 0xa8447541798bc6 0x80c3f787d50a66 0x3bb4293894a8f8f)) (q (w 0x1afc10182e50fde 0x1f1c25886bd05b2 0x5c006854c85b3 0x1e4a16cc2d90026) (w 0x80c0bc800311ca 0x80e0098017001a 0x80c3cd82d91875 0x80e0098017001a)))) (q (q (q (w 0x14cc16cc9331545 0x1fcc3908bcc8a9b 0x28bc37486c10a4e 0x1f1e35487dd0c5e) (w 0x1f443df86bd01ad 0x17b430186050fca 0x1ea23e8c17b02ee 0x1a94360832713aa)) (q (w 0x1b8c15f86e0919f 0x1aac3f487cb145e 0x1fcc36082030f9a 0x5c006856f0fde) (w 0x80c3e683030026 0x5c006856f0fde 0x130c0fe42bf8026 0x7f6338862f0fc2))) (q (q (w 0x10ae29e85370855 0x3dac21585690b15 0x3caa261c1650e42 0x1f860bd817708da) (w 0xf9c2f0864b03f9 0x1ae426184830fc2 0x594285801b0fca 0x1f740bd817702f2)) (q (w 0x342b787ef09be 0xafc3688013002e 0x178c30188be82ef 0x5de0bb87d50006) (w 0x80c3e68a0d0fdd 0x2940098017001a 0x4c3ee81770f36 0x1f543688017001a))))) (q (q (q (q (w 0x161c3f0842a82f3 0x6c0b280990fca 0x159c0bc86d10e42 0x5dc3cd87dd0d76) (w 0x5e60098017001a 0x286c0bdc0fb0625 0x386426341fd83b6 0x13f452283790946)) (q (w 0x23bc07d810301fa 0x232c19c85570abe 0x1fa43e5882d0f1e 0x7f43ea828f0d82) (w 0x1fcc0ed86ab0d7a 0x5c00680130f36 0x281c70d8e18857f 0xafc3c2862f0f8e))) (q (q (w 0x1af436081fd0faa 0x59405287e50fde 0x1f743f487cb0036 0x1e6c3e882030f9a) (w 0x340bc87f302ee 0x168a0bbc013002e 0x5e6343852712da 0x5dc36841fd899e)) (q (w 0x5dc2b3850882ef 0x106c2108e010d76 0x1b7a101c177084e 0x30446f442bf8c6a) (w 0x195a189c64d12ee 0x308c3cc43e78a5e 0xe0c27f80fb0406 0x10ae2a88177070a)))) (q (q (q (w 0x10ac35e89770f39 0x10ae10187990aa2 0x1a1416280fb09f5 0x10ac0bb838311be) (w 0x1af43ce82030f32 0xcb40bb842b0a12 0x281a215c2030f32 0x1dac1e644c38d82)) (q (w 0xdbc4ac83748a17 0x17dc4d18c068da3 0x1af4284478f8bc6 0x23242a88d150f3a) (w 0x1f1e19c81770f2e 0x108421580a51729 0x1f1c0bb841b084e 0x109c210841b1c02))) (q (q (w 0x80c3cc47c782ee 0x278c15242038f8e 0x1ac409580db0606 0x36c54042a58f26) (w 0x18bc0c28f171692 0xc3c982a50f0a 0x307c1c283810c0a 0x109c20d84210406)) (q (w 0x307c2b7879702ee 0x109c20d84210406 0x10842138edd02ee 0x2bea152c1770836) (w 0x1ad450e83010316 0x1b0c29a87608f8f 0x28bc16586710316 0x18bc35a8cbb1cda)))))) (q (q (q (q (q (w 0xe1449246b58606 0x15bc2a547cb82ee 0x10842138203183e 0x1f2e3e581770836) (w 0x178c30886b50f09 0x234204840d0906 0xddc3e58d5b0f2e 0x3b741c283830702)) (q (w 0x106c21082a50f06 0x10321bbc177084e 0xddc3ce860f011a 0x109c76e83830702) (w 0x1e0c0bb841b0842 0x1e3c00142a5854a 0x1e4c60f8381070e 0x106c21382030c4e))) (q (q (w 0xa9615281770842 0x1e4a1bbc5e30005 0x15bc3c78003154a 0x307c1c28381070e) (w 0x106c21084270406 0xa9615287cd02ee 0x251235ac38f1089 0x14b41788305121e)) (q (w 0xe1426a47858a6a 0xa9430180030f26 0x106c2108203183e 0x1e3e0bb8381084e) (w 0x1f343c785271309 0x1a941c28381154a 0x1e5c30180030f26 0x10841018c1f0ade)))) (q (q (q (w 0xa940bb84270836 0x301c31285bc8f1f 0xc0c165862d0c5e 0x1e5c3528381070e) (w 0x10841018c1f0ade 0x1a140bb84270836 0x2a943e646258f1e 0x1e4c1c283810c4a)) (q (w 0x307c15286030006 0x109c20d84210406 0x149c26a462582ee 0x180c00187930c4a) (w 0xe141018c1f054a 0x109c1c084210836 0x1594688420382ee 0x106e2b08d10854b))) (q (q (w 0x13a2213c1651219 0x1c7406846258d06 0x102e24b840a8f1f 0x1e4e20387df1345) (w 0x1b823e5c3050dc1 0x9ae182826b1342 0x1f46341867913ad 0xe1a3efc0f309b1)) (q (w 0x13f4688810b131e 0x28ba1c3c69d0d22 0x1b044e08e1b0f0a 0x3c43cd47858c5e) (w 0x14cc62047e181d6 0x20403b879a8fd3 0x1ec041879a905b 0x33c40738970908b))))) (q (q (q (q (w 0x23ae5058b3a917f 0x2e6a139c2731a89 0x131a47ac4930932 0x3c523aec6b30eba) (w 0xe9467d4901807e 0x9d477d490d8256 0x24042938c9c921f 0x2502492c6ab02fa)) (q (w 0x36c0be89319276 0x24c606d8930929f 0x2bbc4accb371181 0x25a644584b1129e) (w 0x351c4b48d051081 0x253c25884d9007e 0x3cba4a7c8a51116 0x315c27f851308ea))) (q (q (w 0x13ea23ac6bd0962 0x31224b4c47708f6 0xf7c524496d9d7a 0x14dc007497d8d7a) (w 0x23ba480c9010a7a 0x12d40774981863a 0x2616177831681df 0x263e18286370595)) (q (w 0xac46082fd1185 0x2656445894f1132 0x2652113c22716f9 0xec3de499582b6) (w 0x20a418189a8932f 0x287c64c810f1bba 0xac46086a502fa 0x59408e81651132)))) (q (q (q (w 0x253c445817d1262 0x24c645289951082 0x2e6c47a827f1c09 0x335429e8537011e) (w 0xc43cc8abb034e 0x375464c822513d6 0x1fcc41489411c8a 0x22940b2888b1262)) (q (w 0xdaa0d3c9951082 0x7fc10e82250686 0xa840b281a503f6 0x6941818924834b) (w 0x69c44c802b1182 0x26544208931114a 0x46a0d2c88b129e 0x69e03281cd1a82))) (q (q (w 0x3512112c42f0739 0x15846a5434385fa 0x10be1d387de873b 0x387420884951349) (w 0x57468547998752 0x1fce08584fe8fbf 0x23d620c84230a95 0x3a492c46f0941)) (q (w 0x1b2498cb5907a6 0x65c06b87cd136a 0x165406c8e230d7a 0x178c5918e0b11fa) (w 0x11bc221835c81af 0xeac68741978a26 0x1264249835c8757 0x253e523871288df))))))) (q (q (q (q (q (q (w 0x1f324cac6530a51 0x1d524ccc10d0216 0x110c24f450b8a16 0x2c6c2ae891c9337) (w 0x157626f84e5104e 0x329a4d0c2810351 0x157c64f894517f6 0x2a9c19d83330aae)) (q (w 0x1b043528cbd1d06 0x1fd42fa88231026 0x209a4d2cb1b1042 0x157440d89a5014a) (w 0x26960388e4c8abb 0x32ea4d7c3330a51 0x1a9c3198ca70422 0xf643f88820936b))) (q (q (w 0x366c1b649b78776 0xa5418b49d58e26 0x27664a4858a93af 0xd723e8c7d114b9) (w 0x279e289853d0ad2 0x27e6303826d0ced 0x1a8a2bcc57906b9 0x32406684fd0a3a)) (q (w 0x11d406986a2819b 0x33426b84d90a2e 0x3362ca86bd0962 0x101a23ac603102d) (w 0x23f45e383d9032e 0x178c23a83a51966 0x2c06644079646 0xf944cc84fe819b)))) (q (q (q (w 0x23da28ec6bd0f9a 0x334c1f448439086 0x34a44144a0b98ca 0x29437584931022) (w 0x207423884e5032e 0x1bac6e2881c8dd7 0xd0a510c5490dd7 0x3e450f434384f2)) (q (w 0x2343cc8e3d1453 0x1bac23a8e0b1646 0x2886510857d0bc6 0x28ae2478de306b9) (w 0x2c8c1d285951345 0x11d437584430bc6 0x2072510c8fd1442 0x28b6221835d091e))) (q (q (w 0x28b651685371039 0x13e2519ce1d103d 0x28ac1ec85450a2a 0x2064001881b0d7a) (w 0x1bac2218197145a 0x265c72445459442 0xc5c16349978102 0x1d5a515c68b0952)) (q (w 0x37c39c83171766 0x1fd40348a2b1546 0x27c41fc881f132e 0x2cdc4088bb7131e) (w 0x3ec4cc83bb003a 0x206c35e8d4b09f2 0x14dc28a88190006 0x208c409835d093e))))) (q (q (q (q (w 0x110c0cb85270906 0x1bac4138a210d4a 0x265e2be8545102e 0x19dc2d08781103d) (w 0x9dc03881d91506 0x9c43d045a18fea 0x1a0436186c504ce 0x1e863178a070cee)) (q (w 0x1af44148a6b1035 0x165430685d71b0a 0x208c40987a1103e 0x11b423884570906) (w 0x1e942d084930f4a 0x149c24189970926 0x205c37588271442 0x6d22a2c81d0a8a))) (q (q (w 0x100c27d45a18d7a 0xe1c07989a31332 0x110c0cb83a51b92 0x1cac07984ae870f) (w 0x1aec4218d1b1332 0x207c3178ba51052 0x120c250808b070e 0x1bac4138443032e)) (q (w 0x12c42a288211442 0x32f21c3c5170846 0x20a4257c3391636 0x265e19c8cbc8f43) (w 0x15723d0cc650f41 0x2044316862f1466 0x346c4148b37174a 0x13de41084f71332)))) (q (q (q (w 0x18b42db862f103d 0x352c41486911382 0xe1c2a446919086 0x1bac22187c31262) (w 0xe1c2bd84f6870f 0x100c28b85150d22 0x1f0c236893107fa 0x110c0cb85270906)) (q (w 0x151451086eb104e 0x123c3d0835c870f 0x209c2a283870886 0x38421c3c81d0dd6) (w 0x20421fec4391ada 0xb9417e831d06e2 0x31944148a8f1a2a 0x1d8433a825b07fa))) (q (q (w 0x206432b8bb7131e 0x120c40985050a6e 0x288435281970a4e 0x15144108387102e) (w 0x15f42bd86eb104e 0x100e47188d687fb 0x19d418e8bf51021 0x2c6c68a82e5198a)) (q (w 0x1e942018829151e 0xd74237870f08e2 0x120c2bd857d07fa 0x288422181970a4e) (w 0x15144108387102e 0x12720cbc6eb104e 0xe1c221819711ea 0x215c51841978dd6)))))) (q (q (q (q (q (w 0x1c408387f5153a 0x1e9440b8b1307f2 0x14dc1ae846f091e 0x120c3e1857b0afa) (w 0xc40c84430a4e 0x209c51081971036 0x20442a288210dd6 0xd0c3d24387903a)) (q (w 0x207429b83fd88de 0xc40c86eb104e 0xe1c51081971036 0x19d41338dec870f) (w 0x2edc3d28a3f0c6a 0x207429b846f1636 0x1b0454789c10436 0xc40c83871052))) (q (q (w 0x151441081971036 0x1bac41386a51442 0x149c24188231026 0x11c42368402832f) (w 0xe1e193870284cf 0x29ba21cc59108d5 0x2f6462f449d864e 0x35e06b84e489ef)) (q (w 0x14563258bf71635 0x145e35d8eb31d75 0x151638f86bb1d6d 0x15f640880a509c9) (w 0x207228bc71f0a2d 0x36410146578afa 0x17406982090d23 0xd7425b8d890d46)))) (q (q (q (w 0x182c2ee865b1362 0x1aec1ec8bf70b2a 0x2072104c6cd09ca 0x192c28a882910b6) (w 0xeec2e4451589ca 0x55c58f8ce88dd7 0xc7462885a70e1f 0x207442d847d0e3a)) (q (w 0x826104865709ca 0x165430582510bb9 0x198c33386bd07b2 0x198e03e84088b4f) (w 0xeec1ec849d1041 0x13ec07d8886893b 0x3c2c2a8849d0f43 0x195c28a82091052))) (q (q (w 0x1392104c0d709ca 0x13944db85510f42 0x12767858209103e 0x168c3fa83951079) (w 0x37845f1860f1032 0x1a0436385db1816 0x2fc449681ab01f6 0x208c4098c831846)) (q (w 0x194c32a864b103e 0x139424e8b1b07b2 0x82459880d7064e 0x8261ec84fa81af) (w 0x1544272849d1636 0x6ac323451581ae 0x145407d86578592 0x192c19380d70aa2))))) (q (q (q (q (w 0x139424e8b1b07b2 0x1276600840c81af 0x9d43fa860f03da 0x6ac0ad835304b6) (w 0x43404283250592 0x13941ec8b711332 0xa5c6fa451581f6 0xb2416281b9052a)) (q (w 0x56c1a9826f04ca 0x204c4cc801d064a 0x208407d84e51046 0x112c77a45158a2a) (w 0x32323d0c4ef0812 0x95460d483d810a 0x11f438e85011b8a 0x13943e1881d10b6))) (q (q (w 0x145406b88290d9a 0x145614a82d481af 0x35e40e80d70af9 0x1c122bec4191ad1) (w 0xf441fb484393d2 0xfec02483d090af 0x257c06748e387e6 0x8ac04b49b1868a)) (q (w 0x7c44d081ee936f 0x205c7888a289343 0x178c4d088fd0c06 0x26c403d80090022) (w 0x26c608681209343 0x27a62c581970b0d 0x128c5178579103d 0x158c2b484e70d06)))) (q (q (q (w 0x28c417289e90aa2 0x3ec53588290e42 0x209c40e88190242 0x26c440d84e50006) (w 0x1f0e03d87c31342 0x257a4d0c33912ed 0x33d23e1c7c3068a 0x257c08e4a0787ca)) (q (w 0x3b45778827166e 0x3cc57b4a218f9a 0x28862588a211453 0x2bda516cb371021) (w 0x12c451089990226 0x249c2ae88109443 0x1ec50387f51042 0x15762588a21021a))) (q (q (w 0x27a441387211459 0x159c4cc81151c7e 0x12c42ae882915b6 0x1c844f4455d903a) (w 0x3cc4af8122924f 0x15762ae8999166e 0x15744138e3f1039 0x534532455d9332)) (q (w 0x12c456d881c9333 0x1bac27d4a218aba 0x28ce35e84fc8dd7 0x232c65e85511636) (w 0x20a42ae84b10672 0x29440e4a379442 0x28e651b88271022 0xcb45378c131d51)))))))) (q (q (q (q (q (q (q (w 0x2bbc076851d1042 0x209c51c881d1c7e 0x12c45108829146e 0xd72203c4070aba) (w 0x30e4292451d8a7a 0x15941ae455d89aa 0x84c1a9435d8ac2 0x2176352885c8427)) (q (w 0x2672510c6d31a35 0x1b3438a8c1b04aa 0x147629b851c946f 0x28e632681e10e05) (w 0x9543334a45864e 0x29262fc8cc4948f 0xe601c844d0769 0xe3c317873d14a5))) (q (q (w 0x2dc41ec849c889b 0x1a0427b8574893b 0x2c0c06e86e30dd2 0xc0c14786a50bda) (w 0x1cf62ca86188dd3 0x262201bc03708a9 0xbf441844558976 0x262625b89c48977)) (q (w 0x68c00783af12d5 0x68c1d785bc92d7 0x203429986de938b 0x298e2a186f694bb) (w 0x200216cc2fd05b1 0x20fa532c7ff0442 0x2d92538c2f50606 0x3cbc2db4a8185fa)))) (q (q (q (w 0x206c5098896950f 0x39ac4a24a1390fa 0x1c0a545cd0d196a 0x1b04634834d0cd6) (w 0x3cc2104a8d85ee 0x14f43bf4a9981da 0x376c4454aa98a6e 0x12f632284bc956b)) (q (w 0x22aa322c17711a1 0x190464b48ab8d76 0x207c5f1884295bf 0x25141378adf13b6) (w 0x195432986bf0d8e 0x10b419687070e0a 0x15941ae8bf11b8a 0x206440988230aa2))) (q (q (w 0x1b821aec407040a 0x207e17d834d042a 0x3c62421c5ed1d99 0x14fc1a54adf8a7e) (w 0x2b963068f228697 0x1e3a573c7211621 0x7fc6a1478f8ac6 0x18867b2862095e3)) (q (w 0x3d4a57ac1771d9d 0x18447884af7861e 0x104e0ba841295f3 0x39b204cc1650131) (w 0x12dc20d4afb8d62 0x1fce25c87f28837 0x31fa133c56d04cd 0x187431f4aff8bfa))))) (q (q (q (q (w 0x16b635885ac8c7f 0x2e4a201c56d0805 0x17d43bd4b1195f2 0x2cbe2fb8c7c9627) (w 0x2c5a3aec38f0eb9 0x1ab4475437b86f6 0x1e66043879891d7 0x1e823c2c5f70f09)) (q (w 0x181c31c47a18d32 0x15d635885748c73 0x1e02515c37d1455 0x181c5f647818392) (w 0x22643d48832962f 0x167e2cf86909663 0x80c02f8e7d0819 0x1a4606d80030bc6))) (q (q (w 0x1e645948a411645 0x48471e81230d22 0x178c2528221011a 0x2032348c1650006) (w 0x382c50687998c0a 0x1a4600182210d22 0x312435c8a6b1da1 0x472520c5e30022)) (q (w 0xf7410180eb0cda 0x19b600188430776 0x16541108a410f31 0x29060018c871086) (w 0x29041018d371931 0x165433687930712 0x178c1108c871086 0xa74101466d8006)))) (q (q (q (w 0x287c4a18e3d1dbe 0x1a4463b866d011a 0x5dc00184bf02ca 0x1a462f688b48cdb) (w 0x29063a98be90ead 0xeec3c9838913bd 0x178c25282211b02 0x1e6408386a90006)) (q (w 0x210c64385950442 0x33cc41f47938006 0x13a407d8cce93bf 0x131c1c4840d0776) (w 0x129454b853301b6 0x23435480030bc6 0x177c2cf44e98f26 0x1a444ef88270336))) (q (q (w 0x19b400184e91652 0x82a274c7930442 0x180c43c420b8c3a 0x11d44e78dee8b3f) (w 0x23ec5938ec3141a 0x3c101466d8a66 0x884336859e8d23 0x13a400184a50d52)) (q (w 0x217410c89a889d3 0x2b4a10cc6a50602 0x884440466d83f6 0x20ca4e7c88f0f27) (w 0x74a4efc83109d2 0x4343e44ad3979e 0xb3c1624b298216 0x182c48c4b3b85a2)))))) (q (q (q (q (q (w 0x344248cc6bd0b2a 0x220a5a1c6bb0ace 0x4825a9c2210056 0x15942c24b5980aa) (w 0x2d4c4484b5d8926 0xafe21b82be96a7 0x2d7e406802b0ffd 0x173e11c82410b9d)) (q (w 0x8961fc822507ed 0x2d8644484e9112d 0xa3c1628acb0551 0x2dbe133858a9597) (w 0x2dd62c384430b15 0x29120b6c16302d9 0x289a522c5f10366 0x6cc46c4b778762))) (q (q (w 0x14dc65b4b798bea 0x24dc0f54b838966 0x26a25c9c19b1b7e 0x372c5b04ba58d56) (w 0x23408a88671bba 0x1ee40ab82e096c3 0x59441f81631753 0x1e5a5d9c0f10246)) (q (w 0x228a5e3c0f101d6 0xc5c4c84bcb89d2 0xe861d0840a979b 0x2222205c0851ced) (w 0xf2e41f8bcb0796 0xf2c2d48b611ba9 0x16a25e7cbcb1112 0x22245e783cb1a0a)))) (q (q (q (w 0x341445143cb9796 0x2f760b288a2979f 0x3cbc249809f0171 0x9fc5be88a30a6e) (w 0x1e5c0478abb01de 0x1fbc38c88e114d2 0x32641e58bcf09be 0x2224722830f14a2)) (q (w 0x2e65ee81231796 0x238651486a114d1 0x216463b8c990f2d 0x2f2c4448bdd0172) (w 0x370472240b98796 0x24ea528cbcb1112 0x29a635589a91e52 0x2df604080770f2d))) (q (q (w 0x2f3e086810b0f2d 0x2fb62598537120d 0x225c1d683cb1945 0x19fc1d5894b09ba) (w 0x1ee233fc0f50a7a 0x294443c81631792 0x5f42a7880d0f32 0x35844f983cb107e)) (q (w 0x1a8407a84dd0172 0x228c4a58897120e 0x24a41dd8c5493e7 0x2fbe19289cc9793) (w 0x20fc0ad883f101a 0x1c8452789d897eb 0x1fbc2b48bf502ca 0x2fb433f86e701ea))))) (q (q (q (q (w 0x294441f49d99146 0x23845e788970172 0x2e607a811d0246 0x58c41f8b8d0f71) (w 0x276446080b902ca 0x20fa05cc8a3101a 0x11446b49d99612 0xb6c4ec88c10d76)) (q (w 0x1fbc0b2857f0cda 0x15940b687b902b2 0x11617283cb112e 0x11408e8b610245) (w 0x12c42b283e11996 0x2e41e58897156e 0x2fb433f86e713e6 0x36ea022c0f51146))) (q (q (w 0x2e607a8a290062 0xb241628297062d 0x2034462826905d2 0x56c19288631172) (w 0xb6e5d988a284d3 0x2f2c44b8bcf010a 0x5a21e5c0451112 0x2c14433457f8162)) (q (w 0x45416d467f823e 0x2f2c44b867f179e 0x219a16dc0451112 0x225c16d81231b96) (w 0xb6e02288891796 0x5b408e8ba9107d 0x6645e788a31a0a 0x22245e5889705b6)))) (q (q (q (w 0xeec537416d808a 0x1ee216dc55109f6 0x5940b1883f05c2 0x2f3c09081571146) (w 0x5b4075886701e2 0x1144448bcb112e 0x129c254837882db 0xfe2170c4cf0992)) (q (w 0x1a0c243870908c2 0x1ee426482e10672 0x377c5be80db0aa2 0x21e4090811d00ca) (w 0x5b43cc86a91172 0x43402180111182 0x1144448bcb112e 0x19fe0868d4c890f))) (q (q (w 0xe3c1c88c3107a1 0x1d1c3b58ac707f2 0x4dc0aa47098ee2 0xfe438484630156) (w 0x14c429581590916 0x1ee46ef85510672 0x121c090806516fa 0x218c45c867f10f2)) (q (w 0x5b43cc880d0542 0x43402180111182 0x1144448bcb112e 0x4de49488b48157) (w 0x246c35e83d90c85 0x6ac0d9864b116a 0x4da0aacc830e0e 0x154427d83bb07b2))))))) (q (q (q (q (q (q (w 0x2f2c44b83cb02aa 0x22240b6880d0f32 0x1ee209bc327008a 0x2041fc81558916) (w 0x315c078811b00ca 0x13ec1dd8929116a 0x20345e588970fde 0x114444816d0f32)) (q (w 0x2fc5be815482b3 0xfe41fb845d06f2 0x13fa0aac8b900ca 0xeec1e5c5e10d3a) (w 0x22d435e811b02aa 0x12c0d581b30c96 0x308c64187070d8e 0x225c0ac85510e0a))) (q (q (w 0x1e640558bc71796 0x114444816d101a 0x230409b8879064e 0x55600e8268826f) (w 0x225c09b80fb179e 0x114444816d1796 0x1cec46688ac826f 0xa5c0d88ad506f2)) (q (w 0xb2414686890d16 0xce42af8557058a 0x2f3c205801d10f2 0x34140918dcb01f6) (w 0x225c43188b91146 0x1e640558bc71796 0x1aa40b6880d1182 0x4dc41f80451112)))) (q (q (q (w 0x47407d88e8826f 0x2ac5e388c1026e 0x19fc6e587968157 0x22245e5889718ee) (w 0x12e456d4137808a 0x55441f41598216 0x293c4a4899a82ab 0x109c39080991916)) (q (w 0x4345e78bc702aa 0x159c0b687ef01f6 0x2f2c44b80ab1146 0x5560228889026e) (w 0x159c1f08bc70239 0x225c05588a302aa 0x9a602288891796 0x23c57f89c51159))) (q (q (w 0x46c708806516fa 0x4dc43c815902da 0x2b0c1dd8adb0d3a 0xe7413486e71c4a) (w 0x2ac2b386bb02aa 0x1144448bcb112e 0x2d645e341379146 0x2ac0aa8ac3026e)) (q (w 0x1144448bcb112e 0xc943ef40459146 0x58c58f87b88157 0x20fc192804502ae) (w 0x1160228bdd1146 0x142a09bc3d7081d 0x179c5f341558642 0x10f44cf416d8d4e))))) (q (q (q (q (w 0x9a61c784cf14a6 0x1a1c31d8e55133d 0x14cc170440b8c02 0x91c144443d8d52) (w 0x1c8c74d836f147a 0x1b7a22ec6210622 0x22643608cbd0cd2 0x225c29988990672)) (q (w 0x20cc446896308ba 0x117607a887d0d52 0x2074408895f124d 0x1e61ee807888c7) (w 0xb12243c38914f5 0xeb426e450b940a 0x180622285be875b 0x1886332872f0e35))) (q (q (w 0x175628185d50e35 0x173231dc551154d 0x128c34382c7187e 0xc8c39b45cd8d16) (w 0x199659b88268c87 0xcc636483310a29 0x2af228ac63713f1 0x17d45e4422f845e)) (q (w 0x2902373c3270366 0xc142af855707ce 0x205c54788c905e2 0x14cc36088131046) (w 0x3dcc05647098672 0x2b640e8721084e 0x20640cb84b309ad 0xff440e881b09d2)))) (q (q (q (w 0x137422080ad1022 0x207440d84e91032 0xff60cb84e5104e 0x139441380ad1459) (w 0xcbc18b40ad832e 0x75c28a8d930046 0x41c0388ac704ee 0x1f0c2a887f5131a)) (q (w 0x1e941a1881108c6 0x125424c881708ea 0x3b407987cd015a 0x2064409882307fa) (w 0x209c40e881b09d2 0x1992056c48309ca 0x279c46a419789ca 0x2074390816713d2))) (q (q (w 0xff40cb881087fb 0x206c2748819015a 0x34cc3d24197903a 0x2b47b54197832e) (w 0x2b640e81971022 0x2b428e856908c5 0x206c2748819032e 0x118a056c829103a)) (q (w 0x20a40568567166e 0x108c5104197903a 0x207405280ac87fb 0x27a2231c197104e) (w 0x159c23188110f0e 0x2b40cb88270e3a 0x2c6a056c829103a 0xd74193864b0cae)))))) (q (q (q (q (q (w 0x20740528811110e 0x35c23a80ad09ca 0xd7427d4197904e 0x11d405684e5103a) (w 0x65c07d882701ae 0x65c0528810832f 0x65e40e882709ca 0x13ec0d580fb1cad)) (q (w 0x76c32580ad0c8e 0x65a231c197015a 0x118c40d80ad14d6 0x65c4cb80ac88c7) (w 0x2b40cb84af08c6 0x2b4549881a832f 0xf64384881888c7 0x2b40cb8463080e))) (q (q (w 0x118e05683390d4a 0x2e0c2bc84b50f99 0x206c274881915ca 0x2c8c1ec83d507ba) (w 0x65c40e8e0b08ea 0x122c674858487ab 0x65c1ef8dc50906 0x2b4052881106ba)) (q (w 0xf5427280d7102e 0x11d640e8463104e 0x29440883270e1d 0x118c413881d09ca) (w 0x18342db44af815a 0x127c3c084450fea 0x276c2ca83890f4a 0x16141dd847507e6)))) (q (q (q (w 0x294408835d095e 0x205c05684071032 0xf7c6e283d501ae 0x118c413819709ca) (w 0x1eac4c4451d903a 0x161428e846f12de 0xfcc4ed8595095e 0x294408835d08ea)) (q (w 0x1af41ef88191b8a 0x35c2728817080e 0x20741ea8463104e 0x35e0cb83bb015a) (w 0x1a041aec3390e05 0x20840cb83bb0b92 0x35c47e80ad1636 0x35e23c8d70815b))) (q (q (w 0x2d1405d8447012d 0x1b2a05dc1fb04fe 0x21b428283dd0c16 0x193421e8c9f1122) (w 0x212c44986530caa 0xd20cbc04310fa 0x21b40908e6100ae 0x120c22e843d105a)) (q (w 0x1c0433a8551112a 0x224c3c2888f032e 0x10c06d83451096 0x1bec07580f10f36) (w 0x270412d81650d82 0x2edc07a887d0a66 0x3d443e85330d52 0x65c17289e087ab))))) (q (q (q (q (w 0x1e1444789c10dc6 0x594354884b1126 0x2edc360887d0a66 0x3c43cd80db07aa) (w 0x21f429986a901d6 0x7045c9419781ea 0x17dc4008891111e 0x1f642f186050bda)) (q (w 0x3ac078879b032e 0x27441680b4832f 0x307c04b82890926 0x28f42a08539048e) (w 0x3a6c4aa8a5f06de 0x65c02283110e46 0x3ac078879b0fb2 0x238455d409782ca))) (q (q (w 0x2ef41f38944816b 0x207c0a78bfd12b6 0x155c2af86c10d4a 0x25120cbc32d1192) (w 0x1a2c14a823d13ba 0x32f40cb82c50592 0x157c36086a5103e 0x65e19688c90aae)) (q (w 0x1034222846d183d 0xe947838611122e 0xf560d68ad28513 0x101e3c78efd0c4d) (w 0x1e3c60f443d94e6 0x357c2c68983088a 0x158c213445d8a7e 0x11be4f580ac88c7)))) (q (q (q (w 0x307a23acdbf0159 0x342257c5390a82 0xc4405640d18ac6 0x158c2b48c1e89cb) (w 0x106c15280148a0b 0x106e3698714854b 0xac3c9451d8d72 0x1c0c2328a408af3)) (q (w 0x32c46c546579192 0x3b4101466591a6 0x12c45778e3f0d97 0xeb629e83ac8e13) (w 0x2b2387c10d140d 0x45447046d58daa 0x1e1e14b89d6822b 0x135c26e84b31e19))) (q (q (w 0x225c5e588888f27 0x1e662b583fc8f2f 0x1e9617786c51dd9 0x13723d5c52711d5) (w 0x1b7629386dd1056 0x2dc41ec86630405 0xb1c11c8e528cc7 0x352a3e1c28f11de)) (q (w 0x8fa3e6c6bb0ad6 0x19fc101423f8a7a 0x289a3f7cc771b96 0x1cbc17147f59996) (w 0xaf2171c20d0c8a 0xc445e0890b169e 0x204604689428e5f 0x204e36184ab0a21))))))))) (q (q (q (q (q (q (q (q (w 0x12061e985650901 0x222a40bc30310b9 0x206e44c881989d2 0x207644884e91105) (w 0x20864648b5b151d 0x2232017c02f0841 0x15e444748238f82 0xebe1d7800e8af3)) (q (w 0x1f42413c5630a39 0x36c36e47d18c5e 0x1b760c28b491092 0x100e32d83df0805) (w 0x288a17dc2fb0eb1 0x1ab44d647ab8f56 0x25f457948298c5e 0x18bc3568bd49057))) (q (q (w 0x212659a80ac8d5b 0x10342ed8f45081d 0x218e2fc8caa8bb7 0x1ab422684c10d69) (w 0x80a226c5f90c5e 0x1e1c16446b5821a 0x33aa3c3c0d5058a 0x2f8c61a48678cb6)) (q (w 0x1954329814d128a 0x1c1c33c86810d8e 0x233606a8b9f0e0a 0x16320a6c14d0719) (w 0x189a1c6c53f1642 0x3c00a80190856 0x315a215c5410a7e 0x1fd405646278d6a)))) (q (q (q (w 0x35418089848feb 0x189c0858c5691ab 0x23865a680ac8c4f 0x23ae51d8acf1469) (w 0x23f607080e911a9 0x18bc5ff88dd1051 0x246e54f8ad891bb 0x249e3fe838f0ffd)) (q (w 0x3e62494cef91895 0x257e24a848f1866 0x25be1ee8a9f0819 0x20324c2c00f1ef9) (w 0x1742ed499b85fa 0x1a8465145db80a2 0x266c3fb49ad985a 0x276617e883293af))) (q (q (w 0x1a4600c80150d21 0x25a24edc96d09f5 0x276a4eec3df12da 0x884419465f8cbe) (w 0x163c5a549db9062 0x27860e08e2303de 0x279e32d856d1339 0xb143c38689030d)) (q (w 0x261600a8984830f 0xb143c386370289 0x27ae1198e8093d3 0x5dc201834b1e1d) (w 0x3a0411880068807 0xe02003c5c10356 0x135466485250196 0x149624a86908197))))) (q (q (q (q (w 0x12642b1c5630d21 0x27ce0b3858d0b0e 0x1ac41808c930dc1 0x10642388a6093f3) (w 0x28161fe8d1b0e22 0x4da510c62f106d 0x243a09bc6911866 0xc7c321490f8366)) (q (w 0x68611181a08c87 0x135a1fec6bb07f9 0x1576367853b0aba 0x1f9a511cf2f09a9) (w 0x3914056441d883a 0x107629d841c8fcf 0x15b446b84771339 0x3cbc68948d78d76))) (q (q (w 0x28dc53b84d50ad6 0x12c446b8c7511e6 0x1c7c01588010d76 0x2d1c0564a2d8f7e) (w 0x290634c84d89477 0x29461e28ba31d01 0x297e40780991005 0x162c2c685691551)) (q (w 0x297c40084e90ffe 0x297e40788030e42 0x2834475c8eb0159 0x1e644068de3093e) (w 0x110c133877f0a72 0x1aec52f87210f7e 0x203c40184e91002 0x13a440085670b0e)))) (q (q (q (w 0x298640788030e42 0x12542478b830efd 0x118a53bcec3190e 0x1254247877f1552) (w 0x161a24ac803101e 0x2a4e2b382671552 0x2a7e06d8e3b0559 0x27cc24f844109ba)) (q (w 0x28b440687211552 0x1ffc24a8803101e 0xb22220ca5f14c2 0x41c28580ff14a2) (w 0x149c18e8bb7131e 0x20042208f731292 0x29dc24a87fd1526 0x1ffc516880d0d4a))) (q (q (w 0x202452f848314c2 0x59440788030e42 0x13a43ff40ff9006 0x1256216877e8883) (w 0x252607f8d15100d 0x201a4f9c62f102d 0xf4c6764a2d92ee 0x297e052880294a3)) (q (w 0x29863ff80031001 0x10ca53bc00316bd 0x15444bb4433874a 0x1b5c4eb8a589527) (w 0x15445778c90957b 0x3ec50384fd1616 0xce4056828f058a 0x1af44be8aa9120e)))))) (q (q (q (q (q (w 0x275c4624ac78962 0x2522569c7f7159f 0x203456980ff0672 0x252658584b115de) (w 0x43409081db1bbd 0x59407580f10f06 0x28344018801015a 0x2af254fca9f14d6)) (q (w 0x7741564abd8d5e 0x2a7c3fb42ad81b6 0x2a7c55e42ad855a 0x1b5c56742ad855a) (w 0x2af607f8a9f8fee 0x13a440042ad855a 0x32640858c8e959f 0x2b660b0811d0246))) (q (q (w 0x282e211856b1415 0xeb214dc29b0159 0x2ef433a43ad81e6 0xac4424adb8caa) (w 0x2b7c6ac4ae59172 0x1ae475d8b550c82 0x3acc485871f1782 0x2c3c1888ddb1116)) (q (w 0xc01587d5040a 0x22040838186840b 0xc744688eb3041e 0xfbc4e443118faa) (w 0x13ac33888810d0e 0x18b432080ad09ce 0x1a4437c82df020e 0x1544411882715be)))) (q (q (q (w 0x27f475d8b550c96 0x1f4c36686b90622 0x1b5c57284df0e3e 0x814001802b0faa) (w 0x816001802b156a 0x208c6ed8b811115 0x29dc01587d509be 0x81600186d7040a)) (q (w 0x367a16fc1071981 0x1c8413343118c1a 0x43460543ef8132 0x6560ca80ac9393) (w 0x2b214fc2a1053d 0xae405642b5856a 0xade15b80ac8573 0x2b2184c3090159))) (q (q (w 0x3d4056430f861e 0xaee15d80ac81eb 0x3e215ec2bd0159 0x3ac05640f98542) (w 0x3c607880ac81d7 0xc6a0ccc1990159 0xac4056431b8542 0xa6614c80ac8563)) (q (w 0x2b20cdc19b0159 0x68c056419f833e 0x6a615081a88347 0x2b2159c2b30159) (w 0x25fc0564907920e 0x27f654a80ac92ff 0x2b253bcaa50159 0x2a240564a95956e))))) (q (q (q (q (w 0x28f651e80ac9513 0x2b24d3c9a70159 0x28d40564aa595aa 0x2abe55780ac946b) (w 0x2b2559cab30159 0x2d440564aa19542 0x2aee55d80ac956f 0x2b238cc7190159)) (q (w 0x2f4c0564ad5960e 0x216642c80ac95e7 0x2b247fc8ff0159 0x293c056490b9216) (w 0x2c1663b80ac949f 0x2b2583cd3b0159 0x332c0564b0b99ca 0x2c6e69e80ac961f))) (q (q (w 0x2b2590cdc30159 0x3584056479f8f3e 0x2cd662280ac9647 0x2b24a5c94b0159) (w 0x360c05645df8bbe 0x16a62d480ac968b 0x2b25a3cdcb0159 0x37740564b499916)) (q (w 0x2d3665080ac9697 0x2b25a7cc430159 0x2d040564b519b66 0x79e0f380ac9683) (w 0x2b25acc2a11c3d 0x1d8c0564b5b9d36 0x29e05380ac8ec7 0x2b25b0cd950159)))) (q (q (q (w 0x383c05649439286 0x2b8657080ac96fb 0x2b25c6cc790159 0xc340564935926a) (w 0x2ea61508d8c861b 0x2b257acaf50159 0xa847724bb39ec2 0x2bde57b80ac978f)) (q (w 0x2b25e4c2a11e71 0x104c0564bcf989e 0x2f4e72180ac8827 0x2b240ac8150159) (w 0x3bc05648e591ca 0x251e4a380ac81df 0x2b2105c2a10415 0x25ac05649c5938a))) (q (q (w 0xde150803692d7 0x2b2509c2a11425 0x2fb405640f781ee 0x2e4e5c980ac97ab) (w 0x2b2022c0450159 0x36ec0564bdd987a 0x2e605c80ac97cf 0x2b23f4c7e90159)) (q (w 0x25c05647ef8fde 0x1f863f080ac812f 0x2b208ac1150159 0xa8448640b5816a) (w 0x204640880ac921b 0x2b2397c72f0159 0x26b4056486390c6 0xa861508432935b))))))) (q (q (q (q (q (q (w 0x326a056c3110159 0x24e2188c39712e2 0x28421cbc87d1bb6 0x60c46a4433851e) (w 0x26e4581893b01fa 0xde40a848d591de 0xde613b81d882a3 0x39c55049718c0a)) (q (w 0x234c2648a1181b6 0x149c43e86a90fb2 0xce4247858b0aa2 0x1c8c203881b095e) (w 0x34fc4484aa18a82 0xb1c19c81b91036 0x13243458103058a 0x115c550886d05c2))) (q (q (w 0x1aa44498527095e 0x21f43ec8a1110fa 0x98477544af8e46 0x1c8c27289549423) (w 0x1c8c3ec89549543 0xb942194955895e 0x1f642578aa112aa 0x10ce0b2887d0d52)) (q (w 0x12be2c8864d0799 0x223c58582e514b5 0x25c50f886d0fd2 0x1e5c3ec8b7d1036) (w 0x255643e81650866 0x284a52dccbf0cad 0x10cc4aa8a13851e 0x1e5c299887c92ab)))) (q (q (q (w 0x23f452d4aa18866 0x86c36089b905de 0xa3415b4a5b9192 0x129c65f868d01b6) (w 0x224c3ac86570b26 0x86c17286c11096 0x267c37e4bed9192 0x1bf63298e930182)) (q (w 0x32fc36d80230ff5 0x336c0d886fd099e 0x296c5f68b3b05a2 0x2fa468a866b0ca6) (w 0x18d419c87031192 0x1b8c4e086050986 0x212c44986c11542 0x21f435484330f2e))) (q (q (w 0xdba011c9551002 0x16f40cf82d18c8a 0x223a36dc7210b2a 0x1e5c1c486db0c5e) (w 0x8c40d81650866 0x36c3b146db8c5a 0x10cc5db87968dfb 0xc5a3fdc87d0d52)) (q (w 0x131c26784a901ca 0x1aa442588930db6 0x86c3fd82e510fa 0x255440081b31122) (w 0x1b6c47e88d48db7 0x200443e84330f2e 0x132236dc89312aa 0x26e4161868b0dfa))))) (q (q (q (q (w 0x21f435487d90db6 0x1b6e17280231036 0x36c16188fd0ec5 0x224c36d88a1028a) (w 0x21f421987970fb2 0x8c40d89551002 0x10cc3cb853305ca 0x36c2a646db90fa)) (q (w 0x1e5c43e87d90ec6 0x1bf6011881b0866 0x6cc125891f1121 0x1a1435f82c306e6) (w 0x11bc19f85330dc6 0x10cc3cb87d90dfa 0x200443e86a902ca 0x8c40d872112aa))) (q (q (w 0x1304776433f8db6 0xc5c2c986c51762 0x16b47a381b10e76 0xd5c58180e901c2) (w 0xcfc354828f1372 0x1e5c42588930db6 0x2554400887d0866 0x22445b0891e867f)) (q (w 0xb1c26481b301b6 0x1b8c34286bf0d06 0x10cc3cb87d91542 0x2554400887d0d52) (w 0xc74011881b0e42 0x164c60146db867e 0x6cc3628d8f1dda 0x3d1c16383170362)))) (q (q (q (w 0x2c0c07480e10b5a 0x212c44986db051e 0x21f435484330f2e 0xdba362c9551002) (w 0x1c840b286c505ca 0xcfc18e80231036 0x594564833e8d8b 0xcfe011881b0e42)) (q (w 0x1b8c3418ea31545 0x1e5c19f82e50a66 0x21f435481650866 0x46219fc6c501f6) (w 0x1d5a219c3731d8e 0x1b1639c832f066a 0x226236dc6030f01 0x2a4c2c346fd951e))) (q (q (w 0xb3c5de8e728ff7 0x217470d86731cd6 0x1a94741891d197a 0x2eb45ea48a18d82) (w 0x32643cd48d58966 0x137426b83b1096a 0x284247ec34512c6 0x1d2439d81910362)) (q (w 0x18d43c58753082e 0x1b8c16580dd0d86 0x149c29f88971b3a 0xeac348845711fa) (w 0xcfc42588930b32 0x1aac153802501b6 0xe320c8cb03051e 0x223c46e88970e46)))))) (q (q (q (q (q (w 0x36c19f834512c6 0x6461f681911606 0x124c04f827f1929 0x3bc29e808f1e5e) (w 0x1e6c05a8af30bbe 0x375408e8c99022a 0x64407a87e708de 0xcfc1a289630fb2)) (q (w 0x14dc46a40b587da 0x1a4205ac33f016a 0x45639181711306 0x4c20b8c48f0a49) (w 0x378c1fe41918a32 0xa9e2b3858b02e2 0x16ea28cc4b11445 0xbac17d45259566))) (q (q (w 0xf64429866285f7 0x191c54d871a8cc7 0x13ec670865b0c1e 0x1af427c869d0d32) (w 0x3bac39c464787b2 0x26fc0574749862e 0x2c12057c62f0c6e 0x1ae44b647e782ca)) (q (w 0xbf439a48d58b2a 0x23f62588b908e6b 0xe6248fc0f3141d 0x31ec233818d086e) (w 0xff21ccc62f0f9e 0x20e419c88b70e42 0x8e43ab87650732 0x23bc16387c715f6)))) (q (q (q (w 0xa3c45a8edf0c5e 0x352c5a2855d01f6 0x12fc1f682a51496 0x32cc45388b10962) (w 0xa966f185610fca 0x13ea1ccc55f17c5 0x135c06583db021a 0x15843f282a50d1e)) (q (w 0x22d2065c4b11bc6 0x221c65e8839014a 0x15c24083390c96 0x38bc26b80c90f3a) (w 0x25f41e988b701f6 0x12c447e8501091e 0x32406586908193 0x248a064c4b11246))) (q (q (w 0x1da425740cb8962 0x5b430e86310ea2 0x2302152c55f0aae 0x2b0400a43fd8872) (w 0xe0408683db0a02 0x38b4076801b09aa 0x135c06580c90962 0x130c45340c98962)) (q (w 0x25da065c8b5116e 0x22ba152c339054a 0x42c28043fd87fa 0x32429e85370032) (w 0x10246ef802e8033 0x12c41d2812b005f 0xbe269802e886f 0xff415289971159))))) (q (q (q (q (w 0x23f41f684df1dbe 0xe240bb843701aa 0x192c06584b109b2 0xe9c10180570902) (w 0x25f421b802f09b2 0x24c447e85010aca 0x12c40bb869102e2 0x14f429b853f0a4e)) (q (w 0x24c200cc0190192 0x21f2017c5390a82 0x1a245c340579bb6 0x21ac1e180c98586) (w 0x3daa065c1b30bea 0x34fc0688adf02e2 0xce444540d18e46 0x20c4102886b01a2))) (q (q (w 0x38f407c40d1864a 0x2bd44b0808d143e 0x2cac30287ff01b2 0x36609683451106) (w 0x34742c58c730069 0x30cc03e8121026e 0x28f43cf8539048e 0x2d6c5c68f4306de)) (q (w 0x258453987d509ca 0x222c5808723068a 0x21ac4b08a73080e 0x220c43e80d9040a) (w 0x29406cc723068a 0x1c441b0871a81f3 0x114c4e28094825b 0x1045598161061e)))) (q (q (q (w 0x2c1404283a9057a 0x8845e541378346 0x14f429b8b94854b 0xe9e2d38bf686c3) (w 0xae21feca470bc1 0x171c62a440789c2 0x58c5a444378776 0x119e34a82b888a7)) (q (w 0x322240c56716dd 0x37ac3bd40c98366 0xb4a257c0c9063a 0x52416242d38d6e) (w 0x40c1634147828e 0x110c21341498362 0x46a213c5670132 0xcfc44644d3821a))) (q (q (w 0x16a44228dd489b3 0x307a2e3c0f50bbe 0x3d45ea83ab15ce 0x1a3e3ec846f111a) (w 0x9fe13f816106d5 0x1a3c3b2c7631119 0x762347c0f50fb2 0x9dc43680710c0a)) (q (w 0x1e7607a82bd02fa 0x20b404d80bb04fd 0x4ac3ce87af02c2 0x1a8414c879b041a) (w 0xadc4a381a3033e 0x200407a87d9057a 0x241a04dc8330b8e 0xb9434786fd0a4e)))))))) (q (q (q (q (q (q (q (w 0x326205dc4e5112e 0x3dc3cd85c792c6 0x3d405d86a1096a 0x224204dc8330136) (w 0x2004486860b1e9e 0x20f408f828901f6 0x3354095869d0966 0x180c05a40bb8fb2)) (q (w 0x14fc44b80f78606 0x135c4368833111a 0x2ec2e3879b096a 0x2b7408e40bb8136) (w 0x364205dc0bb12c6 0x190c28742898a4e 0x1f64527888c8a1f 0xc743eb88ee8b8f))) (q (q (w 0x1dd46fc45c78b8e 0x2ba471d88968c87 0x190c155468f8fb2 0x1a3c5818303112e) (w 0x191407a86ab051e 0x171e26c85c701b6 0x287c43680b51119 0xb942378b0301b6)) (q (w 0x9044dc46438fb2 0x1c84446423d847a 0x190c37ec36f0d1f 0xdca321c8990b8e) (w 0x171c321827b0d1e 0x2be450946439132 0x21b4448888f1022 0x190c30185ed0bee)))) (q (q (q (w 0x190e44c87d915d2 0x283443e85210175 0x1bf205dc345111e 0x171c05d89ab05ca) (w 0x2ee32188011132 0x36c4ff80fb0865 0x1f4c4488b030366 0x225c38f836f05ca)) (q (w 0x171c3ec86050176 0x2ee32188011132 0x10ce5ee8467129d 0x21b4448860b157d) (w 0x74c44780710366 0x10cc0be882903b2 0x93412d824b0f5e 0x18142e3837311d6))) (q (q (w 0x1f6423782e51002 0x92e34784e5112e 0x92e12587d90ec9 0x2ec12580f509b1) (w 0x48a05dc6431132 0x92e07a85df108a 0x1eda126c8c50135 0x1f7c16287af01f6)) (q (w 0x68c146879b064a 0xb9415e82b7128e 0x3d41258801049a 0x3374585424b8136) (w 0x92c0ab809b01ea 0x9345f78800849b 0x26e04d824b02ae 0x1ebc07d8077023d))))) (q (q (q (q (w 0x1e6c19280ab058a 0x20040d1828d0536 0x92e58582bd056e 0xc941618dfd06a5) (w 0x66c03d82b5051a 0x92e125815b0fc2 0xb9412583b71001 0x93614d82b68497)) (q (w 0x1362125c24b1189 0x92e12588330136 0x47a1b9c0fd0d89 0xbd441944d995ba) (w 0x2a6426c83828b8f 0x20f41d2840907ae 0xe0e0bb84b119aa 0xfac02f80f5023d))) (q (q (w 0x104430584b10706 0x5dc41e83a50812 0x134408f44d999aa 0x182c25883eb00be) (w 0x20f41d284090822 0xfae66a838302ee 0x225c4068b3d1169 0xdc32084b10a42)) (q (w 0x261426c83eb1a72 0x3c1c208860b0706 0x20f4259869d074a 0x152a01bccd502ee) (w 0x111432443838886 0xdc4af838287d7 0x104666a84b302ee 0xaa443486891775)))) (q (q (q (w 0x227c18184d19d92 0x228c3558803113a 0x178c305804309b3 0x34e4150838501b6) (w 0x257c06a84111c5a 0x33542598177006e 0x111423689848543 0xe943088917081a)) (q (w 0x5dc41e84b30d3a 0x208a208c03719aa 0x3e0c3d745df8962 0xa82321c02b1002) (w 0x5dc01b895f0bbe 0xa862088cd50966 0x2c1c04d802b0705 0x12c401b895f0542))) (q (q (w 0xde66a81770966 0x19d45e0864d1131 0x134413b82e50b8e 0x190c40087af0c5a) (w 0x128447a802b16a6 0x1aac24184431742 0xa861a584d88137 0x10c04d840907ae)) (q (w 0x14f461989028137 0x1f465b83a51706 0xdc2178cd50406 0xa842488b8a87af) (w 0x10c06d80d50136 0x182c693409b80fa 0xd2c28983828543 0xf6c52884fb0812)))))) (q (q (q (q (q (w 0x26a208c07d021a 0x7c204dc4111086 0x18425081210162 0x103447a844300be) (w 0x26c3088b111e0e 0x1f4150812b14ee 0x335410183d70822 0xe9401b8cb7085e)) (q (w 0x26e29f8822806f 0x4ae25a84b31309 0x16fa1d2c29b0d45 0x1a9436f43d78d2e) (w 0x124630588d48823 0x2282268c2a516bd 0x377c4d844d9993e 0x2aa445945c79292))) (q (q (w 0x1efc2e3897d0c4e 0x2b1c51645c78962 0x15442b3880f0672 0x34cc3fb45c78b8e) (w 0x171c0b181650f46 0x29ac07f8ad28b8f 0x171c400802b09a2 0x171e17288dc89a3)) (q (w 0x1c0a2efc0490e75 0x13444014643847a 0x1a3e3558cee89a3 0x200234bc1710b05) (w 0x86c1a646df94be 0x1fda37ec26f0ce6 0xa9440686df1d52 0x1d9626887ff154e)))) (q (q (q (w 0x28da3bac6410efd 0x299438e86bb0ace 0x1cd23cdc4d10f7e 0x2d743bf47358a66) (w 0x1aec73081631416 0x1e8c0b188610ace 0x159c40687f70686 0x14a43618eec8f3b)) (q (w 0x17043ce4529928a 0x1d94407879b01fe 0x1ffc4018acf1006 0xcac74f46c389a2) (w 0x1b04052880c8657 0x217431b85288ecb 0x1ede1a28a9e8a53 0x1edc3fb88cb01fd))) (q (q (w 0x1f3e10889a88f6f 0x13447618a5f14c1 0x1d423ebc7b7101a 0x17843a683df092a) (w 0x194c0d581bb073a 0x3ec02586c70c96 0xcac49687071906 0x1e6c407805b1846)) (q (w 0x20243eb87f71006 0x298435e85950ff2 0x1b0c40384d11d86 0x200a24ac7b7101a) (w 0x1ffc3dbc80109d2 0x246c62447d789a2 0x182c2ca8de302e2 0x31223ecc3d90d7a))))) (q (q (q (q (w 0x12823efc6bd0022 0x355c23880310c02 0x12861d48c4b081a 0x1e0c4b78f451235) (w 0x182c2ca87df0942 0x1f641ec8bf70d7a 0x1f5c3ec88028943 0x12563618807092a)) (q (w 0x1af42a884b709f1 0x128624a84a107b2 0xa3405289910fed 0x1654320877f1312) (w 0x1e6c56946018d7a 0x189a361c80f01fe 0x26e4156828d154a 0x180419c880d0586))) (q (q (w 0x12542a887bf0d86 0x19c2156c1ab1006 0xab42ec4601890a 0x1af42ca85d707be) (w 0x122c03280b6855b 0x93c76183f307ee 0x391c3fe81c5048a 0x3c242eb83bb0bb2)) (q (w 0x16e41c48039007e 0x134425082ad0b6e 0xe635e85950bae 0x2de01c864b132d) (w 0x7162688a0d0ffd 0x7ec338862d1751 0x2d742c286670906 0x1fdc66287a302c6)))) (q (q (q (w 0x20343cd8ec3014a 0x165424a8551038a 0x192c40184a10ffa 0xe744b541c58072) (w 0xf9444380fb1c2a 0x29432f89dd0fee 0x192c35e85950f7e 0x12542a8879b101e)) (q (w 0x71401c88030942 0x93c05b880c849f 0x16141c48e94816f 0xeec0d181630b76) (w 0x331432f86270f46 0x2dc07f87f71d86 0x200c01c864b038a 0x165424a85510f7e))) (q (q (w 0xe625087fd0d7a 0x1efc40184530c4d 0x1e8a05bc4950aa2 0x3fc3fb80b71a66) (w 0x71603b84d2816f 0x2dc2688cf30ffd 0x297205bc0ff0fee 0x1aa43fc86d7193e)) (q (w 0x1be2127c4d10ffe 0x139439189890eea 0x17841ef824f101a 0x192c14682950356) (w 0x37a416282c90b12 0xce440188ef11ce 0x165424a85570abe 0x93e07d80b70d7a))))))) (q (q (w 0x2a2c023866907f1 0xab61f389d11d02 0x20344c4896b0c4d 0x17841dd83df055a) (w 0x119414682950356 0xb141648be90c96 0x16c4438cc311ce 0x202407d824f0fee)) (q (w 0x12542a887f90f7e 0x1aa435e85950b82 0x12843fe80390bc6 0x2dc37d84d10ffe) (w 0x73 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,6980034645),(3,345767763258634889695437556463690940997638),(7,119860593524869),(10,119860593524871),(12,123709488275657),(13,1335399),(17,8301998720050741108822),(21,16980287575),(22,62871669684270893737582734),(23,76472860120872193237770402),(26,66800826099900788803485832),(27,15369674953),(28,69823915682440720610943016),(34,16912449588),(43,117661972291668),(44,6494006103054195196039),(45,1144006668691431464),(51,468414498118705159),(54,1040433780048076967),(58,2656412220204165152772),(60,8560329696077853892743),(72,3984911095072614285329),(75,68009973429063088987619380),(76,1148541614467711169),(77,139103053725909),(80,122607224619151),(82,139103322169537),(83,666601471106318388),(84,572016533216698413),(85,4362412049),(86,69823915646403678597095476),(87,309517956960900548364993863684),(89,4442283510990026350577335271522436),(90,68009973429038347224424508),(91,69823915682440720610738216),(92,117107183362100),(93,963876433867817046),(97,1148541614467727558),(99,139101174259764),(100,468430990793490473),(101,64080447601123426092695593),(102,69823915677937124003561619),(103,11208491143),(104,626467483646474817404540715071),(106,67),(107,126457260597391),(108,76472860089345346041069652),(117,10000425012),(119,117111142899764),(120,10000310324),(122,14295408692),(123,68009973429049892096516149),(124,9335065927774376869972),(127,106114147401768),(130,3837377684775725768740),(138,76472860116370242340880544),(146,7121231435306550722696),(149,117112150016204),(150,77078245480485829779923105),(153,10133946418),(155,8449514115396881391668),(156,623991905946860888497117528197),(159,51131653275696),(160,47834259169287),(162,68726725247027),(163,3355713563),(164,3355779079),(166,10597091255186772397815503801025967503148705071150),(168,151102985293434281592451081359330470068230),(169,8301958181607116439685),(170,1416247061962520352205627033400171076249829420),(172,140202833797267),(181,144296340689158281091032394228289358675972),(182,59380540940356),(183,218259904036963),(184,123709689569481),(185,4501528025424082935858),(187,163),(188,5192923313018499665892159938781252),(189,10134478901),(195,287234129374999111199667593238),(199,10773132750418941878276),(200,14832582811),(201,10773348927599370608644),(202,95119098552372),(203,38388006936211198329765953),(204,92919806599220),(205,125905424130100),(207,125905692565556),(208,8560320682279919001733),(209,125905155432500),(210,139649050722388),(211,5903624663822449811465),(212,1026915284114505781),(215,14965989446),(218,1108007568553976006),(221,10847144907794660253702),(226,968361890748178567),(227,126455515504774),(237,14966317181),(238,68723839246356),(239,454899300049502253),(240,554003234286264358),(243,135802303840308),(251,2353007121981125211345342355881990),(252,1769972931565568044),(254,42540427780247549262988569820449505300),(256,144297005465474876941082745361102432223276),(257,9798992004),(258,9335092938920807817289),(259,1787976885251268612),(260,1040453574143320214),(261,864759856120029237),(262,102266259734690),(265,292768064733552672),(268,69827377405997),(272,16979255381),(274,802216581217963555740656402436),(275,13221798029),(276,9445746393866841620625),(279,15905955972),(282,1819512527936520224),(283,57181517258799),(285,3355828239),(286,7449518127),(287,1013427027905683604),(293,125908443381812),(294,103364026327092),(300,481942341511979081),(303,138003139313814),(305,4362461201),(307,1153061706769506511),(308,2211045120614873819911350741155844),(309,309521886338956339118235328520),(313,35738154770449),(319,869299194305044625),(323,122604069830694),(324,1153045206041075745),(329,5838905382),(332,12550823988),(333,12013690932),(334,69823878752916079658573959),(335,102266595065909),(336,8523427196882553733255),(338,8322211925),(339,9445881507353758081184),(343,57181517570055),(344,98417364869172),(345,103914923008052),(346,103366039732276),(347,103366039601204),(348,97867541938228),(349,846774597487591476),(350,103365100077108),(351,563017031415865413),(352,4058752127208035762239),(357,68726725247036),(360,9445881489759759859872),(361,414377898989232148),(364,563000536660975636),(365,64985297399522765199630398),(367,56630687711273),(368,287234129043011769866463117318),(369,631407757643117854173751951514),(381,15089999660526313381934),(388,106115557187636),(390,77380661434346621575004212),(391,106115557072948),(392,4280099535395781509125),(393,968382780059476030),(394,103914653884478),(395,262463237744544753136515039236),(397,1135011022429847605),(400,69826370871355),(405,69825297129519),(408,69823015378970),(415,1013427578131193942),(417,8389140497),(419,532528),(420,92368640942129),(421,139103053717710),(427,56629010014249),(430,8523825262),(432,8302030245798761463872),(441,32038969473756370114232324),(443,15637078101),(444,468396903650959368),(445,14647138180724011745284),(447,216060880781411),(448,887298196832829572),(449,1135030266232520913),(450,950348591616016516),(451,69827176546369),(454,77380587534781988608737440),(459,7896161332784381919316),(460,314469716933741282805770829870),(461,4612109407376003186714),(462,1108009218089869462),(464,70126147069782688925884552),(466,9224480046622016954420),(467,9371986446866886279369),(469,1031448024021835924),(470,123709353992325),(471,1031444175261311109),(473,1026937276964864197),(474,954875284611965060),(475,532521),(476,1026937276964839556),(484,309517049787010576661472133124),(485,74357719596928504702484630),(486,807170154911494033511581073480),(487,12027736546106405347334),(488,12027736550504854511622),(490,468401852191678500),(491,70126147029229946415054908),(496,122060220784775),(497,549473243426676786),(499,563013730800607305),(500,1035941177416278150),(501,138554371612844),(503,1148541614467702977),(504,3689691127350883926025),(506,76775866352537745550262422),(510,628947897418293168175584895142),(513,77380661434351572800413889),(514,1139528366354497600),(515,8191322751509583790132),(517,2535563674273300569215257234710534),(520,68727664902236),(521,9445872497402972512308),(522,19275956089718970097181556674847195140),(523,15053020595190753755202),(525,9445881518899100082366),(526,1153060608130375893),(527,123156644905097),(528,932334193106534532),(530,117108055801989),(531,1148541614467686593),(532,4279937393165282484265),(533,9335065932723857768513),(535,117112082866309),(536,468425493705203782),(537,42540468357468524448313100551071072308),(538,563010433339228201),(539,8191322703676733710398),(540,68726389776452),(541,262470492037476332793527386156),(542,633902378470181062233403498656),(543,9408979014756534509774),(544,1013426475665907752),(550,37783211962492558833647669),(553,123704789999668),(554,9076816019291618295955),(557,1153060607929049303),(558,633902378470181062233470271574),(561,1148541614803345601),(563,135800693096500),(564,69824827482185),(565,68726255534148),(567,869298643609600052),(570,1031430430090666036),(574,1148557008301646014),(576,9445881507353758130336),(579,887277853048872996),(584,77077544427629492575731863),(586,1031445272221958184),(590,70126220901794977823129734),(592,69823915682440722825674792),(599,77380661294670157846200361),(605,954868682508107837),(606,9445872497405053116589),(609,69827377799260),(614,414377900465750036),(615,50583239688212),(616,14295564328),(620,21104030006664844955482512822731489326),(624,122060220711091),(626,139101174472756),(628,15100207189),(635,468430992672440327),(637,122060220711062),(640,1013428127551529110),(642,9408852910117939150934),(644,74357129229031411410845828),(645,47833453936662),(646,8523358256),(647,262473513872351464558688509956),(650,562993938785738793),(651,77078356084376432981581986),(652,8449599697538193727694),(653,9408884439714182652111),(654,9445881510652762874046),(656,10000244789),(657,4362510358),(658,8560320682279046381620),(660,21104029996754976821352744995218997294),(674,631425893818038048723517841570),(676,138553499295956),(678,68725181480980),(679,7859218307238809895077),(686,626464763342024317485643481222),(689,1148541615004565708),(695,1139490979067232343),(697,9076811512392852299977),(698,2535571091334512887541831674511366),(699,9335178524913900683425),(700,139103523487844),(702,139653010940109),(703,1008921228382445729),(708,8523825199),(713,224307217989731),(715,15436906723),(717,2150170652891555898194182501941292),(719,138551887888489),(720,1040453574143418566),(723,9372022475663905243337),(724,1008923427472744500),(726,562979093835259945),(729,631419243840446821342454792354),(737,9445746392767196111008),(738,8523726907),(739,7859164237102091927653),(742,74357129228999522687541286),(743,468430990793498671),(745,15033761897),(746,42374213577181429352227435052864430230),(749,70126220915305778919956615),(751,15089756444153048276996),(756,1130521714037350462),(757,17046528094),(768,495455339618623561),(781,311994441502579288907440308268),(784,5172623584951930275257692554887330),(786,67625804152854),(787,1040453574143000708),(788,56629211340841),(789,3726625148993387438100),(796,8032148671855894959514784274792489),(797,122604070346855),(799,37480722248663321169739820),(801,572024227046531119),(802,140200686117036),(803,9408879931166014693577),(804,138554371571884),(811,21104030036375405381759748364321636396),(812,19275956097154167004822750127324282886),(817,1040449725382860996),(818,314468809981099632956199682092),(822,138551351550127),(829,414377899861377029),(830,55530907869257),(831,118210990178439),(839,35737685082132),(840,14631420108),(843,9445746397716005208265),(854,563007134804705348),(858,118207634620548),(866,32038969473756369778688004),(869,117107988676740),(872,9445602263833949544608),(874,1148555906574876724),(877,125898980663313),(878,527400239652400104080677445673),(879,1139516819871809576),(882,963875880353570880),(883,8191322712472826683433),(884,4612149939770971562024),(885,67103315764164038528655458),(894,495453137977983021),(900,1139534415213011078),(903,127008023134343),(907,1153061708313116862),(908,963868736682508340),(918,1751936540138848260),(919,9408979013654874849332),(920,1769950938648330244),(921,1787965337157812228),(922,68727664713793),(923,1751958533056086060),(924,1823994134176776196),(925,1842008532686258180),(926,1049465722005684392),(927,68726725189692),(930,3219749),(931,3252517),(932,551275048792415818920908291244568434851844),(933,3350821),(935,252559716987521837668862312452),(936,14499618272979467206722),(937,14942340130748496445506),(938,1783483730447679532),(939,1819512527466643500),(940,1842030525603495980),(942,3837377681477190885412),(944,33551491928950896100589612),(945,77077322904563872234111028),(946,68010010322561681767489576),(947,1819512527936364576),(949,3252551),(951,77380661434359820144066734),(952,14610298737421724516418),(953,68916926115773679280586888),(955,1139528366354661440),(956,3318097),(957,495453140528185385),(958,1139534415213011092),(959,981897982156013608),(960,1031381494171770897),(961,756685010740740136),(962,572025879267156034),(963,3910988990995329368068),(964,307042076661112988414421516332),(965,4612240021110173220910),(967,140204712927451),(969,66498779319632041920856128),(970,864771401797632064),(971,138552828133500),(972,9445881518899636953303),(973,9408979012007419510824),(974,5172638440232512443349573488148520),(975,81922609545268),(976,5192923323600253524790751226568840),(978,68725651234869),(980,69823350931504),(981,64379912048927321551708201),(987,117659019157544),(990,92919471177861),(992,16980377687),(993,2150190453584585937943940529537028),(994,1153060607123661005),(995,68726255165485),(996,123155101302916),(997,563017031416119341),(998,140202431144086),(999,522450545680982061),(1000,563005484933226569),(1001,9408979015304142626978),(1005,15053034108739421585474),(1009,633901772789241148365995319316),(1011,1013420430030053428),(1012,563005484463366196),(1013,9076798001593164652694),(1014,69825901404201),(1015,118210990178356),(1016,69825901404230),(1017,135254360244371),(1018,7933059321779763331124),(1021,77379554481049323954823230),(1029,51131653275669),(1032,8449514115398290915380),(1033,4612109407376003227674),(1034,4665449443192504893208307923222580),(1035,69827377856565),(1036,1144038014638342231),(1037,1144038014773264510),(1038,1035951623716372582),(1039,4612235521357964099629),(1040,58337164770965571198763100),(1041,16980377814),(1042,14647097636781151133702),(1043,9445881510652964200638),(1045,4685801187111571103467229456957588),(1054,950370033166598281),(1057,15436415081),(1058,963863238788849750),(1060,1157533419082653748),(1062,4362461216),(1064,567040920524285335530618921010),(1065,936859236700815493),(1066,5839003701),(1067,6612323053149397508778612607746054),(1068,959377232824000564),(1069,1148557009174143191),(1071,3837377668281373466665),(1073,6936430685860395556916),(1074,19275956037725488262696618093675855876),(1075,9445881510652964102334),(1083,118211795378312),(1091,69826370871318),(1098,57180980633648),(1104,38388006954238243437871170),(1109,1148541614467752086),(1117,35738289045525),(1119,522464290583093301),(1121,4362567712),(1122,532540),(1123,463922444504809545),(1124,69827377741886),(1125,8523849822),(1126,2576128494387888620121328707936304),(1127,69827377504316),(1128,1148524020670759074),(1129,69825297276990),(1131,9445881522746920943823),(1132,468430990793293846),(1133,463922444504735766),(1134,7858979576871576707132),(1135,69827176489022),(1136,56823350899569048402034740),(1137,807168341448901064183173947460),(1138,14295523380),(1139,8254898198),(1140,8523595798),(1141,77380661164097658315481140),(1142,9445872501804441968788),(1143,4161183766),(1144,5838979125),(1145,1153061709319864540),(1147,1148539965200285846),(1148,572025879938170940),(1149,15436677225),(1150,1148536116775346377),(1151,959382182840803380),(1152,1013427027972497541),(1154,1148557007965921468),(1155,120960574963764),(1156,1148557008301686972),(1157,1148557007965921332),(1159,56629211242532),(1160,60480052396080),(1161,64987179143083960426365063),(1162,119989687954832939647385604),(1164,1040457422434017446),(1165,74357498236005668173193351),(1166,69827377872990),(1167,125908847075461),(1168,7933005284632488460420),(1169,1013427028241260745),(1170,1008928926104912016),(1171,7822320299544079278120),(1172,8560302679977648242821),(1173,1031448024156020871),(1174,69827176415297),(1175,9408852905719019782279),(1176,8043748802220925706402),(1177,68725651431484),(1178,135802303709236),(1179,869296994543542434),(1180,7822288786995836600404),(1181,3557064724),(1182,900801844728102964),(1183,463926292795433001),(1184,1143996227424780340),(1185,69218419633342799179481140),(1186,262470492037476332793191841836),(1187,117110606028852),(1189,120960709206068),(1190,69825901084731),(1192,8744279165676485640228),(1193,2353021983004031177069877174542342),(1195,1044947826982305928),(1196,139654889193537),(1197,69823350833184),(1198,67402300438974589299048468),(1200,116559037759552),(1201,117658549403712),(1202,1108003719122149526),(1203,4280113056093489889316),(1204,131406069620886),(1205,76473007717344430653481012),(1208,22542404427784),(1209,1153045210403151953),(1210,1148557008301629628),(1211,69825901346878),(1212,522468140014272531),(1213,1153045214564843713),(1214,1040455223410835663),(1215,8560158540048412770356),(1216,12818227222),(1217,1153045214430617760),(1218,981900731069595794),(1219,68726255484988),(1221,1013431976714698897),(1222,6308945939),(1223,8389361709),(1224,69823350849574),(1225,869298093920936096),(1226,21104030009140724628202379155176013868),(1227,8523849838),(1228,1293587518520363331346141255849648490618855428),(1229,1134999469436674088),(1230,9445881522749001547998),(1232,8523669598),(1233,9298203974172413624516),(1234,463910897015136273),(1235,1139514621251829812),(1236,63775701377060),(1237,563005482785480745),(1238,68916630931821557611266100),(1239,21104029996757394931255398484958101548),(1241,9335097462319832735908),(1242,69825901404205),(1243,112162870763652),(1244,4161183782),(1245,3984965149814021595204),(1246,454899300049428518),(1248,69827377856604),(1249,69823350874150),(1251,522468140014780469),(1252,1040449725718405255),(1253,8412616123095850721344),(1254,35738288988192),(1255,1139536064413335652),(1256,563017031415767085),(1257,97311141625888),(1258,5192928283521803732410460347547836),(1259,1135012670488420392),(1260,963875881762865213),(1261,1139528367697559616),(1263,1013427578131185728),(1264,38552297646746302876793010629779431492),(1265,554006529867948052),(1266,495453140528119846),(1267,77380661434359820211380431),(1268,37782842987066041464700932),(1269,262474118076943804446558969862),(1270,563000536661000252),(1271,6308945990),(1272,454910296977907782),(1273,69827377799221),(1274,5839003698),(1275,70126147164364328548991125),(1276,563017027187785773),(1277,5839003686),(1278,103363288014900),(1279,3557081110),(1280,117112081981461),(1281,8560320698775009263749),(1282,5192928284126414288241154936520916),(1283,1040449725516660871),(1284,1108003719927218271),(1285,9408947489558740263112),(1286,8389304373),(1290,4362510374),(1291,9371666646757148000272),(1292,671100122327326802),(1293,1108007568553975958),(1294,68727664451629),(1295,110512261300372),(1296,1026926276546240576),(1298,10134478898),(1299,118211795779732),(1300,117112082342021),(1301,262468981064588178354757353476),(1303,68727664844860),(1304,77380661164111952570761376),(1305,1040453574143393942),(1306,77378373754321719448969268),(1307,77380661434359819607441570),(1308,572014334193418278),(1309,103366039478324),(1310,1153060604707446836),(1311,69827176489054),(1312,138003005079700),(1313,32039412254173030471008283),(1314,69825901109289),(1316,495451489247436817),(1318,3837377677628094578708),(1319,631417429234200752141525745716),(1320,968387732828618887),(1321,454910297112125460),(1322,68916151280401209981665300),(1323,495453140528439334),(1324,572025879938113596),(1327,1139528916178108456),(1329,9335178530960543686844),(1331,8523538497),(1332,3911007010341976834054),(1333,8523849815),(1334,77379554490089513994952849),(1335,572014334193483838),(1336,138551350501429),(1337,9445872500153832251552),(1338,69827377668149),(1339,117112082825268),(1340,9076870067985173766183),(1341,563007134804508708),(1342,1139516821281816738),(1343,10738647173),(1344,68723839148064),(1345,468414497984487432),(1346,9445872513899271258316),(1347,71335183677961896652873934),(1348,633901771608703562049965817908),(1350,572025876515373109),(1351,69827377725500),(1352,936859236700323909),(1354,118211795779636),(1355,68725315903508),(1356,959380530956247174),(1358,463918595878494230),(1361,68725181661204),(1362,1031422181135917108),(1363,69827377815646),(1365,792729753027379335),(1366,77380661335254237378371750),(1367,124807187562548),(1368,2150098845719558045365482201071620),(1369,124805576818740),(1370,139652204519508),(1371,9445872512250003554356),(1372,77380661420849018577494191),(1373,8117526748222268145716),(1374,92367433474088),(1377,1148541614467629206),(1378,8781690636508180562086),(1381,77378373619188434678759444),(1382,59378527240209),(1384,1143993478645424169),(1385,138551351377960),(1386,1031417233333706804),(1387,1139534415078654100),(1388,7932969238792099733544),(1389,572024229865324591),(1391,1139534415615606868),(1392,77380661164101506740518964),(1393,633901768398830479986183807017),(1394,68176902283348),(1397,869296994543485073),(1398,954842291477291049),(1399,1139534415078768788),(1400,869289845570257029),(1401,1026937826451808308),(1403,869292596228595764),(1405,68726724976693),(1406,1135033556780195901),(1407,454910296508121096),(1408,8523538485),(1409,4026966036),(1410,110511657099316),(1412,69823350931488),(1413,1031427680103465012),(1414,8523358261),(1415,887312490618208308),(1417,60480052314153),(1418,77380661434359819607212218),(1419,8449365434481737277457),(1420,14942340133497879494722),(1421,118207835955252),(1422,9371972920119111884869),(1423,35738288914449),(1424,1139534415213010996),(1425,117109935079476),(1426,139653278580841),(1427,15302459497),(1428,123159731953796),(1430,16913301621),(1431,563005484463366204),(1432,9371909865323597627440),(1433,633901773896644841369205645522),(1434,968391031362986036),(1435,1024065),(1436,532533),(1437,4094124054),(1438,56630687735849),(1439,12012994582),(1440,959377232891215924),(1441,1148541614467727495),(1442,66498779337645338905329716),(1443,118208238608436),(1445,959376683135295540),(1446,8412674662199995695156),(1447,7859209280796557885492),(1448,959377234501902388),(1449,139103657705574),(1450,9445881522749001416894),(1451,131407076245671),(1452,105565801275445),(1453,1139534413736312884),(1457,563013732343971899),(1458,35738154770464),(1459,7181500464),(1460,522468140417458196),(1461,5838979091),(1462,70126110207823587592184006),(1464,127008023060627),(1465,130307430523052),(1466,1153045214564819104),(1467,1031442526463230085),(1468,56629546786838),(1469,1026918033095172228),(1470,77077322904553426873745460),(1471,4362469408),(1472,9408979012005607579810),(1474,122604070322238),(1475,468430992672604201),(1476,468430992873930793),(1478,76472859994742263861379124),(1479,9445881522749269713084),(1480,1148536116574019785),(1481,70126147015721899064049716),(1483,8254898214),(1484,47832111587335),(1485,1144034165945630846),(1486,9408979023552426025150),(1487,8523595835),(1488,7181500496),(1489,57179973738535),(1490,4026966052),(1491,486445941139210276),(1493,138546250604604),(1495,68727262240860),(1496,563013731673063483),(1497,117110606282804),(1498,35737282281494),(1499,68727262117947),(1500,9408965508355497582782),(1501,468430992672415785),(1503,563007134804615245),(1504,1148557009039663292),(1505,628942456107956360326431809618),(1506,8523227183),(1507,864796144500572213),(1508,139654955982901),(1510,21103644531931258929699326225044094980),(1511,9113718510239037587508),(1512,631425591586592153365460287678),(1513,117111143235636),(1514,123709756710964),(1515,495453140528414767),(1516,468430992672219143),(1517,3837386693622905561120),(1518,137999716352052),(1519,3837386691975651647561),(1520,6644285462),(1521,32946955232168386186657838),(1522,12818202662),(1523,116009483796532),(1524,69827176153135),(1525,4280113054993441464356),(1528,69825297129531),(1529,57181517660207),(1531,1071983720276877513),(1536,108312969494662),(1538,468396903785209861),(1540,55528894308372),(1543,118210788769887),(1547,69826370846779),(1548,9298167939327208341652),(1551,981902380337037398),(1552,522468140417458244),(1553,69825297129494),(1554,468430988847120392),(1555,4161232918),(1556,1044949476248707141),(1557,8560329699926614810760),(1558,8412674679794329354372),(1563,906210193905181372407999758382),(1571,70126110207819738898301060),(1573,1044949476249747589),(1577,56631627259945),(1579,8523395679379461947524),(1581,1067478469435760772),(1582,56629211316271),(1585,69823350849558),(1586,140202431144134),(1587,5922750837791199965689772211765252),(1589,1076486768202145926),(1601,69825297104934),(1602,8744279165676485886020),(1603,15302197353),(1612,10738630791),(1613,454892702778163205),(1615,37782953658532082238308398),(1618,572024227247915055),(1622,454914145604223049),(1623,1108003720128938134),(1624,69825297277007),(1626,572016533283807279),(1628,9408979023553500029150),(1629,522476937315917860),(1630,69827377872958),(1632,56628204609558),(1635,10133970997),(1636,120960574963845),(1638,138554371571901),(1640,549493036313886773),(1641,1108007568822427783),(1645,4094124070),(1647,8560329696078257004680),(1651,8389140533),(1657,5704785973),(1659,8449545644995674964101),(1660,4058752127208774099017),(1662,486445939729899537),(1663,572008835158884401),(1665,1108003719927685270),(1667,117112082899092),(1668,1148544913002610895),(1670,69827377741889),(1672,1108007568553951367),(1674,69827377815614),(1675,609136020754357694537387278470),(1677,77380661420849021262217422),(1679,68723503702036),(1682,1139528917520589001),(1686,138003609215111),(1689,532497),(1690,14362910853),(1695,1148557008704381135),(1699,1144032512986611838),(1700,10805059644),(1703,12013199425),(1704,35738289086505),(1705,522450546083667988),(1706,87970997739655),(1708,1008928926910283980),(1710,1148557009039925468),(1711,1148557009039925461),(1714,13221675141),(1715,9445872506202152755387),(1721,141304223744064),(1722,51682885287958),(1724,4280113054993777008708),(1725,17614360195767043513140630773060124676),(1726,139654017433777),(1727,8523301091694270054569),(1728,47834460635158),(1732,1148538315932745878),(1735,15089819494550180372486),(1737,51682885484566),(1739,74357719601440902302277839),(1742,563000534513369133),(1744,12027736547755672788998),(1746,5838782483),(1747,69825901322327),(1748,8389140542),(1750,8523358268),(1751,14905446628856040955950),(1752,563007134804705316),(1755,5172633493308279806085889004290070),(1758,11207893045),(1760,1548353),(1767,633902376145346312359803166742),(1769,1153045212618539184),(1770,123708011348104),(1771,9408884439712303276198),(1772,122060220457095),(1773,1040471),(1775,122060220211335),(1777,1040455223679312073),(1778,1013427027099844741),(1780,69826370846742),(1784,32039854985043497655476256),(1785,1144037465621504206),(1791,19275834343267866352692088810019897350),(1792,123159933731020),(1795,495453140527947798),(1796,454892702778335252),(1801,999917328266281095),(1803,77077839584549018143350918),(1808,114906213711920),(1811,7181180969),(1812,126455716831366),(1813,2576140874392338474293128824471596),(1817,6087948019062444695620),(1821,8389042196),(1822,10738622600),(1823,1139534415213011077),(1829,3394583752918373408805),(1830,56628070391816),(1831,3837283098737250934825),(1832,5704745013),(1834,3837377684775725506565),(1836,9999712309),(1837,17614096554155175573891340048665821190),(1838,549502932790951955),(1839,572014332650053680),(1841,14647012054643396198404),(1843,35738289143849),(1844,56631157776425),(1848,1819512526996881452),(1850,563006585048834121),(1852,35738289143853),(1853,68723839320109),(1855,262473513614020486333089488900),(1856,262474118076930293647676858374),(1857,4612235521360984342605),(1858,468426593351049284),(1859,563013732344012859),(1860,2400521),(1861,572008284329328688),(1863,454889953395261476),(1865,468400752277233669),(1867,631419243951127285784712102050),(1868,59380607868999),(1872,2576128482901506729126833940480006),(1874,3837197511650619736100),(1875,35738154827823),(1876,69825901346881),(1877,5354813651073422274213364413546500),(1878,1783483730447704105),(1879,797194311400980488),(1881,9408979014204631015586),(1882,4058562946884010631206),(1884,46732801286149),(1885,9445881522749001294014),(1887,125359359328361),(1889,13423149161),(1890,141304359002176),(1893,6912925781),(1899,15302656105),(1900,307042076661112990063823175724),(1903,15436906601),(1904,6778708053),(1907,122406875511274444941312006),(1910,68727664771132),(1925,69826371108929),(1935,57179973722149),(1936,8560302672830822645896),(1938,1067474072261771469),(1939,1819512527936528430),(1943,1031444175731146949),(1944,2150150837085292667578302660231172),(1945,7674732831760427630725),(1946,609136323133350497794323972231),(1949,123159597719686),(1950,8523358249),(1952,1008927277105954950),(1957,55528894382085),(1959,56628405936150),(1962,17047216301),(1964,12886466733),(1973,1148541614803255489),(1977,1153045214430617793),(1978,9445872500154369171649),(1980,126458869915687),(1981,1008885486267473929),(1984,56630687899713),(1987,262469584605138265085242023957),(1990,2150187977402091431328198667976710),(1992,139651399532649),(1994,1035953271506542656),(1995,1035937878343753792),(1997,126456722956352),(1998,125357211328576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753348 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x315c1ce83df12d5 0x15443df880309f6 0xe435e8595092a 0x13443ff880d19e6) (w 0x20243fb81970fee 0x1ffc25087fd0ff2 0xada01cc0b709a2 0x14a41728aa301b6)) (q (w 0x2024146868b052a 0x2fa435483e70ff2 0x2dc65e84650d82 0x13443ff84a10ffa) (w 0x5cc3a84197892a 0x12c0dd874d06fe 0x65a0b9c2c3058a 0x2fa42328173051e))) (q (q (w 0x20241f386c1197a 0x170424a85990ff2 0x1ffc25087fd0d52 0x20320b9c0b709a2) (w 0xe601c817314be 0xe20b9c4a91cb9 0x29b201cc0b70672 0x1e8a05bc7f70e46)) (q (w 0x2444241848b1316 0x24520cbc64d042a 0xfec1f9801f0952 0xe2c24484cf098e) (w 0x1d543ac863f0fb6 0x1fe44048c9f032e 0x1ffc35485ef0aa2 0x2a405b419789a2)))) (q (q (q (w 0x122424589450f46 0x2284338880d0906 0x15443fc8809032e 0x155c401864d0bde) (w 0xe44038599092a 0x201a054c4950abe 0x78205bc333129a 0x65e3268adb1746)) (q (w 0x32d438187650fed 0x1fe42448cbd0f12 0x7d4403864d0bde 0xcec2af85571006) (w 0x125401c80b70152 0x2dc05481970b32 0x2a601c88070bde 0x125205bc213069d))) (q (q (w 0x16244d741bb8abe 0x228468a86370376 0x1ffc3fc88090c9a 0x1b0401c880709a2) (w 0x155c2af84168377 0xcec109c75903c3 0x19347418d15059e 0x1b8c10d87f91012)) (q (w 0x1ffc35489c10d82 0x201c24a81bb09a2 0x1da41e641bb8072 0x305c38181f90d02) (w 0x65c76c8cb483f3 0x193419686fd03f2 0x1fdc3b2835c83f3 0x157c401864d03f2))))) (q (q (q (q (w 0x1fe440481bb0aae 0x201c26f84950b32 0x210a054c0a90072 0x1e72054c0a90072) (w 0x203c07f88030f36 0x1ffc3db80390152 0xb643ff403989a2 0x2a601c852709a2)) (q (w 0x129c1c583390cad 0xc141788aa3099e 0x1fdc07f86c11dda 0x149c3fc88090152) (w 0x13443ff87fd0072 0x32640d1808e8153 0xaf40b28ad90246 0x283436b82e513ae))) (q (q (w 0x13a440080a901b6 0x2af2054c4d10ffe 0xe429380a9151e 0xd3c0ab84808153) (w 0x200423e871d063a 0x6ee26887ff09d2 0x1dfc0dd8dad101d 0x203401c85410a72)) (q (w 0x29440041bb8152 0x7e626887ff09d2 0x235c3c186a11475 0x15941f0871d02b2) (w 0x192c0d58ac4842b 0xc4c44382c9100e 0x200427d805b01f6 0x13443ff880f09d2)))) (q (q (q (w 0x201c02d8a6e8437 0x3b0c10d83bb07be 0xb9417a8215101e 0x15940fc87f70376) (w 0x20342a085390efe 0x1ffc27488010152 0x110202dc03909a2 0x12c47740a989a2)) (q (w 0x16c401404b9372 0x2a6054880280b7 0x42c3c183a910a5 0xbc3bf848f0a02) (w 0xe43df85410a72 0x2a440088031256 0x28343f7403980b6 0x13443ff8ad302ca))) (q (q (w 0x16c40180a91002 0xaea01cc039101a 0x18545b6405b81b6 0x106401c84d10c8e) (w 0xe464341bb87a6 0x86e1dd8afe83f3 0x1b1c61085070e01 0x19c433a826517c6)) (q (w 0x1cea127c6b30642 0x841348c6701c2 0x1d142c781050b46 0x1af43b4876d0bae) (w 0x192c326880711c6 0xfcc02483bb049e 0x1acc3fc880907f6 0x17e426f84d10ffe)))))) (q (q (q (q (q (w 0xc42127c039100a 0x321437b426981d2 0x1d72156c6bf0d02 0xf4457f42d99c96) (w 0x1da463380010042 0x1acc20b87510e96 0xc463438105094e 0xc4e1fd845915fd)) (q (w 0x552190cb3f056d 0x2f6c3f8864d08be 0x20242c88ea9136a 0x7e40548039100a) (w 0xba4132839882ab 0x131c61089bb11a6 0xe241968b090a1a 0x201c6f181710cc6))) (q (q (w 0x201435987f902aa 0xfb426887ff0072 0x7e405488011006 0x266c4c3433b82b6) (w 0xd7601c8805101a 0x2a440084710375 0x5c421585828377 0x216c38e878f0376)) (q (w 0xcec407856706ba 0x6ee05488011006 0x159c38e878f0d2d 0x57c0aa88068677) (w 0x126c0b887a31bc6 0x203419d880f07da 0x149c26887ff0a66 0x2a440088030376)))) (q (q (q (w 0x203c1a4850c82ab 0x203419d858502c6 0x149c26887ff0a66 0x2a440088030376) (w 0x38ac383415582aa 0xcac0ad832d016e 0x203c0aa855117e2 0x14cc298880d0676)) (q (w 0x20240dd85270a56 0x200426887ff0ff2 0xd720aac8030152 0x13443ff880d0a66) (w 0x269c10a842a82bf 0x1c743c78255146e 0x1aec2b3885b08fa 0x1acc45f815f0f7e))) (q (q (w 0xe44028155124e 0x200440184d10ffe 0x1bbc43141bb8152 0x58c4c582290a4e) (w 0x93c241848b0f46 0x57c30c84570aca 0x1ff449386b3117e 0x1ffc01c880502aa)) (q (w 0x2a4400880309a2 0x10aa10ac1bb101e 0x3a1478542298a72 0x20041f9824f08c2) (w 0x7e449386190152 0xe440281550ffa 0x5560dd880f09a2 0x15441968cff0a19))))) (q (q (q (q (w 0x1e8c0aa84831316 0x203c10a82291a66 0x556401815f0376 0x1e1440680a90dbd) (w 0x20243fc8039100a 0xe60aa87f701fe 0x2a625f8221067d 0x3fe39181650879)) (q (w 0x3fc015896308b9 0x3fe0528723068a 0xdc7b9841d1735 0x29cc110888b0a7e) (w 0x3fc05281651132 0x107434840ff8e46 0x29cc29f80371ee6 0x3620aac72302ca))) (q (q (w 0xce40b287230ff6 0x57e0aa80a901fe 0x123c2c585511341 0x55406c815f15be) (w 0x2a40b280ff0e46 0x1c8c7ba40ff814a 0x57e6ed881a82ab 0x2a43ea833f1702)) (q (w 0x1bfc46341bb814a 0x2e1c25786871036 0x6ec01c80cb1626 0x3641e185f3035e) (w 0x294054833f10d6 0x32e0aa80ff0e46 0x55643a82591151 0x1c8c37a86cf0229)))) (q (q (q (w 0x2940548adf02ca 0xb7c01c41158196 0x21f406c828f0376 0x2ca06cc0a50152) (w 0x4ac5758aef01da 0x1f1424f89b70d22 0x3641c6858d123e 0x2b7c08a830b14fa)) (q (w 0x5dc05281650152 0x2ce07f87230196 0xdbc51e80f5072d 0x2a40638b5b171a) (w 0x139439180a502ca 0x11c46cb40a98166 0xb404f820c8167 0x1904348402d8832))) (q (q (w 0x3543a48756813f 0xa6c0cc856e818f 0x8843cf82b7057a 0xbe41748e808197) (w 0x56c7c089fb176a 0x32c0218107118a 0x23840bc8a888197 0x221406540d9871e)) (q (w 0x1a9c2fe80d910fa 0x2a40e489db139e 0x1bd434c89068197 0x57a065c0cb0a7e) (w 0x194c18840d98e3a 0xab4529870311be 0x218c29385311016 0x36443e8893071e))))))) (q (q (q (q (q (q (w 0x1a9c2fe881b064e 0x2a406a89db139e 0x32e065871d0392 0x14fc5d986a1120d) (w 0x231420240cb8196 0x32c11082e50152 0x364462883281b3 0x32e06582e50152)) (q (w 0x21f456b80db0d1d 0x7b206cc389071e 0x12d412d88450c26 0x3fe6af8aef1662) (w 0xd340ae866f1d55 0x1cc418f8741069e 0x21f441280e10eaa 0x35ec15181ab01fe))) (q (q (w 0x5f40c6868f01b6 0x3640b689670c5a 0x17042c88c5d09ee 0x77c0e483ed01aa) (w 0x1ddc065828f0d56 0x224c2bc80a90bfa 0x17f4679877681ff 0x254437b41158152)) (q (w 0x3a02095c2e50546 0xc9c36482330096 0x357c34688991662 0xa3c054862d0b3a) (w 0x1d3a0aec8930d56 0xc9c65a815f8096 0x1ddc06a8d5f1132 0x8cc0af41798152)))) (q (q (q (w 0x34fc44c8b31064e 0x3540bc844b183e 0x5e65a980a90eee 0xa3c00280c11f19) (w 0x140c68178800b 0x285409589a902ba 0x2bbc34c84a30966 0x45443e853f15ae)) (q (w 0x224c0ef81c901b6 0x17f43bb86ab01b2 0xa3c347828f0152 0x2a42fe87770196) (w 0x1ddc4fa80ff0af2 0x32c14785790bfa 0x2b7c48440c18152 0xe4c72d40cb9a7e))) (q (q (w 0x18e408484e3040e 0x35417c82e9030e 0x11a4466855316d6 0x399c17280cb1116) (w 0x2b94054877704ea 0x24fc5a980d10dae 0xe430485790d4e 0x2bfa068c2210182)) (q (w 0x1ce40e88a2b009a 0x1d9c3ae8cad0e92 0xbe409d82e90286 0x39406f860901aa) (w 0x1ddc2bc8893118a 0x2a406080390c12 0xc8c18f80c6809b 0x4140c08275027e))))) (q (q (q (q (w 0x133c34384a91caa 0x21f41c7804d14a6 0x1ddc2bc80d11126 0x2a406080390c12) (w 0x3460ab8b7e809b 0xe3438e850d1131 0x134015827501a2 0xe4304877707da)) (q (w 0x1bd2026c0a90182 0x306366876f16b2 0x1bd206cc32f11e1 0x190a07fc6f316e6) (w 0xe242664109866e 0x4ae50086e2822b 0xfec1f9801f0bbd 0x11d40368b92803f))) (q (q (w 0xc9c546406d8c1a 0x18344bf806c8277 0x222c1108898827f 0x176470b85dc82bb) (w 0x61e1ec80c282f3 0xd0209cc3af0271 0x5943de41af8cba 0x746465888a8377)) (q (w 0x108c2a341f99112 0x122c67e42078832 0x20cc37d80ba842b 0x2d2a110c89912c6) (w 0x1c640878b4d1682 0x375408e8c990172 0x22344b180970046 0x8e1a2824b0442)))) (q (q (q (w 0xe0459483db195d 0x2f3c42c88ff0032 0x2a544728b51006e 0x130c45240978962) (w 0x228c289824f8e2a 0x13941ac889b0a96 0x48c6ea8bdd08ce 0x28a401f8849161e)) (q (w 0x12c407a8c2d0012 0x252c54a84490a4e 0x2c6a04bc023012e 0x2c3c1c083090322) (w 0x3d454a894b11ca 0x24d4272854a8323 0x1546ef8caf0a26 0x43464c811f02ca))) (q (q (w 0x252c54a844901ea 0x6441d8809684b3 0x25e0118a9504b2 0x6461d98b911c01) (w 0x6441d18b2f10dd 0x154446588a50ad6 0x226c127889b10fe 0xd640228533008a)) (q (w 0x2f7423382e509ca 0xfc42482bd17ce 0xfe078812310fe 0x64629984c31135) (w 0x64402284e50641 0x3c408f80fb0672 0x3afc6d8419190fe 0x93e0be81991136)))))) (q (q (q (q (q (w 0x22742048e7510dd 0x1c4c38a865d09ea 0x25422383670d76 0x104187846f06b2) (w 0x14cc12782bd17ba 0x644452872f008a 0x21fc006889b007e 0x3c408f812302c2)) (q (w 0x7a430b8138807f 0x1984128865d0ad6 0xe204ac7130e2a 0x2a3c452413983e6) (w 0x11429980950323 0x11bc1b1835906ce 0x1a6c15e82e509ca 0x4dc55281a30d2a))) (q (q (w 0x3c40068123007e 0x1b6c44d403f90fe 0x1ec402285330fa2 0x20401c84e510de) (w 0xfc20f89fd010a 0x226a005c87f0016 0x2c011403f8fd2 0x293c38a400b812e)) (q (w 0x2f0a04ac5670e42 0x4de146868b154a 0x22bc26383130815 0x22f430486af163a) (w 0x18b409b81490b7a 0x1abc5598a8f0596 0xcc03280390a66 0x119c04a89fd05ca)))) (q (q (q (w 0x4de006803117ba 0x1abc09b8a5910f5 0x119c04a89fd05ca 0x4de006803117ba) (w 0x1824352826b0f0d 0x1eb443586c10672 0x25409b888b110a 0x1940188bdd08ce)) (q (w 0x474091804501f6 0x2e343f384530072 0x3c400581bb02ca 0x25c011800d003a) (w 0x5945a382028017 0xc627282b6801b 0x2c0068b470f91 0x1aec20d40958046))) (q (q (w 0x4dc47c88a4826f 0xd641b381310a3e 0x14cc15b82e50612 0x2c6c43f86a9012a) (w 0x3ac14d8031008a 0x8c04b800d0f92 0xc14109400b8016 0x2474741819705e2)) (q (w 0x14cc354848b151e 0x3632685ed0d82 0x21bc1ed863b09f5 0x227c08680d5001a) (w 0x315a018c1610f62 0x4c018889d03b6 0xc643f810d0012 0x1c401c819b1029))))) (q (q (q (q (w 0x1844f883f91136 0x4c1dd83e500aa 0x25643786030916 0x2514298838b0121) (w 0x194c32a82710d8e 0xce43388acd0e0a 0x2e7c6ac86f70c5a 0x13ec12f85510afa)) (q (w 0x21bc2458603012a 0x139437d887f113e 0xfd41dc8a508123 0x227432586bd17ee) (w 0x154400489770e0e 0x4341ed84fb0afa 0x11404883390df6 0x1ec408680d50062))) (q (q (w 0x113c5e0403182c2 0x1022048c4e51216 0x74a098c44b088a 0x36c444d82a11ef2) (w 0x36c444d419784ee 0x4c0cb80391286 0x45403e89570bc6 0x114251887f02fa)) (q (w 0x1f408f80db0122 0x4427d856d130a 0x43435d84ff0f9a 0x94412b8062822b) (w 0x11bc1b383590e26 0x1f408a82b5032f 0x97c0b087b10026 0x24402285330d42)))) (q (q (q (w 0x4427d856d130a 0x43435d84ff0f9a 0x45643f8031114a 0x2f9c15a8117032d) (w 0xe20cbc6a10026 0x19403d88fb06f2 0xacc389811f0cba 0x4c237836706b2)) (q (w 0x68e0be81610f62 0x65c0d18a19056d 0x2440228533022a 0x15b435084a3130a) (w 0x1aa427d825f09fe 0xc445287cd0d76 0xc643f8011021a 0x322048c3db0129))) (q (q (w 0x24401840958be6 0x25c43f80230016 0x226a018c1610f62 0x17f444e8039015a) (w 0xada048c5f30c12 0x1cf42d941158d3e 0x14cc54788a51bae 0xc3c184846f008a)) (q (w 0x3aba0cbc2e509ca 0x65c15e836b02fa 0x1ec02980390c12 0x21bc009811900ca) (w 0x1a840be82b480a7 0x1ec01c8a0703b2 0xad20d1c10d00ca 0x17846be870b0fd6)))))))) (q (q (q (q (q (q (q (w 0x2abc1f286bd1e6a 0x75c5758f7a8377 0x6ec15a81ab0532 0xe412d886f0026) (w 0x362409782e28377 0x3cd42f082491afa 0x74c2ca81ab00c6 0x5f4158821d16f6)) (q (w 0x4c00880390376 0x96c1f286bd0012 0xad40f189e08023 0x24dc44d8299071e) (w 0x96c0d18011015a 0x4c048836f06d6 0xf94029886f0d52 0x46086887f0cfe))) (q (q (w 0x70c0cb807b0249 0x14c008846f0566 0x19fc43f801307ca 0x263c3ab4011821a) (w 0x14e06f8739176e 0x8c4299854d01ca 0xb94272846f008a 0x496354889f01aa)) (q (w 0x2bac097c2990569 0x74c038817d0f62 0x17cc12d81b31c9a 0x18c42958760832f) (w 0x2b3443186750c66 0x11d43d8889b0916 0xe449b8285059a 0x4941b5825b032e)))) (q (q (q (w 0x354008889d0be6 0x19fc43780430026 0x3fc022401190fe 0xb743d888a5001a) (w 0x24dc1428a3108ea 0x227c06a835f0502 0xad41c78e32801b 0x49623a82991136)) (q (w 0x184281870d1ea9 0x2bdc0f388150d42 0xdd4092820d032a 0x434009807b001a) (w 0x170433f886f0d52 0x75429883f0801b 0x5f41708a530996 0x227c15b82b501b6))) (q (q (w 0x314146868b0d52 0x2541df82c90586 0x10c00680390366 0x3618e867f10de) (w 0x4643d8806506f1 0xff2062c10d038a 0x1ec403b8063013a 0x7640ea81ab04ee)) (q (w 0x16541f286bd021a 0x293444d819f11a2 0x21bc0be80c501b6 0x177204ec0130cfe) (w 0x8bc2d8835f00b2 0x149c02286f70826 0x1ec425184c91546 0x27416e80710d46))))) (q (q (q (q (w 0x226c2ca819f041a 0x31406d82b1149a 0x1aa4004801302fa 0x19fc43783e50d7a) (w 0x4344b282b480b3 0x227402c83e50d7a 0x19fc4378091001a 0x35f202cc87f0022)) (q (w 0x178479a835f1462 0x7040098aaf03d2 0x2740be8a4c813b 0x2b408c889b01b6) (w 0xf9402c803900f6 0x434006889d0d7a 0x19fc43780910022 0xf941e5400d90fe))) (q (q (w 0xe202cc10d0d7a 0x276032807b184a 0x226c056c19b0071 0xeec5268095018b) (w 0x27408c806301b6 0xa3415a409582fa 0x2aac01c81b30586 0x91c02c889d012a)) (q (w 0x344c9825504a6 0x244008831d021a 0xc443f867f10de 0x3601180970016) (w 0x11446885330321 0x3417284e5061e 0x8c43f80310022 0x360058013012e)))) (q (q (q (w 0xb9406d854d03a1 0x39340d188b68023 0x1ec01c80651192 0x393419c88b68063) (w 0xe403281a30062 0x2084568403180f6 0x7e4299803104b6 0x159c01c80111d86)) (q (w 0x377c03b807b0aa2 0x19fc0228c990242 0x4340068165014a 0x2e01180970016) (w 0xae2006c6a1056d 0x1022008c0eb0536 0x43408584071802 0xc6075824c8047))) (q (q (w 0xad202cc92109fd 0x31ac38d40918d42 0x25e0b08d54812b 0x47c02a800d09fd) (w 0x9ec555400d821a 0x14e357805280ab 0xa04ec69b056d 0xdb208cc87f1dae)) (q (w 0x496468820d1572 0x646293848709b5 0x6446d840a7814e 0x654643889b0232) (w 0x2f4a0c8c17d033e 0x21fc038886f0a9e 0x724302800312e2 0x4620cbc00b02fa)))))) (q (q (q (q (q (w 0x2c3b185a91616 0x1ec20d1c2bd02ea 0x83413f8197832e 0x1d8c35081910c8a) (w 0x5d415b82990016 0x1140d18039057a 0x27449a81250e3e 0xadc14c82bd02ea)) (q (w 0x1cbc0c88044813b 0x1d8c005809d033e 0xadc35082bd02ea 0x1143e0800a813b) (w 0x1a84053889a824b 0x4642d48bb3190e 0x2c09282bd02fa 0x1b440b08196814f))) (q (q (w 0x67c15b80390532 0x1b5c39280a71616 0x27604e82bd024a 0x29e26f8a6b1035) (w 0x326408e8719056d 0x2740b2800b09be 0x2c53588a4813b 0x24e43908432824b)) (q (w 0x7640be8a6b1036 0x137c274860515da 0xc3c00581758072 0x22c03284e5008a) (w 0x27410188590246 0x59450f8c990fce 0x69459189388117 0x13a4187800b1bb6)))) (q (q (q (w 0x1c6400b88eb146a 0x27400584df021e 0x5e0b2811d1932 0x1eb4435807102e9) (w 0x2742728045061e 0x2c01c808b02ca 0x2e464c808e82eb 0x5d2047c1651baa)) (q (w 0x23e047800b09d2 0x23a00bc08b002e 0xb4348408f8116 0x26b455d83ab0af6) (w 0x37545ea808100ee 0x5dc04784e9156a 0x2c00b872106ca 0x59404e8309061e))) (q (q (w 0x2d2c05340178116 0x11400584df021e 0x59464c811d09ca 0xb604e808b002e) (w 0x5c016817716f9 0x1f74570401782ca 0x34d45558202805b 0x2c9c0cd8ad50a4a)) (q (w 0x2c26f80030bc6 0xb41b187dd08de 0xa016c017013a 0xb6005802d1d86) (w 0x20446bf8edf0005 0x5dc184830f0016 0x23e30280028117 0xb4005808b0072))))) (q (q (q (q (w 0x23943ea402d813a 0x6ac1dd8aac8117 0x39a46ba84eb113a 0x41c70340b9820e) (w 0x1c5c325865d113a 0x11bc30280b90aa2 0x234443f85a90072 0x274016830f0116)) (q (w 0x112016c00b002e 0x5c04e84e5024a 0x1bec092402d805a 0x5c04e84e5008a) (w 0xdc46e889a8173 0x1e2c2ad84e6821f 0x1a9437182cb1266 0x10ec6138c9e824b))) (q (q (w 0x18dc083889f0ab6 0xeec0d58e9682eb 0x236c2758d75113a 0x1f74317889b02ea) (w 0x1ae46db4175820e 0x1afc3418cc1113a 0x14d40ba86e10d0a 0x43c43781250a5a)) (q (w 0x3542d480390ba6 0xd6c184830f05ca 0x11bc118800b020e 0x2e445286a50fba) (w 0x13940228017005a 0x1b444e402d813a 0x46400185ed0ba6 0x2c3ee802d10fe)))) (q (q (q (w 0x5e00b809d061e 0x17142ac833709b1 0x35451f8da71a2a 0x1b0407a84e9110a) (w 0x2a4022864d0bda 0x1d52016c0170016 0xcd434280af0f96 0x3ec16482c7065e)) (q (w 0x19403587330242 0x6cc6d28e4d03a6 0xe442187ad15da 0x206c3908ae111d6) (w 0x2a402286a5005a 0x13a43cf88850086 0x5c07a84df01aa 0x594005801b0b82))) (q (q (w 0xb6765800a8037 0x6c00b80f510fd 0x36c551401b805a 0x2c25282a5002e) (w 0x1ae03d8038805b 0xa72036c7730b19 0x220c045879f1022 0x27600d801701ea)) (q (w 0x1b4576862f1c41 0x1c8424888eb1102 0xe43028a6b1116 0x3e40228121013a) (w 0xf7403e800b0116 0x5c07a88830f3e 0xb443f406d8036 0xb4036801701ea))))))) (q (q (q (q (q (q (w 0x3d4016834512c2 0x1c84475406d802e 0x21fc0b2808b014e 0x220c3018205008a) (w 0xb400d806d127a 0x1f6005801701ea 0x1b6c566862f1101 0x1eb45be803915da)) (q (w 0x122c58b8038813b 0x29c03d813e814f 0x27440d87851102 0x21fc0b2807d0f5a) (w 0x24f43018205008a 0x22c26f80d500da 0x6c441800b110a 0x5c07a802d0f3e))) (q (q (w 0x2f423980a28017 0x5840fd828315e2 0x2ccc37840178102 0x1ac40958d1e8037) (w 0x7ec0d48054805b 0x38ec45140558016 0x1bc41b386f680db 0x1f60f7803880f7)) (q (w 0x16d40f783570071 0x1b403d8c5b0b5e 0x36c0b288a50672 0x34b46ec889d0016) (w 0x59408f870f11ee 0x22e26a810d0242 0x2c08f80db00d9 0x276086812102ca)))) (q (q (q (w 0x38041a58f2511e5 0x28e3e6856d1d8a 0x27405189a11149 0x5943878345113a) (w 0x2762a8810d0242 0x1b42a1853b0029 0x2c04e83e10116 0x47c06d812102ca)) (q (w 0x1540504015821a 0x6ac75080630072 0xce44748c8301fa 0x1544021800b01aa) (w 0x2c0c176893b0bd6 0x2c01b80db012e 0x32bc35d84fb0aa2 0x47c00988771242))) (q (q (w 0x3d2c1b94063821a 0x6ac17f89b913fe 0x15405089131606 0x25c021828f01aa) (w 0x13ec01b811f01b6 0x43400988771242 0x382401c40558016 0x18c45e88af00aa)) (q (w 0x2c01b80db051e 0x21dc4908caf0d76 0x54086811f0026 0x5643b82030027) (w 0x30da02acb710405 0x72c34686c10f16 0x1d646d2816f0f22 0x60c1478f310eaa))))) (q (q (q (q (w 0x8cc3a74063830a 0x25e1678c168117 0x18ac26082d910bd 0x380204ecae3071e) (w 0x157449840a192ae 0x28e1ed84b11a4a 0x1bd4289844f183d 0x1b345aa8ebb0de6)) (q (w 0x29e17289d9112e 0x2be3d784e90f59 0x14240518e3f10dd 0x2e62588d1109f2) (w 0x1a4207cc6cd171d 0x2b92087c56b0ada 0x159c2824119854a 0x4ae54b82a4824b))) (q (q (w 0x1e6209fc6230415 0x1ae44f341758d76 0x65e35d8a0a8323 0x15120cdc56d0c8d) (w 0x17c45dd41a38d9a 0x6ee0bb86268353 0x5a0e1c61f0c35 0x1adc13440178012)) (q (w 0x3a60748c9a838b 0x4da0bcc6b902f1 0x1abc1f3413791a2 0x76e35c85d483a3) (w 0xab20f3c6c11949 0x17f418941ef8cf2 0x7e60c18f3083e7 0x1b12102c6b10899)))) (q (q (q (w 0x1b743d5420b81aa 0x8761be86648427 0xe2117c2810071 0x9ec01c4195832a) (w 0x91e14280388467 0xe2124c60d0071 0x183c01c424d8c22 0x94e13e8038849f)) (q (w 0xe20f1c1e30071 0x23401c40898112 0x20e0418038811b 0xe203fc07f0071) (w 0x6f401c41998332 0x6fe0df8038837b 0xe20e0c1c10071 0x21c01c419d833a))) (q (q (w 0x7960f28038810f 0xe20f5c1eb0071 0x7c401c41e983d2 0xe60f6803883e3) (w 0x195a0e4c1c90c29 0x5f402d41ed8c3a 0x95e05685ba80b7 0x20c212cc08d0819)) (q (w 0x9a641b882f006e 0x2f5a08bc1170271 0x1aa44bc426b847a 0x9ee327860084e3) (w 0x1c8c44b80f710d9 0x18dc5668a1681ef 0x22f446e816b0422 0xcd44d484151032)))))) (q (q (q (q (q (w 0x36c07180dd065e 0x22f41818b0311e2 0x376c7c888c110f6 0x1aac0b280d501ee) (w 0x1c84391800b051e 0x9f60418de481ef 0x21aa13fc06b0405 0x14dc34842818056)) (q (w 0x84e31782128507 0x3ec2a886810dd5 0x23bc4bb8703050b 0x4a14ec64d0672) (w 0xbcc73c401380d6 0xa8e04481208543 0x11c448d8c4b0405 0x2fdc30585950b4e))) (q (q (w 0x3802156c3d90d7a 0x3bc3e442b198ca 0x17fc10942b3966a 0xb3e07d89fe856f) (w 0xf640cd8c650141 0x18142f6808d113a 0x15b427d40a18bc6 0x1f343ee89311c02)) (q (w 0x241446b834a85b3 0xbd445188351d8a 0xb7625882e50606 0x1f3216fcec50805) (w 0x289c60c83b11652 0xb7c45189ab1136 0x1c3c79d82dd106a 0xd2c7a042df8962)))) (q (q (q (w 0xb8e2588d090e1e 0xc2600583b71069 0x192c3448be51771 0xc2e0d9877b170e) (w 0x28bc06d89e301e9 0x20c212430f91ba 0x44435080588627 0xc415e82b501e2)) (q (w 0x2c0c06d88dc80b3 0xc0c190ced7063f 0x226c00588231146 0x674501432b806e) (w 0x226a1a4c2490b2a 0x1f2445183490642 0xb8e16e887705c6 0x11c401e812d0245))) (q (q (w 0xb647008b2909e2 0x1aec12c8957081e 0x45a01ec4b70d32 0x48468d803b06d2) (w 0xf4c49084ef023e 0x1aec3ee803d09e6 0x7a201ec4b90d32 0xec096836916ae)) (q (w 0x13bc08f81211a36 0x1aec27983d31242 0x1ba201dc4b90d32 0x1ec08bc8a30a66) (w 0x1a64005884f0242 0x346c762806c80f7 0x20d435d800b09e2 0x3b143d0412d8d32))))) (q (q (q (q (w 0x13ec03d85490886 0x22747008131025a 0x12dc005887f01ce 0xee3ee88350076) (w 0x81c08b8ec51509 0xf4126803b0832 0x20d4005884f0d32 0x1b201dc87f113a)) (q (w 0x2c43f803d81ce 0x13541c1840880db 0x31947008d25073e 0x115203dc8fd0962) (w 0xa6c60c83d90b2e 0x24845a780370696 0x23fc03d83db168a 0x23f425886bb0fba))) (q (q (w 0xe7c20082b080f7 0x144657411791fa 0x1ec08b82b307b6 0x37cc26b40518d76) (w 0x24258801280f7 0x45e16d89768027 0x4b644e8b710559 0xaf2098c3b11529)) (q (w 0x3c40cc8123062a 0xac607e8ab0840f 0xace0d982870dcd 0xaf216dc0f11549) (w 0xae218ac0f10332 0xa6e579829b015a 0xc8609c8e2900f9 0x9740d68e8f1135)))) (q (q (q (w 0x67e0be8195033e 0x45443f83770bb9 0xeec44e86b91766 0x27ec28581ab036e) (w 0x67c1068299020e 0x22943ee8323057a 0x21fa08ac2311bb6 0x4ae06d80f50256)) (q (w 0x454172826506a1 0x456194815b0256 0x45417b82651d4d 0x137c41188a3106a) (w 0x16e411385b6822b 0x5841238089017a 0x122c44d87b10b2a 0x19d4316862f0906))) (q (q (w 0xcac43786030ce6 0x5a05ec8231146 0xcd447840178126 0x24ea049c1150016) (w 0xa4a013c029004e 0xfe41e280270e9e 0x180c2458a83017e 0x22443787c90f62)) (q (w 0x194035808d0106 0x2c2e08093109e 0x2f46c0887e804f 0x177412d864b0776) (w 0x9242ca81f10bb2 0x376c45284df0d72 0x28bc2ad814c817b 0x1a1c25584eb10de))))))))) (q (q (q (q (q (q (q (q (w 0x504027832b0d06 0x1f1c0018e8110fe 0x2f444d8ed70c5e 0x213c08389ff01b2) (w 0x170404986a5113e 0x2c26f88231146 0x9e0058dbd004e 0x24ec68f82ef03f1)) (q (w 0x227c4278a68817b 0x4561478b990126 0xf2443783bd0449 0x2edc01b875f0c6a) (w 0x73444d872d15f6 0x4540c2818303f2 0x228c352889f109e 0x181404984df1046))) (q (q (w 0x23c43f828f1732 0x18a08ac0dd13fe 0xbbc4c684ad112a 0x24ec68f80bd0396) (w 0x16b408389ff022a 0x213c14780270c0a 0x2c04986a5113e 0x137c41188a30b82)) (q (w 0x18e1778d52804f 0x19c208ac1c31d05 0x10420a0c5150386 0x53621d86350862) (w 0x1894255846513f2 0xb1454e82c109d6 0x208c451889f109e 0x2c147809309be)))) (q (q (q (w 0x41c013889d0786 0xc43f832b10de 0x9c44e85ed09be 0x7940088202804f) (w 0x20d2049c06b0106 0xae20cfc02710aa 0x20d409580ad1a9e 0x4ae44d819f004e)) (q (w 0x20d4095815b1501 0x137c41188a3004e 0xc187887e8257 0x228c352812b0bee) (w 0x20d417e84df1046 0x137c41188a3004e 0x18f40c585a4804f 0x15ac700412b8d62))) (q (q (w 0x1f4c0c881a301f2 0x3194411419f8fba 0x73407c8e00839b 0x1f4c411819107b2) (w 0x7f452941cd8fba 0x79644d838f01ce 0x1f4c0f2840310fd 0x226c353819f0fba)) (q (w 0x4120cfc823033e 0x24ea02dca5300b6 0x60e1058183180a 0xa3c0d983570b5a) (w 0x1d520fec0fd0206 0x9c4176873304d6 0x24ec074818b05a6 0x3a60738591051e))))) (q (q (q (q (w 0x12c4046842f0029 0x6ac1678312802b 0x82e43b81e90406 0xd2c2b5809f11e5) (w 0x3fa112c5170346 0x89e1a08f5905ae 0x80a12ec1b313c9 0x12e4709883d19ee)) (q (w 0x150429c869084d7 0xb0605488308527 0x3c58a84451acd 0x2940dd845b0b06) (w 0x1aec0c8829308fa 0x9ac113400f8ace 0x99c12a86cd07de 0x216c149847f11ae))) (q (q (w 0x5dc19d802f0ace 0x10dc12e402f88fa 0x1e52064c3390192 0x345a0c8c3150062) (w 0x95635d85671686 0x99e0ba84270d21 0x1a4424f8017026d 0xfbc04c84270376)) (q (w 0x99a00bc56702ee 0x11dc12a409987de 0x159c25881b50e2e 0x99e0b28374826f) (w 0x2d3c26b8d070505 0x219c413869084d7 0xfbc0cb86908507 0x14dc0b842cf884e)))) (q (q (q (w 0x158a169c58b0b0e 0xb4e2e182d30ad2 0xb5e03580830405 0x2232194c6e51061) (w 0x33cc41a432b804e 0x184a1a8c87f0677 0xd660f481f1015a 0xad21adcbdd0e21)) (q (w 0x1a24345805b018a 0xd640d582c3051a 0xd3c1a982e504b6 0xc940ad88fb10de) (w 0x16e69987b10112 0x20d2062cb370089 0x16e1a8887f00b6 0x89a1a8c13f1171))) (q (q (w 0x10fc23e885b0cc2 0x271a113c71d0d9a 0x28dc46b85270946 0x159c35d871d087e) (w 0x16c67989df107e 0x20e21a9c6a902ee 0x28341a9435999e6 0x2b4088840686a7)) (q (w 0x89c240847712d2 0x11438e843f10b6 0x92c02642278ace 0x16c27482270f2e) (w 0x1a421aecb3706a6 0x16f21afc4990926 0x36c1c4862d1566 0x14cc2a689ed0596)))))) (q (q (q (q (q (w 0x89c3f48837015a 0x2d0c056809086c7 0xc543f48203106e 0xd8c1728159044e) (w 0xd4c02d835d13be 0x244462882e8123 0x20bc17e822686bb 0xd4c048886d06ba)) (q (w 0x46a048c05b09d2 0x2c0c06d8cc71a92 0xbd41a9c15905ae 0x244462883086bb) (w 0xd8c25d822686c7 0x244418805b06ba 0x220c7c0886a80b7 0x24402d887d1062))) (q (q (w 0x2461498a3680b7 0x7aa113c22f05a1 0x184c4dc822f0356 0x2e740d1831d0c8a) (w 0x68e00581770d76 0x15b44ea8eb303c9 0x24ec172817d0346 0x1aa435d80e71ca2)) (q (w 0x1b3438f800b11f6 0x228c02d886f02ee 0x796506800a8347 0xf1c08181b911b1) (w 0x16c0f281a283d7 0x79639080988347 0x68e02d82cf0345 0x21fa149c64b1771)))) (q (q (q (w 0x68e02d82cf0346 0x23ec168c0031119 0x9ea1aec87f0346 0x37429a83c90aea) (w 0x38ec18186e901c6 0x211c44282af051e 0xd1416088890be6 0x13a4435833f09d2)) (q (w 0x16c1ae881d067e 0x16e02d800b0346 0x7a20d1c7f30405 0x1c74017427b8356) (w 0xd76506883e805f 0x33cc02d833b005e 0xd8c59c883086c7 0xd96506879686c7))) (q (q (w 0xca21b3c4a919a1 0xd8c67988390bda 0xdae42a887c86d3 0xd8e1b483631062) (w 0x16403e8245134d 0x23412680ad0272 0xda62b58690848b 0x42c19081990405)) (q (w 0x5f413d436d821a 0x22a465d8a5704b6 0x9ee30e861f16ce 0x248424b8a9112cd) (w 0x16401882d902fa 0x5a410382e51652 0x1aa435d8325118a 0x226c3f7808d02ee))))) (q (q (q (q (w 0x1aec0bb87ef048a 0xd8c02d8045113a 0xa45f98998840f 0x5a2014c59108d6) (w 0xc8416c83db0742 0x93404687ef06da 0xa439f4169815a 0x226c3178e871976)) (q (w 0x81c44f889d02d2 0xa6354836300b6 0x4e40ab82e513a5 0x16604687ef00b2) (w 0x20d20b4c3951af1 0x16a014c2d10052 0x24bc1014207805e 0x4460ac80f10222))) (q (q (w 0x71c115828b03d1 0xc541ff866d0082 0x160410180230332 0x47c502810d06da) (w 0x1fbc0b181110daa 0x159c35d808d02b2 0x4461b1820700b6 0x3d6405341c78052)) (q (w 0x23141728ab701fe 0x92c194871d0d9a 0x18bc4ec873e814f 0x92c44780a70f2e) (w 0xa40e380038006 0x16402d402986c6 0x3e6c0bb86bb0bc6 0xd8c0148edf015a)))) (q (q (q (w 0x29e2f68b5280b3 0xbf44f6838907ad 0x2b405387970a66 0xa42f183631dbe) (w 0xa60148f9b00b2 0x29e088805990fe 0x33c0b18d33015d 0x934056807d0642)) (q (w 0xd8c04680a71062 0x3fa057c02900b6 0xad438e86cd032a 0x36a414682e51112) (w 0x2bc19289f5118a 0x164053887d1062 0xc82014c02906c6 0x7c202cc07d00c2))) (q (q (w 0x1dbc389823304a2 0x5dc38f86cd1d66 0x93404686bb00da 0x186195805b0052) (w 0x3a434885270979 0x275427b81750c8a 0x1644172871f0d9a 0x226c728806d1722)) (q (w 0xd1413d828f0076 0x18476f80d50d52 0x16c014808d0d76 0xcfa01dc32b113a) (w 0xec39084e90132 0x3e4348403b8052 0x5dc38f851702ea 0x2274765888c80c3))))))) (q (q (q (q (q (q (w 0x266274833e80db 0xee014803b0015 0x2340b285210245 0xec1a282c11112) (w 0x21fa02dc05b0052 0xa4005805b0076 0x3e38e800e8053 0xd7201dc04b1bfd)) (q (w 0xcec0148cf3001e 0xee287803a80b7 0x16c19d8cf313bd 0x9641d4805480b7) (w 0x24640e083d9049e 0x66c4ab869080ab 0xf64127808d18ca 0x12e42ed8384814f))) (q (q (w 0xf640c38ac31252 0x1c7c0cf40af9bc6 0xe3c10240cf8c06 0x21bc067803c81d3) (w 0xa4053805b0052 0x29c00b403d8656 0x93c05740f98e42 0xf407c8098815f)) (q (w 0xaf201ec02900b6 0x2b42dc89f70dda 0x333415e405b8b2a 0x16e42dd89f70896) (w 0x3fe2ca8249015a 0x27dc4d983690619 0x924056805b0a36 0xf044f8405b8b2a)))) (q (q (q (w 0x8d46f8866f0e72 0x4f45f5852b06aa 0x16ac07280df0286 0x1aa406a8a4d0eba) (w 0x4f45294111871e 0xe3c06a8df10622 0x1ca09ec5310a56 0x18cc524818f1d12)) (q (w 0x27c474c83c108c2 0xe3c0f984850042 0x32b433e831080e7 0xe3c0888073027a) (w 0x170441a886f1136 0x2c9c0aa80d509be 0xf4053804500b6 0xd0428e405b8052))) (q (q (w 0x1a440fd81ff0ad6 0x95c28d844b0c92 0x165412480ad0b72 0x1b5c395803d0052) (w 0xf4437803f00b6 0xcac01480a700b6 0x24201fc03d0016 0x159c35c871d1a7e)) (q (w 0xf401f804500b7 0x76a039c1770052 0xb0c163831d01f6 0xa3434d86a10356) (w 0xed401982bb0072 0x112c3248223045a 0x2b42dc85bb13ee 0xce01485950492))))) (q (q (q (q (w 0x20ba01cc8c3106d 0x55c01c87e91186 0x20c18a812305ca 0x2bc2b381bb01e2) (w 0x2bc02d80730066 0xf401481770ace 0xf41254033807e 0xa01cc03f09d2)) (q (w 0xe444785f7007a 0x2c01f84e90066 0xf140334003807a 0xe6001887e8067) (w 0xb04014800f06d5 0xd4a01ec0030072 0xa407c883105ee 0x1eb201fc0390006))) (q (q (w 0x374c0278067048e 0x27fc18e83350e9e 0x180c423810711e2 0x21ac0468122809f) (w 0x37406d80e3009e 0x20c44b087211c76 0x170401f887d06d6 0xf444480390052)) (q (w 0x2c418403d8006 0xa46e080ca807f 0x222201cc0030072 0xfc0018039166e) (w 0x2272001c03d0006 0xc2a01cc0030c52 0x13f427d86990776 0x384138403d8d76)))) (q (q (q (w 0xcd41728952807f 0x213c45180610292 0x22741ab828f113e 0x17d444f81fc809f) (w 0x314c44d804f113a 0x227441a806d1e9e 0xe600186a90072 0x13e7a780fb0079)) (q (w 0xc2fa80390ace 0x19e18e8d5080c3 0xe403081e506b1 0x1c740338b5480c3) (w 0x264679883280cf 0xe4274806100db 0x1c74240843e8073 0x1ce412886480c3))) (q (q (w 0x35cc06781cd10dd 0x2ec2048c8350df6 0x363c26087550b26 0x1ce3548b0300e6) (w 0x1d540b783670e65 0x1ce03982ef0db2 0x8f413083351d69 0x1d52053c28f035a)) (q (w 0x35401f87330f4a 0x6142628a7a807f 0x29c01f80731812 0x16b475c80d50292) (w 0x228c01fc28f0c0a 0xe42e0889f0122 0x10a2039ccf30006 0xc940d688ef0562)))))) (q (q (q (q (q (w 0x2461478149142a 0x1c840b282a7002d 0x22e4048883e802f 0x283400e80d50d52) (w 0x3c0dd80170006 0x3e03985670072 0x3572048c01d0121 0x36bc13940af8c82)) (q (w 0x38403a873904c6 0x2743f181d9008e 0x223c0c281c5137a 0x18140338125015e) (w 0x9d404788931096 0x26441982290e3a 0x1ae469f8003011e 0x3c039803906ca))) (q (q (w 0xe61db8002801f 0xb24703831d0525 0xe441a40478366 0x1c4201cc00f0016) (w 0x1a6c14c8bd1035e 0xcbc19a875480cf 0x25f434840738f0e 0x18203ac6990da6)) (q (w 0x2694417406180b6 0x27605582771072 0x11c1dd86990185 0x2882023c56716f2) (w 0x2ac4178acd0db6 0x39432880528157 0x173407d84c91c0e 0x7ac0d9803d0a66)))) (q (q (q (w 0x2cdc41c883b105e 0x30e35486050d76 0x752055c2770155 0x14c0c9831700d2) (w 0x2a8c3e8874701be 0x27a45158073066a 0x1e9c040811b01f6 0x14cc5db898f0156)) (q (w 0x3c459b883b105e 0x2c06181bb003a 0x14e354860501aa 0x159c01e80fb008d) (w 0x1a659b8838808f 0x66c04281530d21 0x1a40dd83d91bc6 0x2c2b38053008e))) (q (q (w 0x12472640478c0a 0x1d542e587330cd6 0x1a2414b8145003a 0x23641638203066a) (w 0x263c07d810d0592 0x6cc01e8533176e 0x35459b88391076 0x11201ec6a90c0a)) (q (w 0xc0bb8061008e 0x1ed2023c039001e 0x274325831d04ba 0x16c42d847d005e) (w 0x1814007800b02ee 0xe402381630006 0x2cdc05587a6805f 0x5c4011404982c6))))) (q (q (q (q (w 0xf646f18209010a 0xf40dd80f10092 0xc023802f008a 0x564007800b0ace) (w 0x2abc4fb400f8072 0xbe749867a8047 0xe404c83b71065 0x3e001800f011e)) (q (w 0xf54534403990fe 0x3f40c1403d851e 0x5241ab8f4f0366 0x2444184047851e) (w 0x13c44180170376 0xe42b38847110a 0xc00786050d56 0xc7412e88828093))) (q (q (w 0x216c23e805b0c96 0x3c30281771112 0x20c2029c0390006 0x14c024800b166e) (w 0xedc1604049801e 0x2224001800f0072 0x3a4c05e4053801e 0x2c644c6873900b7)) (q (w 0x3d3c4418283085a 0x364083831d0eae 0x2e6430288f1014e 0x16b442a88310e42) (w 0x12443e8053051e 0x3c0018885108e 0xb945d240618072 0xc744ff83710396)))) (q (q (q (w 0x1a612d88f1020e 0x2bb40b3804910fa 0x18413a88310e42 0xe601c800f0006) (w 0x14c0ad84bb16c9 0x3c01c800b1062 0x327c33940038006 0x117c007c5550386)) (q (w 0x364c14a81ad0366 0x27d44fd8e7b0a16 0x9d43028325020e 0x368472783ce8073) (w 0x14e5df848c8093 0x13b42ad81151631 0xbec3ab876d0092 0x1a2c0d681b30362))) (q (q (w 0x41c4fa89fb0d0a 0x2c41c404985d6 0x1ce14785ac80c3 0x10a2040c00b106d) (w 0x343fa408585ee 0x364a580f50dde 0x1aec0da8d110129 0xb94531408f8962)) (q (w 0x135406d844b1606 0x2602048c5431a0e 0x43c27e808f01f6 0xc25886bb0122) (w 0x1cac006808f8d9a 0x20d2006c0030d76 0x30041ad40959672 0x1a440da8d1108ee)))))))) (q (q (q (q (q (w 0x3d4224829b021e 0x3404a8a951296 0xc25886bb032e 0x43c05181b4801b) (w 0x2560bb86bb1a4a 0x10420488771241 0x5f426e84510706 0x2345818ba501b6)) (q (w 0x2a54538839f152a 0x1cac0ba8691073e 0xc00688fd012a 0x1fc204400d82ee) (w 0x3bc1c189210406 0x5dc2588b3509aa 0x22aa020c691073e 0x20da04cc003198e))) (q (q (w 0x29041c483b10872 0x80c477831d1772 0x20e441f81591532 0x22ac07d8b430132) (w 0x12c412a84771972 0x5dc35d8003036a 0x80c09888368133 0xe2406286ad02b2)) (q (w 0x3d426b8a270a4e 0x11dc65c8099008a 0x3412a8b43036a 0x23ec00184b10d76) (w 0x6d400983e88133 0x28e04788a2813b 0x26435d809d0005 0x4c54c8c18813b)))) (q (q (q (w 0x5dc21180030962 0x26405186d7013a 0x188204ec099059e 0x5dc11782330c8a) (w 0x26404e800a8147 0x140c069829e8133 0x165c19e84770d46 0x145c38f8b9d133a)) (q (w 0x5dc25886bb0d9a 0x82c0be8a68813b 0x35445c8003011a 0x23bc4ff81b90472) (w 0x344404a88b501f6 0x3447e80a30962 0x1aec04c8a1b0032 0xc0c5d240a78006))) (q (q (w 0xc046820b02fa 0x344447e80a3014e 0x1aec00c800d0962 0xe92006c0990006) (w 0xdc49086d30b2e 0x13e40068b350082 0x26400c88fd012a 0x5dc00184b10d76)) (q (w 0x9340ce8138801b 0xd2c6644041810e 0x21e25881bb1a12 0xb8a04ac2f7063d) (w 0x12c438781bb0106 0x1f204cc00d0006 0xc740d5871b0ba2 0x240403a88ef13fe))))) (q (q (q (q (w 0x5640dd82d7075a 0x12c44be86bb036a 0x26445580fb001a 0x66459140758006) (w 0x1cac35d81bb00ce 0xc03a800d010e 0x9aa033c0750016 0x1aec5a181b512fa)) (q (w 0x1d403381770962 0x20fa006c003001a 0x3ec04780678a46 0x1aec00184b109fa) (w 0x2747a788b480eb 0x3427e80fb00ea 0x1aec68881b507d2 0x306203ac0030962))) (q (q (w 0x13f4085820301e6 0x1aec2588d11032e 0x10bc03a86d70006 0x13f4688810b0406) (w 0x1d600184b10d76 0x2ddc44d82b71145 0xc04381bb01e6 0x22d203ac075001a)) (q (w 0xc94042404f809e 0x1d4184800c810b 0x13c00b806680eb 0x34477831d08fa) (w 0xc03a88ab01f6 0xcbc00e8316809f 0x5641018e3b01ba 0x3542588b43027e)))) (w 0x13c47789ff00e6 0xc45580fb0c12 0x27c00d00ea 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,2089172),(2,262474118335216235877002027027),(3,345767763258634889695437556463690940997638),(5,1581108),(6,140202632470568),(7,1405117105972922713366865235401512440796921900),(8,11007057972),(9,968391030826131496),(10,968391031363477544),(11,1148544913673740481),(12,123709488275657),(13,77380587633862830148198610),(15,1012666387158558897180176982034),(17,574473397053909695616869638196),(19,1835095),(20,140203169316904),(21,16980287575),(22,7859258800049681301557),(23,31435465893736024822325253),(24,12617670708),(25,468422194901426183),(26,66800826099900788803485832),(27,15369674953),(28,4649142504361413845033),(29,10597068946268482497849020433747607307762993872900),(30,32040371439821719932796934),(31,4612163456068686880809),(32,1031434827398684712),(34,16912449588),(35,3911178174616077434921),(36,1405117107966845858965574137214838733055295529),(37,4161183751),(38,1139536065151549513),(39,9408839394919533060149),(40,9408848402120198135860),(41,831933489169016177323328208912),(42,1040457422434017320),(43,117661972291668),(44,8560325187527941095464),(45,20771337627075121854693708975929704453),(48,126450682822708),(49,563013729055580180),(52,77378373619172491760377897),(53,9195020328),(54,8301998720043560116277),(57,68723033874473),(58,140202766745815),(60,8560329696077853892743),(61,76775054691293803459494036),(62,1044926384022028328),(63,110510113611816),(64,125351036977204),(65,9195003944),(66,563013729458233385),(68,9731907624),(69,252559717098202302111119622148),(70,13490004008),(72,9335178518315958640693),(73,128102298976296),(74,7858875982535073472565),(75,69826370838587),(77,139103053725909),(79,1139541013222342862),(80,1148541064711839849),(82,139103322169537),(84,16980385985),(86,125905154768936),(87,9408979014206778736845),(89,9076843046387410673871),(90,68009973429038347224424508),(91,35738289020960),(92,626472017007631478548988051528),(93,963876433867817046),(96,5192928284428498097129128742862901),(99,17614380495505692020844087172137107460),(100,8191322712472894103593),(102,69823915677937124003561619),(104,10805059632),(106,67),(107,126457260597391),(108,5838954549),(116,563005484463366197),(117,10000425012),(120,10000310324),(122,14295408692),(123,1157548813655277761),(127,76170850062924568141922344),(130,3837377684775725768740),(132,69827176079407),(139,7932775561465181298750),(140,8322375767),(146,1148541615004549206),(149,4612154448320548741165),(150,9371977436918852427878),(151,103366643712052),(152,1031442526463107124),(153,10133946418),(155,5192928282312287594472423474921662),(156,1044931881580167208),(157,69827377504309),(159,105561505751093),(160,171523084306344884449166919560154700955689),(163,3355713563),(164,3355779079),(166,1393962650317601901917851426939341134230831148),(168,151102985293434281592451081359330470068230),(172,140202833797267),(174,1144053407936053374),(175,2068969206397961819525047444979716),(180,4280113054993777074253),(181,144296340689158281091032394228289358675972),(182,59380540940356),(183,218259904036963),(184,123709689569481),(185,549502932790976531),(187,163),(188,631419546256495281921452195974),(189,10134478901),(200,7084396474705987928104),(204,90718635196456),(206,125905155432488),(208,8560320682279919001733),(209,1108003719121780868),(210,139649050722388),(211,5903624663822449811465),(212,56631425884201),(218,1108007568553976006),(221,127008492937348),(222,96218475716648),(223,127005338427432),(224,127004801294376),(225,38085258954455229361668140),(228,128108541542441),(232,68725181620297),(238,68723839246356),(239,454899300049502253),(240,15053115179580162408514),(241,128104984256552),(243,572025876515356719),(244,792724804889280552),(246,21104030036376312076124459336202666028),(247,76472675504762084393787460),(251,2353007121981125211345342355881990),(252,262469584605138265085242023954),(256,144297005465474876941082745361102432223276),(257,9798992004),(262,102266259734690),(265,7858875982535073374249),(266,486445939260137489),(268,69827377405997),(269,896271856888782856),(270,38387305905895951288598572),(272,117656200593472),(274,633902378470199077181735837858),(275,77380661164111953107615784),(279,106114751766568),(283,57181517258799),(285,3355828239),(286,7449518127),(287,1013427027905683604),(292,128108608659496),(293,125908443381812),(294,128108474212392),(295,128108608430120),(297,97318524297256),(300,1044945627757707304),(303,138003139313814),(307,1153045212618522800),(308,864746109674258496),(312,50583239294995),(318,1013427027099820072),(319,80273543823400),(320,1139520662726672456),(321,9445881510652964077758),(322,64984301198781591218544663),(323,122604069830694),(324,1153045206041075745),(332,12550823988),(333,7859213776699468972072),(334,968343745853186101),(336,35738289086509),(337,87970997739560),(338,8322211925),(342,9371986446866886238354),(343,57181517570055),(345,7932671965476994662441),(347,959335446885081129),(348,97867541938228),(349,846774597487591476),(350,103365100077108),(351,563017031415865413),(352,1139534415010627648),(357,68726725247036),(361,9445881507353623863456),(363,9799016488),(365,125906027847732),(366,9408848402120196988981),(367,631419243766736421077440176169),(368,287234129043011769866463117318),(381,15089999660526313381934),(391,7858875989132344860732),(393,117108055777320),(394,103363018915880),(395,262463237744544753136515039236),(397,1135011022429847605),(399,7858875982535073431605),(400,8560325168284608544808),(405,1835222),(408,69823015378970),(415,1013427578131193942),(417,8389140497),(419,532528),(420,1040457422299242536),(421,139103053717710),(424,138551350878261),(431,123709689569425),(432,8302030245798761463872),(445,14647138180724011745284),(449,1135030266232520913),(451,69827176546369),(461,4612109407376003186714),(462,1108009218089869462),(467,9371986446866886279369),(469,1031448024021835924),(474,954875284611965060),(475,532521),(476,1026937276964839556),(484,309517049787010576661472133124),(497,549473243426676786),(501,138554371612844),(506,76775866352537745550262422),(514,1139528366354497600),(523,15053020595190753755202),(528,932334193106534532),(536,468425493705203782),(538,563010433339228201),(541,262470492037476332793527386156),(553,123704789999668),(561,1148541614803345601),(563,135800693096500),(590,70126220901794977823129734),(609,69827377799260),(615,50583239688212),(624,122060220711091),(628,15100207189),(637,122060220711062),(645,47833453936662),(646,8523358256),(650,562993938785738793),(652,8449599697538193727694),(656,10000244789),(697,9076811512392852299977),(698,2535571091334512887541831674511366),(699,9335178524913900683425),(700,139103523487844),(702,139653010940109),(703,1008921228382445729),(708,8523825199),(717,2150170652891555898194182501941292),(719,138551887888489),(720,1040453574143418566),(738,8523726907),(739,7859164237102091927653),(743,468430990793498671),(756,1130521714037350462),(757,17046528094),(786,67625804152854),(804,138554371571884),(812,19275956097154167004822750127324282886),(817,1040449725382860996),(830,55530907869257),(840,14631420108),(858,118207634620548),(869,117107988676740),(883,8191322712472826683433),(900,1139534415213011078),(903,127008023134343),(921,1787965337157812228),(922,68727664713793),(923,1751958533056086060),(935,252559716987521837668862312452),(936,14499618272979467206722),(937,14942340130748496445506),(938,1783483730447679532),(939,1819512527466643500),(940,1842030525603495980),(949,3252551),(952,14610298737421724516418),(956,3318097),(958,1139534415213011092),(960,1031381494171770897),(962,572025879267156034),(963,3910988990995329368068),(965,4612240021110173220910),(967,140204712927451),(969,66498779319632041920856128),(971,138552828133500),(980,69823350931504),(993,2150190453584585937943940529537028),(999,522450545680982061),(1012,563005484463366196),(1014,69825901404201),(1015,118210990178356),(1017,135254360244371),(1029,51131653275669),(1033,4612109407376003227674),(1035,69827377856565),(1037,1144038014773264510),(1038,1035951623716372582),(1039,4612235521357964099629),(1041,16980377814),(1045,4685801187111571103467229456957588),(1062,4362461216),(1064,567040920524285335530618921010),(1066,5839003701),(1067,6612323053149397508778612607746054),(1073,6936430685860395556916),(1091,69826370871318),(1098,57180980633648),(1109,1148541614467752086),(1117,35738289045525),(1122,532540),(1123,463922444504809545),(1124,69827377741886),(1125,8523849822),(1127,69827377504316),(1129,69825297276990),(1134,7858979576871576707132),(1137,807168341448901064183173947460),(1139,8254898198),(1142,9445872501804441968788),(1143,4161183766),(1144,5838979125),(1149,15436677225),(1156,1148557008301686972),(1159,56629211242532),(1166,69827377872990),(1169,1013427028241260745),(1170,1008928926104912016),(1173,1031448024156020871),(1174,69827176415297),(1181,3557064724),(1183,463926292795433001),(1184,1143996227424780340),(1186,262470492037476332793191841836),(1187,117110606028852),(1189,120960709206068),(1195,1044947826982305928),(1196,139654889193537),(1197,69823350833184),(1198,67402300438974589299048468),(1201,117658549403712),(1209,1153045210403151953),(1210,1148557008301629628),(1211,69825901346878),(1213,1153045214564843713),(1214,1040455223410835663),(1217,1153045214430617760),(1222,6308945939),(1223,8389361709),(1224,69823350849574),(1226,21104030009140724628202379155176013868),(1227,8523849838),(1233,9298203974172413624516),(1235,1139514621251829812),(1236,63775701377060),(1241,9335097462319832735908),(1242,69825901404205),(1244,4161183782),(1249,69823350874150),(1252,1040449725718405255),(1253,8412616123095850721344),(1254,35738288988192),(1256,563017031415767085),(1260,963875881762865213),(1269,262474118076943804446558969862),(1271,6308945990),(1273,69827377799221),(1276,563017027187785773),(1279,3557081110),(1284,1108003719927218271),(1286,8389304373),(1290,4362510374),(1294,68727664451629),(1298,10134478898),(1299,118211795779732),(1305,1040453574143393942),(1308,572014334193418278),(1310,1153060604707446836),(1313,32039412254173030471008283),(1314,69825901109289),(1320,968387732828618887),(1321,454910297112125460),(1322,68916151280401209981665300),(1331,8523538497),(1333,8523849815),(1338,69827377668149),(1339,117112082825268),(1340,9076870067985173766183),(1343,10738647173),(1345,468414497984487432),(1347,71335183677961896652873934),(1351,69827377725500),(1354,118211795779636),(1363,69827377815646),(1381,77378373619188434678759444),(1382,59378527240209),(1406,1135033556780195901),(1408,8523538485),(1409,4026966036),(1410,110511657099316),(1412,69823350931488),(1414,8523358261),(1420,14942340133497879494722),(1422,9371972920119111884869),(1423,35738288914449),(1424,1139534415213010996),(1425,117109935079476),(1426,139653278580841),(1427,15302459497),(1428,123159731953796),(1430,16913301621),(1435,1024065),(1436,532533),(1437,4094124054),(1438,56630687735849),(1441,1148541614467727495),(1447,7859209280796557885492),(1449,139103657705574),(1457,563013732343971899),(1460,522468140417458196),(1466,1153045214564819104),(1467,1031442526463230085),(1468,56629546786838),(1474,122604070322238),(1476,468430992873930793),(1483,8254898214),(1484,47832111587335),(1487,8523595835),(1488,7181500496),(1490,4026966052),(1491,486445941139210276),(1493,138546250604604),(1495,68727262240860),(1497,117110606282804),(1499,68727262117947),(1506,8523227183),(1507,864796144500572213),(1508,139654955982901),(1510,21103644531931258929699326225044094980),(1514,123709756710964),(1516,468430992672219143),(1519,3837386691975651647561),(1520,6644285462),(1521,32946955232168386186657838),(1523,116009483796532),(1529,57181517660207),(1531,1071983720276877513),(1543,118210788769887),(1553,69825297129494),(1556,1044949476248707141),(1557,8560329699926614810760),(1558,8412674679794329354372),(1563,906210193905181372407999758382),(1571,70126110207819738898301060),(1579,8523395679379461947524),(1585,69823350849558),(1587,5922750837791199965689772211765252),(1601,69825297104934),(1624,69825297277007),(1629,522476937315917860),(1630,69827377872958),(1641,1108007568822427783),(1645,4094124070),(1647,8560329696078257004680),(1651,8389140533),(1657,5704785973),(1660,4058752127208774099017),(1665,1108003719927685270),(1667,117112082899092),(1670,69827377741889),(1674,69827377815614),(1682,1139528917520589001),(1689,532497),(1695,1148557008704381135),(1699,1144032512986611838),(1703,12013199425),(1710,1148557009039925468),(1711,1148557009039925461),(1714,13221675141),(1735,15089819494550180372486),(1742,563000534513369133),(1760,1548353),(1767,633902376145346312359803166742),(1769,1153045212618539184),(1770,123708011348104),(1772,122060220457095),(1773,1040471),(1777,1040455223679312073),(1780,69826370846742),(1811,7181180969),(1821,8389042196),(1822,10738622600),(1830,56628070391816),(1832,5704745013),(1834,3837377684775725506565),(1836,9999712309),(1839,572014332650053680),(1841,14647012054643396198404),(1843,35738289143849),(1848,1819512526996881452),(1853,68723839320109),(1855,262473513614020486333089488900),(1856,262474118076930293647676858374),(1857,4612235521360984342605),(1858,468426593351049284),(1861,572008284329328688),(1872,2576128482901506729126833940480006),(1874,3837197511650619736100),(1878,1783483730447704105),(1899,15302656105),(1904,6778708053),(1907,122406875511274444941312006),(1910,68727664771132),(1935,57179973722149),(1936,8560302672830822645896),(1939,1819512527936528430),(1943,1031444175731146949),(1945,7674732831760427630725),(1949,123159597719686),(1950,8523358249),(1957,55528894382085),(1959,56628405936150),(1973,1148541614803255489),(1987,262469584605138265085242023957),(1992,139651399532649),(1994,1035953271506542656),(1995,1035937878343753792),(1997,126456722956352),(1998,125357211328576)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753348 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x13c3908017026d 0x6435d88ef063a 0xc03a88ab01f6 0x58c7998202802f) (w 0x1c45bc87b502b2 0x11e445580fb07ee 0xeec513838908da 0x14dc683869112fa)) (q (w 0x2d0c00b8b4f09ae 0xc25886bb036a 0x5dc00680750c12 0x2e415b8878802f) (w 0x3cc5bb88710d76 0x12c45a181590406 0x1d40018019002e 0x20ba006c177001a))) (q (q (w 0x21e4006800b166e 0x5c35d81590172 0x5dc00180750032 0x5e112801a801b) (w 0x228c00186cd0121 0x1a442b380030962 0x6e006856d0ad6 0x1b342a1871f002d)) (q (w 0x80a00bc1770962 0x150c4a5404f81e6 0x342b6856b0d22 0x2cdc00d80450006) (w 0x342b3801b906a 0x4c79d8d0680cf 0x1a442b380030962 0x19c006856d0ad6)))) (q (q (q (w 0x12c407a8d0680cf 0xd406b84fe80eb 0x58459482df00ee 0x1ec40798f3b0706) (w 0x3cbc3c08d0709aa 0x5c45182131136 0xfb425886bb068a 0x15b42b5869100ea)) (q (w 0x159c03386090006 0x342b3801b001a 0x226c16e831e802f 0x21bc69288a3006e) (w 0x15ac3488003002e 0x28400685670ada 0x342b3801710de 0x159c00b886f00a2))) (q (q (w 0x80a006c003001a 0xe1a00bc2e10086 0x1c1a00dc6230c3e 0x16e201ac337047a) (w 0x38f410140518492 0x1de0b182a280cf 0x21e2b085650a31 0x2652047c55f1289)) (q (w 0x9f436540918caa 0x68432440998026 0x10612680410b7e 0x269a04ec1770419) (w 0x5dc21040a182ee 0x29e0bb8c568147 0x39fa055c1770199 0xaac08482ff05da))))) (q (q (q (q (w 0xa3c07386b71ca2 0x2f607682d68173 0x1cca061c0f316ed 0x1a42062c10301fa) (w 0x21e2b280870a7a 0x28e051810d1a05 0x142065c0331d01 0x6b40fc40518b2a)) (q (w 0x1c413b81d903ae 0x13a038c98d0c0e 0x78c543404f81da 0x33626a869d0b7a) (w 0xe6a067c72105a5 0x332069c5550252 0x118c4c183eb1e5e 0x33611781651ed6))) (q (q (w 0xea40ce8f210081 0x12647b54041849a 0xdc45740d78a7a 0x7c3b640e190f6) (w 0x2d4c45a401f91c6 0xe1c054883a81c7 0x188c30f88bd1172 0x3be054883281db)) (q (w 0x2e7c199814b05a9 0x3ce36082ef0522 0x225a07cc2c11111 0xac46040ef81de) (w 0xb2081c4df1036 0x53c01a402d8962 0x51c1a74035909a 0xd474082e70662)))) (q (q (q (w 0xc9c63182a10096 0x251201ac28f1322 0x2474329809116d2 0x1aac031875903c2) (w 0x22dc006889080c7 0x230400688968123 0x210400688328217 0x223400688a4821f)) (q (w 0x224c00688bc8223 0x46e202883e822b 0x48e58182171275 0xbcc35587cf0f51) (w 0x33e423288c6826f 0x10c434086830792 0x4046ce89f90312 0xf0c14782af174a))) (q (q (w 0x27e2080c3010be6 0xf0c14781010c4a 0x4f60af89b88203 0x1aac14882ed0551) (w 0x51e077888c828b 0x22920a5c0f910fd 0x42c0a3800d0152 0x54e0b88c2a829f)) (q (w 0x3444741559bc6 0x4644494159915e 0x576001815c8233 0x57e41780a910dd) (w 0x3e20b0c0ed113d 0x208c0a384e90056 0x53e0a7810e82cf 0x222a0bac28110d9)))))) (q (q (q (q (q (w 0x3443d88a50032 0x1a4c5e380c082ef 0x5c42c181251246 0x24243c7871d045a) (w 0xac04d88991aba 0x5dc0ae882302ea 0x21b4006887a8183 0x60e001888a82eb)) (q (w 0x15ca0c2c33f1065 0x1af41d382ad0972 0x6263558850830f 0xd240dd8561010d) (w 0x176432585c4831f 0x270c02581ab000e 0x55209bc327026e 0x2c9c76b888f011a))) (q (q (w 0x21f20aac5f70bc6 0xcac436803700da 0x21aa036c1550c06 0x154437818f19e6) (w 0x29d42cf41938c06 0x63c435819302be 0x3402a8f9110de 0x1b6301815500da)) (q (w 0x23ec01b8cf31105 0x55603685f7114e 0x2940b2804100cd 0x23449581551f36) (w 0x227444888a711f6 0xd32020c5f700da 0xc9450a804b0116 0x7744d48005031a)))) (q (q (q (w 0x77c06a86ab05ee 0x93c0a94067851e 0x2c34048406d811a 0x27cc58681468117) (w 0xb9472c4153911e 0x225c38e897511da 0x2264001888f012a 0x2ea0aac32b02a6)) (q (w 0x55411040bb92c6 0x1b20a9c04102a6 0xb540f6406d9bc6 0x4d431a83390a5a) (w 0xc0c71d88170dc6 0x1aac3608a1d01aa 0x1c3c3844135851e 0x3a1421d41558962))) (q (q (w 0x12a410e8589027a 0x2954298852b0d06 0x3d2c07384cf0246 0x20bc41b828f01aa) (w 0x20fc0aa80f91396 0x86c07c413d80da 0x19416b80990fe6 0x23bc07d8121023a)) (q (w 0x59443c88ad0672 0x4d4076813d014a 0x1af4586800d0082 0x22d209ac15300da) (w 0x229c41c80a513e6 0x4d60a98b0d026a 0x55409eccf31115 0x24408a80670216))))) (q (q (q (q (w 0x351c08e4067801a 0x2660b2809904fa 0x43c04c80e91115 0x1b40ba8067029e) (w 0x3409a809102b2 0x227c01a406782a6 0x4d603380e98222 0x54616817b0625)) (q (w 0x562588013009e 0x964623817b1ac9 0x55604683d9049e 0x129c10e85890401) (w 0x51452986830cfa 0xe3c06a80e70246 0x5443f815510de 0x227444d8135106a))) (q (q (w 0x54c0338111113e 0x224c01a40158082 0x19e18180b4806b 0x6140a3803710da) (w 0x1401d40b59066 0x940288649041e 0x36c1d589a902fa 0x1aac36b82f71606)) (q (w 0x16147859901aa 0x357c69f878f013d 0x22640018005112e 0x224c44880b5006a) (w 0x4da002c0150082 0x1af4124800d0036 0xce402540358b2a 0x38ec40b80dd0aea)))) (q (q (q (w 0xee14780d50606 0xbfc02580071371 0x3e4728833905da 0x63c01a803b01da) (w 0x5412486bd0b2a 0x220a01ac005001a 0x1b041818a0d005a 0x22c41c80a5116a)) (q (w 0x7da016c005006a 0x12c477800701fa 0x1aac1928a150542 0x3435e811501aa) (w 0x1c506814e800f 0x9242ca818f1116 0x14006802d0122 0x3a4002c0150b32))) (q (q (w 0x340c0558570800f 0x12c400981bb0406 0x363a009c6bd0692 0xce403181e10096) (w 0x8640e881091196 0xb644f80d50d82 0x132c00e86830171 0x26cc2dd8389076a)) (q (w 0x1aac073893b02fa 0x21fc01688a30b32 0x5ec00388350026 0x92402a859510de) (w 0x44444f889d001a 0x1600a80050656 0x137c09d8bc90f2d 0x52a003c6fb000a))))))) (q (q (q (q (q (q (w 0x12003c00714d6 0x215400240139602 0xb60b280ce802b 0xd65928b271f3a) (w 0x40c01dc303063d 0x13a40c18035115e 0xec41f4041804e 0x14015803b906e)) (q (w 0xb60028027005a 0x1c840b2822704cd 0x1d3c01987b28097 0x23c406e89ff066a) (w 0xce06a8871020e 0x27fc06c83350195 0x3ec3dc887911de 0x224019818b11ba))) (q (q (w 0x36c0128dd5023a 0xb9458189a91756 0xb401d81650096 0xac00a80350082) (w 0x13a435580130306 0x482016c005004e 0x1772019c11d017a 0x5aa01ac1c100be)) (q (w 0xcd401280dd1e3e 0x23c45d28b03065e 0x20bc181848b0c06 0x5943d3883b107e) (w 0xee14780d502c6 0xd44ff81ab02f1 0x1ae4290811d01f6 0x16541248841107e)))) (q (q (q (w 0x1ae40d2405f806e 0x44c0e0803500fa 0x2cc4bd4035809e 0x1eea031c6b90ad2) (w 0x18c43d8f911506 0x12d426b85370d22 0x19416b80890712 0xd41d58dd51346)) (q (w 0xec02f803301ee 0xac01b8013002a 0x1401384e909be 0xb42ca82490b32) (w 0xc003888a8027 0x1401384e90026 0xe2454187b4800f 0x37540c480650112))) (q (q (w 0x2c0c18f80db114e 0x33c47d82e510e6 0xa3c53588b70096 0x38c00a883902ca) (w 0x137c0138007103a 0x4e2e08007800a 0x90a00ac4b11465 0x8ec11b823d0b9e)) (q (w 0x532016c28f036e 0x23c42ad85550c4a 0xd4408080d5020e 0x27bc1e1802d0056) (w 0x21547cb882f0786 0x20fa016c0070026 0xac016803590aa 0x21ec0668870805b))))) (q (q (q (q (w 0x3674080818b0a4e 0xb3405f80250f86 0xc6c16b8bab1352 0xdbc6ea822f05ca) (w 0x2b2c18e80db1ba6 0xa3c06a86ab11de 0x59401980fb0056 0xee00988fa804b)) (q (w 0x21e4477831d1b9d 0x3dc01d80251182 0xcac0b2803301f6 0x96015802d000e) (w 0x8542c381630f5d 0x357c057862d024a 0x225c04d804d0e3a 0x20cc673888d1132))) (q (q (w 0x9404881750be6 0xd1405d402d8026 0x96012802d0077 0x38ec7a580dd0f85) (w 0x164409580d9020e 0x35441d8f9504d2 0xdc1f6828f097e 0x94009800710aa)) (q (w 0x102003c02b006a 0xdc1958165019e 0x1e0038345004a 0x5642f380951065) (w 0x1c0488025006e 0x30444b402d8026 0x941f684bf005a 0x1c01d8013000e)))) (q (q (q (w 0xca012cb01000f 0x339c0038963144a 0x20ca016c28f004a 0x1e0128007161a) (w 0xb40038345028d 0x206c1954007804a 0x376c00980070052 0x3cc40f8758804b)) (q (w 0x1aac1968b0903c2 0x224c17b86c101aa 0xbdc0f38eed0a5e 0xa444c86c110fa) (w 0x2a9c0098025000e 0x1c01488991122 0xcaa016c0250026 0x94003802d030a))) (q (q (w 0x945868898805b 0x1e00980070052 0x94003802d028d 0x1df4673810a800f) (w 0xbd458180db0222 0x4e00384df021e 0x1c26f829d0009 0x43c09e8013004b)) (q (w 0x1c26f8025001a 0x137c2f680048027 0x92009c013000e 0x1c26f80050bda) (w 0x264506888a800b 0x137c002814f0222 0x4c1a28007001a 0x1b2417683e2800b)))))) (q (q (q (q (q (w 0xb1401e80fd1d42 0x35414783390292 0x210441d8007800a 0x12009cb39001a) (w 0x26a2009c0130c0a 0x11c0d9817f1d4a 0x1aac006829d117a 0x22c40034025800a)) (q (w 0x960068025116e 0x11ec5288bf70771 0x272405383f50afa 0xf6435e8009021a) (w 0x340c03d80148013 0x12c4387804f0d7a 0x15442f580068053 0xb6012800d002a))) (q (q (w 0xb40a7403382f6 0x5ec26f8013068a 0x4c1a284df029e 0xd615b8158805b) (w 0x1400a839d010e 0xd200ac6bd09be 0x44400a8d470186 0x137c002802d0066)) (q (w 0x1a00ac025001a 0x1c0a7402d910a 0x584009834509be 0xb44454013801a) (w 0xfa00ac00d002a 0x1400a80250b82 0x187c4cb402d8026 0xfa016c013005a)))) (q (q (q (w 0x1400a802d117a 0x4c01285c1001a 0x46c009c0050c0a 0x51a00ac4bf1672) (w 0x9600983451602 0x2dd43dc855100e1 0xc74071828301ae 0x1447880d9167a)) (q (w 0x21e439080130232 0x940818165019e 0xd14195814702ce 0x20ca00ac013002a) (w 0x1400986ab010a 0x38ec7c3803c804b 0x35447880d9066a 0x4fc012828f1732))) (q (q (w 0x223a012c015000a 0x4c00280370426 0x21b4033832a805b 0x2c04016c013005a) (w 0x263402d837a8067 0xcd406c8755020e 0xd6002807311e2 0x21cc14185210755)) (q (w 0x38439080cf10e2 0x156c007403b82ca 0xfb407b8069006a 0xc7419a8f4f0076) (w 0x354478810701b2 0xcc016816500e6 0x9419580050426 0x25ca007c0150026))))) (q (q (q (q (w 0x22f45d78ba10e42 0xcac0b28033001e 0x9400a86ab0026 0x22644498006801f) (w 0x1e009800f0006 0x1a00ac0130655 0xc00a881b1602 0x14302800f0026)) (q (w 0x1e19382b2800b 0x2b414d84670145 0x4c4258803701ea 0xf7c0d1400f800a) (w 0x2272009c6bd0e1e 0x2c41a88a5148a 0xd2c009800f1642 0x12c409880451296))) (q (q (w 0x92a00ac005001a 0x1400a80450056 0x960028044802b 0xc9c44380fb022d) (w 0xce47d802d8c9a 0x1a44101851319a5 0x252c09884670022 0x92a007c0f5001e)) (q (w 0x2b40074035800a 0xd40028075000a 0x7a402e811e801f 0xec410f820300d6) (w 0x4453b82990632 0x3d415e8be70572 0x1405680150dae 0x3e6ed800e8077)))) (q (q (q (w 0x2a3c2a886e715f9 0xf619386d71192 0x80c05580131e5d 0x4c454a84b10e1e) (w 0x149c01e8013800a 0xf600280151296 0x5401e89d9119d 0x32441c403d801e)) (q (w 0x18240098bd5010e 0xf41348833106a 0x1400784bf0b32 0x14005400f9bb6) (w 0xea007c00f007b 0x31a01dc0050016 0xa5414b89d10352 0x3440d386850d12))) (q (q (w 0x4544878e4d0042 0x43c13a86a50c12 0x52010c0050016 0x14005810f0686) (w 0xb2c191878a807f 0x27642938e670dc6 0xfc3d7835f0b0a 0x4c44c80d1024a)) (q (w 0x1a4422b80210122 0x9d40888bd50756 0x3d406a810f02ea 0x5435280370016) (w 0x9840a04013800a 0x12473340218cee 0xfe06a83251cf6 0x21d441780418c0a)))))))) (q (q (q (q (q (q (q (w 0x5435280370016 0xe201bc0050026 0x4c00a803981aa 0x2de2022c00f0076) (w 0x29e416440478786 0x204c4a240498a16 0x1afc7418a431632 0xcd438d81c30eae)) (q (w 0x1ae432d8049063a 0x41c02388390b2a 0x20ec304845701aa 0x1a945db898f1082) (w 0x58c1af85850a4e 0x21042b487810f4e 0x1a4401b8609008a 0x4c0138bd50756))) (q (q (w 0x2c07a800f002a 0x166a007c0050076 0x13ac19a82bf0ab6 0x35428583f30c4a) (w 0x2edc0104013820e 0x39c200ac6350a6a 0x8616482c5035a 0x8419783350eb1)) (q (w 0x8606a84170ea6 0xde255852d01a5 0x4c1de80150041 0x30da009c1070a2a) (w 0x1e340fa826d0c6e 0x122424287510042 0x35408380370026 0x80c04183208027)))) (q (q (q (w 0x860588924802b 0x6f4050812f0139 0x1ac09c807d147a 0x6fc0504037800a) (w 0x54041831500fa 0x1400880370406 0x103c4ab8020806f 0x4e403e80591bb2)) (q (w 0x93404687ef002a 0x14056801100aa 0x14005810e8043 0x3c407580168077) (w 0x20ca00bc00501b6 0x7a005c0050016 0x1f200fc4cf01be 0x8c15e4045837a))) (q (q (w 0xb6a011c005001e 0x4341638203051a 0xaea023c00501f6 0x1415e4049800a) (w 0x13e00283068097 0x2c1202ac0050141 0x145914059800a 0x176002894a80b7)) (q (w 0x2eca02fc0051281 0x144a34063800a 0x19e0028c6680cb 0x1fa2034c00501e9) (w 0x143f74071800a 0x1d60028b2080e7 0x218a03dc00517a9 0x14229407d800a))))) (q (q (q (q (w 0x21600280ac8107 0x662018c0050061 0x140084087800a 0x22e00280928023) (w 0x642048c0050629 0x1416d4093800a 0x26600280fe812b 0x182040c0050101)) (q (w 0x24ac00a4005800a 0x1860428011049a 0x5402a806b0089 0x5604280110046) (w 0x1962022c3271d15 0x1a2c14b8bdf17b2 0xb241618c830d12 0x11412d81e90356))) (q (q (w 0xc9c354852b1016 0x9c477384ce8137 0x96c3d488bb1e4e 0x6ac0db81b903d2) (w 0xa1c064409d864e 0xd62748034813f 0xf441a80070221 0xdc3768022800f)) (q (w 0x8e04280510492 0x262028c0c50f0d 0x6cc04f4099801e 0x26c04e8a38813f) (w 0xdc301889d0116 0x84394886f0046 0x21fc37d80d5010a 0x20d4193889f001e)))) (q (q (q (w 0x1c0964021807a 0x2f32003c4df10de 0xbc26482710d16 0x11445d82f905d2) (w 0x1c30386a91cce 0x354012802104ea 0x227c007887f0df6 0x1e01e8835064e)) (q (w 0x21bc17d81d103c1 0x19545fb88cf1a1a 0x345465e889d0c96 0xf441a8327000e) (w 0x227c007887f01aa 0x128c50488d2800f 0x1e003832a8043 0x1c44180610065))) (q (q (w 0x61c011402f801e 0x3c07c802f0047 0xce01280070df6 0x37a201bc061000d) (w 0xce43838703050a 0x18601b88fb0c9a 0x11417280170095 0x1da00bc6a90f52)) (q (w 0x7a43da81ab008e 0x214008825b04f2 0x132444a8cb0808f 0x11c02288bb002e) (w 0x21cc00a83270116 0x23ec0b080611072 0x2a404286fb006e 0xcc3548007004a)))))) (q (q (q (q (q (w 0x5e1468048802b 0x9437d80230029 0x2541014015800e 0xeec27d84e1021a) (w 0x1c0c2a886810b92 0xba011c64d12ee 0x8a017c6c10e6a 0x4401788390672)) (q (w 0x5447d8085007a 0x61c04c4011806e 0x1bec00a86d70022 0x17b40164011800e) (w 0x3cf404f8838802b 0x2a400886050672 0x42011c007004a 0x49c198402f9e7a))) (q (q (w 0xde0af88788067 0x11639b875b009d 0x155c2af81cf02a1 0x336c04b814901fa) (w 0x11414a8b3b173e 0x6ea022c26104da 0x74072839112ba 0x1440198eac808f)) (q (w 0x11619c826d008a 0x1d5418b8b970b11 0xce43c3805101fa 0xb240b98e628093) (w 0x1aa40b780c511ce 0x129c0948510809f 0x14636385570a56 0x7a030c4851cbd)))) (q (q (q (w 0x1dc4244838b0a62 0x114027805100c2 0x3542cc8339008e 0x137c30281610b82) (w 0x61c01b86a90022 0x52c00386fb0046 0x1d5a00fc00f005e 0x12011c26d04c2)) (q (w 0x7c01783391a2a 0x11601e882e800b 0x1bec0028187005e 0xf44184085800e) (w 0x215a017c02f001e 0x13c000806f0722 0x155c30f87710ed6 0xce44658cbd0abe))) (q (q (w 0x1704042802f03a2 0x3542cc8605000a 0x600f801109be 0x1c01a800f00ad) (w 0x13a445240018002 0x34cc3dd40058006 0x242003c03b00ee 0x22640038d471b82)) (q (w 0x400780030076 0x60c00280010222 0x7a2003c00f0002 0x442008c08904a6) (w 0xedc003401f804e 0x14000803d021e 0x600780010306 0x1682002c15d0f2d))))) (q (q (q (q (w 0x3ec1ef8c230aa2 0x227401280290696 0x174293802d0986 0x476b889b0df6) (w 0x1e41a887f111a 0x93c12d849d0271 0x55c44e895b0012 0x22437d8073005a)) (q (w 0x476b8d330f62 0x7bc0f0892c8013 0x1f43ac85270a62 0x9bc13282e505d2) (w 0xe3c012850d118a 0x226c004886f00e2 0xedc00d80011dae 0x4e2003c00701aa))) (q (q (w 0x1c41a40098afe 0x21c02540078656 0x3e03280690406 0x20fa003c03d000d) (w 0x1a84616401b8056 0x42bc88ac804f 0xbe41d87848053 0x20aa003cddb000d)) (q (w 0x12c400c806900f6 0x29fc13f40198002 0x1a045c240358242 0x17fc00e8e550376) (w 0xee0b38024803b 0x2e9a027c03d1075 0x223a02bc1810c66 0x1da00ac001002a)))) (q (q (q (w 0xb444387af01f6 0x17943268007163e 0x54016c15b065a 0x58c58f87b4802b) (w 0x176003807300da 0x126c01880790405 0x93c3d782e50106 0x1744488b1f1612)) (q (w 0x56c00a8007065a 0x13443640159e7a 0xc435a405d8002 0x1ecc172808300ee) (w 0x1c1968b1f1612 0x15dc0dd40658002 0x1dc2f481210f6a 0x244101810d00d6))) (q (q (w 0x2c7c58482e50062 0x1940168007065a 0xb60ad800700ba 0x19626381430995) (w 0x540ad89cd0059 0xd3a00ac025065a 0x1c4648a8f0512 0xd1436b872705fa)) (q (w 0x5600a83270df6 0x23a016c25f0aed 0x26d44bb85c502d2 0x17dc326859117e6) (w 0x82035c3390d4e 0xb940328093021a 0x6ec016803480df 0xc4048810d07ca))))))) (q (q (q (q (q (q (w 0x19a016c0070126 0x1d543a180c517c2 0x8445d340358e6e 0xce45e280350c66) (w 0x1e9c0be8010806b 0x1845f18acd174e 0x1540df80350462 0x11c0378033005a)) (q (w 0x1b435e80371396 0xce4028806b1072 0x1c05480751062 0x17dc012804f01aa) (w 0x4600080810d4e 0x445680a9106d 0x1c00880ee805b 0xb43f68011802a))) (q (q (w 0x2e7a01ac007002a 0x1e1c02480fb181e 0x5c4331838900ae 0x1c2fd8de307b2) (w 0x8403240378672 0x1e1c02480fb0066 0x7401b89cb00ae 0xb435385fb0672)) (q (w 0x1d407c86bd0152 0x2a441c8001000e 0x3bc00380d5004a 0x1c00a801102c2) (w 0x20da003c0350df6 0x1c06a8015005e 0x299c003c03d0002 0x4600384df0076)))) (q (q (q (w 0x1e0088a6b000d 0x22bc0068b370051 0x47a008c0070002 0x1a4031828d0266) (w 0x7a007c00f00fe 0x17c3be4015800e 0xb9400a89751132 0xac00384bf118a)) (q (w 0x244013401d804a 0x7a010c00100c6 0xd1a013c00702c6 0x4140be813904b6) (w 0x9c03981750c26 0x164469987bb0112 0x60c1528003000a 0x742e080110bce))) (q (q (w 0x3a002c001000e 0x2cdc002400f85ca 0x60c03a801e800b 0x162008c0071132) (w 0x103c62380870012 0x1b4046824f07b2 0x10c4f540098002 0xc434582030586)) (q (w 0x2dc17282e900ca 0xc940ad88c5068e 0x741728090803b 0x12fc0048b1d118a) (w 0x22dc45e83450022 0x226445786a7000a 0x1c4ac8001000e 0x6946a7805a800b))))) (q (q (q (q (w 0x22ba004c0070306 0x2400080071dc2 0x3c4624005800a 0x7a004c003064a) (w 0x14006800900ba 0x2cdc44b4009800e 0x26002800d0012 0x3e348817119bd)) (q (w 0x240158b370049 0x3a002c0050006 0x1a4127808d047e 0xf4420400980f6) (w 0x460038005001f 0x32ec172817d0095 0x2441c862f11ba 0x20dc3538f9d00d2))) (q (q (w 0x6c4178001000a 0x60c00288351066 0xf40038011001a 0x1a42e380208013) (w 0x1441988370036 0xfb4008800d0306 0x400380090c06 0x261788b62800b)) (q (w 0xa002c03d0009 0x160088005097e 0x1e4a008c0070305 0x1c007401b86c2) (w 0x763028004801f 0x2264353803f0205 0x5dc00e88bd115e 0x40028007002a)))) (q (q (q (w 0x1a44ec88dc803f 0x400e81590043 0x1a44764027800e 0x12014c0010e3a) (w 0x9c71380070082 0xa45968025068a 0x540bb8001000a 0x460088007003e)) (q (w 0x7e003800102b1 0x9403a80010099 0xe240b688b6804f 0x17c44c8a270032) (w 0x66003801f0306 0xd1400e800d0041 0x9c00f862f0032 0x1c00880150306))) (q (q (w 0x60c01c80268033 0x1400c8011002a 0x7246144011800e 0x742e0816d1712) (w 0x19c200cc001000a 0x8c0e1877900a6 0x18bc00e826104ee 0x5a00fc005000e)) (q (w 0x9040e982c302fa 0x7c21a81c3035a 0xb9418284570032 0x1ec187801b02e2) (w 0x24027803d00d2 0x1a9c00e8015008a 0xac01280810c5e 0x60c007800d0016)))))) (q (q (w 0x400380050022 0x2449f80128013 0x60c0158025009e 0x74007800d0016) (w 0x1400880810d4e 0x625f8001000e 0x1c42083b70009 0x1e80010006)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h14 h15 h27 h28 h44 h48 h56 h60 h64 h76 h78 h91 h92 h108 h120 h122 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u79 := (R u15 Z724 15)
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
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4024,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1064 85),Z1848,Z2663⟩,⟨⟨(R u76 Z178 76),Z4116,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1219,Z2009,(R u57 Z2923 57)⟩,⟨(R u27 Z528 27),Z1518,(R Z2221 u108 108),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z896,(R u101 (R u65 Z1692 65) 101),Z2481,Z3769⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4043,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1105 85),(R u101 Z1894 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R Z4136 u48 48),(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1288,(R Z2061 u120 120),(R u121 Z2944 121)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1557,(R u101 Z2320 101),Z3300⟩,⟨Z928,Z1750,Z2560,Z3899⟩⟩,⟨⟨⟨Z87,Z4078,Z87,Z87⟩,(R u21 Z1144 21),(R u101 Z1932 101),Z2796⟩,⟨⟨(R u1 Z408 1),Z4167,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u27 Z1358 27),Z2124,(R u57 Z3106 57)⟩,⟨(R u14 Z688 14),(R (R Z1600 u79 79) u91 91),Z2369,Z3352⟩,⟨Z972,Z1772,Z2594,Z3983⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4094,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u56 Z1189 56),(R u37 Z1970 37),Z2852⟩,⟨Z469,(R u85 Z1493 85),Z2183,(R (R Z3180 u64 64) u190 190)⟩,⟨(R u76 Z820 76),Z1642,Z2409,Z3633⟩,⟨Z1027,Z1809,Z2646,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4028,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1069 85),(R Z1866 u108 108),(R u60 Z2667 60)⟩,⟨⟨(R u76 Z184 76),Z4122,(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1231 u120 120),(R u56 Z2023 56),(R u57 Z2927 57)⟩,⟨(R u27 Z532 27),Z1527,(R u37 Z2281 37),(R (R Z3237 u59 59) u191 191)⟩,⟨Z900,Z1712,Z2485,Z3816⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4049,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1109 85),(R u101 Z1901 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z371,Z4142,Z371,Z371⟩,(R (R Z1311 u28 28) u154 154),(R u57 Z2074 57),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R u15 (R u14 Z622 14) 15),(R u15 Z1561 15),Z2335,(R (R Z3315 u120 120) u124 124)⟩,⟨Z934,Z1754,(R Z2566 u178 178),Z3904⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4082,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1158 85),(R u101 Z1936 101),(R Z2803 u120 120)⟩,⟨(R u65 Z434 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R Z2140 u44 44) u170 170),(R u57 Z3118 57)⟩,⟨(R u15 Z727 15),Z1620,(R Z2378 u78 78),Z3495⟩,⟨Z989,Z1782,(R (R Z2615 u59 59) u179 179),Z3990⟩⟩,⟨⟨⟨Z151,Z4102,Z151,Z151⟩,Z1193,(R u37 Z1974 37),(R u56 Z2862 56)⟩,⟨Z479,(R u14 Z1503 14),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3184 u64 64) u190 190)⟩,⟨(R (R Z827 u78 78) u79 79),Z1652,Z2416,Z3644⟩,⟨(R Z1036 u92 92),Z1814,Z2650,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4035,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1077 21),(R Z1870 u108 108),Z2689⟩,⟨⟨(R u14 Z262 14),Z4126,(R u14 Z262 14),(R u14 Z262 14)⟩,(R u57 Z1242 57),Z2044,(R u121 Z2936 121)⟩,⟨(R u76 Z592 76),Z1539,(R Z2299 u173 173),Z3258⟩,⟨Z906,Z1727,(R u57 Z2490 57),Z3825⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4068,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R u37 Z1907 37),(R u56 Z2765 56)⟩,⟨⟨Z399,Z4148,Z399,Z399⟩,Z1322,(R u121 Z2093 121),(R u57 Z2953 57)⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),(R u27 Z1566 27),(R u14 Z2347 14),Z3319⟩,⟨(R u27 Z944 27),Z1758,Z2580,(R Z3909 u48 48)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4086 u48 48),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1168 85),(R u101 Z1940 101),(R u56 Z2813 56)⟩,⟨(R u65 Z443 65),(R u21 Z1452 21),Z2150,(R u121 Z3138 121)⟩,⟨(R u15 Z734 15),(R (R Z1630 u64 64) u160 160),Z2382,Z3517⟩,⟨Z1001,Z1791,Z2626,Z3994⟩⟩,⟨⟨⟨Z160,Z4106,Z160,Z160⟩,(R u56 Z1198 56),(R u101 Z1987 101),(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨(R u76 Z499 76),(R u14 Z1510 14),Z2209,(R Z3205 u122 122)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1656,(R Z2432 u79 79),Z3665⟩,⟨(R Z1040 u92 92),Z1822,(R u56 Z2654 56),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1083 21),(R u101 Z1889 101),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u15 Z305 15),Z4132,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u121 Z1268 121),Z2052,(R u121 Z2940 121)⟩,⟨(R (R u76 Z612 76) u92 92),(R Z1550 u78 78),(R u101 Z2311 101),Z3262⟩,⟨Z923,Z1734,Z2541,Z3870⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4072,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1140 21),(R u37 Z1911 37),(R u56 Z2769 56)⟩,⟨⟨Z403,Z4158,Z403,Z403⟩,(R (R Z1338 u92 92) u122 122),(R u121 Z2106 121),(R u121 Z3036 121)⟩,⟨(R u14 Z681 14),(R u27 (R u15 Z1572 15) 27),Z2358,Z3325⟩,⟨(R u27 Z956 27),Z1763,(R Z2589 u122 122),Z3916⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4090,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1180,(R u37 Z1959 37),Z2832⟩,⟨Z455,(R u85 Z1481 85),(R (R Z2167 u108 108) u122 122),Z3168⟩,⟨(R u15 (R u14 Z779 14) 15),Z1635,Z2399,Z3525⟩,⟨(R (R Z1015 u28 28) u148 148),Z1799,Z2642,Z3998⟩⟩,⟨⟨⟨Z174,Z4112,Z174,Z174⟩,(R u56 Z1202 56),(R u101 Z1997 101),(R u57 Z2915 57)⟩,⟨(R Z510 u78 78),(R u14 Z1514 14),(R Z2217 u108 108),(R Z3210 u122 122)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1666 1) 37),Z2471,Z3694⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R Z1843 u44 44) u164 164),(R u56 Z2659 56),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4025 u48 48),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1065 85),Z1850,(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨(R u76 Z181 76),Z4117,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1222,Z2011,(R u57 Z2924 57)⟩,⟨(R u27 (R u15 Z529 15) 27),(R u14 Z1519 14),Z2222,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z897,(R u101 (R u65 Z1698 65) 101),(R Z2482 u108 108),Z3773⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4044,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1106 85),(R u101 Z1895 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4139 u48 48),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1305,Z2064,(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u27 Z1558 27),(R u101 Z2322 101),Z3306⟩,⟨Z929,Z1751,(R Z2562 u178 178),Z3900⟩⟩,⟨⟨⟨Z88,Z4079,Z88,Z88⟩,(R Z1154 u151 151),(R u101 Z1933 101),Z2797⟩,⟨(R u1 Z414 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2126,(R u57 Z3111 57)⟩,⟨(R u14 Z690 14),(R (R Z1605 u79 79) u91 91),Z2372,Z3488⟩,⟨Z981,Z1773,Z2607,Z3984⟩⟩,⟨⟨⟨Z139,Z4099,Z139,Z139⟩,Z1190,(R u37 Z1971 37),(R Z2853 u120 120)⟩,⟨(R u14 Z476 14),Z1496,Z2188,(R (R Z3181 u64 64) u190 190)⟩,⟨(R u76 Z821 76),Z1646,Z2411,Z3635⟩,⟨Z1028,Z1810,Z2647,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4029,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1073 85),Z1867,Z2676⟩,⟨⟨(R u76 Z185 76),Z4123,(R u76 Z185 76),(R u76 Z185 76)⟩,(R Z1232 u120 120),(R u56 Z2030 56),(R u57 Z2928 57)⟩,⟨(R u76 Z542 76),Z1530,(R u37 Z2284 37),Z3245⟩,⟨Z901,Z1723,(R Z2486 u108 108),Z3817⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4065,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u85 Z1110 85),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z375 u136 136),Z4143,(R Z375 u136 136),(R Z375 u136 136)⟩,(R (R Z1312 u28 28) u154 154),(R u57 Z2076 57),(R u60 (R u57 Z2950 57) 60)⟩,⟨Z663,Z1562,(R u14 Z2336 14),(R (R Z3316 u120 120) u124 124)⟩,⟨Z936,Z1755,(R Z2567 u178 178),Z3905⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4083,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1159 85),(R u101 Z1937 101),Z2806⟩,⟨(R u65 Z437 65),(R (R (R u27 Z1367 27) u59 59) u155 155),(R (R Z2141 u44 44) u170 170),Z3129⟩,⟨(R u15 Z728 15),(R (R Z1627 u28 28) u160 160),(R Z2379 u78 78),Z3496⟩,⟨Z990,Z1785,(R (R Z2616 u59 59) u179 179),Z3991⟩⟩,⟨⟨⟨Z153,Z4103,Z153,Z153⟩,Z1194,(R Z1983 u167 167),(R u56 Z2863 56)⟩,⟨(R u76 Z488 76),Z1504,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3198⟩,⟨Z830,(R Z1653 u92 92),Z2420,Z3645⟩,⟨(R Z1037 u92 92),Z1817,Z2651,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4036,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1078 21),(R u37 Z1873 37),(R (R Z2694 u120 120) u124 124)⟩,⟨⟨Z285,Z4127,Z285,Z285⟩,(R u57 Z1245 57),Z2046,(R u121 Z2937 121)⟩,⟨(R u76 Z593 76),Z1541,(R u101 Z2304 101),Z3259⟩,⟨Z908,Z1728,Z2511,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4069,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),(R u37 Z1908 37),(R u56 Z2766 56)⟩,⟨⟨Z400,Z4149,Z400,Z400⟩,Z1331,(R u121 Z2096 121),(R u57 Z2954 57)⟩,⟨(R (R Z669 u69 69) u78 78),(R u15 Z1569 15),(R u14 Z2348 14),Z3321⟩,⟨(R u27 Z945 27),Z1759,Z2583,Z3910⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4087,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1169 85),(R u101 Z1941 101),(R u56 Z2814 56)⟩,⟨(R u65 Z446 65),(R u21 Z1461 21),Z2161,(R u121 Z3143 121)⟩,⟨(R u15 Z744 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2394,Z3519⟩,⟨(R (R Z1011 u28 28) u148 148),Z1796,Z2627,Z3995⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4107,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1199,(R u101 Z1988 101),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨(R u76 Z500 76),Z1511,Z2211,(R Z3206 u122 122)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1657 u92 92),(R Z2434 u79 79),Z3668⟩,⟨(R Z1041 u92 92),(R (R Z1839 u44 44) u164 164),(R u60 Z2655 60),Z4016⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4040,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1085 21),(R u101 Z1890 101),Z2700⟩,⟨⟨Z332,(R Z4133 u48 48),Z332,Z332⟩,(R u121 Z1271 121),Z2055,(R u121 Z2941 121)⟩,⟨(R (R u76 Z613 76) u108 108),(R Z1551 u78 78),(R u101 Z2313 101),Z3263⟩,⟨Z924,Z1735,Z2547,Z3871⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4073,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1141 21),(R u37 Z1912 37),Z2770⟩,⟨⟨Z404,Z4159,Z404,Z404⟩,(R Z1339 u122 122),(R u121 Z2109 121),(R u121 Z3037 121)⟩,⟨(R u14 Z683 14),(R u15 Z1573 15),Z2361,Z3327⟩,⟨Z959,Z1765,(R Z2591 u122 122),Z3917⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4091,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1182,(R u37 Z1960 37),Z2849⟩,⟨Z459,(R u85 Z1482 85),(R Z2168 u122 122),Z3176⟩,⟨(R u15 (R u14 Z780 14) 15),Z1636,(R u15 Z2400 15),Z3598⟩,⟨Z1016,Z1800,Z2643,(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4113,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1213,(R u101 Z1998 101),(R u57 Z2916 57)⟩,⟨Z512,Z1515,(R Z2218 u108 108),Z3211⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1672 1) 37),Z2475,Z3703⟩,⟨(R u85 Z1060 85),(R (R Z1844 u44 44) u164 164),(R u56 Z2660 56),Z4021⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4026,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1066 85),Z1851,(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨(R u76 Z182 76),Z4118,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1225,(R u56 Z2017 56),(R u57 Z2925 57)⟩,⟨(R u15 Z530 15),(R u14 Z1520 14),Z2276,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z898,(R u101 (R u65 Z1703 65) 101),(R Z2483 u108 108),Z3774⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4045,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1107 85),(R u101 Z1896 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z353,(R Z4140 u48 48),Z353,Z353⟩,(R (R Z1309 u28 28) u154 154),(R u57 Z2067 57),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R u15 (R u14 Z619 14) 15),(R u27 (R u15 Z1559 15) 27),Z2325,(R (R Z3311 u120 120) u124 124)⟩,⟨Z930,Z1752,(R Z2563 u178 178),Z3901⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4080,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1156 85),(R u101 Z1934 101),Z2799⟩,⟨(R u1 Z420 1),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2135,(R u57 Z3112 57)⟩,⟨(R (R u14 Z695 14) u142 142),Z1606,Z2376,Z3489⟩,⟨(R Z983 u91 91),Z1774,Z2610,Z3987⟩⟩,⟨⟨⟨Z141,Z4100,Z141,Z141⟩,(R u56 Z1191 56),(R u37 Z1972 37),(R Z2855 u120 120)⟩,⟨(R u14 Z477 14),Z1500,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3182 u64 64) u190 190)⟩,⟨(R u76 Z822 76),Z1647,Z2413,Z3639⟩,⟨Z1031,Z1811,(R u56 Z2648 56),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4032,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 (R Z1075 u69 69) 85),(R Z1868 u108 108),Z2677⟩,⟨⟨(R u76 Z187 76),(R Z4124 u48 48),(R u76 Z187 76),(R u76 Z187 76)⟩,Z1235,(R Z2033 u48 48),(R (R (R u57 Z2929 57) u59 59) u185 185)⟩,⟨(R u76 Z547 76),Z1533,(R u37 Z2287 37),Z3247⟩,⟨Z903,Z1724,(R Z2487 u108 108),Z3820⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4066,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1111 85),Z1905,Z2753⟩,⟨⟨(R Z376 u136 136),Z4146,(R Z376 u136 136),(R Z376 u136 136)⟩,(R (R Z1314 u28 28) u154 154),(R u57 Z2080 57),(R u57 Z2951 57)⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R u15 Z1563 15),(R u14 Z2339 14),Z3317⟩,⟨(R u27 Z941 27),Z1756,Z2574,Z3907⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4084,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1166 85),(R u101 Z1938 101),(R u56 Z2811 56)⟩,⟨(R u65 Z440 65),Z1447,(R Z2142 u170 170),(R u121 Z3132 121)⟩,⟨(R u15 Z730 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2380 u78 78),Z3500⟩,⟨Z992,Z1787,(R (R Z2618 u59 59) u179 179),Z3992⟩⟩,⟨⟨⟨Z154,Z4104,Z154,Z154⟩,(R u56 Z1195 56),(R u101 Z1985 101),(R u56 Z2869 56)⟩,⟨(R u76 Z489 76),(R u14 Z1506 14),(R (R Z2196 u59 59) u171 171),Z3199⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1654 u92 92),Z2425,Z3651⟩,⟨Z1038,Z1818,(R u60 (R u56 Z2652 56) 60),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4037,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1080 21),(R u37 Z1876 37),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z4128,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,(R u57 (R u27 Z1248 27) 57),Z2048,(R u121 Z2938 121)⟩,⟨(R u76 Z596 76),Z1544,(R u101 Z2307 101),Z3260⟩,⟨Z920,Z1729,(R u121 Z2516 121),Z3866⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4070 u48 48),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1131 21),(R u37 Z1909 37),(R u56 Z2767 56)⟩,⟨⟨Z401,Z4152,Z401,Z401⟩,(R (R Z1336 u92 92) u122 122),(R u121 Z2100 121),(R u57 Z2955 57)⟩,⟨(R u14 Z678 14),(R u27 (R u15 Z1570 15) 27),(R u14 Z2349 14),Z3322⟩,⟨Z946,Z1760,Z2586,Z3911⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4088,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1170 85),Z1957,(R u56 Z2815 56)⟩,⟨(R u65 Z449 65),(R Z1470 u157 157),(R (R Z2164 u108 108) u122 122),(R u121 Z3144 121)⟩,⟨(R (R u15 Z748 15) u143 143),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u15 Z2395 15),Z3521⟩,⟨(R (R Z1013 u28 28) u148 148),Z1797,Z2639,Z3996⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4108,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u56 Z1200 56),(R u101 Z1995 101),(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨(R u76 Z501 76),(R u14 Z1512 14),Z2214,(R Z3207 u122 122)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1658 u92 92),Z2463,Z3670⟩,⟨(R u21 Z1044 21),(R Z1841 u164 164),(R u60 Z2656 60),Z4017⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4041 u48 48),Z35,Z35⟩,(R u85 Z1103 85),(R u101 Z1891 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z333,(R Z4134 u48 48),Z333,Z333⟩,(R u121 Z1280 121),(R Z2058 u120 120),(R u121 Z2942 121)⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z1553,(R u101 Z2316 101),Z3293⟩,⟨Z925,Z1737,Z2548,Z3872⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4074,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1142 21),(R u37 Z1913 37),Z2771⟩,⟨⟨Z405,Z4160,Z405,Z405⟩,(R (R Z1340 u92 92) u122 122),Z2112,(R u121 Z3039 121)⟩,⟨(R u14 Z684 14),Z1583,Z2366,Z3328⟩,⟨Z968,Z1770,(R Z2592 u122 122),Z3981⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4092,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1187,(R u37 Z1961 37),Z2850⟩,⟨(R u14 Z465 14),(R u85 Z1488 85),(R (R Z2169 u108 108) u122 122),Z3178⟩,⟨(R u15 Z785 15),Z1640,(R u15 Z2401 15),Z3613⟩,⟨Z1021,Z1801,Z2644,(R Z4000 u48 48)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4114,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1214,(R u101 Z1999 101),(R u57 Z2917 57)⟩,⟨(R u27 (R u15 Z524 15) 27),(R u14 Z1516 14),(R Z2219 u108 108),Z3225⟩,⟨Z883,(R u37 (R u1 Z1677 1) 37),Z2476,Z3756⟩,⟨(R u85 Z1061 85),Z1845,(R u60 Z2661 60),Z4022⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4027,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),(R Z1865 u108 108),(R u56 Z2666 56)⟩,⟨⟨Z183,Z4119,Z183,Z183⟩,(R Z1230 u120 120),Z2018,(R u57 Z2926 57)⟩,⟨(R u27 (R u15 Z531 15) 27),Z1522,(R u37 Z2278 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z899,(R u101 (R u65 Z1704 65) 101),(R Z2484 u108 108),Z3813⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4048,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1108 85),(R u101 Z1898 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z370,Z4141,Z370,Z370⟩,(R (R Z1310 u28 28) u154 154),(R u57 Z2070 57),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R u15 (R u14 Z621 14) 15),(R u27 Z1560 27),Z2329,(R (R Z3312 u120 120) u124 124)⟩,⟨Z932,Z1753,(R Z2565 u178 178),Z3903⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4081,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1157 85),(R u101 Z1935 101),(R Z2802 u120 120)⟩,⟨(R Z429 u137 137),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R Z2138 u44 44) u170 170),(R u57 Z3117 57)⟩,⟨(R u15 Z725 15),Z1609,(R Z2377 u78 78),Z3491⟩,⟨(R Z988 u91 91),Z1775,Z2613,Z3988⟩⟩,⟨⟨⟨Z148,Z4101,Z148,Z148⟩,(R u56 Z1192 56),(R u37 Z1973 37),(R Z2856 u120 120)⟩,⟨(R u14 Z478 14),Z1501,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3183 u190 190)⟩,⟨Z823,Z1648,Z2414,Z3641⟩,⟨Z1034,Z1813,(R u60 Z2649 60),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4033,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R Z1869 u108 108),Z2683⟩,⟨⟨Z190,Z4125,Z190,Z190⟩,(R u57 (R u27 Z1239 27) 57),Z2042,(R u121 Z2935 121)⟩,⟨(R (R Z564 u79 79) u91 91),Z1537,(R u37 Z2290 37),Z3256⟩,⟨Z904,Z1726,Z2488,Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4067,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1112 85),(R u37 Z1906 37),(R u56 Z2764 56)⟩,⟨⟨(R Z377 u136 136),Z4147,(R Z377 u136 136),(R Z377 u136 136)⟩,Z1320,Z2086,(R u57 Z2952 57)⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),(R u27 (R u15 Z1565 15) 27),Z2346,Z3318⟩,⟨Z943,Z1757,Z2579,Z3908⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4085 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1167 85),(R u101 Z1939 101),(R u56 Z2812 56)⟩,⟨(R u65 Z441 65),(R u21 Z1449 21),(R (R Z2143 u44 44) u170 170),(R u121 Z3137 121)⟩,⟨(R u15 Z731 15),(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2381 u78 78),Z3505⟩,⟨Z995,Z1788,(R (R Z2619 u59 59) u179 179),Z3993⟩⟩,⟨⟨⟨Z157,(R Z4105 u48 48),Z157,Z157⟩,(R u56 Z1197 56),(R u101 Z1986 101),(R u56 Z2875 56)⟩,⟨Z495,Z1507,Z2207,Z3200⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1655 u92 92),(R Z2430 u79 79),Z3663⟩,⟨(R Z1039 u92 92),Z1819,(R u56 Z2653 56),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4038,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1081 21),(R u37 (R Z1888 u5 5) 37),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4131,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,(R u57 (R u27 Z1251 27) 57),Z2050,(R u121 Z2939 121)⟩,⟨(R u76 Z602 76),(R Z1547 u78 78),(R u101 Z2310 101),Z3261⟩,⟨Z922,Z1732,Z2537,Z3868⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4071,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1133 21),(R u37 Z1910 37),(R u56 Z2768 56)⟩,⟨⟨Z402,Z4153,Z402,Z402⟩,(R (R Z1337 u92 92) u122 122),(R u121 Z2102 121),(R u57 Z2956 57)⟩,⟨(R u14 Z680 14),(R u27 Z1571 27),Z2356,Z3323⟩,⟨(R u27 Z954 27),Z1761,(R Z2588 u122 122),Z3913⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4089,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1171 85),Z1958,Z2823⟩,⟨(R u65 Z450 65),(R u85 Z1475 85),(R (R Z2166 u108 108) u122 122),Z3158⟩,⟨Z777,Z1634,(R u15 Z2398 15),Z3524⟩,⟨(R (R Z1014 u28 28) u148 148),Z1798,Z2641,Z3997⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4109,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u56 Z1201 56),(R u101 Z1996 101),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨Z505,Z1513,Z2216,(R Z3209 u122 122)⟩,⟨(R u85 (R u65 Z868 65) 85),Z1659,Z2465,Z3690⟩,⟨(R u21 Z1046 21),(R (R Z1842 u44 44) u164 164),(R u60 (R u56 Z2658 56) 60),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4042,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1104 85),(R u101 Z1892 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z336,(R Z4135 u48 48),Z336,Z336⟩,(R Z1282 u91 91),(R Z2060 u120 120),(R u121 Z2943 121)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u27 Z1554 27),(R u101 Z2317 101),Z3294⟩,⟨Z927,Z1749,Z2551,Z3898⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4077,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1143 21),(R Z1931 u166 166),Z2778⟩,⟨⟨Z406,Z4161,Z406,Z406⟩,(R u27 Z1353 27),Z2117,Z3105⟩,⟨(R u14 Z687 14),Z1588,Z2367,Z3351⟩,⟨Z969,Z1771,(R Z2593 u122 122),Z3982⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4093,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1188,(R u37 Z1969 37),Z2851⟩,⟨(R u14 Z466 14),(R u85 Z1490 85),Z2170,(R (R Z3179 u64 64) u190 190)⟩,⟨(R u14 Z791 14),Z1641,(R u15 Z2402 15),Z3632⟩,⟨Z1022,Z1808,Z2645,Z4001⟩⟩,⟨⟨⟨Z177,(R Z4115 u48 48),Z177,Z177⟩,Z1216,(R u101 Z2000 101),(R u57 Z2918 57)⟩,⟨(R u15 Z525 15),(R u14 Z1517 14),(R Z2220 u108 108),Z3231⟩,⟨Z894,(R u37 (R u1 Z1678 1) 37),Z2477,Z3767⟩,⟨(R u85 Z1062 85),Z1847,(R u60 Z2662 60),Z4023⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
