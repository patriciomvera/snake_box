import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s2727481 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 33539064504349) (lf 15638241449) (lf 141838207991812)) (node (lf 12013756563) (lf 745549) (lf 1153058410315186360) (lf 12013756563)) (node (lf 10805813401) (lf 14765670596) (lf 3277079) (lf 10805813401)) (node (lf 15906218149) (lf 15101321423) (lf 126453501706256) (lf 15906218149))) (node (node (lf 2617319431) (lf 139100905971869) (lf 1135037413527748780) (lf 2617319431)) (node (lf 10268893319) (lf 14832738501) (lf 68727732019293) (lf 10268893319)) (node (lf 99517413531813) (lf 53332287348761) (lf 3309875) (lf 99517413531813)) (node (lf 16040452239) (lf 141302345474209) (lf 117658213859356) (lf 16040452239))) (node (node (lf 22541666164741) (lf 4026925088) (lf 17248886961) (lf 22541666164741)) (node (lf 101165338640520) (lf 16040730831) (lf 69827176415294) (lf 101165338640520)) (node (lf 126455515504774) (lf 12839366271999406604316) (lf 3293515) (lf 126455515504774)) (node (lf 3557187603) (lf 1044961022799544484) (lf 2080894) (lf 3557187603))) (node (node (lf 11342651529) (lf 15503843527) (lf 2023635) (lf 11342651529)) (node (lf 12819112087) (lf 14027432081) (lf 3162371) (lf 12819112087)) (node (lf 8560118009301034107016) (lf 53332690034775) (lf 3195245) (lf 8560118009301034107016)) (node (lf 136901614280873) (lf 9076870068535266164902) (lf 139653412798566) (lf 136901614280873)))) (node (node (node (lf 2483101701) (lf 8389107765) (lf 1941613) (lf 2483101701)) (node (lf 15944596496389) (lf 1794253) (lf 8389615707) (lf 15944596496389)) (node (lf 15100813465) (lf 1802436) (lf 3211559) (lf 15100813465)) (node (lf 1433647) (lf 17114587355) (lf 85772107743256) (lf 1433647))) (node (node (lf 4765048839) (lf 8523341883) (lf 1648378493358686254) (lf 4765048839)) (node (lf 14429642887) (lf 1695823) (lf 68726725247036) (lf 14429642887)) (node (lf 125906229502117) (lf 6376104027) (lf 3350935) (lf 125906229502117)) (node (lf 3288703017) (lf 1153045214564843680) (lf 136349911810076) (lf 3288703017))) (node (node (lf 9731907719) (lf 15369609413) (lf 1153052362329948336) (lf 9731907719)) (node (lf 12550643867) (lf 8781650092566125265038) (lf 9445881521099733975230) (lf 12550643867)) (node (lf 468400752277372964) (lf 123709890977949) (lf 3244369) (lf 468400752277372964)) (node (lf 102266662445202) (lf 61029808365639) (lf 136353804124246) (lf 102266662445202))) (node (node (lf 918828892453732493) (lf 15503777927) (lf 2056371) (lf 918828892453732493)) (node (lf 999903581619536014) (lf 15101206673) (lf 3252619) (lf 999903581619536014)) (node (lf 1532079) (lf 69825498701903) (lf 3211631) (lf 1532079)) (node (lf 136351858458792) (lf 66527500754985) (lf 136351858458792) (lf 136351858458792)))) (node (node (node (lf 9463472261) (lf 68723570810925) (lf 1639378441399271468) (lf 9463472261)) (node (lf 10182836931262867980292) (lf 6241787981) (lf 17114833147) (lf 10182836931262867980292)) (node (lf 29140078370853) (lf 396364601467912214) (lf 3195179) (lf 29140078370853)) (node (lf 4228243495) (lf 17114587343) (lf 123155503644696) (lf 4228243495))) (node (node (lf 13355835527) (lf 17114325167) (lf 16040911023) (lf 13355835527)) (node (lf 144128933447761928) (lf 6375989319) (lf 1153060609606910172) (lf 144128933447761928)) (node (lf 1026919682631049348) (lf 14967070875) (lf 3211591) (lf 1026919682631049348)) (node (lf 97318524493969) (lf 15436906723) (lf 126455917625396) (lf 97318524493969))) (node (node (lf 84122371432581) (lf 15369609413) (lf 1007699) (lf 84122371432581)) (node (lf 1286173) (lf 1513254010252525584) (lf 17249067261) (lf 1286173)) (node (lf 101716168335525) (lf 16980386013) (lf 3178845) (lf 101716168335525)) (node (lf 32988906012692) (lf 468430992672604198) (lf 126458870415456) (lf 32988906012692))) (node (node (lf 13892968591) (lf 14027382921) (lf 17114800375) (lf 13892968591)) (node (lf 2214830105) (lf 5839151123) (lf 3326211) (lf 2214830105)) (node (lf 7315267629) (lf 12913288357382577635406) (lf 3252619) (lf 7315267629)) (node (lf 4228341811) (lf 15638257893) (lf 4228341811) (lf 4228341811)))) (node (node (node (lf 13221798021) (lf 139100906021045) (lf 16980484301) (lf 13221798021)) (node (lf 1252013892092182534) (lf 7315628109) (lf 17114816699) (lf 1252013892092182534)) (node (lf 55528088969221) (lf 1108007568553951382) (lf 3326251) (lf 55528088969221)) (node (lf 12819243183) (lf 436900847076180000) (lf 138548666662936) (lf 12819243183))) (node (node (lf 1122313) (lf 4094042145) (lf 140203773452495) (lf 1122313)) (node (lf 396334361072533512) (lf 7449731087) (lf 1153060608667254972) (lf 396334361072533512)) (node (lf 1324114368627269638) (lf 53332555816989) (lf 3162443) (lf 1324114368627269638)) (node (lf 11879686289) (lf 468429893160960036) (lf 1867876) (lf 11879686289))) (node (node (lf 11342520453) (lf 56630687883271) (lf 679987) (lf 11342520453)) (node (lf 990895282853224588) (lf 15101206735) (lf 17249050873) (lf 990895282853224588)) (node (lf 8560118009301034123428) (lf 14832738461) (lf 3162463) (lf 8560118009301034123428)) (node (lf 101167217918116) (lf 9076870068535266394310) (lf 126459138850916) (lf 101167217918116))) (node (node (lf 7674638256168252850312) (lf 127556637982856) (lf 17114783959) (lf 7674638256168252850312)) (node (lf 2214797329) (lf 1728659) (lf 3178773) (lf 2214797329)) (node (lf 11879686309) (lf 123710025162959) (lf 85771570872336) (lf 11879686309)) (node (lf 1548349) (lf 16712016103) (lf 1548349) (lf 1548349))))) (node (node (node (node (lf 1106053) (lf 68723570860085) (lf 2040041) (lf 1106053)) (node (lf 945853788618670227) (lf 745551) (lf 136905708339384) (lf 945853788618670227)) (node (lf 10805813393) (lf 1802450) (lf 3293463) (lf 10805813393)) (node (lf 12684992653) (lf 17114603743) (lf 136349106503696) (lf 12684992653))) (node (node (lf 4764803079) (lf 139100905906333) (lf 1957999) (lf 4764803079)) (node (lf 14429659287) (lf 15906611405) (lf 68727664902236) (lf 14429659287)) (node (lf 125905692598437) (lf 66526426882073) (lf 3178813) (lf 125905692598437)) (node (lf 1450033) (lf 1153045214564942032) (lf 123155772080156) (lf 1450033))) (node (node (lf 22541666230281) (lf 1613893) (lf 1153052362330144976) (lf 22541666230281)) (node (lf 828750302635278472) (lf 14966972615) (lf 69826371108926) (lf 828750302635278472)) (node (lf 1384489) (lf 12839492372788972978204) (lf 3342667) (lf 1384489)) (node (lf 1378133375302656018) (lf 1062977070777794724) (lf 123159664394326) (lf 1378133375302656018))) (node (node (lf 86321394720901) (lf 13893165191) (lf 2023603) (lf 86321394720901)) (node (lf 12819112079) (lf 15101206733) (lf 3187075) (lf 12819112079)) (node (lf 483373) (lf 69825498701915) (lf 3244397) (lf 483373)) (node (lf 136901614280857) (lf 1908841) (lf 138555109113976) (lf 136901614280857)))) (node (node (node (lf 4630585349) (lf 4094009373) (lf 68726792429645) (lf 4630585349)) (node (lf 29139004497941) (lf 1794255) (lf 8389615675) (lf 29139004497941)) (node (lf 15100813457) (lf 1761367) (lf 3227943) (lf 15100813457)) (node (lf 3288719399) (lf 140202699579599) (lf 98966247473176) (lf 3288719399))) (node (node (lf 10134560903) (lf 8523341871) (lf 1648386740299874350) (lf 10134560903)) (node (lf 1253401) (lf 5436465223) (lf 141304224653501) (lf 1253401)) (node (lf 125906229436549) (lf 6241869907) (lf 3195205) (lf 125906229436549)) (node (lf 3288702993) (lf 1153045214430625952) (lf 139648446742556) (lf 3288702993))) (node (node (lf 92919001325703) (lf 1876165) (lf 1153052362061512880) (lf 92919001325703)) (node (lf 14698127515) (lf 1712209) (lf 9445881521099197104318) (lf 14698127515)) (node (lf 468396903785332744) (lf 16980353243) (lf 3260753) (lf 468396903785332744)) (node (lf 1482805) (lf 61029808136231) (lf 138552827412566) (lf 1482805))) (node (node (lf 918828892453707908) (lf 1035945575865442438) (lf 1859795) (lf 918828892453707908)) (node (lf 999903581216882830) (lf 1712273) (lf 3260675) (lf 999903581216882830)) (node (lf 12483674284) (lf 69825364451415) (lf 3285391) (lf 12483674284)) (node (lf 136351858458776) (lf 66527500738601) (lf 136351858458776) (lf 136351858458776)))) (node (node (node (lf 11074084997) (lf 68723570810909) (lf 16980484325) (lf 11074084997)) (node (lf 1237015) (lf 7315529805) (lf 16980599003) (lf 1237015)) (node (lf 55528357437477) (lf 423386749323493398) (lf 3244331) (lf 55528357437477)) (node (lf 7449468967) (lf 9371954918371161194702) (lf 125354526933016) (lf 7449468967))) (node (node (lf 11208417415) (lf 4228358193) (lf 17114718415) (lf 11208417415)) (node (lf 396334361072549908) (lf 7449731143) (lf 1153060609606910140) (lf 396334361072549908)) (node (lf 56628003282983) (lf 9224371956933029675162) (lf 3227975) (lf 56628003282983)) (node (lf 11879702697) (lf 59930162520101) (lf 139650057355316) (lf 11879702697))) (node (node (lf 9731907717) (lf 15369543813) (lf 1007667) (lf 9731907717)) (node (lf 121508719763613) (lf 15101206735) (lf 141304359002337) (lf 121508719763613)) (node (lf 92919941079177) (lf 15101304989) (lf 3277149) (lf 92919941079177)) (node (lf 29140413874196) (lf 128108608413863) (lf 136354475212896) (lf 29140413874196))) (node (node (lf 6493974569610265067656) (lf 127557309087940) (lf 16712130791) (lf 6493974569610265067656)) (node (lf 53328528777241) (lf 1522266157846519826) (lf 3350935) (lf 53328528777241)) (node (lf 4094009381) (lf 123710025195735) (lf 3187075) (lf 4094009381)) (node (lf 12819341499) (lf 16712016103) (lf 12819341499) (lf 12819341499)))) (node (node (node (lf 882795696314450053) (lf 139100906021021) (lf 16980484269) (lf 882795696314450053)) (node (lf 1252047976952643590) (lf 14027432133) (lf 16846119099) (lf 1252047976952643590)) (node (lf 55528894341157) (lf 1108003719927611542) (lf 3178801) (lf 55528894341157)) (node (lf 11745419407) (lf 436900846807679008) (lf 139648178307096) (lf 11745419407))) (node (node (lf 13745036271623) (lf 4161241136) (lf 140203773452463) (lf 13745036271623)) (node (lf 101715094462601) (lf 4058707078566841466894) (lf 2089087) (lf 101715094462601)) (node (lf 127005338443943) (lf 68725987057741) (lf 3195211) (lf 127005338443943)) (node (lf 11879653521) (lf 486445941139210276) (lf 1884262) (lf 11879653521))) (node (node (lf 92919001391241) (lf 1468220762757849094) (lf 67076786634802) (lf 92919001391241)) (node (lf 10805797007) (lf 14027448465) (lf 141304224751841) (lf 10805797007)) (node (lf 8560081976655523119240) (lf 16980353181) (lf 3244383) (lf 8560081976655523119240)) (node (lf 103366241173668) (lf 9076870068535266394278) (lf 139653278580836) (lf 103366241173668))) (node (node (lf 7674638256168252833928) (lf 127557309087880) (lf 16577781975) (lf 7674638256168252833928)) (node (lf 53328528744465) (lf 14698602707) (lf 3277077) (lf 53328528744465)) (node (lf 15906250925) (lf 140202833862871) (lf 1179664) (lf 15906250925)) (node (lf 4094124085) (lf 136904835915945) (lf 4094124085) (lf 4094124085))))) (node (node (node (node (lf 9798992004) (lf 4094074925) (lf 16712016041) (lf 9798992004)) (node (lf 15944596496403) (lf 181425459019852) (lf 140754200363192) (lf 15944596496403)) (node (lf 15100813469) (lf 1720516) (lf 3195173) (lf 15100813469)) (node (lf 15906349229) (lf 140202699612375) (lf 138548129792016) (lf 15906349229))) (node (node (lf 2617434119) (lf 1135011022429847708) (lf 69826438291535) (lf 2617434119)) (node (lf 118207768879239) (lf 15906480269) (lf 68727664902204) (lf 118207768879239)) (node (lf 99517145063557) (lf 66526963769369) (lf 3277117) (lf 99517145063557)) (node (lf 3288719401) (lf 1013431976714698912) (lf 125354795368476) (lf 3288719401))) (node (node (lf 9740061023700435124228) (lf 178125984538628) (lf 1153052362330144944) (lf 9740061023700435124228)) (node (lf 101165808427144) (lf 16040714439) (lf 9445881521099734106334) (lf 101165808427144)) (node (lf 26940786663461) (lf 15101305051) (lf 3178833) (lf 26940786663461)) (node (lf 12550840499) (lf 1892455) (lf 125358687682646) (lf 12550840499))) (node (node (lf 95118293082253) (lf 15503909063) (lf 2056419) (lf 95118293082253)) (node (lf 10403111055) (lf 14027432081) (lf 3195139) (lf 10403111055)) (node (lf 163831125229612) (lf 53332690001999) (lf 3309933) (lf 163831125229612)) (node (lf 136901614182553) (lf 66527500755045) (lf 139654620758136) (lf 136901614182553)))) (node (node (node (lf 2483200005) (lf 8389107757) (lf 68726792429613) (lf 2483200005)) (node (lf 29138736029701) (lf 14631420108) (lf 8523833435) (lf 29138736029701)) (node (lf 88521223381137) (lf 423386749323591750) (lf 3326247) (lf 88521223381137)) (node (lf 4228259887) (lf 14967038159) (lf 1245208) (lf 4228259887))) (node (node (lf 11208302727) (lf 1432213954964701230) (lf 17114718439) (lf 11208302727)) (node (lf 18143619768341) (lf 6376005711) (lf 141304224522429) (lf 18143619768341)) (node (lf 810742502202318980) (lf 8255152219) (lf 3227973) (lf 810742502202318980)) (node (lf 3288670225) (lf 6913040483) (lf 1376296) (lf 3288670225))) (node (node (lf 10268778631) (lf 1613957) (lf 1153051262549885104) (lf 10268778631)) (node (lf 120407060603027) (lf 53331750412305) (lf 9445881518900173848766) (lf 120407060603027)) (node (lf 468400752277372936) (lf 14832853149) (lf 3293521) (lf 468400752277372936)) (node (lf 29140480991253) (lf 495453140528414790) (lf 139652339056726) (lf 29140480991253))) (node (node (lf 11745239183) (lf 14027382981) (lf 1728691) (lf 11745239183)) (node (lf 1318945) (lf 1728595) (lf 3293443) (lf 1318945)) (node (lf 3288703013) (lf 69825364418639) (lf 3309935) (lf 3288703013)) (node (lf 136351858360472) (lf 15638257893) (lf 136351858360472) (lf 136351858360472)))) (node (node (node (lf 13221568645) (lf 95509714816837451367415836) (lf 15906676941) (lf 13221568645)) (node (lf 47830433718291) (lf 6241755205) (lf 16980598971) (lf 47830433718291)) (node (lf 29139809902597) (lf 1108007568553951430) (lf 3260715) (lf 29139809902597)) (node (lf 7449600047) (lf 1843297) (lf 126454038577176) (lf 7449600047))) (node (node (lf 13355901063) (lf 4228358177) (lf 17114718383) (lf 13355901063)) (node (lf 396330512580509704) (lf 5302181903) (lf 1153060609606779068) (lf 396330512580509704)) (node (lf 56627600613383) (lf 1810525) (lf 3293511) (lf 56627600613383)) (node (lf 11879702673) (lf 486445941139456068) (lf 1753174) (lf 11879702673))) (node (node (lf 92919001325701) (lf 1630279) (lf 811091) (lf 92919001325701)) (node (lf 990879889489084556) (lf 1712335) (lf 17249067257) (lf 990879889489084556)) (node (lf 101716705222823) (lf 139103322218653) (lf 3293533) (lf 101716705222823)) (node (lf 32988905898004) (lf 127008828350631) (lf 138553498501216) (lf 32988905898004))) (node (node (lf 7674638247921714299016) (lf 114362498449544) (lf 16712130775) (lf 7674638247921714299016)) (node (lf 2214830097) (lf 1761491) (lf 3178761) (lf 2214830097)) (node (lf 7315234853) (lf 140202833862875) (lf 3219847) (lf 7315234853)) (node (lf 12685107355) (lf 1908967) (lf 12685107355) (lf 12685107355)))) (node (node (node (lf 1105927) (lf 103915996946589) (lf 15906480301) (lf 1105927)) (node (lf 10268893331) (lf 14832771277) (lf 1144052860663316666) (lf 10268893331)) (node (lf 55528894275589) (lf 1108007568553853078) (lf 3211569) (lf 55528894275589)) (node (lf 16040452263) (lf 436899747296051232) (lf 98966515908636) (lf 16040452263))) (node (node (lf 22541666164743) (lf 4161241120) (lf 17248936173) (lf 22541666164743)) (node (lf 87971199107208) (lf 14027448519) (lf 69827176546398) (lf 87971199107208)) (node (lf 127004935774343) (lf 53332555702301) (lf 3244363) (lf 127004935774343)) (node (lf 1466419) (lf 1062977070778040516) (lf 2031736) (lf 1466419))) (node (node (lf 10268844169) (lf 1468229558850871302) (lf 2056439) (lf 10268844169)) (node (lf 12819112091) (lf 15101206733) (lf 17249050849) (lf 12819112091)) (node (lf 8560118005452542083208) (lf 9298167940976811278492) (lf 3318163) (lf 8560118005452542083208)) (node (lf 103366442524836) (lf 8781695141208057757862) (lf 136354877866086) (lf 103366442524836))) (node (node (lf 1543675923) (lf 127557309071496) (lf 2039929) (lf 1543675923)) (node (lf 6509830169) (lf 14430134419) (lf 3211543) (lf 6509830169)) (node (lf 12684992677) (lf 15101321431) (lf 123154966773776) (lf 12684992677)) (node (lf 4094124061) (lf 1908965) (lf 4094124061) (lf 4094124061))))) (node (node (node (node (lf 1409359877) (lf 4094074909) (lf 1908905) (lf 1409359877)) (node (lf 29138736029715) (lf 1695949) (lf 8523849851) (lf 29138736029715)) (node (lf 10805780625) (lf 14765670596) (lf 3227941) (lf 10805780625)) (node (lf 15906218125) (lf 14967070935) (lf 139647641436176) (lf 15906218125))) (node (node (lf 4764917767) (lf 1564735) (lf 69826438291503) (lf 4764917767)) (node (lf 14429642899) (lf 8707854109071898083468) (lf 68727664771132) (lf 14429642899)) (node (lf 125906229469349) (lf 1794139) (lf 3277119) (lf 125906229469349)) (node (lf 3288719377) (lf 1153045214564941984) (lf 126454307012636) (lf 3288719377))) (node (node (lf 84122371432583) (lf 1679557) (lf 1071986469257216176) (lf 84122371432583)) (node (lf 10537361555) (lf 13893165199) (lf 9445881521099734106302) (lf 10537361555)) (node (lf 26940786647049) (lf 139103322218715) (lf 3211601) (lf 26940786647049)) (node (lf 12148170899) (lf 61029942616135) (lf 126458199326806) (lf 12148170899))) (node (node (lf 112710479126669) (lf 14430036103) (lf 2056403) (lf 112710479126669)) (node (lf 999903581619568790) (lf 1843409) (lf 3227907) (lf 999903581619568790)) (node (lf 1433773) (lf 69825498701911) (lf 3342701) (lf 1433773)) (node (lf 101716906541208) (lf 57731273498665) (lf 139654889193596) (lf 101716906541208)))) (node (node (node (lf 4630683653) (lf 8389107741) (lf 1639370194458083372) (lf 4630683653)) (node (lf 10182728842672787832836) (lf 5436448837) (lf 8523833403) (lf 10182728842672787832836)) (node (lf 1351717) (lf 423386749323591702) (lf 3162411) (lf 1351717)) (node (lf 7449485359) (lf 17114587351) (lf 117657945423896) (lf 7449485359))) (node (node (lf 13355786375) (lf 17114325179) (lf 16040911055) (lf 13355786375)) (node (lf 13745439023113) (lf 7449747535) (lf 139104127525053) (lf 13745439023113)) (node (lf 1026915284316102788) (lf 16846135515) (lf 3342661) (lf 1026915284316102788)) (node (lf 11215841098488869093392) (lf 15504023779) (lf 1474612) (lf 11215841098488869093392))) (node (node (lf 11342520455) (lf 15369543813) (lf 1007715) (lf 11342520455)) (node (lf 14698373275) (lf 53331750395921) (lf 9408965512754617893054) (lf 14698373275)) (node (lf 468400752277356552) (lf 15101305037) (lf 3277139) (lf 468400752277356552)) (node (lf 32988906012708) (lf 495453140528414758) (lf 125359358771296) (lf 32988906012708))) (node (node (lf 13892722831) (lf 13356277897) (lf 1126035161941164210) (lf 13892722831)) (node (lf 18143888220177) (lf 6107619411) (lf 3318163) (lf 18143888220177)) (node (lf 4094042157) (lf 12913153249393756520526) (lf 3342703) (lf 4094042157)) (node (lf 4228358203) (lf 136904835916005) (lf 4228358203) (lf 4228358203)))) (node (node (node (lf 11074117765) (lf 103916399665309) (lf 15906676909) (lf 11074117765)) (node (lf 47830433718279) (lf 7315497029) (lf 17114816731) (lf 47830433718279)) (node (lf 55528894308389) (lf 999917328870719638) (lf 3309867) (lf 55528894308389)) (node (lf 11879702695) (lf 436900847076180048) (lf 136349643374616) (lf 11879702695))) (node (node (lf 13356032135) (lf 4228259873) (lf 16040714415) (lf 13356032135)) (node (lf 396334361072549896) (lf 7449862223) (lf 1139548160517701820) (lf 396334361072549896)) (node (lf 1324083581899038726) (lf 68725987057755) (lf 3342663) (lf 1324083581899038726)) (node (lf 11879686313) (lf 486445941139456036) (lf 1835104) (lf 11879686313))) (node (node (lf 10268778629) (lf 56630687948871) (lf 811059) (lf 10268778629)) (node (lf 990895282651873420) (lf 14027448465) (lf 17249067233) (lf 990895282651873420)) (node (lf 101716168335497) (lf 16980353229) (lf 3342685) (lf 101716168335497)) (node (lf 103366442524850) (lf 131407143297191) (lf 139653010145376) (lf 103366442524850))) (node (node (lf 7674638256168252850316) (lf 1044949476048404616) (lf 17114783975) (lf 7674638256168252850316)) (node (lf 6509830173) (lf 1794259) (lf 3211529) (lf 6509830173)) (node (lf 7315365933) (lf 15101321435) (lf 83572547584016) (lf 7315365933)) (node (lf 9224227824150620029082) (lf 15638257833) (lf 9224227824150620029082) (lf 9224227824150620029082)))) (node (node (node (lf 1543577607) (lf 139100905971885) (lf 139104127590573) (lf 1543577607)) (node (lf 118207768879251) (lf 15906513101) (lf 2072701) (lf 118207768879251)) (node (lf 10773348923201055662084) (lf 66526963769431) (lf 3227955) (lf 10773348923201055662084)) (node (lf 16040583343) (lf 123710025113761) (lf 1277980) (lf 16040583343))) (node (node (lf 13745036271621) (lf 4161142816) (lf 17248919785) (lf 13745036271621)) (node (lf 101165808427158) (lf 14966989007) (lf 69827176546366) (lf 101165808427158)) (node (lf 95668787273862) (lf 68725987057693) (lf 3260747) (lf 95668787273862)) (node (lf 3959857203) (lf 1062977070778040484) (lf 2064508) (lf 3959857203))) (node (node (lf 11342585993) (lf 14430101703) (lf 2023651) (lf 11342585993)) (node (lf 14966595739) (lf 1712333) (lf 17249018081) (lf 14966595739)) (node (lf 8560118009301034123400) (lf 1826911) (lf 3178861) (lf 8560118009301034123400)) (node (lf 101716973658265) (lf 9076843046387410583718) (lf 138553901154406) (lf 101716973658265))) (node (node (lf 3422740499) (lf 647245) (lf 140754200477928) (lf 3422740499)) (node (lf 6509830161) (lf 14698569875) (lf 3227927) (lf 6509830161)) (node (lf 11611185293) (lf 140202833862863) (lf 125353990062096) (lf 11611185293)) (node (lf 8389107771) (lf 15638241449) (lf 8389107771) (lf 8389107771))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13022f4c4870981 0x15c00245eb88a2 0xe2c18a45ed809a 0x119c26245ef88f2) (w 0xddc14645f188c2 0xc3a2fac3810be7 0x119c18145f788b2 0x12c22fdc4b10bf3)) (q (w 0x11e418c45fd8922 0x121c25345ff8146 0x27405080048c03 0xc5c230831c8c07) (w 0xc761bc825f062f 0xf32302c24d0609 0x100c2424607875a 0x182e2ba853a8c13))) (q (q (w 0x12d2306c2e70745 0xc7c1cd460f8922 0x184e118816a8c23 0x185612584130779) (w 0x12f230bc2650635 0x186e186861988a2 0x12ca30ec2470601 0x99c18b461f8922)) (q (w 0x188e1f285ce8c43 0x75a312c4fd0131 0x91c184462788c6 0x18ae17383aa8c53) (w 0x1502277c4ef0a05 0x59414285170aba 0xad415c861a8a07 0xae61338004856b)))) (q (q (q (w 0x14660b284f30a31 0xee230dc2f50605 0x88425a462d88ae 0x17fe1c785fe8c5f) (w 0xc0a27fc57109fd 0xd64146463186b6 0x77c2d64633869a 0xa6c13d46358b5e)) (q (w 0x99c18d463784f2 0x91c1ac83088c73 0x76c23683068c77 0x12e231ec1270496) (w 0x1234260463f8812 0x124e24983328c83 0xea228bc51702c9 0xcca321c1090706))) (q (q (w 0xc4a066c2ff019a 0x84c2534645863e 0x18cc1814647867e 0x192e19f84a68c93) (w 0x89413e801303b5 0x91c1848357053a 0xbdc17c828d000a 0xcbc237422588da)) (q (w 0x1414681c7065f 0xc14181824d048e 0x18ec1464225844a 0x16d2326c64905ee) (w 0xa74184464f84ca 0x17b4328c24704fa 0x194e17b82f9051a 0xa341a58421088d))))) (q (q (q (q (w 0xc0c123824b04da 0x2f2136c653060a 0x65c136465380ba 0x120c0f2813f02ce) (w 0xf5c1e9803708e6 0xe413e426d84c2 0x78c2d740398596 0x163232ac58d07af)) (q (w 0x9b6327832104da 0x892327c24b0781 0x4fc0b381690c9a 0x114c253416983c2) (w 0x5a60b48482844b 0x10a4142860b0ad1 0x182e24884c48ad3 0x4289857109cd))) (q (q (w 0x86410f816a8caf 0x196e10784a68cb3 0xeda32ec5710a79 0xd9c186465f889e) (w 0x86c111816a8cc3 0x88e27984f08437 0x522278c1c70105 0x107414644f3822e)) (q (w 0x198e2258445057a 0x5ee225817b0885 0x4fa332c4430842 0x5aa0aac19702aa) (w 0x11cc23f46678932 0xe72335c3d30cd3 0x139c000466d8596 0x32407344e789d2)))) (q (q (q (w 0x13a602180b681cf 0x5aa337c5190add 0x195c0b246718276 0x144e28981648caf) (w 0xa12339c44f0769 0x85c0b5453d8a7a 0x32c199421d843a 0x75a33ac4970712)) (q (w 0x2040e4467782fa 0x72622984c08103 0x138627184e10001 0x133a271c0f30731) (w 0xe6233cc4970712 0x1244263467b86be 0x10a4114866e8cfb 0x19be25e84c1032a))) (q (q (w 0xdc239826102d1 0x19aa0b4c3d507a6 0x94c1e0466b89b2 0x1a0604680b88cff) (w 0x32424e808108dd 0xa2c16382c301d6 0x89c323859f0c9a 0xc4c2f482ed0126)) (q (w 0x121c2da83670cc2 0x95425d82650b7e 0x19ac13683d508e6 0x8940e8408182d2) (w 0x20426a85c081d7 0x9b624386468103 0x20a129c2530611 0x8bc26742c3818e)))))) (q (q (q (q (q (w 0x5a404085ae87ab 0x2061e9847308fe 0x11fa0b4c05b00f1 0x153416843d389b2) (w 0xbd418c449d8aba 0xf5624c83d48977 0x90224cc0610189 0x78c2414647835a)) (q (w 0x5a60dd81688c9b 0xc12335c2430611 0x3c4120468385ea 0x115c1db4685841e) (w 0x1e2344c1d30d0f 0xdcc18a406d80da 0x15d4295468b85f6 0x140a346c5470a57))) (q (q (w 0xeaa347c425084e 0xb641d4469185ba 0x1a5602b80c48d27 0x120a34bc3350611) (w 0x7da34cc47307de 0x90c1dc40c98192 0x1a6e20984b283ef 0xc5a111c2230001)) (q (w 0xeb41e7469d86f6 0x19de33b81d88d3f 0x3621d0c3a10189 0xeb41e846a1802e) (w 0xb9c1fa827a8d47 0x1a9e1a883028d4b 0x167a354c487097d 0x199a355c5bf041e)))) (q (q (q (w 0x1ab626684c9086a 0x14b6142865d0a59 0x10b41ea86130d59 0x1174266461388ee) (w 0x5fc09744cb8996 0x11d423f4017802e 0x197623a8482899b 0xad2356c4df0c11)) (q (w 0x13b400042b586da 0x1396272800089db 0x592000c4eb0001 0x14440b244eb8a1e) (w 0x59628a81648a1f 0x70a288c51f0385 0x14e414241c38a42 0x147e29d82848a2b))) (q (q (w 0xa12290c53f0509 0x150c14245398a82 0xbce2a782f2850b 0x13aa29dc5730ab1) (w 0x15cc28a44eb8ae6 0x14162ba85048a2b 0x139229fc5750ac1 0x15d428744e58aea)) (q (w 0x147e2ba851e8a1f 0x142a283c5710a0d 0x15c4299450b8ae2 0x14462b885108a67) (w 0x22a0c56b0a95 0x15ac0b240018ad6 0x14862b5852082cb 0x153229ac55d0a69))))) (q (q (q (q (w 0x15742aa45438aba 0x13b62ae84ec8a97 0x143229cc55d0a71 0x45c344450d8a52) (w 0x17c4219828c8a53 0x153e08b83ba8a9b 0x155608b862d039d 0x15342acc37f0519)) (q (w 0xc0c2fd82f70832 0x7040df86568a9b 0x7540e881150abb 0xff4125827c822b) (w 0x15622b5c2e70ac3 0x61425a455986ea 0x15ce10382408ae3 0xe8a2bac40704f5))) (q (q (w 0xbe400245fb85b2 0x5c06c462d8606 0x19061b186408caf 0x322344c0890171) (w 0x29c04140c9838a 0x31e06381c705fa 0x1492357c3630731 0x13ea358c21502ca)) (q (w 0xce435740018002 0xedc08c824489f7 0xbd431846af876a 0x1ad60bb86b08d67) (w 0x17ba151c2a30969 0xd5c30e45ef84be 0xe341c3828c8d6f 0x1aee04284ec8d73)))) (q (q (q (w 0x1af6031805300f5 0x18e2310c0a90c41 0xe3418b46398152 0x140548267051a) (w 0xc141a68359049a 0x129a054c2f50606 0x63c25f42678916 0x63c26146bf831a)) (q (w 0x7b40ee46c1831a 0x14542af84108d87 0x3c1dd455f82e2 0xb4428a85448d8b) (w 0x11ec13283148d8f 0x1b2e0b884108d93 0xd2c366c25f0519 0xbd435b8303062e))) (q (q (w 0x914111852e8d9f 0x1b3a369c00f0da3 0x51c367c0b70126 0x1b1c14782930776) (w 0x1b5402186ce8dab 0xab41af832506c6 0x1b56268860a8d9f 0x16ec2e0847b085a)) (q (w 0x1b2c35786d7875a 0xb442a3852b0a7e 0xed2295c2ad06be 0x14ac14782930dae) (w 0xe7436781ad06be 0x14ae19280fd0732 0x7c60f885110a25 0x12a2295c52b0b7d))))))) (q (q (q (q (q (q (w 0x14fe206816f82de 0x128a357c1ff04cd 0x102e205828f0ce6 0x102c156849d0a2d) (w 0x19ce19286af073a 0x19ca346c68d05a1 0x14fe07e853f034a 0x2421d9c3b308b5)) (q (w 0x6b429f40018002 0x43c36140918a56 0x24407e83988a57 0x9c1e84091864a) (w 0x63c0c5869e8a7f 0x19ce1d683b68317 0x1b3e15882b70799 0x91229fc0250a7d))) (q (q (w 0x10b42254245851e 0x1b1608c86c48daf 0xa06141828105a1 0x1b6614a82990775) (w 0x139c2a980850685 0x159a36dc53d0a42 0x1b2e36586dd8a32 0x123e114848f0981)) (q (w 0x14fa36fc3350c35 0x1b7c04846e1875a 0xe6c15784bc8123 0x8a411e436986d2) (w 0xece25083b28dc7 0x12250c07d0001 0x31c05440198032 0x16e2054c0f30b4a)))) (q (q (q (w 0x5c40b740918122 0x1b9621684ce82df 0x1b9e0c8852b0291 0x1ba608c8041029d) (w 0x1b0a375c52b029d 0x2ac37546578cae 0x1b9c28746eb8286 0x8fc35781f9041a)) (q (w 0x2440a180ab0482 0xab420582d10a8e 0xc9436f839d0732 0x13fc04d46e78086) (w 0x8fc35781910a26 0x2e403e814d004a 0xc940a78113016e 0x53636f80910dce))) (q (q (w 0x13fe122828f0d19 0x5241dd81910d69 0x8ac358468d83de 0x14ec2a0828106e2) (w 0x44c10a85230a4a 0x8560f782ad0d1a 0x144c1d6850b0271 0x8fc0a483b90322)) (q (w 0x13fc10a820b0a56 0x7bc375803d0086 0x2ac120823f03f2 0xab437481430396) (w 0x244192839d0732 0xd72048c14d0dbe 0x187a0a6c3050542 0x85610f81ef8836))))) (q (q (q (q (w 0x1da048c0fd0121 0x161210fc06f05b6 0x183a150c57906b6 0x2442dc437189a2) (w 0x14e42b2840e8123 0xbd433d831489ff 0x11ec192861b066a 0xfac1f485d904ca)) (q (w 0x2441f580a90122 0x2a60ff86e28123 0x148e0d281a90a2d 0x8fa292c2210d85) (w 0x2442da452b8456 0x85626882148123 0x8b229dc46d0605 0x1194267422d8a4e))) (q (q (w 0x24604885bc899f 0x10a2293c3ad0771 0xbd436445858ada 0x183e132827a8bb3) (w 0xb7c146467b87ea 0x1254259468d85aa 0x196420d84b28d63 0x11941ed46b582d6)) (q (w 0xfcc26a842d098a 0x131423283d88d93 0x1b2421680810dc7 0x196a364c4d507e6) (w 0x1354266465b867e 0x196e243865a899b 0xe62373c2cf0739 0x83c11e46eb867e)))) (q (q (q (w 0x1bbe17a86048ddb 0xc6c19882470d99 0x29c04183050976 0x12041c2f5038e) (w 0xbd437780830c72 0xf640ce813e8107 0xbac13d419d87be 0x5413943318092)) (q (w 0x11d404144bb84f6 0x100c24140838122 0x100c23f409188ea 0x1bc624384bc8c73) (w 0x17f2379c4330cc9 0x131a37ac41906ae 0x75a37bc4350462 0x20c2da46f9843a))) (q (q (w 0x11c426a847e8107 0x1bf623083028df7 0xe6a0c5c18b047d 0xa412d46cf8d9e) (w 0xabc15583cc8dff 0x111a367c6cf0e03 0x6ac1204703885a 0x1c1e1c283148e0b)) (q (w 0x1aa384c2090949 0x4603b80790022 0x9aa035c3810d25 0x137425842c7858e) (w 0x1c2e20984b08d27 0x121233fc0130cfd 0x134002470d89aa 0x196032807a8e1f)))))) (q (q (q (q (q (w 0xf6a388c2f7060d 0xaea040c3d90102 0x99413942b5856a 0x1c4e12583008577) (w 0x1c5619b83610731 0x5be106816f0481 0xe7238bc2e70751 0x71c00c471981e6)) (q (w 0x132a00cc1dd03ae 0x684074471b886a 0x93418440e98996 0x1b9623b86e48343) (w 0x10e438ec26107b1 0x10b4262471f88ee 0xbd42ff472188ee 0x2fc03081e88bff))) (q (q (w 0xdfc2654723817a 0x135c321437f8866 0x149e08b85268c87 0x4b2392c24b0609) (w 0x11ec30b47278302 0x10cc1c884ca8c2f 0x12de1ad84b68e53 0x1cae045821303a1)) (q (w 0x186a396c24b0785 0x41c329472f86ae 0x1bee20186fa8ca7 0xc0a398c3f90cd1) (w 0x10c4223414d829a 0x1cd60d6823e8e67 0x19a239bc4df0909 0x42c1d4473987de)))) (q (q (q (w 0xc5401a83188753 0xc6623a83d2806b 0xc5c15f82fb0519 0x11d413d86370636) (w 0x11fa18dc02d0066 0xc6c1ef43d389be 0xf7e08283a68637 0x18de23f84610d4d)) (q (w 0x18e2171c2e30519 0x81c0e8473b88e2 0x1cfe16a827c8e7b 0x18823a0c38d0c41) (w 0x92c184462186fa 0x1d1617c83028e87 0x1ac23a3c2f50c2d 0x66422446b18826))) (q (q (w 0x1d2617c87248333 0x132a3a5c3810749 0x12c23a6c2bf0582 0xa6c14f830108ce) (w 0xea61c183a8853f 0x185a01ac2fb0069 0xc6c0ce461785fa 0xebc1fc826508ea)) (q (w 0xc6e17a8724833b 0x19e172806700f5 0x1c9203dc2d50895 0x13c2172c3bd08d6) (w 0x1d3422444f185f2 0x1d3e17a85ee8e9b 0x11ac1e087270779 0x18a61a786288e4f))))) (q (q (q (q (w 0x124420984d10961 0x120626c84808ea3 0x18523a9c06104f9 0x82411e4615875e) (w 0xa1c16c86f28eab 0x8bc06446f389ae 0x3260b58667043a 0x11120dcc1b9036a)) (q (w 0x12e410d84310366 0x4ec0d9815e888b 0x120623984808eaf 0x9f4162802f04d5) (w 0x11dc1ec475984e6 0xf440c9813687b3 0xb4c1714193879a 0x6140f9816a85c7))) (q (q (w 0xe620c2c4b50962 0x15740e841f3863e 0x11e417d87068abb 0x18761a7861c85f7) (w 0x1802383c2ab04b9 0x14b4122475b866a 0x1d7617683028a5b 0x2e23afc619061d)) (q (w 0x11dc33e47618086 0x14841794763885a 0x120c23181d885e7 0x121c1b384bc8ecb) (w 0x1da61a983028ecf 0x1ea077c0ef0171 0x7e431f407b8866 0xafe15f83aa8c7f)))) (q (q (q (w 0xd0a3b5c3670731 0x3f40f9476d8522 0x3f4120476f86ce 0x185e04f86168ee3) (w 0x1a8a3b1c4d10ec5 0xf9434f46a387ca 0x1b861f286e08ee7 0x202364c4770d91)) (q (w 0xa7414f408188e6 0x1d5e1fb8756853f 0x1d92240c3f90901 0xf9433941e383c6) (w 0x11161fb84448ecb 0xf761ee845f07c1 0x16021f0c2910815 0x1aea205c57f07ca))) (q (q (w 0x17e431740898112 0xf9429345f986b6 0x1aee08e81d28c5f 0x4d609a803d0295) (w 0x1b4a3bac2e90755 0x1dde05c80b700fa 0x10423bcc31f061d 0x11541dc83b502ea)) (q (w 0xafe15f83a68ef7 0x1a2a3bec0f90e09 0x12f223dc47b04ca 0x972345c48d06d6) (w 0xa441cc477f8a6e 0x6ac16842918736 0x6ae28f85030a8e 0x16ea28fc4730b75)))))))) (q (q (q (q (q (q (q (w 0x154a2a3c5b907ca 0x154e3b685218a42 0x149c1db82970821 0x13d2208c117075a) (w 0x4da27ac04509c2 0xa12285c5130a16 0x3dc37547818446 0x1e0e18f86608dd7)) (q (w 0x37e06b80df01b1 0x5623c2c11703a5 0xd02009c15f0026 0x18923c3c5150aa2) (w 0xd8429e462589ca 0x14cc12e478986ca 0x11dc263478b8a7a 0x1dfe111877e8f1b))) (q (q (w 0xc323c7c3530749 0x7e425b475d8eba 0x7de0fb8306896f 0x5ce0b98177076d) (w 0x1292183c0fd047d 0xcdc3474791890e 0x1e4e08b81ce8d1f 0x73a34bc2430d2d)) (q (w 0x6a40a74795837e 0x25c11147978226 0x80c2524799812a 0x3f43aa479b8916) (w 0x138e19f84e28eab 0x1e7611582290a2d 0x1b9a3cfc44f079d 0x6541e746e78676)))) (q (q (q (w 0x3fc39a47a18322 0xf404b80b48e6b 0x1e8e105879c816b 0x1e6411182590621) (w 0x1a8c159842a8f4b 0x1a8e196845a8857 0xdb418682b30de1 0x1ea620684a48f4f)) (q (w 0x52a3d5c043029d 0xf2c27947ad8052 0x70e27681c28f5f 0x1ec6102811b03a9) (w 0x11323d4c20d0f51 0x340a7444d87fa 0xff41e147b3800e 0x80c3ca47b58826))) (q (q (w 0x1eb601187ac8f2b 0xc44012801f0295 0x139c2b140258f5a 0xc46216878c8297) (w 0xef23c6c4dd0b6d 0x107c09643ed87da 0xfb61d783ec825b 0xefa20fc07d0c49)) (q (w 0x48e1ff8123082e 0x196420bc2310e35 0x1eb622981ce8e37 0x1ede0fd82050a2d) (w 0xf0e1ff84130785 0xdc2074c23101d1 0x1ca38dc4d10e36 0x364072821b0362))))) (q (q (q (q (w 0x2da039c06301aa 0x6dc0b540d58076 0xeb40c940e58366 0x39421a84488363) (w 0x12cc14e82190cb2 0x86624884190962 0x1ee61c483910519 0x86626882190e36)) (q (w 0xf6a3ddc6bf0475 0x4840b547bd8862 0x7760eb81dd038a 0x1ef23dfc22f01c9) (w 0xee23e0c16b0ce2 0x8ac3dd43b9839a 0x9f415e826a8f77 0x3fc16842bd84f2))) (q (q (w 0x1f1601083d08f87 0x103a3e3c1970281 0x8bc07346dd8dba 0x1f2616c828c81cf) (w 0x1e021efc38307bd 0x1e23c0c25904ae 0x69c11f47cb80de 0x10ec118867c8f9b)) (q (w 0xfc340467d88ee 0x2600481d48f9f 0x16e02d80730c05 0x153a039c21b0969) (w 0x13a23e8c4b90812 0x3ec3b044e981f6 0x75431f85288ec3 0x18fe21783dc8a53)))) (q (q (q (w 0xf02049c093061d 0xf02096c3bd025a 0xf6a095c24f0256 0x104c2dc424f8876) (w 0x10ee130863e8783 0x11dc0b58671049d 0x18fe20d816a849f 0x1b2338c22f02d5)) (q (w 0x10bc38e406d836a 0x1f4e16a828c8e3b 0x110a339c3e70ce5 0xe041d147d5886e) (w 0xb341cd438185a6 0x1f6601e80b68faf 0x10ea088c111039d 0xf9c293443b87ea))) (q (q (w 0x1c761fa871c8a4f 0x1042365c1710d95 0x40c02d441187ce 0xd6c29d81d680b7) (w 0x8bc35a453b8442 0xe042f983a28fb7 0x1ae084806a8fbb 0x12d425c84950c7d)) (q (w 0x180c06144958436 0x1d6422140c38202 0x12e633982430812 0x3a40b5821b03dd) (w 0x132a073c4d101ce 0x1ee219807b0f7e 0x1d8a074c04d04f5 0x1344248867d0fb6)))))) (q (q (q (q (q (w 0x86e151861e83df 0xa8e07b80fd0b11 0x77231fc4d90e61 0xb4c3a541dd8cb2) (w 0x16b41f585b885a7 0x394331824e8e63 0x1c8411783d90712 0x12442688763085a)) (q (w 0x93e31185d081cb 0xf662c983e50b29 0x188e030875703b9 0x14a23a5c1fb0d95) (w 0x79c2404529822e 0x7040e944818b7a 0x114c1b4866e83a7 0x1d6604a80b28eaf))) (q (q (w 0x2ca161c2f90585 0x4742ae47bf812e 0xc323efc7b103aa 0x14d429c87070656) (w 0x1f8e04b830e8fc3 0x1f9629c87e10656 0x4e23f3c79d0479 0xd5c14641398042)) (q (w 0xbe431847e98696 0x193c350812c8fd7 0xebc1ad83f10496 0x9040a381d4825b) (w 0x12442b885fc828f 0xda422887828ae3 0x1fb61cd86a18556 0x64439884f30b71)))) (q (q (q (w 0x148c081823f025a 0x81c0fd87b70b3e 0x16bc2d6814703f2 0x10404a812d89da) (w 0x2d405c80b30af6 0x120418f85ad0ec2 0x94312414781fa 0x51e0a3858c8323)) (q (w 0x10c020812d0af5 0x2cc00f80950b5a 0x4b624083230172 0x15ec3c683510ee9) (w 0x4b407685b701f2 0xfc4327412d828e 0x8c3bf4147875e 0x4b6096858c87e3))) (q (q (w 0x56400981810261 0x5660b2822c8027 0x16f426c83fb0cd1 0x11940c24165825a) (w 0x8b63db87de8303 0xfee11582350fbd 0x7f60fe820b0a2d 0x1a4a240c3570f71)) (q (w 0x1f7420c86b708ce 0x18961a884dd05ce 0x1e7402281a7060d 0x139427684f7045a) (w 0x1d5c35d41a78f62 0x69e07e87b1034e 0xd9c0d386150b71 0x25c04a80b9078a))))) (q (q (q (q (w 0x69e19180fd0166 0x1bdc39084810301 0x11dc26880e50ec6 0x16dc0d385c10922) (w 0x16bc1fb81430c4a 0x742072c12d02ca 0x3942c6412d837e 0x7540b6824081cb)) (q (w 0xd6c0394165840a 0x4ec24a859e80e7 0x69e23387128303 0x167c1a881050c55) (w 0x8b62db80e50116 0x4a128c2510519 0x12540c084130366 0x167c0f5835b088a))) (q (q (w 0x4e072808b07ee 0x1cc42bd81170f55 0x104c0d181b50b72 0xb2c1fa84430896) (w 0x125407e86110862 0xd9c2cf835b0b5a 0x39404580130b7a 0xfc2009c78d045a)) (q (w 0x2bc322875f0566 0xd9c1908087011a 0x1db41778660815f 0x1e6429b85570e0e) (w 0x1dbc05780b7012e 0x127c2de80fd0c22 0xc84046808b078a 0x4e072801306ce)))) (q (q (q (w 0x16ba057c0970fb1 0x148a009c63f0026 0x606120823d0452 0x1ce248867d00e5) (w 0x167a0f5c0130b81 0x22c0f584d100e6 0x12040c2407381ca 0x13443b187210dee)) (q (w 0x16cc072c4770922 0xc3a009c0730026 0x23a039c36b05de 0x1632047c4e109f2) (w 0xbc418741eb8026 0xa32047c08f083e 0x1552116c29b0582 0x1a1c3c9429b83f2))) (q (q (w 0xb0633585548567 0xb921f8c2f70605 0xb96209824b07fa 0x107e0ea81c10da5) (w 0x7da218c34b0e21 0x110a0fbc2ed08aa 0x8bc394444587fa 0x112e103859e845f)) (q (w 0x8c624882310309 0x105a1bac3750e41 0xb741d144818722 0x1ca4240867085bb) (w 0x148c01284ec8747 0x11640df81c1001e 0x45c3c9855503aa 0x105c3ed449587d6))))))) (q (q (q (q (q (q (w 0x8bc14644cb8996 0x1c6c20b834b0d6a 0x1bd424885b10f72 0x12443dc84ca845f) (w 0x81c24a85728997 0x6d400844e181ee 0xcf41ce44f982ce 0x18ae0d2823e8c2b)) (q (w 0x148c11f87a30481 0x90211fc4fb0a72 0xbe4387464583fa 0x88a327c303017a) (w 0x1efc14286c7007e 0x13ec04580b90eb2 0x19861b3839b0522 0xe6436983350fa1))) (q (q (w 0x102415946698522 0x45c25a85fd03f2 0x1b4c14d42b38922 0x1de4012807d0cd2) (w 0xe6419a852903ee 0xa6e08b83eb0522 0x180c327c1a10c9d 0x19ae08086698342)) (q (w 0x14f2338c2b30b56 0x139c3178673052e 0x23404385e1004a 0x19c42cd81eb03ee) (w 0x167c1ad82b30a52 0x45c0e5836506c2 0xd6c2cf41f787d6 0xacc338859a8a53)))) (q (q (q (w 0x7dc14d80fd0a52 0x7de2d683eb09c2 0x124439484810fb5 0x132a240c7e90567) (w 0x19cc0a2869f0846 0x9041138763045e 0x17f420483eb047a 0x124425a85af03f2)) (q (w 0x3dc2cf41458dea 0x16bc2fc8145045f 0x16bc159828c828b 0x51637a81450696) (w 0x1cd412087a103f9 0x3dc29c86c7035a 0xa3c14983b483fb 0x7f61f583ad03fa))) (q (q (w 0x7dc2d681450b81 0x1b2c0e68764828b 0x12520e6c2410fbe 0x1ecc04741f78472) (w 0x1e141fd81c8811f 0x13cc0a78021011e 0x138414d80fd03ee 0xd9c2d683eb022e)) (q (w 0x140c105877c811f 0x1e5a0a7c6a10d8e 0x7260f881c30082 0x8fc2cf85f90b5d) (w 0x123c30882910d42 0x7de04785ad06ce 0x167c2fc86690b15 0x3b407e80f70a52))))) (q (q (q (q (w 0x16e40a2808f03ee 0x5161ad8668811f 0x184414884fb029d 0x16da0a7c367091e) (w 0x8ac315408f811e 0x23c18f85b683ef 0x69e0d3870a811f 0x42105c2cb0889)) (q (w 0x1132008c0770306 0x9041ce81a30596 0x3dc0fc831f00ef 0x69c19a84130a52) (w 0x3dc10380768307 0x104c0c1861f0b56 0xc7c0d3833506b6 0xd9c11781f280ef))) (q (q (w 0x69c1ad833500ee 0x68c113874c80ef 0xa342198241047a 0x60e0fc84130b66) (w 0x1122117c4370cb1 0x8bc12081a30cda 0xcd42098183051a 0x1dc0fc83570696)) (q (w 0x16720c1c31f034e 0xd6c07b85ab0902 0xc7c105839c845f 0x76c094816b086e) (w 0x187c234828d0b66 0x8bc0c1869b0d62 0xd5c1a583350826 0x7ca0c1c077034e)))) (q (q (q (w 0x6d4008420b86ce 0xa8432c807105b6 0x3dc07f859d0fd2 0xcd424f820b01da) (w 0x5aa008c35706b6 0xb6c037812909f2 0x16743f482a103b6 0x82c07680f701fe)) (q (w 0x4434d86b108d2 0xd6c1ab80770306 0x23c24f81a7066a 0x3c0c840118b6e) (w 0x11640e085f7015a 0x155408b879303aa 0x1c61a5828c801f 0x127203bc2ed0125))) (q (q (w 0xe6c148879d0d42 0x9040d481ad047a 0xc1a047c367063e 0x24e07b82410f46) (w 0x150c27687cf0501 0x190411580fd0f6e 0x4a6177830f012a 0x1b640c1c5210685)) (q (w 0x69e12382a68323 0x1de18180770c9d 0x45c3c9841f0aa9 0x8be02087988417) (w 0x2cc05b803d0db5 0x104344403d8f32 0xa6e02086808473 0x1fb2150c2570c0d)))))) (q (q (q (q (q (w 0x9a407442a7863e 0x17840d083f50c5a 0x7cc19c833503fa 0xace07b86110596) (w 0x184415982ab0eb9 0xc7c07b81f3066a 0x123c153823e8567 0x8fe18f80f70522)) (q (w 0xe5400884d10565 0x1b1a159c5ad047e 0x60c0f9839701fe 0xacc18f82db893e) (w 0xe6c076866885db 0x902183c5ab06b6 0x3a40d6843f096e 0x43400284670b0e))) (q (q (w 0x6843f5863101da 0xd6c18382cb00ee 0xc3412a84d10b56 0x4e2074c31f05de) (w 0x1e5c2b781490a1a 0x4e633784290226 0x52403f81190385 0x4e41d683cb08b6)) (q (w 0x9c11b8235001e 0x3e115830f061a 0x1edc11987af0fc1 0x7cc11583eb011e) (w 0x1672047c31f0c22 0x40403b41198cd6 0x3c0f983350b3e 0x123c24686410d16)))) (q (q (q (w 0x4417682ef01d2 0xc7c2d683eb072a 0x5142d540e98566 0xa4407684d10273) (w 0x113c1d6866e8293 0xa541da81138226 0xeea0e1c2990db2 0xa4c14783b50226)) (q (w 0x3a40a481c3072e 0x4415985ad07d6 0x1da074c31f072a 0xc1c1668587021a) (w 0x1da089c5ab06b6 0xa9c0768397066a 0xe5400884d10226 0x1de18f80e90566))) (q (q (w 0xaac15786190f05 0x1344074811300ee 0xacc18f83950022 0x4426885c080ef) (w 0x1de03b8367072a 0xa12074c1010289 0x9143bd403d807a 0xc4c3cc852f0ace)) (q (w 0x8e401e82ab061a 0x7cc308859b0672 0xc7c1f5823f0522 0x13a4168414981ee) (w 0xf42a28799073a 0xf618f8515050a 0x12ac32c81b50e65 0xeec1fa810f0d86))))) (q (q (q (q (w 0xa4c14785e10b0e 0xe740fe82cb059e 0x13842d9803d067a 0xd941b0859b0472) (w 0x127c268814906ce 0xfac1ca801108fa 0x3dc03b831f0b5a 0x7cc3e183968293)) (q (w 0xc7c0a482da836b 0x1304247800e83fb 0x3f4196859b097a 0xc7c1f5839b072e) (w 0x10640d3423385de 0x35c06d82c9051a 0x1b0c00b80d901be 0x108c047858b0442))) (q (q (w 0x166c2c486410d16 0x954193814908fa 0xbbc186830f004e 0x4426882330596) (w 0xcd42d68077072a 0x35e0fe831f03e6 0x10443bb800b0295 0x8140f585e10a4e)) (q (w 0x2e24f81cb0416 0x40c2c381ad0f55 0x1b0c087801701b2 0x16ac00585b30442) (w 0x5e3f285848017 0x23c0e4845b075a 0x123c320868b03ee 0xcb406b80950016)))) (q (q (q (w 0xfac23e81f3066a 0xc3418780270292 0x7f4119831f05de 0x1dc1ca801109a2) (w 0x3c345408f8b5a 0x166c247848d0c82 0x7f4177808f01fa 0x134403b85ad07d6)) (q (w 0x3e18f83950022 0xc4c04b80950015 0x1a8419a82ab0b36 0xfac23e81f30c22) (w 0x13440a480770b5a 0x3c18f83950022 0xd6c11086568017 0x165421282a0811f))) (q (q (w 0x166c2c4808f03d6 0x3c00580ed01fa 0x1dc2d683eb08fa 0xe5400884d10292) (w 0xa4c147854e8017 0x70c04783970b16 0x3b407e859b0b12 0x11f4005827f0522)) (q (w 0x1dc18f85ad07d6 0xe5400884d10292 0x2e42af86c48017 0xfac01e80410dd2) (w 0x14942d9400f863e 0xeea01ec10f022e 0x6441ce8293051e 0x16ac07e800f007a))))))))) (q (q (q (q (q (q (q (q (w 0xd9c1b283610b36 0x11f424f84d10016 0x16b41f583950022 0x16e40a48077063e) (w 0x3e1b382a68017 0x17ac25e81950851 0x9c3c5401188a2 0xc2201ec30d061e)) (q (w 0x7ca020c24b06b6 0x2a03bc3610672 0x3b424c400b85ca 0x169c1188762811f) (w 0x9543ae40d78b56 0x366030840704f6 0x1ee42cf805b01cd 0x36e294805b8af6))) (q (q (w 0x37e2e087630b75 0x1d941da811d0a59 0x37c1d686cf0abe 0x15cc11e82270b72) (w 0xe6c24f8077040e 0x145206fc31f0522 0x1db42a883ad0d9e 0x954030857481cf)) (q (w 0x39c0a4c2ef061a 0xa441cc800b093e 0x39e18f839b0596 0x60a089c1130aa5) (w 0x35c080805b059a 0xcd424f84d10dea 0xe641cd849f0226 0x16e407381490522)))) (q (q (q (w 0x2c1cd82cb01be 0x1bd406d405b863e 0x3dc07f813909a2 0x16e005805b01da) (w 0xe64165833501b1 0x16c31a808f0736 0x16e18f800b0286 0x15cc11e818d0355)) (q (w 0xa02047c4fb040e 0x143c2a087b70e0a 0x35e27e850109de 0x59422d83c90cdd) (w 0x35c04c807d00fe 0xc3c186822b004e 0xbbc24686410d16 0x2ac247808f0306))) (q (q (w 0xa441cc839b054e 0x6ac3224027863e 0x14e42d781dd0312 0xe6c14882a709f6) (w 0x9c24781430c6a 0x16c18f800b093e 0x46429d859e80fb 0xcd4013863500fa)) (q (w 0x2c0a1849f0732 0x167a013c31f00b6 0x9c07680f7028a 0xffc1258752804f) (w 0xcd41cb82cb00b7 0x1fe16b828c80fb 0x92c02d82e10862 0x1f43a1405b8af2))))) (q (q (q (q (w 0x9e013831f0016 0xccc067857102d5 0x1ec146834b05ee 0x134437a8407082e) (w 0x1f61af807b8922 0xd9c2e0800b004e 0x21c1114027804e 0xce436d408f811a)) (q (w 0xe6414883130556 0xb3c30a40998736 0x13dc02280990f12 0x1c04284e709ca) (w 0x26616b87ca808b 0x33e200824b04ed 0x35e093824b0785 0x13d206cc0270b19))) (q (q (w 0x2cc05b82f1011a 0xc4c12c831f0ef2 0x23436d40db863e 0xe643bc80b305de) (w 0x1ea06fc31f0522 0x2c26886f50f72 0xb3401180de81cf 0xe6c06d80b70626)) (q (w 0xbc400040db863e 0xc4c0038023008a 0x605b80b3061e 0x68c0e683c1088d) (w 0x108c1e4824108b6 0x1a2c094830d0456 0x154c177832d0c82 0x3c24784070cc2)))) (q (q (q (w 0x25c16582910b82 0xc7c1cd839901b6 0x364005849f0286 0x14e43608092800f) (w 0xc7c1488077029e 0x1df41404045801e 0x14440f8854902e6 0x1c2d7407788b6)) (q (w 0x8ac214400781ce 0x154c049c6410d16 0x3c3f286610ada 0x1c2d880e70bc2) (w 0x127c1cd83990522 0x9c0f580d9063e 0xd7c03d800a800f 0x170203dc007004f))) (q (q (w 0x1e03d800706ce 0xe6419a800b0432 0xc7c000407b863e 0xf2403b85b881b7) (w 0x1a2c31e830d0456 0x884177832d0c82 0x123c022859f0aa6 0xa441cd85c1001e)) (q (w 0x36c04a8399066a 0x1c0e5807b063e 0x36424f800b0286 0xd9c2e0802700ef) (w 0x7bc003402780ee 0x5a03bc0270b76 0x154c320868b032a 0x3c013849f008a)))))) (q (q (q (q (q (w 0x170414883990736 0x5e18f80d900ee 0x5c1b381ef0b81 0x3f401380070b76) (w 0x7ac2ca400781b2 0xcd43a88546802f 0x2c03e83c503e6 0xf142a34027800e)) (q (w 0x1de00382e5008b 0x91c13083f10519 0xb2c19a827d04f6 0xd9c030839b03e6) (w 0xf8c00585bb0b82 0x1dc00b80e7000e 0xf1c3c14017863e 0x19840c182ef0d16))) (q (q (w 0xd9c007876f0522 0x5c18f849f0b82 0x16ec2d78027000e 0x4e00b80ab0026) (w 0x1c00580d70089 0x77c31140178026 0x2c2c685bb004f 0xf2022c0170026)) (q (w 0x1f842b680110126 0x41cd8291012e 0x3c1b3831f0ede 0x5c02280e70b82) (w 0x72c0058143093e 0xc416340018026 0x184175816904f6 0x3e1f183d90816)))) (q (q (q (w 0x1634005804100b5 0x3f407f800f01ee 0x2c003800101da 0x3a42cf40078616) (w 0x1c00080f703d6 0x3c013858c801f 0x400580fd000e 0x1e00480b88003)) (q (w 0x13b2000c0010b6d 0x8a429180890eb2 0xc8c078823d0482 0x2e22b87a08013) (w 0x9ca007c2f70ce9 0x2008c27d005e 0x96418940018c4a 0x13ac28d4013812e))) (q (q (w 0xdec18a4017835e 0xddc1a283a4804f 0xab422a830c805f 0xd1c306403d8e02) (w 0x17ea022c3730083 0x1e7c25f405b86f2 0x9e23c802680ef 0x144a007c34d001d)) (q (w 0x44203dc16f0d5e 0xcdc142407d8422 0x8401183d08127 0x1e1a010c6e1016e) (w 0xd3c34840238532 0xf3c37f83cc81af 0xbbc1b587e281b3 0x22c043834109da))))) (q (q (q (q (w 0x139206dc54b011a 0xd4c1ef40df810e 0x1e840c540e789ae 0x8943c940ed875a) (w 0x44e07f86468223 0x466045821303a9 0x49e392824b0e4d 0xc0a094c68d04f9)) (q (w 0x5c41204139868a 0x3540d7414582ee 0x143c276851d012e 0x90411e818d0a2e) (w 0x83c07a82408293 0x44434b855481eb 0x53e17b83048297 0xc620b4c34d0605))) (q (q (w 0x135c36b41778806 0xa1c145835c8307 0x62e26c86388313 0xa320c8c4d90c11) (w 0x91c146405b80b6 0x69e20a83ec8347 0xea20d5c0a70009 0x11e436a41c385d2)) (q (w 0x73636f83988393 0x726219838b0391 0x33e0278263019d 0x1bd20eec34f0519) (w 0x67c30541df89a2 0x134424884c9030a 0x37e04680de833f 0x168201ec2ab0079)))) (q (q (q (w 0xcba0f5c58f0116 0x3c437641ef85fe 0x7ce0d2815883e3 0x15a20fec2510779) (w 0x12fc0c782b70652 0x1c2414c823b0982 0x63e1048601090e 0x3d20eec34503b9)) (q (w 0x42401740f5835a 0x6341498502805f 0x1abc120823d0952 0x22c077416f82de) (w 0xa1c144839281df 0x8e405784e68433 0x17a40ca86f08443 0x66e0cd813e832b))) (q (q (w 0x74a118c4750c99 0xf9401041d3810e 0x60e17381828043 0xdd20d3c249034d) (w 0x1df2119c4d7092e 0x65c1ed4235841a 0x65e23b84650cce 0x129a11bc2d90591)) (q (w 0xe9a11dc4890652 0x136c1aa82bf0be6 0x8fe2e380010bba 0x8fc1cf80410f91) (w 0x42ee84db053e 0x4141d540418b8e 0x17741aa84db0082 0xdf4020c5c70002))))))) (q (q (q (q (q (q (w 0x11402d835505ba 0x10626e804106aa 0x11615782ad0de1 0xcca02dc3530341) (w 0x1c4a065c0cb0692 0x1c9211fc2f7068a 0xbdc09c424585ee 0x94634682748273)) (q (w 0x8be059822f0171 0x6a60d4820d0481 0x108212ac2e70c85 0x1e420c3c187054a) (w 0x18320b9c40d02e6 0xfe415d425989ae 0x9de162866484eb 0x9fe235867f0e4d))) (q (q (w 0x1e42140c41d088d 0xcfc38c4287828a 0x83c0b7839c8513 0xa4c251416f867e) (w 0x5ba147c33b072e 0x48c3e0416f81ee 0x2da091c3af0936 0xddc06542918646)) (q (w 0xe1406682b88197 0x98c1394293892e 0x84c19f8224852b 0x1e243eb42258e56) (w 0x59c210429f850a 0x5d60ba81d48543 0x1712152c0010b85 0x10c07742a78002)))) (q (q (q (w 0x3be19d868e8087 0xbdc23781bd039d 0xefc0fe810f0246 0x824040843d085e) (w 0x136426f85bf0b6e 0xebc23981e10b5e 0x48e34c873907de 0x108c26a87670b81)) (q (w 0xfbc1d785b70102 0x137c2df85b50e72 0xb4c14640818e72 0x48c0ce8080837b) (w 0xa32040c73909b2 0x1edc0c041238552 0x114c384418183ee 0x7de1068518833b))) (q (q (w 0x16ba0cec19d03a1 0xf4c2db41fd8106 0x1632106c3f308e6 0x20e2da82310106) (w 0x79a118c6eb0b3d 0x10ec0ab85ad0106 0x19ec12380bb051a 0x834040868d04ea)) (q (w 0x1d1c23983f30906 0x16d42ec83870b6a 0x9ec13081a28107 0xb40cd40bb84fa) (w 0x10bc21d82c902ae 0x9cc2418247051a 0xfcc34680bb08e6 0xe64190858c8337))))) (q (q (q (q (w 0xbe42f683350546 0xd9c18283090c76 0x66c130826f051a 0x1b242e083f30176) (w 0x66e346820d0106 0x192a0b4c2f702d1 0x68e0b4859f0d56 0x1b242e084870336)) (q (w 0x68a0cdc20d093e 0x1704243820d093e 0x68e239863909aa 0x55409f82a1088d) (w 0x10ec05d802d02ae 0x68c1c9868d085e 0x120c31c84d50432 0xe541f9808108e6))) (q (q (w 0x20c185849f041a 0x18fc2df402d8336 0x124002402d805a 0x8b413d404980a6) (w 0x1c22029c27907ba 0xb8c25d40818cbe 0xac01980528107 0x14e23586048057)) (q (w 0x9f205dc1e10b5d 0x4fe125823f05c6 0x6820aac24d0579 0xbd42f781578c66) (w 0x68e0eb85ae8337 0x1e720d5c1ab062d 0xfd40c141d7850e 0x786154825a8307)))) (q (q (q (w 0x66621a8199098d 0x18020e3c1c70b5d 0x3f405c420d8412 0x8b619b83988433) (w 0x596078808b02c9 0x904384816d0f59 0x1d1a0a2c205028a 0x4842d740a5814a)) (q (w 0x5b60ec85ae8243 0x16ba0ecc1db0b5d 0x7142d74125824a 0x76e10b85ae838b) (w 0x7a20f3c1cb03cd 0x72c09841e98396 0x81610e85ae8263 0x16ba10bc6770b5d))) (q (q (w 0x31c2d7421d8cb2 0x85610a85ae818f 0x16ba11fc6f90b5d 0x13c42d740198032) (w 0x9be0e58726848f 0x16ba0dcc1b90b5d 0x189c2d741e383c6 0x32606485ae84eb)) (q (w 0x1c8a095c12b0b5d 0x72c13f42878396 0x49e0e5812684ff 0x72e0e281db03b1) (w 0xc720edc1ff03ed 0xd3c1a2828d014e 0x181400240a78c36 0x29e053862105ea)))))) (q (q (q (q (q (w 0x11e424b83850989 0xa860fc875a83ef 0xef2151c0a70b69 0x926124841507fa) (w 0x52a155c4610609 0xa6420742af8412 0x82425387090567 0xaee1b48502856f)) (q (w 0x180a094c3fd0251 0xb0a15fc0bf0d2a 0x45c15942c3838e 0xace0b187950f36) (w 0xb1e3a485ed0ac1 0xb1c3a1829d0fa5 0xa32163c72505ee 0x9cc14e82d5048a))) (q (q (w 0xd72139c3fd0496 0x62413581a7048a 0xe54139830b0002 0xe7401c80b8834f) (w 0x16842c780f3064a 0x92c0d3831b03d6 0xe619a83fd058e 0x4620d3c3510549)) (q (w 0x6241358147021e 0xb1c2ea85a30b22 0xe601c81a704e6 0x1c920a3c7490009) (w 0x7ae125805904fe 0xff401c856b028e 0x4642cb40398636 0x178c08785a9058e)))) (q (q (q (w 0x3aa08cc2e50072 0x84c04580eb866a 0x16a408c87b50bc6 0xe4163824b0b2e) (w 0x137c15586388073 0x136422141198496 0xb1408c81890826 0xb415e826b04e2)) (q (w 0x92c139831b0072 0x15ac1ae403987fa 0x49c235804f0492 0xc0a7872505ca) (w 0xc241fe824b0072 0x1cfc14640398496 0x9bc0028249009e 0x94c3a2846b05ee))) (q (q (w 0x4661fe824b0602 0x9bc00282d5019d 0xff412582f9051a 0xa3416a8294819f) (w 0xd340678724824f 0x33e01c811906b2 0xd3406781eb0251 0xff412580390232)) (q (w 0x49c16f80108073 0x14e029812a8023 0x14c1258011028d 0x4612283fd0072) (w 0x133a01cc2f70519 0x33e1c8805388be 0x46625687d50439 0x2161108085045d))))) (q (q (q (q (w 0x49e11780af011d 0xe92094c1d70479 0x135c1bf410b8216 0x6e4031821e8257) (w 0x33401a800480c7 0xa341a68385092e 0xbd42f7863b0336 0x2a415d403588f2)) (q (w 0x90419d833702e2 0x180438480fd0f76 0x8b2054c4870412 0xab437540cd86c6) (w 0x129c244839d02de 0xa42854147867e 0x53e0fd812c8053 0x5be14d84ed0301))) (q (q (w 0x114212836d0569 0x5c62ab8340808b 0x1212013c265004d 0x13640a1840303ce) (w 0x5be09a816e8313 0x4a40ed86bf0a55 0x1b9c0668539050a 0x16b2066c48701fe)) (q (w 0x194064412982c2 0x16b2032c06d0372 0xb1c2dc404b8096 0x3260ae85ac80db) (w 0x2020aec6170009 0x441274081822e 0x5940c6855c82c3 0x2cc120801f047a)))) (q (q (q (w 0x66e04582070172 0x75e2bb80fd0af9 0x7ae07c80ff0b21 0x86a0fdc0a70bad) (w 0x42da42138922 0x1e2404282848437 0x87e11d822c810b 0x75a110c4070b59)) (q (w 0x8240ce41d783d6 0x8be24387ba83d7 0x11208cc4af0231 0xeb4010404584ae) (w 0x7960f285ac8043 0x10142d6423b890a 0x6de0db85ac8483 0x16b2090c1210b59))) (q (q (w 0xfdc2d6424587fe 0x6ee0dd85ac8493 0x16b20d9c1b30b59 0x1842d6405f80be) (w 0x15602a85ac80c3 0x16b2027c04f0b59 0x4ec2d64125824a 0x4f609e85ac8277)) (q (w 0x16b202cc0590b59 0x54c2d6415182a2 0x2ee05d85ac82a7 0x16b20afc15f0b59) (w 0x50c097415b82b6 0x7b60a181ec825f 0x7a20f3c14303cd 0x18413c41438286)))))))) (q (q (q (q (q (q (q (w 0x794120873683d3 0x3e411a87e68497 0x82c22c802481f3 0xf9c0a54025839e) (w 0x148c159807a8297 0x45404384ed09ce 0x49c057829b0ace 0xcec14f41278412)) (q (w 0x88c28e807b035e 0x23404380df09ce 0x3f4104821f0fbe 0x73e3aa818d0642) (w 0x1ea00bc6bf002d 0x1ee01080ed09ce 0x45c1f381d302dd 0x87e173860e82df))) (q (q (w 0x22c10380070335 0x6cc0b5400781e2 0xc0aa419b836e 0x184110827a82ab) (w 0x8d600085988447 0x1e540e8800d023d 0x14142878203037e 0xfac37486d0801b)) (q (w 0xbec1a68292849f 0xa32129c74f02ae 0xfac1574257801e 0x9a409e83dc84d7) (w 0x50e0a180c0827b 0x9a626c82410475 0x4c2137c2090295 0xdc0ad807502fe)))) (q (q (q (w 0xbac19881bb0062 0x5434140038006 0x4a43e380c8802b 0xde0db81288063) (w 0x184016830b02a9 0xcc06040758482 0x79401680c90062 0x1752018c24100c2)) (q (w 0x7e419a84ad0c02 0x302019c1a30606 0x5e40af81410142 0x175c019813102ce) (w 0x120c230846308e2 0x1840f2802d058e 0x1d401882410476 0x9608b80248063))) (q (q (w 0x1c32019c2030259 0x109c35440758482 0x46c1db40a18456 0xa740cc40c9881a) (w 0x106410984b1043a 0x10b409e411b8922 0x4ec3de41298442 0x5ec0cb412d8492)) (q (w 0x4f606b828c8263 0x35e06b85590e2d 0x12e02580550009 0x15608f85070ac5) (w 0x1a8a08fc0670519 0x15415b41418656 0x1be037828c80ab 0x56e01986dd03d5))))) (q (q (q (q (w 0x56424580550f29 0x6bc373815b011a 0x8f40c6800d0a3a 0x82407e81450ee2) (w 0x7440058158801b 0x96c0c9400b8066 0xda02ac3ad0042 0xac00240378242)) (q (w 0x9c34e808305fa 0x12a013c47b04ca 0x9a015c0c5013a 0x7dc14640278492) (w 0x12e0e484d10236 0x13e02780590009 0x57a041c4770dc5 0x27612481b30276))) (q (q (w 0x184c041819b0cc5 0x10b423b838307aa 0x20e26b82330492 0xc440c183f50261) (w 0x31617384d7085a 0x15da08dc20304cd 0x69409341218386 0x18c028811e824f)) (q (w 0x1dc40a2812680a3 0x1c40cf406381fa 0x47e23c81df0392 0x167a093c20f028d) (w 0x49a098c5b7044a 0xc942db40f781ee 0x94c31d86cc824f 0x4c6098858c828f)))) (q (q (q (w 0xc0c0e381ef0299 0xc541d882b9028e 0x199a0adc0110dde 0x10b43728053025a) (w 0x58c27f879a825b 0x47c09885be82bf 0x11e418a81470bfe 0x17640ad414785ea)) (q (w 0x51c08f82f508f2 0x434033411f814e 0x51e1248702821b 0x56e11080610ca1) (w 0x1e208fc38f023d 0x1fc081806700de 0x1b72033c1bb00ce 0x26a037c07d0f26))) (q (q (w 0x40c03340798a7e 0x10602085d080cf 0x934145825f04a1 0x1202cc15700b2) (w 0x8342df407d8e82 0x100c26681770b82 0x42a04dc6df0b7a 0x3ec06a410b8bea)) (q (w 0x180401184a481ab 0xfc2764023890e 0x144c3ce87cc81f7 0x55e01f84e709da) (w 0x82401f84ed01f1 0x42e314810a807f 0x1e3a0abc03b02ad 0xb9c31481050bea)))))) (q (q (q (q (q (w 0xa340fa849282c7 0x15c4230872902d6 0x12441b8819f030a 0x59e268841703be) (w 0x1632015c02b017d 0x26c2da40bf80da 0x5e600885c482ef 0xfa0bdc3210b6d)) (q (w 0x1bf431c403f8eb2 0x3f40bb876b066a 0x1cec2e0417f8b7a 0x5dc0bd85b702fe) (w 0x90431b417f8b7a 0xe0409e41838b7a 0x32e1a981050196 0xb9c30e80eb0fb9))) (q (q (w 0x824065859f0116 0x117423081830b7e 0x5fc2de824108fe 0xfe01f82188197) (w 0xc0c14282a90071 0xc2bd803f011e 0x13c0028651003a 0xcec00881a10e8a)) (q (w 0xd9c3b5822d066a 0x5ec2df82410b6e 0x5dc06584d909be 0x3f42db40038b7a) (w 0x16f406584df0006 0x16f406584d50b82 0xfe01685ba8007 0x5bc2dc40cb8b7a)))) (q (q (q (w 0x5dc07e83210022 0x16fa065c0030196 0x1ab42db40eb8322 0x2ac00181e70196) (w 0x100c38640cb8b7a 0x16f40f380cb0b82 0x452001c0ab0006 0x12e42aa40cb845e)) (q (w 0x4560088592820b 0x16f400181890b31 0x177c28f818a827b 0x52c05f416f805a) (w 0x41201fc209007e 0x16f4201802d0136 0x1632082c3e7022e 0x9b42cf414b8006))) (q (q (w 0x118403086050186 0x7942e084830b7e 0x52c125803104d2 0x26c2da85bd0482) (w 0x4f413781148063 0x16f401685950062 0xb54038402d8006 0x13641f381050582)) (q (w 0x16f40c584610d6e 0x2fc2df80e90896 0xc016803102de 0xc2de803f0b7a) (w 0xe2de86fb0062 0xa61e68029079d 0x1592016c0010bcd 0x1e6c159829901b6))))) (q (q (q (q (w 0xfe08f85c08063 0x47c2e340718b6a 0x47c2e5409b8bc2 0xbcc1d940bf8bce) (w 0x84420687908187 0x41605485b681d3 0x4562e1811f0bad 0x46c19b80c302bd)) (q (w 0x30e0df87950f36 0x67209ec21b0b7d 0x169a0a5c21102ea 0x742020c5df0082) (w 0x2e20afc1bf0402 0xee200fc0b3003e 0x47c2e2416f88ae 0x17c03341758bb6))) (q (q (w 0x176439786b880bf 0x17641af81cc80cf 0x5de07e85bb0b6a 0x16d403380a70ba9) (w 0x10600381770082 0xc94033c0a70b6d 0x10602085b50006 0x33e38f8439019d)) (q (w 0x1040bbc30b0279 0x1b3c02a40418006 0x1acc2cf4055875a 0x5fe0018325000e) (w 0x5fc0c1c13d0005 0x61600882a682ff 0x109c099822b00ed 0x1e4058407787d2)))) (q (q (q (w 0x1e7400b84ef02ae 0x8f422984570382 0x59439e815f0ae6 0x1e6045820701e2) (w 0xa40c9842504b5 0x143c28485170a6a 0x2c60bf80668053 0x3641b785330ab5)) (q (w 0x113c24683cd0562 0x109c11584bf0986 0xa63d8802881b3 0xa2099c245027d) (w 0x6c2014c3ad029e 0x1424298803903c2 0xa406f86a70c76 0x1400e81330b8a))) (q (q (w 0x16843f5805b009e 0x7600182a500f2 0x2e400f809501f5 0x7200fc3230166) (w 0x36200ec0030002 0x2c4001801d0002 0x58200ec04102fe 0x740bf83c5014e)) (q (w 0xf940c280410006 0x760208003003a 0xa600180670309 0xa5c105874b049d) (w 0x149c09a81d30ce6 0xfa403b8029022e 0x1040bf801d0006 0xa608f81fa803b))))))) (q (q (q (q (q (q (w 0x69c2e684d30a99 0xc01482a50002 0x762df817f003a 0xa600183250152) (w 0x1062d5811f0b41 0x160203bc02900e1 0x73c02f809701aa 0x169c2f0800f001a)) (q (w 0x5141048771044a 0x1e6001832501fa 0x25600e83950261 0x18ec058c0cf04ad) (w 0x1e412485c1012a 0xa403b8755044e 0x9143964029803a 0xc19280a880ef))) (q (q (w 0xeb436780c280f3 0x102403b817507ca 0x1e6c043833b021e 0xc94019811b0f2a) (w 0xf9402a40778006 0x143c29a8509001a 0x63403c80770a2e 0x3f43aa8771028a)) (q (w 0xc94014801d0412 0xcec04940558006 0xd9401e839a80ef 0x11543e280b6807b) (w 0x1e0404787a50f32 0x23419d833700ee 0xc192803d010e 0xf41f2800c807b)))) (q (q (q (w 0x46c001832501fa 0x5140c681590066 0x82407e87550ee2 0x74014805500f2) (w 0xc3404b825c801b 0xa0c1b582ef00e6 0x36c3d4879c8053 0x1d0c0b185a5031e)) (q (w 0x1e4414c8335090e 0xc19182090c02 0x155c01483408067 0x53c0a585190a6e) (w 0x1e4414c822f0066 0xc19182090c02 0xc19181048053 0xcc00380288067))) (q (q (w 0x169a014c0030646 0xce0b185ab0106 0xca01ec2270189 0xce0018323000e) (w 0x16da02ac05f03ad 0x7400680290066 0xf940b781408053 0x58c2d28023075a)) (q (w 0x8243a183090486 0x180402283350006 0x22c00183230412 0xdac009855c8067) (w 0x47428180030646 0x53c0a581d50dba 0x1e4414c80450142 0xc19182090c02))))) (q (q (q (q (w 0x3e402f857c8027 0x168c01180db064e 0xa64009808b0066 0x8243008791008a) (w 0x962009c0030646 0x1bcc1c1828d068a 0x88400881630b56 0xc8c24f80070c52)) (q (w 0xa640b840338006 0x6fc3cd808f0282 0x75c0a4807b0042 0x234043800f00be) (w 0x32400385a30412 0xc8c00885cf075a 0xcc1e285d702c2 0x7400680290026))) (q (q (w 0x3c02a40458006 0x324022800b047a 0x168c0b085cf075a 0xcc2eb80070022) (w 0xc8c01483c50026 0x74104800d0006 0x1e00685b70546 0x4412c86f303b9)) (q (w 0x361c1800b8442 0x29c001826b02f1 0x412009c01d000e 0x740098003024e) (w 0xce13580028053 0x2d40a582090195 0x8a022c0030646 0x2b422c80730f4e)))) (q (q (q (w 0xa6406d818100de 0x1804384822f0062 0xc19184870412 0xa402280790116) (w 0x7ca011c007003a 0x3f43aa8771028a 0x5d408b87950412 0x7400981150022)) (q (w 0x15fa009c023000e 0x39c0e185a50086 0xcc00885db09ae 0x92014c0030646) (w 0x9604081110532 0x4c00380290039 0xfac01240238046 0x173a012c2090006))) (q (q (w 0x824001832300c6 0x1c00e80250022 0x8c00180130646 0x1d040d540078b1a) (w 0x1fa412686cd071a 0xbd430d83050696 0x924030821e8027 0x16dc2dd85b5000e)) (q (w 0x984017828c803b 0x18417386a502b6 0xa1a011c5b7000e 0x11f408480258c06) (w 0x8840aa80070006 0x742db830b0046 0x57200ec00700c2 0x99405281e9049a)))))) (q (q (q (q (q (w 0x8e00385b50492 0x17c11e80ff0af5 0x924058800f044e 0x82407b859f02b6) (w 0xc7c18585c1027a 0xc01183c5003a 0x4040124029800e 0xcd42cf81a1004b)) (q (w 0x4f4104860104da 0x11f4011830b0052 0xc1e2801d000e 0x11f40128006803b) (w 0x3dc2cf80238006 0x2a012c003063e 0x55401285b70ab2 0x742e0822102b6))) (q (q (w 0x1c03080030002 0x2e2da8003027a 0x123c07480ef0c01 0x1d9c2dd806d0412) (w 0x7600e800706ce 0xcd4084802f0379 0x824300815b05ce 0x1c005801d0b6e)) (q (w 0xfc005c5b50306 0x16fc35b8012803b 0x167c02c8022804b 0x94005801d04da) (w 0x2c033800b05ea 0x11f414380068017 0x50a00ec1010006 0x1c005800308fa)))) (q (q (q (w 0x72011c0070146 0x15ea00ec007013e 0x167c00582070226 0x134002805d003a) (w 0x16dc003802300ae 0x1cbc009401d814e 0xc00e813c8027 0x1c135806c803b)) (q (w 0xe00e80030016 0x43403f40078586 0x1c002804700ca 0x4040dc80510c06) (w 0x1da003c003001e 0x71c0b6400b83b6 0x1aac3ad401d8006 0x127c03883030047))) (q (q (w 0x31c03e8632804b 0xa600182f50606 0xbe001810300c9 0x762018c00302d9) (w 0xc0e340338006 0x10e00181c4807f 0x812022c0030ca9 0xc10b40478006)) (q (w 0x1460018214809b 0x7f202ac0030941 0xc11f40578006 0x66001801880b3) (w 0x6e2031c003048d 0xc0f140658006 0x1b6001827480cf 0x72a037c00307ad))))) (q (q (q (q (w 0xc08c40738006 0x1ee00180ba80f3 0x49203ec0030c69 0xc01b407f8006) (w 0xe001804a806f 0xafa021c04302d5 0x1bbc014404b8212 0xa400a80bc8103)) (q (w 0x4c2df80250202 0x5617a858d0146 0x194c13e824d0c05 0x9602e83f505d6) (w 0x1a403f824d0035 0xdc08081070c06 0x8840ad82bf0182 0x542da402980c2))) (q (q (w 0x167c07b85be802b 0x1a609380810026 0x4c2d4865b0bc5 0x16d400a80690102) (w 0x1ec32e40158b6e 0xc0a034c0150482 0x120c230806d0542 0x1a42da408180f6)) (q (w 0x4402b804480d3 0x16dc00a80690122 0x98c00240158b6a 0xc0c3a28039008b) (w 0xe60ad81a10446 0x162034c2770519 0x92404e80370086 0x16f2021c061006f)))) (q (q (q (w 0x21e00a805982ee 0x6d2045c0110b71 0xa3c3ce80ef0a86 0x1bc4114842502e6) (w 0xd9c1f283ad0bd2 0x22c046c31f090e 0x1f402185ba811f 0xc7c1b386eb0b3e)) (q (w 0x21c2de808f0b1a 0xcdc3634043802a 0xda43b78611019a 0x5ec1b380fd051e) (w 0x21c0218487002a 0x1ec07540438b7a 0x904040408f8086 0x4ba021c08f0086))) (q (q (w 0xc7c2de40818836 0x48c337408f802a 0x2343d481690c76 0x4424383670b72) (w 0x16f400a83670462 0x4ba043c087011e 0x204019404d809a 0x1fa416a80790966)) (q (w 0x118c00886050606 0x13640c5845d08c2 0x21c02184030b7e 0x1bc036848280f3) (w 0x5f4302812e80db 0x120c033806d08c2 0x100c033c01100de 0x100c033858c80db)))))))))) (q (q (w 0x8f2021c0870086 0xe62005c3990016 0x2c114851900ee 0x5a43d4828d0552) (w 0x121c11885b90c76 0x441b380fd032a 0x1e4021801502f6 0x5611a85968017)) (w 0x16da021c13d0b79 0x19e053800b8016 0x16d2014c07d0051 0x6780ce)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16979533911),(1,1148557009711120599),(3,140198269886609),(4,2576165627449619576438385516003332),(5,1835135),(6,140204645818408),(7,17114554525),(8,229),(9,2072791),(10,1116976278793805848),(11,38387896039554180803002384),(12,108314513309830),(14,12349374611),(15,122408203739877803095654417),(16,36573806527533659726225415),(17,1135028612602257533),(18,15503401105),(19,1148544913673740328),(20,1253416),(21,101165808427048),(22,1143983582907146327),(23,1148532264726044808),(24,12349489316),(25,12617924772),(26,17114521757),(27,1040432679529545768),(28,120960238952488),(30,140203236532287),(31,1466515),(32,85770363387932),(33,16644751484),(34,113812809334916),(35,12685000861),(36,9799082121),(37,15101001881),(38,8412544057810600624169),(39,9799016488),(40,17114833069),(41,1148548762098712766),(42,126113435359428612),(43,1026874047126118425),(44,16644014167),(45,15100780677),(47,119857304707112),(48,10268778536),(49,10335994003),(50,140199612096657),(51,1040470),(52,633901471001066613163358257351),(53,140752589545625),(54,16711360553),(56,1032278),(57,12550701213),(58,140204444155944),(61,16711622696),(62,12416393256),(63,11074052136),(65,140203236532264),(66,132045344773408837772359256465798812901401),(68,1823973793681547270),(69,100),(76,932341890627543176),(77,126452293746774),(83,1843415),(87,3247018792682598375431),(95,138546921832534),(103,1148545463832142014),(107,140754602959008),(114,17114833127),(118,468430992873742368),(122,68722228437009),(123,68725987016733),(133,123709823778961),(137,53330340814865),(138,123153758814294),(143,2089175),(144,9445881507349528772624),(147,123153423212569),(148,140203235794984),(149,140202833731774),(150,77078097838970447452274728),(156,1843419),(157,127005338427432),(163,9408902454111483854888),(166,1135030266031128732),(168,101716034101288),(169,91820295004200),(170,1044961571749560453),(172,567488191557648428),(177,1843357),(179,140204712902876),(180,1794205),(187,8322490455),(195,138554371768461),(205,12483698728),(212,68722496970784),(238,15101305038),(239,17114833101),(246,136351858229289),(248,68723637723161),(272,1908776),(273,114362498097192),(283,8781663611061588770958),(284,3246811622151735681029),(292,15638257704),(298,17114603673),(300,140202833854684),(320,8781695128562264572077),(322,224306412503116),(324,4612122915975123410969),(328,4464503896599156670472),(381,140202431144134),(464,9482639885311252045960),(465,140754602811564),(490,1148553160883421371),(496,563007134804615245),(533,906210194384828244073138995238),(541,15503843494),(625,4612122919274195165209),(628,3579064689608527888401),(646,3350823),(668,222657145061452),(760,1153061708313116883),(769,10268893316),(770,1720453),(782,15101214925),(786,2072801),(788,1843405),(796,17181909238),(797,1679517),(804,14094549149),(809,10268885137),(820,14765260953),(828,1148553160883396798),(834,68722698199065),(838,1786065),(851,16980386002),(853,16912711741),(862,7674638256169058181253),(871,31435871780665638412476448),(883,4612122915974922108945),(886,68723637747741),(893,2089209),(906,4612122917624928198688),(910,135255434215631),(922,53330475032593),(941,121504558719036),(944,3579064689608527872017),(948,15101214877),(953,544996034964398118),(974,222109872152620),(980,68727664844845),(985,468400752277233669),(988,17114587340),(1006,1153045214430625996),(1012,16980353230)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2727481,get4 s2727481 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2727481 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x1632037c1630015 0x12c005407780fa 0xa4203bc58d00ee 0x7c04480970076) (w 0x1a14114879d002e 0x1ea42cf81f101e2 0x1bc0458067090e 0x16f403b806702ee)) (q (w 0x7e0bb8066802f 0x127c0b180230cd1 0x7c0f6800b0212 0x12c2c64023802e) (w 0x22011c00b0046 0xc8c057820f0472 0x1bc2cf400981e2 0x7c01180670012))) (q (q (w 0x1340184009802e 0x1d6c085401f8022 0x178c10780f50b06 0xb9c0b185a90c4a) (w 0x26004800b002e 0x16fc355875b0fb9 0x11843b4861d0d4e 0x2426f82e70c72)) (q (w 0x1a411140098016 0x1841d080388017 0x4e4314800b05ce 0x2e008822105ce) (w 0x1dca00bc07d0055 0x59a011c0090856 0xe8c3f4828d0712 0xae0ef84d100a2)))) (q (q (q (w 0x2fc00480130b9a 0x1c2009c0590012 0x98c00c40318012 0xe4111827d01a6) (w 0x1840b4828d05aa 0x88403e863b002e 0xc7c07b40178b1a 0x6400585b68033)) (q (w 0x163403e80170b3e 0x2e0188013093e 0x14342b681370045 0x1b9c38a82850a72) (w 0x3f4191805f0af6 0x3b401083ad0d9e 0xc8c07b859f01fa 0x3dc2cf800f07ca))) (q (q (w 0x5e00485c10646 0x170400b800d0b6d 0x22c009849f0016 0x165a006c0090062) (w 0x342de40138052 0x5e00485c0801b 0xca010c43b0c91 0x840a8813b008e)) (q (w 0x51a011c03f05f2 0x1cc00d819b030e 0x1403f824d0d1a 0x440948023009e) (w 0x740a98020800b 0x1401b804f05f2 0x104002c00f01ca 0xac05f400f8012))))) (q (q (q (q (w 0x26c192800f01ee 0x452007c009001a 0x5c005800f0106 0x3e004800d0136) (w 0x3dc11e803d0b6d 0x142cf86ab01e2 0xc8c00685bb0086 0x5c0078001023e)) (q (w 0xd42e440018016 0x2e00480010bca 0xc13282fb0299 0xbd42f28477085a) (w 0x1724013800b0012 0x3400085dd0bca 0x400940038012 0xa340cd82808017))) (q (q (w 0x33c1ea812d0d1a 0xe64113835f0cf2 0x142d4833f0dda 0x178c19080fd08ee) (w 0x2c124842d0056 0x179400685dd0006 0x1772001c0090002 0x174c2f2800d0106)) (q (w 0x600480010006 0x403d8075002d 0x5c01585be8003 0x12401f801e8007) (w 0xbac081802f0d7a 0x11dc38e400580ca 0x1ee407680530b76 0x6a40ff822702b2)))) (q (q (q (w 0xfac07f81130e6a 0x400484330b72 0x1c2bd400b8022 0x5a431d828d0016) (w 0x1c42c680190b3e 0x5c00185b70b7a 0xe00b86fb0012 0x180c04c844102a9)) (q (w 0x194c035805d004a 0x16ac07a81090b0e 0x17342f2802d02c6 0x4e4053806d051a) (w 0x24001859b0c52 0x95400140078002 0x11b400f4009800e 0x43b4805b03da))) (q (q (w 0x407a81208017 0x5426b800b0b12 0x2437d80a70b1e 0x152001c003000e) (w 0x1d8427481ad0f66 0x142bd40078002 0x7b407e80af000e 0x2ac06885b907d6)) (q (w 0x4093805708fa 0xd8404240058022 0xa2427183e1055a 0x10c2cf83eb01e6) (w 0x11f402b80050b72 0x5c08f8003024e 0x62db80110002 0x400b86fb0b79)))))) (q (w 0x18c30280448003 0x38c06e85f1046e 0x774095843301c2 0x135c06b838304b2) (w 0x1002e 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h28 h32 h36 h42 h56 h58 h59 h64 h74 h79 h91 h96 h100 h106 h108 h120 h122 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2727481 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1506,(R u100 Z2689 100),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u65 Z449 65),(R u37 Z1875 37),(R Z3100 u122 122),(R u65 Z449 65)⟩,⟨(R u79 Z804 79),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3427,(R u79 Z804 79)⟩,⟨(R u85 Z1109 85),(R u79 Z2417 79),Z3911,(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1545,(R Z2804 u117 117),(R u1 Z91 1)⟩,⟨(R u79 Z543 79),(R u101 Z1936 101),Z3166,(R u79 Z543 79)⟩,⟨Z920,Z2230,Z3560,Z920⟩,⟨(R u85 Z1171 85),Z2477,Z3951,(R u85 Z1171 85)⟩⟩,⟨⟨Z155,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u120 Z2903 120),Z155⟩,⟨(R (R Z615 u74 74) u108 108),(R u101 Z1987 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R Z615 u74 74) u108 108)⟩,⟨(R (R Z988 u81 81) u91 91),(R Z2351 u42 42),Z3668,(R (R Z988 u81 81) u91 91)⟩,⟨(R u57 Z1245 57),(R Z2591 u122 122),(R (R Z4064 u27 27) u91 91),(R u57 Z1245 57)⟩⟩,⟨⟨(R u100 Z187 100),(R u100 Z1797 100),(R u121 Z2937 121),(R u100 Z187 100)⟩,⟨(R u79 Z756 79),(R u100 Z2050 100),Z3317,(R u79 Z756 79)⟩,⟨Z1041,Z2383,Z3811,Z1041⟩,⟨Z1435,Z2645,Z4153,Z1435⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 Z1513 32),Z2753,(R u1 Z38 1)⟩,⟨Z470,(R u101 Z1891 101),(R u57 Z3111 57),Z470⟩,⟨(R u79 Z810 79),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3500,(R u79 Z810 79)⟩,⟨Z1129,(R u79 Z2424 79),Z3918,Z1129⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1557 32),(R (R Z2829 u53 53) u56 56),(R u1 Z104 1)⟩,⟨(R u79 Z556 79),Z1958,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u79 Z556 79)⟩,⟨Z927,(R u37 Z2278 37),Z3613,Z927⟩,⟨(R u32 Z1193 32),(R Z2486 u108 108),Z3958,(R u32 Z1193 32)⟩⟩,⟨⟨(R u100 Z174 100),(R u100 Z1750 100),(R u120 Z2909 120),(R u100 Z174 100)⟩,⟨(R u79 Z647 79),Z2009,Z3260,(R u79 Z647 79)⟩,⟨(R (R Z1011 u28 28) u148 148),Z2359,Z3691,(R (R Z1011 u28 28) u148 148)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2606,Z4130,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R Z297 u69 69),(R u100 Z1801 100),(R u121 Z2941 121),(R Z297 u69 69)⟩,⟨(R u79 Z775 79),(R u100 Z2055 100),Z3322,(R u79 Z775 79)⟩,⟨(R u85 Z1066 85),Z2390,Z3820,(R u85 Z1066 85)⟩,⟨(R (R Z1442 u91 91) u96 96),Z2656,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1518,(R (R Z2777 u53 53) u56 56),(R u65 Z62 65)⟩,⟨(R Z484 u42 42),(R u37 Z1907 37),(R u121 Z3132 121),(R Z484 u42 42)⟩,⟨Z894,(R (R Z2194 u59 59) u171 171),Z3519,Z894⟩,⟨(R u21 Z1140 21),(R u79 Z2428 79),Z3931,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u79 Z1599 79),(R u120 Z2839 120),(R u65 Z127 65)⟩,⟨(R (R Z586 u28 28) u140 140),(R u37 Z1969 37),(R Z3205 u122 122),(R (R Z586 u28 28) u140 140)⟩,⟨(R Z934 u81 81),(R u101 Z2317 101),Z3644,(R Z934 u81 81)⟩,⟨Z1214,(R (R (R Z2537 u81 81) u97 97) u117 117),Z4043,Z1214⟩⟩,⟨⟨Z178,(R u106 Z1755 106),(R u57 Z2924 57),Z178⟩,⟨Z671,(R (R Z2034 u36 36) u56 56),(R u120 Z3292 120),Z671⟩,⟨Z1017,(R u106 Z2367 106),Z3742,Z1017⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2618 u59 59) u179 179),Z4134,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z346 79),(R u100 Z1851 100),(R u121 Z3026 121),(R u79 Z346 79)⟩,⟨(R u32 Z789 32),(R u57 Z2080 57),Z3327,(R u32 Z789 32)⟩,⟨(R u21 Z1080 21),(R Z2408 u15 15),Z3854,(R u21 Z1080 21)⟩,⟨(R u21 Z1458 21),(R u100 Z2676 100),(R u21 Z1458 21),(R u21 Z1458 21)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1533,(R u120 Z2793 120),(R u65 Z71 65)⟩,⟨(R (R Z533 u15 15) u27 27),(R u37 Z1913 37),(R u121 Z3144 121),(R (R Z533 u15 15) u27 27)⟩,⟨Z899,(R Z2219 u108 108),Z3525,Z899⟩,⟨(R u85 Z1157 85),(R (R Z2458 u64 64) u176 176),Z3938,(R u85 Z1157 85)⟩⟩,⟨⟨Z141,(R u32 Z1620 32),Z2849,Z141⟩,⟨(R (R Z591 u28 28) u140 140),(R u37 Z1974 37),(R Z3210 u122 122),(R (R Z591 u28 28) u140 140)⟩,⟨(R (R Z962 u17 17) u27 27),Z2333,Z3661,(R (R Z962 u17 17) u27 27)⟩,⟨(R u120 Z1224 120),(R (R Z2565 u58 58) u178 178),(R (R Z4057 u27 27) u91 91),(R u120 Z1224 120)⟩⟩,⟨⟨(R u100 Z183 100),Z1785,(R u57 Z2928 57),(R u100 Z183 100)⟩,⟨(R Z723 u74 74),(R u120 Z2045 120),(R u120 Z3301 120),(R Z723 u74 74)⟩,⟨Z1037,(R u106 Z2373 106),Z3750,Z1037⟩,⟨(R (R Z1338 u74 74) u122 122),Z2641,Z4141,(R (R Z1338 u74 74) u122 122)⟩⟩,⟨⟨Z404,(R (R u100 Z1868 100) u108 108),(R u121 Z3037 121),Z404⟩,⟨(R u32 Z794 32),(R u121 (R u106 Z2100 106) 121),Z3412,(R u32 Z794 32)⟩,⟨(R u85 Z1103 85),Z2413,Z3896,(R u85 Z1103 85)⟩,⟨Z1500,(R u100 Z2681 100),Z1500,Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1507,(R u120 (R u100 Z2690 100) 120),(R u65 Z19 65)⟩,⟨(R Z455 u74 74),(R u37 Z1879 37),(R (R Z3102 u108 108) u122 122),(R Z455 u74 74)⟩,⟨(R u79 Z805 79),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3428,(R u79 Z805 79)⟩,⟨(R u85 Z1110 85),(R u79 Z2418 79),Z3915,(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1546,Z2806,(R u1 Z92 1)⟩,⟨(R u79 Z545 79),(R u101 Z1939 101),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u79 Z545 79)⟩,⟨Z922,Z2233,Z3598,Z922⟩,⟨Z1182,(R Z2482 u108 108),Z3952,Z1182⟩⟩,⟨⟨Z158,Z1712,(R u120 Z2906 120),Z158⟩,⟨(R Z616 u108 108),(R u101 Z1995 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z616 u108 108)⟩,⟨Z989,(R Z2354 u42 42),Z3670,Z989⟩,⟨(R (R Z1256 u17 17) u27 27),(R Z2593 u122 122),Z4124,(R (R Z1256 u17 17) u27 27)⟩⟩,⟨⟨Z284,(R u100 Z1798 100),(R u121 Z2938 121),Z284⟩,⟨(R u79 Z758 79),(R u120 Z2051 120),Z3318,(R u79 Z758 79)⟩,⟨(R u21 Z1046 21),Z2385,Z3813,(R u21 Z1046 21)⟩,⟨Z1436,Z2647,Z4165,Z1436⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1514 32),Z2770,(R u1 Z39 1)⟩,⟨Z471,(R u101 Z1895 101),(R u57 Z3112 57),Z471⟩,⟨(R u79 Z812 79),Z2170,Z3501,(R u79 Z812 79)⟩,⟨(R u21 Z1130 21),Z2425,Z3923,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1562 32),(R (R Z2830 u53 53) u56 56),(R u65 Z116 65)⟩,⟨Z565,(R u37 Z1959 37),Z3199,Z565⟩,⟨Z929,(R u37 Z2281 37),Z3633,Z929⟩,⟨(R u32 Z1196 32),(R Z2487 u108 108),Z3960,(R u32 Z1196 32)⟩⟩,⟨⟨Z175,(R u106 (R u100 Z1752 100) 106),(R u120 Z2910 120),Z175⟩,⟨(R u79 Z648 79),Z2011,Z3261,(R u79 Z648 79)⟩,⟨(R (R Z1013 u28 28) u148 148),(R u106 Z2361 106),Z3692,(R (R Z1013 u28 28) u148 148)⟩,⟨Z1288,Z2613,Z4131,Z1288⟩⟩,⟨⟨(R Z298 u69 69),(R Z1817 u97 97),(R u121 Z2942 121),(R Z298 u69 69)⟩,⟨(R u79 Z776 79),(R u120 (R u100 Z2056 100) 120),Z3323,(R u79 Z776 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2394,Z3823,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R Z1443 u91 91) u96 96),Z2662,(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1519,(R u120 Z2790 120),(R u65 Z64 65)⟩,⟨Z512,(R u37 Z1908 37),(R u121 Z3137 121),Z512⟩,⟨Z896,(R (R Z2195 u59 59) u171 171),Z3521,Z896⟩,⟨(R u21 Z1142 21),Z2429,Z3932,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1608 32),(R u120 Z2840 120),(R u65 Z128 65)⟩,⟨(R (R Z588 u28 28) u140 140),(R u37 Z1970 37),(R Z3206 u122 122),(R (R Z588 u28 28) u140 140)⟩,⟨Z943,Z2325,Z3645,Z943⟩,⟨(R u120 Z1215 120),Z2548,Z4049,(R u120 Z1215 120)⟩⟩,⟨⟨(R u100 Z180 100),(R u106 Z1758 106),(R u57 Z2925 57),(R u100 Z180 100)⟩,⟨Z713,(R u100 Z2042 100),Z3293,Z713⟩,⟨Z1018,(R u106 Z2368 106),Z3746,Z1018⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2630,Z4138,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z400,(R (R u100 Z1865 100) u108 108),(R u121 Z3027 121),Z400⟩,⟨Z790,(R (R Z2086 u33 33) u42 42),Z3328,Z790⟩,⟨(R u21 Z1081 21),Z2409,Z3866,(R u21 Z1081 21)⟩,⟨(R u85 Z1475 85),(R u120 Z2678 120),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z1536,(R u120 Z2794 120),(R Z87 u74 74)⟩,⟨(R (R Z538 u15 15) u27 27),(R u101 Z1932 101),(R u121 Z3150 121),(R (R Z538 u15 15) u27 27)⟩,⟨Z901,(R Z2220 u108 108),Z3545,Z901⟩,⟨(R u85 Z1167 85),(R (R Z2460 u64 64) u176 176),Z3939,(R u85 Z1167 85)⟩⟩,⟨⟨Z146,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2850,Z146⟩,⟨Z599,(R Z1983 u167 167),Z3211,Z599⟩,⟨Z969,Z2343,Z3663,Z969⟩,⟨(R u120 Z1227 120),(R (R Z2567 u58 58) u178 178),(R (R Z4058 u27 27) u91 91),(R u120 Z1227 120)⟩⟩,⟨⟨Z184,(R (R Z1787 u33 33) u36 36),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z184⟩,⟨(R u79 Z752 79),(R u120 Z2047 120),Z3302,(R u79 Z752 79)⟩,⟨Z1038,(R u106 Z2374 106),Z3753,Z1038⟩,⟨(R (R Z1339 u74 74) u122 122),Z2642,Z4147,(R (R Z1339 u74 74) u122 122)⟩⟩,⟨⟨Z405,(R (R u100 Z1869 100) u108 108),(R u121 Z3039 121),Z405⟩,⟨Z795,(R u121 Z2102 121),Z3417,Z795⟩,⟨(R u85 Z1106 85),Z2414,(R (R Z3902 u27 27) u91 91),(R u85 Z1106 85)⟩,⟨(R u32 Z1501 32),Z2682,(R u32 Z1501 32),(R u32 Z1501 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u32 Z1511 32),(R u120 Z2691 120),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z460,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R Z3104 u108 108) u122 122),Z460⟩,⟨(R u79 Z807 79),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3489,(R u79 Z807 79)⟩,⟨(R u85 Z1111 85),Z2420,Z3916,(R u85 Z1111 85)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1550 u96 96),Z2823,(R u1 Z102 1)⟩,⟨Z547,(R u101 Z1941 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z547⟩,⟨Z923,Z2242,Z3602,Z923⟩,⟨(R u32 Z1187 32),(R Z2483 u108 108),Z3953,(R u32 Z1187 32)⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R Z1734 u33 33) u36 36) u42 42),(R u120 Z2907 120),(R Z164 u36 36)⟩,⟨(R (R Z617 u74 74) u108 108),(R u101 Z1996 101),Z3258,(R (R Z617 u74 74) u108 108)⟩,⟨Z990,(R u106 Z2356 106),Z3689,Z990⟩,⟨(R u121 Z1268 121),Z2594,Z4125,(R u121 Z1268 121)⟩⟩,⟨⟨Z287,(R u100 Z1799 100),(R u121 Z2939 121),Z287⟩,⟨(R u79 Z761 79),(R u120 Z2053 120),Z3319,(R u79 Z761 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2387,Z3816,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1440,Z2649,Z4166,Z1440⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u32 Z1515 32),Z2771,(R u1 Z43 1)⟩,⟨Z473,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z3117 57),Z473⟩,⟨Z814,(R (R Z2191 u59 59) u171 171),Z3506,Z814⟩,⟨(R u21 Z1131 21),(R u79 Z2426 79),(R (R Z3924 u27 27) u91 91),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1579 u15 15) u27 27),(R u120 Z2837 120),(R u65 Z117 65)⟩,⟨Z566,(R u37 Z1960 37),Z3200,Z566⟩,⟨(R Z930 u81 81),(R u37 Z2284 37),Z3635,(R Z930 u81 81)⟩,⟨(R u32 Z1199 32),(R u57 Z2490 57),(R (R Z4018 u27 27) u91 91),(R u32 Z1199 32)⟩⟩,⟨⟨(R u100 Z176 100),(R u106 (R u100 Z1753 100) 106),(R u120 Z2911 120),(R u100 Z176 100)⟩,⟨Z651,Z2020,Z3262,Z651⟩,⟨(R (R Z1014 u28 28) u148 148),(R u106 Z2362 106),Z3694,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1296,(R (R Z2615 u59 59) u179 179),Z4132,Z1296⟩⟩,⟨⟨(R u79 Z334 79),(R u100 Z1845 100),(R u121 Z2944 121),(R u79 Z334 79)⟩,⟨Z777,Z2064,Z3325,Z777⟩,⟨(R u21 Z1077 21),Z2399,Z3824,(R u21 Z1077 21)⟩,⟨(R (R Z1445 u91 91) u96 96),(R u120 Z2674 120),(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1525,(R u120 Z2791 120),(R u65 Z65 65)⟩,⟨Z516,(R u37 Z1910 37),(R u121 Z3138 121),Z516⟩,⟨Z897,(R Z2217 u108 108),Z3522,Z897⟩,⟨(R u21 Z1144 21),Z2435,Z3933,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1609 32),(R u120 Z2841 120),(R u65 Z129 65)⟩,⟨(R (R Z589 u28 28) u140 140),(R u37 Z1971 37),(R Z3207 u122 122),(R (R Z589 u28 28) u140 140)⟩,⟨Z946,Z2329,Z3649,Z946⟩,⟨(R u120 Z1218 120),(R (R Z2562 u58 58) u178 178),(R (R Z4055 u27 27) u91 91),(R u120 Z1218 120)⟩⟩,⟨⟨Z181,Z1765,(R u57 Z2926 57),Z181⟩,⟨(R Z719 u74 74),(R u120 (R u100 Z2043 100) 120),(R u120 Z3295 120),(R Z719 u74 74)⟩,⟨Z1020,Z2371,Z3747,Z1020⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2636,Z4139,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z402,(R (R u100 Z1866 100) u108 108),(R u121 Z3028 121),Z402⟩,⟨(R u32 Z791 32),(R u121 (R u106 Z2093 106) 121),Z3351,(R u32 Z791 32)⟩,⟨(R u21 Z1083 21),Z2411,Z3868,(R u21 Z1083 21)⟩,⟨(R u85 Z1481 85),(R u120 (R u100 Z2679 100) 120),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨Z88,Z1543,(R u120 Z2795 120),Z88⟩,⟨(R u79 Z539 79),(R u101 Z1933 101),(R Z3155 u117 117),(R u79 Z539 79)⟩,⟨Z903,(R Z2221 u108 108),Z3546,Z903⟩,⟨(R u85 Z1168 85),(R (R Z2461 u64 64) u176 176),Z3944,(R u85 Z1168 85)⟩⟩,⟨⟨Z149,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u120 Z2887 120),Z149⟩,⟨(R (R Z613 u74 74) u108 108),(R u101 Z1985 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R Z613 u74 74) u108 108)⟩,⟨Z972,Z2344,Z3665,Z972⟩,⟨Z1235,(R Z2588 u122 122),(R (R Z4062 u27 27) u91 91),Z1235⟩⟩,⟨⟨(R u100 Z185 100),(R (R Z1788 u33 33) u36 36),(R u121 Z2935 121),(R u100 Z185 100)⟩,⟨(R u79 Z753 79),(R u100 Z2048 100),(R u120 Z3304 120),(R u79 Z753 79)⟩,⟨Z1039,Z2379,Z3756,Z1039⟩,⟨(R (R Z1340 u74 74) u122 122),Z2643,Z4151,(R (R Z1340 u74 74) u122 122)⟩⟩,⟨⟨(R u1 Z408 1),(R (R u100 Z1870 100) u108 108),Z3052,(R u1 Z408 1)⟩,⟨(R u32 Z796 32),(R u121 Z2106 121),Z3424,(R u32 Z796 32)⟩,⟨(R u85 Z1107 85),(R u79 Z2415 79),Z3909,(R u85 Z1107 85)⟩,⟨(R u32 Z1503 32),(R u120 (R u100 Z2685 100) 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u32 Z1512 32),(R u120 (R u100 Z2692 100) 120),(R u1 Z37 1)⟩,⟨Z462,(R u101 Z1889 101),(R u57 Z3106 57),Z462⟩,⟨(R u79 Z808 79),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3491,(R u79 Z808 79)⟩,⟨(R u85 Z1112 85),(R u79 Z2421 79),Z3917,(R u85 Z1112 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1553,Z2824,(R u1 Z103 1)⟩,⟨(R u79 Z551 79),Z1957,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u79 Z551 79)⟩,⟨Z924,Z2276,Z3610,Z924⟩,⟨(R u32 Z1190 32),(R Z2484 u108 108),Z3954,(R u32 Z1190 32)⟩⟩,⟨⟨Z172,(R u106 (R u100 Z1749 100) 106),(R u120 Z2908 120),Z172⟩,⟨(R u79 Z645 79),(R u101 Z1997 101),Z3259,(R u79 Z645 79)⟩,⟨Z1001,Z2358,Z3690,Z1001⟩,⟨(R u121 Z1271 121),Z2600,Z4126,(R u121 Z1271 121)⟩⟩,⟨⟨Z288,(R u100 Z1800 100),(R u121 Z2940 121),Z288⟩,⟨(R u79 Z773 79),(R u120 (R u100 Z2054 100) 120),Z3321,(R u79 Z773 79)⟩,⟨(R u85 Z1060 85),Z2388,Z3817,(R u85 Z1060 85)⟩,⟨(R (R Z1441 u91 91) u96 96),Z2651,Z4167,(R (R Z1441 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u32 Z1516 32),(R (R Z2776 u53 53) u56 56),(R u1 Z44 1)⟩,⟨(R Z481 u42 42),(R u37 Z1906 37),(R u57 Z3118 57),(R Z481 u42 42)⟩,⟨Z883,(R (R Z2193 u59 59) u171 171),Z3517,Z883⟩,⟨(R u21 Z1133 21),(R u79 Z2427 79),Z3930,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u79 Z1595 79),(R u120 Z2838 120),(R u65 Z118 65)⟩,⟨Z567,(R u37 Z1961 37),Z3204,Z567⟩,⟨(R Z932 u81 81),(R u101 Z2310 101),Z3641,(R Z932 u81 81)⟩,⟨(R Z1205 u56 56),(R u121 Z2516 121),(R (R Z4034 u27 27) u91 91),(R Z1205 u56 56)⟩⟩,⟨⟨(R u100 Z177 100),(R u100 Z1754 100),(R u57 Z2923 57),(R u100 Z177 100)⟩,⟨(R u79 Z660 79),Z2026,Z3263,(R u79 Z660 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u106 Z2366 106),Z3703,(R (R Z1015 u28 28) u148 148)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2616 u59 59) u179 179),Z4133,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z335 79),(R u100 Z1848 100),(R (R u121 Z2945 121) u122 122),(R u79 Z335 79)⟩,⟨Z788,(R u57 Z2076 57),Z3326,Z788⟩,⟨(R u21 Z1078 21),(R Z2404 u15 15),Z3825,(R u21 Z1078 21)⟩,⟨(R u21 Z1449 21),Z2675,(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1532,(R u120 Z2792 120),(R u65 Z67 65)⟩,⟨Z521,(R u37 Z1911 37),(R u121 Z3143 121),Z521⟩,⟨Z898,(R Z2218 u108 108),Z3524,Z898⟩,⟨(R u85 Z1156 85),(R (R Z2456 u64 64) u176 176),Z3937,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1614 32),(R u120 Z2842 120),(R u65 Z130 65)⟩,⟨(R (R Z590 u28 28) u140 140),(R u37 Z1972 37),(R Z3209 u122 122),(R (R Z590 u28 28) u140 140)⟩,⟨(R (R Z957 u17 17) u27 27),Z2332,Z3651,(R (R Z957 u17 17) u27 27)⟩,⟨(R u120 Z1221 120),(R (R Z2563 u58 58) u178 178),(R (R Z4056 u27 27) u91 91),(R u120 Z1221 120)⟩⟩,⟨⟨(R u100 Z182 100),Z1782,(R u57 Z2927 57),(R u100 Z182 100)⟩,⟨(R Z722 u74 74),(R u100 Z2044 100),(R u120 Z3298 120),(R Z722 u74 74)⟩,⟨Z1023,(R u106 Z2372 106),Z3749,Z1023⟩,⟨(R (R Z1337 u74 74) u122 122),Z2639,Z4140,(R (R Z1337 u74 74) u122 122)⟩⟩,⟨⟨Z403,(R u100 Z1867 100),(R u121 Z3036 121),Z403⟩,⟨(R u32 Z793 32),(R u121 (R u106 Z2096 106) 121),Z3352,(R u32 Z793 32)⟩,⟨(R u21 Z1085 21),(R u79 Z2412 79),Z3895,(R u21 Z1085 21)⟩,⟨Z1496,(R u120 Z2680 120),Z1496,Z1496⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z1544,Z2797,(R u1 Z90 1)⟩,⟨Z542,(R u101 Z1934 101),Z3158,Z542⟩,⟨(R Z906 u17 17),Z2229,Z3557,(R Z906 u17 17)⟩,⟨(R u85 Z1170 85),Z2470,(R (R Z3945 u27 27) u91 91),(R u85 Z1170 85)⟩⟩,⟨⟨Z152,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u120 Z2896 120),Z152⟩,⟨(R (R Z614 u74 74) u108 108),(R u101 Z1986 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R Z614 u74 74) u108 108)⟩,⟨(R (R Z983 u81 81) u91 91),Z2345,Z3666,(R (R Z983 u81 81) u91 91)⟩,⟨(R u57 Z1242 57),(R Z2589 u122 122),(R (R Z4063 u27 27) u91 91),(R u57 Z1242 57)⟩⟩,⟨⟨(R u100 Z186 100),(R u100 Z1796 100),(R u121 Z2936 121),(R u100 Z186 100)⟩,⟨(R u79 Z754 79),(R u120 (R u100 Z2049 100) 120),(R u120 Z3307 120),(R u79 Z754 79)⟩,⟨Z1040,Z2382,Z3810,Z1040⟩,⟨Z1434,Z2644,Z4152,Z1434⟩⟩,⟨⟨(R u1 Z420 1),(R u37 Z1873 37),(R (R Z3099 u108 108) u122 122),(R u1 Z420 1)⟩,⟨(R u32 Z797 32),(R u121 Z2109 121),Z3425,(R u32 Z797 32)⟩,⟨(R u85 Z1108 85),Z2416,Z3910,(R u85 Z1108 85)⟩,⟨(R u32 Z1504 32),(R u120 Z2686 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
