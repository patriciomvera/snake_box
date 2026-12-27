import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2613086 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342663) (lf 155653) (lf 155653)) (lf 57727649128485) (lf 56630687883271) (lf 1958123)) (node (node (lf 11342520453) (lf 3219847) (lf 11342520453) (lf 11342520453)) (lf 16040583343) (lf 13893165199) (lf 1085498367919390896)) (node (node (lf 99516071190661) (lf 15435874339) (lf 99516071190661) (lf 99516071190661)) (lf 846777897163456660) (lf 122060220809414) (lf 141304358887615)) (node (node (lf 53330676293649) (lf 2031683) (lf 53330676293649) (lf 53330676293649)) (lf 16980091053) (lf 140202833862871) (lf 3293463))) (node (node (node (lf 1089541) (lf 3539285) (lf 1089541) (lf 1089541)) (lf 828759099802157192) (lf 13960265924) (lf 15906480301)) (node (node (lf 9731956871) (lf 10939924496) (lf 9731956871) (lf 9731956871)) (lf 62125695639569) (lf 132506252353743) (lf 1728691)) (node (node (lf 10330320810210796666888) (lf 11274838056) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 16711622825) (lf 14967070931) (lf 141304358772929)) (node (node (lf 15100813457) (lf 126458199326806) (lf 15100813457) (lf 15100813457)) (lf 1564859) (lf 53332689952801) (lf 3309861))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094042157) (lf 1053962173398220994) (lf 140203907735759)) (node (node (lf 7674566190327676371080) (lf 10939990040) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751733905) (lf 6107603027) (lf 17114816731)) (node (node (lf 1794203) (lf 117659824472116) (lf 1794203) (lf 1794203)) (lf 12819341499) (lf 123709890978005) (lf 3162371)) (node (node (lf 29139809902597) (lf 16644882534) (lf 29139809902597) (lf 29139809902597)) (lf 141300197744817) (lf 13060772241828601151522) (lf 3178801))) (node (node (node (lf 13745036271623) (lf 3162479) (lf 13745036271623) (lf 13745036271623)) (lf 1433647) (lf 15906480269) (lf 62129856716849)) (node (node (lf 46730922074131) (lf 11274616867) (lf 46730922074131) (lf 46730922074131)) (lf 1466515) (lf 1531270608053633044) (lf 1153060609606910172)) (node (node (lf 990895282450497676) (lf 15772155968) (lf 990895282450497676) (lf 990895282450497676)) (lf 11658630518499585720364) (lf 9298167940976811344076) (lf 3358983)) (node (node (lf 10846892702916925472774) (lf 139654889193596) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1728707) (lf 13208364209916567142438) (lf 3326271)))) (node (node (node (node (lf 548871) (lf 3260747) (lf 548871) (lf 548871)) (lf 10920940892388331929608) (lf 15503843527) (lf 68727060930637)) (node (node (lf 11342651529) (lf 3441021) (lf 11342651529) (lf 11342651529)) (lf 26941189333009) (lf 8781650092566125265038) (lf 1007715)) (node (node (lf 14295670933) (lf 1335403) (lf 14295670933) (lf 14295670933)) (lf 12752191666) (lf 122060220809414) (lf 1153061709118423230)) (node (node (lf 1581217) (lf 17046683715) (lf 1581217) (lf 1581217)) (lf 69823350956079) (lf 17114603743) (lf 3424537))) (node (node (node (lf 1409392645) (lf 3473751) (lf 1409392645) (lf 1409392645)) (lf 876591) (lf 13960265864) (lf 69826572574823)) (node (node (lf 11745222791) (lf 9664225296) (lf 11745222791) (lf 11745222791)) (lf 106114751783081) (lf 16174948557) (lf 17181909176)) (node (node (lf 1261025489527668744) (lf 123156577386536) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 136901614280873) (lf 9224371956933029675162) (lf 141304224686305)) (node (node (lf 123708011454617) (lf 16644751446) (lf 123708011454617) (lf 123708011454617)) (lf 17114325167) (lf 12986944728738600452128) (lf 3408169))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (lf 7315365933) (lf 7315529805) (lf 140203773452463)) (node (node (lf 7674638256168252833928) (lf 10201096216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7084346957107568115856) (lf 14430150867) (lf 2072701)) (node (node (lf 12684894363) (lf 15772057652) (lf 12684894363) (lf 12684894363)) (lf 16845889723) (lf 14832853205) (lf 3227907)) (node (node (lf 99517413531813) (lf 16108052592) (lf 99517413531813) (lf 99517413531813)) (lf 141300197695649) (lf 15839543460) (lf 3375413))) (node (node (node (lf 22541666230281) (lf 3375473) (lf 22541666230281) (lf 22541666230281)) (lf 4228243495) (lf 6376005711) (lf 62129454063665)) (node (node (lf 46732801155093) (lf 12885426211) (lf 46732801155093) (lf 46732801155093)) (lf 33538661720085) (lf 117112149942421) (lf 1153060608667254972)) (node (node (lf 14966546575) (lf 139650862661696) (lf 14966546575) (lf 14966546575)) (lf 139101174472891) (lf 53332690001999) (lf 3211529)) (node (lf 127005338443943) (lf 14295867589) (lf 130857387704518) (lf 3440961)))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1204357) (lf 1204357)) (lf 101716705222823) (lf 15503777927) (lf 16980517101)) (node (node (lf 11611021453) (lf 3359103) (lf 11611021453) (lf 11611021453)) (lf 62125695688721) (lf 62128917192781) (lf 811059)) (node (node (lf 47830433718279) (lf 2031651) (lf 47830433718279) (lf 47830433718279)) (lf 12953526453) (lf 6241869851) (lf 141304359002353)) (node (node (lf 15100813465) (lf 126458065109076) (lf 15100813465) (lf 15100813465)) (lf 12953575611) (lf 140202699579599) (lf 3162395))) (node (node (node (lf 9463472261) (lf 3391835) (lf 9463472261) (lf 9463472261)) (lf 1417379) (lf 12175328519692063703106) (lf 69826572574767)) (node (node (lf 44532435656713) (lf 123154966773776) (lf 44532435656713) (lf 44532435656713)) (lf 132504104607919) (lf 132505178579089) (lf 8523849851)) (node (node (lf 101165808427156) (lf 131952670539816) (lf 101165808427156) (lf 101165808427156)) (lf 136902151184537) (lf 68725718605909) (lf 141303956250817)) (node (node (lf 417827) (lf 15033262176) (lf 417827) (lf 417827)) (lf 35738356260913) (lf 141302345490641) (lf 3522857))) (node (node (node (lf 79187223900077411688054791) (lf 3424615) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15906250925) (lf 6241755149) (lf 9372026984762366017710)) (node (node (lf 5570224147) (lf 123155503644696) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 14430134419) (lf 1711436586065559612)) (node (node (lf 12684845197) (lf 139650057355316) (lf 12684845197) (lf 12684845197)) (lf 1548349) (lf 15101305045) (lf 3318163)) (node (node (lf 11342749829) (lf 16913358972) (lf 11342749829) (lf 11342749829)) (lf 9445602264933327044768) (lf 1892455) (lf 3506485))) (node (node (node (lf 92919001325703) (lf 3482023) (lf 92919001325703) (lf 92919001325703)) (lf 11879702695) (lf 7449862223) (lf 13577312605488242360368)) (node (node (lf 99516071190675) (lf 1335363) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674136010772) (lf 990909030104334484) (lf 69826438225983)) (node (node (lf 122058542678170) (lf 14362894422) (lf 122058542678170) (lf 122058542678170)) (lf 12953559221) (lf 69825364418639) (lf 3326223)) (node (lf 15503581351) (lf 14295801989) (lf 62129454243881) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (lf 828759099802173604) (lf 127008023044231) (lf 139104396091565)) (node (node (lf 13758734477) (lf 3473791) (lf 13758734477) (lf 13758734477)) (lf 35737416605713) (lf 12396716465226540220432) (lf 2056403)) (node (node (lf 18143619768341) (lf 17046683683) (lf 18143619768341) (lf 18143619768341)) (lf 12953526441) (lf 14967087323) (lf 141304358969569)) (node (node (lf 10805780625) (lf 16644735060) (lf 10805780625) (lf 10805780625)) (lf 17114341567) (lf 9371954918371161194702) (lf 3277089))) (node (node (node (lf 11074117765) (lf 3211615) (lf 11074117765) (lf 11074117765)) (lf 1532079) (lf 1925325) (lf 110620845065368920025317422)) (node (node (lf 82209907429036952849072136) (lf 16644177936) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132503030833321) (lf 132506252353681) (lf 8523833403)) (node (node (lf 155035032051730) (lf 105565196386356) (lf 155035032051730) (lf 155035032051730)) (lf 4228358203) (lf 68725718556749) (lf 9482770506747171700928)) (node (node (lf 1466531) (lf 138553498501216) (lf 1466531) (lf 1466531)) (lf 1441187619047604256) (lf 9445746397716005126304) (lf 3260715))) (node (node (node (lf 13355835527) (lf 3342697) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 14832738501) (lf 1974385)) (node (node (lf 14161240211) (lf 131951596797976) (lf 14161240211) (lf 14161240211)) (lf 1482931) (lf 51132995510293) (lf 141304224653533)) (node (node (lf 846764701211852940) (lf 117660629778496) (lf 846764701211852940) (lf 846764701211852940)) (lf 35738221977645) (lf 139103053717709) (lf 3449251)) (node (node (lf 6641602578041397330052) (lf 138554572243056) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 680003) (lf 61029808136231) (lf 3211583))) (node (node (node (lf 92918464454789) (lf 3506547) (lf 92918464454789) (lf 92918464454789)) (lf 12819226791) (lf 14966989007) (lf 141303419347153)) (node (node (lf 117110136283283) (lf 14362001443) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571364) (lf 1540282755446358086) (lf 1720444884026638398)) (node (node (lf 1318945) (lf 15436636262) (lf 1318945) (lf 1318945)) (lf 16980123837) (lf 123710025195735) (lf 3522835)) (node (lf 26940786663461) (lf 14295801989) (lf 909419) (lf 3293509))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 286725) (lf 286725)) (lf 10920688686960707141640) (lf 12027664488512300269574) (lf 1925347)) (node (node (lf 92919001391241) (lf 3375485) (lf 92919001391241) (lf 92919001391241)) (lf 16040452239) (lf 16040845519) (lf 9445818464107209818288)) (node (node (lf 117108257235077) (lf 15436374118) (lf 117108257235077) (lf 117108257235077)) (lf 12416606375) (lf 14899929298) (lf 140204578824383)) (node (node (lf 1297089473536073744) (lf 2031811) (lf 1297089473536073744) (lf 1297089473536073744)) (lf 9298023808194401697964) (lf 15101321431) (lf 3326231))) (node (node (node (lf 1409359877) (lf 3359063) (lf 1409359877) (lf 1409359877)) (lf 385069) (lf 114362498449544) (lf 139104127393965)) (node (node (lf 113809185431687) (lf 92368640737296) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446929) (lf 123709085573265) (lf 137454121795762)) (node (node (lf 1261025489527685140) (lf 13087604776) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16711622809) (lf 16846151899) (lf 141304224751857)) (node (node (lf 15101075617) (lf 14362173526) (lf 15101075617) (lf 15101075617)) (lf 17114325179) (lf 53332555735073) (lf 3227943))) (node (node (node (lf 1105927) (lf 3473761) (lf 1105927) (lf 1105927)) (lf 7315267629) (lf 1679437) (lf 140203907735727)) (node (node (lf 7674638247921714299016) (lf 92369177608216) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607913) (lf 5704933395) (lf 17114816699)) (node (node (lf 14698111123) (lf 123157382692916) (lf 14698111123) (lf 14698111123)) (lf 12685107355) (lf 139103322218715) (lf 3187075)) (node (node (lf 29140078338053) (lf 138553901154406) (lf 29140078338053) (lf 29140078338053)) (lf 141300197728441) (lf 1892579) (lf 3211569))) (node (node (node (lf 22541666164743) (lf 3211631) (lf 22541666164743) (lf 22541666164743)) (lf 3288719399) (lf 8707854109071898083468) (lf 62129722695761)) (node (node (lf 46732801122323) (lf 11275624488) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 12544200348022960848916) (lf 1153060609606910140)) (node (node (lf 990895282853150860) (lf 131954281152576) (lf 990895282853150860) (lf 990895282853150860)) (lf 11658900736126696767532) (lf 1826911) (lf 3383707)) (node (lf 10847144907794593103878) (lf 1859779) (lf 13208364209366475784230) (lf 3350935)))) (node (node (node (node (lf 548883) (lf 3293515) (lf 548883) (lf 548883)) (lf 10920940892388331913224) (lf 13893165191) (lf 68727060930605)) (node (node (lf 6198790635083801870468) (lf 3473789) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 62125695688745) (lf 1712209) (lf 1007699)) (node (node (lf 117110136283269) (lf 1925283) (lf 117110136283269) (lf 117110136283269)) (lf 12349489318) (lf 1794139) (lf 1153061708313116862)) (node (node (lf 1843361) (lf 17047249022) (lf 1843361) (lf 1843361)) (lf 1432179870104240174) (lf 140202699612375) (lf 3473689))) (node (node (node (lf 2483200005) (lf 3490135) (lf 2483200005) (lf 2483200005)) (lf 876603) (lf 13960249480) (lf 62129856897103)) (node (node (lf 13892706439) (lf 13087408144) (lf 13892706439) (lf 13892706439)) (lf 97318524493969) (lf 14027432081) (lf 2039992)) (node (node (lf 101715094446217) (lf 126455112319016) (lf 101715094446217) (lf 101715094446217)) (lf 136901614280857) (lf 1810525) (lf 141304224686273)) (node (node (lf 1335331) (lf 138552827412566) (lf 1335331) (lf 1335331)) (lf 2089151) (lf 1585320401457250336) (lf 3424553))) (node (node (node (lf 2617434119) (lf 3228003) (lf 2617434119) (lf 2617434119)) (lf 7315234829) (lf 6241755205) (lf 131407143362735)) (node (node (lf 1204243) (lf 13087473688) (lf 1204243) (lf 1204243)) (lf 8855301943827497320616) (lf 14698586323) (lf 68726792364093)) (node (node (lf 14832378011) (lf 131953475846196) (lf 14832378011) (lf 14832378011)) (lf 12550824091) (lf 16980353243) (lf 3252619)) (node (node (lf 95119098552453) (lf 2031723) (lf 95119098552453) (lf 95119098552453)) (lf 7121298999747529801888) (lf 15168209060) (lf 3391797))) (node (node (node (lf 9739988966106397196292) (lf 3408241) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 4228243471) (lf 7449747535) (lf 13577312605488510992464)) (node (node (lf 46732801122309) (lf 12886237248) (lf 46732801122309) (lf 46732801122309)) (lf 1387141674136125476) (lf 120960574963908) (lf 2089087)) (node (node (lf 14966841487) (lf 14227767363) (lf 14966841487) (lf 14966841487)) (lf 12685107381) (lf 69825498701911) (lf 3293449)) (node (lf 11342766215) (lf 1679557) (lf 130857387704486) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 1335429) (lf 1335429)) (lf 101716168335497) (lf 127008023109831) (lf 16175177933)) (node (node (lf 13758505101) (lf 3383707) (lf 13758505101) (lf 13758505101)) (lf 35737416605737) (lf 53331750395921) (lf 679987)) (node (node (lf 1252013892092182534) (lf 2031779) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 12416622761) (lf 6376087635) (lf 141304359002337)) (node (node (lf 12953329809) (lf 14227955796) (lf 12953329809) (lf 12953329809)) (lf 140200686117051) (lf 14967038159) (lf 3195163))) (node (node (node (lf 10000343173) (lf 3178845) (lf 10000343173) (lf 10000343173)) (lf 1532077) (lf 1695949) (lf 69826438291535)) (node (node (lf 44533509398537) (lf 126453501706256) (lf 44533509398537) (lf 44533509398537)) (lf 132503030849681) (lf 16175079633) (lf 8389615707)) (node (node (lf 101165338624136) (lf 16644374568) (lf 101165338624136) (lf 101165338624136)) (lf 136901614182553) (lf 53332555767885) (lf 141303956119745)) (node (node (lf 811043) (lf 15772418144) (lf 811043) (lf 811043)) (lf 35738356260897) (lf 1153045214564942032) (lf 3162411))) (node (node (node (lf 11208302727) (lf 3457383) (lf 11208302727) (lf 11208302727)) (lf 12684992677) (lf 14027432133) (lf 8855513644349823500462)) (node (node (lf 82814444134824463330082835) (lf 126454038577176) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959857203) (lf 14698569875) (lf 1711436585126035516)) (node (node (lf 14832328845) (lf 12885450816) (lf 14832328845) (lf 14832328845)) (lf 35738222026805) (lf 139103322218701) (lf 3326211)) (node (node (lf 12148121765) (lf 17046683755) (lf 12148121765) (lf 12148121765)) (lf 9445602263833815416992) (lf 57731273482311) (lf 3522869))) (node (node (node (lf 10268778631) (lf 3539313) (lf 10268778631) (lf 10268778631)) (lf 12819243183) (lf 6375989263) (lf 13577312604388730732592)) (node (node (lf 117108257235091) (lf 1597603) (lf 117108257235091) (lf 117108257235091)) (lf 101716973740197) (lf 120960574849172) (lf 1720444884832075870)) (node (node (lf 999903581619568782) (lf 15033172035) (lf 999903581619568782) (lf 999903581619568782)) (lf 139101174472885) (lf 12913153249393756520526) (lf 3457297)) (node (lf 15503515783) (lf 1613957) (lf 197919610052710) (lf 3178821)))) (node (node (node (node (lf 1335443) (lf 3424597) (lf 1335443) (lf 1335443)) (lf 792726454291169416) (lf 8486466157489704943750) (lf 132507057627309)) (node (node (lf 918828891648401540) (lf 3506559) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446957) (lf 15101206735) (lf 2056371)) (node (node (lf 13745439023113) (lf 17046986878) (lf 13745439023113) (lf 13745439023113)) (lf 12953526425) (lf 14832853203) (lf 141304358969537)) (node (node (lf 12953329817) (lf 138552693194836) (lf 12953329817) (lf 12953329817)) (lf 12953575599) (lf 1843297) (lf 3326241))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (lf 1053944579064430754) (lf 1695939) (lf 140203907735783)) (node (node (lf 82209907429036952849055752) (lf 138548129792016) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751766673) (lf 8855446076609906966672) (lf 17114833147)) (node (node (lf 155037179789339) (lf 12080144436) (lf 155037179789339) (lf 155037179789339)) (lf 4094124059) (lf 12839366271999406669900) (lf 9482770506746634698944)) (node (node (lf 1859747) (lf 139653010145376) (lf 1859747) (lf 1859747)) (lf 1441187618913386528) (lf 1153045214564843680) (lf 3309867))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (lf 15906349229) (lf 15906480325) (lf 62129856946257)) (node (node (lf 945853788618653843) (lf 16644243480) (lf 945853788618653843) (lf 945853788618653843)) (lf 12550840499) (lf 1531274456545771588) (lf 141304224653501)) (node (node (lf 990879889287708812) (lf 123158187999296) (lf 990879889287708812) (lf 990879889287708812)) (lf 68723839311925) (lf 14832804045) (lf 3482023)) (node (node (lf 1368103) (lf 139654083887216) (lf 1368103) (lf 1368103)) (lf 811075) (lf 13208364209916567371846) (lf 3244351))) (node (node (node (lf 9731907717) (lf 3252619) (lf 9731907717) (lf 9731907717)) (lf 11745419407) (lf 16040730831) (lf 141303419347121)) (node (node (lf 10268876933) (lf 14362632278) (lf 10268876933) (lf 10268876933)) (lf 846777897163571348) (lf 1540282755446358038) (lf 14093884496544365527102)) (node (node (lf 35736342700049) (lf 1597547) (lf 35736342700049) (lf 35736342700049)) (lf 12685058221) (lf 140202833862875) (lf 3178773)) (node (lf 22542605918217) (lf 1630279) (lf 876643) (lf 3211591))))) (node (node (node (node (node (lf 548869) (lf 3195211) (lf 548869) (lf 548869)) (lf 10920940892388331929636) (lf 12027736546106338197510) (lf 2056427)) (node (node (lf 10268844169) (lf 3391869) (lf 10268844169) (lf 10268844169)) (lf 1450033) (lf 14966972559) (lf 1153054011731607728)) (node (node (lf 12147925125) (lf 876579) (lf 12147925125) (lf 12147925125)) (lf 12819308711) (lf 14430126278) (lf 1153061709118554334)) (node (node (lf 1319065) (lf 16912449603) (lf 1319065) (lf 1319065)) (lf 1564735) (lf 140202833862863) (lf 3375385))) (node (node (node (lf 2483101701) (lf 3408215) (lf 2483101701) (lf 2483101701)) (lf 483373) (lf 114362498449544) (lf 9298240007368015970476)) (node (node (lf 11745239183) (lf 98965710602256) (lf 11745239183) (lf 11745239183)) (lf 91882494582086001678942224) (lf 132505178595473) (lf 2097401)) (node (node (lf 1261021641035644936) (lf 116559507521576) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115288703145) (lf 14967070875) (lf 141304224751841)) (node (node (lf 106113677861009) (lf 15772336214) (lf 106113677861009) (lf 106113677861009)) (lf 17114325179) (lf 1585320401457348688) (lf 3309863))) (node (node (node (lf 1543577607) (lf 3490145) (lf 1543577607) (lf 1543577607)) (lf 4094009381) (lf 5436448837) (lf 132507191861423)) (node (node (lf 7674638256168252850316) (lf 98966247473176) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030800529) (lf 6107619411) (lf 16846119099)) (node (node (lf 12550627475) (lf 126455917625396) (lf 12550627475) (lf 12550627475)) (lf 12819325107) (lf 15101305051) (lf 3195139)) (node (node (lf 10773096719422698307588) (lf 139653412798566) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 141300197728433) (lf 15906414757) (lf 3227955))) (node (node (node (lf 13745036271621) (lf 3285391) (lf 13745036271621) (lf 13745036271621)) (lf 4228259887) (lf 1695823) (lf 62129722695729)) (node (node (lf 29138736029701) (lf 12080021539) (lf 29138736029701) (lf 29138736029701)) (lf 33538661834789) (lf 1531274456545656852) (lf 1153060609606779068)) (node (node (lf 14966595739) (lf 16644571200) (lf 14966595739) (lf 14966595739)) (lf 11658900734477227950124) (lf 53332690034775) (lf 3408135)) (node (lf 11745435815) (lf 1613893) (lf 127008828350631) (lf 3375425)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342667) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824421) (lf 15503909063) (lf 13429734148749316948012)) (node (node (lf 1207006484530044932) (lf 3506557) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 35737416622097) (lf 62128917192783) (lf 1007667)) (node (node (lf 7822230218758660702340) (lf 16107044899) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12752191654) (lf 6376104027) (lf 1148555359906676926)) (node (node (lf 10805780625) (lf 117661971955796) (lf 10805780625) (lf 10805780625)) (lf 1432213954964701230) (lf 14967070935) (lf 3490073))) (node (node (node (lf 4630683653) (lf 3539287) (lf 4630683653) (lf 4630683653)) (lf 10994736881380318609442) (lf 647245) (lf 62129856897071)) (node (node (lf 13892968591) (lf 116557896908816) (lf 13892968591) (lf 13892968591)) (lf 132503030849705) (lf 132506252353741) (lf 17181909176)) (node (node (lf 828750302635262088) (lf 11275165736) (lf 828750302635262088) (lf 828750302635262088)) (lf 106115288604825) (lf 53332555817045) (lf 141304224555201)) (node (node (lf 303139) (lf 139652339056726) (lf 303139) (lf 303139)) (lf 17114325167) (lf 1585320401323032608) (lf 3457321))) (node (node (node (lf 4764917767) (lf 3359079) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 7315497029) (lf 140203773255855)) (node (node (lf 1543675923) (lf 116558433779736) (lf 1543675923) (lf 1543675923)) (lf 8855234388183685070992) (lf 14295916691) (lf 1711436586065690716)) (node (node (lf 12684845205) (lf 16644472884) (lf 12684845205) (lf 12684845205)) (lf 16845856923) (lf 123709890928845) (lf 3260675)) (node (node (lf 11611218085) (lf 2031851) (lf 11611218085) (lf 11611218085)) (lf 9445602264933595545760) (lf 129757540286628) (lf 3424565))) (node (node (node (lf 9740061023700435124228) (lf 3441009) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449600047) (lf 6375989319) (lf 13577312605488510992432)) (node (node (lf 10182981044251920580612) (lf 548899) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1387141674136125460) (lf 120960574963860) (lf 69827243663455)) (node (node (lf 104464343318670) (lf 14228676692) (lf 104464343318670) (lf 104464343318670)) (lf 139100906021045) (lf 69825498701903) (lf 3326217)) (node (lf 15503532199) (lf 13758931077) (lf 127008761233574) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 1597573) (lf 1597573)) (lf 101716705222821) (lf 118211393151111) (lf 16175177901)) (node (node (lf 11610988677) (lf 3408255) (lf 11610988677) (lf 11610988677)) (lf 26941055115281) (lf 62128917192721) (lf 1666398938913718322)) (node (node (lf 1252047976952643590) (lf 16912449571) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 12416622745) (lf 8255168603) (lf 141304359002305)) (node (node (lf 15100813457) (lf 15772319828) (lf 15100813457) (lf 15100813457)) (lf 12953575599) (lf 17114587351) (lf 3244315))) (node (node (node (lf 11074084997) (lf 3277149) (lf 11074084997) (lf 11074084997)) (lf 1925293) (lf 1679555) (lf 69826438291503)) (node (node (lf 82209907356971112272592904) (lf 9664552976) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 106114751766697) (lf 15101206673) (lf 8389615675)) (node (node (lf 101165808427144) (lf 138549740404776) (lf 101165808427144) (lf 101165808427144)) (lf 9150449853405299277976) (lf 68725987057749) (lf 141303419248833)) (node (node (lf 1351843) (lf 131956428636256) (lf 1351843) (lf 1351843)) (lf 1441187619047702576) (lf 1013431976714698912) (lf 3195179))) (node (node (node (lf 13355786375) (lf 3506535) (lf 13355786375) (lf 13355786375)) (lf 11611185293) (lf 14832771277) (lf 9372026984762365821102)) (node (node (lf 10403094675) (lf 10201423896) (lf 10403094675) (lf 10403094675)) (lf 3557187603) (lf 8043744303020015894674) (lf 141304224768237)) (node (node (lf 12684894357) (lf 13087801408) (lf 12684894357) (lf 12684894357)) (lf 68723839311931) (lf 15101305037) (lf 3350935)) (node (node (lf 11611185285) (lf 17047576702) (lf 11611185285) (lf 11611185285)) (lf 565315) (lf 61029942616135) (lf 3178813))) (node (node (node (lf 11342520455) (lf 3359091) (lf 11342520455) (lf 11342520455)) (lf 11879702671) (lf 100949364644900102929432590) (lf 141303419363565)) (node (node (lf 12147925139) (lf 14227767331) (lf 12147925139) (lf 12147925139)) (lf 103916265447589) (lf 1761367) (lf 1720444884832075838)) (node (node (lf 122058542678158) (lf 15033983072) (lf 122058542678158) (lf 122058542678158)) (lf 12953559213) (lf 12913288357932669026382) (lf 3522833)) (node (lf 8486285992611741450374) (lf 14295867589) (lf 1621357445551800360) (lf 3227973)))) (node (node (node (node (lf 1597587) (lf 3473749) (lf 1597587) (lf 1597587)) (lf 828755251310133384) (lf 14027382981) (lf 16980484301)) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (lf 35737416572945) (lf 16174948559) (lf 1859795)) (node (node (lf 18143619768329) (lf 98967321215016) (lf 18143619768329) (lf 18143619768329)) (lf 16711688377) (lf 16846135515) (lf 141304358904033)) (node (node (lf 15100813465) (lf 139652204838996) (lf 15100813465) (lf 15100813465)) (lf 140200686117039) (lf 53332690051153) (lf 3195173))) (node (node (node (lf 13221666949) (lf 3375457) (lf 13221666949) (lf 13221666949)) (lf 1417261) (lf 1794255) (lf 132507192058063)) (node (node (lf 97316511015053) (lf 139647641436176) (lf 97316511015053) (lf 97316511015053)) (lf 132504104607917) (lf 1728595) (lf 16980599003)) (node (node (lf 1269907) (lf 13087703092) (lf 1269907) (lf 1269907)) (lf 4228341811) (lf 12839492374438441861196) (lf 9482770504547611443392)) (node (node (lf 1351717) (lf 15435915366) (lf 1351717) (lf 1351717)) (lf 106115691389105) (lf 1153045214430625952) (lf 3326251))) (node (node (node (lf 891803995215036551) (lf 3309933) (lf 891803995215036551) (lf 891803995215036551)) (lf 15906218125) (lf 15906611405) (lf 62129856946225)) (node (node (lf 1220629) (lf 138548666662936) (lf 1220629) (lf 1220629)) (lf 12148170899) (lf 12544200348022960848916) (lf 141304224522429)) (node (node (lf 990895282853200020) (lf 126456722931776) (lf 990895282853200020) (lf 990895282853200020)) (lf 68723839311917) (lf 16980353237) (lf 3514795)) (node (node (lf 56628003282983) (lf 16913465468) (lf 56628003282983) (lf 56628003282983)) (lf 1614019) (lf 13208364209916567371814) (lf 3277119))) (node (node (node (lf 92919001325701) (lf 3449251) (lf 92919001325701) (lf 92919001325701)) (lf 16040452263) (lf 14966972615) (lf 1153054011731837136)) (node (node (lf 12147957909) (lf 15033172003) (lf 12147957909) (lf 12147957909)) (lf 828761849185206420) (lf 1540278906820018198) (lf 141304358985967)) (node (node (lf 53328528744465) (lf 16107044931) (lf 53328528744465) (lf 53328528744465)) (lf 139100905971885) (lf 15101321435) (lf 3211543)) (node (lf 57727649128487) (lf 56630687948871) (lf 1007723) (lf 3227975))))) (node (node (node (node (node (lf 286727) (lf 3244363) (lf 286727) (lf 286727)) (lf 10920940888539839889416) (lf 14430101703) (lf 1941613)) (node (node (lf 11342585993) (lf 3416479) (lf 11342585993) (lf 11342585993)) (lf 35737416622121) (lf 16040714383) (lf 1153054011597390000)) (node (node (lf 14295408773) (lf 1925155) (lf 14295408773) (lf 14295408773)) (lf 104465954128038) (lf 14899929286) (lf 1153061709118554302)) (node (node (lf 1319057) (lf 16913031292) (lf 1319057) (lf 1319057)) (lf 69823350956091) (lf 15101321423) (lf 3408153))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (lf 483375) (lf 13289160840) (lf 1957999)) (node (node (lf 13892722831) (lf 105562780467216) (lf 13892722831) (lf 13892722831)) (lf 91882494649641645491191824) (lf 15101206733) (lf 17181909176)) (node (node (lf 1261025489527685128) (lf 117659019165736) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 101716973658265) (lf 14698569883) (lf 141304224751809)) (node (node (lf 123705863905425) (lf 131955757547606) (lf 123705863905425) (lf 123705863905425)) (lf 1564847) (lf 1585320401457348640) (lf 3375401))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (lf 7315234853) (lf 6241787981) (lf 140203773452495)) (node (node (lf 7674638256168252850312) (lf 105563317338136) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 132504104607889) (lf 5839151123) (lf 9372081034554964132026)) (node (node (lf 10805797013) (lf 12080472116) (lf 10805797013) (lf 10805797013)) (lf 12819325083) (lf 139103053766869) (lf 3219847)) (node (node (lf 10773132750418740527108) (lf 16107044971) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 141300197695665) (lf 15839543492) (lf 3309875))) (node (node (node (lf 22541666164741) (lf 3342703) (lf 22541666164741) (lf 22541666164741)) (lf 7449485359) (lf 5436465223) (lf 62129722499121)) (node (node (lf 46730922074117) (lf 12080930868) (lf 46730922074117) (lf 46730922074117)) (lf 33538661834773) (lf 121510330785989) (lf 1139548160517701820)) (node (node (lf 12819062927) (lf 138551351017536) (lf 12819062927) (lf 12819062927)) (lf 12953559227) (lf 69825498701915) (lf 3178761)) (node (lf 96218610196615) (lf 1459208065340948484) (lf 131407143297191) (lf 3408193)))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 1106053) (lf 1106053)) (lf 101716168335525) (lf 14430036103) (lf 13429788191944845393964)) (node (node (lf 9731940485) (lf 3539325) (lf 9731940485) (lf 9731940485)) (lf 62126769446959) (lf 53331750412305) (lf 811091)) (node (node (lf 47830433718291) (lf 16107462768) (lf 47830433718291) (lf 47830433718291)) (lf 12752142502) (lf 6241869907) (lf 141304359002361)) (node (node (lf 12953329817) (lf 123159530176596) (lf 12953329817) (lf 12953329817)) (lf 12953575611) (lf 17114587355) (lf 3522841))) (node (node (node (lf 4630814725) (lf 3359067) (lf 4630814725) (lf 4630814725)) (lf 1433773) (lf 745549) (lf 69826572574799)) (node (node (lf 927837190414786694) (lf 117657408552976) (lf 927837190414786694) (lf 927837190414786694)) (lf 106114751783057) (lf 123709085556881) (lf 2056315)) (node (node (lf 87971199090824) (lf 15771959336) (lf 87971199090824) (lf 87971199090824)) (lf 136902151184553) (lf 68725987057755) (lf 141303956250849)) (node (node (lf 319523) (lf 126458870415456) (lf 319523) (lf 319523)) (lf 1581121) (lf 141302345490653) (lf 3506473))) (node (node (node (lf 4765048839) (lf 3408231) (lf 4765048839) (lf 4765048839)) (lf 12685025453) (lf 7315628109) (lf 9372026984762366017742)) (node (node (lf 1812111379) (lf 117657945423896) (lf 1812111379) (lf 1812111379)) (lf 8855301943827497320592) (lf 14698602707) (lf 1711436586065690684)) (node (node (lf 14832328853) (lf 138550545711156) (lf 14832328853) (lf 14832328853)) (lf 9224227824150620029082) (lf 139103322218709) (lf 3293443)) (node (node (lf 12148088997) (lf 16912449643) (lf 12148088997) (lf 12148088997)) (lf 9445602264933595480224) (lf 15839297700) (lf 3473717))) (node (node (node (lf 9731907719) (lf 3457393) (lf 9731907719) (lf 9731907719)) (lf 91277957943850287122137102) (lf 7449731143) (lf 13577312605488510795824)) (node (node (lf 10268876947) (lf 1597475) (lf 10268876947) (lf 10268876947)) (lf 1387137825643986964) (lf 117112082825364) (lf 69827243532351)) (node (node (lf 122056529363086) (lf 14362001475) (lf 122056529363086) (lf 122056529363086)) (lf 16980091067) (lf 69825364451415) (lf 3293453)) (node (lf 11745419399) (lf 1745093) (lf 130857387475110) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (lf 101716168319113) (lf 127007486173319) (lf 139104396091597)) (node (node (lf 13758472325) (lf 3441023) (lf 13758472325) (lf 13758472325)) (lf 62125695672361) (lf 12396644407632502292496) (lf 2056419)) (node (node (lf 1253401) (lf 16912769148) (lf 1253401) (lf 1253401)) (lf 16711622837) (lf 104576584825608357357961242) (lf 141304358969585)) (node (node (lf 15101075617) (lf 131955623329876) (lf 15101075617) (lf 15101075617)) (lf 1581247) (lf 17114587343) (lf 3293467))) (node (node (node (lf 13221568645) (lf 3293533) (lf 13221568645) (lf 13221568645)) (lf 1433763) (lf 1794253) (lf 69826438094895)) (node (node (lf 82209907429036952849072140) (lf 131951059927056) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 97318390276241) (lf 16174948497) (lf 8523833435)) (node (node (lf 828750302635262088) (lf 139649252048936) (lf 828750302635262088) (lf 828750302635262088)) (lf 1531963) (lf 68725987057741) (lf 9482770506747171700960)) (node (node (lf 1368227) (lf 16644833376) (lf 1368227) (lf 1368227)) (lf 1441187619047702560) (lf 1153045214564941984) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3539303) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 15906513101) (lf 9372022478413690945710)) (node (node (lf 14161191059) (lf 15771828248) (lf 14161191059) (lf 14161191059)) (lf 11289668610479358230546) (lf 1744981) (lf 141304224768221)) (node (node (lf 14832378005) (lf 116561118134336) (lf 14832378005) (lf 14832378005)) (lf 68723570860085) (lf 16980386013) (lf 3416479)) (node (node (lf 12148056197) (lf 16644964464) (lf 12148056197) (lf 12148056197)) (lf 581699) (lf 61029808365639) (lf 3277117))) (node (node (node (lf 84122371432581) (lf 3391859) (lf 84122371432581) (lf 84122371432581)) (lf 16040468655) (lf 14027448519) (lf 141303419363537)) (node (node (lf 14295408787) (lf 14228414548) (lf 14295408787) (lf 14295408787)) (lf 101716973625493) (lf 52232641372183) (lf 1720444884831944766)) (node (node (lf 122058542629006) (lf 15435874371) (lf 122058542629006) (lf 122058542629006)) (lf 139101174472877) (lf 12913288357382577635406) (lf 3391763)) (node (lf 1384489) (lf 13758931077) (lf 893035) (lf 3260741)))) (node (node (node (node (lf 873787397950718084) (lf 3490133) (lf 873787397950718084) (lf 873787397950718084)) (lf 828759099802173576) (lf 13356277897) (lf 16980484269)) (node (node (lf 1216014781417381894) (lf 83572547584016) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 62126769446953) (lf 14027448465) (lf 1859763)) (node (node (lf 18143619751945) (lf 105564391079976) (lf 18143619751945) (lf 18143619751945)) (lf 12416524441) (lf 14832853147) (lf 141304358904001)) (node (node (lf 12953329809) (lf 123159664394326) (lf 12953329809) (lf 12953329809)) (lf 17114341567) (lf 53332690051105) (lf 3227941))) (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (lf 3288703013) (lf 1794243) (lf 132507192058031)) (node (node (lf 6493974569610265067656) (lf 10200834072) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030833297) (lf 5839167571) (lf 16980598971)) (node (node (lf 1532059) (lf 116560312827956) (lf 1532059) (lf 1532059)) (lf 4228341787) (lf 12839492372788973043788) (lf 9482761497348356702400)) (node (node (lf 29140078370853) (lf 131956831289446) (lf 29140078370853) (lf 29140078370853)) (lf 141300197744825) (lf 1859683) (lf 3359023))) (node (node (node (lf 1122313) (lf 3342701) (lf 1122313) (lf 1122313)) (lf 8707709976289488437388) (lf 14832738445) (lf 62129856913489)) (node (node (lf 29138736029715) (lf 139648178307096) (lf 29138736029715) (lf 29138736029715)) (lf 1532083) (lf 1531274456545771540) (lf 139104127525053)) (node (node (lf 990895282853200012) (lf 12885778496) (lf 990895282853200012) (lf 990895282853200012)) (lf 68723570810925) (lf 16980353229) (lf 3547567)) (node (node (lf 56627600613383) (lf 17047683198) (lf 56627600613383) (lf 56627600613383)) (lf 1630403) (lf 13208337187768711561254) (lf 3309887))) (node (node (node (lf 10268778629) (lf 3187075) (lf 10268778629) (lf 10268778629)) (lf 12819226767) (lf 16040714439) (lf 1153054011731837104)) (node (node (lf 14295441557) (lf 15033720928) (lf 14295441557) (lf 14295441557)) (lf 846776247694688404) (lf 1540282755446259734) (lf 141304358887647)) (node (node (lf 53330676293657) (lf 16107724912) (lf 53330676293657) (lf 53330676293657)) (lf 16980091061) (lf 123710025162959) (lf 3277079)) (node (lf 26940786647049) (lf 56630151012359) (lf 1941739) (lf 3293511))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x278e1fe856909f1 0x27961a8855d0dcd 0x1e244f3c87d1081 0x27ae16c830893d3) (w 0x13ea4f6c6b10ded 0x9540ac49ef897e 0x1a2c26d49f184a6 0xe7411d49f38d9a)) (q (w 0x1a2c37b43938726 0x1d8c41184fe873b 0xbb24fac1270f0a 0x164428049f781d2) (w 0x27ee449882293f3 0x20fc4fec8871109 0x28062d386cd13ff 0x280e03180670019))) (q (q (w 0x1102502c283015d 0x5640ae845f0a32 0x281e34f85ea88bf 0x1b82504c6290de9) (w 0x283635e8a0b8c22 0x13ec507c9fb0f09 0x161c2be84409423 0x285634984fa9427)) (q (w 0x13b401e80f7003d 0x1aec3704a1789d6 0x286e25f84de9433 0x220c50ec8931121) (w 0x15fc2038506943f 0x288e1f884ee9443 0x28964b28333123d 0x1aaa513c70f1431)))) (q (q (q (w 0x1c944ad43298652 0x1ccc4b34a298e4e 0x4d2515ca291372 0xe6c11d4a2d8322) (w 0x63c09a439b8722 0x1aec38a86e4945f 0x28ce44988169463 0x65c4b24a359046)) (q (w 0x221c3f34a37936e 0x28ee1988a249473 0x28f638d870f12cd 0x28f44f0872712d1) (w 0x29064408804947f 0x289451d832d1265 0x28ee35d86e4944b 0x2244521c8931079))) (q (q (w 0x1a52523c5ab148b 0x24ca43ac76310ea 0x1a92193c3270656 0x21f43e64a498e1e) (w 0x277c38a89649497 0x20a2526ca3f13ba 0xc32527c85310e2 0xeac1844a518756)) (q (w 0x2956443881894a7 0x18442e34a57907e 0x290e521882294b3 0x10342f64a5b89f2) (w 0x297e423884494bb 0x298e2d58a618fda 0x1412532ca390f95 0xcbc46d4a67881a))))) (q (q (q (q (w 0x29a651288c3118e 0x140a535c87d1035 0x1a2c3794a6d8b06 0x29c643f87d494df) (w 0x2532539c3e909d5 0x29d6193891d0666 0x1b8a26ec4bf09b9 0x103c2834a778d76)) (q (w 0x1f9253dc59514f3 0x22043c94a7d9126 0x29fe0c281348f27 0x44a540c8931105) (w 0x6140b64a838efa 0x2a1e15a823a950b 0x5ba544c3e909e5 0x12cc2de4a8b830a))) (q (q (w 0x258c3918966951b 0x1be437b86290d62 0x14ac30386e6951f 0xb4c379838c9523) (w 0x224c4344a938d1a 0x1ba254bc84d152b 0x1d443c04a998c22 0x2a6e443886a8f03)) (q (w 0x10c43dd883b1015 0x103c00f4a9d845a 0x63c1cf83d0953f 0x8b43aa87bc9543) (w 0x2a8e26484ec8f7b 0xc32552c39d09f1 0x2aa61cb8aa783d6 0x277c555c39f02e9)))) (q (q (q (w 0x2abe1bf86e4955b 0x140a558c6bf0475 0x6140974ab38b2a 0x2ade2ae84ec956b) (w 0x2ae62a4855b0881 0x2aee21384530851 0x8ea3c1c7550f05 0x221c3e54abd849a)) (q (w 0x244c4c1801e957f 0x157c30b86e89307 0x2b0e42387d09583 0x2b1e1778ac5903e) (w 0x295c2d64ac989c2 0x2b3620785049597 0xfa42ad80f709e5 0x2b46170801e959f))) (q (q (w 0xc32569c37f05f5 0xe8c11d4ad583ca 0x29f653e889095af 0x29941dd4ad98772) (w 0x2b2e56584e495b7 0x1a9a56ec847103d 0xf7c54f4adf8e1e 0x2b863508504953f)) (q (w 0x2b8e0da81b70439 0x2132572c6070dd1 0x1adc37b4ae79126 0x2bae350830a95d3) (w 0x1382576c54b0881 0x1eec1164aef8d26 0x6442c485ba95e3 0x2a5654a889095e7)))))) (q (q (q (q (q (w 0x195a57ac557155d 0x2b441854af788fe 0x14a257cc1ed0822 0x176a57dc4d30286) (w 0x2aaa57ec763109a 0x2822555c1970b12 0xe7427d4aff94fa 0x2c063b188231122)) (q (w 0x2c0e0db81b90615 0x172a569c2d915a5 0x2c1e01e8b058076 0x285a525ca4b1111) (w 0x14743514a179572 0x2c2608384f29573 0x110400f855b07d2 0x2c2e50b84cb099a))) (q (q (w 0x13ba544c55b1511 0x181c2e44b0d87de 0x2c460bc83ba961f 0x171a589c52b0da1) (w 0x114e2298b1588ae 0x2c5e19183171189 0x2c664ab871b1339 0xedc58dca391109)) (q (w 0x1f2c44387a8963b 0x2c8607d8136963f 0x5b423e85250b31 0xfbc2e54b2382ea) (w 0x2c9e2658440964b 0x7a594c6c50d45 0x156c26684f3020e 0x1a4c1764a17942e)))) (q (q (q (w 0xf7c2048b0a9657 0x235c596c05b036e 0x2cc62ac8a72965f 0x18e42188a4110c5) (w 0x6f42e448638712 0x2cd643e88269667 0x1c1259bc4f9112e 0x21ec3a44b398d76)) (q (w 0x2cf600687b71677 0x181c59fc3e50b8d 0x172c12b86249683 0x95c1104b438b8e) (w 0x8ea5a2c62504a2 0x21f43d54b4786fa 0x2d1a5a5c86d1693 0x2cec4034b4786da))) (q (q (w 0x16aa59dc431001a 0x1a6c3864b4d94be 0x2d464ff86d0969f 0xbf25a9c3f91685) (w 0x15ac27c4b5585b2 0x2d6630385c696af 0x2d0626d8b410d99 0x14a25adc1410a51)) (q (w 0x171a5aec1410a96 0x18742e44b5f8c3a 0xdbc1c0823a96c3 0x2bb62af8aec86df) (w 0x7c311803d08c5 0x4fc06a84410476 0xdbc0b1815f0282 0x1af457d40d595da))))) (q (q (q (q (w 0x24c0478441003e 0x61c576caed01aa 0x2d8e52286f695f7 0x36a3a9c7550ea5) (w 0x1b04351475585ba 0xe84129823a96cb 0xb644f582fd05f6 0x2da607a801e96cf)) (q (w 0x2c5c16c82fb020a 0x2dae1a8835b118a 0x16925b6c2df0d45 0xc225b7c89b14be) (w 0x27ec4414b71872e 0x1b3432d86f296e7 0x20f444188970b4a 0x208c41387630eb2))) (q (q (w 0x15ac358853509f2 0x1c6c39388df11ba 0x211c4154b75897e 0x2dae5b586d296ef) (w 0x220c26d83e516b2 0x14d425f83df102e 0x2dee03d842a96f3 0x2de43b1882309f1)) (q (w 0x2dd446384bf16f3 0x1fcc1f34b7d87f6 0x10c44018b7f8e86 0x1b0422084431703) (w 0x235446b83ab0e1a 0x136c26f802d1192 0xf7c44487591036 0x14d425f84090bce)))) (q (q (q (w 0x15a459788cd11ba 0x2e0e20688cf0aca 0x1a8a5b5c1b716d5 0x110426986c10606) (w 0xfc1f586ab003e 0x2e0c5b58b0f16b2 0x237439d853516fa 0x16c0db859b07be)) (q (w 0x231c20488d70bca 0x103446788d916ea 0x2c3e1fd8b2f119a 0x5e444f81f115d9) (w 0x16942d3848b092a 0x235c02d81b707be 0x2bb646788df0ad6 0x1bda5b5c0f515a5))) (q (q (w 0xc2435183850d5e 0x5725bec2e101ae 0x1abc0bc86a301b2 0xc225c1c6f70772) (w 0xb845be8b83070a 0x5dc0c380ae96fb 0x171a5c1c13d02ba 0x1a8c1f28b858daa)) (q (w 0x2e0c06e80d709c2 0x1f941708b7d060a 0x225c4118763102e 0x237c27c88270eb2) (w 0x235c1b784bf0e1e 0x1a8a5bec29f036e 0x1b5422081610a4e 0x172c2e3861d0072))))))) (q (q (q (q (q (q (w 0xf7c1818b0707e6 0xb7c11d4b0791ae 0x2e1e0828ad29707 0x2df400f8b070d55) (w 0x7b40f888c306de 0x1d8c41e8aed0a56 0x237c2b584f91046 0x2dd44638b0f0e1e)) (q (w 0x16c0db83df11b2 0x12fc20488d70bca 0x2cbc466840d119e 0xecc4f64aed87f6) (w 0x220c44b85a70da2 0x209c3b18759107a 0x14d4583c4f91046 0x237c46e856b0d62))) (q (q (w 0x1cc438b8723118e 0x103446784bf15da 0x2bb659788cd07f6 0x14d435884bf160d) (w 0x33e0678138960f 0x2374583840d119d 0x1c5c39188c711be 0x2cbc46683fb0e62)) (q (w 0xdba587caed0ac6 0x3740bc845f03e2 0x205c41e84df0b4e 0x149427c88230ec6) (w 0x166c1ef870f0b32 0x11f42b188d7036e 0x103446784bf15da 0x117e1fd8b2f119a)))) (q (q (q (w 0x2372292c1bd0b95 0x16c0db845f16f2 0x12fc57685630bca 0x10344678b75118e) (w 0x2cbc4668b0f11b2 0x1a3c270445f87f6 0x1a8c18186aa961f 0x10342cc85210d7a)) (q (w 0x117c29a88dd0e1e 0x17942cd8aed08fa 0x1a8a22fcb2f119a 0x16642908aed8d7a) (w 0x2d665ac86cc965f 0x172a22fc45f0d49 0x1ac43684b7587ca 0x2df60de82ee96f3))) (q (q (w 0xeda4ffc9ff0b59 0x169a5c4c5a714c2 0x22243664a5b94b6 0x2e2e26f881b0eb2) (w 0x29961768a65076d 0x19fc23b861b0881 0x286a5c6c3df0d0a 0x2d442d34b8f81d2)) (q (w 0x1a14128867c96a3 0x2e4e52185a69723 0x1b3a5cac6c30475 0xd6c1dd8b979636) (w 0x2e6e30586ce9733 0xeea5cec1871151 0xbaa5cfc685050a 0x1f9c3ab87cb1666))))) (q (q (q (q (w 0xd6c5cc83bb0c0e 0x1e3e3af878e9667 0xf4c1e883750735 0x16aa5d1c1891743) (w 0x29ac4444ba5892a 0xf9436684e5174f 0x2ea62e485cb0c0e 0x1b445d5c68b09bd)) (q (w 0x1d643ae8889103e 0x323e6c7cd0fa2 0x137a5d6c74b0e92 0x222434987591036) (w 0x2ebe3e686d105da 0x173a5d8c31d0d4d 0x2ed63038bb3837a 0x137c5dbca3516ad))) (q (q (w 0x1a4c26f4bb9897e 0x2eee3e5881905de 0x2ef613c8271079d 0x49a5dfc13f02e1) (w 0x133c5944bc180d2 0x3a41ad8bae9653 0x219e3de88669787 0x2f1624586070d01)) (q (w 0xee25e3c44d0d99 0x216c3064bc9850a 0x2f2e21888030e86 0xc225b4c03b16d1) (w 0x2f360db81f11706 0xbe25e7c0dd09c9 0x279c3d54bd185b2 0x1ec63af87b08f57)))) (q (q (q (w 0x7a411d49e78412 0xf2c1c286f497a7 0x57a5eac2850cba 0x1d7c3e94bd7827e) (w 0x1f4e59e822c8ebf 0x2f4259ec6070d99 0x3a45dd4bd983a6 0x13940de8b7497b7)) (q (w 0x2dd6074881917b6 0x1f3634687cd05d9 0x2f0e5e1835b01d2 0x8b25edc91f123a) (w 0x1a4c5c54bdd8f6e 0x201c2184bdf8d1a 0xdec1b5823a97c3 0x2f8e58d86d286d7))) (q (q (w 0x221426d868b0da1 0x21ba5f2c7571032 0x2f9e421886f90e2 0x1c325f4c5ad0ce6) (w 0x1c5c4ec4beb8ac6 0x1c8c4ed4bed8e1e 0xbfa5f6cbed13c2 0x2d6a5f7caaf0d36)) (q (w 0x1e1a5f8c6c10b1e 0xbba5f9c7cb110e 0x2fd63e5881915de 0xbba5fbc25305f5) (w 0xcbc3534bf981d2 0x2ff6048825e97f7 0x1b9a5ffc31717a1 0xc5c4f54c018c3e)))))) (q (q (q (q (q (w 0x301630f85c89807 0x1bda603c3e509c1 0x29543c34c098d1a 0x1d0c3a0800c9817) (w 0x303609e81708e87 0x137a607c3970795 0xeea608c7571032 0x2da417d4c138fce)) (q (w 0xb6418b836b17fe 0x305618b86aa96d3 0x1e2c60bc8710f59 0x280c09482031833) (w 0x10c4403874b0e92 0x102422084431837 0x1c2c3608bed053e 0x15a42b289e10e1a))) (q (q (w 0x13e45ab810f0ac6 0x76c1fd83df09fa 0x24544e889cf0bce 0x1d0260ec17f130a) (w 0x14cc3a0c00d16fe 0x2dfe0318067021e 0x48a60fc10f0e81 0x2eec5fa812916fe)) (q (w 0x20943b187570f0a 0x259c0bf8c1d1046 0x7b418e8305126a 0x3a425f8985122a) (w 0x2eee50784fc96ff 0x61c351852302e1 0x110400f84d30286 0x1a445d840907e6)))) (q (q (q (w 0x20643ab87870252 0x17241f2845b09c2 0xc1418189350b96 0x6dc1ef817f03da) (w 0x12fc4e885e500b6 0x253c5bf81bd01d2 0x117c20689ab182a 0x2fd618e896696ff)) (q (w 0x19c60f4b7f96fe 0x4a409184e100c6 0x3a425f8785102e 0x1aaa60ec53302fe) (w 0x15ac5834b7f96fe 0x307e3af8bf8960f 0x308616c831714a5 0x2faa5cac6051729))) (q (q (w 0x211436885a70d5e 0x1fb43ab875d110a 0x296a422c3bb0fce 0x2d0252dc4bf0a6a) (w 0x2d625a0c819110a 0x4440284b5987d6 0x384073800d1406 0x22243ac881b09be)) (q (w 0x1f9c1dc826b16b2 0x8b45a087570eca 0x1d2c3a887490f76 0x110c21888071016) (w 0x1c3435786c10882 0x296c2b185690aca 0x1024422835d06aa 0x252c48e829f0756))))) (q (q (q (q (w 0x24ec4a388e51292 0xf7c38b81ed1842 0x12fc2f285e703b6 0x1d460bf83fb0a6a) (w 0x25443b2c1f116d1 0x6dc1ef875113aa 0x302c091475180b6 0x2da44a847bb89be)) (q (w 0x2da449c4a5b93aa 0x7c452d871b12c2 0x16c1ef8751036e 0xd8453888608ea3) (w 0x9b4235865b0c72 0x1bcc12483390bee 0x169436886cd13da 0x1d6441e8883112e))) (q (q (w 0x2d5c41188270ec6 0x1d44358856b160e 0x12fc29a85d107f6 0x6b40d88bf886c3) (w 0x1b042c7870c8ea3 0xc14220896910c3 0x7643558235063a 0x17241f983eb0812)) (q (w 0x6dc1ef86070b8e 0x2f0c17185e50bce 0x1a8a52dc1ed0a6a 0x7c22082e109a6) (w 0xfcc2ff840907d6 0x6dc1ef85c90b96 0x1abc0de85e500b6 0x296c5ef86cd17f2)))) (q (q (q (w 0x1d643ae88890fa2 0x2ee426f881b103e 0xfec25f836101d2 0xc7435543618a6a) (w 0x14d45e189590ebb 0x117c20686a506c2 0x6dc1ef87649037 0x206c4a089a500b6)) (q (w 0x10345bf86a506c2 0x6dc3b2436188be 0x206e0c983ca8ecb 0x220440fc7d90715) (w 0x18bc3188431100a 0x1a3416986f30dee 0x13841f2852517f2 0x14b43b2893901d2))) (q (q (w 0x179402d83df0a66 0x15ac4b0895f12a6 0x208c3b188170f92 0x2d5c4138759112e) (w 0x2ee252dc3fb097e 0x296c3b2893901d2 0x256451f896112c6 0x1b2402d83fb07be)) (q (w 0x1c8c393845f081a 0x2bec457476586c2 0x16b403485630916 0x1e1c41f81290b4e) (w 0x249c2048b750eae 0x6dc1ef81ed03e2 0x3a40bf85e500b6 0x3a41fd8bb9134a)))))))) (q (q (q (q (q (q (q (w 0x102457d88bc94b7 0x16b403485630916 0x1e1c41f81290b4e 0x7b40f88757126e) (w 0x275425f84df1032 0x6dc1ef8a5b135a 0x3a40bf870f00b6 0x15a4246847494b7)) (q (w 0x2741c6843104da 0x1d2c59187d9100e 0x1d143a481870e8e 0xd4c1c28a03117a) (w 0xeec1dc810f00d2 0x1e1c3f381230252 0x274c0bf859b07f6 0x11d614f89891232))) (q (q (w 0xb5427c85691835 0x13841f2852517f2 0x11d43ab87cb1032 0x30743b1880f1046) (w 0x26240f68937053e 0x76c5f689d31232 0x14cc38786c90bca 0x5fc25f8a5b0a5a)) (q (w 0x1d0223ac3fb01d2 0x43c08887c90ea2 0x9c29983d50246 0x13840bf87850252) (w 0x1d8c25f80e9102e 0x12fc23a8b571046 0x110223aca5b07f6 0x57c255880f8282)))) (q (q (q (w 0x3561b7818701aa 0x1fa4538c87d0f11 0x3525acc1231683 0x2694065801f011e) (w 0x1e2408a812296d3 0x12342d588410eb2 0x1df440384310ada 0x1d143a487470e96)) (q (w 0x1a44578b691406 0x268c07483df00c6 0x1d1e0bf896f11f2 0x5043bec2df069d) (w 0x1b54220823b100f 0x6f42e48b61180a 0x1eb41dc8203070a 0x1e2c3ac875b0fd2))) (q (q (w 0x10243a381290f12 0x7c4493836f053e 0x26944d689a703da 0x14ac299852d08ea) (w 0x6dc1ef80e914b6 0x1c3c2f2805b03b6 0x2cba23ac17f0e46 0x35457d808f15a2)) (q (w 0x122c24a8409114a 0x20f42d385ab0a56 0x2d5c41181f10ec6 0x25244a584bf0ad6) (w 0xfec1ef894112a2 0x179402d81b70b36 0x2e1c00f40d582fe 0x6dc1ef831716d6))))) (q (q (q (q (w 0x1d9423a80d500b6 0x10341b0870f0e46 0x2e4c5ab40d588be 0x1aec38343618ad6) (w 0x1d1e25f8b5688eb 0x1bca3adca391031 0x35435247658d1a 0x18e41c3886681ab)) (q (w 0x1eb637986f704da 0x1a8a51cc40d1319 0x208c5ab84bd170a 0x10742d5883d0ec6) (w 0x26742b583fb0916 0xfac2e34a5b8e1e 0x1af436a844115a3 0x208c5ab84bd0d46))) (q (q (w 0xfec1ef883d0ec6 0x2d86387899d132a 0x22b44ca83df15f5 0x296c5b085ab092a) (w 0x10244c68b2f0ad6 0x166c0f88303081a 0x26742f2805b036e 0x5fc39189970e1e)) (q (w 0x354352872712ae 0x110252dc6ab08be 0x1a8c35e86d714e6 0x10e621c8a1694e7) (w 0x171a50bcb2714e5 0xfbc21c8a170bfe 0xf7c35583030812 0x296c2f2805b036e)))) (q (q (q (w 0xfe42e544398d4a 0x11042698b64942f 0xf7c4ce840907d6 0x296e06a89950bca) (w 0x296c375875d0e75 0x172401f801f05c2 0x166c1ef86070b8e 0x10e4352805b036e)) (q (w 0x2ba52dc6590bca 0xf2c59182bb0902 0xe5c5e683750312 0x16c2cd831d0e36) (w 0x35435284f5132a 0x2bee14f8b9894e7 0x2494539895702fe 0x24fc21c899b03da))) (q (q (w 0x296c22f80d5182a 0x29ce1d5870c94b7 0x1d8c41184f90ac6 0xd6c14f83bb0fca) (w 0x1ac44ce8b1902fe 0x179c52d868b0d5e 0x266c35281ed124a 0x305449f83fb0872)) (q (w 0x4a252dc45f01aa 0x280c3c48b2781ca 0x21043a48759001a 0x11ac3db85ab0e96) (w 0x2ccc14987ad045a 0x27b437983870712 0x264c4b588f50ba2 0x1ac4398895702fe)))))) (q (q (q (q (q (w 0x1d264cb8717133a 0x16ac36782851789 0x1f9441e88830776 0x131c08887488e97) (w 0x224427c84ff0d26 0x15ac3a587631046 0x26740bf835b0d62 0x265c398871712ae)) (q (w 0x1d240f88a5a8e93 0x179c1fd81ed124a 0x305449f845f0bca 0x10e406a899b0d4a) (w 0x57206ac0d51472 0x2cb406a4749827a 0x6dc1ef8b0a8e97 0x1a34368475980b6))) (q (q (w 0x1f2c442876385da 0x1e2641f87578eae 0x1e423d6c7e7076d 0x2b0c176479190fe) (w 0x25843a547b78f1a 0x13fc52185aa8f97 0x280e15f80c49083 0x13ca3e5c75d0f95)) (q (w 0x27443a54a3987f2 0x20fc2d544398872 0x296e1f784ea93a3 0x2b0e493856b126d) (w 0x2c2e26682e10d45 0x3dc596c13d01b5 0x1d62597c4cd05c2 0x3542048c151292)))) (q (q (q (w 0x22343e887628eb3 0x211414f89c88ec7 0x21161b089d50e2e 0xfc4422852b1611) (w 0x2c2c351801f097a 0x1d2c30289a5125e 0x1d643e5817f06b6 0x17941ef83fb036e)) (q (w 0x16c352845f0bce 0xc141818321081a 0x35621c80d50d56 0x35421cc3230d55) (w 0x117e44987a681ab 0x4c23a5c14102b9 0x6140ba4759830a 0x18e40d988668f97))) (q (q (w 0xb9c235826d0d2a 0x17dc124865b06ae 0x1b442d286f313da 0x20f444b88790d9a) (w 0x224c43e88471106 0x2ee441188271056 0x14d435884bf0e8e 0x18e619986aa85cf)) (q (w 0x1a8a413c4c90a05 0xb9a1a5c34d0696 0xd7c36742e78ad6 0x290441c434d8c16) (w 0x15de2bb88458862 0x1c321a1c3430705 0x2ba1d1c6c30746 0x22409b40af84f6))))) (q (q (q (q (w 0x219e14e83ba826f 0x19b2497c1d705f9 0x2c263798a41952a 0x203a599c3170d4d) (w 0x284c0ba81710902 0x160c2da480f87be 0xd431081d896c3 0xfac21585c70b96)) (q (w 0x5e46094b65894e 0x147440c85b5110e 0x12fc35184e10a46 0x7c4ce84d301d2) (w 0xf9420e83f307de 0xc0c5b28b430882 0x103420489ad0d56 0xf7c0db8937053e))) (q (q (w 0x276c4ea85e500b6 0x25a41ad82e30e5e 0x26ec39289e10e66 0x2d960f686a501aa) (w 0x2da62e5845b0b91 0x2d945b5c43911bd 0x2dd660a895096cb 0x18845684b6596ca)) (q (w 0x1c3411d86c10882 0x17941ef81b70746 0x2d9438c89b30bce 0x7c420480d50d4a) (w 0x2dfe01a842a8747 0x171c22b862103b2 0x163c22083eb0b96 0x26cc2f283df036e)))) (q (q (q (w 0x1c641d1840903ee 0xeac06a86a516ca 0xe8e5b28c2116ca 0x24a22f2cb590775) (w 0x1c6406a83a303da 0x5da1d1c6a516ca 0xc220a2c3a1028a 0x1a2437d4b658646)) (q (w 0x1a3c2ed46fb8bb6 0x31a5c3c4fd170b 0x18a43794b93814a 0x2f7e54a8670978b) (w 0x21f444b4beb8de6 0x304e39786a69817 0xb3260dc5c30bd9 0xf441e68277049e))) (q (q (w 0x133c2bc8500983b 0x309626885049847 0x137a22fc45f1045 0x2152411c9ef146a) (w 0x20ae41585e1108e 0x309e1b383750475 0x2132614c5890e11 0x293c27e484d9502)) (q (w 0x221c4274a818bc2 0x30b602d830a9857 0x2a72617c47f0ca9 0x176a618c6330c6a) (w 0x17aa54bc66d152e 0x21f44364c338b86 0x7d2436c8510cda 0x21b42ee4c3584f2))))))) (q (q (q (q (q (q (w 0xc246168c3490db 0x13e261ac5050616 0x176a415c6291056 0x129c2de4c378d12) (w 0x302c42845538aa6 0x224651988909817 0x284a519c6b117d5 0xe6a4a4c93d1292)) (q (w 0x284e1e683d3057a 0x2062429c87110a5 0x2c0c61a4beb9856 0x30d62aa85bc9857) (w 0x30e62bc85450b6d 0xf4261dc07f1641 0xaec1cd4c3d84e2 0xc1a61fc3cd07a6))) (q (q (w 0x4fc1a74c4183e2 0x311631385e89887 0x1b8a623c13f02b9 0x18a44c84c498c22) (w 0x9cc55e4c4b932e 0x313602a85ec957b 0xbec18082db1579 0x1a5c3834c4f87a6)) (q (w 0x314e34f82f898a3 0x3262ac69f05f9 0x160428347538ea6 0x316612885cc98af) (w 0x30f61ca8c3d060d 0x31a62dc0a502e9 0xea456b4c5d8142 0x317e13e830695af)))) (q (q (q (w 0xb644f582790615 0x318653e86f884f3 0x20663368a9b1031 0xbf2631c4110851) (w 0x16042814bf797ee 0x76c1c2830c98cb 0x31a6314866c98cf 0x22164428a9b0cd9)) (q (w 0x2a6e14f829d116d 0x5d23f7c7f10fdd 0x31ae1d3830d04f6 0x58a636c2710619) (w 0x9341654c6f8072 0x2d9e13c8b6698e3 0x31ce44f82a111b1 0x1c1a63ac0a70911))) (q (q (w 0xa844cb4c77972a 0x12cc2144c79915a 0x14c02b80be98f7 0x31fe60586f898fb) (w 0x2b42428c87d10a1 0xda411d487d8c26 0xfec6224ad186ee 0x170c2f44c458de6)) (q (w 0xe5463683d09903 0x208e25f882298db 0x320e45382a112c5 0x2e5263dc41118f5) (w 0x321638587090c86 0x294a643c6091701 0x1a5c2e64c8985b2 0x1c22646c6e11917))))) (q (q (q (q (w 0x323e5ca823b074a 0x313c34d85ff0dc5 0x313e1b983cd05f6 0x2ba502c4871409) (w 0x181436340af80ae 0x195e30086568c0b 0x106a327c6010c9d 0x1804329441b87be)) (q (w 0x194630086508ca7 0x7d226ac3e109a9 0x180432a41f5836e 0x18962ff86248cab) (w 0x2bda0ecc1b503b1 0xc5464446c78c02 0x2af60da8abc95ef 0x183a300c601185d))) (q (q (w 0x17dc306460f8bee 0x7860d781e08c1b 0xb5a0f1c1af03c5 0xf541f342d78362) (w 0x100e1eb840287cf 0x1702202c3d70809 0x6b40e245c18bf6 0x71e0d681c6838b)) (q (w 0x2e32617c3210d55 0x17fc5a24b8d846a 0x203e0c5880e968b 0x2be2648c193187d) (w 0x17dc6434af987be 0x30c62fc8c30990f 0x323a7c74f0019 0x1d3400647458e8a)))) (q (q (q (w 0x1463b08050801b 0x34a3a6c77701a5 0x1ecc11640d38ef2 0x1dde3da822c8ec3) (w 0x9ba116c7b90459 0x1f1416b426f8f7e 0xb5e3e382d68ef3 0x10c23d9c8030861)) (q (w 0x202421847b5900a 0x1efe40584308f73 0x145a218c80d0861 0x20c428b47c5905e) (w 0x170642585c08a2f 0x1a523e3c8770d29 0x224c028469590f2 0x9be449826e80a3))) (q (q (w 0x1d323e2c8930f89 0x221c28b474d910e 0x1f1e44387c68a2f 0x1e323b9c8710ee5) (w 0x1fc43ba478d908e 0x34e3f880d28eeb 0x1eca3b0c87f0ec1 0x22043ce47b390fe)) (q (w 0x1d1644087448f3b 0x1ed23bbc8810eed 0x21ec3cf47b59102 0x1e8e43d87a28f3f) (w 0x1ff23f8c87b0fe9 0x21ec3bc47f590f6 0x170643d85c08ef3 0x323fbc8650fed)))))) (q (q (q (q (q (w 0x2194116400d90ca 0x1ee643287b8845b 0x1dba3b5c83b0ed5 0x20ec3cb476f9076) (w 0x1fe641d87f88f2f 0x20523fec83b0ffd 0x20ec41b47ff9076 0x1d3e41d874e9007)) (q (w 0x1f823dfc83b0f7d 0x1f8c3b847e18fc6 0x1db63f1876c8ee3 0x7a3cdc7e30f35) (w 0xf8400f443b8876 0xf761ee801e87c3 0x7a3f1c8ef003d 0xf7c00f480592f6))) (q (q (w 0xf8e1f1801e87bf 0x7a21ac435003d 0x248c00f443f887e 0x202e4b6801e9013) (w 0x7a406c955003d 0x262c00f4815930e 0x20c64bf801e905f 0x7a41bc971003d)) (q (w 0x232c00f483b92f2 0x212e4ba801e908f 0x7a432c93d003d 0x74220401f9156) (w 0x21c64798440803b 0x110200ac0150881 0x242c43840198032 0x6ae0d587e28883)))) (q (q (q (w 0xf8a3f1c9091009 0xc6455443e38376 0x17060d985c0900b 0x202a404c8e31011) (w 0x23ac406480b91ee 0x205648b8814901b 0x20c2417c91b105d 0x23ec41b4831921e)) (q (w 0x20ee481883a906f 0x212a423c8c1108d 0x239c432484b91fe 0x7e450801e90cb) (w 0x321a438cbcd0619 0x1cc63d487787aa 0xb5416987d290f3 0xbc417681c110f7))) (q (q (w 0x6400e898290ff 0x10aa440c9cd002a 0x1f9a443c4b307e6 0x7b42f648938eae) (w 0x22ae12d86e49143 0x232e0e782dd05f9 0x2512477cad70611 0x17aa479c94b0c52)) (q (w 0x248e31d890b83da 0x12541058b4b0ce5 0xf4249ec2a100d2 0x130459d4955872a) (w 0x2bbc176496d8986 0x2ac24b8cabf14aa 0x25d637486e504a2 0x1f4a3e6c7cd175d))))) (q (q (q (q (w 0x1c223e9c1dd03be 0xabc11d49798d76 0xe141e5497b8576 0x261e2b38ae892ff) (w 0x262e24684910861 0x19ca554c6990a09 0x310a548c5ad1522 0x1bc42d54ab185b6)) (q (w 0xa7c1dd46f18ce2 0x17dc2fc866c95d3 0x6bc0d6820495df 0x16342678b5c9697) (w 0x1e3c4394b5d8d7a 0x2f3626880da975f 0x31ee07a813d05ba 0x244c4e6897b1171))) (q (q (w 0x212443986f0990f 0x454006877e8de3 0x1efc42e860e801b 0x324e52285a68eff) (w 0x32562968567130e 0x325e16c831116e1 0x326629685670b4d 0xd961b2822d0fad)) (q (w 0x14023ebc187114d 0x102c2114c9b8b2a 0x327e08484ec993b 0x27e2650c45d0dc9) (w 0x163444049f9880e 0x744064ca38b26 0x20ba652c0150032 0x20be4ea80150032)))) (q (q (q (w 0x329e047807b0191 0x3172654c71512f1 0xe7c1e74c5d80de 0x32b631485da9957) (w 0x32be1cb83110795 0x4a2658c4910b59 0x14d42d641ff83fe 0x17f436789ce9967)) (q (w 0xe6439b4cb58bee 0x13b265bc3d30796 0x17f43664cb981ba 0x32f62c985069977) (w 0x260a65fc6b50da1 0x1bd2660cca718ba 0xbfa133c26504ce 0x1c7c6554cc385b2))) (q (q (w 0xa9c3b087c09957 0x12643d98810854f 0xb6418882fa998b 0x2ce63888b38998f) (w 0x2f72664c3ab12f1 0x32ea19ec33d0ef2 0x90436947798bee 0x332e1aa8cbe9977)) (q (w 0x333603380e70251 0x176a028c0510f09 0x331a667c46d08e2 0x16544f04cd186e6) (w 0xc441b98bd099a7 0x20d4070853e86e7 0x33565f087b9175a 0x1bca66bc69b0dc9))))))))) (q (q (q (q (q (q (q (q (w 0x1bda66cc5fd0bf2 0x17a266dc3870d72 0x12dc2124cdd881a 0x16ac23586f299bf) (w 0xe1c1db4ce18ada 0x339601f83dc99c7 0x137a673c1f1061d 0x32ea068c0e101a2)) (q (w 0x18ec39f4cbb8486 0x82a674c7090e1a 0x3382675c1291832 0x6d46724ced8d12) (w 0x33be2b1850699cb 0x33ba4b0c9611949 0x1ae437a4ca587f6 0xdf430c8a7699e3))) (q (q (w 0x29c25280c486fb 0x33d600e83de99e7 0x27ce222844913e5 0x62464282bd079d) (w 0x2f8267bc71f073e 0x1afc6214cf98fea 0x338e1aa8ce299f7 0x33f6143829315e1)) (q (w 0x33fe31f81f10bd5 0x20da1bec71106f9 0x269400e80150032 0x33060c38cc0934b) (w 0x2de21c6c7dd0719 0x1a5c3864d0186a2 0x34160ed82069a07 0xeda66dccdb1539)))) (q (q (q (w 0x4a2683ca710fd2 0x31841dc4d099682 0x157c2a5888098c3 0x34363c78ccc9a17) (w 0x31da687c6bf0dcd 0x1c7c15e82b10726 0xdc40848cc698ef 0x344650e86f6998f)) (q (w 0x1bca689c6bd1101 0x18f44404d158c4e 0x346620684289a2f 0x346e24e84a91101) (w 0x1b8a58ecb1d16f1 0x324c4f64d1d8d7e 0x342668483b89927 0x339268fc6b116a1))) (q (q (w 0x1a5c2f54d218032 0x1c5c31d87051a47 0x1c1434b85e89a4b 0x1c5c692863b01aa) (w 0x349e1d68c849a4b 0x1efa694cb97076d 0x2f82695c56d0ace 0x1382696c56d0ace)) (q (w 0x744174d2f94aa 0x16544ce482f93aa 0x298653085a693ab 0x34c62c6859312c1) (w 0x49a699c70f14ed 0x169a60cc2091832 0x124c2d64d358a6a 0xaf4158823a9a6f))))) (q (q (q (q (w 0x34e64f485aa857b 0x1a742f64d3b8252 0x37469d4d3d8a12 0x101c2078cf49a7f) (w 0x350615980c499eb 0x272400e80191061 0x351607c83de9a87 0x351e25583ed0855)) (q (w 0xd743058be30775 0x352658d83ba97c7 0xf7c0dc8aed0881 0x1ec6a34aed87c6) (w 0x10a401b84209a8f 0x353607c84ee9a97 0x353e2d38a5709bd 0x108a650cca11a65))) (q (q (w 0x1ec1f68d518956 0x1ac457f83b89aa7 0x35562958aae95ff 0xf8228ec51d0c09) (w 0x29143794d5789a2 0x1ac43794a458b4e 0x8ec1d287069ab3 0x356e15f82b3172a)) (q (w 0x357615980a50189 0x357e32183ad0e0d 0x1a126b0c3a71881 0x1c5c3524d5b9ab6) (w 0x359623d86549ac7 0x100a667cccf0b55 0x1fe442e4d67809e 0x176a42ec60d07ce)))) (q (q (q (w 0x11ae667846b08ce 0x17aa667c2990775 0xe8e37585e90746 0x1ab26b4c35b0d9d) (w 0x18443734d6b8e62 0x35be24d85ba9adb 0x1ac45844d718b0e 0x1c643544b098c52)) (q (w 0x35d623e841a9ae7 0x13ca6bbc40d1849 0x226c37c4d798a9e 0x35f643786709af7) (w 0x313263bc63b18ed 0x184c3434c4d80a6 0x360638d86a89aff 0x290e2d38a4309f5))) (q (q (w 0x16c13e85e703e9 0x361638a84749b07 0x20226c3caeb0a09 0x1cc1f04d8980aa) (w 0xa8c24a8be89b17 0x363e31486f89b1b 0x36463388be70b59 0x290a6c9c56314f1)) (q (w 0x172a6cacb510d16 0x122c2124c5598aa 0x27fe4ff86d29b2f 0x11bc31886b91539) (w 0x287427c86f90dee 0x74c2e44d9993f6 0x17142784d9b8c2a 0x36763138c808b8b)))))) (q (q (q (q (q (w 0x3562f480d50bd5 0x17226bdcb771af5 0x170c2e34d9f8b86 0x317e1408c5e9b43) (w 0x13ca6d1c0f51011 0x7cc60d4da587de 0x36a660585dc9b4f 0x2e8a6d5c7230d4d)) (q (w 0x28c26d6c36712f6 0x169a6d7c3790aba 0x170c06a4b6396c6 0x36ce07484de9b63) (w 0x293e27f8a4f0bb5 0x18a45e28a950cd5 0x36de26484ea9b6b 0x309a648cdad1921))) (q (q (w 0xe7c1e6870b04ee 0x24ba6d6cba30312 0x25ec1e5492f820a 0x1c6c3844db98326) (w 0x27ec5738b869b77 0x35f66be878a970f 0x2f626dec4b30d0d 0x4146d14dbf86f6)) (q (w 0x15942628a429b47 0x32ec1dd4dc18a5e 0x12cc2dd4cbb86ba 0x143428984de8b77) (w 0x68c2c185ba8a27 0x170c3514dc38e6a 0x371e39985b69b8b 0x3726275803d09d9)))) (q (q (q (w 0x1b9203ec07d1641 0x189c6d84b2186f2 0x373656282ec9b97 0x16ca6e7c6430e15) (w 0x41c51c4dd18966 0x374e1f784f09473 0x17a26eac1950b69 0x37663238dd78812)) (q (w 0x1c126edc0ad02e9 0x122c2da47058c76 0x33762e18cdc9bbb 0x1c2a6efc6bb1415) (w 0x378e3208de18b0a 0x762579c71d15e5 0x63c0984de584ae 0x2c8638a8b209bcf))) (q (q (w 0x1c2a6f4c5871bb5 0x10342134deb8b12 0x19042cb870a9bdb 0x1aec1bb86e29bdf) (w 0x187c69943778c3e 0x58c018812e9a67 0x1fbc1dd403181f6 0x37ce0c783cc9be3)) (q (w 0xbb26fac4070a09 0x13ba6fbc8750f92 0x379a6fcc4ed08b2 0x37455a4de78662) (w 0x37f614e83b89bf7 0x176a6ffc7190d49 0x1cbc3524c0b9816 0x380e30885c89c03))))) (q (q (q (q (w 0x1382702c18b0b6d 0x381e1ea83d901d2 0xbb2704c2f50b91 0x13245984e0b81ba) (w 0x383e0be8ba49c1b 0x384626480ff156d 0x10aa709c39b0795 0x160c53c4e15893a)) (q (w 0x38662a88da49c2f 0x16e270dc4a70b69 0x16242dc4e1d8966 0x34763088d1c9c3f) (w 0x1892341c2730d05 0x13345864e2184ba 0x38962e185ca9c47 0x1382713c5870b69))) (q (q (w 0x2afc1764dcd9b9a 0x38ae1f784209c53 0x2e6a716c1910b69 0x62c2da4b9b86ba) (w 0x1892718c5551c5f 0x15142944e3384b6 0x38d639286a48a53 0x19ba71bc29f0ce1)) (q (w 0xd6c1754e3990de 0x291e52386f89c77 0x32271ec0ff1545 0x39062588e3f8126) (w 0x390e35d837f1891 0x3916343847b0cfd 0x140a723c3ef1b6d 0x140a724c4cf0b1a)))) (q (q (q (w 0x37942e34e4b899e 0x393634e8de58b96 0x2602727c4b30855 0x3cc7114e518646) (w 0x394e03981349c47 0x394672886ab1301 0x4c26f8c29f1be1 0xeac1874e55833a)) (q (w 0x39661cc830c9caf 0x361a72dc1ed0615 0x4c272ec05300aa 0x22409a4e5f81fe) (w 0xf6c1eb8cac9cc3 0x398e12a81d8995b 0x36a732c1d90b91 0x26220a1c4d30286))) (q (q (w 0x158c35786ed14e6 0x73c5aa46ed8c4e 0x20410e4e678626 0x39ae1ad83b69cd3) (w 0x202a736c07b0845 0x265400c8015003a 0x39be1d28ab0932b 0x141c28184191aad)) (q (w 0x73c16d82f89aaf 0x39c61fe874685b7 0x106a543c2a9150d 0x1084215847f00aa) (w 0x113c28684309ce7 0x14d43588a009ceb 0x39de01f81d89403 0x1a5c2e485c704a6))))))) (q (q (q (q (q (q (w 0x1c8c3088a990dc2 0x39ee19086ac9cf3 0x31d273ec5c31141 0x1ac45224c75893e) (w 0x343a740c5351cff 0x2f92687c23b06de 0x744234e838a6a 0x235e46b80150032)) (q (w 0x3a1624d84a70031 0x8ea743cad708e9 0x1b8412d8e898682 0x546a14e8b8dca) (w 0xc6c18649c99392 0x21ec1764d43815e 0x72c15b821a90f7 0x91c369407980f2))) (q (q (w 0xa0c24386528397 0xd7c0e582ea9d1b 0x30f20e5c9fd157e 0x119c2024c3d8d36) (w 0x6b40d88e3a9d1f 0x3a4619187589c77 0x341c0914e9381ba 0x1a414e8d089a0f)) (q (w 0x3a5660a89109a13 0x30ca74bc4b70855 0x69c0634c3383e2 0x29bc27d4e998972) (w 0x3a6e034812894df 0x6aa72ece5d0269 0x3a7600a8019003a 0x2c3274fc1d31809)))) (q (q (q (w 0x1a745924ea18992 0x3a9631d84749d47 0x1aa263fcc7f0bb9 0x1a64284432b8656) (w 0x158c5e24ea78e1a 0x2f146e589009d53 0x15ac3794dcb8de6 0x17c6cb4eab8d62)) (q (w 0x286e29a8a1a9b2f 0x2c32709c18f1c25 0x38ec4724ead81fe 0x152474e4eaf9d2a) (w 0x2442483c9070ab6 0x3745864e9d863a 0x6c43e384bd05de 0x3a5447281b3035a))) (q (q (w 0x1a92758cabf11ea 0x2afc7574eb38e36 0x3abc75988e89d5f 0x3ac448886b11232) (w 0x1a9438c88fc9d5f 0xa7c1dd817f1d63 0x3ad46b1890c9d6b 0x14ac25e8a5a9d6b)) (q (w 0x24643588b7910ea 0x1f9c0d981b11d6a 0x1d7c44787c906b6 0x239475789111c76) (w 0xc8447088f51d2a 0x3a7674e88e91222 0x3a7445f83231221 0x3abe22b842a9d3b))))) (q (q (q (q (w 0x3a764888e9d0d55 0x244275ac63b0745 0x1f243a84eb78872 0x3ac275cce9511ca) (w 0x1f4456e84df0a6a 0x21d435889190ea2 0x12fc0d981b11d72 0x22fc74a88e501d2)) (q (w 0x3a764888e9d1d6e 0x35b2758c7291415 0x35b61f284db0a56 0x1082658c5331961) (w 0x244275bc3fb0916 0x3a4c45f4eb98d4a 0x6b40d8875105de 0x10923a8ce9511ca))) (q (q (w 0x22fc6b280e9180e 0x36c460d843903e2 0xfec2f8805f1202 0x2b743a38b4b0406) (w 0x1f3c3e889fb182e 0x6bc14f87510f92 0x3a5447284bf035a 0x262a75dc90d1232)) (q (w 0x2e942d5806d0eda 0x1e3452f86b70252 0xbbc3e487d110ea 0x6c445f80e902fe) (w 0x6cc0d680070006 0x239425f890511da 0x24642b5890d1d2a 0x23f439388e91d76)))) (q (q (q (w 0x245438787230e4a 0x18e44888eb91d3a 0x23f44748ebb11c2 0x1c94393870f0e46) (w 0x3a7448a89111d72 0x3a7471a8914800f 0x18e63938bb08367 0x2d5a3b6ce9d122a)) (q (w 0xa7c1014eb987f6 0xbbc27d88e10236 0x28746e5868b185e 0x20f43d8875f13f6) (w 0x6b40d881af1092 0x1db44748e9511ca 0x24642b58723121a 0x3a7448a86a50e1e))) (q (q (w 0x39320d8c1b311fa 0x13ac2158c2f0066 0x122c29583ef09e6 0x3a540d885ab0b4e) (w 0x24642b5800711ea 0x3a7448a86a50e1e 0x23f43b688e902fe 0x10e445f40078366)) (q (w 0x1d7c42b4007800e 0x6ce1968df28363 0x16f2155c2ab1725 0x111c29f476d88f2) (w 0x119c3458b569be7 0xb7c6214e9d99c2 0x1e00389109d77 0x14d4358888f0da1)))))) (q (q (q (q (q (w 0x23f448c875f06b6 0x1cbc38b8751122a 0x3a5447286a50e46 0x3dc56681aa9d7b) (w 0x2de42958aa31b92 0xd6c71d875f111e 0x1c8c38b89151232 0x23e475e88f50992)) (q (w 0x1a9474a88e5000e 0x1cc639886a49c77 0x23e271dce3b11d2 0x241a75ec0070a0a) (w 0x13247238ebd080e 0x6aa483c00711f2 0x369c612842707e6 0x17c402f8901081a))) (q (q (w 0x6bc14f8b4b0406 0x243400388f9035a 0x1e3e78c171c76 0xd6c0d5c5350f99) (w 0x1c61788e0835b 0xf9c3f88d2c800f 0x22fc07484e51b96 0x1b3430486ab0662)) (q (w 0x245447e86b10a6a 0x1c6c39387331232 0x243448288ed0006 0x239448388f51c76) (w 0x2b743e48a1d1d2a 0x23a43af888f0fa2 0x23d2001c6a5000e 0xe00189070ea2)))) (q (q (q (w 0x19fc343847b0cad 0x6be2af86e0800f 0xf2a3a8c3791581 0xc48847f18632) (w 0x22fe72888c88007 0x38822e0c3db0b81 0x381c45f48c988c2 0xdde38a837691c3)) (q (w 0x1d42472c7111d49 0x1c4472147518e56 0x23b62fb8e7491d3 0x328247ac5471419) (w 0x17dc3bf48f98d76 0x23f60bd8d088eff 0x23e2480c29b17c5 0x14e44f948f98e1e))) (q (q (w 0x24cc04388b8920b 0x24cc03a8982920f 0x14b42998430921b 0x2fbc34c85c49223) (w 0xdfc2ae86e50dd2 0x7469045c58212 0x77c0318206922b 0x1d0600187409233)) (q (w 0x137c4f9cac505e1 0x1b84371852b06a2 0x1af42a58aae941b 0x2b1639186a4955f) (w 0x1c225a5c4b50b79 0x283c4f74be38756 0x43c27d4bef8246 0x1c40f5821c984b))))) (q (q (q (q (w 0x43c1fe8b3a9943 0x2cee00189ef09f2 0x15d63da88390ae9 0x142241cc10b1a89) (w 0x14c426d4d09899e 0xc3a987410862 0x14e45e384da9a43 0x1a8a5e3c9fd14aa)) (q (w 0x19243864d458dfa 0x1db63b685b69b97 0x16e2703c5570dcd 0xc32710c4ad0aaa) (w 0x30a271dc3970632 0x90c3bf4e43873e 0x1b42728c66b0ce2 0x5ec6674e7586ba))) (q (q (w 0x9fc12c8e88999f 0x5c4545815b02ba 0x9fe02d850684b3 0x1be2744c0550a0d) (w 0xfc47364bdf97be 0x1adc2b786f29d2b 0x200640084049d4b 0xc2b785711539)) (q (w 0x3afe16989f69d7b 0x13c2760c7131991 0x111c2d34ec38d3a 0xc6184ec58b56) (w 0x21fe001887e9863 0x1d0a3e9c0030fa5 0xc3a247438006 0x25b6001896c8e8b)))) (q (q (q (w 0x2eb23a9c0030ea5 0xc3a74bad8006 0x2bc60018af08e9f 0x2f723dec0030f79) (w 0xc3b04bdd8006 0x1dde00187768ec3 0x32116c0030459 0xc66d400d8006)) (q (w 0x2a760018a9c99b7 0x33f219ec0030679 0xc1534cfd8006 0xd960018364854f) (w 0x366266ac00319a9 0xc43d4d998006 0x1c40f5821e8007 0x266c391899690f7))) (q (q (w 0x18bc31989be9d8f 0x3b2e3918e7a9d93 0x3b3607780fb1305 0x37cc767c7b91069) (w 0x3b463a78af09be7 0x3b4e66282991539 0x8ea485c5c31215 0x1a6c35f830b03ca)) (q (w 0x95c12686809dab 0x3b663a187669daf 0x1d3c3d04edb80da 0x1e8c0f04edd838a) (w 0x15c437c4edf97ba 0x15942968d4e9dc3 0x3b962b586f89dc7 0x1f44c180710269)))))))) (q (q (q (q (q (q (q (w 0x5400c884a80e3 0x19f24d9c9b3003a 0x10c2773c6170952 0x1a442ee4ee98ea6) (w 0x3bb626885029dd7 0x5860b0816502c5 0x58a0b2c69b0dc1 0x2f4a12ec25d04b6)) (q (w 0xc5413c4bd3836e 0x1ecc419853a9ddf 0xbb40158edc8a77 0x1d14541483385d6) (w 0x8b6116838c8e8b 0x2f821c6c31317a1 0x2e0a541c5690aca 0xc341848b8383ca))) (q (q (w 0x2e0c4774ef18642 0x2b5c38648ef861a 0x117422b85b49707 0xfc408184f29de7) (w 0x2f843fa84048207 0x3bde3588a089deb 0x2a7277cc78f0249 0x1d941764efb8c16)) (q (w 0x2e0401782f09dfb 0x3c0603482089dff 0x2002476c75311d9 0x39dc2e348018ea6) (w 0x17fc11a8f038b92 0x15c3e542358c06 0x3ce07981308bff 0x382a301c31b0261)))) (q (q (q (w 0x3bc1ef47cb8d26 0x6660cc812f01f6 0x2a92575caeb0a05 0x28b2552c9fb143a) (w 0xd643de4a2d8112 0x30bc4e64e0b86a6 0xb4c16a87d29e0b 0x3c2629a8bc29e0f)) (q (w 0x3c1435583170469 0x3b640354235939a 0x27360bf83b880d7 0x812614c3ab1851) (w 0x38c3a24ed98fa6 0x3c2e02d85049e0b 0xeea786c62d1539 0x14bc6184f0f85d2))) (q (q (w 0x3c4e0de82f09e23 0x2f12530ca610775 0x1fbc3784f15966e 0x3c6653e83b49e2f) (w 0xb4c1754f1b9dee 0x15b431986f29e3b 0x3c863b0885a9e3f 0x33c22ecc5d9040d)) (q (w 0x3440064cf1870e 0x3c9607087409e47 0x391a793c4b50b69 0x14bc4c54f298aba) (w 0x1d4a795c5a70b56 0x1b3a796c10f0222 0x2a74797c6b506ae 0x3cce3588bc49e63))))) (q (q (q (q (w 0x3cd61ae829b0769 0x39aa79bc98b0b55 0x20d429e4e6b82fe 0x3cee2258f398f72) (w 0x3cf618c839707a1 0x2bc279fc4b50b71 0x5d27a0c389070e 0x30dc5044f43815e)) (q (w 0x2f1e25f8bc69e8b 0x17827a3c41f0b9d 0x1a242ee4f4983b6 0x3d363148bc51e97) (w 0xd8e3b087d506c5 0x24423eac5371a6d 0x9b42ee4d37891a 0xb845964f4f84d2))) (q (q (w 0x397e0cd8e5e965b 0x2eb26fec1811bf9 0x4440924f5181d6 0x13c1044f5380c6) (w 0x19c27aac4050092 0x3b027abc47108d2 0x100427e4ec18b12 0x7d27accf2d0ea6)) (q (w 0xeac0ba805704f6 0x3b827adc18b1cae 0x1ca457a4ee19e82 0x3d6e2c48f5a95eb) (w 0x15c427c846f1ab1 0x3d7e25a84249ebb 0x78a7b0ce8f09f1 0x3d8e103820b04c6)))) (q (q (q (w 0x81a7b2c0690415 0x43c3a04f67809e 0x1bca7b4c3d70222 0x1d027b5c6e70d5e) (w 0x3dbe0878f6d87aa 0x1d027b8c44b0e81 0x9c5c04f73804e 0x3dd627e812508da)) (q (w 0x3dd27bbc13f02d9 0x138422589ef0a26 0x257a289c4bf09be 0x3dd62fb85fd1ad2) (w 0x321216bc74f05ad 0x3022642ccf706ea 0x2ef41874cf78766 0x8d439683cf12ea))) (q (q (w 0x3de63f0838a977b 0x3dee32483ad08e9 0x1a1a7bec1911519 0xc545694f7f8c22) (w 0xc6c72c4ad381fa 0x1e843fc83e69cb3 0x3e0634f830e8f43 0x2e043c180010225)) (q (w 0x14b422588bf1222 0xc6c1cc83088227 0x2c8635d8b209f07 0x319e7a68c671b1d) (w 0x8ea7c2c1f30bd9 0xc2c1c78395036e 0x82a7c3c2350612 0x21d2015c0230056)))))) (q (q (q (q (q (w 0x19aa7c4c5fd0bf6 0x2f727c5c46708de 0xd6417842898512 0x3ac7824f8d837e) (w 0x22fc3a24f05917e 0x2ef666b8bbc9f1f 0x1d1266bc3970799 0x1723a2c04d01d6)) (q (w 0xce437b4f918142 0x7043a04f938d72 0x137c7b884e08e83 0x20d43fb83e69ee3) (w 0x2f723fbc44b0a7a 0x183a41ac2970516 0x14c45f04f95889e 0xa541444f978a72))) (q (q (w 0xd641a98ed88513 0x98c0358206852b 0x22fc5d68bdd0512 0xa261ab8f1c80d7) (w 0x1d1645f80cd0e89 0x22fc3e9806b0409 0x1d163a284f880d7 0x258a066c0cd1f1d)) (q (w 0x1c326efc9671bbe 0x3df276cc175090e 0x1247b34f1d8aae 0x12c02282069ecf) (w 0x398a103cf6709fa 0x3df62e68f678072 0xc1a654c3991951 0x171a7ccc1b9036e)))) (q (q (q (w 0x187c0ec4f9b8d2e 0x3e7e14f86729f3b 0x8ea1c9c2350725 0x8d41cd423b846a) (w 0x2d4e11a8b528737 0x2d9a438c23510e1 0x8d45d14b67846a 0xdbe11a836e9747)) (q (w 0x2d0a1b5c23506d5 0x8d46134b43846a 0x203e11a880e984f 0x284a5d0c2351741) (w 0x8d455e4a13846a 0x2b5e11a8ad6957b 0x2d1a568c23515a1 0x8d46474b47846a))) (q (q (w 0x5611a8014991f 0x25d261fc235187d 0x8d44bd4975846a 0x6611a801892f7) (w 0xaf200ec2350039 0x8d46ad42bd846a 0x31de11a8c769ab7 0x36e267ac23519e9)) (q (w 0x8d46484db9846a 0x36b611a8dac9923 0x3a1a745c2351d15 0x8d45434e87846a) (w 0x3a1611a8e84950f 0x962687c2351a1d 0x8d47094259846a 0x245611a89149c27))))) (q (q (q (q (w 0x2e0a778c2351de1 0x8d45e94b83846a 0x23be11a88ee97a7 0x273a11ac2351da9) (w 0x9243064ed58ef2 0x3e8e00a88649f43 0x205262fcc5f1705 0x3a1400a8fa5803a)) (q (w 0x1f5a7d3c4a70936 0x32c45c047d78312 0x2e5475d4fa987aa 0x32dc15482b5150e) (w 0x3e8a65bc189073e 0xe4a7d1c01d0032 0x3eae1e683d3056a 0x3eb60e686150b9d))) (q (q (w 0x1c22477c3ab11dd 0x3ebe1d58a530d36 0xe6c7d8ca870795 0x3ed6437866c9f67) (w 0x3ede00a801d1011 0x3ee61c98a8707a1 0xcb470981cd0441 0xe3e1c78a86865b)) (q (w 0x2552709c3d3079a 0x384c1b48ad1150e 0x25566af8c8e86d3 0x1026afc3ad1b9d) (w 0xd6c3694dcf811e 0x3ef602484fc9f77 0xbaa62ac1cf18a9 0x647d24fbf8d1a)))) (q (q (q (w 0xd645784fa5802a 0x3a44a14fc186a6 0x3efc3684fc391a2 0x3f1616887c69f7f) (w 0x3f1e0dc81b505f9 0x317a7e4c1e70439 0x3a44a54c5f8d76 0x10242124fcb91b2)) (q (w 0x372e1d68dca9f9b 0xdfc7e7c1cf0719 0xd9c1ba8fb89fa3 0x8ea7d5c7211f56) (w 0x8ea7dcc2ad0572 0x58c0ae8091027e 0x62c7d54fd386de 0xe9c1d0823a9f57))) (q (q (w 0x29fa7ebcdbf1fab 0x4fc7d84fd98112 0x4a46cb85aa9f63 0x3f6e2a589609b2f) (w 0x2d1a7eec02f1ee1 0x3b9c371868704ee 0x25827efc6170952 0x278a7f0c58f0b2e)) (q (w 0x50412c4fe393f6 0x7260e4838c84b3 0x79e0f380a900b9 0x1ba21c6c25d0dcd) (w 0x115c2124fe584a6 0x145e35985169fcf 0x3fa62708fdd05dd 0x187c7f5c3810dcd))))))) (q (q (q (q (q (q (w 0x3fbe0748f049fdb 0xae433f4ff1809a 0x3f7417842b98c76 0x3ede00c8fb69fbb) (w 0x3b7601783591db9 0x19c27f4ca551fd1 0x311c11d4ff38c5a 0x1a7c4504c4786de)) (q (w 0x119c2184ff59cb6 0x16ac64c8ec51e5a 0xf5c2b5811901ce 0x3ece09f8fb29fef) (w 0x3fe67d9839b02e1 0x3fee0da8373122d 0x6ce0d9838f07a5 0xe3e07080e70ea5))) (q (q (w 0x1bd21e9c3d51701 0xe9c56a4ffd8c62 0x2f1435b8f389fff 0x18044854f3987fa) (w 0x19741da50019cfa 0x1b3c1a68f410dea 0x16e232ec6b106b6 0x8ea801c7290942)) (q (w 0x3ec2802cfd5177e 0xbc0e24fb1984e 0x4026318866ca00f 0xe9c7ea836f0719) (w 0xe3634b869f061e 0x207a805c6111f35 0xe8455e481f8eee 0x21ee5538ca110f6)))) (q (q (q (w 0x309a553c2bd079d 0x32867098ba10552 0x17aa709c6ab1299 0xf94212500d8c02) (w 0x173c4648040a01f 0x404e1f981d12023 0x1d3a80acbe70ce1 0xa0430050178222)) (q (w 0x3fd472d8a07061a 0x3fdc27c4ff583da 0x12fc5bb8a5f13de 0x3f541b581c89fef) (w 0x7ac489830d074e 0x399c07a81051306 0x5ca0e4ce130d56 0x1c3c51d4e139d1a))) (q (q (w 0x864139830c9477 0x3f3c5a381e5039e 0x3012733c91313ba 0xc4c4a65019839a) (w 0x7260e4901b8642 0x220280ec63f0bd5 0x2e54737501f8a8a 0x19246914e6f8476)) (q (w 0x16f20f4c1e91b96 0x161c4404d238972 0x400e2c39002a043 0x22e2811c58f1101) (w 0x31c45c50258546 0x40a63148c36a04f 0x8ea815c61f0475 0x2d1c16d8c53180a))))) (q (q (q (q (w 0x40b610e822104e2 0xf7411d890d1f91 0x172c60282dd007a 0xb6c1808c5305f2) (w 0xb6e0e7891303ee 0x21ca17ccbad1505 0x2b8c81643018fde 0x99c8044ae3839e)) (q (w 0x3be677c882c98a7 0x21027e4c13b01a5 0x40b62b4848d07fa 0x2712817c5350f75) (w 0x3bea818c95d0e36 0x155400e4efb8c12 0xe7c6dd50338a8a 0x40d60a088809b77))) (q (q (w 0x22042cb864d0e19 0x254281bc6a117e2 0x155c70250399bfe 0x323e6938c8ea077) (w 0x1bea540c4011501 0x20a45bb88531136 0xff42b8863309f2 0x32860d18ca08df7)) (q (w 0x2202693c0f11305 0x155480f503d8c8e 0x184c1f585cea03f 0x408e2cb9022a07f) (w 0x13e2804c28f2011 0x11dc20d504187f6 0x293a821c4270856 0x10c2527c57107fa)))) (q (q (q (w 0x1d7c75f50459e5a 0x8f4147889d153a 0x3f5478d8ef70df6 0x14e41ad84bf070a) (w 0x3952823cbc30a62 0x674038904981de 0x88433d85ce80e3 0x19ee04081d107e6)) (q (w 0x108403a8af90835 0x161c44083eb1c9e 0x12cc33d85b50afa 0x236c5e1852b0316) (w 0x13d4375873900e2 0x277448983af0392 0x19ee7468b4e80e3 0x2d3e0ba8e8d0e19))) (q (q (w 0x412e0e883f30b9d 0x62c529867b02e9 0x2be233dc3ab0b12 0x19ec73e81ed1cd2) (w 0x277c38e88ef039a 0x260a038c91300e2 0x85c727467b827a 0x161c44083eb207e)) (q (w 0x12cc0c585b50afa 0x1092477c3af0e72 0x164055801907d6 0x401202cc983121a) (w 0x1204310841b03d2 0xfcc8258425101e 0x7dc02c800f0102 0x4f40a081751226)))))) (q (q (q (q (q (w 0x16240c583ab02e2 0x7a6253888080b3 0x5c40a080590936 0x1661d585890316) (w 0x23ba50aca1505d9 0x236c5e1852b00b2 0x277427a8071063e 0x2b7428940598392)) (q (w 0x1f243e889fb0f1a 0x23be34e8b4280e3 0x181c2708ba71ad1 0x2be62e585c907ca) (w 0x944b887870249 0x3f547784e4f805e 0x19742b887be9cd3 0x28743f3888f1e66))) (q (q (w 0x19763e48abf0ebe 0x213c5d6802f12e1 0x13dc2b885db1f2e 0x1666178058a097) (w 0x2ad2826c3891dbd 0x236c3e680dd0112 0x26dc784835b0a6a 0x16602c81c913ba)) (q (w 0x15ac5bc8b7313dd 0xc343808a0696e7 0x3632827c1ed1cb6 0x2fcc0914d8d8302) (w 0x30b661683dea0a3 0xbb202ccc2f00b1 0x309c1e5505380e2 0x41567348ad5056a)))) (q (q (q (w 0x3fe615a83c51ff1 0x404a82bc62f1539 0x3ecc0af50138102 0x2a721e2c2b5078a) (w 0x2ba82cc5390a62 0x5c40b682c10b0e 0x2b546138fb10796 0xc640d183971c76)) (q (w 0x164617891312ca 0xcbc1cb9054a0b7 0x26dc47f895b0312 0x25fa82ac05920b6) (w 0x25fe36889ed06a2 0xc644898351196d 0x2874446897e996f 0x37426f881715ba))) (q (q (w 0x66c35884bf026e 0x277c39b856b0586 0x25fe4ee85350b36 0x37465bccb70f99) (w 0x29a44b2818f026e 0x14d42cd88db03ee 0x236c4bf871f13ba 0x72482a81f714d2)) (q (w 0x1fc24bfc05912ca 0x34d41c2835102f2 0x15ac4f682c30da2 0x166c4ef87370d62) (w 0x20fc40b8a1d12ca 0x137c56e888d14aa 0x12fc4ee853501d2 0x3a42cd8cb68fe3))))) (q (q (q (q (w 0x1fc438f89dd0a6a 0x25940e4905512fe 0x3c84306405980b2 0x16661780588fe3) (w 0x1ac4755865b1715 0x20fc2d28535097e 0x137c40b8a55143a 0x25fe2b58535097e)) (q (w 0x32de0be84950b59 0x319a790c48d1701 0x20a45bb88531136 0xc7c51689b69053) (w 0xe945df4a2d91b6 0xd6c6fd87cc977f 0x2244ee85350392 0x3d867b085a49bf7))) (q (q (w 0x259446d8dfb1459 0x854106830c945b 0x184c7d68dbd1faa 0x161c44083eb207e) (w 0x62c4898e1d0afa 0x8360e48bc30a56 0x400410ac3a7061d 0x2a045d64dbd83da)) (q (w 0x293c1878f9703b6 0x36f44e08629208e 0x393c168869105aa 0x260403882f105da) (w 0x2f0c074835b1226 0x275c25f89df0392 0x2be40e88982949f 0x170c6de841105c2)))) (q (q (q (w 0x2a064ef86b11cfa 0x412c0ed8da91789 0xbb41688691061e 0x18a4823865d05e2) (w 0x43c0888a811382 0xd6c4898981149e 0x14e425f86b101d2 0x7244ef8bc30a62)) (q (w 0x30a2106c20d13ae 0x126c25388810d82 0x14ac2c4818b0b72 0x1644db820d1786) (w 0x7244b28a2d13ba 0x7244b28a2d1e12 0x244c5d1420d93ba 0xb0c1d781f714d2))) (q (q (w 0x2a1c1b381b28cbb 0x137c52b85a48367 0x26dc0d48e6086cf 0x236c1d781f714d2) (w 0x3740cd8136945b 0x7dc53489df12fe 0x6ca527c8db075e 0x293c4898aa1031e)) (q (w 0x236c32e89d7145a 0x277402c81f714d2 0x3cf20d9c20d075e 0x83402c81890586) (w 0x244c18c8ca08cbb 0x2202516c20d00b2 0x64c79e4a4f8af6 0x20fc65b88b90582)))))))))) (q (q (q (q (q (q (w 0x26dc29a84df14aa 0x3a432e89d7145a 0x72425f820d0366 0x16473d89dd00b2) (w 0x6ce2c48e0480b3 0x8360da81b70431 0x197620083fd1dd1 0x1f4077887b1305)) (q (w 0x19c209bc185026e 0x346c807487b892a 0x28b6295854b09b6 0xf1252bcabf1fd1) (w 0x166421b854b0136 0x3fe47d98a85090a 0xcb415a82c10782 0x13d40cd807d06f2))) (q (q (w 0xee203ec6eb1226 0x2e02196c1810546 0x138426f80010a66 0x236a1e0ca5514ae) (w 0x29c06343c59fb2 0xbbc1ac81c49503 0x9644404aa185da 0x604531832c84b3)) (q (w 0x3b8c79b4af9892a 0x12fc1ac83b30f7a 0x236c18f83c49703 0x1cb42b589b6878b) (w 0x30a63648965149a 0x1e1c4128fbd0249 0x1e743b44ca18222 0x5ec012806d038a)))) (q (q (q (w 0x1fda0e2c123024a 0x295c27084df0002 0xd640e2878714aa 0x1c425f82ed17f2) (w 0x40d40b841c581d2 0x19441f5838518ea 0x270415584251412 0xfec45c8e7d096a)) (q (w 0x49427e817b00be 0x1e3c4fd8a1d0246 0x275c4ef8821102e 0x3cec26f46518316) (w 0x19443cec4e10ed3 0x12fc0e286518d1a 0x3a44c086c903ee 0x7241e28c290ac6))) (q (q (w 0x277c2b785710e52 0x71602c89b70e26 0x401430f82b717f9 0x22e448384b50556) (w 0x1fde0c5891303ee 0x1946d4c74f1e81 0x5ec15181290772 0x1d7c5fc81bd0fee)) (q (w 0x3734410835106b2 0x3736074898109c2 0x3a41768edd17f1 0x1f4456e87689bf7) (w 0x1f9c3c38dcd1bf6 0x1b240fb84bf14ae 0x30a42b180e91302 0x15c439489d70392))))) (q (q (q (q (w 0x26dc38989df0ade 0xf140e2810f00b2 0x12d4155836e8ed3 0x5ec45c89070fee) (w 0x7dc0de80250252 0x1e723fbc18b1226 0x176c4278dcd94aa 0x1a446de89c10c52)) (q (w 0x71427b876905a2 0x3a44c086c9097e 0x1ca44eb81c9078a 0x1c4c4ef856f0ae2) (w 0x32820e2c059136e 0x15c42b781c51b9a 0x12fc4db871313be 0x16407489810d92))) (q (q (w 0xbe20e2c1c9078a 0x189c53942f99962 0x14cc2ce886f1ca2 0x12fc09187bb0f16) (w 0x158c07489810d92 0x5fc2b285690392 0x275c35d8c29078a 0x7142b589df0e22)) (q (w 0x307c410476980b2 0x16745d684df004a 0x4a46588e511506 0xf043c3883f10d6) (w 0x3a402c86c9097e 0xf062b285690392 0x194c23d847f0851 0x395c10981e503da)))) (q (q (q (w 0x189c1e082d114a6 0x1da4087811114e6 0x277c35d871113ae 0x30a40e2856b02fe) (w 0xf144c080590ac6 0x18bc4018ee0838b 0x3bf2109cf3b0a7a 0x3cec109862f06b2)) (q (w 0x295444d84e10896 0x208c038882516ee 0x84e07484bf13de 0x27046c7904d1e99) (w 0x287427c83fb1cfa 0xd4c40b89fb15ce 0x37ec17684e106b2 0x72407481f7097e))) (q (q (w 0x1cb44b2872913ae 0x1644db871313be 0x4440878981038a 0xff44e043c1878a) (w 0x137c1fd8e7d1e76 0x27ec56e84f909c2 0x260425f87c90fa2 0x373444a476981d2)) (q (w 0x270478a8bc507fa 0xf04168868d1b7a 0x1b2425f82130ed2 0x1ca44eb81c901d2) (w 0x1c4c4ef872d12ca 0xf140e28059136e 0x242c4e043c19302 0x1adc7528bc50c4e)))))) (q (q (w 0x22e44838f5e9217 0xfec7b9812902f6 0x13e41f2810f0222 0x295459a84e10a26) (w 0x227444a88970f1e 0x275c1e0842f1216 0x1cb439489df12ca 0x7dc25f89b70e26)) (w 0xf14074898100b2 0x1e0c1c50392 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51177427936563469212387987540404125700),(3,77380624486822979638263982),(6,3173137230899041058820),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(21,10920940892388331790341),(24,990895282853191813),(40,84929621543246900267909127),(44,9297920179767735935061),(53,3300654586388159879863221498903696558469988356),(56,765078984022701108640138575892),(60,779215655408902277),(62,349852315060683675585503754257653801410647),(87,113260906021007),(102,108099036849946628),(103,155035032051733),(104,12544200348019135275027),(105,130869245464505973024653331),(106,1121527164602957921),(121,959367886438342803),(129,120960574496901),(137,2150175606465360032563103698968582),(155,136351791259801),(161,120408469831827),(162,122058341245070),(176,1004423675800354956),(178,1153060608667254963),(204,7342533808598406987910),(213,4612122914324513988628),(214,4612122914324849532948),(215,1153060609606910157),(216,2941237),(217,140754602959068),(226,636376139828978503962292052053),(227,1315079681447600132),(228,1384500),(229,15385147558008279416877),(236,810742502202318980),(240,1324083581899038726),(241,1324114368627269638),(243,891808944829300871),(244,1117016417277452494),(250,1035923583082487942),(255,84626615338611193600483348),(259,846840451219166216171825692679),(262,101166882300067),(265,95044010363630345244089885302511767556062461053575190),(266,11946811558),(278,4649056922773817245740),(282,9335183005970116976802),(285,102266259734690),(300,5030587293581578030167341638295700),(302,1067474069577007252),(307,1720444884831576111),(311,124825649438156246720233486),(316,12349513903),(319,122060220457095),(324,1387177408666705956),(330,27038962371691805898150786875138827040799370395652),(339,277330607695589446404865884176),(341,7674633757517434462344),(348,77380661380311127124451497),(350,1085473625552068770),(363,19949416080169151068422148),(365,9335169497371063525545),(371,314474552673922235021151223861),(380,3925084980185476510212366126357855331181182980),(384,3023169),(403,101716973527080),(404,16711590057),(405,140754199945369),(406,11806425167262682431505),(414,32038858743756181790359570),(417,9298023808193998979227),(421,124258908332187),(422,14020088513050473570349),(432,38386973855493775927328800),(433,37480611406061045989883948),(434,37480611392548597437677612),(435,29319919527918515348176916),(436,77380587377133458709299360),(437,103915996954786),(439,139100905914530),(441,139101174407332),(443,140204712665261),(446,1148557009375109293),(454,76472933903317947796160660),(455,15089819494548301324294),(457,1148524020670759074),(461,106115691282594),(462,1720444882952806462),(465,1148554810150936802),(480,636376139828978503962359160917),(482,16644382744),(489,3911115110478942609412),(494,887298196832829572),(495,896305396087570564),(496,950348591616016516),(497,124804368744580),(499,178125984538628),(513,1468220762757849094),(514,1468229558850871302),(525,1035945575865442438),(536,15053020595190753755202),(538,923326993851793540),(540,2039961),(541,932334193106534532),(543,986377388634980484),(544,119860593524899),(553,15168315597),(559,2810153),(565,886471457437845056170932953120),(570,1153061709319880894),(618,981902380739747986),(622,12544200349122673803284),(651,126035128804232467466305562),(654,1144052860663341242),(658,15168208933),(660,9224385468831423414426),(669,262472305979671137239970709570),(681,1153060607928934560),(698,311992929976338370547801489474),(699,311992929939422362203222278210),(733,1153054010859307168),(736,26643054691),(738,140754468642997),(748,732894054785826105828500078600),(754,19647258394216945212899348),(767,999903582089322631),(768,1144046262788087982),(769,106113610752148),(770,1144052860663316666),(774,1639371844329504812),(775,1639378441399271468),(786,1135039063399170220),(796,16980582593),(807,1144046262788341966),(808,57450579111341818357726557131720662433519358726262027247336017840847360016404),(809,1080995317645164718),(810,1144046262788145326),(811,1144045712428351662),(814,2150190460839210870385628521054212),(829,136349844816004),(833,77380144857966262831538351),(842,1927607717301207090),(867,1144045712428294318),(886,67627414970435),(888,8762315419703491873508791253598240),(893,38387232159450403762200638),(898,9445881521099398504670),(920,16712081601),(928,188187742376975085190313558022),(929,1751936540138848260),(930,6936816843473529828916664262123541),(931,12618144956902162473030),(932,990895282853150867),(933,990912327162527892),(934,126033542186047456325828627),(935,1823994134176776196),(936,139104395829441),(937,1842008532686258180),(938,945855437886095507),(939,15385147558008749203476),(940,12349284500),(941,2793793),(942,2040001),(943,3547445),(944,1751958533056086060),(945,15790975927630359339028),(946,1720444884026638387),(948,3445802721363423538542530779524864811448311833),(949,3318025),(950,1153045214430617760),(951,3318029),(952,3350799),(953,3481873),(954,3547409),(955,1769972931565568044),(956,208915598762076),(958,1126004373065261210),(959,37480722203628425615786028),(960,3318039),(961,3350807),(964,13023964316573926596628),(966,3514649),(967,3547417),(968,3186971),(969,3219739),(971,3318043),(973,3350817),(974,56494705102122083274512523221138948116),(975,3252517),(976,161083554308100),(977,3252519),(981,2892073),(982,1873533183275270176),(984,3547433),(985,14352044320389790793794),(986,14499618272979467206722),(987,1265544484197122068),(988,14794766178158820032578),(989,27808430166941764950343700),(990,1842030525603495980),(991,14942340130748496445506),(994,124826092304153396034289690),(995,1878068121400131634),(997,1387190604416909365),(998,4612100396326377136148),(1001,2150190453584585897409895756611588),(1002,12987070831176427241489),(1003,10805051408),(1008,3350847),(1009,80273342496875),(1015,3547457),(1016,33853944816841031409844268),(1018,3252551),(1019,381158292817412498868371110347636134281221),(1020,3318085),(1022,3318087),(1023,3318097),(1024,30830486412040401280090116),(1025,3318109),(1026,12953395335),(1027,1126020316118089915),(1028,756685010740740136),(1029,954843394345042004),(1030,864771401797632064),(1031,123708749963454),(1034,1134987379439861884),(1036,12581188425508195205168),(1037,7121298999747529801873),(1039,3910998008641085620268),(1041,3468402264857574031380),(1043,14899929301),(1044,103672178005792858909237342),(1045,2576145825548512402429170057527334),(1047,1144034165945630846),(1048,1080944183911415920),(1049,6247145584145743035067464222392326),(1050,14610330271413866733609),(1051,963850593599782998),(1052,7859209291242790887558),(1053,1035908187637710950),(1056,29319919505397767626555414),(1058,12950091770787864870978),(1059,684627416702812184),(1061,1008886589873487968),(1062,3121511),(1064,3449191),(1065,3481959),(1070,4132561606656395673604),(1072,140203706245310),(1073,172882053839387668386208036979474164097087),(1074,810728206269186100),(1075,11806208974137992675345),(1078,279807698323500495343442067494),(1079,3481969),(1080,127006345199788),(1082,1860053722890649650),(1083,37783101318059662709923844),(1084,1085494518890045575),(1085,111225344864159682556985361),(1086,16175087821),(1087,51177427936563469212387987541813526534),(1088,136354073264332),(1090,14056927951404959334448),(1091,132506251755653),(1096,3137877),(1097,11843372695856515293204),(1104,127008761233577),(1109,9445872513899875238061),(1119,548888),(1124,138554573168781),(1125,828761848581095571),(1131,981897982155882520),(1136,186922681524277),(1138,1148557009375518910),(1140,140204713058485),(1142,269899643983874462136911577092),(1143,1135039061654339780),(1145,8855473082259450224692),(1146,1153060609002791125),(1148,1148557009912176828),(1150,2398355975300804935697),(1152,4612194975767178092576),(1154,14021056788617746849869),(1155,136348636086288),(1157,945861149650418153226983137367),(1158,1116972981131706408),(1160,123314344747336099095494722),(1162,981897982156251301),(1164,89464348038143194538647559),(1169,1148550411634622633),(1175,101167217918085),(1182,279807093712985176152765308945),(1188,1013432525396541492),(1194,77380661420846271945867426),(1200,981897982156210240),(1206,262468981064678267941168398340),(1208,15384967400829514850324),(1210,77380587498732848208527522),(1212,1153061709319749822),(1213,869296994543485073),(1215,38388006967742993730805780),(1217,136349240836228),(1219,1720444883154198590),(1221,123314603042287727034376258),(1226,981901280825409620),(1234,981902380337037398),(1241,1008926177124515936),(1252,1080983771162443888),(1254,11806353092076257017881),(1256,1873550777608962080),(1258,1004420928631717972),(1265,12618036870511105556559),(1266,1139548160517644349),(1267,15975348768584749072392),(1268,2892057),(1269,12752191669),(1270,1720444885033271358),(1271,1540282755446382614),(1272,779213455983067284),(1273,1535760461839237140),(1274,28412966809682178847457288),(1275,11363577188362316300313),(1276,140202162667727),(1277,3383639),(1278,3416445),(1279,37782916796576829731733536),(1280,38388006945224996063715360),(1281,72845455256526777146785932),(1282,131401304367238),(1283,130857387319462),(1284,14093884496544566927422),(1285,1153060609606951132),(1286,5192923331761277002917761473871892),(1287,2810137),(1288,1265563178176757782),(1289,77380144655277889709949088),(1290,846844077627690166491336065044),(1291,124259109470341),(1292,1153061709319864540),(1293,12544348973408069525524),(1294,3383679),(1295,3137917),(1296,15101255887),(1297,117112082432133),(1298,101715093749800),(1299,1148557009912430812),(1300,1157564209166024768),(1301,1157562001754161216),(1302,6896645737863739488716079657295954),(1303,106115221364872),(1304,1148557007965921468),(1305,314474553079809160784370073648),(1306,2810197),(1307,136350247157824),(1308,14765695109),(1309,1148557009912299708),(1310,1157565308677881920),(1311,1157562001888608320),(1312,14130714927699797540912),(1313,29319919527919614859411478),(1314,38387896273767753061204000),(1315,38387453493361538668937248),(1316,17114833145),(1317,3121461),(1318,141295700901952),(1319,9408956494009484296396),(1320,17114267814),(1321,17114267826),(1322,3416405),(1323,8457975279314839592468633763332102),(1324,139104396001476),(1325,14765695186),(1326,127008761372838),(1327,3514721),(1328,29319919527907518755242016),(1329,1445708813008764960),(1330,19647332235247982129446932),(1331,15503909074),(1332,101709120864280),(1333,3449173),(1334,15101255890),(1335,115465033918161135642271766),(1336,3449113),(1337,140204511707358),(1338,101715093651496),(1339,1153061709319864508),(1340,14899929223),(1341,17114521735),(1342,3137857),(1343,12349284488),(1344,7674777876553801015432),(1345,119687567288493311217205314),(1346,104463940657294),(1347,869296994543542434),(1348,14295867540),(1349,122056126701710),(1350,1153054010859290784),(1351,7748516845037847180157902568030270),(1352,500954135271504611083693451522241779335200),(1353,945882303675396962261567692846),(1354,3137905),(1355,279807698323500495343442247728),(1356,1153060609002799292),(1357,1080943079768596521),(1358,262470492037476332793191841836),(1359,968383332164452484),(1360,762659318182941565120581632004),(1361,120960709206164),(1362,15237582613719651237950),(1363,633898145016045481903791554720),(1364,16846086342),(1365,140202833617038),(1366,9150584965790824513662),(1367,140754468692149),(1368,1126004373065261237),(1369,17114521810),(1370,10268868744),(1371,139102516822164),(1372,1017935026519163058),(1373,13758939272),(1374,105015844151461),(1375,3416373),(1376,1153060609002676412),(1377,9371909852130196578344),(1378,16980582641),(1379,1535756613347213332),(1380,25692699239112873404039188),(1381,29319845709414273399390228),(1382,14430126215),(1383,14295867539),(1384,1139516821281816738),(1385,16980025497),(1386,104465954103465),(1387,140200551743650),(1388,1724914395571945504),(1389,1391648023012311072),(1390,3514709),(1391,140204713124024),(1392,14430027955),(1393,1139511872942579848),(1394,1153060607593250925),(1395,3383655),(1396,11806425149670160670752),(1397,122060220596390),(1398,626461136084909589234153734276),(1399,1657386792460812336),(1400,1819512527466643500),(1401,1148550411231821977),(1402,1139548160853287093),(1403,17114243225),(1404,4169401061503622692881),(1405,309521886228293900070409281568),(1406,15237506058024618049606),(1407,314474553079777614144353992736),(1408,15237582613719651172374),(1409,1507491),(1410,124257968496773),(1411,38388006895679902000398401),(1412,314474553079800153585719427120),(1413,137454121820307),(1414,14295908500),(1415,1531278304836354068),(1416,1441240395807162416),(1417,1711489362825265212),(1418,124258841370820),(1419,136901613223960),(1420,9482747966750613733440),(1421,3121473),(1422,38388006873149807692054560),(1423,2531625),(1424,140204712886465),(1425,76775054650753708889211022),(1426,15168348324),(1427,10330415389651463372805),(1428,1017933926738911410),(1429,1387154318989631508),(1430,14094074003),(1431,1745043),(1432,139102516822221),(1433,17181909173),(1434,3449175),(1435,1724930340168548422),(1436,1148557009375576286),(1437,31240779577655527425639675988981227375052806209540),(1438,1711498158918287452),(1439,15839543365),(1440,2629913),(1441,1135039062660972740),(1442,76171182140342292813521032),(1443,1139514621721690274),(1444,3449129),(1445,1153045214430232721),(1446,1932097572764778528),(1447,77078245453459833969164448),(1448,37783433305411993916112928),(1449,9298240001319292731525),(1450,101167217803412),(1451,12618144956902162448454),(1452,1445673074249875476),(1453,1126021967399051474),(1454,16980336855),(1455,139103389196484),(1456,1013430876867526816),(1457,38387896215219308503482400),(1458,136901949800601),(1459,101167217787028),(1460,15168282788),(1461,139654687866904),(1462,137454121795771),(1463,1724931989905834064),(1464,12953518258),(1465,314474552489432276285918773270),(1466,139654687866932),(1467,3514711),(1468,1711437685778513980),(1469,114362363814021),(1470,1387199398496583700),(1471,114362363977861),(1472,2157838287861430990707775815834360728180639118827907825684),(1473,9408965508355497230498),(1474,13208364209916567248966),(1475,124825649627337670324174870),(1476,29319919527907518889558048),(1477,37783433354950489835978772),(1478,77380144857956366622785709),(1479,12544200349122673680409),(1480,1153054011731607725),(1481,7674638264415596716168),(1482,1148555905367113890),(1483,1445724208050831420),(1484,37783433354935644281241632),(1485,14020088513050473668653),(1486,10805075984),(1487,792359005287501326795510612000),(1488,9445602261634255175840),(1489,1153027619828400290),(1490,12987016787982039646225),(1491,3121493),(1492,68310359903299754909147156),(1493,1531291499445788692),(1494,1787965337157812228),(1495,3023129),(1496,17181909185),(1497,15839297573),(1498,13154230309),(1499,12581251468754743345222),(1500,38386973855493776128655380),(1501,1265559329550417942),(1502,5192923324204900820964112870949024),(1503,140202632241312),(1504,10330361346455935041553),(1505,4612100396326712680473),(1506,14093884496544566927454),(1507,15385147574503235821645),(1508,1441249191900200992),(1509,277331515939624790701357154348),(1510,968371786755506323),(1511,1531305793096949828),(1512,103366442524836),(1513,1040433780048076967),(1514,63474551769304308966083993069517905969),(1515,990895284665188492),(1516,103366442524845),(1517,475423382946137693177195593753),(1518,1783483730447679532),(1519,314470926191642825358326612016),(1520,14610298737421724516418),(1521,140754603163870),(1522,15385147558010427047996),(1523,3023201),(1524,279807093712985204193264795680),(1525,2941269),(1526,1157562001888608368),(1527,28412966877236173258014740),(1528,140202498285778),(1529,2531609),(1530,1135044007711178816),(1531,828761849185280148),(1532,11363577184513824161817),(1533,140754200043689),(1534,8707709976289488437393),(1535,136901815607460),(1536,1139548159443697837),(1537,16711663797),(1538,139103388934308),(1539,1531332180906229780),(1540,1720444882952634419),(1541,14130701413602044952646),(1542,122058542678163),(1543,869298094524989600),(1544,1878051627853299732),(1545,136905372737720),(1546,2039989),(1547,3481897),(1548,257506036793998641153001570312),(1549,15503769766),(1550,5192891141994123632034088530215056),(1552,17114800309),(1553,123709756727494),(1554,12617996332616565071891),(1555,106115557081250),(1556,9482766000938252165184),(1557,8486470663287348805800),(1558,7342632901535245418628),(1559,2039977),(1560,314470321470415540720478142508),(1561,15973802159),(1562,1153045213625295008),(1563,13208422760010325221446),(1564,1153045214363574432),(1565,101165808427141),(1566,9445863475360981967008),(1567,77378373745326614956474513),(1568,1040435979876712623),(1569,1126004373065261234),(1570,115460939186842482959433799),(1571,76472675441738631538278548),(1572,1153060609606951100),(1573,8855473099851636269140),(1574,127008760733831),(1575,633901771793477300343650123924),(1576,1153061708313157822),(1577,945897415875457571913424764975),(1578,882806694182461588),(1579,140202833797318),(1580,1017921279804940452),(1581,999903582626250897),(1582,936845490254913671),(1583,631425892784817694420610941090),(1584,38387453479834795660148768),(1585,127007552766087),(1586,140202833797330),(1587,945894395663859877741245292638),(1588,111225861386506744800010288),(1589,122058140147872),(1590,1153027619828392096),(1591,8117414159882596286597),(1592,8855301943827497287845),(1593,8855121781692070961176),(1594,1071978770998018193),(1595,9408924972108614082722),(1596,8855391997672062066729),(1597,14429888659),(1598,6494006103054195196039),(1599,314470019275912684102266372134),(1600,15973802182),(1601,8855301925678172479529),(1602,77380661380303427993059490),(1603,1116998822943662096),(1604,17114267829),(1605,138004548583588),(1606,9445872506202152796324),(1607,9445881516150320627874),(1608,1153027619828285585),(1609,38388006895683750760792096),(1610,4685909893919564873760),(1611,1581237),(1612,12987079838376621940768),(1613,140202162667718),(1614,936862535100989575),(1615,120960574963893),(1616,15348082927575582801927),(1617,136354408882380),(1618,14429184071),(1619,936845490254913669),(1620,140204712902849),(1621,9408924951217557602464),(1622,13208440776058102145091),(1623,869298094323663008),(1624,12987016787981436035104),(1625,12987070831176964505632),(1626,208924121587772),(1627,12987016787981905371153),(1628,120960574963733),(1629,114859759342597481028755488),(1630,14430101702),(1631,1711436584052031547),(1632,1117007068609527953),(1633,103366241058964),(1634,277330608654923736974124138512),(1635,14295769269),(1636,140754603188446),(1637,1711436584052072507),(1638,10330559509787811454981),(1639,11806208974138261053457),(1640,139101174407316),(1641,1135029716073300092),(1642,168797668150216573936684183442075429158916),(1643,1153027620096901280),(1644,210015244607582),(1645,519972560299795235629690440237428496515116),(1646,15973802199),(1647,1085476375001964680),(1648,115465402853049207104331808),(1649,11806488233050628382752),(1650,108312969494662),(1651,127006345150639),(1652,5172638446277990141194655717916862),(1653,257506036793989633953746812936),(1654,115465402853036562720612384),(1655,14430027871),(1656,1720444884026400827),(1657,8892262985418631422092),(1658,8043748802220791185540),(1659,115457101669565911605338145),(1660,12064648055249806393410),(1661,1139515171947372722),(1662,14905446628855839596585),(1663,132506655146159),(1664,1711471770773463132),(1665,1148548762098712766),(1666,10921224649951181832200),(1667,19647332235236435579551764),(1668,122060489285830),(1669,139104865722574),(1670,15975263196342934249477),(1671,9335115471767049961634),(1672,1860056473280430142),(1673,1139548711078707404),(1674,1720506457818873950),(1675,9150670559477277343948),(1676,127008023117960),(1677,136355616866513),(1678,1153060609002537147),(1679,38388006895683750760775712),(1680,462804790350056342200316504162916678811652),(1681,9445818456959310102673),(1682,9408961006405741690977),(1683,9150400296215131504772),(1684,37783433354935644885319712),(1685,122408425186410819356295234),(1686,119688342092277903713206338),(1687,1878047779361161236),(1688,1004420928095387712),(1689,1148557009912037549),(1690,12987070831177568526368),(1691,1010193228122421061515146305602),(1692,1265564827913945120),(1693,29319919473846178935898120),(1694,1040453574143295654),(1695,45036065872377583996444680),(1696,72845455265533976401526924),(1697,7600927857560291246223),(1698,9482775003198496850098),(1699,13758505093),(1700,1715907196182986784),(1701,13960265861),(1702,959382182505652371),(1703,29319919527918515347783700),(1704,923346788416626824),(1705,112713230590085),(1706,1153060609606459485),(1707,1040453574143000708),(1708,1720444885033402462),(1709,77380661380312225092485265),(1710,8892267488468502978700),(1711,1153061708514443439),(1712,127005942497455),(1713,17114800369),(1714,1144046262788169902),(1715,1468220762757849127),(1716,14020088513050138124341),(1717,136905372475576),(1718,841875700496606724906189234258),(1719,1153045214564835488),(1720,140752589545632),(1721,140204444491960),(1722,1035950524204638342),(1723,15503909011),(1724,1139534415078654100),(1725,1544804498559189054),(1726,10367579136662780379184),(1727,1153054009718317232),(1728,140204444229816),(1729,131404995559591),(1730,1148557009173881022),(1731,118210789048486),(1732,7342560826347343609896),(1733,7785255666367503343748),(1734,34156139369260889183625233),(1735,14093884491596093440062),(1736,279807698175895011507852148768),(1737,14429511775),(1738,309514329740872988338164072470),(1739,7140101486756447433685257303564308),(1740,4605276765716465124106420426129301742576713772),(1741,132506319233197),(1742,15503769711),(1743,15839584420),(1744,15839584452),(1745,815243901531111464),(1746,14765695124),(1747,15503769735),(1748,2576128482901765028581510140182532),(1749,139104932995256),(1750,9445881505703014105250),(1751,140204712829121),(1752,136905171460193),(1753,12544200348022960726041),(1754,314473646385435442613838397520),(1755,120960709206212),(1756,58337681405932864185581713),(1757,1148555360644874433),(1758,1144046262251045033),(1759,12349513901),(1760,4612122917624860639254),(1761,132506252402881),(1762,137454457340082),(1763,9187491980684071280800),(1764,120960574963845),(1765,1148555359436914863),(1766,69288524561551898551211666176337264660),(1767,7231862348606625349765),(1768,1153054010859307228),(1769,120960574963860),(1770,1013431976714698897),(1771,130857387704527),(1772,140203236540623),(1773,999912929481842848),(1774,1013431976714305617),(1775,77380661285711338512711744),(1776,9445881514501254799550),(1777,9445881516150522241214),(1778,1017921280006226052),(1779,136902150922388),(1780,1013423728363954336),(1781,1153061708313141438),(1782,127008023019656),(1783,1153061708514320574),(1784,15975389310328519335968),(1785,2515281262251981731508037960171586),(1786,14430126287),(1787,36875853429412795251048468),(1788,117112082899092),(1790,11806353092076256960529),(1791,17114800353),(1792,16712081633),(1793,139104396001444),(1794,140752589668572),(1795,1139548160517742780),(1796,1062973769558466741),(1797,15089914069593136472110),(1798,139102651064525),(1799,12987016787982039588881),(1800,139102651064473),(1801,72544367756494956485935258),(1802,132505044287624),(1803,15101255815),(1804,15101239444),(1805,1013431976714674336),(1807,9445881507354093682848),(1808,9445818456959444689056),(1809,14295441555),(1810,15503753380),(1811,1013430876397756576),(1812,1878034033519509524),(1813,14295892166),(1814,1013431976714698905),(1815,123709958095056),(1816,123709957996749),(1817,1135039063399170237),(1818,16980582625),(1819,111225344864159681416273961),(1820,15680241429891399680048),(1821,12953395366),(1822,120960709206169),(1823,7674768869354546274440),(1824,8892253978219376681096),(1825,1153061709118447809),(1826,1153054011597381808),(1827,14765711573),(1828,1794263),(1829,14899962071),(1830,950367285595668612),(1832,61147003104704681136571173945312116802),(1833,101165808427143),(1834,123707407409300),(1835,17114218662),(1836,140200685912217),(1837,127005942497449),(1838,968375085693083783),(1839,117110941876377),(1840,101166412464281),(1841,810740302977540228),(1842,8707881115274284695684),(1843,1116993874805727356),(1844,136900741767330),(1845,96718677692073663508422681),(1846,936857587298738309),(1847,9408686253839297642658),(1848,103367843513969610435764303),(1849,1076486769141743812),(1850,14020088513049064382509),(1851,887308094182588581),(1852,9335174030110164943016),(1853,17181909161),(1854,15503769769),(1855,38388006954232195318513696),(1856,38388006954232195318456352),(1857,15385147560759206117436),(1858,123709689569415),(1859,9445881522748464136354),(1860,122060220211335),(1861,77380587633858430155210914),(1862,131957436235919),(1863,1468229559052197894),(1864,16711360660),(1865,16711360533),(1866,959381083127947397),(1867,132504305672328),(1868,72846082459332233862955144),(1869,10330361346455935025169),(1870,7748752081750438496603893685411872),(1871,139103388999853),(1872,14430150804),(1873,14295916708),(1874,1720444884026613847),(1875,9408911456363406213310),(1876,14094316844858177626215),(1877,14093884498193632993367),(1878,14295908505),(1879,130305886814344),(1880,1139548160853287132),(1881,17114800321),(1882,1148554810352263394),(1883,13154000967),(1884,12618469232568678670418),(1885,137451705696443),(1886,2576128491667288936085707345477676),(1887,11363577188362718978073),(1888,17114833121),(1889,1022438075987951764),(1890,1585320401457225760),(1891,9482747966750479745108),(1892,1080990362929848399),(1893,139104932995241),(1894,136349710721158),(1895,12876304794493026664514),(1896,262463237744553761983627837444),(1897,152464114477142015958780054190553332850734),(1898,208924121587804),(1899,1085498366040055973),(1900,9408965499558397722784),(1901,19948751844240868136501252),(1903,32038674249289998237229062),(1905,29319808824936074953621524),(1906,14093884489946423287870),(1907,1153060609002946765),(1909,13208364209916566986790),(1910,14899929235),(1911,12148138137),(1912,1121500772364001442),(1913,1067476821644779680),(1914,262474119257666047147430658054),(1915,14093884498193834369086),(1916,1544748417559986184),(1917,2535581007852476998544656895000622),(1918,945879281988109298831693619220),(1919,51177427995990032112928328846229807124),(1920,89464347790445215167488017),(1921,1062973768954380456),(1922,3136185196506557620230),(1923,2150190453584401461496005454520324),(1924,4612122914324849532953),(1925,118211594215559),(1926,18777597050402363529304283675741339692),(1927,96716463884617087231197205),(1928,21104030009139818081447655068085469228),(1929,1387199398966370324),(1930,314473646385412919117069566022),(1931,6510967953698156456450646360850464),(1932,1724914395572043824),(1933,314474553079777614144354091056),(1934,1153060609002840217),(1935,14093884496543895789647),(1936,2292174757820739162945699105488900),(1937,6896247072203837819571025601413124),(1938,210472778815035258179799793668),(1939,1013431976714305681),(1940,16980304085),(1941,8276094665860639745236720700375072),(1942,15089828501747556081668),(1943,1711436585125765173),(1944,517249969098023311461261407400700556984364),(1945,14093884498193834369118),(1946,11806479219254303899693),(1947,8276094662233603991441755060322336),(1948,34894767857394245355098865366608072620719158648898),(1949,307041169819187842248950194242),(1951,9445746397716004733073),(1952,14905541226988472623148),(1953,8191282214715092369552),(1954,7748766872050630666602952947974206),(1955,129755728085129),(1956,13208620918393929523270),(1957,13208422760010325221414),(1958,945894393560867997995703713830),(1959,13208337187768711503919),(1960,119989023840511190087385094),(1961,10330568516986596392967),(1962,807226369962101599172454383657),(1963,13577312602189103489072),(1964,8296352310013454361379438493581316),(1965,1148544363917623464),(1966,115465033918169381509677135),(1968,58492969205788484080612352138458841094),(1969,732949363142068955020605325318),(1970,89464347790445215033270289),(1971,98967322140813),(1972,26296940801510896774078468),(1973,945862663279975253389777682526),(1974,342311506039324676),(1975,26296940792479508129169412),(1976,841824919413288674461464182788),(1977,2804215883863232159750),(1978,1711473419906539573),(1979,104466155307150),(1980,1842007436194955310),(1981,1153061709319823535),(1982,8707881124070914588813),(1983,1153060609002700976),(1984,15235268774),(1985,140200686010521),(1986,127008761233543),(1987,106115221569708),(1988,227056332455986),(1989,13577312604388730724423),(1990,11363487112520941248532),(1991,108099036648620036),(1992,891803995416363143),(1993,1720444882952626235),(1994,1639378441399410732),(1995,119688268305299409180672066),(1996,12752191651),(1997,16846258372),(1998,9335119953376042066052),(1999,111225344855152482161532969),(2000,1639371844329504829),(2001,981897982156111924),(2002,1135026966690889852),(2003,1135030815786934396),(2004,58488323989294119146948471849461481476),(2005,9408852893623251181730),(2007,140754602934456),(2008,477902285929774019376743448731),(2010,15680241429891399876656),(2011,981897982156013608),(2012,1085469776657326242),(2013,14020088505352482988085),(2015,114859316620739711664037924),(2016,14905446628856040955950),(2017,8264952076524132671509),(2018,1878099459092267090),(2019,101167217795220),(2020,8782981583767186716637715365003283),(2021,8855247886883912065045),(2022,1040445877025013896),(2023,12617949353),(2024,16980025513),(2025,76472675441733133845823633),(2026,12819202210),(2027,105015709966498),(2028,12349415577),(2029,9335047910078071439424),(2030,462835196014521888904536679894824343715846),(2031,77380587633869975966884002),(2032,1148540514217754688),(2033,15237474528977861886031),(2034,9445872506202152607909),(2035,1067465824917815432),(2037,1139548160517701805),(2038,139104999932077),(2039,382835106928304134),(2040,382845004546236437),(2041,111225344837137533896097839),(2042,1144046262251094185),(2043,8701468188776658409987367395074069),(2045,106115020120188),(2046,14093884496544566591535),(2047,12349464745),(2048,1144046262251012265),(2049,9335137992517053178016),(2050,999894786331918496),(2051,1315089027296460837),(2052,111225861386506744799698991),(2053,139105067212996),(2054,76775645023140105271230630),(2056,76171181955672715442585733),(2057,1135039058835308677),(2058,13023910283276955811888),(2059,122406949266701350246432772),(2060,139103388934313),(2061,12416524340),(2062,1085494518957334694),(2063,136354543149262),(2064,1117016417613070540),(2065,140204377366732),(2066,1116971880008917041),(2067,74961075454363176883257360),(2068,108203546882508916916019270),(2069,1139541010336301218),(2070,34155954870289456265691158),(2071,309514329408786528776199782420),(2072,9482747976646218530880),(2073,123709890871443),(2074,136353267941531),(2075,631424987049845819162869784751),(2076,1121520014354006068),(2077,140754468741342),(2078,9408956501706602660044),(2079,16174915748),(2080,1540340480276619346),(2081,1035945575193837702),(2082,2150158273491163044391430960373764),(2084,123707407409299),(2087,1157565307470413993),(2088,1391629878721429524),(2089,17614035724255409179688622188675645460),(2091,21103786620225480697436294949256937516),(2092,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613086,get4 s2613086 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613086 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a1c7d882350ef9 0x6241e58ad5056a 0x2fba11ac319072e 0x303a217c0e902fe) (w 0x5e40be88b90582 0x16ac0138f208a27 0xc6428941218242 0x20f427081210a27)) (q (w 0x20944fd878f14aa 0x27bc299852d105a 0x1cac1bc882313ae 0x3a44c0842f12ca) (w 0x122c2144121897e 0x1d1c2d5805f07f6 0x1e3c4fd883f0252 0x2a1e410881714aa))) (q (q (w 0x17c24590410851 0x27ec41f81290b56 0x208440b8a550f1e 0x3dca56ac0e9097e) (w 0x16aa607c111021e 0x27ec42484f91d6e 0x303c09487850f1e 0x112c1f28981097e)) (q (w 0x2b5427084df183f 0x2b5625f80e902fe 0xde411a4dfb8242 0x7141e08dfb12ca) (w 0x244c02c81c9078a 0x8d681d89b6838b 0x22021e0c553136d 0x22022a9cd710afa)))) (q (q (q (w 0x11942184e1d8c46 0x18ec77390229c9f 0x344a382c6bb0e0a 0x12b68018eb1095a) (w 0x3ac434386bf1f71 0x12b64898611095a 0x64411a83c10aa5 0x1c2211ac9b711b6)) (q (w 0x154e372836f075a 0x408a689c6bb1226 0x1aec68986e10c3a 0x62c2ab84ac9a27) (w 0xb7c80e823a895b 0x3ac67ea830f0d3e 0xdbc7ea81e5061d 0x187437481650702))) (q (q (w 0x40ec2c3857d1102 0x1642ab81c51226 0x3f744b84eb7936e 0x1f9c76ecabf14aa) (w 0x2eb43ca4ee18776 0xfac7cd86e08f2b 0x33244ef4ee78c3a 0x1382774c5630ad6)) (q (w 0x2b542174c1f983e 0x16475b842f9dd2 0x7260e483c5038a 0x244c18c818906d1) (w 0x7140e4896506d3 0x3cec697405980b2 0x71609187bb0f0e 0x32b202ccc2f00b1))))) (q (q (q (q (w 0x48a0e4c8e117d6 0x4442008b870f0a 0x2ddc44d8ea4878b 0x1b9256ac9ef0426) (w 0x6f481f4d2f86de 0x19ac5f385aa9d6f 0x3c862af8fda97cf 0x3cee0c4839b0799)) (q (w 0x137a68acd1501a9 0x2c8c60d4ac7958e 0x28746334f3d8506 0x66c66b4c6795ce) (w 0x3e6e34885da9ebf 0x231c7d6c3230d4d 0x120c4bc4fb19762 0x1a8a7d9c6bb0e0e))) (q (q (w 0x146428d8709068a 0x1b9430f89610476 0x1aec4758a7711f2 0xc8c463434586de) (w 0x23e63558fb10e4e 0x3a6a5e0c17d1781 0x2e944f48fb182fa 0x28d459d4ba582fa)) (q (w 0x353c66685331ee2 0x3ef607484bf1dc6 0x77435c8f791315 0x2f146c78ea50b4a) (w 0x2b9c50e883f1e9a 0x12fc26f881714aa 0x27ba7bcc6290ad6 0xb4c41a4ef99df2)))) (q (q (q (w 0x1ec43af820b17f2 0x3f6e13e830c906b 0x20043fa81c11069 0x257431380d49fbb) (w 0x1a5c3578bc50de6 0xcec3c8813a9fd3 0xb5406987f305da 0x29542708f7107ce)) (q (w 0x20b4412806700c6 0x3be403885330a5a 0x15ac25f882309f6 0x2cfc27040d381d2) (w 0x3fa444a8a550277 0x15ac25f86970daa 0x34123c8c72312c6 0x20043d88c1b0382))) (q (q (w 0xfec410811d12ba 0x137c6a78f7908ca 0x247c2958f211772 0x15ac074805912a6) (w 0x43c0888639097e 0x36d47b147f391f2 0x2fe43d185a30d1a 0x1ec43af88350252)) (q (w 0xe2a41ac0e90f1e 0x2a3c33686b904c6 0x1f843148bc51e9a 0x2d5c7c589111dea) (w 0x20b442b8873113a 0x14cc2b58953097e 0x1d0441a42638a5a 0x13842998c0f04c6)))))) (q (q (q (q (q (w 0x43c08880e909be 0x254c25f856b01a6 0x3d8408e8fdc84c7 0x3a42b58d4f1ef2) (w 0x12fc5ab810f0222 0x19c0e088348e83 0x3e2c3a089111e5a 0x27ec437883f16ae)) (q (w 0x208440b881d14aa 0x15ac069811104c6 0x3992131c953097e 0x314138838d00f6) (w 0x5342cc84790182 0x5d40b681510282 0xdbc1c083a7014a 0x1fcc13186070dce))) (q (q (w 0x229c3eb80d30f22 0x1a943918963174a 0x247c27a86eb0ad6 0x3a417188eb12a6) (w 0x18e42cd805911f2 0xdbc1d48fb280b3 0x258c6ef8c491e42 0x53635d88eb0d92)) (q (w 0x36c432386490689 0x1b82131c8eb0b86 0x165c7f0861d1e42 0x28fc4b486bb1992) (w 0x16631c86c900b2 0x1641a2ca290d49 0x3f545a38bd880b3 0xc5c60182790e83)))) (q (q (q (w 0x18c2468cd48fc3 0x290c2d58cb11932 0x1e3c07384bf024e 0x27bc4fd883d105a) (w 0x23ac3f047f38ad6 0x16631c80591272 0x16602c863912bd 0x8ea3f0c439118d)) (q (w 0x120c8024a299886 0x2cfe0f88f3c951f 0x39dc63882550189 0x17243258487093e) (w 0x1c8c36c8f211b42 0x2a3c32a4bd98b86 0x2cfe7ea8b3f151f 0x36c43c88bd91fda))) (q (q (w 0x247c5d288a70fae 0x1bac475859b09ea 0x1c8c4b180e905c6 0x25743528c2f0ad6) (w 0x1be23c8c8f90c72 0xf941c284e11122 0x187c34f85cf0612 0xc847349019039a)) (q (w 0x3a42b588eb097e 0x17c448f862911f2 0x1e44352872312c6 0x27aa3c8c63900b2) (w 0x2d1c5ff81d31faa 0x23ac18b82d91ac2 0x18e44ae87911272 0x17c4194891e91f3))))) (q (q (q (q (w 0x24e4562896311f2 0xca631c80590f22 0x39ec48f85f10299 0x28fc4b4826312ba) (w 0x16436486390652 0x94c0ec4059868a 0x98e054823a829b 0x28c422e85191101)) (q (w 0x3ecc3248ad114ee 0xddc1c989791b0a 0x1b640b143299226 0xd162e585c70072) (w 0x236a1bbc2831645 0x1e4602c83938636 0x7cc1708c3b1305 0x23e61cb830d0612))) (q (q (w 0xd161f980fb0689 0x270446d818f11f1 0x172a3c8c0590f22 0x277a47cc5c71f3a) (w 0x1cc4c14a318652 0xfcc0eb85ca947f 0xfac722891497b3 0x17242e386bd057a)) (q (w 0x341668e82bc99ab 0x312468e869719a9 0x19242f54cd58c22 0xfcc0e88e249ac3) (w 0x36d641f85a49b0b 0x3d7a6efc91319a9 0x391602c88db0726 0x3c1426f811309c1)))) (q (q (q (w 0x39c45ab84fb0802 0x319c40b89cb1052 0xe4c39689b7097e 0x3d321c9c72b13ae) (w 0x2532414cae7143a 0xe4e46d839315a6 0x29a4044872d00f9 0x275c1c985f11266)) (q (w 0x39143958a4d1852 0x1e4402c86c911b6 0xe4e0c78c6c80fb 0x377a03ec37900f9) (w 0x1afc3be479180b2 0x15ac5d28c87027e 0x29a613b8c328efb 0x377e3be8557136d))) (q (q (w 0x244c1de8a6912ea 0x40342f643bd81d2 0xf3c1ca830512eb 0x275c2e183bd0312) (w 0x1644e0807d0f22 0x1644e08a310dd6 0xef40c48cd6877b 0x24cc02c8368877b)) (q (w 0xef602c83bd06d3 0x1641de83111299 0x3740c48c4e8f23 0x3a7c79d4a319226) (w 0x1e4402c89130b86 0x1641de894d1382 0x24cc19282da877b 0xc961bc83bc85b7))))))) (q (q (q (q (q (q (w 0xef618781f11451 0x281c11d83770bd9 0xef41bbc2df0606 0x1e462e18f030daa) (w 0x2fe427c868d1889 0x205c3af89fb143a 0x6f41f284e11042 0x1e4430f8c050b8e)) (q (w 0x7dc48984f50b86 0x253407484bf1382 0x16461486c9149a 0x1f41df83c90622) (w 0xf26192872d0e2a 0x6241cb877d0795 0x275c03e894d01d2 0x16439689b70e56))) (q (q (w 0x33423c8c6c9149a 0x321c6574a2981ba 0x2ac2622c8b90326 0x2e9462286bf0722) (w 0x1e44514ca291563 0x1cac4eb8c290792 0x16403e872d136e 0x4844db43c9864a)) (q (w 0x3fd2090c9cb0e5a 0x1cac38a89330632 0xde41e44c4580b2 0x1644e08325188a) (w 0xf264898d04864b 0xf3c1e4877d13ad 0x1df64a680e9072e 0xf244eb8ddf1779)))) (q (q (q (w 0x1df44db8397079e 0x25340c480e91226 0x29da1e4c05900fa 0x277c65490230c3a) (w 0xf321e4c0590792 0x275c1cd8ab1146e 0xdcc4898cd503a6 0xc4402c807d1462)) (q (w 0x3ba451b8cd686e7 0xf2402c831106e6 0x3baa1b4c05906d2 0x225444b8a5710a2) (w 0x1abc18786f303b6 0x168c33543738d36 0x17c43c3886b1f7a 0x1bcc41a889c8793))) (q (q (w 0x1384172868d181e 0xf2452a8edd14ae 0x43c1b986e70c0e 0x14ac29980d30222) (w 0x17c43c88f79077e 0x18a44c089cb097e 0x1b24526872b13ae 0x30a403e894d01d2)) (q (w 0xc941b4872d136e 0x2a1c60f432580b2 0x24cc09085131a9e 0x12fc4a680e9064a) (w 0x30a43648a4d00fa 0x1641b4872d136e 0x48451482da8243 0x1cac4eb8c2900fa))))) (q (q (q (q (w 0x1641b4872d136e 0x4862598f7e80fb 0x3dc203ec37900f9 0x3c4a16dc8e105aa) (w 0x2fcc17843258ebe 0xae630c82b886d3 0xdce11d8bd31ac1 0x25921dfc3eb16bd)) (q (w 0xef202cc05900fa 0x186411d407d9faa 0x1afc67f86e90793 0x8ea289c6e50d2e) (w 0xacc5c943a5874a 0x50404c88808cd7 0x342c3bec15d02c6 0x20d603f8a3e8f23))) (q (q (w 0x18f46eb4a29827a 0x28fe60482ee9463 0x353a558cebb0475 0x1a125afc0e902fe) (w 0x3f54187827d04e2 0x191433e4b938476 0x2f4e53e8c08977b 0x1a1a5f9d0231991)) (q (w 0x346c78185c9049a 0x1ba4371854b0d2e 0x9342e44c1f8c22 0x2ef44404c459e06) (w 0x282c2af854b1a36 0xe041b78f030d2e 0x2b144898611183e 0x1af42a586e6977b)))) (q (q (q (w 0x8ec7ea834e983f 0xacc15f81530d3e 0x21406380c1188a 0x60446d88b9014e) (w 0x353c5af888102f2 0x244c29586d70abe 0x346c39489b7129a 0x1bca36bc611183e)) (q (w 0x13843138817143a 0x171c2e483e51dae 0x1b9c34b86af1e06 0x184460f8d1b0dae) (w 0xc2236bc71113be 0x313e1d78117066a 0x2a1434081411a35 0x32a6138827b04fa))) (q (q (w 0x3f5462788db061e 0xe041b78f030d3e 0x244c30884bf0dae 0x16438889df0ad6) (w 0x17236bc729136e 0x5d41ee830500e6 0x11fc2438483027a 0x1e440988ed713e2)) (q (w 0x3c0c2e385c9068a 0x307c68d81851226 0x9c4340405d8c22 0x310c11d86450f23) (w 0x27ba4f8cfd5061e 0x16c0668a2d146a 0x12fc0fa804300e6 0x224451640cd91b6)))))) (q (q (q (q (q (w 0x277c31386c70df2 0x35b43ad8dfc8d8f 0x3b5c15f85cf1172 0x2a2a3adc6110d02) (w 0x121c24186c71452 0x33418783850eb6 0x157c44089f1045e 0x1a5c34f85c30dce)) (q (w 0x12fc60f8d1b00ba 0x3742b589130c22 0x1b5c07488db01d6 0x1ca44db871113be) (w 0xe3202ec059129a 0xdbc7818fd51952 0x61402e86dd0702 0x1b5c06e80e911b6))) (q (q (w 0x2ef44a689130c22 0x2b14499405d958a 0xe1c618405d80ba 0x5d2066c6f70de6) (w 0x2447ea438d9faa 0x58c0188e628d8f 0x1b767c6887e8daf 0x28742b58cf71a9d)) (q (w 0x2b1c25f84df102e 0x137c410875f05e2 0x127c060475b897e 0x28a67ea8ce693e3) (w 0x1e3c52a8ccd1ee1 0x3452516c89d112a 0x27ba51ac6970d5e 0x1d7c43f4a8b809a)))) (q (q (q (w 0x208c41081bf009a 0x12fc26f875b1772 0x19247434ac78ad6 0x2ef632984749773) (w 0x16ca627c1db10d9 0x21c2654c49b0b0e 0x1a7c1bb4caf9faa 0x343a1bbccaf1faa)) (q (w 0x1f418786d503e2 0xddc03e4cd186ee 0x394c077883a99ab 0x335e19181311876) (w 0x33aa673c3230269 0x81a67bc06902f6 0x415a103c7a9104a 0x2ecc5064d058c62))) (q (q (w 0x2836773861d08b2 0xeec1ea89710fcd 0x333417c43d59dc2 0x444087878f107e) (w 0x137c3dd882114aa 0x1afc81542f9897e 0x295c3c38fb08f77 0xef40c382d1117a)) (q (w 0x12fc27a8db1167e 0x246c7ea89891376 0x82a1dec10f0222 0x305c27082e5181e) (w 0x1e1c3c58a5514ae 0xef44e285f11f7a 0x26245f78111021e 0xef625f89bb13a6))))) (q (q (q (q (w 0xf56088810f07a9 0x1b9c30f8bef077a 0x14cc295817f053e 0x26ec25f805916be) (w 0x12fc1ea85e4877b 0x3334796812287ab 0x119441089110f1e 0xf941f5891509c2)) (q (w 0x1af436a85c70b92 0x12fc5af83bd0d2e 0xf541a889d31312 0x1c9438789bb02fe) (w 0x1643648bed053e 0x187c7ea8ab0877b 0x9b43374ab18dce 0x1fbc43789cd1767))) (q (q (w 0xf942708821103a 0x2ac434b86d50b8e 0x16743de877f04c2 0xbe4488852b0a66) (w 0xd641a983bd0ad2 0x5fc77183d506a2 0x246c39289bb097e 0x2fb414f89d31312)) (q (w 0x2dac38780590d92 0xef602e86a50e1e 0x2daa0d7c61d035d 0xef407486a50e1e) (w 0xef45248936877b 0x1b563df8f40877b 0x28d437986f71d92 0x1abc0bf8a2d19b2)))) (q (q (q (w 0xf5c5db88e097db 0x36c446948e1897e 0x230a5dbc6270c52 0x33346d44d158872) (w 0x1fbc14f83b91ac3 0x36744d74d6d8f1e 0x35b41d98d8f0df2 0x27ec50e84f907f6)) (q (w 0x25cc25f8821102e 0x18c77c4d9d9362 0x1d344124da98222 0x208c10984fb0a22) (w 0x26ba109c2d5021e 0x8479c88f90b86 0x13847b883e50896 0x1b743e88add09be))) (q (q (w 0x22541da84f90712 0x26c476e87e7104a 0xa7c36484bf12e6 0x43c829451180b2) (w 0xe2443f474d85aa 0x20aa6ebc3b51f1a 0x20ae2f881df0802 0x1d3c27d8f411af5)) (q (w 0x38c07584bf1e0a 0x35ee2b580e9117e 0x1145ab845f0405 0xbaa025c04d0096) (w 0x1d7c44d83b51526 0x6fc4168b770fde 0x35ec27d87df0446 0x3ac25f8f050e9e)))))))) (q (q (q (q (q (q (q (w 0x15ac07488bf01c6 0x1fbc5888b3e88bf 0x2d5c0de882d180a 0x1bac27a804d0096) (w 0x1f7e6d885c30b36 0xbac0de8c05167d 0xeec37981790d1a 0x2ddc3f7875f1136)) (q (w 0x36c43ef84fb105a 0x117c41588d30b86 0x10e446a88c1176e 0x3a437584bf09ea) (w 0x16414f856b0b36 0x21243468ce09527 0x33343c3878f14ae 0x98466d8fc10e9e))) (q (q (w 0xd441ac8bed1562 0x14cc29589c7121e 0x295e0bf8a2d16be 0x1f9c3c38d61076d) (w 0x295c1ea8edd0526 0x36a40698ee3021e 0x12fc21c88d902fe 0x1644e388e10ad6)) (q (w 0x33ac2f88ef481a7 0x16ac60781c1091a 0x21242708f7116ae 0x33646b68821105a) (w 0x14cc0878359145a 0x36a47718bef07aa 0x15ac25f817f16be 0x234a516c29f11c2)))) (q (q (q (w 0x19bc73886071b42 0x44e2d183e50226 0x21bc26f84e113de 0x225c44c8a55166a) (w 0x12fc63086f9112a 0x295e5db88d50ad6 0x262c4218f951c71 0x2e047718d4f10b6)) (q (w 0xe241d987610f7a 0x23842b586c9097e 0x2c4602c835306b2 0x225c59a8a8b16ad) (w 0x15ac25f86f914ae 0x44c1dd4a57976e 0x2b743f389ef09c2 0x1f4455f89fb10de))) (q (q (w 0x12fc36e87c90f9e 0xe245638bb70ad6 0x28b446a829f14ae 0x226c77e411391c2) (w 0x13ec4168b770ebe 0x44c41588d30fbe 0x23045db8a571622 0x15ac25f843911aa)) (q (w 0x1640698a2d053e 0x22542d18c1081a7 0x18a46c78bdf18c2 0x353a089c29f0be2) (w 0xecc3de862f1222 0x303c27047df9622 0x12fc3c288170252 0xd645324a5797de))))) (q (q (q (q (w 0x2a2e50e8d991812 0xd641d890571621 0x1641c4838711c2 0x2cfe3de8f369623) (w 0xf5476e829b107e 0x2a2c1c383891622 0x14cc088810f14ae 0x5fc5af8ee317de)) (q (w 0x23842b58059097e 0x24b44988d1514af 0xd643ef40d381a6 0xe1c470856b097e) (w 0x23e23efc0590712 0x13847b883e50042 0x25cc02c84bf1b3a 0x84a470c9291b52))) (q (q (w 0x84e02c86c9097e 0x18a4545cc4f061d 0x26bc1d386070be2 0x170c2958ab10dce) (w 0x137c34b869f0b7e 0xd441ac8d9d11c2 0x36a414f88ff097e 0x26c410980591252)) (q (w 0x36a4109851112e6 0x26c44b9843911a2 0x301466a45119252 0x1a3435782ef037a) (w 0x70410148e18b86 0x17ac7e081db0e9e 0x238437a86270c62 0x1bac27a810f023a)))) (q (q (q (w 0x23862e18351053e 0x20043c982d51f91 0x49420280670ff6 0xd4c2e888e109fa) (w 0xee43af87b10f1e 0x1dfa202c29f0fde 0x238671b866d0892 0x10144d785f10c52)) (q (w 0x27ec50e886f1942 0x208440b881d14aa 0x12fc1ac879d030e 0x26c447f89730d92) (w 0x16447e88b1053e 0xed46e687e6880b 0x25cc36484bf080a 0x101602c829f1362))) (q (q (w 0x2084088810f1ad9 0xd641d9879d038a 0x71602c86c9097e 0x29543af8ca10db9) (w 0xe240e2879d1042 0x12fc21c88d1080a 0x1644d889730d92 0x24a428885710ade)) (q (w 0x34e39280d3136a 0x2cfa0e2c4391f95 0x1be475283890766 0x27ec5bb883d1136) (w 0xd4c6bd804b09f6 0x23545db82e906b2 0x22fc25f84391526 0x16414f856b01d2)))))) (q (q (q (q (q (w 0x3f043188d7a8097 0x22fc07180eb0e9e 0x34521d9c35901d2 0x34c07481c50096) (w 0x12c21c8fc28097 0xef4352872501a6 0x3cb469b404b80ba 0x48c66685a70b56)) (q (w 0x1fa43f68a7114be 0x716031812681a7 0x80c10585f103c5 0xe243d28f41048a) (w 0x46c1dc83bb0e9e 0x1fcc3f687af0222 0x5fc7fb80e101ce 0x15ac02c829f0d92))) (q (q (w 0x61c11e8cd083c7 0x239c364852b06ca 0x13d46a78351128e 0x1c944a1856b097e) (w 0x2cea1dec70f12a2 0x33ac434806713f6 0xd9412482450cda 0x353c2f885330a5a)) (q (w 0xe241de88f3128a 0xee41dd8385070e 0x2e946d480d3114a 0x251c36484bf02fe) (w 0x252c02c829f1276 0x254439289430ad6 0x2c5c35543bd8e1e 0x10121dec3bd080b)))) (q (q (q (w 0x24ec4a383bd03c6 0x254439289431296 0x12c48e86a50e1e 0xe04699404b80ba) (w 0x14461698a9c877b 0xdbc37287bb0dd1 0x1eee7d98bbc8f4b 0x1d7c4378f8d11c1)) (q (w 0x1fce14f8821103a 0x23862b8856f0f3a 0x3012549c1f10429 0x1e72588c61f1fca) (w 0x2a545774b179d4a 0x8f47814a9599b2 0x2cee1478fc095df 0x30ca5c0c5570f49))) (q (q (w 0xbe45af4bb78c92 0x22025afc17f097e 0x187411d8ad7100e 0x14ac403c6e70c3e) (w 0xf541a88bb716be 0x244c4c089cb02fe 0x376402c86bb053e 0x2ef62f889c10b86)) (q (w 0x408c4bc854b1d15 0x244c5068f7b1102 0x25e62e18dd90d76 0x152c2af89150b91) (w 0xd1455888f90db2 0x376435d8bb706de 0x171a506c1850b86 0x152c2af85c9122a))))) (q (q (q (q (w 0x28344bc49158db2 0x27045de88db097e 0x1744eb89330be2 0x2836025894d1226) (w 0x201a5decbbf0475 0x1aec4898bb706de 0x408c3238a72900f 0x1aec2a5855f1102)) (q (w 0x408c6e58bbc97db 0x244c373861f0c3a 0x170c6ec89150d76 0xe047814bbd830a) (w 0x201a5decbbd0db6 0x170c4bc8dd9122a 0x245602584bf129a 0x317a4bcc62b1e19))) (q (q (w 0x8bc30e9023206e 0xd4455883ab0dce 0x2d7c1ea83350a56 0x26044e583af022e) (w 0x24cc4eb829f1226 0x16402e86bb129a 0x3f8c4344b5f8096 0x181c130866d153a)) (q (w 0xd4c3738ab112f2 0x3bfa607c35106b2 0x27ec55f897113c6 0x3b8c1dd87e50fce) (w 0x14cc6078c11897e 0x26044e58d4f0a56 0x16425f8ee31226 0x313e1d58b4e981f)))) (q (q (q (w 0x236c0c28c0f0ac6 0x24cc4eb829f16be 0x283448a89c1129a 0x16402e804b0d76) (w 0x12ac0498462941b 0x2d7e30e83eb0abe 0x22e45af9023189d 0x245450681790302)) (q (w 0x12c02c805d0d76 0x283676089b6922b 0x245602589df122a 0x37646858bbd1a25) (w 0x3a446d89df0b86 0xeea5dec04b129a 0x1254531c18114c6 0x2d7c37388b906a2))) (q (q (w 0x165c8118d0b0c3a 0x313c607c6bb0ac6 0x317e35d89d7030a 0x317a14ac2e90529) (w 0x1744eb829f177a 0x236c4ef893300b2 0x12c4a6891501d2 0x1db41e08a4e977b)) (q (w 0x1c4c0ce85570b6e 0x3a446d8bbd136e 0x12c4a689df122a 0x1e941bb8a288783) (w 0x2a3a1bbc5c31622 0x6f42f48c050c96 0x14ac685875b0812 0x244c27a818506ee))))))) (q (q (q (q (q (q (w 0xebc375859b0e7a 0x28b446d85c300b2 0x39423adc05913ae 0x27ec43785a31ce2) (w 0x14b43e487cf1822 0x1f7c56386dd0a66 0x18a441581130712 0x15ac3ad89c10be2)) (q (w 0x26044e586c9097e 0x44e02c89d7053e 0x58c0af813d0219 0x43660281d504aa) (w 0xebc26b8335195e 0x155c1a885c31226 0xf0408989b70316 0x1744a6893300b2))) (q (q (w 0x389c32a42558096 0x17a42f681f11aca 0x107c766812e8dbb 0x23e436e875b8822) (w 0x95408b8235068a 0x1bac1a885570316 0x24cc1e08113136e 0x12c2e1805d129a)) (q (w 0x32bc1c0810c84ab 0xcd41ea81790aae 0x244c1d784d711b6 0x44c4db89d7053e) (w 0x253449980590782 0x95402585c300ba 0x172c36d86d6821b 0x10443ad8ecd0b8e)))) (q (q (q (w 0x155c0c885c30dba 0x1724192882084ab 0xc9629586d909be 0x1fc1f98b05025d) (w 0x742be85b4868b 0x23e44c183eb083a 0x1b742088409068a 0x8d21a2c1910b86)) (q (w 0x1bac086811704aa 0x24cc1e08113136e 0x436025805d129a 0x238212acbd314c9) (w 0x1b5e02c86c9097e 0x13e475283fd0fe5 0x17c440b89fb143a 0x181c54546dd8c52))) (q (q (w 0x16fc5588e07074e 0x1d6e2ab86970d3e 0x14f43078a411d49 0x3d043b0880310b6) (w 0x774104453d8712 0x108c42d805f0ec2 0x13e433683fb0c1e 0x122c3d88b3510de)) (q (w 0x2f7c44e88971132 0xf94225853d1b1e 0x1b5c36e84e109be 0x1b2425f835906a6) (w 0x18a42f88059053e 0x287479c84f88a7b 0x1f246eb47df93f6 0x137c22587df0fca))))) (q (q (q (q (w 0x1b5c41586dd09c2 0x16414f86c9097e 0x270429e86290be2 0x26044e58113021a) (w 0x275c1e0894d1266 0x4c2086c05d0096 0x120c2438175060a 0x342c20485ed0bd2)) (q (w 0x6142e1891306ee 0x3a446d80dd09ea 0xebc375859b0e7a 0x253402e83c1021a) (w 0x117a089c04b00b2 0x2704314882b0766 0x272c25f856b0226 0x275c1e08933053e))) (q (q (w 0x2534086805900ba 0x1d144f741138096 0x17c10587a713f6 0x3a406e84bf025e) (w 0x9621bbc0e911b6 0x158c2da84a70936 0x374489837704b3 0xdde07488db033a)) (q (w 0x1741e086eb0689 0x236c08989b70aae 0x12c4a6810d01d2 0x158c6ee8e36868b) (w 0x1e9c3d8882910e6 0xd641a982950fa6 0xa5631485f1053e 0x1d3c7a08f191b1d)))) (q (q (q (w 0x6fc12c829f1056 0x27042f8829506ee 0x26dc2ab819d068a 0x3ac07188db0226) (w 0xf0408680dd01d2 0x244c4c089cb097e 0x1744eb829f129a 0x176025893300b2)) (q (w 0x36606c852709a9 0x287455f8c0905d9 0x4361da87e50fce 0xb7c5b680d9069d) (w 0x9662c58d088227 0x3c7214ac7211c85 0x1cbc2dd43458e52 0x4863948120869f))) (q (q (w 0x20021bbc3d912d9 0xf5c7b943b387ae 0x117e1b58e6e8783 0x2d9a293c321209d) (w 0xf5c77a453d9f8e 0x1b761898e668daf 0x19723a2c5f71df5 0x17e44bc465d87ae)) (q (w 0x1fce2628ee28fbf 0x40da400c39f1909 0xddc69048038d36 0xf0602483c09057) (w 0x200a400c71f1001 0xdbc5584803875a 0x12fc17c8d4e91c3 0x24561fd842085f3)))))) (q (q (q (q (q (w 0x12fc6a7496d87ca 0x300c0db874092f3 0xb6418b82790616 0x6446b8404b8096) (w 0x28a6617804a8e83 0x1b9437486bf0791 0x191434243c986de 0x406411d4685893a)) (q (w 0x28b647086970d7e 0x1b82520cdff11bd 0x12a430b8e7308b2 0x1c141d58bf308ea) (w 0x28a427a86bb0e22 0x164514842e88eb 0x277c2b58dfb085f 0x16451489cb08ea))) (q (q (w 0x2fc470e837288eb 0x1a7c35082df1bb2 0x1b9c72b8bed1226 0x295c4ef86bb17da) (w 0x28a41a889cb03da 0x187432688808e0b 0x52c0a086e711c2 0xeac489817502ee)) (q (w 0x3a34527c6bb14e6 0x1c146fd856314e6 0x277c21786bb06a2 0x1644eb89cb14ae) (w 0xc9440347059452 0x12fc73e85c30812 0x272c52b89df085e 0x61c0ba43259452)))) (q (q (q (w 0xa8c53988b91d1a 0xc946fd83d50ac6 0x1aec21783ab0e0a 0x11d44eb8a5713be) (w 0x28a402c89cb02fe 0x228475c89de864b 0xc944db43d59246 0x12b2192ca2911b6)) (q (w 0x253402e83250e52 0xb841ef442f9452 0x361480084111526 0x28a402e89131cfa) (w 0xc942cd8a0d085e 0x11d6514894d00ba 0x4082256c69b061d 0x2b481a47058afa))) (q (q (w 0x1874382817502e2 0x7941d384ad1c0e 0xd442ab818b145a 0x1da417648079226) (w 0x22545e2890b0d1a 0x84c08888071dba 0x166c4c084bf15aa 0x16436486291396)) (q (w 0x28a440342139452 0x22e466780028ed3 0x5d417880a50fee 0x208413083a70ebe) (w 0x155c0c5879d145a 0x244c4c089cb0d92 0x3b743f387870b36 0x1644c084bf0222))))) (q (q (q (q (w 0x15c42b785631452 0x1c432882ec8f3b 0x15c43b4874d0f3a 0x277c10985630ade) (w 0x166c4c084bf0d92 0x28a44eb89cb00b2 0x166c23a89c1141a 0x253446d805d064a)) (q (w 0x4da038ca29085e 0x1c402e831f1452 0x4de6af83c880e3 0x408c6078b5f2049) (w 0x13744b683608427 0x9f43c84325897e 0x3a7c7ea823b095a 0x14ac37386970d7e))) (q (q (w 0xdfc60f8d1b064a 0x18440388a291226 0x1640bf856b150e 0x12b46aa8d4e864b) (w 0x4fc660823b04e2 0x127c053816d027a 0x61c4898b5f1102 0xe241b2823d155e)) (q (w 0xeec45c83850672 0xa7c5d280d30772 0x5fc19289d70e7a 0x272c25f86c911b6) (w 0x1c417183af1302 0x28a44ef89b70ad6 0x2b4c03840d380b2 0xce67e88070864b)))) (q (q (q (w 0x28a419280d31266 0x8ec34b8e9e81a7 0x9dc5a38d1d1892 0x12cc09086110cfa) (w 0x1ca40388a291226 0x18a41d9412181a6 0x1afc08943258c5e 0x3a7c5a38fd50476)) (q (w 0x10be16c85c31526 0x333412488191ee1 0x1fbc3c78d6d0776 0x11d62f88629053e) (w 0x3dc4017802719d5 0x17c423a882109c2 0x10bc4e08475853e 0x135c27a8bef021e))) (q (q (w 0x244c4c089cb097e 0x277c02c812113ae 0x1b2436e89331b52 0x137651488db00e2) (w 0x19467ea8c5b2009 0x18a42f8875b1d3e 0xdfc489842f1382 0x22e43a6cb5f0e0a)) (q (w 0x1d6e14f817902f6 0xf1425f810f08e9 0x1b521e2c5f10c52 0x19b41dc84490492) (w 0x1e3443787ed1c6e 0xf1409185e50f16 0x15c414f86290be2 0x10bc4e043c58ade))))))))) (q (q (q (q (q (q (q (q (w 0x24cc3ad84dd078a 0x135c36484f50dba 0x16448989811396 0x275c06989df00e2) (w 0x48651488db0242 0x395461d8e531a4d 0x28a403883150322 0x2552069c12101a6)) (q (w 0x244c7ef837d2046 0x34c4eb87110d76 0x29ca090ca2900e2 0x14ac470821304fa) (w 0x3b044db86bb1226 0x395c4c089cb05f2 0x2bdc46d817f05b2 0x34c76089b700e2))) (q (q (w 0x24cc02c81211452 0x191c63a40719452 0xce403840d38b2e 0x4860a0817080e3) (w 0xbba0c8cabf147d 0x28740c842f98382 0x35ba0c8c7e50fce 0x9541db43398b0a)) (q (w 0xdf6029842484ab 0xd921e2c3f3084d 0xedc14382931f26 0x80a23ac17f139a) (w 0xc3c3a781db19fa 0x331226ec11b0222 0x3dac5e085ab0c66 0x14b4299878f107a)))) (q (q (q (w 0x290c41689fb0a56 0x5fc2b584bf09f6 0x10bc4e084dd00b2 0x39c48984d709ea) (w 0xe1c1c287af01c2 0x1fb444d847505b2 0x2534364856b1fee 0x78c4eb861101d2)) (q (w 0x272c4c0807100b2 0x25341bf8cc3037a 0x1c406e88db01d2 0x2b4c02e41e39266) (w 0x12c4db89df03c6 0x10be610805c83c7 0xa0c527447583c6 0x1aec109845f0e1a))) (q (q (w 0x2b5c47489d706fe 0x330c0e980591226 0x17403880dd06fe 0x27c202cc47503c6) (w 0x191c1d14213814e 0x10bc4db44758b86 0x16e202cc1e300b2 0x128c2dc41e38316)) (q (w 0x13763188c60885f 0x62c7ea87051bb5 0x2abc374861d1102 0x2e044a6822f06fe) (w 0x1c446d80e90aae 0x1616025891300b2 0x12c02c859b0469 0x381a11ac585022e))))) (q (q (q (q (w 0x1d34256809b0c3a 0xdfc4898fd503de 0x4fc4c1823b0316 0x62c0ae8163027a) (w 0x155c14f891309ea 0x330c0e981d706fe 0x1c406e84d706fe 0x1cb44b2871313be)) (q (w 0x8d439489d71266 0x12e02e804b00b2 0x3e3a02ccf4b1411 0x1d41ee405d8802) (w 0x31544658ae307e6 0x236c18f804a8137 0x28a4038894d01d2 0x253407488db1fb2))) (q (q (w 0x8d6514804b00e2 0x26c11a83130095 0x12c489807101ba 0x1ef2025c2351452) (w 0x389a038c29b051e 0x1a7c184409b8936 0xc4e20883de846b 0x1c4447282b915ad)) (q (w 0xae40dd89228573 0xc3c1c286f88573 0x17b42f7869f0c4e 0x27ec50e8b5707f6) (w 0x175427c45858ad6 0x1b5634b86e48bab 0x89611283531065 0x1f6371861900f9)))) (q (q (q (w 0xe743798ce110c5 0x212444e8ec519b2 0x48a36ec3d90d16 0x262c5a6472d9422) (w 0x6460c889cc8e9b 0xb54087905105dd 0x3f0456d8f8c8eb7 0x6443a783891e82)) (q (w 0x18c2b5817f0eb6 0x1374578419180ce 0x43c39644dd9e82 0xd4c086472d898e) (w 0x6fc3a78f4109ba 0xa7c03180670322 0x4360bf856b0e5a 0x6461a9835909b9))) (q (q (w 0x1efc747850f09f1 0x2cec0c844dd8ffa 0x143c08884fa8323 0x2a9226ec7bf09ba) (w 0x273463087e5064a 0xeda192c56b02fe 0x38d44c7450f9e82 0x36923c8c9990ed3)) (q (w 0x171c47c86d90076 0x1e761f78b250d4a 0x1c3c4ca858f1991 0x170c1df804b08ea) (w 0x3e347528b3e8fef 0x1e3c55f8a1d1092 0xe1c1c487870f0a 0x15ac0868c610252)))))) (q (q (q (q (q (w 0xa7c3fb899d021b 0x1e744b58993132e 0x5fc2e1804b158a 0x4323fbcdb10c4e) (w 0x1e42086c29f02fe 0x1fdc3fec5c30f3a 0x132c44047f78096 0x102435f880796da)) (q (w 0x244c61985e90476 0x171c5928257077e 0x8ea40cc5c307de 0x1aec5db8dd9100e) (w 0x2064313810d13be 0x171c12b861113ae 0x170c1df83ef164a 0x266448989811396))) (q (q (w 0xec6bc48078096 0x170c1f78b2511f2 0x128e25185b490c7 0x26644038863136d) (w 0x3eda3fbc7f70096 0x2492403c5470ab2 0x12c3fb89330f3a 0x1e7449f47f78b86)) (q (w 0x170c02587f7129a 0x236c3ce88cc8fef 0x1fde02585c30fee 0x16aa465c63912ad) (w 0x1d9417748e5a02a 0x212441e875f143a 0x37242088aec8ecb 0x1af426585ed1616)))) (q (q (q (w 0x12ac6b2896103e2 0x1c9c3918a4908f6 0x133455b48e98d4a 0x1bc7c8490b81ee) (w 0x48a491c1f30822 0x1e74465495593d2 0x25b63fb804b0b86 0x19fc47a83f51a2d)) (q (w 0x170c30885c7188a 0x23d6025899913ae 0x109406082830c01 0xe43b285ab0916) (w 0x23e431381bd006a 0x25341f78819164a 0x1d960c989df0b86 0x26641948ba51172))) (q (q (w 0x3ba446d89330096 0x321a194c8f50cb2 0xde437283cf0d7e 0x5e40be83970aba) (w 0x236c02589990652 0x12c3b289988653 0x30a45d288b90e2a 0xca439589d71266)) (q (w 0x25b446d87f712ca 0x23e401d8c6e8653 0x170c2ae83ef164a 0x285c01d84f28e2b) (w 0xde438a476587f2 0x12c4cc832902f2 0xca64b687f712ca 0x26dc02588631331))))) (q (q (q (q (w 0x2862194c96d0652 0x16aa38ac6bb1156 0xf645ab47f79d3a 0x11bc1d9481987ae) (w 0xedc59d83b88767 0x2c0c657446f9e82 0x23c083816290c7 0x23d605381749157)) (q (w 0x170c592496d8b0e 0x18741fa85cc93e3 0xc8456f8ff4941b 0x12c4cc8ecb1423) (w 0x28a673d8ee89433 0x169c76284dd0b55 0x2cd452f84650322 0x225c44d888113ae))) (q (q (w 0x1bdc12a86230c32 0x25944ef817f1faa 0xc844e589811226 0x17442568e5b070a) (w 0x1af4357869b03da 0x1ba43728a290d76 0x1c345f8903c89bb 0x188c30c873d2046)) (q (w 0x2834401873c945b 0x6f4516823b0c22 0x1a8416f86e705de 0xc3c25682d10d3e) (w 0x1a4c5be4a0d9226 0x2cd404c83d504be 0x1bdc23f88971102 0x1abc35e88a10bd6)))) (q (q (q (w 0x18647dc86e70d2e 0xe844ef873d0ad6 0x28341c283ab1faa 0xf5648984dd03da) (w 0xf5230cc4c50db9 0xca450c855d185e 0x151c2ac888087ab 0xe1412a89de8def)) (q (w 0xbb4168830f1cae 0x28a473d896502fe 0x9cc11d4a0d83da 0x283436d8d9e84e7) (w 0xf541a882f1037a 0x61c15543d58652 0xb7c0b2825b0476 0x2cc1c288b9061e))) (q (q (w 0x13741a883bb076e 0x16ac02f852b0916 0x25940bf81290b4e 0x7b45148e7b1226) (w 0x196430c85848557 0x7b42e889df0e7a 0x1e44c144dd92ca 0x125445c892306e6)) (q (w 0x275c34f82df05c2 0x16ac26e82b91cae 0x3faa03cc91303da 0x1a8416f823b145a) (w 0x1aec1d58e571b96 0x1e42b1856b13be 0x244c4b2817f0aba 0x297c3f382ab185e))))))) (q (q (q (q (q (q (w 0x1f4455f875f0f1a 0x28640f683d50f92 0x30bc4db40798652 0x253203cc32900f2) (w 0x1e61948079185e 0x2202155c7251cf5 0xae634c86bd1662 0x1a844508b31101d)) (q (w 0x96c7ea830f0d3e 0x32a415c86e50dc2 0x153c155891303da 0xae602582ab1332) (w 0xb844508dc90625 0x153c6de869f0d42 0xaac4cc82ab1226 0xae439487130096))) (q (q (w 0x38ea03cc32900f2 0x1e6194807903da 0x285a155c29b1e81 0x281c18742b983a2) (w 0xe7437983850c4e 0x28742b585850d16 0xedc15583ba8627 0xdcc1118fc086e7)) (q (w 0xe763a7837388de 0x236a1eac2d305d9 0x1e61948079185e 0x3eca194c0f710c9) (w 0x3dc3a4446f873e 0xbc411f83ba89bb 0x29244ce458586b2 0x1b6e2ae8d2e8c33)))) (q (q (q (w 0x110400c801d07b9 0xe72389c3f907ea 0x37c072811f00c6 0x1d261f883dc823f) (w 0x47c1b99017024d 0x37c07287e50f0a 0x44408c839c9143 0x13e21cec0df01ca)) (q (w 0x2732503c3d707b2 0x18c1d94a0d9e82 0xece09384ff14de 0x2d6a0e2c1110389) (w 0x28662ae86bd0996 0x12c4cc855d1b49 0x30bc514c07901ba 0x28fe787820a945b))) (q (q (w 0x1e2c3c68c170fda 0x12c3fe4a4f824e 0x293a3feca2d1452 0x1fb436e811f053e) (w 0x5fc1d9878d0f1e 0x287466c80df01ca 0x13ec26284ff07ae 0x238208fc9fb0ad6)) (q (w 0x28d40db81f10aba 0x1b762b58a1d0626 0x1334265844107bd 0x102420883f107d2) (w 0x293e214842b09da 0x16ac02f852b0916 0x3740bf81270b4e 0x293a52bc83d0f0a))))) (q (q (q (q (w 0x3541f088e9189a 0x13cc485869d07e2 0x15745e088a709da 0x37452b88eb123e) (w 0x23a636e87850ad6 0x17b462681b707c1 0xdc20f869d099a 0x107e52784ed09e6)) (q (w 0x169c2d5852b0916 0x1b7441e88e90232 0x28a403c856b01ba 0x28a431c87fd145a) (w 0x1da602587688dbb 0xecc537865f1a71 0x15ac06f80e5023e 0x47e50e89fb02fe))) (q (q (w 0x3d045a481bf0405 0xe743a783250fd2 0x76c08f81110236 0x1da40bf88a10626) (w 0x37c07285d1053e 0x265c492899312d6 0x12c3c8411f8096 0xc0c1b7807c864b)) (q (w 0x28741898a3503e2 0x15ac51487231b56 0x18fc1a88b9e80fb 0x122c29583c90a26) (w 0x1f9441e85ab0b4e 0xc942b5817f00fa 0x23dc465811f0e46 0x1e4514804b0dba)))) (q (q (q (w 0x11ec7d1407d945a 0x1a7426583e901aa 0x250c55b84f3083e 0x12c49f855d1c6a) (w 0x3e141f0411f81ba 0xfc434e84cd083a 0xc9627984ed083e 0x1f4514811f00f1)) (q (w 0xedc1c38cfc80fb 0x2ee436d411f8776 0xe7635d855d0e2a 0x13c21d9c07d13bd) (w 0xc3435081f30e92 0x3e642ae8b2f0612 0x1c04187441f8756 0x2adc350869d0bd6))) (q (q (w 0xe76489839d03da 0x3741ce8335083d 0xe761d980791b5e 0xece62186230475) (w 0xe76025839d1331 0x107e3f787b1147d 0x246c192c55d0649 0x292403e807901ba)) (q (w 0x1f40258619073a 0x1a741df407d873a 0x1d0c3bd80ec873b 0x61c7e940ed917e) (w 0x2334460832489e3 0x1f403c80dd0096 0xa7c15188a280f3 0x144e05080c0864b)))))) (q (q (q (q (q (w 0xbc230cc39b10e1 0x3d7a311c20b163e 0x132c275463f8636 0x1edc091465f8a8e) (w 0x2afc4fd8a148db7 0x1b7609187870f0a 0x4a238ac69316ad 0x165c6af436986d2)) (q (w 0x10a624e84288e93 0x2a6473c86971c11 0x1da63088a0b1b56 0xe92220c44107c1) (w 0xee21d2cdef0e92 0x13346c54287850e 0x3fc08184ed025e 0xe241434103830a))) (q (q (w 0xace159823a850f 0xe4a3a4c0dd05e1 0x7cc18343938636 0x1dee2058426860f) (w 0x61c6538c5d1011 0x14fe767853e8f23 0x2c9a3dbc0671e59 0x27ec3fb47fd80ce)) (q (w 0x13436b47f7943a 0x3eda438c4f909f6 0x1732450c4ab093e 0xc5429e48cb8d3a) (w 0x23de3148ea491d3 0x242e07280df0ea5 0x4da50ac49f1501 0xfbc21241378e22)))) (q (q (q (w 0x28b600a83e09453 0x1a7c11a820f061d 0x6d40dd8b24946b 0x1a8465c82ee947f) (w 0x6542dc4a4f85a2 0x2a063448bc494af 0x1082543c4cb17e1 0x1cb2545c42b00aa)) (q (w 0x12a400a4a8f81be 0x100427f4aa5893a 0x131c6124aaf8222 0x2ac60d08f26898f) (w 0x2e1a55bccad12f9 0x892563c1110802 0xa847b2422585a6 0x2b56160881a95a7))) (q (q (w 0x259256dc1f3061d 0x1f02576c7230e56 0x27d23e0c2a50ec2 0x2c1608880630802) (w 0x194a588c3230261 0x9f42f3865388fe 0x1c2c34c84ad0a12 0x2e3411d4b1f8e12)) (q (w 0x1b043618cff0bd2 0x18ec63b87070d2e 0x39ea59dc3990e3e 0x2bec4e345278a4e) (w 0x17dc3878717139e 0x26c40bf8afb8bfa 0x1a947598dff12be 0x149c496843911aa))))) (q (q (q (q (w 0x30544a3452793a6 0x149e4de89cb0a4e 0x2e6414f8c2f1259 0x257c4e789c702fe) (w 0x1aa47598adf0e2e 0x1aa64e985fd0bee 0x26c43548c89128d 0x1aa64e989cb1ae6)) (q (w 0x6400a801d0fc5 0x5fc57d86a4967f 0xc74496894712be 0x1aa44e58321062e) (w 0x272a354c8d513a6 0x140257dc9b11bfe 0x1aa457d4b4d8992 0xc8c4e546a993a6))) (q (q (w 0x2bec56f89ca95f7 0x35cc4e54adf93a6 0x178c4268ed496b7 0x264c1fd81db0a6a) (w 0x17e4413850715d6 0x26c42ca89cf0bf6 0x1aa457d8adf16b6 0x149e4d189d30a4e)) (q (w 0x268a354c4391395 0x18f4640484d9442 0x1bd450f8d6893a7 0xc3c4a3895f070a) (w 0x2bac3508317063a 0x17dc3f1827f0a06 0x9fe77685f90bfa 0x251c074852505e1)))) (q (q (q (w 0xd6c447875f062e 0xc744a3895f1ad2 0x2cfc1fb86ab062e 0x9fc5368e4b0d3a) (w 0x17f42fb88271326 0x1aa446a89cb139e 0x9fe42689a30a4e 0x9fe13f8e351395)) (q (w 0x9fa292c71309d5 0x272a13fc9a30b06 0xc745b8484d982a 0x2b7e59584de943f) (w 0x5fc575c75d12bd 0xa7c2f88a9695f7 0x22d403d8e969657 0x1c8c4e78b99053a))) (q (q (w 0xfcc59586a5138e 0xc8418e892d12be 0x17e42fe85f70d56 0x26f41fd8afb0bf6) (w 0x7f46304b3f881a 0xc741c2892d12be 0x76c185830f0642 0x225c42885e30bb6)) (q (w 0xb84776856319b2 0x103c4de8b3f0fc6 0x17ec2fc83fb081a 0x301c6cb41fd95f6) (w 0x12f4264899301d2 0x225452a889d0f1e 0x48a2fcc89b14be 0x17e428245fb81d2)))))))) (q (q (q (q (q (q (w 0x7f46778afb19b2 0x26c442689471396 0x149c35488d504fe 0x195c76b41fd9346) (w 0x9fe11784330952 0x35a2293c98b0b51 0x3e5c07645a98c0e 0x2762076c8bf175a)) (q (w 0x128a2fcc9b90e5e 0x16fc2e444a38b0e 0x214c10285dd037a 0xafc11d46a9982e) (w 0x29c0b78e99068e 0x69c250866b12da 0x12862a18e04868f 0xc3a2a1c1951e7d))) (q (q (w 0x12c4a047e380b6 0x101c280484d927e 0x352c1f048538afe 0x101c4298a791dda) (w 0x35ba429c57f0936 0x12c4ca4afb8afe 0x1a7428049a5934a 0x2d6e01a8b3f8b96)) (q (w 0x1be2370caa90dc1 0x13925b3c56d0c5e 0x1e3c0738129004e 0x2df641f8a551092) (w 0x173a543c549150d 0x104c2f44b8187de 0x8c09144138c8e 0xd5475e4023824e)))) (q (q (q (w 0x1aec39e4b8786ba 0x22925c6c6e90dce 0x10244e94b9f810a 0x11401383769773) (w 0x48c09484e509be 0xa341478cc4977b 0x134417080da9783 0xf7c1f0850081b7)) (q (w 0x1ef442f860e97a7 0x2fb668887e497bf 0xed25f8cc2702c5 0xa7c78d4bf386b6) (w 0x302661383cc980f 0x3562607c17b10cd 0x16a42e74c118ac6 0xbc417681bd0d1a))) (q (q (w 0x6ec2f645a986b6 0x23ec2068c1f836e 0x244c1918b02984b 0x18446cf48c19182) (w 0x12be2578e309853 0x32f22b9c8450ae5 0x155470d4845880e 0x12042438ea69867)) (q (w 0x38c7a84c4382ea 0x6ec0da8b68988b 0x6d411885c90c4a 0x33e420141bb8376) (w 0x176a201c90911e2 0x260a478c5dd1ace 0x242600b801b0026 0x8741068087059d))))) (q (q (q (q (w 0xb3e60a8908841b 0x8325b4c6590375 0x8dc0db81b50462 0x5fc14f8cea841b) (w 0x8de03c8c248463 0x1964612c6390375 0x21c00f4c559212 0x6c14282a30436)) (q (w 0x6dc0da80170026 0x8da00fc29f11c6 0x242211bc117059e 0x13c20142cf9492) (w 0x19c42ed85dd0922 0x282431486891dca 0xb3c48d898716ce 0x2b9c5b482371076))) (q (q (w 0x1fac43787e5143a 0x6c406801f139a 0x7e62a80170026 0x6e400f8385061d) (w 0x83200fc8c1036e 0x196448483af0642 0x240c11b81ba841b 0x6c10688090be2)) (q (w 0x196446080170026 0x3094475401f803e 0x7e32c8909003e 0x306c2f58dff0c01) (w 0x23fc71a8b688377 0x62c5b0401f803e 0xa8c0bd83ba841b 0xb3e0bd8e9a846f)))) (q (q (q (w 0x6c009801f1305 0x65c70f401f802e 0x154472341978e42 0x20ee1cb830e8807) (w 0xdba475c4b516c1 0x5960b286e91526 0x326a481c5310da1 0x1b32484c3e107be)) (q (w 0xf7c28249878c12 0x1d3a5b3c01f07c2 0x13aa5b4c0e101ce 0x1d143664c258aa2) (w 0x17a413e865498ab 0x19645a14c5b8bda 0x10d462ec3dd07c6 0x2440ac4c5f803e))) (q (q (w 0x317e3648c5e98df 0xf8c62f88f91029 0x7c0fb82e307ba 0xf841ee84ea98ef) (w 0x21c25d4c85803e 0xf7432c8421084e 0x7c21a843b07be 0x32142a88c771012)) (q (w 0x31dc4d28c5c98ef 0x10ec21a843f16ce 0x31ac0fa4c5d803e 0x269408484ee98ef) (w 0xf841ee8c5f102a 0x10d421d843f16ce 0x10fe62e8865003e 0x13f262cc24d18b1)))))) (q (q (q (q (w 0x2c545a14c5d8d16 0x109262fc421162b 0x95c22b81d9006a 0x6ca642cb430b8e) (w 0x5421f41b38e32 0x74644c9c9190f 0x15ec64dc4a71d0a 0x1c642db876d0b7a)) (q (w 0x328603785128edb 0x2c6e3698b1b15d1 0x3efa433c18110cd 0x2782654cabf13fa) (w 0x246c7344cad8a6a 0x32e629b85ac995f 0x8bc1268257000d 0x2dd65ba89de800f))) (q (q (w 0xec1f78e4d14b5 0xb8c2a88cc59b4a 0x33463ae89689993 0x169c2b1818711e9) (w 0x303c1c288bd02fe 0x32a43f3883f1cd6 0x156c4f0882f06b6 0x6f4668855d0a92)) (q (w 0x33244dd88df126e 0x3932417c9df0a56 0x20bc6624cc987de 0x32a441f482f85c6) (w 0x33561578c2699a3 0x2fca664ccc91619 0x10e44174cd9853e 0x156c275482f93be)))) (q (w 0x20bc0e68cae99b7 0x20be4ef899d16ea 0x2dd67c382df0475 0x32be23f84830a0d) (w 0x33be2ad85490029 0x67cc4cd1a99 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51177427936563469212387987540404125700),(3,9445877012551230136485),(6,3173137230899041058820),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,1335409),(17,1261025489527685125),(21,10920940892388331790341),(24,990895282853191813),(37,16979255381),(40,84929621543246900267909127),(44,7748766872050630666602952947908646),(46,31133049908314295937155076),(53,3300654586388159879863221498903696558469988356),(56,15089945617330784911409),(60,1139537711398584407),(62,9335092931777203462169),(77,123709823770784),(87,113260906021007),(102,63473212966837899587181743815665393708),(103,155035032051733),(104,12544200348019135275027),(105,1148544912465641617),(106,1121527164602957921),(108,117661972979867),(109,118207835963539),(118,2535563671855190409825249164050436),(121,959367886438342803),(129,120960574570649),(134,1416251146015577951320248078331387962582048788),(137,75566202618122521378521275),(143,1000352270494106844473351020576),(144,122060489080992),(155,9408979020803647176866),(157,12544848943885073399828),(161,120408469831827),(162,122058341245070),(166,851279296895164548),(176,1004423675800354956),(178,9445872506202891190434),(200,8194407950801318875095517702299680),(203,1148541614803255489),(204,7342533808598406987910),(213,4612122914324513988628),(214,4612122914324849532948),(215,140754468946125),(216,2941237),(217,140204444491996),(221,75264487748621820547678374),(226,10330568516987066195975),(227,1315079681447600132),(228,38387564205356126455750709),(229,15385147558008279416877),(236,810742502202318980),(240,1324083581899038726),(241,1153045214564942032),(243,891808944829300871),(244,1117016417277452494),(250,1035923583082487942),(254,876630),(255,84626615338611193600483348),(259,125732122554547016065908743),(262,123709823836368),(265,932333093527847048),(266,11946811558),(274,762591013874160361819242381318),(278,4649056922773817245740),(280,2292169806059659504054935750869000),(282,15235268792),(283,11806425149670160539665),(285,102266259734690),(298,314465182133603519358027694100),(300,140202431144134),(302,1067474069577007252),(305,837764099563708551),(307,1720444884831576111),(311,124825649438156246720233486),(313,860289795288826018),(316,12349513903),(319,9372031483412244439205),(323,11806488200064071442464),(324,1387177408666705956),(330,140204511600833),(339,277330607695589446404865884176),(341,122106193763037305243164721),(345,8892168410377017901201),(348,124259109511301),(350,1085473625552068770),(359,10330469437794794242065),(363,19949416080169151068422148),(365,841824919413230144708872814596),(371,314474552673922235021151223861),(380,11363433067675876753413),(384,3023169),(387,1040435979876712583),(393,15238051027666000945239),(402,756683909819277361),(403,101716973527080),(404,7859123705255805616180),(405,140754199945369),(406,11806425167262682431505),(412,1153061707440578720),(414,32038858743756181790359570),(417,9298023808193998979227),(418,139104395993241),(419,596755109204193318313072402568),(421,124258908332187),(422,14020088513050473570349),(423,1121528813467713696),(432,38386973855493775927328800),(433,37480611406061045989883948),(434,37480611392548597437677612),(435,29319919527918515348176916),(436,18135842811238431282331656),(437,103915996954786),(439,139100905914530),(441,1000352270494138392211066626080),(443,32039670540121858879045636),(446,936857587298918535),(454,999893686149185678),(455,15089819494548301324294),(457,140750441799833),(461,106115691282594),(462,16980271309),(465,1148554810150936802),(466,9445881516149313994914),(473,5132068671379934140420398895186082),(478,140204713124013),(479,16980394189),(480,342312608973602825),(482,13288669317),(484,9445872508950931685538),(489,3911115110478942609412),(490,1387141674538803220),(494,887298196832829572),(495,896305396087570564),(496,950348591616016516),(497,124804368744580),(499,178125984538628),(513,15101255893),(514,16710533144),(521,1148544913740849359),(525,1035945575865442438),(527,8782540869556344792471200375939080),(532,132505044304008),(535,77379554490089513927573649),(536,15053020595190753755202),(538,923326993851793540),(540,2039961),(541,932334193106534532),(543,80273342496881),(544,65894242622850078675615876),(553,15168315597),(559,1148517422460141730),(565,886471457437845056170932953120),(567,1153061709319626945),(570,140204444541135),(592,1153060607929073883),(593,1013430876330262673),(598,16845881510),(599,123709957972113),(611,1540282755445891091),(618,981902380739747986),(622,990909028627644563),(632,9335043388883439091857),(647,1000352270494106844473351045152),(648,2150158270771006118239079124811820),(649,7674566190327542120583),(651,126035128804232467466305562),(654,1144052860663341242),(658,990911779084845262),(659,67797767473017683897890858555283095584),(660,9224385468831423414426),(669,262472305979671137239970709570),(670,12349513876),(671,307041169708493863709275947074),(673,1153045214564941969),(681,77380661434362018630697122),(697,262472306053458114634320543810),(698,311992929976338370547801489474),(699,311992929939422362203222278210),(706,96725429056282854917668884),(724,114859316940513427484745748),(733,1153054010859307168),(736,26643054691),(738,140754468642997),(746,103367253227169749989515346),(748,732894054785826105828500078600),(754,19647258394216945212899348),(764,9482761497890326970464),(765,10330559516384881221654),(767,999903582089322631),(768,1144046262788087982),(769,106113610752148),(770,1144052860663316666),(774,1639371844329504812),(775,1639378441399271468),(780,1040437629144105122),(785,257509664014224383754369138696),(786,1135039063399170220),(796,16980582593),(799,140750441906329),(807,1144046262788341966),(808,999893686149185681),(809,1080995317645107374),(810,1144046262788145326),(811,1144045712428351662),(814,262474421489161483201370275844),(815,139102919499972),(821,8892267488468502978696),(829,136349844816004),(833,77380144857966262831538351),(834,1153054009650970799),(842,1927607717301207090),(852,1052320364074682623990981533734),(867,105014233276557),(874,1153060608063275196),(875,32040297760945562395926534),(877,18135842874288826065534996),(878,232759023736076107084845989908),(880,9445872506202152952006),(886,67627414970435),(888,8762315419703491873508791253598240),(891,1139547059999383758),(893,38387232159450403762200638),(898,136354543165644),(905,119861063303365),(906,12618144956902162350131),(918,3468379716618840866835),(920,16712081601),(928,140752589545625),(929,1751936540138848260),(930,309519165997544756919495245870),(931,12618144956902162473030),(932,1387190602873348132),(933,990912327162527892),(934,8702163913194689032935436039241760),(935,1823994134176776196),(936,139104395829441),(937,1842008532686258180),(938,945855437886095507),(939,15385147558008749203476),(940,12349284500),(941,26296092093637178211598355),(942,2040001),(943,3547445),(944,1751958533056086060),(945,15790975927630359339028),(946,124259579633797),(948,9445872513350387859624),(949,3318025),(950,9408961005855583207584),(951,3318029),(952,3350799),(953,3481873),(954,3547409),(955,1769972931565568044),(956,208915598762076),(957,113812607926407),(958,74961518311344329976971412),(959,37480722203628425615786028),(960,3318039),(961,3350807),(964,13023964316573926596628),(966,3514649),(967,3547417),(968,7674638260566366494760),(969,3219739),(970,1274554979637575684),(971,3318043),(973,3350817),(974,9335174021863357972648),(975,3252517),(976,161083554308100),(977,3252519),(978,1153060607593136290),(981,2892073),(982,1873533183275270176),(984,3547433),(985,14352044320389790793794),(986,14499618272979467206722),(987,123615875086324775648419849),(988,14794766178158820032578),(989,77380661434356521609183406),(990,1842030525603495980),(991,14942340130748496445506),(992,277330607474187983474303238160),(994,124826092304153396034289690),(995,1878068121400131634),(997,1387190604416909365),(998,4612100396326377136148),(1001,2150190453584585897409895756611588),(1002,12987070831176427241489),(1003,10805051408),(1007,279808000370424893023302664236),(1008,136902083084312),(1009,109414159106183),(1015,3547457),(1016,33853944816841031409844268),(1017,3579078225700204052500),(1018,3252551),(1019,1022644862607760090003017424928),(1020,3318085),(1022,10330415394599735599109),(1023,3318097),(1024,1148550411030372514),(1025,9408956491259429937327),(1026,12953395335),(1027,9335047913926496157736),(1028,756685010740740136),(1029,954843394345042004),(1030,864771401797632064),(1031,123708749963454),(1034,1134987379439861884),(1036,1540300898059345987),(1037,7121298999747529801873),(1039,3910998008641085620268),(1041,3468402264857574031380),(1043,14899929301),(1044,124826276857169123925016614),(1045,56494725384528361937416607972364173316),(1047,139649050722388),(1048,1080944183911415920),(1049,6247145584145743035067464222392326),(1050,136349710696585),(1051,963850593599782998),(1052,7859209291242790887558),(1053,12953469094),(1056,29319919505397767626555414),(1058,1761487),(1059,684627416702812184),(1061,1008886589873487968),(1062,1139528367697461300),(1064,3449191),(1065,123709488226466),(1070,4132561606656395673604),(1072,140203706245310),(1073,15503655084),(1074,810728206269186100),(1075,11806353092076122742801),(1078,279807698323500495343442067494),(1079,3481969),(1080,6936846558568276579038940627583052),(1082,1860053722890649650),(1083,37783101318059662709923844),(1084,1085494518890045575),(1085,111225344864159682556985361),(1086,16175087821),(1087,51177427936563469212387987541813526534),(1088,136354073264332),(1090,14056927951404959334448),(1091,132506251755653),(1096,3137877),(1097,11843372695856515293204),(1104,981899629007347752),(1109,8117526762517664243845),(1119,548888),(1120,1335320),(1124,138554573168781),(1125,129756533653668),(1131,981897982155882520),(1136,1139548159443583138),(1138,279807698175895012607363776544),(1140,12147957908),(1141,1013430876867133585),(1142,269899643983874462136911577092),(1143,1135039061654339780),(1144,886463599641382996314285588558),(1145,8855473082259450224692),(1146,999912929481719953),(1147,14093884491596093415511),(1148,9335070422577039343748),(1150,2398355975300804935697),(1152,4612194975767178092576),(1153,14020088513048997437500),(1154,14021056788617746849869),(1155,136348636086288),(1156,9408807840581996822660),(1157,15089733919008555704326),(1158,1116972981131706408),(1160,123314344747336099095494722),(1162,13960249415),(1164,89464348038143194538647559),(1169,15503335559),(1175,101167217918085),(1182,279807093712985176152765308945),(1188,1013432525396541492),(1194,1589788262325731348),(1200,981897982156210240),(1206,1013423728363831441),(1208,15384967400829514850324),(1210,9372026980363782176934),(1212,29319919527919615060738068),(1213,869296994543485073),(1215,38388006967742993730805780),(1217,136349240836228),(1219,14020088513050473889869),(1221,123314603042287727034376258),(1226,981901280825409620),(1234,9335034403677772824780),(1241,1008926177124515936),(1252,1080983771162443888),(1254,11806353092076257017881),(1256,1873550777608962080),(1257,132506654990534),(1258,1004420928631717972),(1265,12618036870511105556559),(1266,1139548160517644349),(1267,15975348768584749072392),(1268,2892057),(1269,12752191669),(1270,1720444885033271358),(1271,1540282755446382614),(1272,15503892644),(1273,1535760461839237140),(1274,28412966809682178847457288),(1275,11363577188362316300313),(1276,140202162667727),(1277,3383639),(1278,3416445),(1279,37782916796576829731733536),(1280,38388006945224996063715360),(1281,72845455256526777146785932),(1282,131401304367238),(1283,188022797295683),(1284,14093884496544566927422),(1285,1153060609606951132),(1286,8194885799887723414043628885344281),(1287,2810137),(1288,1139547611030413481),(1289,77380144655277889709949088),(1290,932341890627543176),(1291,124259109470341),(1292,139103120875733),(1293,12544348973408069525524),(1294,3383679),(1295,16711688370),(1296,15101255887),(1297,117112082432133),(1298,101715093749800),(1299,1148557009912430812),(1300,117111948624008),(1301,1157562001754161216),(1302,65894242622850079749456006),(1303,106115221364872),(1304,132506655146191),(1305,314474553079809160784370073648),(1306,124807321821349),(1307,136350247157824),(1308,14765695109),(1309,1148557009912299708),(1310,1157565308677881920),(1311,1745059),(1312,1121520012474957848),(1313,29319919527919614859411478),(1314,38387896273767753061204000),(1315,38387453493361538668937248),(1316,17114833145),(1317,3121461),(1318,141295700901952),(1319,11364185258433106583588),(1320,17114267814),(1321,17114267826),(1322,3416405),(1323,9445746397716005126289),(1324,139104396001476),(1325,14765695186),(1326,127008761372838),(1327,3514721),(1328,29319919527907518755242016),(1329,29319919473864323226796049),(1330,19647332235247982129446932),(1331,15503909074),(1332,15503597743),(1333,3449173),(1334,15101255890),(1335,115465033918161135642271766),(1336,3449113),(1337,140204511707358),(1338,101715093651496),(1339,1153061709319864508),(1340,14899929223),(1341,17114521735),(1342,3137857),(1343,12349284488),(1344,14093884491596093481054),(1345,119687567288493311217205314),(1346,104463940657294),(1347,17114554581),(1348,14295867540),(1349,13960249479),(1350,1153054010859290784),(1351,3468379728164182761491),(1352,500954135271504611083693451522241779335200),(1353,15503605935),(1354,4685981960310971154480),(1355,279807698323500495343442247728),(1356,1153060609002799292),(1357,1080943079768596521),(1358,262470492037476332793191841836),(1359,968383332164452484),(1360,762659318182941565120581632004),(1361,120960709206164),(1362,132505782591621),(1363,633898145016045481903791554720),(1364,16846086342),(1365,140202833617038),(1366,9150584965790824513662),(1367,12618036868861837647879),(1368,123709958094993),(1369,17114521810),(1370,10268868744),(1371,13208949690512576405571),(1372,1017935026519163058),(1373,13758939272),(1374,105015844151461),(1375,3416373),(1376,1153060609002676412),(1377,9371909852130196578344),(1378,16980582641),(1379,124825649627337670323806215),(1380,25692699239112873404039188),(1381,29319845709414273399390228),(1382,14430126215),(1383,14295867539),(1384,1139516821281816738),(1385,89464680084040120937947153),(1386,7121298999747529744529),(1387,140200551743650),(1388,1724914395571945504),(1389,127006345150599),(1390,3514709),(1391,102770058275970783923052564),(1392,14430027955),(1393,1139511872942579848),(1394,1153060607593250925),(1395,3383655),(1396,11806425149670160670752),(1397,16710983744),(1398,141304224686144),(1399,1062973768954347565),(1400,1819512527466643500),(1401,1148550411231821977),(1402,1139548160853287093),(1403,17114243225),(1404,4169401061503622692881),(1405,1153045214095073440),(1406,15237506058024618049606),(1407,314474553079777614144353992736),(1408,15237582613719651172374),(1409,1507491),(1410,31133308234798268361678855),(1411,38388006895679902000398401),(1412,314474553079800153585719427120),(1413,137454121820307),(1414,14295908500),(1415,1531278304836354068),(1416,136899936329876),(1417,1711489362825265212),(1418,1135039062661013700),(1419,34897142890843105039145970796073951223969451884564),(1420,9482747966750613733440),(1421,309519165960660268824102510624),(1422,38388006873149807692054560),(1423,9445881515600565166270),(1424,140204712886465),(1425,76775054650753708889211022),(1426,15168348324),(1427,10330415389651463372805),(1428,1017933926738911410),(1429,279807698323495988993156718633),(1430,14094074003),(1431,1745043),(1432,139102516822221),(1433,17181909173),(1434,3449175),(1435,1724930340168548422),(1436,1148557009375576286),(1437,1148550411634352290),(1438,1711498158918287452),(1439,999917328065396900),(1440,2629913),(1441,1135039062660972740),(1442,76171182140342292813521032),(1443,1139514621721690274),(1444,3449129),(1445,1153045214430232721),(1446,122060220833990),(1447,77078245453459833969164448),(1448,37783433305411993916112928),(1449,9298240001319292731525),(1450,101167217803412),(1451,12618144956902162448454),(1452,1445673074249875476),(1453,8191322751511731183749),(1454,16980336855),(1455,16980222097),(1456,1013430876867526816),(1457,38387896215219308503482400),(1458,136901949800601),(1459,968354193227153521),(1460,14942245541958624911366),(1461,139654687866904),(1462,137454121795771),(1463,1724931989905834064),(1464,12953518258),(1465,314474552489432276285918773270),(1466,869295894830612642),(1467,3514711),(1468,1711437685778513980),(1469,114362363814021),(1470,13023815693936053395461),(1471,114362363977861),(1472,15839436964),(1473,9408965508355497230498),(1474,13208364209916567248966),(1475,21104029996757999467943174895263260718),(1476,29319919527907518889558048),(1477,37783433354950489835978772),(1478,626472622134718654160500687036),(1479,12544200349122673680409),(1480,1153054011731607725),(1481,77380144722830784206307490),(1482,1148555905367113890),(1483,1445724208050831420),(1484,37783433354935644281241632),(1485,14020088513050473668653),(1486,10805075984),(1487,810732054760554512),(1488,9445602261634255175840),(1489,1153027619828400290),(1490,34155733495824480477544465),(1491,3121493),(1492,68310359903299754909147156),(1493,1531291499445788692),(1494,1787965337157812228),(1495,3023129),(1496,17181909185),(1497,111225344855139286881009711),(1498,13154230309),(1499,17114652847),(1500,16175128783),(1501,1265559329550417942),(1502,56497869158019043824780075127055523860),(1503,140202632241312),(1504,2150158271677774314969489882882095),(1505,4612100396326712680473),(1506,14093884496544566927454),(1507,15385147574503235821645),(1508,1441249191900200992),(1509,277331515939624790701357154348),(1510,968371786755506323),(1511,1531305793096949828),(1512,103366442524836),(1513,8191322731717166416004),(1514,63474551769304308966083993069517905969),(1515,990895284665188492),(1516,15168086149),(1517,475423382946137693177195593753),(1518,1783483730447679532),(1519,37480722275684918933962796),(1520,14610298737421724516418),(1521,140754603163870),(1522,15385147558010427047996),(1523,279807698323500492044639010848),(1524,279807093712985204193264795680),(1525,2941269),(1526,1445725307562344510),(1527,28412966877236173258014740),(1528,66498041305732462838710412),(1529,11806479192865823432752),(1530,1135044007711178816),(1531,828761849185280148),(1532,11363577184513824161817),(1533,140754200043689),(1534,8707709976289488437393),(1535,136901815607460),(1536,1139548159443697837),(1537,16711663797),(1538,139103388934308),(1539,314474553079777614144354091049),(1540,77378373754333815016538272),(1541,14130701413602044952646),(1542,122058542678163),(1543,11806208974137992618001),(1544,1720497661725876334),(1545,136905372737720),(1546,2039989),(1547,3481897),(1548,257506036793998641153001570312),(1549,15503769766),(1550,5192891141994123632034088530215056),(1551,15503769763),(1552,17114800309),(1553,123709756727494),(1554,123709354033348),(1555,106115557081250),(1556,139104396042404),(1557,8486470663287348805800),(1558,7342632901535245418628),(1559,2039977),(1560,314470321470415540720478142508),(1561,123709957972128),(1562,1153045213625295008),(1563,13208422760010325221446),(1564,1153045214363574432),(1565,101165808427141),(1566,9445863475360981967008),(1567,77378373745326614956474513),(1568,1040435979876712623),(1569,9408839394920540651680),(1570,14647097636781151133702),(1571,76472675441738631538278548),(1572,1153060609606951100),(1573,8855473099851636269140),(1574,127008760733831),(1575,9408965509455546138784),(1576,1153061708313157822),(1577,945897415875457571913424764975),(1578,63140865403075485556377005533702864942),(1579,140202833797318),(1580,124257968726189),(1581,9372026980363782439110),(1582,1540298698364862486),(1583,1135039062660923588),(1584,38387453479834795660148768),(1585,127007552766087),(1586,140202833797330),(1587,124828379849048869466595422),(1588,111225861386506744800010288),(1589,122058140147872),(1590,1153027619828392096),(1591,6936754982421592703121),(1592,8855301943827497287845),(1593,8855121781692070961176),(1594,1071978770998018193),(1595,69521425810964606207918214),(1596,8855391997672062066729),(1597,14429888659),(1598,6494006103054195196039),(1599,314470019275912684102266372134),(1600,15973802182),(1601,8855301925678172479529),(1602,623994323687828678106798162085),(1603,8043708269820587851889),(1604,8855419053362740609158),(1605,138004548583588),(1606,9445872506202152796324),(1607,9445881516150320627874),(1608,1153027619828285585),(1609,38388006895683750760792096),(1610,4685909893919564873760),(1611,1581237),(1612,12987079838376621940768),(1613,1080987620258488526),(1614,936862535100989575),(1615,120960574963893),(1616,936836693155217543),(1617,136354408882380),(1618,14429184071),(1619,936845490254913669),(1620,15385147558008749203492),(1621,9408924951217557602464),(1622,9372080965826292457557),(1623,16040779983),(1624,12987016787981436035104),(1625,12987070831176964505632),(1626,208924121587772),(1627,12987016787981905371153),(1628,12987070831176628936736),(1629,114859759342597481028755488),(1630,14430101702),(1631,1711436584052031547),(1632,1117007068609527953),(1633,103366241058964),(1634,990909028090839205),(1635,14295769269),(1636,959365687951917188),(1637,1711436584052072507),(1638,10330559509787811454981),(1639,11806208974138261053457),(1640,13023964316573926596644),(1641,1135029716073300092),(1642,869298643810926737),(1643,1121522761791119462),(1644,96718677764131257546350633),(1645,117112082899140),(1646,15973802199),(1647,1085476375001964680),(1648,115465402853049207104331808),(1649,11806488233050628382752),(1650,108312969494662),(1651,136899936329864),(1652,5172638446277990141194655717916862),(1653,257506036793989633953746812936),(1654,115465402853036562720612384),(1655,121510330744965),(1656,1720444884026400827),(1657,8892262985418631422092),(1658,8043748802220791185540),(1659,257511174986999933356833144849),(1660,117111143178387),(1661,1139515171947372722),(1662,14905446628855839596585),(1663,132506655146159),(1664,1711471770773463132),(1665,1148548762098712766),(1666,2576145827664243249198766473297964),(1667,19647332235236435579551764),(1669,139104865722574),(1670,15975263196342934249477),(1671,9335115471767049961634),(1674,136900472274968),(1676,127008023117960),(1677,136355616866513),(1679,38388006895683750760775712),(1681,9445818456959310102673),(1682,9408961006405741690977),(1684,37783433354935644885319712),(1685,122408425186410819356295234),(1686,119688342092277903713206338),(1688,1004420928095387712),(1690,12987070831177568526368),(1693,29319919473846178935898120),(1694,1040453574143295654),(1695,45036065872377583996444680),(1696,72845455265533976401526924),(1697,7600927857560291246223),(1698,9482775003198496850098),(1699,13758505093),(1700,1715907196182986784),(1701,13960265861),(1703,29319919527918515347783700),(1704,923346788416626824),(1705,112713230590085),(1707,1040453574143000708),(1708,1720444885033402462),(1709,77380661380312225092485265),(1710,8892267488468502978700),(1713,17114800369),(1714,1144046262788169902),(1716,14020088513050138124341),(1717,136905372475576),(1720,140752589545632),(1722,1035950524204638342),(1723,15503909011),(1726,10367579136662780379184),(1727,1153054009718317232),(1728,140204444229816),(1729,131404995559591),(1731,118210789048486),(1732,7342560826347343609896),(1733,7785255666367503343748),(1734,34156139369260889183625233),(1735,14093884491596093440062),(1736,279807698175895011507852148768),(1737,14429511775),(1738,309514329740872988338164072470),(1741,132506319233197),(1744,15839584452),(1745,815243901531111464),(1746,14765695124),(1747,15503769735),(1750,9445881505703014105250),(1751,140204712829121),(1752,136905171460193),(1753,12544200348022960726041),(1754,1873550777609060432),(1755,120960709206212),(1756,58337681405932864185581713),(1757,1148555360644874433),(1759,12349513901),(1760,4612122917624860639254),(1761,132506252402881),(1762,137454457340082),(1763,9187491980684071280800),(1765,1148555359436914863),(1767,7231862348606625349765),(1768,1153054010859307228),(1769,120960574963860),(1770,1013431976714698897),(1772,140203236540623),(1776,9445881514501254799550),(1777,9445881516150522241214),(1778,1017921280006226052),(1779,136902150922388),(1780,1013423728363954336),(1781,1153061708313141438),(1782,127008023019656),(1783,1153061708514320574),(1784,15975389310328519335968),(1785,2515281262251981731508037960171586),(1786,14430126287),(1787,36875853429412795251048468),(1788,117112082899092),(1790,11806353092076256960529),(1791,17114800353),(1792,16712081633),(1793,139104396001444),(1797,15089914069593136472110),(1798,139102651064525),(1799,12987016787982039588881),(1800,139102651064473),(1801,72544367756494956485935258),(1802,132505044287624),(1803,15101255815),(1804,15101239444),(1808,9445818456959444689056),(1809,14295441555),(1810,15503753380),(1812,1878034033519509524),(1813,14295892166),(1814,1013431976714698905),(1815,123709958095056),(1816,123709957996749),(1817,1135039063399170237),(1818,16980582625),(1819,111225344864159681416273961),(1822,120960709206169),(1823,7674768869354546274440),(1824,8892253978219376681096),(1827,14765711573),(1828,1794263),(1829,14899962071),(1830,950367285595668612),(1831,15053475467550016503874),(1832,61147003104704681136571173945312116802),(1833,101165808427143),(1835,17114218662),(1836,140200685912217),(1838,968375085693083783),(1839,117110941876377),(1840,101166412464281),(1845,96718677692073663508422681),(1846,936857587298738309),(1849,1076486769141743812),(1850,14020088513049064382509),(1855,38388006954232195318513696),(1856,38388006954232195318456352),(1857,15385147560759206117436),(1858,123709689569415),(1859,9445881522748464136354),(1860,122060220211335),(1862,131957436235919),(1864,16711360660),(1865,16711360533),(1866,959381083127947397),(1872,14430150804),(1873,14295916708),(1874,1720444884026613847),(1876,14094316844858177626215),(1877,14093884498193632993367),(1878,14295908505),(1879,130305886814344),(1880,1085494515333382306),(1881,17114800321),(1882,1148554810352263394),(1883,16174915621),(1886,2576128491667288936085707345477676),(1887,11363577188362718978073),(1889,1022438075987951764),(1890,1585320401457225760),(1891,9482747966750479745108),(1894,136349710721158),(1896,262463237744553761983627837444),(1897,152464114477142015958780054190553332850734),(1899,1085498366040055973),(1900,9408965499558397722784),(1901,19948751844240868136501252),(1902,8457975279314839623995480422367238),(1903,32038674249289998237229062),(1906,14093884489946423287870),(1907,140754468700365),(1909,13208364209916566986790),(1910,14899929235),(1911,12148138137),(1912,1121500772364001442),(1913,1067476821644779680),(1915,14093884498193834369086),(1920,89464347790445215167488017),(1921,1062973768954380456),(1923,2150190453584401461496005454520324),(1924,4612122914324849532953),(1925,118211594215559),(1928,21104030009139818081447655068085469228),(1930,314473646385412919117069566022),(1931,6510967953698156456450646360850464),(1933,314474553079777614144354091056),(1935,14093884496543895789647),(1937,6896247072203837819571025601413124),(1938,210472778815035258179799793668),(1940,16980304085),(1941,8276094665860639745236720700375072),(1942,15089828501747556081668),(1943,1711436585125765173),(1944,517249969098023311461261407400700556984364),(1945,14093884498193834369118),(1946,11806479219254303899693),(1952,14905541226988472623148),(1953,8191282214715092369552),(1954,7748766872050630666602952947974206),(1955,129755728085129),(1956,13208620918393929523270),(1957,13208422760010325221414),(1959,13208337187768711503919),(1961,10330568516986596392967),(1962,807226369962101599172454383657),(1963,13577312602189103489072),(1964,8296352310013454361379438493581316),(1965,1148544363917623464),(1966,115465033918169381509677135),(1971,98967322140813),(1972,26296940801510896774078468),(1973,945862663279975253389777682526),(1974,342311506039324676),(1975,26296940792479508129169412),(1978,1711473419906539573),(1979,104466155307150),(1982,8707881124070914588813),(1984,15235268774),(1985,140200686010521),(1986,127008761233543),(1988,227056332455986),(1990,11363487112520941248532),(1993,1720444882952626235),(1994,1639378441399410732),(1995,119688268305299409180672066),(1997,13208364209916567142451),(1999,111225344855152482161532969),(2000,1639371844329504829),(2001,981897982156111924),(2002,1135026966690889852),(2003,1135030815786934396),(2004,58488323989294119146948471849461481476),(2005,9408852893623251181730),(2006,17181909145),(2007,140754602934456),(2008,10330613552982870097937),(2009,1153061709319626942),(2010,15680241429891399876656),(2011,981897982156013608),(2013,14020088505352482988085),(2016,14905446628856040955950),(2017,8264952076524132671509),(2018,1878099459092267090),(2021,8855247886883912065045),(2022,1040445877025013896),(2023,12617949353),(2026,12819202210),(2027,105015709966498),(2029,131404391710895),(2033,15237474528977861886031),(2035,1067465824917815432),(2037,1139548160517701805),(2039,382835106928304134),(2040,382845004546236437),(2041,111225344837137533896097839),(2043,8701468188776658409987367395074069),(2045,106115020120188),(2046,14093884496544566591535),(2047,12349464745),(2049,9335137992517053178016),(2050,999894786331918496),(2051,1315089027296460837),(2052,111225861386506744799698991),(2053,139105067212996),(2056,76171181955672715442585733),(2057,1135039058835308677),(2061,12416524340),(2063,136354543149262),(2065,140204377366732),(2067,74961075454363176883257360),(2068,108203546882508916916019270),(2070,34155954870289456265691158),(2071,309514329408786528776199782420),(2072,9482747976646218530880),(2073,123709890871443),(2076,1121520014354006068),(2079,16174915748),(2080,1540340480276619346),(2081,1035945575193837702),(2082,2150158273491163044391430960373764),(2084,123707407409299),(2092,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613086 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0e0ad834302c5 0x392a684c31b1cb9 0x27f42d44d118af2 0x16343894d138ebe) (w 0x347633c86a49a2f 0x172a690c54909d9 0x349e1f78b0d0d3a 0xbc2697c5510b69)) (q (w 0x252a11fc241047e 0x34ac57842419766 0x15ac68f4bb3850e 0x5fc5cf88c49a3f) (w 0x101c00a4b9f8302 0x32bc62d4cf599ea 0x34ce2068db10b86 0x318269bc94d0cb2))) (q (q (w 0x247269cca470cd2 0x25142f88d4d985e 0x292439289431a6e 0x34de426894d0d4a) (w 0x146423c84551f45 0x357e50e8ef69aab 0x1c1a6b0c0fb025d 0x29244a74c1d983a)) (q (w 0x28241fd8c369acf 0x158c5738a1d0a0e 0x35b61dc8c610fca 0x34b46b7c6b71789) (w 0x1ed63fd87f50f6a 0x23c42df8aef17bd 0x124424686070f6a 0x28744378e370cda)))) (q (q (q (w 0x24ec3f287eb15ce 0x7dc69b804b128e 0x135c562894b053e 0x1ed66b38951129e) (w 0x141c72583bf19e9 0x1a242df8bc50ac6 0x252c6b3895111ce 0xc3a3fdc94f158a)) (q (w 0x176c0ed83fb15c2 0x2ecc6b74ae18bba 0x12442468249153a 0x2b9c4348e370cda) (w 0x251c49d87fb15c2 0x35b41c48387070a 0x359c1dd89511a6e 0x2134562894b053e))) (q (q (w 0x9245ef47fb929e 0x21bc71b866d0922 0x1ed41dd87fb1132 0x23cc6b683870712) (w 0x34dc4a88947128a 0x2b146b3894b053e 0x34cc4a784d7109a 0x135c4268ac51ace)) (q (w 0x23123dacd4d129e 0x5e40bf8b9f19ce 0x18e449c47b58f6a 0x250a3dac94f0f6a) (w 0x1ed64a787b51c6a 0x1e7434e855d09d5 0x1ed449f894f07de 0x12c46ae47b5985e))))) (q (q (q (q (w 0x170c4298c5a8ff7 0x19644738aef881a 0x2f4c0ea85c8973f 0x3e8c34e84151faa) (w 0x2ece2818507101e 0x122c7768e311a22 0x239c5848a330c0e 0x17c432c88f30f6a)) (q (w 0x2f4e48e829f128a 0x3bb4718850b1765 0x181c304848b0ae6 0x21bc33686711eae) (w 0x251c49d88e71132 0x23cc27a87b50b36 0xa7c4a285f10cb2 0x203a2b9cbd3123a))) (q (q (w 0x62c1c285071866 0x2ecc2b98ef69767 0x25e22b9c9450f6a 0x314406a49798a6a) (w 0x2f4e61383ce9767 0x2002628c0d90695 0x12342bb48018b2a 0x34ce1508f0099cf)) (q (w 0x24fa68bc5931a2d 0x1ed429585351c8e 0x1aac18e894c9a6f 0x5040b94d67929a) (w 0x35be0a08fa29adb 0x62450982b1184d 0x335461f42b19746 0x12a46bf4a139742)))) (q (q (q (w 0x2e8e24785a49743 0x16b261fc6131b41 0x6240b8495592aa 0x35ce709870c99ab) (w 0x250a6bcc49b1f45 0x250c22a8d790a8a 0x2d401481289af3 0x1a944a6402980ca)) (q (w 0x35ee30a8da0816b 0x1f4a6bfc9e31539 0x131c104802b06ba 0xa741678c0f00d2) (w 0x2544452856b19c6 0x251c49d8d63096e 0x21243d8878f0fde 0x14ac2d6883d13f6))) (q (q (w 0x1ed46bc817f0916 0xae6b38939129a 0xd741aa862d0459 0x2ba471b86eb139a) (w 0xac4a5873b053e 0x21bc2cd86c9128e 0x1fbc617891d1086 0x122c29585ad1092)) (q (w 0x24e46bc817f0f6a 0xae05a894d1ace 0xe1405c809d02ed 0x37f414e80690a3e) (w 0x12dc24e88a51f46 0x355401585f11296 0x247442487750fde 0x14ac2d68455185e)))))) (q (q (q (q (q (w 0x25346bc817f0916 0x5da015cd671272 0x147c1898385015e 0x22947d189511bfa) (w 0x355425b849d1a4a 0x20f442487ef08aa 0x5fc245852b0b5a 0x359c49c894d1af2)) (q (w 0x17b41818d44813b 0x2d0c7d1841d0a36 0x1aac6d885c308ea 0x166c6b3873b08aa) (w 0x25343da86c91af2 0xac4a2809d016a 0x10144a68c2f123a 0xfbc477402b929a))) (q (q (w 0x2d342b0409d961a 0x2d622a843d08ee 0x250405a8e4b1f45 0x1b246bc859b0056) (w 0x11546aa894d0f6a 0x2b9c50e8f448057 0x164c7d140b98c52 0x10a47d143138b1a)) (q (w 0xf4a214c8e719ea 0x33d4210402d805a 0x137a22ace0d07de 0x142228fc4db005a) (w 0x33d428345618d42 0x14041fd85da99c7 0x17b2692c4bd0d1e 0x195420685c304fa)))) (q (q (q (w 0x1fc6c5464f8c9e 0x35e66578c749aab 0x25e1f6809708c5 0xfb632085911671) (w 0x136a328c1870ca1 0x374a59cc0e706ee 0x28a26c2c4cd01ee 0x147a6c5c0750816)) (q (w 0x336a28fc4bf0aca 0x103c283831307d2 0x154451c4cdb8992 0x1ad635a8a9c9b2f) (w 0x336c194c1070651 0x29c6b74cdb9d42 0x3126b7c17502e2 0x309c5eb4d998142))) (q (q (w 0x154a5ebc2af12f6 0x61c05f45538d76 0x367e14086549b3b 0x15c47a0844f0f7d) (w 0x356437a86cf0da2 0x1d7c50e888f1d4a 0x1fda6d4c6b10f92 0x93c13947f78ad6)) (q (w 0x12ac65042738682 0x25ec1c88f769b57 0x2bc0b64391830e 0x36f616f813f061e) (w 0xc3a6e4cf7d08c5 0x141c35083fb1e92 0x15f47d24dcd8a06 0x15445a54dd78136))))) (q (q (q (q (w 0x112c7b64b4b8342 0x3e12225c4e109be 0x134c55c4ddb8822 0x96c5ff89dc9573) (w 0x37762e181d30b92 0xc1456b8d9f0bd5 0x21f416c811305f6 0xc3c23f8341003a)) (q (w 0x6c16c85c30bda 0x134426686990466 0xbea6efc4d301ae 0xd0616c8341060a) (w 0x116c3128a310039 0xbd46fdc5cb0b92 0x170c08989eb06da 0x134426686990466))) (q (q (w 0x377c2f54dfd89a6 0x170c06b8dfd0682 0x27ac17b8dfa8683 0x1afc36283490eaa) (w 0x8cc1a086a30696 0xbfa1a0c2d90b86 0x74c2e4825b01ea 0xb642e181f10476)) (q (w 0x367a1a4c3410036 0xbdc38185c90c2a 0xc3c18586a30476 0x6c16c80d71526) (w 0x17ac2f6847f0682 0xbfa06bc5c30692 0x96e0e985c904b6 0x35c12d8a930475)))) (q (q (q (w 0xb642e1801b0682 0xd062e18dda81af 0xd04405804b106d 0x30a4487434981ae) (w 0xc1a1a5c1b5003e 0x3fec6ee88150736 0xb641888bd901ae 0xd2c48b43078b86)) (q (w 0x170c5ec83488623 0x7cc5ec83de8693 0x170c2f585e9036e 0x376c67241b781ae) (w 0x10dc3128b430b92 0x170c5ca86a309aa 0x18ec1a480d705b2 0x376c1ee4349836e))) (q (q (w 0x74c12d85cb007a 0x1afe06b82d90b86 0x1d5633a8b331305 0xf7462d88378b8e) (w 0x170c1a083df0876 0x1afc1a481b701ae 0xb6454985c317b2 0x19d459989128693)) (q (w 0x6d400f890f0b92 0x6de2e181b70692 0xd262e58a1707b9 0x17a40f983df03ae) (w 0x28fc06b85c30bd6 0x10fc4184a17836e 0xd261a481d71853 0x74c12d84e90b95))))))) (q (q (q (q (q (q (w 0x18043818ad70d46 0x7cc2f68a93061e 0x35c16c85c30692 0x96e50b81b7147e) (w 0x376c5ec83ef106d 0x170c0db8a1704b6 0x10647c241b781ae 0xdb431e862484b7)) (q (w 0xfdc17f85c9002a 0x170c1ee803d19ca 0x2d9c3aa8830807b 0xf42e585c703ae) (w 0x7c435f823b1652 0xb642f685e9183e 0x170c0db825b01ae 0x243a01ec1b7081a))) (q (q (w 0x10f432a401f803e 0x156437340d78c0a 0xa3c14d822c836f 0x3d40828c2883e3) (w 0x233402588ce86db 0x249402589268833 0x1afe54d8c8289d3 0x1c0e18d83990795)) (q (w 0x30a23aac7130b8d 0x12c4d448318822 0x14c428b48379332 0x15347db490f8982) (w 0xb7c55e4a178a82 0x307e1f78d7a9537 0x1662641c4a90855 0x2eb26bdc433086e)))) (q (q (q (w 0x12e452b4d9f838a 0x2ce659c84e494af 0x37764f6826d1ab1 0x22024f9c9f309c1) (w 0x5ca2a6c5410a9a 0x2f5c0644ddf827e 0xca6084832897af 0x23aa4b6c19512d9)) (q (w 0x165c62148eb832a 0x2f7e2fb8bde9887 0x2d266ac39719a9 0x170c0dd40b588f2) (w 0x290652088da8377 0x1d6a67bc29d19ed 0x111c6f9475b81be 0xd1e2c383469be7))) (q (q (w 0x8a676982291781 0x2f0646e80e9129d 0x13647dd8bb51951 0x13661ad89fd07ca) (w 0x3d9c1a1825302c5 0x232412e834284a7 0x1cd40d485ba84bb 0x137c3bc802c8b77)) (q (w 0x375c2da402d89b6 0x2ed61f58c3e8ef3 0x78e2a2857d03c5 0x35620a1c2e10285) (w 0xd7466745d58baa 0xb65e3802c987f 0x3cb416b8f890861 0x8ac6b48111021e))))) (q (q (q (q (w 0x3cb421885f70bfa 0x50409e8c888457 0x1acc28686d085af 0x32263978d228a1b) (w 0x10243258d650841 0x186c2314d2381aa 0xdfc0b1461b8132 0xfcc2e54dd78aae)) (q (w 0x29762e18a5c9bf7 0x6ca6d5c0931b55 0x12e46a04dfd8aa2 0x381671a89c09a83) (w 0x7441fc8ec30b95 0x163c0c281209c0f 0x383661789349c13 0x3582709c45d1b41))) (q (q (w 0x1a742e44d6180fe 0x387651586a49c37 0x387e48b8fd713d5 0x28ae4b38a2b1761) (w 0x1a92713c3170a79 0x31a22fcc59b0bf2 0x28e47264c698be2 0x30961f78551184a)) (q (w 0x38c61718e0d03ee 0x2d0c008843709a9 0x106a008c69d1c9a 0x10ac21080351c4a) (w 0x13560078433094e 0xb3c3038fb50f15 0x1ec01a88bb0b9e 0x270c82185f10c52)))) (q (q (q (w 0x3c26a8b430b86 0x166c515829f0cb2 0x37fc4f08e0d0bf2 0x2c5a26ac43911ba) (w 0x21a41fe8a55143a 0x273c3368b2b10d6 0x17c425f829f130a 0x1bc20d4b178c52)) (q (w 0x31421584210902 0x33dc45d84b50342 0x6f47b381d9049a 0x17c458b86070b9e) (w 0x7dc2df85c31386 0x28ac17185f91c1a 0x26ac6ff89e10b36 0x38c44cd843911ba))) (q (q (w 0x7dc26a8de509aa 0x20520d0c2e31c1a 0x2440b78ca1027a 0x16bc7d28651014e) (w 0x65425a87790a8a 0x20843c782cf1176 0xf941f983eb09c2 0x28ac35289170342)) (q (w 0x26ac25f8e0d0b36 0x38c44cd843911ba 0x135660a87b48343 0x181c59541a18342) (w 0x173c3bcc3fb0b7e 0x3e941f584210b96 0x28ae2fc8e0d1f4e 0x28ac40a83eb16fd)))))) (q (q (q (q (q (w 0x34447768fa71f4a 0x2784314840f0b06 0x245c42985f91bfe 0x3e941f584209457) (w 0x214c5158c231f4e 0x2bba429c1a1122e 0x37fc2fc8659122e 0x166c4298e1c8bf3)) (q (w 0x6860d085f91386 0x30545e08e191335 0x6860d080dd0872 0x296a294c1410a51) (w 0x19722a0c4cb0a82 0x158c5f145f981be 0x1e3c42487f690a7 0x9c2254a2b8f0a))) (q (q (w 0x12fc3fb881709c2 0x1d1c1e084e095df 0x20fc41e8a5513f6 0x2772577c4bf15de) (w 0x33347b74b178342 0x29c427085fb038a 0x12fc3f387e914aa 0x262c52a89d09c1b)) (q (w 0x33340878f2d0896 0x1fcc25f85fb038a 0x36843108b4293a3 0x1e1c52a84e107ca) (w 0xd44089823b13a2 0x353c2998e0d15d2 0x170c25f84d709ea 0x1674337411382fe)))) (q (q (q (w 0x3e3426f8cb10efe 0x2afc52a886f1092 0xa7c3c3878b0f1e 0x295441f8cb093a3) (w 0x43c796844b0862 0x27442fd81c5199a 0x5fc3f981130ad2 0x10e44a78bc111ba)) (q (w 0x36ec4b3803d0756 0x12fc48b8985139e 0x27643248627126a 0x26e44ee8db10c76) (w 0xfac6d04113962e 0x2e543608fa50c42 0x1a924e8c475122e 0x19244e881130dfe))) (q (q (w 0x277458b89b91b62 0x17c46b189d88227 0x24d44ee81131386 0x333432e874693a3) (w 0x33326ddc787104a 0x112c1a98a9d1456 0x2afc52a8edd1f1a 0x44470682871b76)) (q (w 0x1fcc5f7872d0a66 0x15ac25f817f1a9e 0x273c4a78bc11b77 0x237458b89b9130a) (w 0x383418b8e1e9c1b 0x276421c873112ce 0x27444f089350be2 0x34344104e1993ba))))) (q (q (q (q (w 0x2fbc2708e1f9e5a 0x216446e8bc102fe 0x12fc4c285f30872 0xf44ee8b171372) (w 0x36841f285f39386 0x1a9c39d86750cb2 0x27841d7856b126a 0x26e44ee8db113a2)) (q (w 0x38c670c89c3162e 0xf947b680211bc9 0x1cb429981110be6 0x5fc0868d4f17de) (w 0x38c419188dd1782 0x170c01e8627129e 0x12fc4c289cf1b62 0x270c2b5893513ba))) (q (q (w 0x26e44e889e11c32 0x2bbc094410d962e 0x2fbc088872d1456 0x17ce58b89b90ad6) (w 0x21c47968d0d1059 0x2fbc29985f30862 0x273c0bf8d4f0fe6 0x26e42b584bf130a)) (q (w 0x10e446e45f3962e 0x28ae4ee85f3129f 0x2772577cd6b13b1 0xa0c0614bef943e) (w 0x2d0c7b3823b08ae 0x37ec03d81d51b42 0xb7c40a897b07e6 0x170c6ed8bef05c2)))) (q (q (q (w 0x19645d288bb1b62 0x27444f0856b122e 0xc1c5e08b171372 0x10e446e8e191386) (w 0x277449a810d12ce 0x4344b3831d15de 0x44c4f040c393ba 0x44e6b189e0821b)) (q (w 0x3542183cd1d0841 0x5046b949d187d6 0x30f41664aef8d82 0xf441e6824f183a) (w 0x28f435342cd8732 0x28f64ee8967063a 0x27743da82d9143d 0x1f2441489c297df))) (q (q (w 0xd441ba82ed10c6 0xb4416f81db1b72 0x245c1cb8a1f061a 0x22ec4ee831d0186) (w 0x26e42b580e9174a 0x24d44ec8bef162e 0x28f651e89e112ce 0x30ea5f7c0ef1bcd)) (q (w 0x205260ec9dd063a 0xc747294bef97de 0x30745f74c3d93ba 0x23740c78c3d13ba) (w 0xc746b58967147a 0x277251ec96713ba 0x18ec5d944d589aa 0x2e445c9463b8e2e)))))))) (q (q (q (q (q (q (q (w 0x1a6c3618fa50952 0x245c38587070b1e 0x1c22361c3ab1bde 0x7d25c9c6c10b1e) (w 0x171c7c08d8306fa 0x3e94254861307d6 0x18ec36186431726 0xdf638b83ab1bde)) (q (w 0xdf44f08dbb1455 0x26144e788dd1782 0x13541718b171372 0x10e44ee8935147a) (w 0x7043a9437d93ba 0x24d421c8e0c8c77 0xebc375873b1666 0xdf458b89dd147a))) (q (q (w 0x23745e085f28d87 0xebc375873b1666 0x28f44ee8b1706fa 0x27747d686c3126a) (w 0x28f41d786eb0e76 0x27722f9cb1706fa 0x18c60c46c38872 0x3ea20efc1df0222)) (q (w 0x27ec42484e113c6 0x1e1c3c2878f14aa 0x12fc11881290382 0x4112515c17f0fe6) (w 0x20fc2fd89e31962 0x205c52a878f13f6 0xf4a599c4bf1042 0x112c299810f205a)))) (q (q (q (w 0x19c59984e109be 0x5fc3f981df1456 0x270c36188dd1782 0x30c25f8985139e) (w 0x276414f8b171372 0x28f426a82e306fa 0x17cc08640c3926a 0x30bc4ee40c38186)) (q (w 0x132c6e240c38186 0x8ec7d282df0d8a 0x170c48b8cff1462 0x171a086cbb5183e) (w 0x30b20efc3eb1fce 0x3c616c810101e2 0x3cb403180510389 0x40ba028c0e7071e))) (q (q (w 0x9ac02884df1c3e 0x2a7467e89cd04d2 0x12fc0bf84310f7e 0x2f8a028c5650ad2) (w 0x254436687170d5e 0x15ac224894b129a 0x34d46598cb10ac6 0x295456e883f111a)) (q (w 0x358c120410182fe 0x25445788cfd139a 0x7143588b69129a 0x1fbc3c78bc710de) (w 0x20fc421835d06aa 0x111465989ff1092 0x40426f84db089a 0x12fc0bf893b128e))))) (q (q (q (q (w 0x24fc4a0884d0186 0x1e3c0e28f248203 0x136c080817f1276 0x24fc25f84df01ce) (w 0x15a428f42419282 0x251c12088491a6a 0x2134061810102fe 0x48a120c93f1282)) (q (w 0x159427b8431071e 0x34d466580510ad2 0x20fc4468cbb038a 0x295456e87ef0f1e) (w 0x30c08082411042 0x24ec4a3893f109a 0x4a2028c94102fe 0x32e2080c1230f6e))) (q (q (w 0x15a42b284311316 0x12cc57942419e56 0x25346178c2484d7 0x135c29a805086fb) (w 0xe3e0bf8cb280a3 0x135631681dd0bb9 0x204c35481dd0eed 0x19c433684970c0e)) (q (w 0x225444c8bc710de 0x1bec0bd835506ba 0x23cc57f8f1b1dee 0x19642cd8947128a) (w 0x359c49c829f097e 0x37fc4a887b50d62 0x10e4462837d127e 0x18942b18ef289ef)))) (q (q (q (w 0xfec11784f91e06 0x147e2e18c1b0376 0x38941f589491add 0x81403481bd114a) (w 0x147c0ed83050412 0x1ed43648b351692 0x1aac0fb8439118a 0x41644c342058316)) (q (w 0x27b41aa8b870c5e 0x3cd41da8ffd0dea 0x1ac43f48889112e 0x196410284f68be7) (w 0x37fc4a885f3097e 0x24e41be893f053e 0x251c49d87b51ace 0x203c5028c80840b))) (q (q (w 0x62c61981751ade 0x13e41fd8c5a89ef 0x13dc2b185870d53 0x147c6ed83050d87) (w 0x8142f889450b86 0x25440c585f3166a 0x7dc14f86ab1bfe 0x24e4364893b128e)) (q (w 0x12fc3da86591ace 0x8166a6837d127e 0x27f45e38b870d9d 0x15bc3a2866d10d6) (w 0x137a28fc6b10ae2 0x3d0482c8a5516d2 0x182c44a840107fa 0x147c5848bc51e2a)))))) (q (q (q (q (q (w 0x23cc1be893f097e 0x251c3588389070e 0x196421c88c51276 0x24e414f82050f6a) (w 0x24744a285f11ace 0x372228fd039185e 0x181c2d885af07d6 0x416436684f7101e)) (q (w 0x251c313862f1902 0x2e6c2e18ddb1276 0x1ed46b389390d62 0x15c482c8c5489ef) (w 0x2e6c27b8ea51ab2 0x24ec4a38889112e 0xe1c1c486b10d4a 0x37fc4a8837d127e))) (q (q (w 0xe143da8d671272 0x13de1028c2f0a3e 0x12fc27b8b350d85 0x19641be8ddb127e) (w 0x147c6ff85c3070a 0xafc1594205840a 0x814700894a8567 0xdf60c58c34840b)) (q (w 0x8144a085830ae5 0x24e4352871912a2 0x30bc700894b1ace 0x2504700894b173e) (w 0x8163528719040a 0x13de280869d18bd 0x250a280c73b0d49 0x140228fc2051a6e)))) (q (q (q (w 0x814364860d0cb2 0xc4c22187b51ace 0xd54143876110b6 0x21245a882490fde) (w 0x23140bf8d351402 0x24e41028943128e 0x30bc48e851f1ace 0x336c49f86b10ac6)) (q (w 0xc4e3da859512a2 0x130448780cf1a9d 0xd747a08c310f2e 0x2d8c740883f06aa) (w 0x33e35885a716a2 0x66620780850331 0xc4c2b9c1170809 0x3bb41f988648627))) (q (q (w 0xc4c283840f0626 0x239c7258cf48be7 0x1b2418985f309ee 0x1eac56946c38f6a) (w 0x173c49f81bd071e 0x1ed401584571c8e 0x250c24a8d671272 0x181c6c646fb840a)) (q (w 0x1bec21580351e8e 0x17c43618d47114a 0x10347768865128a 0x1b244a584f7081e) (w 0x147c10289430f6a 0x15cc4628313123a 0x17cc6178d671272 0x12a45bf903e8a3f))))) (q (q (q (q (w 0x1b0e34e85028ae7 0x10a237dc3130b96 0x15cc37d80351c96 0xc4c7768a7910ca) (w 0x3a8a189c51f0be6 0x2c92214c4eb198a 0x147e34e8e4d006a 0x15428f832909dd)) (q (w 0x10a40158e2b0856 0x24e4028893f03ee 0x250c3da83131ace 0xfbc49f402b840a) (w 0x24e43da80510056 0xc4c10289431ace 0x297c3fb402b9a9a 0x136a028c7e50fda))) (q (q (w 0x1012102c535097e 0x280a015c94d0056 0x2e545b643138122 0x4f406d43298476) (w 0x10160c58d2e81b7 0x1b322b9c595104d 0x17ce29b85a50892 0xb3237dc72b154d)) (q (w 0xb363908fab1426 0x109a202c5890809 0x424750405b80b6 0x1eae36087088e57) (w 0x61c0b981511ab9 0x15243a547b5814a 0x2a747fe8bca8e97 0x11c64f686f508e2)))) (q (q (q (w 0x2e2c52a865b1b69 0x377a3dbc53509be 0x1fce4bd82bb0736 0x2f123fbc03d0055) (w 0xcc4355480fa052 0x26ac061899a8663 0x21363998bb09027 0x219608380f71851)) (q (w 0x6aa452c1071445 0xec6f241ab81d2 0x23161f78b0d164a 0x25e2411c0e91045) (w 0x13476848e78ad6 0x2d8c1af835704da 0x3a0452180e301d6 0x239c1b086b11a3e))) (q (q (w 0x9b629a84bf0ad6 0x21721b0c57d0a51 0x1cc6144529889a 0x108242ecd61025e) (w 0x1cac01548f38816 0x35dc2688c2a8e57 0x398461d8c2905c2 0x31b460449179ca6)) (q (w 0x5c4242816c923b 0x24e63ae89d6890b 0xaa49dc0530619 0x91c178493f998e) (w 0x250e67a85089283 0x3124a2c5371e21 0x1c5417540c5830e 0x227444b875f166a))))))) (q (q (q (q (q (q (w 0xd4c75f47159d56 0xa1c7e0811e928f 0x204c6bb83dc823f 0xc442e1810d1bb6) (w 0x19d42e385c9007e 0x4362e180d50d4a 0x355a188c4391199 0x225475588cf1822)) (q (w 0xbc24a4c35b1952 0x96c06e88cf1b52 0x2cbc2658ce509da 0x14ac29a88cd0eaa) (w 0x22fc46a88df1292 0x6d401e802b06b6 0x170c2e4803f037a 0x16ac2338bca8eab))) (q (q (w 0x27f452f8cb50d9e 0x226c1eb852f0a6e 0x15ac38a8d1f112a 0x26324a4c6b11d56) (w 0x148c302494b87de 0x13446e285030c0b 0x252c12d8ce505c2 0x3c240bf882f1292)) (q (w 0x6f4119823d0eaa 0x19d42e385c91e06 0xd6c61784390d4a 0x196475a863d021a) (w 0x354313803d0056 0x2c2c4c6410d8b86 0xfe470947559dda 0xfe62e1876516a6)))) (q (q (q (w 0x263420683f309ed 0x1d541a08c2907f2 0x170c06a86fd0dfe 0x166c08686a50e76) (w 0xf40158f09075e 0x368412b832889ef 0xfe41f98dfb0022 0x2edc617801f0b86)) (q (w 0x166c08686a50e76 0x13dc27a803d075e 0x32c07287528eab 0x7141208c290202) (w 0x1fb45388a5f1bb6 0x24944cb8ae90fd2 0x5fc2e1896b1326 0xf40158f0906b6))) (q (q (w 0xbb406f8832905f 0x30a44188da69067 0x13dc3aa882f1616 0x170c06a86fd185e) (w 0x166c08686a50e76 0xfe461444f7875e 0x317a1fcc5c31616 0x2d9c3aac40d07e6)) (q (w 0xd041fc88131dda 0x1bf437f84f713b2 0x1a9439d85c301aa 0xd061d7859b021a) (w 0x2f9227bc5c30ea9 0x75419444d989b2 0xfcc6fd84f70022 0x30bc00f803d0b86))))) (q (q (q (q (w 0xfac46b4329976e 0x3bb46a284d30022 0xfe41948c2905c2 0x35437e86ff007a) (w 0x1a9439d84750b86 0xd0408683af0b36 0x170c6ed8c2f0872 0x1b042698dc48023)) (q (w 0x2b5c77881d8821b 0xfac6d08e250c42 0xf423a810d003a 0x1894781410d85c2) (w 0x11d666885a68683 0x23644ec8f09132d 0x29a41418d9c89ef 0x109c3008d230976))) (q (q (w 0x3542cd8a490856 0xa0e2e18011077e 0x12541678baf0cdd 0xd41414755853e) (w 0x170c1f98dfb1ece 0x113c3bf4283807a 0x12543aa85671596 0x93406288af174a)) (q (w 0x8ec11e8c051ece 0x11942418487028a 0x3a454986551aca 0x26344b789ad02fe) (w 0x189c2e184e90832 0xac03c834b0d92 0x4346bb82e1007a 0xa0c47c8c2907ca)))) (q (q (q (w 0x441a580d5007a 0x4450885c31bb6 0x2924657864e818b 0xf403c80c5134e) (w 0x10e400885c301aa 0x314617879c818b 0x2b1400885c3007a 0x13446e240118022)) (q (w 0x170c12d8ce505c2 0x10342678504818b 0xa0e0748a1a84b7 0xa0c4ab84cb1189) (w 0x2564755889514aa 0x231c4b3896104b6 0x30bc21c8ac5176a 0x3ad4398863d12d2))) (q (q (w 0x354313803d0056 0x1cea12dc0110b86 0x376c35283f90dfa 0x3542cd834b8b86) (w 0xf408b80790b86 0x4862c781208c7b 0x376c194810d1851 0x205c50e8eab12d2)) (q (w 0x259c31e89570506 0xf4015811700f2 0x7c2e180d50c4e 0x192c327410d8fc2) (w 0x1bfc32a43298c92 0xca42068507195e 0x25642e180d50d4a 0x46008825b021a)))))) (q (q (q (q (q (w 0x4206aca1d1d55 0xd46f640118eba 0x3684712825703b2 0x1bf4300410d807a) (w 0x3c0c062822f1552 0x1a9401e85c30b92 0xca672489b284b7 0xd0462d822f0c01)) (q (w 0x116c19487251bfe 0x33743528caf04b6 0x4401e85c3021a 0x1f9c3468e28821b) (w 0x3640bb425b9732 0x120c24383f90d46 0x35c6d38303060a 0x8cc30081bb0caa))) (q (q (w 0x1c941a080d7845e 0x1a9401e86ab0b86 0x267c03c873a81b3 0x36622d80d88377) (w 0x1c9406c80d71e05 0x1aac35285c30376 0x35e01e875d0872 0x181c06cc68d1ad1)) (q (w 0x1d7c44685c905da 0x27cc4108add037a 0xd6c07484bf09c2 0xc141a5898e860b) (w 0x26e44ad88d1133e 0x170c06b8a490e32 0xf4015875d0872 0x3abc5a140d78d4a)))) (q (q (q (w 0x95c0ec80350b86 0xca6712803d1b42 0xd0603c8725133d 0x2ae46e285231c5d) (w 0x10741ef801d09a6 0x170c1f583f30812 0x7cc18181bb003e 0x35c2f585e90746)) (q (w 0x1aac1a0832907ca 0xf42e184390d4a 0x6844dc40d78eba 0xc0e2bd87aa8377) (w 0x35e008810d01ad 0x3712086ca4b1ad1 0x355a194c6c50a36 0x172401f80c50c0a))) (q (q (w 0x3ad411986150b8e 0x2ca44d940c58b86 0x3c0c11d861305be 0x33fc01e8bb9018a) (w 0x380447f8ac50b86 0x2db42908650818b 0x1d9462843418d8a 0x12040a281771096)) (q (w 0x22c41a089b308fa 0x2b6c44787ef181e 0x19d416f8d690bd2 0x8ec7ea86070c26) (w 0x23fc2e18cff1e06 0xac4ad835b1252 0x36a43a44145807a 0x17ac265862709da))))) (q (q (q (q (w 0x7cc6d384170032 0x263c1fa8d851096 0xf940de803f060a 0x8f430a85c70b92) (w 0x26c44b986a5028a 0x2344062899f0d62 0xd6c2e18eb51376 0x10e456281bb12b6)) (q (w 0x380401e802b0eba 0xb4427386a2828b 0x6f418282eb131e 0x14742e385c907ca) (w 0x223c3af82330c2a 0xd6c4dd852b16f2 0x10244d941f38376 0x19d416f85e90652))) (q (q (w 0x7cc781823b0c26 0x256c062899f028a 0x1a9470088d111fe 0x3ad467f8ac50872) (w 0xac2e1875d01ae 0x466178011007a 0x10fa01ecb591399 0xdca062c8ab09ba)) (q (w 0x361421f40d79a56 0xc7446341459472 0xd743de41f38646 0x36606c82ec860b) (w 0x208456e875f111a 0x68c166432986b6 0xeec7978070859b 0x297c3f3888f0482)))) (q (q (q (w 0x5fc3e88abf0ebe 0x1d4c120434186b6 0xe8e08082408697 0x3a440b87b701a9) (w 0x1ac42b584bf0506 0x286c4488eaa81ab 0x3c24074896912b2 0x152c2af899487f3)) (q (w 0x39ac53e89ec882f 0x30a21fc56b083b 0xbfa240c04b1436 0x298a07cc2dd01f2) (w 0xd3479842dd8546 0xd6c26c87cc8907 0xd6468244d38a6a 0x13763238de089b3))) (q (q (w 0x34a273c4cb1a41 0x2e4456b40d38812 0x146e6268c628813 0x154a28ec5c3077d) (w 0xeb40b945218e1e 0xdac6374173814a 0x3d409e817308be 0x564048845e875b)) (q (w 0x64643452382e6 0x3a1451645539392 0x11022bdc4a70936 0x15142a94441802a) (w 0x154a2f4c5552066 0x642204553803a 0x152c2af85528883 0x18061a98a648a97))))))))) (q (q (q (q (q (q (q (q (w 0x151e2a385590aa5 0x32da302cf091319 0x17a231ecfb113d2 0xce638c876d0672) (w 0x19b433984470fbd 0x19263588b98888f 0x3612250c7250941 0x14ac5e1464b8aa2)) (q (w 0x28742ea46758b6a 0x164c6bc45d593f6 0x37fc49b46a399ea 0x157451c46c59252) (w 0xdc61b8802a8dfb 0x24942b188271585 0x24dc35881ab16a2 0x1c6650b85248dff))) (q (q (w 0x3cca3a4c47d1c55 0x156c6db475596de 0x1e763458a448edb 0x1eae24685690b49) (w 0x38fa3dbc0ff1511 0xb2409c19f058e 0xb625f89fd14aa 0x23d2417c5971db1)) (q (w 0x1d7449948318b2e 0x24ac00889329123 0x10ac3b28d88918b 0x13ac266869d0842) (w 0xfac48a476587de 0x15f43588fb71e2a 0x166c2da809b0d8a 0x2456820842091af)))) (q (q (q (w 0xd6c084c1090055 0x1a0c3834949923e 0x165464746838c86 0x14ac1fa8db69297) (w 0x247c1ad888f16f2 0x3adc17843f58eba 0x24dc1ad83f50ebe 0x1d7448f89351ac6)) (q (w 0xfd62648df901ba 0xfd44928f091a29 0xfd649a875d123e 0xfd44a6cc150055) (w 0x14d460a8bda87eb 0x254649a89250eba 0x1f324b0c6eb0a01 0xcac015835b1d26))) (q (q (w 0x1d7448f86eb0e76 0xcae49a85350b36 0x25e640481851875 0x16544bc8e8914fd) (w 0x21724bccab309a2 0xd6c3e6818501ba 0x2acc268897914ea 0x1d7448f832b126e)) (q (w 0x24d41fa89250a6a 0x1db2195c9511186 0x2b0a195c32b07d2 0x42454443e99842) (w 0x228c450879087eb 0x1db64908bad00ca 0x228c04981870a25 0x2a0c2d5848b0166))))) (q (q (q (q (w 0x24b449082850eda 0x43c02184370886 0x278c115479180be 0xbc42978693004a) (w 0x2afc4fe875705da 0xd6c3f287e713f6 0x8fc1698bdc8457 0x1db4424875f05da)) (q (w 0xeec14282650f22 0x44495822b1cd6 0x247c1ad817f086e 0x248449684430eba) (w 0x35fa21bc10f0086 0xeec34982d304ca 0xbb42c2852f1cd6 0x2afc3ab89fb0fda))) (q (q (w 0xd6c3c387850f1a 0x10dc094476d82fe 0x3dc404876d0246 0x5fc54480dd020e) (w 0x44495892d1242 0x10de3ae891f0886 0x249c21b87b71185 0xfd6195893507ea)) (q (w 0x10c1918c7714a1 0xd6c3e68185188a 0x1d7448f80111242 0x389c5ed44378a6a) (w 0x1d7474888c30f23 0x249449a87b78a6a 0xfa469a48a187ea 0x295441f817f17b6)))) (q (q (q (w 0x14d43ae891f0902 0x3f401543e9924e 0x25e61ad87cc92a3 0x230c07ec0fd0056) (w 0x14d445080dd07d2 0x24d419583f5124a 0x3f2195c75d123e 0x1d7448f89350a6a)) (q (w 0x3fc49240fd81ba 0x16347db40fd81fa 0x10546d143f59bea 0x39247db85930a0e) (w 0xcac49a8f090056 0x1d7448f80fd1186 0x13241fa8826882b 0xfd620a89250656))) (q (q (w 0x249220acc030055 0x228606e83e9150e 0x261e0bb814702e9 0x3dc40480ab0756) (w 0x22847db8597020e 0x228606e83e9124a 0x1e1c3b685370ead 0x24b44908109132b)) (q (w 0x249c48f80111256 0x3741f489251292 0x4342c249b98eba 0x9438a410d8486) (w 0x2a744a2874f07fa 0x8ac1dd810d1e82 0xe1c1c4852f0a6e 0x1ac4084843f1a3e)))))) (q (q (q (q (q (w 0x44408788a1126e 0x25244dc81230252 0x248449383e9124a 0x374008892b125a) (w 0xfd43ae891f02fe 0xcac49a80fd1186 0x3edc67a8cbc81fb 0x27fa121c8e31c92)) (q (w 0x90a1f4c4910c12 0x11e43a443f58656 0x146619585191f6e 0x1c560bf876d0251) (w 0x1c54115810d0775 0x2a742188f2d01ca 0xe1c1c4852f0a6e 0x24dc37f86b1087e))) (q (q (w 0x24ac49689210b2e 0x5fc232835b0022 0x2022086c75d123e 0x10c43a980431472) (w 0x290c06f80e50a6e 0x5fc0868dc10dba 0xd6c2b1892d1242 0x436232875d123e)) (q (w 0x9942c2851105d9 0x40a115c3b70776 0x14bc5a8410391c6 0x40c461443f8d66) (w 0x13b425e84cd021a 0x13b42658fb7124e 0xcac49a8519129a 0x230a081c3f501fa)))) (q (q (q (w 0x389c015410d9d22 0x40c3db89248a23 0x3692081c0fd126a 0x14d4492852b01fa) (w 0x3f45884519926a 0x247c0bc817f1186 0x1d743c846ff8eba 0x139c49247499186)) (q (w 0x1db67db8e910e92 0x1c5c24e84091bdd 0x4c2204c8e30c82 0x2f82098c185064e) (w 0xfa421b8a83087e 0x24c4098802b06b6 0x247c49689210812 0x20fa098c4650eba))) (q (q (w 0x1ac406785a7178e 0x1d2409889371586 0x44495892d1242 0x1db4493875d123e) (w 0xfd408185190dfe 0x33e49a832b01fa 0x2492081c7171bdd 0x24dc1d58103013a)) (q (w 0x1d7448f835b1a3e 0x3f4195876d019e 0x146437f83f5124e 0x2fdc7ea40cf926a) (w 0x238c18b82d91806 0x33e07e80cf0056 0x3bb4724857b0a05 0x3af429585b5124e))))) (q (q (q (q (w 0x27f47998b790ac6 0x18243f287e7143a 0xd6c5cc83bb0c16 0x248435583170056) (w 0xe1c35888e3125a 0x3f64958aff0712 0x20ca098c3ab1725 0x87a193cedf1dd6)) (q (w 0xaa10dc21b05ee 0xbf401542f786f6 0xcae4f5802a85fb 0xaa17dc2fb0055) (w 0xbfc0154317862e 0x416082802a85ff 0xaa07ac0f50055 0xc54015410b8216))) (q (q (w 0xb6616c802a862b 0xaa179c2f30055 0x74c01541cf839e 0x75e0eb802a83a7) (w 0x76219ac2e30669 0xb8c1c141d985c6 0xbd617a802a86f7 0xaa1bfc37f0055)) (q (w 0x2ffc015438397a2 0x10de29e802a8813 0xaa1b5c36b0055 0x2d1c015451995ee) (w 0x9e613c802a8a7b 0xaa37fcc970055 0x330c015474998f6 0x1e466df802a8edb)))) (q (q (q (w 0x39323dbc92f0055 0x2d54015480985c6 0x17162e2802a9067 0xaa41cc8390055) (w 0x2bd401548a19dde 0x25161718fc2925f 0x3f2a22fc45f0055 0x3f3c01549b985c6)) (q (w 0x27a6571802a9393 0xaa47cc2e311f1 0xb8c03e49eb97b2 0x1e6171807880fb) (w 0x32121a1c2e30685 0xb8c0a649ff85c6 0x280e67c802a829b 0x2f02129c2e304a5))) (q (q (w 0xd240154a1185c6 0x284e6cd802a8693 0x9721b6c36d0055 0x375c015425d85c6) (w 0x10a61718428942f 0xaa28fc2e30a3d 0x23a401540f181e2 0x3e607c802a91d3)) (q (w 0xaa171c2e31991 0x148c01543ad875a 0x286e64f802a8a47 0x2fe2015c21b0055) (w 0x9c01284e10d26 0x266400889908437 0x28ae62984829447 0x28b604983eb08c5))))))) (q (q (q (q (q (q (w 0x18641ba8c590795 0x6fc17843758b86 0x15242ad85528c33 0x173676185cc9463) (w 0xbe251ed00b1891 0x1fbc06b42f981ca 0x288c02589a0948b 0x1bc74a89829493)) (q (w 0x224e4498ae89497 0x30224dc49b1935 0x96c11b4a6380f6 0x96e1ad817b0546) (w 0x2204050813d0869 0x2bbc418817502e2 0x16f2532c01f0756 0x2bec80f8c3903d2))) (q (q (w 0xd2434e8b0c83d3 0x108421580551072 0x232446543499406 0x75c085804109de) (w 0x409a020ca031306 0x34fa277c48b092a 0x22e43be817d00d2 0x408c09f8dab0476)) (q (w 0x5b461389330b2e 0xe5c0f781eb02ea 0x76c489882913be 0x22e22cbc18900ae) (w 0x244c24a84ef0722 0x15ac55644ef8312 0x62427785970ac6 0xc122cbc05300ae)))) (q (q (q (w 0x1654283430586aa 0x148c0b9836a8efb 0x148e29b83e882e7 0x36241cc4c913f1) (w 0x258a06ccabf13fa 0x344400a48c99272 0x221e4438035207e 0x30a2465c18b1c41)) (q (w 0x3b145f04939827a 0x27e60728119175a 0xd82061c04b0185 0x295456f4361899e) (w 0x15744d54a69957e 0x39cc76b4a7586b6 0x303c4d388af096e 0xbc455f87e715d2))) (q (q (w 0x29fe49381bd03b2 0xfec0fc82010bbd 0xeec3af8e2b05e2 0x1f9c427888f0cf2) (w 0x224c3ab8fbb134e 0x16fc30386d91356 0x444d08b250b9e 0x263453a852b07de)) (q (w 0x7e401d8a7e83f3 0x1a94493801101ba 0x26341f7842914ea 0x3c01a90428077) (w 0x4401d82e31a4e 0x38aa01dc98d07de 0x113c30641f98816 0x8061ad86d11ad2))))) (q (q (q (q (w 0x10aa171c1cf0b9d 0x1f7c7a54429954a 0x1b6621c89a88bbf 0x388c51f8d550855) (w 0xa2c7f94a7587de 0x115c23b844094ff 0x1a741f785c7084e 0x388c51f8d550996)) (q (w 0x127c64e447794ea 0x11de23b8eac94eb 0x204019851f1619 0x385400c451f87de) (w 0x20241f0887d00ea 0x28e46c2869d0996 0x2a1e1f78a3f09d6 0x20241f0849d1b15))) (q (q (w 0xfbc51f84cd0882 0x6424e88f2954f 0x85c3568982893b 0x171c25b86790116) (w 0xf8c2138421164a 0x2a9c58680f707be 0x152424e8477147e 0x22e1f78a870ab6)) (q (w 0x1524045851f0851 0x10ea045c3ef150e 0x1a74220849d13d6 0x4245448b0d09ce) (w 0xfbc0458a03147e 0x5560aa8dd28117 0x85e26684cb0881 0x10a621d80751939)))) (q (q (q (w 0x11062128053061d 0x12766ba86411a05 0x106a220c7e30881 0x2b5c383449d893a) (w 0x13360128f2c8997 0x10142a98b5f0e71 0x154424d8b4b0946 0x5ec4db88b90a82)) (q (w 0x236c045896502fe 0x260a202c17908ee 0xfbc6cb864b1516 0x22c4db85410936) (w 0x147e0378a748947 0x1fcc23e8a4b0845 0x152624f80a71982 0x13ac0a28dab042d))) (q (q (w 0x28fc59785491462 0x5e404589d707de 0x128c0be88b9080a 0x29ba0a2c47711b6) (w 0x13aa202c9fb143a 0x11e40b78809029e 0x1526083810907de 0x3dc08381f91305)) (q (w 0x260c0fb80ab0a92 0x7e607b8107121a 0x2c342a4c55d11dd 0xfbc21981f909e6) (w 0x5341b841f98116 0x11844c1816300ea 0x85c59285c7006a 0x36141f78dd31d86)))))) (q (q (q (q (q (w 0x53604581f91462 0xfbc1df89ff1649 0x260c03a80550116 0x7e45188d85020e) (w 0x1560a681090116 0xfbc02a88f91685 0x41c4c180750212 0x7e45188d85029a)) (q (w 0x1a7452d40558116 0x22c0fc8a3100aa 0x5361ad889280ab 0x2434295855d13ba) (w 0x2c3445284eb01ba 0x275c1f7869d165e 0x7e64b281450116 0x36142ad855d1685))) (q (q (w 0x95c0ec81f7121a 0x7e459285c7006a 0x15220fcc08b07de 0x4242798b0d1512) (w 0x7e604583ef03f2 0x1560fc818900a9 0x26a20fcc77f0ce5 0x102c02043718e56)) (q (w 0x126c211854f0a9a 0x1541f7808b0a82 0x150424d83488083 0xd2604583ef147e) (w 0x13ce1f7810909e5 0x29842b58a5313bd 0x51416c82fb06a2 0x259414f84f30a56)))) (q (q (q (w 0x26dc04589d7127e 0xbee1b881090692 0xb8c4f4845d1689 0xfbc27982fb1266) (w 0x260a17dc0550116 0x3e4015810b00b6 0x1894719825105fe 0x1dec4c1402b88ba)) (q (w 0x1bdc17f80f90216 0x1a7c015805b8dbe 0xfbc0e782e3164a 0xbfa015c0550116) (w 0xfbc02d8e330212 0x16e22e80550116 0x16c0e9855d0c49 0x2c9202dc45d0116))) (q (q (w 0x28c207cc69f05e6 0x1ec456988b9093e 0x14ac24585ad1092 0x275c4db89c10be2) (w 0x102c5978c288217 0x75c08584251462 0x171c2e785c3037a 0x22c1f780f900b6)) (q (w 0x1540a2847711b6 0xac499804105f6 0x15ac3148e7e8057 0xae01584f28083) (w 0x1b4c368865b186d 0xe6418c823480b7 0x10fc14786b481f3 0x24044298a6116a2))))) (q (q (q (q (w 0x1a5c07c89650e7e 0x272c4c083ef1686 0x275c4ee83e90b36 0x3e60a284a30116) (w 0x1fa45418a711b3d 0x2ba453080e501be 0x42e1f4829f1126 0x31743318f591ea9)) (q (w 0x1b4c36885ad0d16 0x27f44fd8c171092 0x1e1c3c2878b0f1e 0x37c5d68f2d038a) (w 0x402128c7f501ca 0x22e2171c7630f1a 0x94414282a1142a 0x2a0c218818905c6))) (q (q (w 0x25941f484650aca 0x42e4c089cb0216 0x7042188f2d1b29 0x24cc0858475087e) (w 0x20e44d483e901f2 0x2604518855b08ca 0x5144e5847711b6 0x128c04589d700aa)) (q (w 0x3e6295802b13ba 0x42e08081c51215 0x340c23f847b1451 0xfbc5a1839f2046) (w 0x28c42ad808b00aa 0x22c07c835b12ca 0x109a07cc02b13ba 0x1044d48251880e)))) (q (q (q (w 0xfbc5a185c31382 0x128c02a814513ae 0x3e44ef852b13ba 0x3e62ad808b1462) (w 0x31645c87d70189 0x33a46e5818917e1 0xb8e5498c268543 0x584171833510c5)) (q (w 0x5862cd8ad70542 0x20f4150c10b0481 0x2d5c41689fb0f1e 0x1a8425e816113be) (w 0x381c6e989330d32 0x10446c28c29020e 0x95c0ef846107f6 0x170c4f88b430b8e))) (q (q (w 0x272c4c083ef147e 0x22c4eb8055028a 0x391c4d4802b13ba 0x11dc46d84a301f2) (w 0x42c5078f5882c3 0x10c47f1883c83bf 0x374c25e81df0482 0x260429b852f020e)) (q (w 0x275c4ee81451396 0x3e472389a90116 0x5844e088db0946 0x8401584771266) (w 0xd7c53f8ed083bf 0x32a443781c50512 0x20fc421878f0ebe 0x17c4120898b1092)))))))) (q (q (q (q (q (q (w 0x305c48c42e38eb6 0xbce08587530f16 0x2b4c1a8835b0189 0x212441f87b11952) (w 0x840ef82f30482 0x17c44e58981001e 0x270404589d71266 0x236c251875b02c2)) (q (w 0x391c4d489dd08ee 0x3e0a2802b01f2 0x30a42cb8a4f1cad 0x20f46c289650ebe) (w 0x169c4ef835b1092 0x1acc2b2804116a2 0x128c4ee81450a5e 0x3e472389a911b6))) (q (q (w 0x24cc2f8802b08ee 0x5844e0808b13ae 0x1ff417140c5801e 0x2f43f941df8216) (w 0x158c6c28cc117ae 0x259445c87d70916 0xd6c56985ad0b4e 0x1e3c6548c171092)) (q (w 0x28fc0ef87870f16 0x1540a289cb1302 0x3e472389a913ba 0xac23b88db0946) (w 0x22c4eb89330be2 0x2f606281611382 0xa241af828b0f79 0x2afc60b82f10416)))) (q (q (q (w 0x1e1c3c580e500ce 0x77e3ad810b0ea6 0x27ec5738b8509f1 0xb8e2b4862b07fa) (w 0x77c1208431107a 0x14dc6c28c290086 0x260400780c5017a 0x128c4ee81451396)) (q (w 0x3e472389a911b6 0x24cc2f8802b08ee 0x5844e0808b13ae 0x2fa417481fe801f) (w 0x10c429b86090da6 0x1e5409c40bd9316 0x145c36884c70676 0x131429786b30aca))) (q (q (w 0x71408582e3017a 0x20f43c789fd13f6 0x7042f88849107e 0x1f5c4558a64817b) (w 0x22e44ef835106b6 0x16c2fc8756818b 0x32dc2488563018a 0x270402085ad0b4e)) (q (w 0x272c1208f2d1b82 0x16e4fe89d71302 0xbb430380dd0b99 0x13ea062c2d31e5e) (w 0x135453f868f0b3a 0xd5c06241c58be2 0x21bc02d81c50f7a 0x2afc4fe89fb15ce))))) (q (q (q (q (w 0x3cb43c387850f16 0x70405e82410216 0x17c400781bd037e 0x272c4c083ef1266) (w 0x275c4ee802b028a 0x11dc46d84a30116 0x391c4d481611382 0x2014614400f81f2)) (q (w 0x16a44b28d85020e 0x27740458abf13fa 0x3b0c06e800f0056 0x90202dc0f907de) (w 0x20fc0948123099a 0x272c4c0805b0f0e 0x22c4eb89dd028a 0x236c2518e471352))) (q (q (w 0x2c9476180dd08ee 0x16e07c83ef037a 0x10cc22b841b1451 0x171a05ec08b168a) (w 0xe5c18c80bd046a 0x3e4723805507de 0x28d205ec00f02c2 0x171c5c081cd1faa)) (q (w 0x31600783ef147e 0x3746c290131305 0x25941ad834105e2 0x260404589d7017a) (w 0xac4e5847711b6 0x391c4d489dd0946 0x181c02d800f01f2 0xaac5cc40bd818a)))) (q (q (q (w 0x1a344ef874f1a52 0xbc41758e5701ca 0x25941ad8341149e 0x2f4021880503d6) (w 0x272c4c080c50c0e 0x1d6c007808b13ae 0x16c23b88db0946 0x3e472389a913ba)) (q (w 0xd2a007c1450056 0x2abc3c68a5f0046 0x1cf43d2402396ee 0x7ac7ff880514a2) (w 0x128c2cd808b147e 0x3c2ae8d851306 0x554372405b8042 0x102c59184ad042e))) (q (q (w 0x1e940f380a9074e 0x22c51f873d1dce 0x1574251859b00aa 0x200a054c1eb001e) (w 0x395c470869f077e 0x7ac18c80a90d76 0x3c2ae84f5147e 0x15746c2898300b6)) (q (w 0x277a02dc021001e 0x28741b18b211f26 0x1e14145829712ca 0xda45938ceb0462) (w 0x24cc2f880670382 0x5144e5855d00b6 0x275c25180e50d92 0xac03e89c10116)))))) (q (q (q (q (w 0x16e23b88db001e 0x2a672b86a11ba5 0x238474681ef130e 0x22c51f8a730756) (w 0x15746c289830d76 0x15ac4ef80bd801e 0x128c03e805b0ac6 0x11dc46d8021001e)) (q (w 0x3ca44d4405b8056 0x1bda02dc00f00b6 0x1541f78e4704a2 0x157400740c5801e) (w 0x28fc15c842881f3 0xd64307415587de 0x2ba414f885f0cda 0x55449985f10216))) (q (q (w 0x22e42458b5f0aa6 0x26047628e0f0b56 0x275c25186c9028a 0x26a403e89c10116) (w 0x236c007802b018a 0x20f43c287e508ee 0x127c2a9415590d2 0xa1445c861d1982)) (q (w 0xedc4e6832d13ca 0x22c4eb84a3028a 0x361423b88db12ca 0x19ba0b0c00f0aba) (w 0xa8c0308cb711da 0x61c0aa88b9092a 0x3b0c3868b4f0c4e 0x48c09380dd01be)))) (q (w 0x5144c083ef205a 0x22c4eb84a300b6 0x3144d4807d1382 0x2594434883d0f0a) (w 0x361423b88db0056 0x1aec0b083850aba 0x49e3f2800f1432 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,51177427936563469212387987540404125700),(3,9445877012551230136485),(6,3173137230899041058820),(7,16913465557),(8,2040039),(10,119860593524869),(12,119860593524871),(14,119860593524883),(15,1966243),(17,39187906601334986866819359137068886097504411762706),(20,693328631907169929454030012421),(21,16644743220),(22,1032479776197290041062290268238),(24,990895282853191813),(29,5050849880424137720453732159979545),(30,240180014953544966570481205268),(32,314474553079777631738553622560),(37,16979255381),(40,11843381705806361255968),(42,16644743305),(44,7748766872050630666602952947908646),(45,16644743173),(46,31133049908314295937155076),(53,3300654586388159879863221498903696558469988356),(56,15089945617330784911409),(60,1139537709519003701),(62,9335092916379678318617),(69,1974485),(75,1062970472298815621),(77,123709823770784),(78,1135039061788557460),(84,1148538865554079892),(87,113260906021007),(90,9298167940976609992911),(92,124826276857169123924820030),(94,9408956496758196314244),(97,8322211925),(98,16644759765),(102,63473212966837899587181743815665393708),(103,1135044006570106920),(104,12544200348019135275027),(105,140203236384913),(106,314474553079750604642761220121),(107,435582533445409076593525453312685498605600),(108,126035128867268016761905172),(109,14429618323),(118,2535563671855190409825249164050436),(120,7342632892738548441140),(121,959367886438342803),(122,10000425012),(124,16644808917),(126,2776755874382575066950956213923768309496741920),(128,1012719580152844817852717539348),(129,1148554810352066750),(130,10000310324),(132,14295408692),(133,1012719580152844824450391343129),(134,1121488676124426264),(137,1135044011469291644),(143,1000352270494106844472881258528),(144,140202430939296),(147,124528768376799164540387350),(152,17181958363),(155,9408979020803647176866),(157,12544848943885073399828),(161,14698053779),(162,16644743201),(166,309519165370242854677112946708),(176,96723290058219757403373630),(178,9445872506202891190434),(185,631416521395998292612352188468),(200,8194407950801318875095517702299680),(203,1148541614803255489),(204,968383332164509841),(208,138555177050236),(213,4612122914324513988633),(214,4612122914324849532948),(215,140754468946125),(216,2941237),(217,140204444491996),(219,9335178530960543686844),(221,138555176222816),(227,1315079681447600132),(228,38387564205356126455750709),(229,15385147558008279416877),(231,11342749748),(233,11611185204),(235,11074052148),(236,774711505958502453),(240,1324083581899038726),(241,140752589643984),(244,1153057859149947040),(248,38085332759438776219418673),(249,136901613322264),(250,1035923583082487942),(252,500916249433725888358710319855722331242540),(254,876630),(256,940944446718709459337173442604),(258,12544348973408069525572),(259,125732122554547016065908743),(262,123709823836368),(265,932333093527847048),(266,11946811558),(269,841892317138354110433968857093),(274,762591013874160361819242381318),(276,18611342099260499994968268333807779889),(277,3568538477255042852988783921808678113652244500),(278,4649056922773817245740),(280,2292169806059659504054935750869000),(282,15235268792),(283,11806425149670160539665),(285,102266259734690),(287,1387137825576951828),(288,8276094665860639745236720230613024),(289,118211191570472),(297,623988277804216882916081434677),(298,314465182133603519358027694100),(300,140202431144134),(301,309519165960538665034744758289),(302,623994324093756124719844851765),(305,837764099563708551),(307,1720444884831576111),(309,140203907621017),(310,2576175536713696768907899732140064),(311,124825649438156246720233486),(313,105016045478050),(316,12349464628),(319,9372031483412244439205),(321,102763306790158905553362969),(323,11806488200064071442464),(324,1387177408666705956),(330,140204511600833),(336,3925312291963820732886496538083335138504343577),(339,277330607695589446404865884176),(344,1153054008711512226),(345,1085469776657268881),(350,1085473625552068770),(358,9408920465210451886242),(359,10330469437794794242065),(363,1080977173958058118),(364,1466420),(365,841824919413230144708872814596),(366,34155733495845923638968337),(371,314474552673922235021151223861),(378,103916265316404),(379,12684992564),(380,11363433067675876794373),(382,828760198978109492),(383,846774597487591476),(384,3023169),(385,1153061707440677054),(386,15089999660526313381934),(387,1121528814272823492),(392,136903425425432),(393,8892267487368991350926),(394,12416393268),(395,16711622708),(402,756683909819277361),(403,2194764097531159216955801465183193165633911502933778964486),(404,12581242467601325924372),(405,12752191540),(406,11806425167262682431505),(408,16711688345),(410,9150449853404493840437),(412,1148554810285105312),(414,32038858743756181790359570),(417,623988277804234894565006475317),(418,139104395993241),(419,72846082598948770650661000),(422,14020088513050473570349),(423,1121528813467713696),(432,137454054760663),(434,37480611392548597437677612),(435,29319919527918515348176916),(436,18135842811238431282331656),(437,103915527094324),(438,131951395651636),(439,139100905914530),(441,1000352270494138392211066626080),(442,69822698075720923020017824),(443,32039670540121858879045636),(445,9298023808194401632309),(446,140752589553869),(447,16980090932),(449,103366442385460),(454,999893686149185678),(455,106390084249001693230407705),(456,869292045734387854),(457,140750441799833),(461,106115691282594),(462,16980271309),(465,3925312291963820732886496538083328540830539796),(466,9445881516149313994914),(470,77077212084472447358869556),(473,5132068671379934140420398895186082),(478,140204713124013),(479,16980394189),(480,342312608973602825),(482,13288669317),(484,9445872508950931685538),(489,3911115110478942609412),(490,1387141674538803220),(494,887298196832829572),(495,896305396087570564),(496,950348591616016516),(497,124804368744580),(499,178125984538628),(502,1148557009375387855),(506,9298280527665604337704),(508,5152261935697389953410177455005721),(513,15101255893),(514,15237582622516214161430),(516,136901815468084),(521,1148544913740849359),(522,16711663668),(523,1139532215988371540),(524,1139528367697231896),(525,1035945575865442438),(526,314474552489441271389002047513),(527,8782540869556344792471200375939080),(535,77379554490089513927573649),(536,15053020595190753755202),(538,923326993851793540),(539,12349243444),(540,2039961),(541,932334193106534532),(543,4612122919274396745760),(544,936856487384727687),(547,500914421643819640010615308132436888911916),(549,102761830983042176242466820),(553,15168315597),(554,9335034404227595763874),(559,1148513574035144756),(565,886471457437845056170932953120),(567,1153061709319626945),(568,4259615217133407014786686021479049996014141484),(571,1745049),(576,1531277205459083284),(577,4237311749177297981555786200275051154778791982),(578,113812205469850),(589,131956496613585),(590,631422266302700430289236639878),(592,1139547610023706843),(593,16644743264),(598,16845881510),(599,123709957972113),(611,1540282755445891091),(613,9445881521099196694690),(617,15385147560759206092853),(620,172882219992887137873398128228162129575989),(622,9445881510652964102334),(627,14698586260),(628,1139528367697362984),(631,74960521898905382180102225),(632,9335043388883439091857),(635,623994323171112632275012427829),(640,9372081033455855206592),(646,1711436584253612092),(647,1000352270494106844473351045152),(648,16711319604),(649,7674566190327542120583),(652,17114013748),(653,127008761315463),(654,16980435149),(655,113812608000135),(656,9408979025201693687970),(657,4612194978516762591264),(658,990911779084845262),(659,67797767473017683897890858555283095584),(660,504463086280081412),(669,262472305979671137239970709570),(670,1139514621251829812),(671,307041169708493863709275947074),(673,1153045214564941969),(675,1139542661952872654),(677,139104328851662),(681,131956026753228),(688,122060220711091),(697,17114521813),(698,311992929976338370547801489474),(699,311992929939422362203222278210),(701,8302016733900568805522),(706,96725429056282854917668884),(733,1085491220154163353),(736,26643054691),(738,140754468642868),(746,1022576860456655824562393112658),(748,732894054785826105828500078600),(751,487304788603388880635069062198890726785062),(754,19647258394216945212899348),(756,131956496638158),(761,114860939934234693262360653),(765,10330559516384881221654),(767,999903582089322631),(768,19647332230744382502076436),(769,106113610752148),(770,529902414494705247877689942041),(774,1639371844329504812),(780,11363464594522804396052),(781,8892321549808993599661),(785,257509664014224383754369138696),(796,16980582593),(797,123615100264526885496700934),(798,34155733486817281222803473),(799,140750441906329),(804,38388006945207401125904416),(807,1144046262788219086),(808,122057334734993),(809,1080995317645107374),(810,1144046262788145326),(811,1144045712428351662),(814,262474421489161483201370275844),(815,139102919499972),(821,8892267488468502978696),(826,4564091869069114695291177919750169),(829,136349844816004),(833,77380661420846272885686447),(834,1153054009650970799),(842,1927607717301207090),(849,8043748803870394171537),(852,6937213030532900848736184782479442),(863,1080969473349263401),(865,15235530967),(866,1121488674648490024),(867,105014233276557),(874,1153060608063275196),(875,32040297760945562395926534),(876,14362550358),(877,18135842874288826065534996),(878,232759023736076107084845989908),(880,9445872506202152952006),(886,67627414970435),(888,8762315419703491873508791253598240),(893,626470504780333200254396809376),(894,16980287621),(895,1581108),(897,9408708775685859311769),(898,136354543165644),(905,119861063303365),(906,1393940871747516479141375800033539079272562696),(908,68010121093121211618361384),(918,3468379716618840866835),(920,16712081601),(928,140752589545625),(929,1751936540138848260),(930,309519165997544756919495245870),(931,12618144956902162473030),(932,14429610036),(933,986405429000274068),(934,8702163913194689032935436039241760),(935,1823994134176776196),(936,139104395829441),(937,1842008532686258180),(938,314474553079777631738687881296),(939,15385147558008749203476),(940,12349284500),(942,2040001),(943,3547445),(944,1751958533056086060),(946,990909029969887272),(948,9445872513350387859624),(949,3318025),(950,103365100077108),(951,3318029),(952,3350799),(953,3481873),(954,3547409),(955,1769972931565568044),(956,586852192503846489082196140073),(958,17114521798),(960,3318039),(961,3350807),(964,13023964316573926596628),(966,3514649),(967,3547417),(968,12349448244),(969,3219739),(971,3318043),(973,3350817),(974,38387453493361539474415648),(975,3252517),(976,161083554308100),(977,3252519),(978,1153060607593136290),(981,12987016787981905879119),(982,1873533183275270176),(984,3547433),(985,14352044320389790793794),(986,72845971923003323599675537),(987,101167016222772),(988,14794766178158820032578),(989,77380661434356521609183406),(990,1842030525603495980),(991,14942340130748496445506),(992,277330607474187983474303238160),(994,124826092304153396034289690),(995,1878068121400131634),(997,1387190604416909365),(998,4612100396326377136148),(1001,2150190453584585897409895756611588),(1002,12987070831176427241489),(1003,10805051408),(1007,279808000370424893023302664236),(1008,136902083084312),(1009,109414159106183),(1015,3547457),(1016,33853944816841031409844268),(1018,3252551),(1019,1892404),(1020,3318085),(1021,8892253977669620867212),(1022,10330415394599735599109),(1023,3318097),(1024,1148550410560610466),(1027,9335047913926496157736),(1028,950367284790067253),(1029,954843394345042004),(1030,864771401797632064),(1031,945894393560867997995703713862),(1033,8892267504963391987848),(1034,1134987379439861884),(1036,1540300898059345987),(1037,7121298999747529801873),(1039,3910998008641085620268),(1041,28413151353713248545480726),(1043,14899929301),(1044,124826276857169123925016614),(1045,56494725384528361937416607972364173316),(1047,1148555357826039968),(1048,1148531717184946321),(1049,101166076821556),(1050,136349710696585),(1051,139104865665236),(1053,12953469094),(1056,29319919505397767626555414),(1058,1761487),(1059,684627416702812184),(1061,1008886589873487968),(1062,16711950529),(1064,3449191),(1070,1080951881768009874),(1072,140203706245310),(1073,15503655084),(1074,131955690741894),(1075,11806353092076122742801),(1078,279807698323500495343442067494),(1079,3481969),(1080,6936846558568276579038940627583052),(1082,1860053722890649650),(1083,37783101318059662709923844),(1084,1085494518890045575),(1085,111225344864159682556985361),(1086,16175087821),(1087,51177427936563469212387987541813526534),(1088,136354073264332),(1090,14056927951404959334448),(1091,1085491219684507781),(1096,12953387048),(1097,2535581002713029497046704324870164),(1104,11745304628),(1109,8117526762517664243845),(1119,548888),(1120,1335320),(1122,11275124776),(1124,16107044928),(1125,1153054010859307213),(1131,22747128364280057585805515647071224908958696882216),(1136,1139548159443583138),(1138,279807698175895012607363776544),(1139,38388006895679902000087060),(1140,10268868660),(1141,123709823836305),(1144,886463599641382996314285588558),(1146,999912929481719953),(1147,14093884491596093415511),(1150,2398355975300804935697),(1152,4612194975767178092576),(1153,14020088513048997437500),(1154,14021056788617746849869),(1155,136348636086288),(1156,9408807840581996822660),(1157,15089733919008555704326),(1159,15385147559110341468186),(1160,123314344747336099095494722),(1162,12618509802898274836562),(1163,1080982120418246809),(1166,9445602264933326930080),(1169,15503335559),(1175,1139548160853286964),(1180,131951798304900),(1181,104465953792135),(1182,279807093712985176152765308945),(1184,11363685274753373151252),(1185,8191336271657402204322),(1186,8264825944947502260245),(1187,11363577191111498047513),(1188,64382384200889967424544808),(1189,9445881516149850865826),(1190,2039860),(1191,138555176222744),(1192,10268876852),(1194,29319845686869884097708052),(1200,9298280541413258559615),(1206,123708951216273),(1208,15384967400829514850324),(1210,9372026980363782176934),(1212,4612100396326712680468),(1213,869296994543485073),(1215,38388006967742993730805780),(1217,136349240836228),(1219,122058542588046),(1221,123314603042287727034376258),(1226,3133424859191373293143475735843297000618663956),(1234,9335034403677772824780),(1241,1008926177124515936),(1244,8855121764102300934165),(1252,12617850932),(1254,11806353092076257017881),(1256,112713230590088),(1257,132506654990534),(1258,1004420928631717972),(1265,12618036870511105556559),(1266,1139548160517644349),(1267,15975348768584749072392),(1269,15167692852),(1270,1720444885033271358),(1271,1540282755446382614),(1273,25692699239116721896062996),(1274,28412966809682178847457288),(1275,11363577188362316300313),(1276,32154218092820564943392167222132992806042644660230),(1277,3383639),(1278,3416445),(1280,38388006945224996063715360),(1282,131401304367238),(1283,188022797295683),(1284,14093884496544566927422),(1285,1153060609606951132),(1286,8194885799887723414043628885344281),(1288,9297843628468399939605),(1289,132506319167540),(1291,9335065899184054960180),(1292,139103120875733),(1293,120960574963764),(1294,3383679),(1295,16711688370),(1296,15101255887),(1297,14227914836),(1298,101715093749800),(1299,1148557009912430812),(1300,117111948624008),(1301,2341937569817591202135650259245628383423595000802405007413),(1302,1062970472298815633),(1303,106115221364872),(1304,131956228137166),(1305,314474553079809160784370073648),(1307,136350247157824),(1308,14765695109),(1309,1148557009912299708),(1310,1153060609002602684),(1311,1745059),(1312,123705259704344),(1313,29319919527919614859411478),(1314,589390163293673262078970775871844730183712),(1315,38387453493361538668937248),(1316,1139537163924963430),(1318,141295700901952),(1320,17114267814),(1321,17114267826),(1322,3416405),(1323,9445818456959444811921),(1324,139104396001476),(1326,15503909030),(1327,3514721),(1328,29319919527907518755242016),(1329,7674566190327676371077),(1331,15503909074),(1332,15384998935372755279892),(1333,3449173),(1334,15101255890),(1336,3449113),(1337,140204511707358),(1339,1153061709319864508),(1340,14899929223),(1341,17114521735),(1342,3137857),(1343,111225344837137533896089641),(1344,14093884491596093481054),(1345,119687567288493311217205314),(1346,104463940657294),(1349,13960249479),(1350,1153054010859290784),(1351,3468379728164182761491),(1352,500954135271504611083693451522241779335200),(1354,4685981960310971154480),(1355,279807698323500495343442247728),(1356,1153060609002799292),(1357,105015374389413),(1358,262470492037476332793191841836),(1359,968383332164452484),(1360,762659318182941565120581632004),(1361,120960709206164),(1362,132505782591621),(1365,140202833617038),(1367,12618036868861837647879),(1368,123709958094993),(1369,17114521810),(1370,10268868744),(1371,13208949690512576405571),(1373,13758939272),(1374,105015844151461),(1375,3416373),(1376,1153060609002676412),(1378,16980582641),(1379,124825649627337670323806215),(1380,25692699239112873404039188),(1382,14430126215),(1383,14295867539),(1384,1139516821281816738),(1385,89464680084040120937947153),(1386,7121298999747529744529),(1387,140200551743650),(1388,1724914395571945504),(1390,3514709),(1392,108206793811205415563485282),(1394,1153060607593250925),(1395,3383655),(1396,11806425149670160670752),(1397,16710983744),(1398,141304224686144),(1399,77077876473537965256589472),(1404,4169401061503622692881),(1406,15237506058024618049606),(1407,314474553079777614144353992736),(1408,15237582613719651172374),(1409,1507491),(1410,31133308234798268361678855),(1411,38388006895679902000398401),(1412,314474553079800153585719427120),(1415,1531278304836354068),(1416,136899936329876),(1417,1711489362825265212),(1418,1135039062661013700),(1420,9482747966750613733440),(1421,309519165960660268824102510624),(1422,38388006873149807692054560),(1423,9445881515600565166270),(1424,140204712886465),(1426,15168348324),(1429,279807698323495988993156718633),(1430,14094074003),(1431,1745043),(1432,139102516822221),(1434,3449175),(1435,1724930340168548422),(1436,6896281736338326593711902633959430),(1437,1148550411634352290),(1438,1711498158918287452),(1439,999917328065396900),(1440,2629913),(1441,1135039062660972740),(1444,3449129),(1446,122060220833990),(1447,77078245453459833969164448),(1448,37783433305411993916112928),(1453,8191322751511731183749),(1454,16980336855),(1455,16980222097),(1456,1013430876867526816),(1457,38387896215219308503482400),(1458,136901949800601),(1460,14942245541958624911366),(1461,139654687866904),(1464,12953518258),(1465,314474552489432276285918773270),(1466,869295894830612642),(1467,3514711),(1468,1711437685778513980),(1469,114362363814021),(1470,13023815693936053395461),(1473,9408965508355497230498),(1476,29319919527907518889558048),(1477,37783433354950489835978772),(1478,626472622134718654160500687036),(1479,12544200349122673680409),(1481,140754602909886),(1482,1148555905367113890),(1483,1445724208050831420),(1484,37783433354935644281241632),(1485,14020088513050473668653),(1486,10805075984),(1488,140753663271088),(1489,12986944728738600443921),(1490,34155733495824480477544465),(1491,3121493),(1492,68310359903299754909147156),(1493,1531291499445788692),(1494,1787965337157812228),(1498,16175128781),(1499,17114652847),(1501,1265559329550417942),(1502,56497869158019043824780075127055523860),(1503,140202632241312),(1505,4612100396326712680473),(1506,14093884496544566927454),(1508,1441249191900200992),(1509,277331515939624790701357154348),(1510,968371786755506323),(1511,1531305793096949828),(1513,77378373754329416970027168),(1514,63474551769304308966083993069517905969),(1518,1783483730447679532),(1519,4575283464424686731308),(1520,14610298737421724516418),(1522,15385147558010427047996),(1523,279807698323500492044639010848),(1525,2941269),(1526,1445725307562344510),(1529,11806479192865823432752),(1530,1135044007711178816),(1532,11363577184513824161817),(1533,140754200043689),(1534,8707709976289488437393),(1536,1139548159443697837),(1539,314474553079777614144354091049),(1541,14130701413602044952646),(1542,122058542678163),(1543,11806208974137992618001),(1545,136905372737720),(1547,3481897),(1553,123709756727494),(1555,106115557081250),(1556,131951194325124),(1559,2039977),(1560,314470321470415540720478142508),(1561,123709957972128),(1565,101165808427141),(1567,11806479192864682352657),(1568,1040435979876712623),(1569,1148536116372553888),(1570,14647097636781151133702),(1571,76472675441738631538278548),(1573,8855473099851636269140),(1575,9408965509455546138784),(1579,140202833797318),(1584,38387453479834795660148768),(1586,140202833797330),(1587,124828379849048869466595422),(1588,111225861386506744732450857),(1589,122058140147872),(1592,8855301943827497287845),(1593,8855121781692070961176),(1594,1071978770998018193),(1596,8855391997672062066729),(1598,6494006103054195196039),(1599,314470019275912684102266372134),(1601,132504910069896),(1604,9187564039927376380049),(1605,138004548583588),(1606,9445872506202152796324),(1607,9445881516150320627874),(1608,1153027619828285585),(1609,38388006895683750760792096),(1610,4685909893919564873760),(1612,12987079838376621940768),(1616,936836693155217543),(1617,136354408882380),(1618,14429184071),(1619,936845490254913669),(1621,9408924951217557602464),(1622,9372080965826292457557),(1624,12987016787981436035104),(1627,12987016787981905371153),(1631,1711436584052031547),(1632,1117007068609527953),(1637,1711436584052072507),(1638,10330559509787811454981),(1639,11806208974138261053457),(1641,1135029716073300092),(1642,14899749018),(1643,1121522761791119462),(1644,96718677764131257546350633),(1646,15973802199),(1647,1085476375001964680),(1648,115465402853049207104331808),(1649,999918978473754786),(1650,108312969494662),(1651,20937633108370245921905885530626293826),(1654,115465402853036562720612384),(1655,121510330744965),(1656,1720444884026400827),(1657,8892262985418631422092),(1658,981902929958592674),(1659,31434469571377318393446417),(1661,1139515171947372722),(1662,14905446628855839596585),(1664,1711471770773463132),(1667,19647332235236435579551764),(1668,968380033495408775),(1669,139104865722574),(1671,9335115471767049961634),(1672,15101288663),(1673,130881605440615332731854868),(1674,136900472274968),(1675,122609976647877),(1676,127008023117960),(1677,136355616866513),(1679,38388006895682650913603616),(1682,108207052178212438181470291),(1685,122408425186410819356295234),(1686,119688342092277903713206338),(1687,1013431976244936864),(1688,1004420928095387712),(1689,89464680084040121072164881),(1690,12987070831177568526368),(1692,2576145827361974932342054689685536),(1693,29319919473846178935898120),(1694,1040453574143295654),(1696,72846082454832482526281868),(1697,7600927857560291246223),(1699,13758505093),(1700,1715907196182986784),(1701,13960265861),(1703,29319919527918515347783700),(1705,112713230590085),(1706,950348592085876873),(1708,1720444885033402462),(1709,77380661380312225092485265),(1710,8892267488468502978700),(1711,15237582630763826569278),(1712,10738671749),(1713,17114800369),(1718,999919526551486606),(1720,140752589545632),(1722,1035950524204638342),(1723,15503909011),(1725,1144037465621446861),(1726,10367579136662780379184),(1728,140204444229816),(1730,14765695123),(1731,118210789048486),(1735,14093884491596093440062),(1736,279807698175895011507852148768),(1737,14429511775),(1739,15101239429),(1740,7674638256168252833927),(1748,51344007512730298545539453113579569196),(1749,112710680453255),(1750,9445881505703014105250),(1751,140204712829121),(1753,12544200348022960726041),(1755,120960709206212),(1756,58337681405932864185581713),(1758,927845989393629328),(1761,132506252402881),(1763,9187491980684071280800),(1766,108207052178256419049242727),(1767,7231862348606625349765),(1768,1153054010859307228),(1769,120960574963860),(1770,1013431976714698897),(1772,140203236540623),(1773,15503999111),(1774,1720444885033271343),(1777,9445881516150522241214),(1780,1013423728363954336),(1781,1153061708313141438),(1784,15975389310328519335968),(1785,307041169708493863709477290050),(1787,36875853429412795251048468),(1789,15167946885),(1790,140204444491989),(1791,17114800353),(1792,16712081633),(1793,139104396001444),(1794,139103657795686),(1796,140202430939289),(1797,15089914069593136472110),(1799,12987016787982039588881),(1800,139102651064473),(1803,15101255815),(1805,15839420580),(1806,136897519943744),(1814,1013431976714698905),(1818,16980582625),(1819,111225344864159681416273961),(1822,120960709206169),(1824,8892253978219376681096),(1827,14765711573),(1828,1794263),(1831,15053475467550016503874),(1832,61147003104704681136571173945312116802),(1833,101165808427143),(1835,17114218662),(1836,140200685912217),(1839,117110941876377),(1845,96718677692073663508422681),(1846,936857587298738309),(1850,14020088513049064382509),(1856,38388006954232195318456352),(1857,15385147560759206117436),(1859,9445881522748464136354),(1862,131957436235919),(1864,16711360660),(1872,14430150804),(1874,1720444884026613847),(1876,14094316844858177626215),(1877,14093884498193632993367),(1879,130305886814344),(1880,1085494515333382306),(1881,17114800321),(1886,2576128491667288936085707345477676),(1887,11363577188362718978073),(1889,1022438075987951764),(1890,1585320401457225760),(1891,9482747966750479745108),(1894,136349710721158),(1899,1085498366040055973),(1901,19948751844240868136501252),(1903,32038674249289998237229062),(1906,14093884489946423287870),(1907,140754468700365),(1910,14899929235),(1915,14093884498193834369086),(1923,2150190453584401461496005454520324),(1924,4612122914324849532953),(1925,118211594215559),(1930,314473646385412919117069566022),(1931,6510967953698156456450646360850464),(1933,314474553079777614144354091056),(1935,14093884496543895789647),(1937,6896247072203837819571025601413124),(1942,15089828501747556081668),(1945,14093884498193834369118),(1952,14905541226988472623148),(1953,8191282214715092369552),(1957,13208422760010325221414),(1959,13208337187768711503919),(1961,10330568516986596392967),(1963,13577312602189103489072),(1964,8296352310013454361379438493581316),(1965,1148544363917623464),(1966,115465033918169381509677135),(1972,26296940801510896774078468),(1973,945862663279975253389777682526),(1974,342311506039324676),(1978,1711473419906539573),(1985,140200686010521),(1990,11363487112520941248532),(1993,1720444882952626235),(1994,1639378441399410732),(1995,119688268305299409180672066),(1997,13208364209916567142451),(1999,111225344855152482161532969),(2000,1639371844329504829),(2006,17181909145),(2007,140754602934456),(2008,10330613552982870097937),(2009,1153061709319626942),(2010,15680241429891399876656),(2011,981897982156013608),(2013,14020088505352482988085),(2016,14905446628856040955950),(2018,1878099459092267090),(2022,1040445877025013896),(2026,12819202210),(2029,131404391710895),(2035,1067465824917815432),(2037,1139548160517701805),(2039,382835106928304134),(2040,382845004546236437),(2043,8701468188776658409987367395074069),(2049,9335137992517053178016),(2050,999894786331918496),(2051,1315089027296460837),(2052,111225861386506744799698991),(2056,76171181955672715442585733),(2061,12416524340),(2063,136354543149262),(2065,140204377366732),(2071,309514329408786528776199782420),(2072,9482747976646218530880),(2079,16174915748),(2080,1540340480276619346),(2081,1035945575193837702),(2084,123707407409299),(2092,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613086 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61c7e082371171 0x1d3c4708b4f04c2 0xe140938111021e 0x260451f86bb02c2) (w 0x22c4eb805b1396 0x1f9406289a900fa 0x11dc46d802b12ca 0x49e0078a190aba)) (q (w 0x383c11786511171 0x277c39e856b0f4a 0x128c2cd8a3f024e 0x3144d4808b13ae) (w 0x157441e847711b6 0x28c2774127801e 0x142c2a988ab1852 0x12346f98b5f033e))) (q (q (w 0x169c70785ab1172 0x36bc1bc89df0ad6 0x20f4093855d1b0a 0x5144e5898109ae) (w 0x275c25186c900aa 0x11dc46d800f0116 0x2382093c0c51352 0x6240ba8553015a)) (q (w 0x1abc1c2861d1432 0x18a45e28ee51ed6 0x36bc1bc89df0ad6 0x2b650e89d70aba) (w 0x5562b586290809 0x22c2518a3f0159 0x3c015807d1382 0x3144d4847711b6)))) (q (q (q (w 0x9f405440ad824e 0x29cc05e88e1020e 0x277c35d80f9147e 0x1f44e0812702aa) (w 0x128c06289a9001e 0x275c23b88db0056 0x83c59240a98116 0x1a8472b8309066a)) (q (w 0x11dc1f78dd31d86 0x51c2ae80bd8756 0xeac7468b4f02ee 0x1f404586bb14e6) (w 0x26a4056800f0056 0x3e623b88db018a 0xdcc752874d0fd9 0x277c2b581478c52))) (q (q (w 0x43c796874f01f2 0x2b44b280a90222 0x272c4c08127143a 0x275c251805b028a) (w 0x26a403e89c10116 0x236c007802b018a 0x1f2c4f140a988ee 0x187421880bd13ca)) (q (w 0x1aec81184430ab2 0x262c2d588490ebe 0x2abc02d84c70ea6 0x3c015807d1382) (w 0x11dc46d89cb1302 0x22c4eb80c51352 0x2a42b184a3028a 0x21246f8806c815b))))) (q (q (q (q (w 0x3e62d582dd1a76 0x37407c848b1451 0x156430e80bd13ca 0x131427c83fb2046) (w 0x51c4ef86bb015a 0x1540a289cb12ca 0x1d4c50e808b13ae 0x131c3a187670e9e)) (q (w 0x27ec557898100b6 0x3c015807d1382 0x3144d480a90ac6 0x2b623b88db0946) (w 0x11e418c8ad50975 0x2b442f884251266 0xe2c1fd82611e9e 0x1a2c35c838509f2))) (q (q (w 0x18a45e28ee50d12 0x26a42cd89df1af6 0x2b9c4fd856313ae 0x2b46d783af143a) (w 0x2abc2638bad0fb6 0x26041f78a3f13f6 0x22c251805b00aa 0x3c015807d1382)) (q (w 0x3144d4847711b6 0x154a015c0a90ac6 0x135c5af853f0a16 0x28a423e86c90116) (w 0x16ac45c848b091a 0x20f42d38ec51c1e 0x3c05485630056 0x272c0a280550946)))) (q (q (q (w 0x11dc4eb898111b6 0x3c1c177402b8116 0x1c746f1405583f6 0x1f64fc82ec80b7) (w 0x1c4a054c1d305fd 0x201c29240ad8b22 0x209c264858d0b26 0x15fc2bc8718817b)) (q (w 0xfd449484c9104e 0x3e6a05ec933017a 0x21441dd82ed0cca 0x225c3f7875f01b2) (w 0xff45e2889d112a 0x31631486b10ae2 0x176c1c48401064d 0x21441db83bb0cca))) (q (q (w 0x225444b87ef01b2 0xb4c3488629113a 0x2ac419240f985da 0x24cc3ae891f1732) (w 0x14ea093c5510d62 0x182c30480f911ee 0x135c490892d024e 0x2f449380c50b36)) (q (w 0x44495875d123e 0x223c1a640f99266 0x516358875f1b52 0xe2409388f70e89) (w 0x1d5c58e82d3112a 0x51406280f905da 0x249c008892b0c52 0x24cc3ae891f017a)))))) (q (q (q (q (q (w 0x386a05ec92d1242 0x1d74276825d04a6 0x24cc2a886590d92 0x5ec55888a2818b) (w 0x253406280dd017a 0x15440c5875d123e 0x24ca05ec8c31266 0x2f605e80c58872)) (q (w 0x3e6499872f1ba1 0x2f605e89310aa2 0x62c50d857b0b69 0xd6c27385511b0a) (w 0x247c47180bd1292 0x24da05ec9330eba 0x2f649980bd1bfa 0x128407c849b0b65))) (q (q (w 0x2f40d087250a9e 0x1c8c3b440bd9266 0x253440484ea81f3 0x49e2ae86fd07de) (w 0x24cc05e8929019e 0x49e0938932817b 0x1d920a3c6a51265 0x24a40a385af0b62)) (q (w 0x2f44998127019e 0x249c25f88d6817b 0x228c0ca88eb096a 0x24a444e87ef046e) (w 0x22544fe8b790a6a 0x345405e89251e66 0x49c1ad894c824f 0x49e448891f1266)))) (q (q (q (w 0x2f143448ae715c1 0x249c31486f9070a 0xbac123866c828f 0x19b20b0c3590536) (w 0xbc1d884e31f2a 0x58455082ed05de 0x374074810c838b 0x2f7442f879f038a)) (q (w 0x205c43481610f7a 0xe2420a81470f92 0x33c4346868b070a 0x18a44968bc50df2) (w 0x2f449280c31266 0x12b478581f4821b 0xed41a886e70d32 0xe24804828f0c0e))) (q (q (w 0xbc270414784c2 0x1e7c0748bf91542 0x716347869117ba 0x249c4968ae11a2a) (w 0x105405e89250186 0x5e458888c283bf 0xbb41db8ebf01ba 0x77c3488353070e)) (q (w 0x174420a814715c2 0x1fbc49389330c52 0x225452a889d0ebe 0x2264437889710a2) (w 0x24d4448891f021a 0x49c05e89250186 0x176c0278ede828f 0x7144a6404f98fe))))) (q (q (q (q (w 0x295444e875f1266 0x225c428804f112a 0x24944968629021a 0x13e4998d15017a) (w 0x14f411d81d30811 0x230c4a3831704f2 0x24944718337018a 0x230a0e2c933017a)) (q (w 0x1c9449489cd018a 0x181c1da83510dd2 0x7140279009051e 0x1fbc4998147070a) (w 0x2264437889d0ebe 0x24d4448891f021a 0x2d94461404f824e 0xbc40b080e905a2))) (q (q (w 0x9241da8385082a 0x13c14d866d048e 0x1d7c3f789330c52 0x43444c886f113a) (w 0x2f44928891123e 0x6c42f1404f824e 0xd440ed83fb05e2 0x1b9c1878505037a)) (q (w 0x1a7c34e85bf0b9e 0xefc30e83eb0d2e 0xe144a680e90486 0x24a4314817f1a72) (w 0x224448f89331c6a 0x49c0618927126a 0x13e02780bd124a 0x1aac02783231185)))) (q (q (q (w 0x3804494404f9266 0x24c449980f9019e 0x27dc1bf404f809e 0x1bcc7b5868d06a2) (w 0x162c30e8fb681f3 0x14842748a270b22 0x2f44718933019e 0x24ca086c04f126e)) (q (w 0x24dc08689291bfe 0x1b041b0404f809e 0x23c0828162821b 0x13e02788c4824f) (w 0x17220a3c4b30419 0x158c361416199ca 0x158c28141b1809e 0x2d6c1e241c5809e))) (q (q (w 0xd475741df87e6 0x171c0ef85cb19ea 0x133c6c983e107e6 0x238c0d881c509a2) (w 0x24a20d8c04f0ac6 0x13a449980cf1bfe 0x3f20e2c0bd0362 0x24c445182a302f6)) (q (w 0x247c008834f1562 0x158c06288c30eba 0x24a40c589250186 0x2f42748933019e) (w 0x6c449381c5126e 0x1e447ea404f809e 0x111407383d2818b 0x2ef207ec4db09be))))))) (q (q (q (q (q (q (w 0x90a0d8c4e5088a 0x24cc06784e90abe 0xbfa067c04f017a 0x37428841c5979e) (w 0x27f45bc835b09be 0x14ac5e2889514aa 0x1d7448f84bf009e 0x1b1435880111256)) (q (w 0x249406180cf1266 0xb406141df817a 0x230c074894c805b 0xe243a284391716) (w 0xb444a8a0919e2 0x12fc027852b1242 0x30c358875d123e 0x15bc008892b0c52))) (q (q (w 0x24cc36281df0ae2 0x2f606780bd124a 0x24cc05e8e011261 0x3eda05ec0cf1252) (w 0x24a402785550a8a 0x2f44938a21019e 0xdba027c0cf1252 0x12a430b8ac10d06)) (q (w 0x1ca41bf86e8817b 0x77e2c3842e819f 0x38da0f3c61d0aa5 0x191c3dd41fb8602) (w 0x7fe7438ad70c9a 0x8363fe874f023d 0x236446e835b15d1 0x7bc10a420f918e)))) (q (q (q (w 0x2b9c50e8058842b 0x272402740598c52 0x90e3598902842f 0x21ea123c4b71dad) (w 0x94646c889f18e6 0x444ee85351445 0x12c4d642538ba2 0x13dc4b1425d933a)) (q (w 0x12140578a84852f 0x12c45742ab830a 0x1a5c37142b9915a 0xb8e30887230b92) (w 0xbae072806706d1 0x1fe429983e71591 0x47c16a80d10986 0xda403182eb041a))) (q (q (w 0x48c55f87e715ba 0x5fc17887d10f1a 0x73e0e7804e85e7 0xbee24a8d7d1f61) (w 0x38dc4728a4510e5 0x6fc1794325853e 0x1efc6308f410322 0x14b4192848d0b3a)) (q (w 0x5fc14f85f10a66 0x353a179c0e90c52 0x29c45de43278f3a 0x35c3f387e914aa) (w 0x12442468337864e 0x3a419b433b9b22 0x1244246803b02fe 0x17c44b789a31b22))))) (q (q (q (q (w 0x233c0bf804f053e 0x18a431c89590db2 0x444d08ac5134e 0xbcc0bf803a866f) (w 0x268436c88cf009e 0xcdc4d1896f0022 0x2b144d3863912b2 0x1b6401d88ce866f)) (q (w 0x233c0bf863912b2 0xc5c31c89590db2 0x3ecc2a5403b8d56 0xee41a883851476) (w 0xa7c43987ef15d2 0x5fc56289a7009e 0x18e44ac86d9119e 0x29a43f343418e1e))) (q (q (w 0x289c1a8852b15d2 0x132a1a4c70f14ee 0x181c33686270c3e 0xec07483410692) (w 0xcdc4d686bb0e1e 0x23ec0bf86ab062e 0xa7c00889a10be2 0x18e44ac8ac5134e)) (q (w 0xee02786d9119e 0x30bc01d8e35133d 0xcde2b68ba28077 0x13a1a0caa50845) (w 0x116c7f342218442 0x81610280c28693 0x26621a5c02b1331 0x63c729434f8622)))) (q (q (q (w 0x13c38d8bfa86c3 0x1ccc38d89ba86c7 0x87610e804e86d3 0xdc62c9858d1365) (w 0xeec1c382930f79 0xf861438e0b076e 0x5d40b880a10cf5 0x236c1d5841487cf)) (q (w 0xb647ad43e98a32 0xfd480d8a5287eb 0x10544db43f585b2 0xfa40bf83f50756) (w 0x254447443e98fee 0x1016029851287eb 0x108e44f817f1161 0x10a60bd818111a1))) (q (q (w 0x212c2048abd18f9 0x41407a836b0122 0xc2c13c8fd50742 0x23fc4db8415086e) (w 0x31420a442f85b2 0x5fc219c8c111b6 0x10a42118179085e 0x2c0c062442f87ea)) (q (w 0x10cc0bd88b9082a 0x1b1c05f443387ea 0x14c02b81eb18e2 0x4140bc83af1852) (w 0x304c1b5840901ea 0x10dc581830b04f2 0x10cc21782d9082a 0x1c14049851280a7)))))) (q (q (q (q (q (w 0xc4c7ea86511276 0x2fe25c89130142 0x14c48980c50655 0xc5c1fa88da80a7) (w 0x2ac445c40c580a6 0x5ec18b858304f3 0xcae0298557018a 0x22e441b810909e1)) (q (w 0x5ec02983170656 0xcae1178557018a 0x154c256861d036d 0x1d2c6238de903de) (w 0x155c1bf88370212 0xe449c41b79faa 0xdb450b876d02ba 0x401201cc55706fe))) (q (q (w 0xe40db8583042a 0x160c284403985b2 0x269400e801907be 0x1af430b85c5002a) (w 0x33c39490030d32 0x5e41958039125e 0x244c2ab8053062e 0x49a01cc053062e)) (q (w 0x33e1f3865105ee 0xdac09384051305 0x33c38280931aba 0xb64187896d203e) (w 0x407c0af40cf8972 0xafc1898cf302ce 0xe9c7ea836b0122 0x33e06781278972)))) (q (q (q (w 0x2946a080930e09 0x59e25c836b0f6a 0x5720dbc96d203d 0x33c195c13d01ea) (w 0x22e40938167036e 0x14c18b80c502f6 0x14c18b891302f2 0x328403d843a819f)) (q (w 0x5bc09e81530182 0x12d42c380a703be 0x5a45318434824f 0x36ac1b6815b027a) (w 0x17a42a985b90126 0x5e425a81e3024e 0xc5c0678739003e 0xebc1f4803900a6))) (q (q (w 0x5ec02983171172 0x3140bf89b7018a 0x154a00fc053062e 0x105a01cc58b0b22) (w 0x58452c40538aba 0x3161f18c290c22 0x30a2067ca3f07b9 0x49e1ee89131c02)) (q (w 0xbf20a9c50d087d 0x2ea406e80e9062e 0x1ac41ee81b91182 0x49c425880b0a6a) (w 0xf8c6728e03102a 0x33e06789831852 0x30a40678d631235 0x2052067c3dd1226))))) (q (q (q (q (w 0x12cc24d40c5818a 0x5860089030824f 0x108a0b3c58306e1 0x2c1c06141698852) (w 0x6e60c38daa836f 0x30a141c2830185 0x12c440942fd91ce 0xf763918a3c86e3)) (q (w 0x30a0efc19503bd 0x34d406142e785ce 0x276045809c87cf 0x30a078c31501e1) (w 0x2c0c5ba40d581aa 0xfd62fb87f087d3 0x335a202c5f114fd 0x28fc22a44098022))) (q (q (w 0x105e2fb8bca882b 0x3621d6c01b0759 0x15ac7fb40d986b6 0xe861d08dbc8847) (w 0x30a214c58f15dd 0x125416e426d84da 0x5ce0c3817285bb 0x86a01ec17f0079)) (q (w 0xccc02740e781ce 0xad615a804e8437 0x13a15bc2b7009d 0xb0402742a98552) (w 0xb0e161804e8583 0x13a190c321009d 0xc64027432f865e 0xb16162804e8633)))) (q (q (q (w 0x13a156c2ad009d 0x20c02742118422 0x21e043804e8107 0x13a044c089009d) (w 0xc7c027407580ea 0xcce80d804e863f 0x13a0f2c1e5009d 0x73402741ed83da)) (q (w 0x7460e8804e839b 0x13a040c081009d 0x86402741eb83d6 0x13e10f804e8433) (w 0x7620fac1f703e9 0x7dc16441d983ee 0xb260fb82ca843f 0x26520fbc1f70669))) (q (q (w 0x17dc23842cb86b6 0x260c18385c6866b 0xf7c61480cf07c6 0x172c12b81d8860f) (w 0x86c35542578b8e 0x10be0f685ec87bf 0x30a2219c08719bd 0x10e44c144358116)) (q (w 0xc1c0da85ca8877 0x309a0dac3e3019e 0xc341e5830783ca 0x115618c83971606) (w 0x143a1e8c31907a1 0x1a9a22bc17b187e 0x1176397845b8642 0x1d744068f091096)))))))) (q (q (q (q (q (q (q (w 0x10d44058c29018a 0x260c12b843b108e 0xb6a062c3e3019e 0x310c7a140cf8d26) (w 0x140a16dce570756 0xf8e2e783eb1946 0x11401285850005 0x3a42fd82f10252)) (q (w 0xdbc1bf896504c2 0x244c4e5835106f2 0xe3af878f0fde 0x259a21acaeb1395) (w 0x1186464875d158a 0x44469833112b9 0x11d65768a9888e3 0x11f644d8855101d))) (q (q (w 0x361a23fc5351f75 0x4cc766840f03d6 0x2422099c31f0112 0x20dc5598a7b09a2) (w 0x103e4ee891309ae 0x103c07d807f1569 0x7441f9901081f7 0x126e2c1898c881f)) (q (w 0x6d2250c0a103e9 0x24ec0da44a385c2 0x3bc0da44b9826a 0x66c3018c3b1a12) (w 0x352c0da44bb8636 0x170c327847b0a36 0xf4223dc40d19ba 0x33bc51c43d18732)))) (q (q (q (w 0xb6e2ca82da8997 0x263a266c4d10369 0x133e06e80e91d42 0x134604080750369) (w 0x147c45887e7046d 0x13ac2958a310eae 0x256c1ad8b150d3a 0x1a941f7871b1516)) (q (w 0x42408380f7036a 0x26dc6b189b501ba 0x35dc23d41078d92 0x9fe13f81d88213) (w 0x2e223dc3eb1905 0x2e650e8d8f194a 0x1bd226ac3210d55 0x392467144db95b2))) (q (q (w 0x1f92271c3eb02ce 0x1a7412b40b98172 0x3f540b5831289cf 0x173c3bc8b3e82d7) (w 0x2a6c02744e98b96 0x6d2185c30d0616 0x294417084ed83d6 0x98c0da44f194a6)) (q (w 0x5c40ba813d027e 0x13ce314814484c7 0x3e0a284c1cf1065 0xd5c1ea450d85c2) (w 0x13f423684fa87ab 0xa2431d843088db 0xfd2144c7450c12 0x10e44db444f889e))))) (q (q (q (q (w 0xc2e185821c89fb 0x3d4a03ac1eb00ea 0x143e08884011776 0x144603381c10c45) (w 0x287402c8cf10fa5 0xa7c7a083b50fca 0x83202cc6290be2 0x1e343f3820b023a)) (q (w 0x1f3c3e88abf182e 0x1d3c02c81bf1f1a 0x16614f85f10a22 0x4761f784e709d5) (w 0x5400c801d0369 0x6607888e8802b 0x322a00ec03f03b1 0xfe31081d507ee))) (q (q (w 0x3c626e83030aa5 0x12820eac1a317a5 0xadc12f420b814a 0x1722106c1cd0122) (w 0x313a12fc61f039a 0xeac58f43038b2a 0x1c421843f78b2a 0x310c090801480e3)) (q (w 0x137618f81348943 0x154a1ffc3ff0bb5 0x366406380930146 0x139e5c980148147) (w 0x5202dc71d00b6 0x5c0da4517814e 0xb32009c01b0026 0x2f400a40178632)))) (q (q (q (w 0x1aec38883ed16ba 0x2f6151887a8037 0x14cc01787a11541 0x79a166c4df09c2) (w 0x5244708b8d0c9a 0x16545398b5d0296 0x29cc74681770d76 0x130c16641e78606)) (q (w 0x33e067800d17f2 0x62c086812716c1 0x189c05e410d8a56 0x27540c38a73115a) (w 0x1cfc1fb42cd8dd6 0x30ec07784ec87db 0xc7c1d5812d061a 0x13721fbc1850112))) (q (q (w 0x52261c19d0112 0x6360c68e091062 0x373a106c61f0419 0x6462b44dd87e6) (w 0x1b2c22340198026 0x1a7c0e244ed8a62 0x7162e785c907ca 0x90c5f086090da5)) (q (w 0x18ac1ff451b9f2e 0x182443b86891eda 0x3a0c12186d30da2 0x206a1ffc9fd0a6a) (w 0xc1c02745258582 0xc6416080870a4a 0x21e4e884a0809f 0x154a160c4fd11a1)))))) (q (q (q (q (q (w 0x1c041d943079576 0x17bc34f86d50dce 0xece1b786bb0bda 0x61c04882b70191) (w 0xea47ed8b8289fb 0x194c2b043a9845e 0x14961d483090e1a 0x1bc29dceed0369)) (q (w 0x1a6c292453d80f6 0x150605281f48a7f 0x5d4256820b015d 0xc0e1d583031886) (w 0x1c34187827d03e9 0x9ec0fa45458fc6 0x313c25681750bfe 0x1a6435085448a93))) (q (q (w 0xfb61d783ec8a9b 0x1512054c2f70151 0xbde6328c570d32 0x15162ca81870605) (w 0x13760eb807b09b9 0x1c0a2a7c49117bd 0xb7c1d4897b184e 0x69418d8f830d36)) (q (w 0x373c09e843a834b 0xb24127824d02b2 0x30606480c104ea 0x5b20accc3b0971) (w 0xb8409e8e570a82 0x6e420d8d53018a 0x93e21488310aa6 0x5ce2c7814102e5)))) (q (q (q (w 0x9d666c801f0771 0x11fa21dc05703e9 0xfd20e5c1cb0a52 0x232c02d444d889a) (w 0x3a0c665844c80b7 0xd6c4fe853508fe 0x12e61ab8cbe889b 0x4f406480770189)) (q (w 0x26425882b30142 0x2efc0ba865102e2 0x16a03bc187031a 0x76202dc71d0756) (w 0x14fc18440c5812e 0x119400a42b38026 0xf4638f83d08a7f 0x61c7208517018d))) (q (q (w 0x522a0c2c50a2f 0xb147208517094a 0xad415483e8858b 0x154e7c98ebe8553) (w 0xaaa0e6c1cd0441 0x4c0b24221827e 0x5443fd801482cb 0x294328816d0b26)) (q (w 0x61c1b78381074e 0xe320a8c01316ba 0x129405383130b26 0x2442155c013030e) (w 0xc4e2b6859f07c2 0x1bec00a813f0909 0x6241bc8b5d0ea2 0xc7c46d438d8026))))) (q (q (q (q (w 0xb4c300431f8642 0x1aec0d78038874f 0x2f9a01cc5210e1e 0x7b41d941af8c5e) (w 0x2d3c250822f081a 0x165435d81870ca2 0x2f21d9c0130756 0x22e4180c32d0602)) (q (w 0x165453986270766 0x128626a89df0d76 0x17ec0148061019d 0x1d7c3ba8a550252) (w 0x21ac2bb84730f1e 0x125405e88e510e6 0x1c3445c86270546 0x13d40fe85950766))) (q (q (w 0x13544ef86bb1302 0x12841c2817f01d2 0x236c29585330a5a 0x1c2014c4d50266) (w 0x13645238c61091a 0x2702067c3a704aa 0x19c4303862902ca 0x1c43f5886f0ce6)) (q (w 0x33c2b6859d01ae 0xe9c26a89810e7a 0x14b42cd83af0a56 0x1bac27a81fd0a66) (w 0x5960bf80e90052 0x1ba43df8607035d 0x21243f7800306e6 0x6be4c0817f0b56)))) (q (q (q (w 0x8f43288b5f1945 0x123424a8a9d1172 0x4c4c084f503fa 0x35c0388f168943) (w 0x1cf425081af0ada 0xe1c1c484d51302 0x166c1d7852b02ca 0x13d40fe85330a5a)) (q (w 0xa60bf80290dd6 0x59626a813311b5 0x13544eb40298052 0x165429040298052) (w 0x2f2406441af8026 0x61c25580930fde 0x16ac48388b91092 0xbc1e944a195f2))) (q (q (w 0x129655f897105e2 0x1efc70583730fce 0x1d7c2c244d99222 0x1fb411545218fde) (w 0x8ae3c3878d157e 0x22e40418b5d0589 0x1b9a041c1790302 0x83468742c58d36)) (q (w 0x83645c80130c22 0x20e0bf808311b5 0x156648385171171 0x1f9c1dd8ccf050a) (w 0x244454e8e0b094a 0x26044e585330a5a 0x11aa2afcd1b01d2 0x212442b889d19da))))))) (q (q (q (q (q (q (w 0x22e427e8eb088d7 0x270424781ed120e 0x15b4424846b0b56 0x32c0da45618026) (w 0x1e0408a857983d6 0xb147a08045061e 0xc29081290bf6 0x185c04b85610f1e)) (q (w 0x346c2af84651102 0xe141c3838916ba 0x277c4c089cb09ea 0x20c0b280e90036) (w 0x4c014852b158a 0x382c25287ac8af7 0x15fe299852d1222 0x1a042478627148d))) (q (q (w 0x1fbc1dc8285054a 0x346c44085610c2e 0x1194041865916ba 0x4c00d89df0ada) (w 0x9541ac87770f86 0x26044e5857f0ada 0x15ec1d3801b13be 0x2b14041816501d2)) (q (w 0x1562152c0130052 0xa3668d8285051a 0x33d454f8617012d 0x32c27083e5084a) (w 0x114073811506ee 0x2954538812900be 0xf43f387e9157e 0x2d7468d828d139a)))) (q (q (q (w 0x3a404189cb09ea 0x14ac48887830026 0x5944c089cb0a66 0x291c247820c807b) (w 0xdbc01e856d0c6e 0x20c2bd82a504c2 0x14ac562801b13be 0x97a014c0130052)) (q (w 0x18443738d0f0d2e 0xf6130801306de 0x318424783590f81 0x15b43198a4704aa) (w 0x22e2065c3a70afe 0x83668d89070a82 0xb140068579061d 0x1943c780030bf6))) (q (q (w 0x16ac69d884900c2 0x185c04b820d091e 0x157c232856d1102 0xe141c38b5d1a36) (w 0x14ac041898109ea 0x594074801b13be 0x382c42c40038026 0x32c2b685f504aa)) (q (w 0x26044e580030afe 0x277c01480830cb2 0x4c0b280e90036 0x2f7a001c52b007a) (w 0x21bc05b866f0496 0xcb423987eb0ee6 0x22e431384a10546 0x2d741d98a731102))))) (q (q (q (q (w 0xe9c232848d0b2a 0x14ac0b280e90afe 0x26044e585330d92 0xa635d800313ae) (w 0x4c2ca86bb03cd 0x10340f68d3c807b 0xa41c28595007a 0xa6001859b075e)) (q (w 0x1aec01ec01311c1 0xa6295802904c2 0x21bc1b78ae50cdd 0x1c43f582610c62) (w 0x15b42ce80d70afe 0x14b429580cf074e 0xc3a041c0130a66 0x79465189430d42))) (q (q (w 0x4c5ae87a51dce 0x5940748083070a 0x14ac01489df0e7a 0x26044e5859b075e) (w 0xc1a014c00313ae 0x236c0cc8b5d108a 0x6040bf89071172 0xe00980030052)) (q (w 0x1a5c32284530029 0x282c5ae86870cfe 0x276a014c2ad0c22 0x4c01c4083835e) (w 0x14cc29684d8816f 0xd2c26a80028197 0x4c01c899c8007 0x35e36183be8073)))) (q (q (q (w 0xa0b2c0810789 0x3c4cc400389aa 0x6be4ee85350333 0x345c6db40038006) (w 0x92e2958e4683cf 0x4419083ab0565 0x8ec16f830884bf 0xa146c0131faa)) (q (w 0x1b240cc400389aa 0x140c34c82cc8333 0x17c43f5886f0606 0x441ad899715d2) (w 0x1402151cd630b2a 0x312152c6c9075e 0x40fc30980c58c36 0x5425482ad87d6))) (q (q (w 0xa7432442b38b26 0x2a9404b88ad0c0e 0x141c0da8cf51a8e 0xa941598a791dda) (w 0x288c151899d1c92 0x6642cd817f1c8e 0x4c29580030a6a 0x664723834e8333)) (q (w 0x520ccc52b0a6a 0x170c28e841304b2 0x9f43d2873d081a 0x166c1d78cdd14ba) (w 0x14ac0cc89dd1382 0x4c00d42598026 0x2ed44e980148037 0x6d2152c40d16ba)))))) (q (q (q (q (q (w 0x6e404b815f027a 0x61c44086170126 0x270204bc4b716ba 0x6644ee8259054a) (w 0x1aec1d4836e82bf 0x2b5c29242598026 0x4c35d82591802 0x45c0fb852b0b2a)) (q (w 0x6644ee85d1075e 0x26644eb82f313be 0x2604001802b02be 0x31481f42599396) (w 0x30c407c40c587d6 0x287455f85531f1a 0x24441f087e50fce 0x1844062888108ca))) (q (q (w 0x346c074817f0a56 0x14cc00d89df16ba 0x57c4e589810a5a 0x6644ee802b1332) (w 0x9ba07cc2590006 0x3d040318055013e 0xb3c6188cfd153a 0x251c7c687fd0252)) (q (w 0x244455f8a710ee2 0x34ac3f287e70fd2 0x277c07c83130ada 0x272c00182590036) (w 0x5fc0cc89dd1302 0x266407485330a5a 0x266202ac15f0056 0x236c0cc89dd1c22)))) (q (q (q (w 0x3e340fc406380aa 0x1f9c3f58abf10de 0x1f7c472409f853e 0x125416e835906a6) (w 0x21bc3158e3681f3 0x27e2f887eb013e 0x187411781d91919 0x358400a87a507d6)) (q (w 0x3ec0c288450e7a 0x166c1d7852b16ba 0x236c0cc89dd0006 0x156009806300aa) (w 0x346c00a86170189 0xc2958b5d108a 0x15602a819913ba 0x3740748e9111a5))) (q (q (w 0x2d7c29f40638022 0x2e941c488b30196 0x14b40bf8533019e 0x33d2062c9bd12ee) (w 0x158c2838503073a 0x4c0088b5d018a 0x234c0c28408818b 0x2dc4e280c50197)) (q (w 0x26fc7238a2300c6 0x6644e180030a56 0x171a031c0550022 0x282c34b8e03003a) (w 0xf24117801d8c22 0x270c03180c58e46 0x440cc80030a56 0x52031c01300aa))))) (q (q (q (q (w 0x4c5ae8b5f0d46 0x2f420f8872819f 0x5fc06788ad00d2 0xa7c01c86290622) (w 0x37455189970be2 0x374551899b01f7 0x1540cc80030a56 0x391c4cd415f80c6)) (q (w 0xe6723803883f3 0x1dbc0e084510119 0x14841b98ad30176 0x21cc3f787b10eea) (w 0x22b40348495017a 0x17c4188817f019e 0x264c4cb8c4b053e 0x14ac0fc80390496))) (q (q (w 0x664001815f0022 0x217201cc06300aa 0x37466981851dda 0x1bac39d8fac811b) (w 0x166c1d78a11011a 0xefc34f8bcc811b 0x211442e8015027a 0x2dc46f8b5d030a)) (q (w 0x23407480dd0a56 0x227c24a83248177 0x22fc2cd80cf02d2 0x10e427a81fd01d2) (w 0x23429985f10c52 0x10e446c408d8176 0x236074808d0177 0xeac283854d0a05)))) (q (q (q (w 0x27840088cd3017b 0x15dc4378f5682bf 0x22f416780f90f16 0xa7c0bf80b7019e) (w 0x3e627a81fd0be2 0x262212cc0b711bd 0x3e412c426f816e 0x3fac0ec40f984de)) (q (w 0x18741df85cf0d2e 0x21146b0801507d6 0x57c07c8b5d030a 0x234299852d0a56) (w 0x3e404189d881f3 0x3eb446e40838a56 0xebc4c2873b05e6 0x13d40fe86eb0b36))) (q (q (w 0xc4c5408ae081f3 0x27c1c28ae7143a 0x94424a830110d2 0x18a42f880cf113e) (w 0xbcc07c852d0a66 0x23404184f503fa 0x2fac225409f8872 0x14004800b156e)) (q (w 0x2342f8809f07b2 0x33c45b40058106 0x123c45b40099f62 0xa1c0678a9d0b56) (w 0x21244a38f8d0626 0x1e343c78abf0fda 0x14cc0bf80090f0e 0x2ec4be852d138e))))))))) (q (q (q (q (q (q (q (q (w 0x234041800513b2 0x1540cc80030072 0x14ac0fc400580c6 0x66402a8005158a) (w 0x76391801c8017 0xe6009852b0189 0x17c155847b0029 0x18e7d881291176)) (q (w 0x122c23282ad0029 0xa1c18985ab153a 0x1fb442489471f1a 0x1e1c3c6878f157e) (w 0x14b42958e4900c6 0x28444e789850a66 0x44c01c88dd02fe 0x1400584390072))) (q (q (w 0xe001819900aa 0x263a002ce05135d 0x49c2da400b9c02 0x62c02ace490073) (w 0x391c4c784f50936 0x3002031c0030a56 0x194428183810d32 0x6f467b40838026)) (q (w 0x33c30e88b10b9e 0x26d42f8816709c6 0x23440098011000a 0x33dc04188b0811b) (w 0x6d41f984e9037a 0x14ac0468eed14f2 0x26d431485f111a2 0x2b144a28011000a)))) (q (q (q (w 0x1405b89ba800b 0x592002c52b158a 0x29e406b81b519ea 0x10e400284d4813f) (w 0x1671a800300c6 0xc3a05bcb41181d 0x6d477682e102d6 0x351c0dc8d5d03ea)) (q (w 0xaac0c380150126 0xb3a05dc013096e 0x392405d40b7816e 0x2dc45880bb8022) (w 0x23444a281bb06b6 0x357432b867c818b 0x61c25880930c26 0x26d406284d481af))) (q (q (w 0x19641d78960818b 0x44e2ca830281f3 0x440c380f91376 0xd6c05b88b10cb2) (w 0x3e60dd88d1128a 0xebc375873b08b5 0x165412f415f8cb2 0x3e432c815f1376)) (q (w 0xc0318005018a 0x2fb41db40058872 0x1562c1805480c7 0x1429580c58316) (w 0x3e60e88dfa800b 0xe2044c0890269 0xe62c1818b16ba 0x142958003136e))))) (q (q (q (q (w 0x26dc2958146826b 0x7a20a3c0050006 0xebc0a387390316 0x4d43758003136e) (w 0x4344ef4135800a 0xc00289b7026a 0x1629581e68007 0xc002873112ad)) (q (w 0x256c29a8966800b 0x4d619786ac821b 0x2b1400287310219 0x4344ab40058006) (w 0xa20a3c731021b 0x14ac1e4822f003a 0x51c0018aed0026 0x160018005104e))) (q (q (w 0x2e944538b5f1a61 0xa607484d50ac6 0x258c45386bf05f5 0x3a42f88083028f) (w 0x444ae8629118e 0x2d7404f408392c6 0x231c01480831dda 0x256c295801312c6)) (q (w 0x14125863912ae 0x391c08640058006 0x1862014c0030a56 0x8fc442408386be) (w 0xa204fc60b069a 0x1a92002c0050eba 0xa600186c9149a 0x209c6db858b0159)))) (q (q (q (w 0x2b62958969021a 0x92c7598cad1339 0x140018029015a 0x256c1b486a48053) (w 0x1600180050052 0x328c13140298056 0x2b4460040ad8736 0x1a6c16f81e50476)) (q (w 0xc641cb8b71061a 0xc4b2852b0026 0x244056410d800a 0x23c41e98b0e815b) (w 0x1e3c52a8ae7199a 0x3944439886b10d2 0x193a0afc6290be2 0x57c4e08cdd090e))) (q (q (w 0x1bac4c089cb09ea 0x6241cb817513ae 0x167c2b68d2d0fea 0x26044e585630b3a) (w 0x3a4299852d0d92 0x4344b2899911b6 0x1400189b70052 0x328c47a888082bf)) (q (w 0x2d7c0cf8b5d072e 0x3a45d281659172 0x26dc46d89d71332 0xc4b2810d02be) (w 0x14ac23a80050052 0xc002896506f2 0xa459089de8053 0x1400189650a56)))))) (q (q (q (q (q (w 0x1600289b7035e 0x33d2014c18908a9 0x4c00b410d8286 0x58c1e18374802f) (w 0xce0098033006e 0xabc15d83c707d1 0x68c2dc80330192 0x31e45194037811e)) (q (w 0x23e4ce89971896 0x172c30385bf152d 0x10ac1fd80350b9e 0x2bf201ac3f31a96) (w 0x308c2df886907f6 0x122c0938b150ce2 0x120a1c3f3006a 0x222002c52b018a))) (q (q (w 0x2594002819b144a 0x1a5c12b40898006 0x22041f5861d0dce 0xde42958031108a) (w 0x1400189650336 0xc604489dd16ba 0xc429a8e3d1331 0xc6002852b136e)) (q (w 0xc40d4852b00a9 0x10e4002800312ca 0xaa40144003800a 0x124454e40058632) (w 0x10f420383408053 0xc6265808107e2 0xdcc6588d2b0b4d 0x1e343c787ed1092)))) (q (q (q (w 0x295441f8cb680ab 0x45400080d100da 0x6022876b0f02 0x2afc52a80e71e45) (w 0x11400083730fce 0x5fc02a81290bf6 0x1304673400181d2 0x137c65885a70b5a)) (q (w 0x1e1c3c78a551092 0x2df452a8f2280db 0x13f43284089907e 0x32dc2d688b90916) (w 0x4a4022805f0112 0x13d42ca806d0bf6 0x3a44c089cb0006 0x2664000801313be))) (q (q (w 0xc27a89d70056 0x25940bf89811396 0x64db88db000a 0x141407b8acf0219) (w 0x13240188acd036a 0x8a450640318026 0x326419b84451a56 0x251c27285a70b5a)) (q (w 0x29543f688490b0a 0x1e1c3c6878f157e 0x2832022c0e902fe 0x2cc3f785211a56) (w 0x169c2d688210926 0x194006808901a2 0x1142fd812900c2 0xc27a8b5d041a))))) (q (q (q (q (w 0x19640bf89811396 0x277c78489dd01d2 0x266478489dd0036 0x236c00089650062) (w 0x592000c005136e 0xc4cc80e90c7a 0x259401589b713ae 0x7d2002c8db0002)) (q (w 0x28432a883b19ba 0xe4415782df014e 0x67c1cb83cf12f6 0x2954415400d8026) (w 0x6ac1a8800c8037 0x22e400289dd0e6e 0xc4cc80e90c7a 0x259401589b713ae))) (q (q (w 0x21a002c8db0002 0x1654181853d081a 0x22e4002819f073e 0xac4cc80e90c7a) (w 0x26dc46d800312ca 0xb22002c9d70002 0x5d406380910502 0x29c24f84890426)) (q (w 0x61c4408ca319ea 0x17c5af8b5d0026 0x277c02a800d8252 0x27741d789811396) (w 0x3a431e88b91e12 0xc4eb89b702fe 0x13d4036800c8063 0x22e41d789811396)))) (q (q (q (w 0x275c0bf80e90c7a 0x401886eb0006 0xac4cc8f0913ba 0x164db800511b6) (w 0x105a006c3970719 0x16b464c84450ada 0x212427286cd1a6a 0x1e1c3c78a5513fa)) (q (w 0x329c05640318d62 0x12dc16383710192 0x3ec409488b900be 0xc4009818901d2) (w 0x3a432c89810006 0x6ac1af880113be 0xbe429440318026 0x137c27286cd0d26))) (q (q (w 0x3a455f8a5513fa 0xa9c13286f880ab 0x76412382030c4e 0x40fc0ed805f037a) (w 0x158c651883b06e2 0x1ea444a8cd505c2 0x236c4e5800300aa 0x344ee86b10cb2)) (q (w 0x624653880113be 0x25941638cc1027a 0x5f400988b9096e 0x6ac1ab835f0062) (w 0x14000800d13ba 0x236c0158999136e 0x2eac02a400d92ca 0x25a018c0e914aa))))))) (q (q (q (q (q (q (w 0x54402ac2ab1a16 0xf8a030c0b71172 0x1a4c25e8bf9037a 0xc55f8a5509be) (w 0x15445c406d81d2 0x1841a887871f62 0x1560748f0913ba 0x277402a861100d9)) (q (w 0xac4cc800d1e12 0x44db88db000a 0x288468888808003 0x28846888014800b) (w 0x156040840e801b 0x2e52030c0130475 0x4c1b7406d8026 0x21e009836a8103))) (q (q (w 0xaf2044c013184d 0x4c6ad40978026 0x29e0098cf48143 0x36b2056c0131b71) (w 0x4c74340b38026 0x3260098fd4818f 0x4012068c01308bd 0x4c32840e78026)) (q (w 0x4360098b3a81ef 0x324208ac013068d 0x4c56b41518026 0x58e0098d5482bf) (w 0x323a0b2c01304e5 0x4c15841678026 0x666009894a82d7 0x2a7a0cfc0131239)))) (q (q (q (w 0x4c09b41a98026 0x6be00981fe826f 0x98a0e8c0130749 0x4c27141e78026) (w 0x13e009804e83d3 0x6920eac01303a9 0x4c0b941a58026 0x4e009807682e7)) (q (w 0x29e46198a2105ad 0x40d1858319aa 0x370c000407792ca 0x266203bc07712ca) (w 0x100c00041f99786 0x1dc46d800303f2 0x155c01c407793ba 0x603b80010073))) (q (q (w 0x9fa03bc5950179 0x2f623d903f00fe 0x299c68d81631a31 0x25920b1cd771c92) (w 0x1b820fcc0010976 0x220407781a90692 0x2d740978d611a16 0x20d4c185108a)) (q (w 0x36c4c141338266 0x22e206dc0730256 0xd6c0dc88930302 0x4bc4ee80dd1d9a) (w 0x245c44080db0352 0x6144228e491ac2 0x7e41d7873d0266 0x275c00089b70006))))) (q (q (q (q (w 0x4ae1ac8bde81b7 0x36c03bc0770265 0x392405e888081b7 0x36c0998001108a) (w 0x3743ab407780ee 0x160c619800481b7 0x160008077033a 0x1203bc3ab0319)) (q (w 0x14206877d0212 0x6000800502c6 0x3a40bf829f0675 0x4260bc8112800b) (w 0x2d3205cc0b90771 0x151c20a80a708f2 0x2cc41f78e470cbe 0x135400040a78992))) (q (q (w 0x219405a8a8a8267 0x1d744ae40b59462 0x29c5fa41638022 0x33c0a341a98d56) (w 0x255a0a3c6a50e4e 0x2fd4393814701d2 0x18a40d486ab0d4a 0x51e46481630be2)) (q (w 0x51c4f0863912d1 0xfbc05a8ea0828f 0xc7439d40b59c8e 0x1b242cd86ab0d4a) (w 0x1d744634147828e 0x6a670e8147828e 0x26bc0fcc84d12b9 0x12d45bd41ff8022)))) (q (q (q (w 0x17c41f981430d7e 0x158c6058f328287 0x18a4282850307f6 0xfac12b85bf0d3a) (w 0xc744ad8143001a 0x18a42f886c90d56 0x25a2006c1ff1192 0x6a400689bb109a)) (q (w 0x360998001028e 0x3a431e80cf1165 0x51e00888d31322 0x2b9c50e8ea91b99) (w 0x153c33641a98c52 0x1f2443485851c6e 0xe1c1c481a90fca 0x17c414f84db070a))) (q (q (w 0xf8429341ff8c52 0x215c42a87ef14be 0xe14109c6ef15c2 0x7fc34486b70172) (w 0xa7c31485f112d6 0x17c40e4800483ff 0x21142a540058c52 0x5fc00281ff01f6)) (q (w 0x33c0b440058d92 0x1a2435b821281f7 0x17c405c83850c52 0x33c12841c9853e) (w 0xe140e481a910d2 0x1445f80fb0172 0x29c0a385f10c52 0x13d40fe86a50e76)))))) (q (q (q (q (q (w 0x1614f83af0b36 0x33c0048045116d 0x26e4053899712fa 0x1a9439d80a7132e) (w 0xebc2cd84f503fa 0x4cc001800511b2 0x22f2002c00d0002 0x2674074863d019e)) (q (w 0x166c352873b014e 0x144ed88df075e 0x4099800d0006 0x2b9c69284de800b) (w 0x38dc435886914aa 0x3bb40da80350916 0x17c4314808d14f2 0x29c4d784cf131e))) (q (q (w 0x1a9414f80110e4a 0x28842f480c48013 0xebc35280090e76 0x1400081330006) (w 0x385c2664009801a 0xebc71a814314da 0x234400888d30c52 0x4099800d0012)) (q (w 0x14f42154009800a 0x22dc2c181e9096a 0xd6c3ab87e7181e 0x26e44da8e350376) (w 0x23644da8403132e 0x4cc00680030012 0x23aa004c0050002 0x224c0bd88bd0bd2)))) (q (q (q (w 0x38d451089e106b6 0x100c4ce80e913b6 0x1400488df1376 0x4cc0008003001a) (w 0x18f43eb8112800b 0x1a942b98b1901d2 0x2646486eb0022 0x256a006ceb3118d)) (q (w 0x340048dff1d66 0x18f42a288ba8013 0xebc14b899b01d2 0x3c241518990801b) (w 0x1a943878573001a 0x36004817f0022 0x6ec4bc80b5131d 0x1a946ff84cf0e1e))) (q (q (w 0x177a006c00d0012 0x332c36882430fa6 0x3ac3048ae713fa 0x2c6c3f287e701c6) (w 0x42410788931202 0x253c1ad8573119a 0x235445f86a50e1e 0x236400888d30be2)) (q (w 0x1400483af001a 0x10e400080030266 0x380446840058002 0x36700895a8013) (w 0xd64c88f091385 0x1e1c05d8fb1114d 0xd7c3ae80e90062 0x255c32c84610356))))) (q (q (q (q (w 0x1d7400181330116 0x1d740068001000a 0x2a018c001000a 0x1147d8408d9786) (w 0x278450880bb1176 0x135432c89851336 0x22c56284f503fa 0x303c05d88ac808b)) (q (w 0x26745bc888f0fde 0x13540228f0906b6 0x22c04640458116 0xc01880450376) (w 0xc60008005158a 0x135443380bb113d 0xd6c368888f0fde 0x2b1446e88df0d62))) (q (q (w 0xc4004875d118e 0x358c00080050006 0x52001c0050002 0xf7c4228e49017a) (w 0x140018d630022 0x82c0ba40018002 0x165bb89e28007 0x264ee802b106d)) (q (w 0x3541a540318002 0x275c00089a913be 0x28744378a2a808b 0x1e1c3c2878b13fa) (w 0x7842ee408d8d62 0x120c4418ae7158e 0x357a053cbe10f46 0x111c436886904d2)))) (q (q (q (w 0x29c11382230522 0x14c429c86290d62 0xf2c15a80e6814f 0x2a7413080b58112) (w 0x1b2c3058df705a6 0x12fc07486b1014e 0x22e42b183190346 0x14e42988397009e)) (q (w 0x277c364800f1332 0x26044e580011352 0xf5404f8a9c814f 0x27e241888f0ebe) (w 0x2954177900709c1 0x111c439886b0ebe 0x27c11382230522 0x14e42988be10f3e))) (q (q (w 0x1f4456e813a813f 0x27c30386cb05da 0x22e405386910b7e 0x18a43588397009e) (w 0x3c4cc84bf01d2 0x44d489df0d92 0x13b204fc9811396 0x4a417881830522)) (q (w 0x2a741e983c1005e 0xd341ea84e1098e 0x1f2440b8869166a 0x319c44b88830f0a) (w 0x1ac404f8f331e2a 0x1e6425f80e9136e 0x14e429883190f72 0x277c364800f1332)))))))) (q (q (q (q (q (w 0x26044e580011352 0xe2c77b409f92ca 0x220c3af8a1d07aa 0x1f743588483111e) (w 0xc6405a40a78f72 0xc642b18c6b072e 0x1f1c1688b70816b 0x3ccc78a88950ba6)) (q (w 0x1ac418c809f016a 0x44d484bf13be 0x1b2400789990346 0x3c5204fc9b712ca) (w 0x27c05cc3fd0ae2 0x26a40078999097e 0x277c35886c90002 0x31047e28824813f))) (q (q (w 0x2d44ba8871072a 0x2f842e0831903da 0x277c35889cb1302 0x266425f89c10b86) (w 0x44d486c9001e 0x13e41fd842e8177 0x15c46ac8897166a 0x14e40d180bb0c5e)) (q (w 0x3c2e18999097e 0x277c36480011352 0x270402289b713ae 0xc44b28045013e) (w 0xd2a022c8db13ae 0x11601880450a62 0x60c439806913cd 0xa2c0ee8101088e)))) (q (q (q (w 0x29c04682270446 0x1ee43cc84310be2 0xf4c0e08ad2811b 0x2b7408084e10306) (w 0x1f3c3e88c170f1a 0x1e6421884bf01d2 0x7045d6409f8f72 0x27c17682f105aa)) (q (w 0x3542f8808d0d96 0x2f8425f80e90a1e 0x2e4046c5390a62 0x26040078999097e) (w 0x1b2400089a91396 0x275c4e089df0d62 0xf540418ebc813f 0x1ac4241888f0ebe))) (q (q (w 0xcc7e680ae814f 0xfcc04a85b9006e 0x4f40a08983024e 0x68c0ba80e702e2) (w 0x25d41cb85c31bb6 0xb4c6fb40338b86 0x98405386cb0e8a 0x14ac4eb85630066)) (q (w 0x26a425f89df0d62 0x170412989b70002 0x26044e5853117c2 0x1b2400789990a72) (w 0x377482c40338ba2 0x1d7c44d83d50106 0xcc438882d16ee 0x17444ef89cb1302))))) (q (q (q (q (w 0x44d484bf01d2 0x3c4cc85310a72 0x2cd435440338d92 0x18bc2b88d59112e) (w 0x266425f803308ca 0x44d4800f0b86 0x27c4eb89df0d92 0x236c4b28031008a)) (q (w 0xde364800e8067 0x12940e188251eb1 0x1c416a8f1b1e82 0x13cc4a382ed05e2) (w 0x1efc25f80e906b6 0x158c43840458862 0x36445c88250a86 0x12fc07489cb04b6))) (q (q (w 0x3c244db80011352 0x2fca04ac8db1332 0xb4c038833514fa 0x182c2e08f411bee) (w 0x3e5c3df8045012a 0x3a425f85390a62 0x272c4c080371332 0x1b2439c86b10a56)) (q (w 0x26a44ef835b075e 0xcc01888db0002 0xbc7b4407193ae 0x27bc4b882f109f2) (w 0x3c4cc80e9097e 0x356444a8897166a 0x10b43178571028a 0xc4364835b00e2)))) (q (q (q (w 0x236c4e589810066 0x44d489df13ae 0x34bc50c8126805f 0x158c2b589b70316) (w 0x6e43828dd48067 0x2565c7899880e3 0x3d4c10180670ea5 0xb54172897503da)) (q (w 0x99c2e0826910ea 0x2f84218833504c2 0x3d7425c86d1153a 0x27ec50e888d0b86) (w 0x205c56e878f0f62 0x2e2c26f860b1042 0xdc4cc80e9097e 0x26a446d89cb1302))) (q (q (w 0x1ac44eb802f0002 0x27e4e089df0062 0x2e2a053c0370061 0x29c4cc80e9097e) (w 0x44d4809f0c12 0x1ac44eb802f11b6 0x4e204fc9df0062 0xcfc1c587d90f26)) (q (w 0x1f1426389ed1bba 0x1ac444189fb143a 0x44d484c50ade 0x27b46ee881e8177) (w 0x2662062c56f143a 0x2ec36840cf9b66 0x2ee4ef86b111b6 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761333),(1,69521425837985653746442281),(2,15827770339336567537743),(3,9445877012551230136485),(4,16644751484),(5,1121528812594266196),(6,1121528811252088896),(7,16913465557),(8,2040039),(9,77077913330979719041130549),(10,14631420108),(11,1148549861475885096),(12,1148541614467260468),(13,69288544843958177214115750927562489860),(14,76473745654662470675374121),(15,4362502177),(17,39187906601334986866819359137068886097504411762706),(20,18777495616067495222860172621615841324),(21,2031829),(22,126035018114759726174216270),(23,9372063014103636746293),(24,16644014133),(25,9335169511111132962903),(26,623991300856338407472222347289),(27,16644743293),(28,16980386007),(29,139104932773974),(30,139104999932078),(31,138002468020357),(32,314474553079777631738553622560),(34,95044101707482679588515632277955637601417129208750105),(37,16979255381),(39,106115623952424),(40,11843381705806361255968),(41,139103053660244),(42,1135039057425899560),(44,95043005503197983679880139653632428742667049717874694),(45,140203907621086),(46,31133049908314295937155076),(48,12483674284),(49,38387896201692564689485856),(53,3300654586388159879863221498903696558469988356),(54,140204578291884),(56,9150598491436334850183),(58,12349136936),(59,140201424003217),(60,1139537709519003701),(62,2157984204184902108055627590249609728241708569649328832518),(64,16980091054),(65,11363757328498583478292),(67,12685000756),(68,12953559214),(69,1974485),(70,95044101707482679588576479506766592567651874371870745),(71,345766766297026165297458574678031545794601),(74,102767845207117744163954713),(75,132504104681649),(77,123709823770784),(78,138552760959124),(79,76775940211536992829915189),(80,9445881516151394664593),(81,594277112988789785409853915271),(83,16644743221),(84,97868145918004),(86,7121298999747664085137),(87,113260906021007),(89,1153061707239137464),(90,106113610276904),(91,2398346968101550194705),(92,38387896287281850008354895),(93,5152346103530803082054485611610165),(94,76775681912113105102872617),(95,74962293160161618802385031),(96,2676372571322933513347287172067149733575049257),(97,8322211925),(98,8376949640860961354256226435153964),(99,1153061709319880876),(100,1564844),(101,136904633532440),(102,63473212966837899587181743815665393708),(103,102767845207117743828410393),(104,140199410892852),(105,140203236384913),(106,38387564173822132971020313),(107,77380624486819679493005457),(108,15385147566805177770004),(109,15385255662543895494709),(118,2535563671855190409825249164050436),(120,77380661375804778315612350),(121,959367886438342803),(122,10000425012),(123,14899576977),(124,15167692840),(126,6896281736338511092681136528801817),(128,1012719580152844817852717539348),(129,1148554810352066750),(130,10000310324),(131,77077286101126274402222105),(133,1012719580152844824450391343129),(134,140203907670209),(137,9408920467960707153961),(138,8892344067253884559496),(142,990909024868671529),(143,1000352270494106844472881258528),(144,140202430939296),(147,15101280465),(149,307042075775556673538621874222),(152,17181958363),(154,140754200043560),(155,1148557009375445212),(166,309519165370242854677112946708),(168,140750441873553),(169,14020088499305101885472),(170,124826276857168573766492182),(172,855785095008821394),(175,17114325164),(176,1157562001888428096),(177,16710942784),(178,12819341489),(179,1153061708514443436),(180,1008889889078911009),(181,140753663172792),(185,1148538311436017716),(198,1148530067917447313),(200,8194407950801318875095517702299680),(203,1148541614803255489),(204,1153061708514386092),(207,1153027620231119008),(208,138555177050236),(210,1148539963723423889),(212,1022603459222863165624916181095),(213,4612122914324513988633),(214,4612122914324849532948),(215,9445881522748598640812),(216,56497869158019043824793587025449263124),(217,140204444491996),(218,9798992004),(219,4685909891720541683777),(220,13758505095),(221,138555176222816),(226,102767402377213166832230452),(227,1315079681447600132),(229,4650222623862814055677757141932133514748510212),(230,828759100070363176),(231,11073388584),(232,1153061708514320556),(233,11611185204),(234,9445746381771072995502),(235,11074052148),(236,774709854475821097),(239,1153045214430617745),(241,140752589643984),(242,11745419304),(243,999903582424924292),(245,11208286248),(248,38085332759438776219418673),(249,136901613322264),(250,1035923583015108649),(251,9150449853403419287593),(252,1121522766152777792),(253,97020466483687788613476393),(254,876630),(256,940944446718709459337173442604),(258,1531277205459083332),(259,125732122554547016065908743),(262,1117025213369090064),(264,101716705206312),(266,11946811527),(267,12616892456),(268,828759099600830504),(269,136901614051368),(270,828753601908244520),(271,7084346957107567919145),(272,855786744746025104),(274,762591013874160361819242381318),(276,18611342099260499994968268333807779889),(277,382494994515688989014953727337641728540692),(278,4649056922773817245740),(280,2292169806059659504054935750869000),(282,15235268792),(283,11806425149670160539665),(288,8276094665860639745236720230613024),(289,1711436583985127484),(295,5172608729671163630715125753094185),(297,1135034113918247005),(298,314465182133603519358027694100),(299,1017921276784058409),(302,1144053407936053374),(307,1720444884831576111),(309,140203907621017),(310,314468810091766587698415312928),(314,96718677764131257546309673),(316,1117016417545977872),(321,12544222867120810532889),(324,28135300469020532069232304747031250388287192449030),(326,12349456556),(330,140204511600833),(336,3925312291963820732886496538083335138504343577),(346,106114751766568),(347,97318390079528),(348,1139528367697166352),(352,15033171992),(353,132504104607784),(357,382498151756759435198178190410558245904404),(359,10330469437794794242065),(364,1466420),(365,1148536114426151056),(366,4169401061503622676497),(369,1139547611097170084),(371,38387158345452511361024053),(373,18135842833758628912242693),(378,103916265316404),(379,631418941572206531872925564969),(382,4685909891720541372436),(383,846774597487591476),(386,15089999660526313381934),(389,101166210940968),(392,136903425425432),(394,12416393268),(395,16711622708),(396,12953526312),(399,12415467544),(400,16711622696),(403,314470019017617731374547206164),(404,12581242467601325924372),(405,990895282853142580),(407,136902151184424),(408,16711688345),(409,12415565864),(412,1148554810285105312),(414,32038858743756181790359570),(417,623988277804234894565006475317),(418,139104395993241),(421,2031700),(422,14020088513050473570349),(432,106115221364871),(433,140204444229672),(434,37480611392548597437677612),(435,29319919527918515348176916),(436,1157562006384918624),(438,131951395651636),(445,9298023808194401632309),(446,140752589553869),(447,16980090932),(449,103366442385460),(455,106390084249001693230407705),(457,140750441799833),(464,113262248329360),(465,3925312291963820732886496538083328540830539796),(470,9408839364679943987252),(478,140204713124013),(488,9408924951216752164904),(489,3911115110478942609412),(490,1387177408666705940),(494,1139547611097235644),(495,16711360552),(497,1117022464390086820),(499,12986944728738264948768),(502,77078319276470423518896193),(506,4132561606655657492524),(507,17114013736),(508,5152261935697389953410177455005721),(511,567650473512517738383430365653110370746372),(514,13577312601638340780073),(523,33853944744784538091667500),(524,1139528367697231896),(525,1035945575865442438),(526,314474552489441271389002047513),(527,8782540869556344792471200375939080),(529,1062190941012775680964485652501),(532,9408920467960975835296),(536,15053020595190753755202),(537,1085476375001964584),(538,876608),(539,12349243444),(540,2039961),(541,1035923583015182377),(543,4612122919274396745760),(544,936856487384727687),(550,8458074323586069912256351123652652),(551,4132561616001506328620),(555,8194885799888424430850827299790865),(558,136905372737576),(565,130568674459805665699946528),(566,1540278906820091926),(567,1153061709319626945),(568,136896043286552),(571,1745049),(574,129359748680723983330164806),(575,114852565035850290759737397),(576,1531277205459083284),(577,4237311749177297981555786200275051154778791982),(578,113812205469850),(590,631422266302700430289236639878),(593,12013584516),(594,8458027275215042306548525858988052),(598,16845881510),(599,123709957972113),(604,1711436584052023349),(609,15100747816),(611,1540282755445891091),(616,9799016488),(617,15385147560759206092853),(618,2039848),(621,38387896273750158727315488),(622,81373592330292),(627,1153061706165485758),(631,74960521898905382180102225),(632,140200081653800),(633,420610109544294033325885302574594197520437),(635,623994323171112632275012427829),(638,936843839980765224),(640,9372081033455855206592),(644,101165002293288),(646,140200685805715),(647,31133049957863237821300743),(648,257509664014224383753630941189),(649,7674566190327542120583),(651,8892312542607792283784),(652,17114013748),(653,8032775075259019681438149892390972),(655,113812608000135),(657,4612194978516762591264),(669,122060220186756),(676,631421964071222995437049028649),(698,311992929976338370547801489474),(699,311992929939422362203222278210),(706,96725429056282854917668884),(733,1085491220154163353),(746,1022576860456655824562393112658),(748,732894054785826105828500078600),(754,19647258394216945212899348),(756,131956496638158),(761,114860939934234693262360653),(767,999903582089322631),(769,106113610752148),(770,529902414494705247877689942041),(774,1639371844329504812),(798,34155733486817281222803473),(799,140750441906329),(804,38388006945207401125904416),(814,262474421489161483201370275844),(821,8892267488468502978696),(826,4564091869069114695291177919750169),(833,77380661420846272885686447),(834,1153054009650970799),(842,1927607717301207090),(875,32040297760945562395926534),(876,14362550358),(877,18135842874288826065534996),(878,232759023736076107084845989908),(886,67627414970435),(888,8762315419703491873508791253598240),(894,16980287621),(895,1581108),(898,136354543165644),(906,1393940871747516479141375800033539079272562696),(918,3468379716618840866835),(920,16712081601),(928,140752589545625),(930,309519165997544756919495245870),(931,12618144956902162473030),(932,14429610036),(935,1823994134176776196),(938,314474553079777631738687881296),(939,15385147558008749203476),(940,12349284500),(942,2040001),(943,3547445),(944,1751958533056086060),(964,13023964316573926596628),(966,3514649),(967,3547417),(968,12349448244),(971,3318043),(973,3350817),(975,3252517),(981,12987016787981905879119),(984,3547433),(985,14352044320389790793794),(987,101167016222772),(988,14794766178158820032578),(998,4612100396326377136148),(1002,12987070831176427241489),(1008,136902083084312),(1015,3547457),(1019,1892404),(1023,3318097),(1031,945894393560867997995703713862),(1036,1540300898059345987),(1041,28413151353713248545480726),(1044,124826276857169123925016614),(1047,1148555357826039968),(1050,136349710696585),(1051,139104865665236),(1056,29319919505397767626555414),(1062,16711950529),(1072,140203706245310),(1073,15503655084),(1074,131955690741894),(1075,11806353092076122742801),(1079,3481969),(1083,37783101318059662709923844),(1084,1085494518890045575),(1086,16175087821),(1087,51177427936563469212387987541813526534),(1088,136354073264332),(1091,1085491219684507781),(1104,11745304628),(1119,548888),(1124,16107044928),(1138,279807698175895012607363776544),(1147,14093884491596093415511),(1150,2398355975300804935697),(1152,4612194975767178092576),(1154,14021056788617746849869),(1155,136348636086288),(1157,15089733919008555704326),(1159,15385147559110341468186),(1162,12618509802898274836562),(1169,15503335559),(1181,104465953792135),(1182,279807093712985176152765308945),(1184,11363685274753373151252),(1186,8264825944947502260245),(1192,10268876852),(1194,29319845686869884097708052),(1206,123708951216273),(1208,15384967400829514850324),(1212,4612100396326712680468),(1215,38388006967742993730805780),(1217,136349240836228),(1219,122058542588046),(1221,123314603042287727034376258),(1254,11806353092076257017881),(1256,112713230590088),(1265,12618036870511105556559),(1269,15167692852),(1273,25692699239116721896062996),(1274,28412966809682178847457288),(1277,3383639),(1278,3416445),(1280,38388006945224996063715360),(1282,131401304367238),(1283,188022797295683),(1289,132506319167540),(1294,3383679),(1295,16711688370),(1296,15101255887),(1299,1148557009912430812),(1302,1062970472298815633),(1303,106115221364872),(1304,131956228137166),(1305,314474553079809160784370073648),(1307,136350247157824),(1308,14765695109),(1309,1148557009912299708),(1312,123705259704344),(1313,29319919527919614859411478),(1316,1139537163924963430),(1322,3416405),(1323,9445818456959444811921),(1327,3514721),(1328,29319919527907518755242016),(1333,3449173),(1336,3449113),(1337,140204511707358),(1345,119687567288493311217205314),(1349,13960249479),(1350,1153054010859290784),(1351,3468379728164182761491),(1352,500954135271504611083693451522241779335200),(1354,4685981960310971154480),(1365,140202833617038),(1367,12618036868861837647879),(1368,123709958094993),(1375,3416373),(1390,3514709),(1395,3383655),(1396,11806425149670160670752),(1407,314474553079777614144353992736),(1408,15237582613719651172374),(1410,31133308234798268361678855),(1412,314474553079800153585719427120),(1417,1711489362825265212),(1418,1135039062661013700),(1420,9482747966750613733440),(1422,38388006873149807692054560),(1424,140204712886465),(1429,279807698323495988993156718633),(1430,14094074003),(1431,1745043),(1434,3449175),(1435,1724930340168548422),(1436,6896281736338326593711902633959430),(1438,1711498158918287452),(1441,1135039062660972740),(1444,3449129),(1447,77078245453459833969164448),(1448,37783433305411993916112928),(1457,38387896215219308503482400),(1460,14942245541958624911366),(1461,139654687866904),(1465,314474552489432276285918773270),(1467,3514711),(1468,1711437685778513980),(1470,13023815693936053395461),(1476,29319919527907518889558048),(1477,37783433354950489835978772),(1483,1445724208050831420),(1484,37783433354935644281241632),(1485,14020088513050473668653),(1486,10805075984),(1488,140753663271088),(1491,3121493),(1494,1787965337157812228),(1499,17114652847),(1503,140202632241312),(1505,4612100396326712680473),(1514,63474551769304308966083993069517905969),(1518,1783483730447679532),(1522,15385147558010427047996),(1530,1135044007711178816),(1534,8707709976289488437393),(1539,314474553079777614144354091049),(1541,14130701413602044952646),(1542,122058542678163),(1543,11806208974137992618001),(1547,3481897),(1556,131951194325124),(1560,314470321470415540720478142508),(1565,101165808427141),(1570,14647097636781151133702),(1584,38387453479834795660148768),(1587,124828379849048869466595422),(1588,111225861386506744732450857),(1589,122058140147872),(1593,8855121781692070961176),(1594,1071978770998018193),(1604,9187564039927376380049),(1609,38388006895683750760792096),(1610,4685909893919564873760),(1617,136354408882380),(1619,936845490254913669),(1621,9408924951217557602464),(1624,12987016787981436035104),(1627,12987016787981905371153),(1632,1117007068609527953),(1637,1711436584052072507),(1638,10330559509787811454981),(1648,115465402853049207104331808),(1661,1139515171947372722),(1662,14905446628855839596585),(1664,1711471770773463132),(1667,19647332235236435579551764),(1673,130881605440615332731854868),(1677,136355616866513),(1679,38388006895682650913603616),(1687,1013431976244936864),(1689,89464680084040121072164881),(1697,7600927857560291246223),(1699,13758505093),(1700,1715907196182986784),(1701,13960265861),(1708,1720444885033402462),(1713,17114800369),(1718,999919526551486606),(1720,140752589545632),(1722,1035950524204638342),(1728,140204444229816),(1736,279807698175895011507852148768),(1739,15101239429),(1763,9187491980684071280800),(1772,140203236540623),(1773,15503999111),(1781,1153061708313141438),(1791,17114800353),(1792,16712081633),(1793,139104396001444),(1796,140202430939289),(1799,12987016787982039588881),(1803,15101255815),(1814,1013431976714698905),(1818,16980582625),(1831,15053475467550016503874),(1833,101165808427143),(1835,17114218662),(1836,140200685912217),(1839,117110941876377),(1845,96718677692073663508422681),(1846,936857587298738309),(1850,14020088513049064382509),(1856,38388006954232195318456352),(1857,15385147560759206117436),(1862,131957436235919),(1877,14093884498193632993367),(1886,2576128491667288936085707345477676),(1891,9482747966750479745108),(1894,136349710721158),(1901,19948751844240868136501252),(1915,14093884498193834369086),(1924,4612122914324849532953),(1930,314473646385412919117069566022),(1933,314474553079777614144354091056),(1935,14093884496543895789647),(1942,15089828501747556081668),(1945,14093884498193834369118),(1952,14905541226988472623148),(1957,13208422760010325221414),(1963,13577312602189103489072),(1966,115465033918169381509677135),(1974,342311506039324676),(1978,1711473419906539573),(1985,140200686010521),(1990,11363487112520941248532),(1995,119688268305299409180672066),(1999,111225344855152482161532969),(2000,1639371844329504829),(2007,140754602934456),(2008,10330613552982870097937),(2009,1153061709319626942),(2010,15680241429891399876656),(2039,382835106928304134),(2040,382845004546236437),(2063,136354543149262),(2065,140204377366732),(2071,309514329408786528776199782420),(2079,16174915748),(2080,1540340480276619346),(2081,1035945575193837702),(2084,123707407409299),(2092,2535563671855448907461402672087084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613086 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a426f80c5102d 0xd5c1af80371332 0x272c04f84c50176 0xbc00089a911b6) (w 0x25204fc9df0062 0x26a44448a6b006e 0x2c40c140378002 0x101404ac1010412)) (q (w 0x9a43cc80b50be2 0x1d143dc843104ce 0x21bc7ae8ef71e66 0x1e3c3d889fb143a) (w 0x28dc4108817103a 0x3a406a84bf09be 0x1b34304800f1332 0x272c4c080370972))) (q (q (w 0x259435886c911b6 0x26a40178031013e 0x2c64eb89df0002 0x225452a800f019d) (w 0x27c05884c511ee 0xbc00089a911b6 0x275c4ef80310d92 0xd6c01b8b78813f)) (q (w 0x277c0178031013e 0x1e4007402f91b6 0x3e00089a91382 0x220409e8d471305) (w 0x34c2b1812102e2 0x295441f8cb71172 0x44d489c10506 0x22041f58914806f)))) (q (q (q (w 0xdc1b3848b0242 0x22e406981931246 0x29544fd883f196e 0x3a425f8283102e) (w 0x236c007899904a6 0x26a44e0807913ae 0x259401783990002 0x2643108462801f)) (q (w 0x1b401f8256806f 0x170c5db83eb052a 0x26dc39080f1002e 0xbc4e08399001e) (w 0x35b4093400f92ca 0x16246f581971d1a 0x26dc1cf81a30e42 0x2405389990a6a))) (q (q (w 0x3c2e889650a56 0x13a004c02f0002 0x32dc45c8193049e 0xe6400785d113ae) (w 0x295441f8965005e 0x2446d80e909be 0x26a40538999097e 0x3a3455540098002)) (q (w 0x26dc39083991bd6 0x259400785d10012 0x3c241a54009805e 0x3e46d80090062) (w 0x7c200bc2cb0245 0x1b6c68385e505a6 0x1b61d58170807f 0x494013846d07a5))))) (q (q (q (q (w 0x3642708787104a 0x14e425f80e90652 0x27e0618bc30a62 0x272c01f817b04f1) (w 0xd6c07486eb13ae 0x30c5e185890a56 0xfe4db80011352 0x840578f2d1c9d)) (q (w 0x7d41088c291982 0x12b4184827b00ae 0x272c4c08b4f0d36 0xeac0ba806d027a) (w 0x22041f98036814f 0x376c6ec80611852 0x49c05385c3176e 0x1b45df813d0282))) (q (q (w 0xbc2c4818b007e 0x14c429c800f136e 0x2446d8bc30a56 0x26a401589990186) (w 0x2241e540098002 0x12141d0400f8312 0xe5c1638097027e 0x22c4cc402f8312)) (q (w 0xfe0458008806f 0xf441e58d0113bd 0xa0c56e888d0312 0xfc4cc80c30a6a) (w 0x44d482c30632 0x25941cb800911b6 0x142c2f98c3080db 0x277c2cc86b11d56)))) (q (q (q (w 0x158c05280891956 0x4f4242817102da 0x12dc16381931982 0x3ec404183d51172) (w 0x1d7c50e883f111a 0x205c52a8add0f1e 0x3a406182831042 0x2704036803f1332)) (q (w 0x25941cb80091302 0x44d488db0b36 0x112406286d680db 0x1341ab835f08ce) (w 0x6ac1b38b8b102e 0x12fc14182e71046 0xfc4cc825301d2 0x4344ef86b10ad6))) (q (q (w 0x1b42e8807913ba 0x236c00089a91396 0x220201fc9650012 0x1cd40ea8ba10d0a) (w 0x1cd425981e3005e 0xfc4db8009072e 0x5fc00b402f92ca 0x1fb42c2844e802f)) (q (w 0x1e3455f875701b2 0xfe1ad81290f0e 0x20da026c57d01ed 0x4dc4ef406d8116) (w 0x277441b855d0066 0x1e1a019c5631352 0x1e60748129094a 0x27ca041c35b0455)))))) (q (q (q (q (q (w 0x48c7968025004e 0x3a41ad80790106 0x2f0c29c8431097e 0x34bc33a8998804b) (w 0x26dc25985630316 0x26a400480330ad6 0x9e01788db0002 0x2a0c29b87890fa9)) (q (w 0xda03cc065175a 0xcc46d80839e12 0xce01780010012 0x277c004856300b5) (w 0x9e01989b7004e 0x24000806d13b9 0xcc041802e8067 0x2502036c00911b6))) (q (q (w 0xa643f38649157e 0x2eb43a78bdd08ae 0x132032c35b00ca 0x22e4259820d09fa) (w 0x2f7411e8862809b 0xc3405f8bad03ea 0x19ac02681f700ce 0xfc02f80651172)) (q (w 0x260436e872d0222 0x12cc1d786591396 0x62c00089a90012 0xe241c2806d136e) (w 0xd6c46d8255070e 0x277c01780270066 0xfe483804c804f 0x1366cb8b2f0369)))) (q (q (q (w 0x2f0c29584b30b69 0x62c05f804d1332 0x22e41d7803f03ee 0x26dc004802702f6) (w 0xcc01788db00da 0x1c143098a2c80cb 0x26645e1852b00ca 0x62c25980bf009a)) (q (w 0x5ec01f81f71172 0x26dc01988db004e 0xbc1d7800900da 0x242c4805a804f) (w 0x9e013806d136e 0x236c01380e9006d 0xe4c04440098012 0x2dcc4ef40278c7e))) (q (q (w 0xc6c004402f8a6a 0xc342ff8ecc8067 0xde0048563025a 0xfe1b3805709dd) (w 0x4b418680dd1d9a 0xbc1cf8033006e 0x275c1a584bf0a6a 0x240c780011352)) (q (w 0x13672f8998806f 0x2400089a9005e 0xcc004850d00b7 0xdc03f80731852) (w 0xde01889650012 0x16c032c71f02d5 0x3cc4c1405b8066 0x63c517836100fe))))) (q (q (q (q (w 0xc402d803680db 0x1eac28d403792ca 0x3a0c56e883f111a 0x259202dc535040a) (w 0x2cdc37940338066 0x13629a804c80ff 0x1d1a041c06d0011 0x20c4cc84811fe2)) (q (w 0x220c44489fb14d6 0xc4358804d0da2 0x2400089a913be 0x20e019803712ca) (w 0x25944ee806d106d 0x20bc0d28d4280db 0xe642b1818f02ea 0x2260048f830d36))) (q (q (w 0x10c0398fef007d 0x275c0c78c3b1852 0x266425f8009009a 0x22400089a90056) (w 0x4036850d1cb2 0xcc01b89650012 0xcc04180650106 0x88404b403392ca)) (q (w 0xe5c18683cb058e 0x104450240378336 0x376405785eb0bda 0x1cdc013403f8b86) (w 0x1b2400489650b36 0x14340ac40278062 0xe7c004818f0636 0xda013c965004e)))) (q (q (q (w 0xcc01383510636 0x4ba013c00912ca 0x266459780ff106a 0x3fc44bc4031830a) (w 0x6dc1ad8535005e 0x44d480310186 0xbe01389df0012 0xce098867710c1)) (q (w 0x20fc13282930899 0x14d41f38b8914c2 0x2f9201bc0c306b6 0x3ac1ad89fd0396) (w 0x2202021c53512f2 0x179c41a88b913a2 0x7d459688670c8e 0x17fc13e80dd0fce))) (q (q (w 0x1abc2568979005a 0x1c2c384831f0d32 0x1cfc1ad81311f5e 0x266441b80c30a6a) (w 0x15942b483ab0056 0x166c00481170ac6 0x44d48027075e 0xfac060404d805e)) (q (w 0x63404984ab0372 0xb7406e88b9010a 0xeac1fb818512f2 0x2664061853506b6) (w 0x244eb804d0056 0x26a4013802f075e 0xfdc004404d8002 0x1a340214065805e))))))) (q (q (q (q (q (q (w 0x22e443387e7005a 0x158c2b285690026 0x14d402686590012 0x2664061806506b6) (w 0x44d480270056 0x4102009c02f0756 0x11642698425104a 0x145c04982bf0686)) (q (w 0x60445c8085031a 0x382468d8013006e 0xebc00483ab030a 0x20dc0268659005e) (w 0x14d44bc80dd097e 0xac4cc80c300ca 0x4e00089a9004e 0x2400984c3136d))) (q (q (w 0x53c055816e804f 0x181c06c402b9d9a 0xe5c0778158805b 0x1c12017c31b0c06) (w 0x17a42db85bd094e 0xbc02587390e82 0x44d4819d0062 0xbe00989b70012)) (q (w 0xed441a83851819 0xac44787ef025e 0x407c14e835b16f2 0x16ec71689650a56) (w 0x27740ce84b3004e 0x2400989b7068a 0x3b3443c80bc8057 0x22e40158705004e)))) (q (q (q (w 0xbc00989b713be 0xe841bd40318012 0x4f40ad815d0132 0x1cd4018812f106a) (w 0x1c142c3855506fa 0x12cc45c89df0056 0x4c4db8345033a 0x3b32015c009005e)) (q (w 0x454097901f00e2 0xac0d38085096a 0xbc0048013136e 0x5d401f85488057) (w 0xac01385890756 0x2400989b7033a 0x16242578076804f 0x2400989b70056))) (q (q (w 0x26dc004826b004e 0xbaa004c02b0026 0x5543c240138382 0xcc44af40278246) (w 0xcc446f402b91aa 0x11dc46e402f92d2 0xfe23b88d88063 0x10e466833112ad)) (q (w 0x8c2026cb190d4d 0x6443a780670382 0x9c396811100b2 0xa82013c56b0be2) (w 0x1fa43f68a7114be 0x1b64467405995d2 0x1b62b8874480cb 0x2b9c50e8ebd101d))))) (q (q (q (q (w 0x2e643f2860b0c12 0xe1c358829f15d2 0x4d2038cc070712 0x21344ac40738e66) (w 0x7e203bc0090002 0xec4d540838022 0x21626a80088077 0x2262ae86fd0239)) (q (w 0x2140448bf50d55 0x383c15c40938012 0xc746338151107a 0x29242f887270ad6) (w 0x11bc02940978022 0x1c9c04b825d1642 0x266c4c789570086 0xec06180850126))) (q (q (w 0x24e46480010012 0x2c5204bc49f0029 0xfbc21584eb0d3a 0x25542458a8a8133) (w 0xfbc04e80dd10ca 0x31a2052c52b0ab6 0xe241c38ae90256 0x31843f288690922)) (q (w 0x18a42b5815511ca 0x29e2f8817f053e 0x107c4c5889d11ed 0x444013811b1216) (w 0x15ac0bf862911ca 0x11f2013c29f0be2 0x9c1eb881916ee 0x17c414f856b152a)))) (q (q (q (w 0x2ae0448084804f 0x93a057ca390239 0x4058c3ab030e 0x2ba05ac0090022) (w 0x272052c17f014a 0x14ac2ad863d01ba 0x278405a88bb015e 0x2ac4e180a5004e)) (q (w 0x4004803b0022 0x6ea052c093010a 0x21405280090112 0x2940558030814b) (w 0x1fac3138fb48063 0xe043038ae9018e 0xa7c51d8a2706a2 0xef40d740a58e1e))) (q (q (w 0x97438780a500a6 0x2142f8817f014e 0x266c0088a49131e 0xec06180310126) (w 0x14a053c0010012 0x2941d5870f1f66 0x17c4053802704ba 0x2924049817f010a)) (q (w 0xc44c7899b0022 0x4004803b0186 0x9c21c8418804f 0xec06180311336) (w 0x2762013c0010012 0x21406189970112 0x4004803b004e 0x9c71a81a0804f)))))) (q (q (q (q (q (w 0xad414640278012 0xe5c0c48c6b001e 0xc601084f0801f 0x109c821840b1461) (w 0xfbc59784d10132 0x89411640538022 0x2abc26382650536 0x1d7c4fd8e6b0776)) (q (w 0x5fc424883d0fde 0x4029408986b6 0x14e01386c90012 0x22049c71b0165) (w 0x5fc0a640998eba 0x14ac2ad809d01ba 0x404c8959015e 0x42a04cc0270d92))) (q (q (w 0x148c3f4843114e2 0x2961ad817f15d2 0x21fc1fe811909fd 0x14bc2d184050512) (w 0x1b442638aaf0542 0x21bc52f834d0d9e 0x1e3c3af89fd166a 0x225444b88991136)) (q (w 0x29e3588f33113a 0x15ac05281610d49 0x26f44bb85650ad2 0x14ac05740a58022) (w 0xd6c0bf829f14c2 0x229a052c0a502c6 0x374432863d0a3e 0x14ac518855b013a)))) (q (q (q (w 0x1b243ae83ef015e 0x2ae004802700a6 0x176c05786ed1625 0xa841eb83db140e) (w 0x27f45388a5f1eea 0x1fa43f689fb15ce 0x5fc57487e50fce 0x17c405583af06b6)) (q (w 0x9c0048099014a 0x41c280409980a6 0x1b24057855b013a 0x2401380530132) (w 0x2d3a04cc0090eba 0x27434b83ab02ae 0xfbc057855b1686 0x158c2b589db0022))) (q (q (w 0x2400089a70d92 0x36c41f40a5804e 0x14ac2ad85a7013a 0x5fc05286c9015e) (w 0x2644da88c906b6 0x231a04cc02700a6 0x7cc35540938126 0x2ae0048099014b)) (q (w 0x21940a6851f02d1 0x28c42ad809d01ba 0x1b241f780af0a56 0x9c02980ab08ee) (w 0x23da01fc099007e 0x1f941fe8745143a 0x5ec11b80710c92 0xe1c1c485f1053e))))) (q (q (q (q (w 0x14a038c35b180e 0xfe01f8551015e 0x26ba029c605133d 0x158c0074035806a) (w 0x22bc0be8327001f 0x14d43148397009e 0x13c6c089ac809f 0x3a400889a1004e)) (q (w 0x418e803f131a 0x8e4146404f8012 0x2661cb80ad0466 0x18f40d588af06a2) (w 0x3a429a831d009e 0x44cf898d12b2 0x13e01f80270012 0x27611a80f909e1))) (q (q (w 0x20f470780991159 0x15ac0538c6706a2 0x26442f8896b1326 0x444ab831d009a) (w 0xabc15d828c809b 0xf341e5871b117a 0x2660c48397063a 0x2644b480b1114d)) (q (w 0x14d40d5863d06a2 0x21402680d501d2 0x9c00480110002 0x3c52026c04f007e) (w 0x14e482c8ebd07fa 0x3a04cc6b1097e 0x1d425140a7865e 0x13ec7968021143e)))) (q (q (q (w 0x225c1fe8b350862 0x14c40538f331e2a 0x12fc4d889730a72 0x444d786b1065e) (w 0x28740078f328043 0x26bc01084df102e 0x12fc08b89450022 0xda4353400f865e)) (q (w 0x252007c32f001e 0x77421880218f36 0x2f5475e80c50ce2 0x1ec450e8c6710de) (w 0x18241a883570f1e 0x208440b881d0c16 0x23426f8b8b0f9a 0x1ac431481890172))) (q (q (w 0x67a03ac5f1097e 0xda41cc831d0312 0x3c18e80751376 0x26c44c7895b128a) (w 0x13c02689af12e6 0x9c0048011022e 0x100400d400f807e 0x1d5478a88950922)) (q (w 0x2e475580e301d6 0x1ac4314897f0ad6 0x231a026c535097e 0x134017836307be) (w 0xfc021802b08e2 0x9c45f800100ca 0x1ec4035404f8012 0x16c410835705d2)))))))) (q (q (q (q (q (q (q (w 0x182c3048f6d040a 0x311407580e30be2 0x158c049405b917e 0x19cc200805a80d7) (w 0x210c4fd886f09f2 0x1ac1b385a5107a 0x544639889f092a 0x12fc198871b03e6)) (q (w 0xac026802f0a6a 0x4032803f0086 0x11c42f88027117e 0xb0402787e10012) (w 0x3b6a007c009001e 0x15ac03c899d0062 0x9c190896b1326 0x732015c009007e))) (q (q (w 0xac16e88ad056e 0xc8418581e5051a 0x1c54087811100be 0x3c244b58993002e) (w 0xd6c0bf8523007e 0x13c2015c009004e 0x15ac4ce802f80aa 0xd4190802b01ba)) (q (w 0x402980110d92 0x240078f09007e 0x1cec3534031804e 0x120a021c6c90dd6) (w 0x198433386691e96 0x215402383bb051e 0x8c4fa87ed111a 0x16ac796890b091a)))) (q (q (q (w 0xc402180890482 0x148c1d7852f0cba 0x37c072835b02fe 0x264c4b583210056) (w 0x14c00886c9006a 0x3c784803f0002 0x169a011c009004e 0x8c02080310112)) (q (w 0x2400886c9006a 0x264c000805302fe 0x9c0078f0912d6 0x264c4b58059007e) (w 0x14c1ad8f0902fe 0x4013803f001e 0xeac190809c8047 0x112015c9bb0012))) (q (q (w 0x14e425f86b10172 0x344a018cbc30a62 0x21cc435804387d6 0x15d42328f57002a) (w 0x25c441284c6808b 0x14e47cb83d3175a 0xb451640478a62 0x5427c84ab104a)) (q (w 0x114023846507fa 0x144445881870852 0xa7c2f880b70a1e 0xc44dd83ab0056) (w 0x2f0c29585390a62 0x26c44c78945097e 0x14c01a802312e6 0x240088001022e))))) (q (q (q (q (w 0x3c1ad803f0d92 0xc440044023804e 0x44065402b807e 0x3c0d6802a805b) (w 0x11601380230582 0x1b2446f8321005d 0xb402280dd009a 0x1940158009004e)) (q (w 0x8c45f80010582 0x1d62017c00907be 0x23545c5821b01ba 0x2401785f70bfa) (w 0x1940158535097e 0x9c01180010582 0x13ec02e84f8805f 0x8145d384b8808b))) (q (q (w 0x3e7c20288770e8a 0x278c02285650b42 0x1f9c412886b15d2 0x17c445f84bf06b6) (w 0x14d44bc80eb01c6 0x21540028876808f 0xffc741847f0486 0x11c25f835b13fa)) (q (w 0x17c44bc80e301d6 0xac29a802d005e 0x3c01182c100ca 0x1601380090002) (w 0x10e427b400f9192 0x2400289b5001e 0x1601f80270d92 0x3e00280730011)))) (q (q (q (w 0x158c24584b5011d 0x1ccc0088dc70b7a 0x8c6b885e88047 0x1ccc00785f10672) (w 0x444c889570346 0x1401f80270012 0x8e03b8004801f 0x77414580210809)) (q (w 0x10c43c787b110de 0x205c40e80c50e8a 0xd5c1af86091042 0x2343e68b8b09be) (w 0x3a425f86b10172 0x37fc4b440218be2 0x21344a9895f0042 0x3c2cd80270106))) (q (q (w 0x8c0028009010a 0x2672007c009014a 0x7ec11b40219bfe 0x2ac42da88af0916) (w 0x227402188948047 0x158c2be8f33002a 0x18a42f8809b0046 0x22ba011c35b0316)) (q (w 0x17a40a6817b12da 0x3a41c280230a56 0x44d0898d1e36 0x14042829f06b6) (w 0x4401f800f004e 0x35d421040238012 0x15f400a83eb0372 0x22cc015c4b51562)))))) (q (q (q (q (q (w 0x62c29580b70136 0x44c88bc301d2 0x241ad803f0022 0x9c0078085000a) (w 0x543038a2c805f 0x2ac42b1857d1612 0x10e25a818b0136 0x22b4021896d0bd1)) (q (w 0x17c44c9896b00e2 0xd6c14f8f1b070a 0x13602188a8808f 0x13401880431169) (w 0x2f0c074852b016e 0x8c01785f1008e 0x21414f835b007e 0x8e002800f004e))) (q (q (w 0x6cc04d802b1179 0x14ac05b80110316 0x8c0108bc301d2 0x2141ad803f0002) (w 0x14004800f004e 0x70432e8c0a8043 0x1a4416a8ebd019a 0x13cc1768f8d05e2)) (q (w 0xe2431485f10d62 0xd6c14f8f1b070e 0x8c75e890e8047 0x176c09c8609109e) (w 0x3d0420087971656 0x3e3434882d510fe 0xe2431485f105da 0x13cc14f8f1b070e)))) (q (q (q (w 0x27f4103402386b6 0x26407681bf1736 0x12fc35888bf0172 0x3c6c1c383890be2) (w 0x3ac071835b053e 0x23dc0368c68805f 0x222c50e886f1e66 0xbc01140319106)) (q (w 0xe1c0188b791eea 0xc440168f1b0712 0x22fc14f835b075e 0x67419c8b6a8047) (w 0x8403280231482 0x24000800f010a 0x3e002803f004e 0x2dc45b809b0055))) (q (q (w 0x1f34295818b010a 0x23241ad80e90022 0x3c000803f132e 0x860048027000a) (w 0x394c61d90490369 0x8446c819d0646 0x160028009001e 0x14000873112b1)) (q (w 0x22c002400f8012 0x8e000898d0043 0x77c2be80d70029 0x3804029402794ae) (w 0xec01184d7001e 0x3e00280090002 0x8a2011c08b1339 0x1fbc44d83bb1e3e))))) (q (q (q (q (w 0x210427f882d16ee 0x5c07280df0cba 0x347c29b843f0d62 0x15ac20e838706b6) (w 0x1d3c028811e802f 0x44429b8f2d0862 0x347c21f8013021e 0x15ac0bf835b002e)) (q (w 0xd7c3b08810802f 0x6ac224849906ae 0xd9c0be86350c66 0x14d41fc86b11716) (w 0x30c25f80e904da 0x10d44ae895312ae 0x8437580110002 0x19643ae800f0ad6))) (q (q (w 0x72015c009000a 0x33f411e8a610a56 0x25ac00b899b1e82 0x2400889911326) (w 0x19640bf80370042 0x3c042856b000a 0x1f200ec02b070e 0x2afc52f868d0d6e)) (q (w 0x1fb402880631602 0x47c00e87e50fce 0x25ac4c980130e9e 0xdc4c88b05151e) (w 0x2400880050cb2 0x15ac015817f0042 0x762009c00f010a 0xf7417183f3000e)))) (q (q (q (w 0x3b1c375801306a2 0x264c4b580171336 0xdc01080111322 0x15ac002865902fe) (w 0x24007802b010a 0x143ae800c800f 0x9a006c0070012 0x4401a88b30e5e)) (q (w 0x8437580050012 0x1f3429580b70096 0x30c074800d06b6 0x2400580048027) (w 0x3222005c0070042 0x4c00540178316 0x1fa009c085001e 0x762b8863307fa))) (q (q (w 0x1d7c11e888f0401 0xd6c0e082f101ee 0x27c0df860c804f 0x12fc1e98f2d13e6) (w 0x14e43d9885b0862 0x3a41ad87cd0a62 0x17646ac402b8186 0x28742ea8c1709f2)) (q (w 0x158c3e487cf13f6 0x19c0e0802705e2 0x2dc32c88b10056 0x7429c87b310b6) (w 0x1f3429884bf0d62 0x9e06180e906b6 0x5e4013872f1519 0x1c0028009004a))))))) (q (q (q (q (q (q (w 0xd6c3e685310a56 0x4c00e808501d2 0x12fc06186b1001a 0x22d2009c00f0016) (w 0x322200bc9b1002e 0x4c4b988a9173a 0x2dc3e6852b002e 0x1c04280050012)) (q (w 0x2c061835b01d2 0x25a2003c00d001e 0x24002875d1ac6 0x39b40ec400b800e) (w 0x40fc1f582bf0836 0x4c400a8ba10372 0x4400083ab0206 0x12dc0048717010a))) (q (q (w 0x1c011400d800a 0x1a0c10f4013800a 0x21f4309824d0d2e 0x2140068ba1207e) (w 0x54254800b075e 0x1c5c09883ab0206 0x4c006c0050012 0x1470089ba8027)) (q (w 0x30c78480070012 0x34009800b001e 0x840048311000f 0x29ac1f282048017) (w 0xfec0b488890866 0x14d40db826d16f2 0xd6c46a88bf0582 0x24002875d118e)))) (q (q (q (w 0x1c032800b0186 0x24002845d0002 0x346b188de801b 0x360048007000a) (w 0x209407180eb0089 0x14d42b584d312f2 0x237c00888d3097e 0x4032800b0186)) (q (w 0x1c004875d118e 0x147008008801f 0x5415f8ba08027 0x4c42b1864102ce) (w 0x227c02284b70142 0x1c5c07180eb10ce 0x3c4bc87e7104a 0x4c160853509a6))) (q (q (w 0x4446984bf001a 0x143ae88c706b6 0x19400580c30012 0x22000c001000e) (w 0x25a000c0010872 0x1bc05140058956 0x1e0028ca7036a 0x105a004c44307e9)) (q (w 0x59449d400b8892 0x7ac1998219043a 0x7bc187400d8002 0x2a42007c00105b2) (w 0x2a008c00106fe 0x33842d385ad0ace 0x27f459e81c48017 0xf8a009c00114aa))))) (q (q (q (q (w 0x184470180178d3a 0x2e00586cc803b 0x863668fa10da1 0x284c0af81d109cd) (w 0x2ff2011c00110fa 0xcf434a40258c2a 0x108c1ae85d70712 0x6dc6498e8101c2)) (q (w 0x1ac42b582fd1a3e 0x9e00084bf02fe 0x6d2015c00109b9 0x342016c06f00f6) (w 0x2442058c7504ee 0xb40dc8513002a 0x560008187075a 0x541b6802b0369))) (q (q (w 0x40c383ad000e 0xee4665822c800f 0x20fc31687ef13fa 0xa7c1c78d911092) (w 0x5fc29a89010be2 0x3743c783a2802b 0x1c07e81731042 0x19641f385630aca)) (q (w 0x12fc246848b0a6a 0x43a4402d8002 0x5cc0028006805f 0x40bc52180dd0ac6) (w 0x1600084bf0a6a 0xb62003c00105fd 0x40e340358002 0xee00081d2806f)))) (q (q (q (w 0xbd201fc00103ad 0x41c140438002 0x11e0008436808b 0x1462025c001010d) (w 0x437f404d8002 0x1460008364809f 0x1eda029c0010f21 0x406840558002)) (q (w 0x16e00089ea80b3 0x3d202ec0010fed 0x418a405f8002 0x196000831680c7) (w 0x412033c00112a1 0x40e7406b8002 0x1be000832a80db 0xcca00fc001003d))) (q (q (w 0x445040718002 0x1d6000821680e7 0x2a203bc0010a11 0x400c40798002) (w 0x27f468080128003 0x185400b40138d62 0x5e0cc80230076 0x217c21885310041)) (q (w 0x8603781b48033 0x22745b4878f059d 0x1d1475e88f7160a 0x3d0482c86cd0c12) (w 0xe241c380311736 0x2e414f817b15fe 0x28ca011c4bf0d62 0x1b343048ebd092e)))))) (q (q (q (q (q (w 0x15402f81b480df 0x340388077006a 0xa32006c07500da 0x1cc04080450076) (w 0x1560ca8002808b 0xd2c032c0650d55 0x85467d806080db 0x18601a802f036a)) (q (w 0xfc06483090086 0x277401a801d0076 0x221c29d401d93ae 0x1c651085831c2e) (w 0x3f2022c0630089 0x21bc52f80110b3a 0x1abc345856d14aa 0x32543f387eb0fda))) (q (q (w 0x7c4e684db18c2 0xa7c03684f503fa 0x1744e086290be2 0x26dc02288db001a) (w 0x1ac01588b88023 0x9241228061127a 0x13d40fe8051047a 0x1744e085f113ba)) (q (w 0xf4c59c4051801a 0x3334658859d0092 0x11ac2f085670412 0x2d245388a5f0de2) (w 0x1fbc573882914aa 0x1f943f387e90fda 0x126314800d0be2 0x26dc022805111b5)))) (q (q (q (w 0x441c38389070a 0x2ba41a8801d13ba 0xe1418781db0092 0x7f400f80350022) (w 0x11446d806d09ea 0x3414f89b713ba 0xe400e805d1382 0x52c01e401193ba)) (q (w 0x29cc746827d02ee 0xeac72b85950226 0x1964006805d006a 0x444ef86bb003a) (w 0x19c023401193ba 0xe606e8078803b 0x9200ec0630039 0xa7445c80f70076))) (q (q (w 0x30c2012c00d050a 0x27f452f838f120a 0x136c3f387ed14aa 0xd741aa80250772) (w 0x325458e856306a2 0x1ac44c0801f16c6 0x4429a801d11b6 0x26dc02e89c100da)) (q (w 0xf60c38002804b 0xec445c8b510ac6 0x34358801f053a 0x275c0128385061e) (w 0x1b40088535006a 0x2a022c9b700ba 0x1ebc4fe8a1d14be 0x2e35887a90f4e))))) (q (q (q (q (w 0x11e1ae8d491ce9 0x126006805d00a9 0xdc00987871999 0x4e006801f037a) (w 0x80c034803d1171 0x2f74005879f0026 0x260427a81fd003e 0x114006801d11b6)) (q (w 0xc3c0ed83870712 0x1b400889b70a6a 0x275c012838500ba 0x24500400b806a) (w 0x11c00585631946 0x11429a8389070e 0x1b400f89b7004a 0x1c44eb80110d62))) (q (q (w 0x159c014400993ae 0x3a046c880470ada 0x1ac44c089b70a6a 0x34cc0d487a68017) (w 0x2c2c180491172 0xe241c3830f03b6 0x18a42f88aff070a 0x7446d8009053e)) (q (w 0x7c00680350d62 0x4403684f503fa 0xa004c05d1382 0x61c1d58e570b2a) (w 0x17401a829d1172 0xe00489df001a 0x54c13083050031 0x1e42bb80590a2a)))) (q (q (q (w 0x11a448281b101ba 0x29c452f838f0b4e 0x1fa43f68a5513fa 0x236c00189cd0fce) (w 0x7f400f8035003a 0x244ef898109ea 0x1b400889b70a6a 0x15c4c380788007)) (q (w 0x17401a81f500b2 0x524003400b801a 0x6d44c38177007e 0xbc005821504f6) (w 0x165401a8e5705b6 0xe1472b8595007a 0x3402e80350006 0xe2001c00913be))) (q (q (w 0x1c7400b4013806a 0x244ef89d70006 0x277c36483ec8007 0xc00886590012) (w 0x12469988b8802f 0x2d241d58e5703b6 0xa7c01a82750fd2 0x270400185f10022)) (q (w 0x236c2c0800d00ba 0x244ef80170002 0xfc03580068003 0x41c282f68007) (w 0x244ef80170b02 0x194006805d006a 0x194003c9a90003 0x4600e88da8013))))))))) (q (q (q (q (w 0x272c4db8535004d 0x30c008805d1382 0x79a00bc0090696 0x110401040198316) (w 0x62c01a83eb0aaa 0xe01a8002803b 0x17c45c82bf1981 0x324009807911fa)) (q (w 0x4e0068035070a 0x40fc13d870502e9 0x303a010c0430096 0x22e41a88607172e) (w 0x1ac01580030b9e 0x1c12012c03f07e6 0x9e00c823510fa 0x640ba822f0875))) (q (q (w 0x174001801d0e0a 0xd4187818b001a 0x62c01a830f0042 0x9400640038966) (w 0xc02980268033 0x275c25980130032 0x30c00886b1002e 0x346a001c0090696)) (q (w 0x5da004c3ab0066 0x1a0409e86132046 0x3c138827b036a 0xeac01a830f0c86) (w 0xec81f90228027 0xd418780590016 0x12746a540178756 0x5c007801300b6)))) (q (q (q (w 0x275c00483ab00ba 0x19400189df0002 0x30c29a80408003 0x2e404c806e8007) (w 0x3d043ff80110046 0xe241c380311736 0x18a4358800315fe 0x30c25f829f003e)) (q (w 0x27042f889cb1302 0x402e80070696 0x2df400d4003801a 0xb4088810f107e) (w 0x125424888b9000a 0x7c00a8535091a 0x27044c080c30cb2 0x13446d89cb00ba))) (q (w 0x34000800313be 0x2a000c0070696 0xd4187817504f6 0x26dc2c4818b0756) (w 0x19400189df0002 0x402789648003 0xca 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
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
  intro h15 h27 h28 h44 h58 h59 h64 h75 h78 h79 h91 h100 h108 h114 h116 h122 h123 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613086 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1002,Z1785,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u100 Z183 100),Z3868,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1170 85),(R u101 Z1997 101),(R Z2908 u116 116)⟩,⟨⟨Z499,Z4003,Z499,Z499⟩,(R Z1340 u122 122),(R (R Z2217 u108 108) u123 123),Z3246⟩,⟨⟨Z797,(R Z4097 u60 60),Z797,Z797⟩,(R u78 Z1546 78),Z2414,Z3428⟩⟩,⟨⟨⟨Z35,Z3715,Z35,Z35⟩,(R Z1041 u116 116),(R (R (R u100 Z1865 100) u108 108) u116 116),(R u114 Z2798 114)⟩,⟨⟨(R u79 Z331 79),Z3899,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1201,Z2045,(R u121 Z2944 121)⟩,⟨⟨(R Z587 u44 44),Z4020,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u91 Z1429 91),(R u101 Z2313 101),Z3300⟩,⟨⟨(R u78 Z818 78),Z4126,(R u78 Z818 78),(R u78 Z818 78)⟩,(R u91 (R u79 Z1591 79) 91),Z2444,Z3495⟩⟩,⟨⟨⟨Z87,Z3760,Z87,Z87⟩,(R u21 Z1078 21),(R u101 (R Z1904 u69 69) 101),Z2840⟩,⟨⟨Z401,Z3921,Z401,Z401⟩,Z1225,(R u57 Z2070 57),(R u121 Z3143 121)⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4040,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,(R u85 Z1475 85),Z2356,Z3317⟩,⟨⟨Z897,(R Z4151 u60 60),Z897,Z897⟩,Z1641,(R Z2511 u50 50),Z3545⟩⟩,⟨⟨⟨Z146,Z3818,Z146,Z146⟩,Z1129,(R u101 Z1941 101),Z2869⟩,⟨⟨Z463,Z3981,Z463,Z463⟩,(R u121 (R u91 Z1277 91) 121),(R (R Z2141 u44 44) u58 58),(R Z3205 u122 122)⟩,⟨⟨(R u78 Z722 78),Z4074,(R u78 Z722 78),(R u78 Z722 78)⟩,(R Z1521 u14 14),Z2376,Z3340⟩,⟨⟨(R Z957 u27 27),Z4167,(R Z957 u27 27),(R Z957 u27 27)⟩,(R u101 (R u65 Z1703 65) 101),(R Z2619 u59 59),Z3612⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3666,(R u1 Z11 1),(R u1 Z11 1)⟩,(R Z1014 u28 28),(R u100 Z1797 100),Z2767⟩,⟨⟨(R u100 Z187 100),Z3876,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1188,Z2009,(R u57 Z2923 57)⟩,⟨⟨(R u78 Z504 78),Z4007,(R u78 Z504 78),(R u78 Z504 78)⟩,(R (R u91 (R Z1390 u75 75) 91) u123 123),(R (R Z2222 u75 75) u123 123),(R Z3260 u123 123)⟩,⟨⟨(R u79 (R u78 Z806 78) 79),Z4101,(R u79 (R u78 Z806 78) 79),(R u79 (R u78 Z806 78) 79)⟩,Z1562,(R u79 Z2418 79),Z3434⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3721,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u21 Z1052 21),(R (R (R u100 Z1869 100) u108 108) u116 116),Z2811⟩,⟨⟨(R u79 Z343 79),Z3904,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1213,(R u100 Z2049 100),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4025,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1435,Z2325,Z3304⟩,⟨⟨Z822,(R Z4130 u60 60),Z822,Z822⟩,(R u91 Z1597 91),(R Z2459 u64 64),Z3509⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1085 21),(R u37 Z1908 37),Z2850⟩,⟨⟨Z405,Z3926,Z405,Z405⟩,Z1229,(R u121 Z2093 121),Z3158⟩,⟨⟨(R u78 Z700 78),Z4045,(R u78 Z700 78),(R u78 Z700 78)⟩,(R u85 Z1488 85),(R u78 Z2362 78),Z3321⟩,⟨⟨Z920,Z4155,Z920,Z920⟩,Z1651,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3563⟩⟩,⟨⟨⟨Z158,Z3826,Z158,Z158⟩,(R u21 Z1140 21),(R u37 Z1960 37),Z2878⟩,⟨⟨Z475,Z3987,Z475,Z475⟩,Z1305,Z2152,(R Z3210 u122 122)⟩,⟨⟨(R u79 Z765 79),Z4078,(R u79 Z765 79),(R u79 Z765 79)⟩,Z1530,Z2387,Z3352⟩,⟨Z969,(R u100 Z1749 100),(R (R Z2641 u116 116) u123 123),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1020,(R u100 Z1801 100),(R u114 Z2790 114)⟩,⟨⟨(R u78 Z287 78),Z3880,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1192,Z2025,(R u57 Z2927 57)⟩,⟨⟨Z521,(R Z4011 u60 60),Z521,Z521⟩,(R u91 Z1421 91),(R u37 Z2285 37),Z3292⟩,⟨⟨(R u79 Z810 79),Z4117,(R u79 Z810 79),(R u79 Z810 79)⟩,(R u79 Z1582 79),Z2425,Z3441⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1061 85),(R u37 (R Z1888 u5 5) 37),Z2815⟩,⟨⟨Z371,Z3909,Z371,Z371⟩,Z1217,Z2053,(R u57 Z3106 57)⟩,⟨⟨(R (R Z614 u75 75) u108 108),Z4030,(R (R Z614 u75 75) u108 108),(R (R Z614 u75 75) u108 108)⟩,Z1439,Z2335,Z3308⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4135,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1608,Z2469,Z3515⟩⟩,⟨⟨⟨Z113,Z3787,Z113,Z113⟩,(R u85 Z1106 85),(R u37 Z1914 37),Z2854⟩,⟨⟨(R u1 Z421 1),Z3931,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1235,(R u121 Z2106 121),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u78 Z705 78),Z4049,(R u78 Z705 78),(R u78 Z705 78)⟩,Z1500,(R u78 Z2368 78),Z3326⟩,⟨⟨(R u114 Z925 114),Z4159,(R u114 Z925 114),(R u114 Z925 114)⟩,Z1657,Z2594,Z3569⟩⟩,⟨⟨⟨Z175,Z3830,Z175,Z175⟩,(R u85 Z1156 85),(R u37 Z1972 37),(R Z2884 u64 64)⟩,⟨⟨Z488,Z3991,Z488,Z488⟩,(R (R Z1314 u28 28) u58 58),(R Z2168 u122 122),Z3231⟩,⟨⟨(R u79 (R Z773 u75 75) 79),Z4084,(R u79 (R Z773 u75 75) 79),(R u79 (R Z773 u75 75) 79)⟩,(R u78 Z1538 78),Z2399,Z3390⟩,⟨(R u91 Z980 91),(R u100 Z1753 100),Z2654,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1037 u116 116),Z1811,Z2794⟩,⟨⟨(R u78 Z293 78),Z3884,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1196,(R Z2034 u36 36),(R u121 Z2940 121)⟩,⟨⟨Z566,Z4015,Z566,Z566⟩,(R u91 Z1425 91),(R u101 Z2304 101),Z3296⟩,⟨⟨(R u78 Z814 78),(R Z4121 u60 60),(R u78 Z814 78),(R u78 Z814 78)⟩,(R u91 Z1586 91),Z2429,Z3472⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3752,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1066 85),(R u101 Z1892 101),Z2829⟩,⟨⟨Z378,(R Z3915 u60 60),Z378,Z378⟩,Z1221,Z2057,(R u57 Z3118 57)⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z4035,(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,(R u21 Z1449 21),Z2346,Z3312⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4139,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R (R Z1631 u28 28) u64 64),Z2485,Z3522⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3800,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1110 85),(R u101 Z1936 101),Z2859⟩,⟨⟨(R u65 Z450 65),Z3936,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2135,Z3198⟩,⟨⟨(R u78 Z718 78),Z4069,(R u78 Z718 78),(R u78 Z718 78)⟩,Z1511,Z2372,Z3333⟩,⟨⟨Z930,Z4163,Z930,Z930⟩,(R u37 (R u1 Z1677 1) 37),Z2613,Z3608⟩⟩,⟨⟨⟨Z179,Z3840,Z179,Z179⟩,(R u85 Z1166 85),(R u101 Z1986 101),Z2899⟩,⟨⟨Z495,Z3997,Z495,Z495⟩,(R Z1336 u122 122),(R (R Z2191 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z777,Z4090,Z777,Z777⟩,(R u78 Z1542 78),Z2409,Z3410⟩,⟨Z990,(R u114 Z1758 114),(R u37 (R u21 Z2716 21) 37),Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1010 u28 28),(R Z1787 u36 36),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z184,Z3873,Z184,Z184⟩,(R u85 Z1171 85),(R u101 Z1998 101),Z2909⟩,⟨⟨Z500,Z4004,Z500,Z500⟩,(R u91 Z1369 91),(R (R (R Z2219 u75 75) u108 108) u123 123),Z3252⟩,⟨⟨(R (R Z801 u14 14) u15 15),(R Z4098 u60 60),(R (R Z801 u14 14) u15 15),(R (R Z801 u14 14) u15 15)⟩,Z1548,(R u79 Z2415 79),Z3430⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3716,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1044 21),(R (R u100 Z1866 100) u108 108),Z2799⟩,⟨⟨Z333,Z3900,Z333,Z333⟩,Z1202,Z2046,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4021,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u91 Z1430 91),(R u101 Z2316 101),Z3301⟩,⟨⟨(R u78 Z819 78),Z4127,(R u78 Z819 78),(R u78 Z819 78)⟩,(R u91 Z1592 91),Z2450,Z3501⟩⟩,⟨⟨⟨Z88,Z3761,Z88,Z88⟩,(R u21 Z1080 21),Z1905,Z2841⟩,⟨⟨Z402,Z3922,Z402,Z402⟩,Z1226,(R u57 Z2074 57),(R u121 Z3144 121)⟩,⟨⟨(R u78 Z651 78),Z4041,(R u78 Z651 78),(R u78 Z651 78)⟩,(R u85 Z1481 85),Z2358,Z3318⟩,⟨⟨Z900,Z4152,Z900,Z900⟩,Z1645,(R u121 (R u114 Z2516 114) 121),Z3546⟩⟩,⟨⟨⟨Z149,Z3820,Z149,Z149⟩,(R u21 Z1130 21),Z1957,Z2871⟩,⟨⟨Z469,Z3982,Z469,Z469⟩,Z1288,(R Z2142 u58 58),(R Z3206 u122 122)⟩,⟨⟨(R u78 Z723 78),Z4075,(R u78 Z723 78),(R u78 Z723 78)⟩,(R Z1524 u14 14),Z2382,Z3341⟩,⟨(R Z962 u27 27),(R u101 (R u65 Z1704 65) 101),(R Z2620 u59 59),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3668,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1015 u28 28),(R u100 Z1798 100),Z2768⟩,⟨⟨Z188,Z3877,Z188,Z188⟩,Z1189,Z2011,(R u57 Z2924 57)⟩,⟨⟨Z505,Z4008,Z505,Z505⟩,(R (R u91 (R Z1391 u75 75) 91) u123 123),Z2276,(R Z3262 u123 123)⟩,⟨⟨(R u79 (R u78 Z807 78) 79),Z4102,(R u79 (R u78 Z807 78) 79),(R u79 (R u78 Z807 78) 79)⟩,(R (R Z1574 u15 15) u27 27),Z2420,Z3436⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3722,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1057 21),(R (R (R u100 Z1870 100) u108 108) u116 116),Z2812⟩,⟨⟨(R u79 Z344 79),Z3905,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1214,(R u100 Z2050 100),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z605,Z4027,Z605,Z605⟩,Z1436,Z2329,Z3305⟩,⟨⟨Z830,Z4131,Z830,Z830⟩,(R u91 (R u79 Z1598 79) 91),(R (R Z2460 u44 44) u64 64),Z3510⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3769,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1086 21),(R u37 Z1910 37),Z2851⟩,⟨⟨Z406,Z3927,Z406,Z406⟩,Z1230,(R u121 Z2096 121),Z3178⟩,⟨⟨(R u78 Z701 78),Z4046,(R u78 Z701 78),(R u78 Z701 78)⟩,(R u85 Z1490 85),(R u78 Z2365 78),Z3322⟩,⟨⟨Z921,(R Z4156 u60 60),Z921,Z921⟩,Z1653,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3564⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3827,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1143 21),(R u37 Z1961 37),(R Z2880 u64 64)⟩,⟨⟨Z479,Z3988,Z479,Z479⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2164 u108 108) u122 122),Z3211⟩,⟨⟨(R u79 Z770 79),Z4081,(R u79 Z770 79),(R u79 Z770 79)⟩,(R u78 Z1532 78),Z2388,Z3357⟩,⟨(R u91 Z970 91),(R u114 (R u100 Z1750 100) 114),(R (R Z2642 u116 116) u123 123),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1023,Z1808,(R u114 Z2791 114)⟩,⟨⟨(R u78 Z288 78),Z3881,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1193,Z2026,(R u57 Z2928 57)⟩,⟨⟨(R (R Z533 u15 15) u27 27),(R Z4012 u60 60),(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,(R u91 Z1422 91),(R u37 Z2287 37),Z3293⟩,⟨⟨(R u79 Z811 79),Z4118,(R u79 Z811 79),(R u79 Z811 79)⟩,Z1583,(R u79 Z2426 79),Z3443⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3742,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1062 85),(R u101 Z1889 101),Z2823⟩,⟨⟨Z372,Z3911,Z372,Z372⟩,Z1218,(R u100 Z2054 100),(R u57 Z3111 57)⟩,⟨⟨(R (R Z615 u75 75) u108 108),(R Z4031 u60 60),(R (R Z615 u75 75) u108 108),(R (R Z615 u75 75) u108 108)⟩,Z1440,Z2340,Z3309⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4136,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1609,(R Z2482 u108 108),Z3517⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3789,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1107 85),(R u101 Z1932 101),Z2855⟩,⟨⟨Z429,Z3933,Z429,Z429⟩,(R u57 Z1242 57),(R u121 Z2109 121),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u78 Z706 78),Z4065,(R u78 Z706 78),(R u78 Z706 78)⟩,Z1501,Z2369,Z3327⟩,⟨⟨(R u114 Z927 114),Z4160,(R u114 Z927 114),(R u114 Z927 114)⟩,Z1658,Z2597,Z3570⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3832,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1157 85),(R u37 Z1973 37),(R Z2885 u64 64)⟩,⟨⟨Z489,Z3992,Z489,Z489⟩,Z1316,(R (R Z2169 u108 108) u122 122),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z774 79),Z4085,(R u79 Z774 79),(R u79 Z774 79)⟩,Z1539,(R Z2404 u15 15),Z3395⟩,⟨(R u91 Z982 91),(R u114 (R u100 Z1754 100) 114),(R (R (R Z2668 u36 36) u50 50) u60 60),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3710,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1038 u116 116),Z1817,Z2795⟩,⟨⟨(R Z296 u69 69),Z3885,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1197,(R u100 Z2042 100),(R u121 Z2941 121)⟩,⟨⟨Z567,Z4016,Z567,Z567⟩,(R u91 Z1426 91),(R u101 Z2307 101),Z3297⟩,⟨⟨(R u78 Z815 78),Z4122,(R u78 Z815 78),(R u78 Z815 78)⟩,(R u79 Z1587 79),Z2435,Z3475⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1894 101),Z2837⟩,⟨⟨Z379,Z3916,Z379,Z379⟩,Z1222,Z2061,(R u121 Z3132 121)⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z4036,(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,(R u21 Z1455 21),(R Z2351 u14 14),Z3314⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4140,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R (R Z1632 u28 28) u64 64),(R Z2486 u108 108),Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1111 85),(R u101 Z1937 101),Z2862⟩,⟨⟨(R Z455 u75 75),(R Z3937 u60 60),(R Z455 u75 75),(R Z455 u75 75)⟩,(R u121 Z1268 121),(R (R Z2138 u44 44) u58 58),Z3199⟩,⟨⟨(R u78 Z719 78),Z4070,(R u78 Z719 78),(R u78 Z719 78)⟩,Z1513,(R u78 Z2373 78),Z3335⟩,⟨⟨Z936,Z4164,Z936,Z936⟩,(R u37 (R u1 Z1678 1) 37),(R Z2615 u59 59),Z3609⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3854,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1167 85),(R u101 Z1987 101),Z2900⟩,⟨⟨(R u78 Z496 78),Z3998,(R u78 Z496 78),(R u78 Z496 78)⟩,(R Z1337 u122 122),(R (R Z2193 u44 44) u59 59),(R Z3237 u59 59)⟩,⟨⟨Z794,Z4093,Z794,Z794⟩,(R u78 Z1543 78),Z2411,Z3412⟩,⟨Z992,Z1765,(R u37 (R u21 Z2719 21) 37),Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3663,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1011 u28 28),(R Z1788 u36 36),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u100 Z185 100),Z3874,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1182,(R u101 Z1999 101),(R Z2910 u116 116)⟩,⟨⟨(R u78 Z502 78),Z4005,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u91 Z1372 91),(R (R (R Z2220 u75 75) u108 108) u123 123),(R Z3258 u123 123)⟩,⟨⟨(R u79 (R u78 Z804 78) 79),Z4099,(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,Z1553,Z2416,Z3432⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3718,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1046 21),(R (R u100 Z1867 100) u116 116),Z2803⟩,⟨⟨(R u79 Z334 79),Z3901,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1205,Z2047,(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4023,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1431,(R u101 Z2317 101),Z3302⟩,⟨⟨Z820,Z4128,Z820,Z820⟩,(R u79 Z1595 79),(R (R Z2456 u44 44) u64 64),Z3505⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3762,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1081 21),(R u37 Z1906 37),Z2842⟩,⟨⟨Z403,Z3923,Z403,Z403⟩,Z1227,(R u57 Z2076 57),(R u121 Z3150 121)⟩,⟨⟨(R u79 Z656 79),Z4043,(R u79 Z656 79),(R u79 Z656 79)⟩,(R u85 Z1484 85),(R u78 Z2359 78),Z3319⟩,⟨⟨(R Z906 u50 50),Z4153,(R Z906 u50 50),(R Z906 u50 50)⟩,Z1647,(R u114 Z2586 114),Z3557⟩⟩,⟨⟨⟨Z152,Z3823,Z152,Z152⟩,(R u21 Z1131 21),Z1958,Z2872⟩,⟨⟨Z473,Z3983,Z473,Z473⟩,Z1293,(R (R Z2143 u44 44) u58 58),(R Z3207 u122 122)⟩,⟨⟨(R u79 Z754 79),(R Z4076 u60 60),(R u79 Z754 79),(R u79 Z754 79)⟩,(R Z1525 u14 14),Z2383,Z3342⟩,⟨(R u91 Z967 91),Z1712,Z2636,Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3670,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1016,(R u100 Z1799 100),(R Z2776 u50 50)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z3878,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1190,Z2019,(R u57 Z2925 57)⟩,⟨⟨Z509,Z4009,Z509,Z509⟩,(R (R u91 (R Z1392 u75 75) 91) u123 123),(R u37 Z2278 37),(R Z3263 u123 123)⟩,⟨⟨(R u79 Z808 79),Z4114,(R u79 Z808 79),(R u79 Z808 79)⟩,(R (R Z1579 u15 15) u27 27),(R u79 Z2421 79),Z3437⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1873 37),Z2813⟩,⟨⟨(R u79 Z346 79),Z3907,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1215,Z2051,(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨(R Z612 u75 75),Z4028,(R Z612 u75 75),(R Z612 u75 75)⟩,Z1437,Z2330,Z3306⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4132,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u79 Z1599 79),(R (R Z2461 u44 44) u64 64),Z3512⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3784,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u37 Z1911 37),Z2852⟩,⟨⟨(R u1 Z408 1),Z3929,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1231,(R u121 Z2100 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u78 Z703 78),(R Z4047 u60 60),(R u78 Z703 78),(R u78 Z703 78)⟩,(R u85 Z1493 85),Z2366,Z3323⟩,⟨⟨(R u114 Z922 114),(R Z4157 u60 60),(R u114 Z922 114),(R u114 Z922 114)⟩,Z1655,(R (R u114 Z2592 114) u122 122),Z3566⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3828,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1144 21),(R u37 Z1969 37),(R Z2881 u64 64)⟩,⟨⟨(R Z481 u14 14),Z3989,(R Z481 u14 14),(R Z481 u14 14)⟩,(R (R Z1311 u28 28) u58 58),(R (R Z2166 u108 108) u122 122),Z3225⟩,⟨⟨(R u79 (R Z771 u75 75) 79),Z4082,(R u79 (R Z771 u75 75) 79),(R u79 (R Z771 u75 75) 79)⟩,Z1533,Z2390,Z3359⟩,⟨(R u91 Z971 91),(R u100 Z1751 100),(R (R Z2644 u116 116) u123 123),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1026,Z1809,(R u114 Z2792 114)⟩,⟨⟨(R u78 Z290 78),Z3882,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1194,Z2031,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R (R Z538 u15 15) u27 27),Z4013,(R (R Z538 u15 15) u27 27),(R (R Z538 u15 15) u27 27)⟩,(R u91 Z1423 91),(R u37 Z2290 37),Z3294⟩,⟨⟨(R u79 Z812 79),Z4119,(R u79 Z812 79),(R u79 Z812 79)⟩,(R u91 Z1584 91),(R u79 Z2427 79),Z3445⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3746,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1064 85),(R u101 Z1890 101),Z2824⟩,⟨⟨Z375,Z3912,Z375,Z375⟩,Z1219,(R u100 Z2055 100),(R u57 Z3112 57)⟩,⟨⟨(R (R Z616 u75 75) u108 108),Z4032,(R (R Z616 u75 75) u108 108),(R (R Z616 u75 75) u108 108)⟩,Z1446,Z2341,Z3310⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4137,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R (R Z1628 u28 28) u64 64),(R Z2483 u108 108),Z3519⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3791,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1108 85),(R u101 Z1933 101),Z2856⟩,⟨⟨(R u65 Z437 65),Z3934,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1245 57),Z2112,Z3186⟩,⟨⟨(R u78 Z709 78),Z4066,(R u78 Z709 78),(R u78 Z709 78)⟩,Z1504,(R u78 Z2370 78),Z3328⟩,⟨⟨(R u114 Z928 114),Z4161,(R u114 Z928 114),(R u114 Z928 114)⟩,(R u37 (R u1 Z1666 1) 37),Z2600,Z3598⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3833,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1158 85),Z1983,Z2887⟩,⟨⟨(R u78 Z491 78),Z3995,(R u78 Z491 78),(R u78 Z491 78)⟩,Z1325,Z2170,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u79 (R Z775 u75 75) 79),Z4086,(R u79 (R Z775 u75 75) 79),(R u79 (R Z775 u75 75) 79)⟩,(R u78 Z1540 78),(R Z2406 u15 15),Z3399⟩,⟨Z985,(R u114 Z1755 114),(R (R Z2672 u36 36) u60 60),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3712,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1039 u116 116),(R u100 Z1845 100),(R u114 Z2796 114)⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,Z1199,(R u100 Z2043 100),(R u121 Z2942 121)⟩,⟨⟨Z570,Z4017,Z570,Z570⟩,(R u91 Z1427 91),(R u101 Z2310 101),Z3298⟩,⟨⟨(R u78 Z816 78),Z4123,(R u78 Z816 78),(R u78 Z816 78)⟩,Z1588,Z2437,Z3489⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1076,(R u101 Z1895 101),Z2838⟩,⟨⟨Z382,Z3917,Z382,Z382⟩,Z1223,Z2064,(R u121 Z3137 121)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4037,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,(R u21 Z1458 21),(R Z2353 u14 14),Z3315⟩,⟨⟨Z883,Z4148,Z883,Z883⟩,Z1637,(R Z2487 u108 108),Z3525⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3816,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 Z1112 85),(R u101 Z1939 101),Z2863⟩,⟨⟨Z459,Z3938,Z459,Z459⟩,(R u121 Z1271 121),(R Z2139 u44 44),Z3200⟩,⟨⟨(R u78 Z720 78),Z4072,(R u78 Z720 78),(R u78 Z720 78)⟩,Z1515,(R u78 Z2374 78),Z3337⟩,⟨⟨Z943,(R Z4165 u60 60),Z943,Z943⟩,(R u101 (R u65 Z1692 65) 101),(R Z2616 u59 59),Z3610⟩⟩,⟨⟨⟨Z181,Z3861,Z181,Z181⟩,(R u85 Z1168 85),(R u101 Z1995 101),(R Z2906 u116 116)⟩,⟨⟨(R u78 Z497 78),Z3999,(R u78 Z497 78),(R u78 Z497 78)⟩,(R Z1338 u122 122),(R (R Z2194 u44 44) u59 59),Z3239⟩,⟨⟨Z795,Z4095,Z795,Z795⟩,Z1544,(R u79 Z2412 79),Z3424⟩,⟨Z996,Z1782,(R u37 (R u21 Z2720 21) 37),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3665,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1013 u28 28),(R u100 Z1796 100),Z2753⟩,⟨⟨(R u100 Z186 100),Z3875,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1187,(R u101 Z2000 101),(R Z2911 u116 116)⟩,⟨⟨(R u78 Z503 78),Z4006,(R u78 Z503 78),(R u78 Z503 78)⟩,(R (R u91 Z1389 91) u123 123),(R (R (R Z2221 u75 75) u108 108) u123 123),(R Z3259 u123 123)⟩,⟨⟨(R u79 (R u78 Z805 78) 79),Z4100,(R u79 (R u78 Z805 78) 79),(R u79 (R u78 Z805 78) 79)⟩,Z1557,(R u79 Z2417 79),Z3433⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1050 21),(R (R (R u100 Z1868 100) u108 108) u116 116),Z2806⟩,⟨⟨(R u79 Z335 79),Z3903,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1206,(R u100 Z2048 100),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4024,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1434,(R u101 Z2320 101),Z3303⟩,⟨⟨Z821,Z4129,Z821,Z821⟩,(R u91 (R u79 Z1596 79) 91),(R (R Z2458 u44 44) u64 64),Z3508⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1083 21),(R u37 Z1907 37),Z2849⟩,⟨⟨Z404,Z3925,Z404,Z404⟩,Z1228,(R u57 Z2080 57),Z3155⟩,⟨⟨(R u78 Z698 78),Z4044,(R u78 Z698 78),(R u78 Z698 78)⟩,(R u85 Z1487 85),Z2361,Z3320⟩,⟨⟨(R Z908 u50 50),Z4154,(R Z908 u50 50),(R Z908 u50 50)⟩,Z1650,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3560⟩⟩,⟨⟨⟨Z155,Z3825,Z155,Z155⟩,(R u21 Z1133 21),(R u37 Z1959 37),Z2875⟩,⟨⟨Z474,Z3984,Z474,Z474⟩,Z1294,Z2148,(R Z3209 u122 122)⟩,⟨⟨(R u79 Z764 79),Z4077,(R u79 Z764 79),(R u79 Z764 79)⟩,(R u78 Z1529 78),Z2385,Z3351⟩,⟨Z968,(R (R Z1735 u36 36) u50 50),Z2639,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1017,(R u100 Z1800 100),(R Z2778 u50 50)⟩,⟨⟨(R u78 Z284 78),Z3879,(R u78 Z284 78),(R u78 Z284 78)⟩,Z1191,Z2020,(R u57 Z2926 57)⟩,⟨⟨Z516,Z4010,Z516,Z516⟩,(R (R u91 (R Z1393 u75 75) 91) u123 123),(R u37 Z2281 37),Z3291⟩,⟨⟨(R u79 Z809 79),Z4115,(R u79 Z809 79),(R u79 Z809 79)⟩,(R u91 Z1580 91),(R u79 Z2424 79),Z3439⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1060 85),(R u37 Z1875 37),Z2814⟩,⟨⟨(R Z349 u69 69),Z3908,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1216,Z2052,Z3105⟩,⟨⟨(R (R Z613 u75 75) u108 108),Z4029,(R (R Z613 u75 75) u108 108),(R (R Z613 u75 75) u108 108)⟩,Z1438,Z2332,Z3307⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4134,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1606,Z2464,Z3514⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3786,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1104 85),(R u37 Z1913 37),Z2853⟩,⟨⟨(R u1 Z411 1),Z3930,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1232,(R u121 Z2102 121),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u78 Z704 78),Z4048,(R u78 Z704 78),(R u78 Z704 78)⟩,Z1496,Z2367,Z3325⟩,⟨⟨(R u114 Z924 114),Z4158,(R u114 Z924 114),(R u114 Z924 114)⟩,Z1656,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3568⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3829,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1154,(R u37 Z1970 37),(R Z2883 u64 64)⟩,⟨⟨(R u78 Z486 78),Z3990,(R u78 Z486 78),(R u78 Z486 78)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2167 u108 108) u122 122),Z3227⟩,⟨⟨(R u79 (R Z772 u75 75) 79),Z4083,(R u79 (R Z772 u75 75) 79),(R u79 (R Z772 u75 75) 79)⟩,(R u78 Z1536 78),Z2394,Z3378⟩,⟨(R u91 Z979 91),(R u114 (R u100 Z1752 100) 114),(R (R Z2645 u116 116) u123 123),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1029,Z1810,Z2793⟩,⟨⟨(R u78 Z291 78),Z3883,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1195,(R Z2033 u36 36),(R u121 Z2939 121)⟩,⟨⟨Z565,Z4014,Z565,Z565⟩,(R u91 Z1424 91),Z2299,Z3295⟩,⟨⟨(R u79 Z813 79),Z4120,(R u79 Z813 79),(R u79 Z813 79)⟩,(R u91 (R u79 Z1585 79) 91),(R u79 Z2428 79),Z3447⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3747,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1065 85),(R u101 Z1891 101),Z2826⟩,⟨⟨Z377,Z3914,Z377,Z377⟩,Z1220,(R u100 Z2056 100),(R u57 Z3117 57)⟩,⟨⟨(R Z617 u108 108),Z4033,(R Z617 u108 108),(R Z617 u108 108)⟩,Z1447,Z2343,Z3311⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4138 u60 60),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R (R Z1629 u28 28) u64 64),(R Z2484 u108 108),Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3792,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),(R u101 Z1934 101),Z2858⟩,⟨⟨(R u65 Z441 65),Z3935,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1256 u27 27),Z2117,Z3187⟩,⟨⟨(R u78 Z710 78),Z4068,(R u78 Z710 78),(R u78 Z710 78)⟩,Z1507,(R u78 Z2371 78),Z3331⟩,⟨⟨(R u114 Z929 114),(R Z4162 u60 60),(R u114 Z929 114),(R u114 Z929 114)⟩,(R u37 (R u1 Z1672 1) 37),Z2606,Z3602⟩⟩,⟨⟨⟨Z178,Z3835,Z178,Z178⟩,(R u85 Z1159 85),(R u101 Z1985 101),Z2893⟩,⟨⟨(R u78 Z492 78),Z3996,(R u78 Z492 78),(R u78 Z492 78)⟩,Z1328,Z2188,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u79 (R Z776 u75 75) 79),Z4089,(R u79 (R Z776 u75 75) 79),(R u79 (R Z776 u75 75) 79)⟩,Z1541,(R Z2408 u15 15),Z3403⟩,⟨Z989,(R u114 Z1757 114),(R u37 (R u21 Z2710 21) 37),Z3637⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3713,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1040 u116 116),(R u100 Z1848 100),(R u114 Z2797 114)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3895,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1200,(R u100 Z2044 100),(R u121 Z2943 121)⟩,⟨⟨Z576,Z4019,Z576,Z576⟩,(R u91 Z1428 91),(R u101 Z2311 101),Z3299⟩,⟨⟨(R u78 Z817 78),Z4124,(R u78 Z817 78),(R u78 Z817 78)⟩,(R u79 Z1589 79),Z2439,Z3491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1077 21),(R u101 Z1898 101),Z2839⟩,⟨⟨Z400,Z3920,Z400,Z400⟩,Z1224,(R u57 Z2067 57),(R u121 Z3138 121)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4039,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,(R u21 Z1461 21),(R Z2354 u14 14),Z3316⟩,⟨⟨Z894,Z4150,Z894,Z894⟩,Z1639,Z2488,Z3536⟩⟩,⟨⟨⟨Z141,Z3817,Z141,Z141⟩,Z1128,(R u101 Z1940 101),Z2865⟩,⟨⟨Z462,Z3939,Z462,Z462⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2140 u44 44) u58 58),Z3204⟩,⟨⟨(R u78 Z721 78),Z4073,(R u78 Z721 78),(R u78 Z721 78)⟩,Z1518,(R u78 Z2375 78),Z3339⟩,⟨⟨Z946,(R Z4166 u60 60),Z946,Z946⟩,(R u101 (R u65 Z1698 65) 101),(R Z2618 u59 59),Z3611⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3866,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1169 85),(R u101 Z1996 101),(R Z2907 u116 116)⟩,⟨⟨(R u78 Z498 78),Z4000,(R u78 Z498 78),(R u78 Z498 78)⟩,(R Z1339 u122 122),(R (R Z2195 u44 44) u59 59),Z3245⟩,⟨⟨Z796,Z4096,Z796,Z796⟩,(R u78 Z1545 78),Z2413,Z3427⟩,⟨Z1001,Z1784,(R u101 (R u85 Z2736 85) 101),Z3649⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
