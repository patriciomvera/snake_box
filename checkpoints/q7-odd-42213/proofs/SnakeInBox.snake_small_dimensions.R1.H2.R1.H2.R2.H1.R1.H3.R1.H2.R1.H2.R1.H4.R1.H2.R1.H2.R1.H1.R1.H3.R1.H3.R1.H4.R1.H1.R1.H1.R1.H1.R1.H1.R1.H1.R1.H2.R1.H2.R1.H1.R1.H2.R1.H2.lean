import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2691744 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138548935098396) (lf 57349) (lf 57349)) (lf 88255274414894044026257412) (lf 8560226109437932765320) (lf 59930162339885)) (node (node (lf 92918464454791) (lf 15033983072) (lf 92918464454791) (lf 92918464454791)) (lf 1417261) (lf 62128917192721) (lf 2056439)) (node (lf 86321931657349) (lf 32988906012708) (lf 1126021967331868826) (lf 3252619)) (node (lf 33537319477269) (lf 4026925088) (lf 1062977070778040484) (lf 3318163))) (node (node (node (lf 1089541) (lf 11275624488) (lf 1089541) (lf 1089541)) (lf 56627600613383) (lf 1925327) (lf 9298226494919463764140)) (node (node (lf 95118293082253) (lf 123158724870216) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 132505178579089) (lf 141303956299961)) (node (lf 2080579607) (lf 3422871575) (lf 6510338135) (lf 3195163)) (node (lf 144132232251097102) (lf 13758963909) (lf 8781695141208057757862) (lf 85771570872336))) (node (node (node (lf 1105927) (lf 16644333688) (lf 1105927) (lf 1105927)) (lf 22542538801160) (lf 15906480269) (lf 1080995317913796782)) (node (node (lf 7674638256168252850312) (lf 125359358771296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 3288703017) (lf 14161584277) (lf 1135045110511911098)) (node (lf 117657878806662) (lf 12685107355) (lf 53332690051105) (lf 3326251)) (node (lf 53328528777233) (lf 56630687948871) (lf 132506789388457) (lf 10200793112))) (node (node (node (lf 7305658333200028598407) (lf 13087703092) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 8560081976655523119240) (lf 16040714439) (lf 141303419347121)) (node (node (lf 1220629) (lf 136354877866086) (lf 1220629) (lf 1220629)) (lf 132503030800529) (lf 999917328870719638) (lf 8188182622)) (node (lf 6789122479188201341064) (lf 68723570810909) (lf 106993846205060452603936802) (lf 3260747)) (node (lf 811043) (lf 8486430125394151096454) (lf 909419) (lf 10469228572)))) (node (node (node (node (lf 548883) (lf 548894) (lf 548883) (lf 548883)) (lf 125906229469349) (lf 647245) (lf 110016824868412175078228012)) (node (node (lf 110512261111943) (lf 15436636262) (lf 110512261111943) (lf 110512261111943)) (lf 4094009381) (lf 101553901350691461298454544) (lf 2056419)) (node (lf 10268876933) (lf 101716973740197) (lf 68725987057741) (lf 3326211)) (node (lf 51131384569877) (lf 680003) (lf 1892455) (lf 3195245))) (node (node (node (lf 2483134469) (lf 1597603) (lf 2483134469) (lf 2483134469)) (lf 96218610196615) (lf 1679437) (lf 62129856897071)) (node (node (lf 918828892453707908) (lf 15772221512) (lf 918828892453707908) (lf 918828892453707908)) (lf 3154436111) (lf 132506252353681) (lf 140754200477880)) (node (lf 5838675991) (lf 311318) (lf 6376087639) (lf 3227941)) (node (lf 18144022470681) (lf 125907571875973) (lf 132506789404901) (lf 98965710602256))) (node (node (node (lf 2617434119) (lf 13087604776) (lf 2617434119) (lf 2617434119)) (lf 101716168335525) (lf 6376005711) (lf 62129856946257)) (node (node (lf 1812111379) (lf 131956428636256) (lf 1812111379) (lf 1812111379)) (lf 7583703085) (lf 14094467220) (lf 68727664902236)) (node (lf 18143619768329) (lf 4094124061) (lf 53332622835744) (lf 3178821)) (node (lf 6509830169) (lf 98531217821735768159698950) (lf 136905372803273) (lf 10201096216))) (node (node (node (lf 40134925950983) (lf 125356405981236) (lf 40134925950983) (lf 40134925950983)) (lf 385069) (lf 8781650092566125265038) (lf 9445818464107210014896)) (node (node (lf 15944596496389) (lf 16643981419) (lf 15944596496389) (lf 15944596496389)) (lf 1466419) (lf 9076798001593970114710) (lf 141304224751857)) (node (lf 828750302635278472) (lf 139100905971885) (lf 59930162520101) (lf 3211601)) (node (lf 1859747) (lf 44535120453641) (lf 1958123) (lf 98966515908636)))) (node (node (node (node (lf 1335429) (lf 15033171998) (lf 1335429) (lf 1335429)) (lf 6641602578041397330052) (lf 745551) (lf 139104396091597)) (node (node (lf 92919001325701) (lf 1925315) (lf 92919001325701) (lf 92919001325701)) (lf 12685025453) (lf 132506252353743) (lf 1859763)) (node (lf 12147990677) (lf 103916265447573) (lf 12839366271999406604316) (lf 3211535)) (node (lf 103914654638229) (lf 1728707) (lf 60480052543558) (lf 3244399))) (node (node (node (lf 10000343173) (lf 15033720928) (lf 10000343173) (lf 10000343173)) (lf 783718705347707014) (lf 6241755205) (lf 7449927727)) (node (node (lf 113809185431687) (lf 123159664394326) (lf 113809185431687) (lf 113809185431687)) (lf 16040468655) (lf 6107619411) (lf 1024123)) (node (lf 5838725143) (lf 136901614182553) (lf 6375989279) (lf 3227943)) (node (lf 2214846489) (lf 15369543813) (lf 136905372803303) (lf 117657408552976))) (node (node (node (lf 10134560903) (lf 125355600674856) (lf 10134560903) (lf 10134560903)) (lf 101716705222821) (lf 5302181903) (lf 62129789599792)) (node (node (lf 10134659219) (lf 15301697636) (lf 10134659219) (lf 10134659219)) (lf 7583703057) (lf 52232641372183) (lf 141304224768237)) (node (lf 13745371906056) (lf 4094074925) (lf 141302345490593) (lf 3342661)) (node (lf 123705863938201) (lf 127008023060679) (lf 9150666052579048063176) (lf 123155503644696))) (node (node (node (lf 40134925950981) (lf 131953475846196) (lf 40134925950981) (lf 40134925950981)) (lf 1417379) (lf 62128917192783) (lf 9445818463007429755056)) (node (node (lf 10182728842672787832836) (lf 136355548954736) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 483379) (lf 6376087635) (lf 141304157634800)) (node (lf 102265051635858) (lf 1135011022429913260) (lf 486444291670442020) (lf 3178845)) (node (lf 29139809902597) (lf 43985364615176) (lf 68727060930661) (lf 117658213859356)))) (node (node (node (node (lf 1597575) (lf 1925150) (lf 1597575) (lf 1597575)) (lf 3154452519) (lf 1679555) (lf 139104127590573)) (node (node (lf 110511187435657) (lf 16644595832) (lf 110511187435657) (lf 110511187435657)) (lf 15906218149) (lf 132505178579145) (lf 16712130775)) (node (lf 17044108140563) (lf 846777897163571348) (lf 1826911) (lf 3211543)) (node (lf 846763051944411276) (lf 42336097181701) (lf 495452590436827174) (lf 3252619))) (node (node (node (lf 13221601413) (lf 1335403) (lf 13221601413) (lf 13221601413)) (lf 26940786663461) (lf 14027432133) (lf 132507192058031)) (node (node (lf 44532435656713) (lf 15772336214) (lf 44532435656713) (lf 44532435656713)) (lf 3288719401) (lf 1794259) (lf 1007675)) (node (lf 118207768879239) (lf 136351858360472) (lf 123160269373646) (lf 3195179)) (node (lf 6509830175) (lf 56630151028807) (lf 136904835915945) (lf 131951059927056))) (node (node (node (lf 13355835527) (lf 131952670539816) (lf 13355835527) (lf 13355835527)) (lf 101716705222793) (lf 14027448519) (lf 141303419347177)) (node (node (lf 10403111059) (lf 138553766936676) (lf 10403111059) (lf 10403111059)) (lf 132503030849681) (lf 51682885550102) (lf 140754468946108)) (node (lf 101715631349911) (lf 8389107757) (lf 1153045214564843680) (lf 3342663)) (node (lf 123156108116120) (lf 118211393151111) (lf 9150666052579047833768) (lf 15771828248))) (node (node (node (lf 40134926082057) (lf 13423370312) (lf 40134926082057) (lf 40134926082057)) (lf 1532079) (lf 53331750395921) (lf 811091)) (node (lf 10268876947) (lf 12550824083) (lf 16846151899) (lf 3162371)) (node (lf 119859250946194) (lf 491568) (lf 130307766132901) (lf 3342685)) (node (lf 55528357404677) (lf 128107132035269) (lf 68727060930605) (lf 10469859356))))) (node (node (node (node (node (lf 155653) (lf 1335326) (lf 155653) (lf 155653)) (lf 99517413531813) (lf 1044945627757707400) (lf 110016824881924623630630956)) (node (node (lf 110510650499207) (lf 15301640259) (lf 110510650499207) (lf 110510650499207)) (lf 3288703013) (lf 101553310987325458780586000) (lf 2023651)) (node (lf 99516339658901) (lf 32988906012692) (lf 68725987057755) (lf 3260675)) (node (lf 51129505521685) (lf 1597507) (lf 1044961022799544484) (lf 3342687))) (node (node (node (lf 1409359877) (lf 12080930868) (lf 1409359877) (lf 1409359877)) (lf 6912598055) (lf 1794243) (lf 1957999)) (node (node (lf 112710479126669) (lf 125357748158536) (lf 112710479126669) (lf 112710479126669)) (lf 3288719399) (lf 132506252353737) (lf 141303956185273)) (node (lf 47830836387863) (lf 409638) (lf 53332690001951) (lf 3326235)) (node (lf 423355959239458838) (lf 125907840344261) (lf 9076843046387410583718) (lf 9663922192))) (node (node (node (lf 1543577607) (lf 16912769148) (lf 1543577607) (lf 1543577607)) (lf 26391030841352) (lf 1062963875027648652) (lf 1080995317913600174)) (node (node (lf 7674638256168252833928) (lf 126458870415456) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 26941055115281) (lf 1720516) (lf 2072701)) (node (lf 1253401) (lf 12550824091) (lf 53332622934096) (lf 3178801)) (node (lf 6509830173) (lf 56630687883271) (lf 136904835899593) (lf 10939990040))) (node (node (node (lf 1122313) (lf 109963242962996) (lf 1122313) (lf 1122313)) (lf 8560118005452542083208) (lf 16040845519) (lf 141303419314353)) (node (node (lf 15944596496403) (lf 138553901154406) (lf 15944596496403) (lf 15944596496403)) (lf 797232803100295312) (lf 1108007568553951382) (lf 999534)) (node (lf 720660063086346376) (lf 95509714816837451367415836) (lf 15504023779) (lf 3293515)) (node (lf 1351843) (lf 8486466157489704943750) (lf 876643) (lf 10469269532)))) (node (node (node (node (lf 9518817198302440767492) (lf 1597470) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130181) (lf 630851) (lf 139104396091621)) (node (node (lf 84122371432581) (lf 876611) (lf 84122371432581) (lf 84122371432581)) (lf 7315234853) (lf 123709085573321) (lf 2056403)) (node (lf 12147957909) (lf 101716973740181) (lf 53332555702301) (lf 3350935)) (node (lf 88521223397525) (lf 811075) (lf 61029808365607) (lf 3309933))) (node (node (node (lf 2483200005) (lf 13423108168) (lf 2483200005) (lf 2483200005)) (lf 127005338443943) (lf 5436448837) (lf 7584211023)) (node (node (lf 1171471) (lf 131954818023496) (lf 1171471) (lf 1171471)) (lf 7449468967) (lf 8855378520966094717072) (lf 136905708339384)) (node (lf 2080563219) (lf 101716973658265) (lf 6376087583) (lf 3309861)) (node (lf 2214846493) (lf 15369609413) (lf 136904835916005) (lf 9664225296))) (node (node (node (lf 4764917767) (lf 109962437656616) (lf 4764917767) (lf 4764917767)) (lf 101716705222823) (lf 7449747535) (lf 62129856946225)) (node (node (lf 5570207763) (lf 136354475212896) (lf 5570207763) (lf 5570207763)) (lf 3288670225) (lf 1605780) (lf 68727664902204)) (node (lf 18143619751945) (lf 8389107771) (lf 53332488618016) (lf 3195205)) (node (lf 6509830161) (lf 118211393167559) (lf 136905372803241) (lf 13087473688))) (node (node (node (lf 13745036271621) (lf 126455917625396) (lf 13745036271621) (lf 13745036271621)) (lf 483373) (lf 1712209) (lf 8892402629997261095088)) (node (node (lf 29139004497941) (lf 16644923512) (lf 29139004497941) (lf 29139004497941)) (lf 434227) (lf 1794139) (lf 141304224751841)) (node (lf 828750302635262088) (lf 139100905971869) (lf 59930162274341) (lf 3293521)) (node (lf 1351717) (lf 43985364631620) (lf 1925347) (lf 10469531676)))) (node (node (node (node (lf 1597573) (lf 15301640222) (lf 1597573) (lf 1597573)) (lf 8412490009117514285188) (lf 745539) (lf 139104396091565)) (node (node (lf 110511187370117) (lf 16107044931) (lf 110511187370117) (lf 110511187370117)) (lf 15906250925) (lf 123709085573265) (lf 1728691)) (node (lf 12147925125) (lf 101716973625493) (lf 12839492374438441861148) (lf 3178773)) (node (lf 6936696433977169445004) (lf 1859779) (lf 60480052543526) (lf 3285391))) (node (node (node (lf 11074084997) (lf 15301640227) (lf 11074084997) (lf 11074084997)) (lf 1035923583082487970) (lf 7315497029) (lf 7449731119)) (node (node (lf 1187857) (lf 125358687682646) (lf 1187857) (lf 1187857)) (lf 16040452263) (lf 5839151123) (lf 8389615707)) (node (lf 5838659591) (lf 101716906541208) (lf 105784551419033653416149022) (lf 3309863)) (node (lf 53328528793625) (lf 8412634141899923931268) (lf 132506789404873) (lf 123154966773776))) (node (node (node (lf 11208302727) (lf 126455112319016) (lf 11208302727) (lf 11208302727)) (lf 128104984289445) (lf 7449862223) (lf 62129655382064)) (node (node (lf 10403094675) (lf 15772450916) (lf 10403094675) (lf 10403094675)) (lf 91882494582086001678942224) (lf 51682885648454) (lf 139105067180221)) (node (lf 17593863946248) (lf 4094074909) (lf 140752589668560) (lf 3211591)) (node (lf 123705863938193) (lf 118210990497927) (lf 9150666052579048063144) (lf 125354526933016))) (node (node (node (lf 22541666230281) (lf 136351522422836) (lf 22541666230281) (lf 22541666230281)) (lf 1532077) (lf 53331750395977) (lf 1007715)) (node (node (lf 10182836931262867980292) (lf 138554572243056) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 417811) (lf 8255168603) (lf 141304157634784)) (node (lf 119857237680274) (lf 1135011022429847708) (lf 55531914428452) (lf 3195229)) (node (lf 55528894308389) (lf 128106595147973) (lf 62129722662989) (lf 123155772080156)))) (node (node (node (node (lf 1335443) (lf 16107044894) (lf 1335443) (lf 1335443)) (lf 56628003282983) (lf 1794253) (lf 130307497500845)) (node (node (lf 110512261177481) (lf 16912449603) (lf 110512261177481) (lf 110512261177481)) (lf 12684992653) (lf 114912724066449) (lf 16577781975)) (node (lf 1677910035) (lf 828761849185206420) (lf 53332690034775) (lf 3227927)) (node (lf 846764701413179532) (lf 55530236715013) (lf 131407277777095) (lf 3187075))) (node (node (node (lf 11074183301) (lf 1925283) (lf 11074183301) (lf 11074183301)) (lf 22542605918217) (lf 15906513101) (lf 132507191861423)) (node (node (lf 7674566190327676371080) (lf 131955757547606) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 26941189333009) (lf 1728659) (lf 16980599003)) (node (lf 83573018345606) (lf 4094124083) (lf 122610177982670) (lf 3244331)) (node (lf 2214830105) (lf 56630687899719) (lf 128108608430249) (lf 136349106503696))) (node (node (node (lf 11208417415) (lf 136350717116456) (lf 11208417415) (lf 11208417415)) (lf 128105521225897) (lf 14966989007) (lf 132507057856721)) (node (node (lf 12013756563) (lf 15435915366) (lf 12013756563) (lf 12013756563)) (lf 97318390276241) (lf 423386199232135190) (lf 139105000063164)) (node (lf 101715094462601) (lf 8389107741) (lf 1153045214564843680) (lf 3162443)) (node (lf 303139) (lf 127007486173319) (lf 9150666052578913616040) (lf 131951596797976))) (node (node (node (lf 79791760533807327459983364) (lf 14362001475) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1925295) (lf 62128917192777) (lf 811059)) (node (lf 99516339626131) (lf 837768498751226002) (lf 14967070875) (lf 3187075)) (node (lf 1286173) (lf 491552) (lf 128108474179749) (lf 3211615)) (node (lf 55528894275589) (lf 128106595131529) (lf 62129722466349) (lf 15771861020))))) (node (node (node (node (node (lf 548869) (lf 11274616862) (lf 548869) (lf 548869)) (lf 125905692598437) (lf 1044949476249747592) (lf 110016382146554406048989228)) (node (node (lf 92919001325703) (lf 15302418532) (lf 92919001325703) (lf 92919001325703)) (lf 4094042157) (lf 101553901283135817486237712) (lf 2023635)) (node (lf 10537345173) (lf 29140413874196) (lf 53332555816989) (lf 3293443)) (node (lf 33537319477261) (lf 565315) (lf 1062975421309026468) (lf 3342691))) (node (node (node (lf 2483101701) (lf 548899) (lf 2483101701) (lf 2483101701)) (lf 6912532487) (lf 1925339) (lf 7584211047)) (node (node (lf 112710479093893) (lf 126457259802696) (lf 112710479093893) (lf 112710479093893)) (lf 3288719375) (lf 123709085524113) (lf 140754200477928)) (node (lf 1677910023) (lf 409622) (lf 6510338127) (lf 3326241)) (node (lf 423355959239458830) (lf 15369576645) (lf 9076870068535266164902) (lf 10939924496))) (node (node (node (lf 2617319431) (lf 98967321215016) (lf 2617319431) (lf 2617319431)) (lf 26391030824968) (lf 1695823) (lf 1076488969238724782)) (node (node (lf 1204243) (lf 15033262176) (lf 1204243) (lf 1204243)) (lf 62125695672361) (lf 1720468) (lf 68727731888189)) (node (lf 18143619768341) (lf 1548349) (lf 53332622934048) (lf 3277117)) (node (lf 2214797329) (lf 98530627489893313900199942) (lf 136904835899561) (lf 92369177608216))) (node (node (node (lf 22541666164743) (lf 117659824472116) (lf 22541666164743) (lf 22541666164743)) (lf 8560118009301034123400) (lf 14966972559) (lf 132506789224625)) (node (node (lf 29138736029715) (lf 16107044971) (lf 29138736029715) (lf 29138736029715)) (lf 1080961229026328744) (lf 1108003719927611542) (lf 999518)) (node (lf 828750302635278484) (lf 139100906021045) (lf 8634112179769926238370) (lf 3342667)) (node (lf 1368227) (lf 1646665) (lf 1007723) (lf 10940022812)))) (node (node (node (node (lf 1106053) (lf 13422362654) (lf 1106053) (lf 1106053)) (lf 125906229502117) (lf 745549) (lf 132507057823949)) (node (node (lf 92918464454789) (lf 1925187) (lf 92918464454789) (lf 92918464454789)) (lf 7315365933) (lf 132505178595529) (lf 2056371)) (node (lf 99516339626117) (lf 103915996995733) (lf 68725987057693) (lf 3178761)) (node (lf 88521223397517) (lf 1614019) (lf 56631493189671) (lf 3342701))) (node (node (node (lf 4630683653) (lf 14362001443) (lf 4630683653) (lf 4630683653)) (lf 127004935774343) (lf 6241787981) (lf 7584210991)) (node (node (lf 9961593105863934074886) (lf 136352864600136) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 495422350444249102) (lf 8855446076609906966672) (lf 140754200363192)) (node (lf 5838659603) (lf 136901614280873) (lf 6376054863) (lf 3326245)) (node (lf 53328528793629) (lf 13758931077) (lf 128108608659657) (lf 13087408144))) (node (node (node (lf 4765048839) (lf 117659019165736) (lf 4765048839) (lf 4765048839)) (lf 128104984289447) (lf 6375989319) (lf 62129789829200)) (node (node (lf 1812127763) (lf 138553498501216) (lf 1812127763) (lf 1812127763)) (lf 7583703081) (lf 1761367) (lf 68727664771132)) (node (lf 144128933447761928) (lf 33539064504349) (lf 141302345490641) (lf 3227973)) (node (lf 87046200935750735069642768) (lf 127007486189767) (lf 132506789159081) (lf 109961363914776))) (node (node (node (lf 22541666164741) (lf 12080472116) (lf 22541666164741) (lf 22541666164741)) (lf 10994736881380318609442) (lf 53331750412361) (lf 9445818464107209818288)) (node (node (lf 29138736029701) (lf 16912449643) (lf 29138736029701) (lf 29138736029701)) (lf 3959857203) (lf 6376104027) (lf 141304224686305)) (node (lf 1269787) (lf 139100905906333) (lf 59380406698052) (lf 3227987)) (node (lf 29140078370853) (lf 40136872591368) (lf 2056427) (lf 13087506460)))) (node (node (node (node (lf 1204359) (lf 15435874334) (lf 1204359) (lf 1204359)) (lf 8412526040113556504708) (lf 12175328519692063703106) (lf 132507057627309)) (node (node (lf 110512261111941) (lf 16107724912) (lf 110512261111941) (lf 110512261111941)) (lf 12684992677) (lf 132505178595473) (lf 1126035161941164210)) (node (lf 6641530511650192507012) (lf 103915996881045) (lf 12839492372788972978204) (lf 3277077)) (node (lf 720662262378037388) (lf 1613893) (lf 56631426072614) (lf 3309935))) (node (node (node (lf 13221568645) (lf 15302156388) (lf 13221568645) (lf 13221568645)) (lf 1035923583015338118) (lf 7315628109) (lf 110620845065368920025317422)) (node (node (lf 26939175854089) (lf 126458199326806) (lf 26939175854089) (lf 26939175854089)) (lf 16040452239) (lf 12470404365078690807826) (lf 8389615675)) (node (lf 84023517438318590189256710) (lf 136351858458792) (lf 123710025195735) (lf 3326247)) (node (lf 2214846481) (lf 1630279) (lf 132506789404841) (lf 126453501706256))) (node (node (node (lf 13355786375) (lf 11275165736) (lf 13355786375) (lf 13355786375)) (lf 101716168319113) (lf 7449731087) (lf 141303419363565)) (node (node (lf 12013707411) (lf 131956697071716) (lf 12013707411) (lf 12013707411)) (lf 97318524493969) (lf 51682885648406) (lf 140754468946156)) (node (lf 17593863929864) (lf 8389107765) (lf 123709957996704) (lf 3227975)) (node (lf 123705863905425) (lf 127007083520135) (lf 8855486620552901755048) (lf 126454038577176))) (node (node (node (lf 40133852274697) (lf 138550545711156) (lf 40133852274697) (lf 40133852274697)) (lf 1925293) (lf 62127843418185) (lf 1007699)) (node (node (lf 86321931657363) (lf 138555109113976) (lf 86321931657363) (lf 86321931657363)) (lf 12550840499) (lf 6376087579) (lf 141304157569248)) (node (lf 119859250954395) (lf 4094042145) (lf 59380406452260) (lf 3277149)) (node (lf 55528088969221) (lf 110514274869385) (lf 62129722662957) (lf 125354795368476)))) (node (node (node (node (lf 1597587) (lf 16643981342) (lf 1597587) (lf 1597587)) (lf 2751782919) (lf 1695939) (lf 8855504637150434525356)) (node (node (lf 110512261243017) (lf 16913031292) (lf 110512261243017) (lf 110512261243017)) (lf 15906349229) (lf 132506252353741) (lf 136356019618006)) (node (lf 47830433718291) (lf 846776247694688404) (lf 6510338139) (lf 3277079)) (node (lf 18144022454295) (lf 11953832472922519257092) (lf 9076870068535266394310) (lf 3219847))) (node (node (node (lf 13221666949) (lf 16107044899) (lf 13221666949) (lf 13221666949)) (lf 26940786647049) (lf 15906480325) (lf 131407143362735)) (node (node (lf 7674638247921714299016) (lf 136353804124246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 62125695688745) (lf 14698602707) (lf 16980598971)) (node (lf 117657945956498) (lf 8254890043) (lf 1843297) (lf 3260715)) (node (lf 53328528777241) (lf 47833655336967) (lf 136905372803301) (lf 138548129792016))) (node (node (node (lf 13355901063) (lf 138549740404776) (lf 13355901063) (lf 13355901063)) (lf 6789194545579406164104) (lf 16040730831) (lf 132507057856689)) (node (node (lf 14161240211) (lf 15772467302) (lf 14161240211) (lf 14161240211)) (lf 132503030833321) (lf 135804653068439) (lf 140754468831420)) (node (lf 101715631349909) (lf 33538661785629) (lf 140752589553824) (lf 3195211)) (node (lf 319523) (lf 127008023044231) (lf 1925227) (lf 136349643374616))) (node (node (node (lf 79791760605864921497911300) (lf 14362894422) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1532067) (lf 53331750363153) (lf 679987)) (node (lf 10537312403) (lf 1482805) (lf 14698569883) (lf 3195139)) (node (lf 18143888236565) (lf 4026925088) (lf 130307497435301) (lf 3244383)) (node (lf 88253503491431971867082756) (lf 1044949476249747652) (lf 68726792429645) (lf 131951865233436))))) (node (node (node (node (node (lf 548871) (lf 12080021534) (lf 548871) (lf 548871)) (lf 99517145063557) (lf 1044949476249731208) (lf 110016824881924623630434348)) (node (node (lf 110511187370119) (lf 15435874371) (lf 110511187370119) (lf 110511187370119)) (lf 7315267629) (lf 101553901350691461298487312) (lf 2023603)) (node (lf 99516071190661) (lf 32988905898004) (lf 68725718605853) (lf 3318163)) (node (lf 51131384602653) (lf 581699) (lf 1062977070777794724) (lf 3178861))) (node (node (node (lf 4630585349) (lf 1335363) (lf 4630585349) (lf 4630585349)) (lf 88859811084653856798556166) (lf 1053962173398220994) (lf 62129856897103)) (node (node (lf 918828891648401540) (lf 13422649416) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449485359) (lf 132505178546321) (lf 1153058410315186360)) (node (lf 47830433718279) (lf 3355754518) (lf 6510338079) (lf 3178789)) (node (lf 1318945) (lf 13490495621) (lf 9076870067985174806694) (lf 92368640737296))) (node (node (node (lf 4764803079) (lf 11274838056) (lf 4764803079) (lf 4764803079)) (lf 97318121824421) (lf 5436465223) (lf 1974385)) (node (node (lf 1543675923) (lf 15772418144) (lf 1543675923) (lf 1543675923)) (lf 3288702993) (lf 14094467220) (lf 68726792364093)) (node (lf 13745439023113) (lf 4094124085) (lf 436900847076114464) (lf 3350935)) (node (lf 53328528744465) (lf 98531217785703672605851654) (lf 128108474212521) (lf 98966247473176))) (node (node (node (lf 40133852209159) (lf 123157382692916) (lf 40133852209159) (lf 40133852209159)) (lf 8560118009301034107016) (lf 16040714383) (lf 9445818464107210014928)) (node (node (lf 29139004465171) (lf 16108052592) (lf 29139004465171) (lf 29139004465171)) (lf 1080961229026328720) (lf 1108007568553853078) (lf 901214)) (node (lf 828746454143238280) (lf 139100906021021) (lf 1876069) (lf 3178833)) (node (lf 1466531) (lf 44535120453701) (lf 1941739) (lf 92369446043676)))) (node (node (node (node (lf 1204357) (lf 14362001438) (lf 1204357) (lf 1204357)) (lf 125906229436549) (lf 647235) (lf 132507057823917)) (node (node (lf 110510650499205) (lf 1597547) (lf 110510650499205) (lf 110510650499205)) (lf 11879686309) (lf 114912858284177) (lf 1859795)) (node (lf 10537312389) (lf 103916265447589) (lf 68725718491165) (lf 3293449)) (node (lf 103914654638235) (lf 1630403) (lf 61029808136231) (lf 3211631))) (node (node (node (lf 4630814725) (lf 14362632278) (lf 4630814725) (lf 4630814725)) (lf 127005338427527) (lf 7315529805) (lf 7449927759)) (node (node (lf 96216999387271) (lf 138551887888456) (lf 96216999387271) (lf 96216999387271)) (lf 11879702695) (lf 1728595) (lf 2056315)) (node (lf 2080563207) (lf 136901614280857) (lf 6376054815) (lf 3211559)) (node (lf 18144022437905) (lf 125907840311429) (lf 128108608659625) (lf 109960827043856))) (node (node (node (lf 9597689991) (lf 123156577386536) (lf 9597689991) (lf 9597689991)) (lf 101716168335497) (lf 7449731143) (lf 62129789829168)) (node (node (lf 5570224147) (lf 126459138850916) (lf 5570224147) (lf 5570224147)) (lf 62125695639569) (lf 52232641470487) (lf 68726725247036)) (node (lf 17593863946260) (lf 68723570860085) (lf 123710025113761) (lf 3293509)) (node (lf 88521223381137) (lf 113812943986823) (lf 136904835670185) (lf 117657945423896))) (node (node (node (lf 40133852209157) (lf 15772057652) (lf 40133852209157) (lf 40133852209157)) (lf 1433773) (lf 62127843434569) (lf 9445818464106941382832)) (node (node (lf 29139004465157) (lf 16913358972) (lf 29139004465157) (lf 29139004465157)) (lf 3557187603) (lf 8255152219) (lf 141303956250849)) (node (lf 10404368998033204142098) (lf 851282596235411612) (lf 59380406698020) (lf 3277139)) (node (lf 55528357437477) (lf 43985364631560) (lf 1941613) (lf 109961632350236)))) (node (node (node (node (lf 1335431) (lf 876574) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 1695949) (lf 139104127590605)) (node (node (lf 92919001391241) (lf 16643981379) (lf 92919001391241) (lf 92919001391241)) (lf 11611185293) (lf 123709085556937) (lf 16712130791)) (node (lf 1237015) (lf 846777897163571364) (lf 12839492374438441746460) (lf 3293461)) (node (lf 846764701413228692) (lf 55530505183301) (lf 60480052314150) (lf 3342703))) (node (node (node (lf 11074117765) (lf 15436374118) (lf 11074117765) (lf 11074117765)) (lf 1384489) (lf 3984911095072614285324) (lf 132507192058063)) (node (node (lf 44533509398543) (lf 14362173526) (lf 44533509398543) (lf 44533509398543)) (lf 1450033) (lf 1761491) (lf 1007707)) (node (lf 118207768879251) (lf 136351858458776) (lf 123710025162959) (lf 3162411)) (node (lf 53328528793617) (lf 47834058006599) (lf 136904835915977) (lf 15771762704))) (node (node (node (lf 10134610055) (lf 15771959336) (lf 10134610055) (lf 10134610055)) (lf 128105521160357) (lf 4058707078566841466894) (lf 141303419363537)) (node (node (lf 14161191059) (lf 136354743648356) (lf 14161191059) (lf 14161191059)) (lf 132503030849705) (lf 47834259308566) (lf 1153060609606910140)) (node (lf 101715094462613) (lf 4094009373) (lf 140752589668512) (lf 3293511)) (node (lf 88521156264080) (lf 127008023109831) (lf 9150634525732254580904) (lf 10201423896))) (node (node (node (lf 40134926016521) (lf 13422362691) (lf 40134926016521) (lf 40134926016521)) (lf 1433763) (lf 62128917192781) (lf 1007667)) (node (lf 99516071190675) (lf 12148170899) (lf 4501428942933745877018) (lf 141303889133792)) (node (lf 981886983818403986) (lf 4026925088) (lf 130307766132933) (lf 3293533)) (node (lf 55528894341157) (lf 128107132035271) (lf 68727060930637) (lf 126454307012636)))) (node (node (node (node (lf 873787397950718084) (lf 16912449566) (lf 873787397950718084) (lf 873787397950718084)) (lf 6912548903) (lf 1794255) (lf 9298240007368015970476)) (node (node (lf 86321394720901) (lf 117661166649416) (lf 86321394720901) (lf 86321394720901)) (lf 15906218125) (lf 123709085556881) (lf 2039929)) (node (lf 17044108140551) (lf 846777897163456660) (lf 53332690001999) (lf 3293463)) (node (lf 52229017165847) (lf 11953940561512599404548) (lf 9076870068535266394278) (lf 83572547584016))) (node (node (node (lf 13221798021) (lf 16107462768) (lf 13221798021) (lf 13221798021)) (lf 26391030841380) (lf 13758931085) (lf 1080995317913796814)) (node (node (lf 7674638256168252850316) (lf 138552827412566) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7583703087) (lf 14430134419) (lf 16846119099)) (node (lf 117657945956486) (lf 549472143847866394) (lf 53332690051153) (lf 3309867)) (node (lf 2214830097) (lf 56629748359175) (lf 132506789388489) (lf 85772107743256))) (node (node (node (lf 13356032135) (lf 12080144436) (lf 13356032135) (lf 13356032135)) (lf 8560118009301034123428) (lf 14966972615) (lf 141303419347153)) (node (node (lf 7748434236364146507923) (lf 131956831289446) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132503030833297) (lf 1108007568553951430) (lf 8255299679)) (node (lf 101715631349897) (lf 68723570810925) (lf 6913040483) (lf 3244363)) (node (lf 417827) (lf 7896134315035445444742) (lf 893035) (lf 138548666662936))) (node (node (node (lf 84122371432583) (lf 15033172035) (lf 84122371432583) (lf 84122371432583)) (lf 1053944579064430754) (lf 62127843385361) (lf 67076786634802)) (node (lf 12147925139) (lf 33538661720085) (lf 16846119067) (lf 3227907)) (node (lf 33537319477275) (lf 393248) (lf 1062977070778040516) (lf 3293535)) (node (lf 88255274378863047984037892) (lf 936859236700815496) (lf 68726792429613) (lf 136349911810076))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x134a47bc1ab06f5 0x147c26948f98776 0x81c18f48fb8782 0x1ac4372410d821a) (w 0xa5414b819291fb 0x240633a86e491ff 0x29a481c27902f1 0x148c26c4905887e)) (q (w 0x165433d8326920f 0x242e1dd84d89213 0xc8a486c52711f9 0x1cec0ff826d0432) (w 0x1bfc37d87010e4e 0x1b8a487c00b0df2 0x2c405e49118c4a 0xeca489c4270152))) (q (q (w 0x130c262860b007a 0x245625c86bb0daa 0x245e0c580d302e1 0x66c48cc34102f1) (w 0x1d40a9491b832a 0x247e33b8324923b 0x19f426a49218dca 0x249634584c49247)) (q (w 0xbac19249278daa 0x1b32495c1311253 0x4c426b492d8d62 0x138434284e6925f) (w 0x139e29b83cb09c3 0x44c498c3a7098d 0x241e09189069267 0x21c443a860b10d1)))) (q (q (q (w 0x24de34086d4926b 0x131249cc55f0b21 0x1e743ae493b8216 0xcac197885a927b) (w 0x25062e786ac927f 0x13924a1c5c70afd 0x19d4370494587a2 0x130a4a4c4d3128f)) (q (w 0xcc4439494b8742 0x250249fc93f108a 0x1e74390494d865a 0x253e2e486ac8e43) (w 0x25463ff83310fcd 0xc8a4a9c10b0fd1 0xe8426542a98552 0x255e22086da92ab))) (q (q (w 0xc124acc4a30ab9 0x42c422495b85d6 0x257e085886292bb 0x1b724b0c10b10e5) (w 0x1c1c38f49638c16 0x1c7e08588748e0f 0x1d8a4b2c10b10e1 0x9b420a873f0f02)) (q (w 0x25a634c86a892cf 0x25ae07f82f70631 0x25224b6c0ff003d 0x1aaa228c45108aa) (w 0xf4c00f44558b9e 0x9b438587409293 0x25be08281628e83 0x15ca4b8c4b70989))))) (q (q (q (q (w 0xdac36c49738cf6 0x1c6e3cc871a92eb 0x10124a9c10512a5 0x7a4bbc4030872) (w 0x139244cc8411132 0x14842a4497987a6 0x25f619686a692f7 0x20424a4c38f1291)) (q (w 0x794131497f83a2 0x17bc36e498183c6 0x26160e881629307 0x9b24c3c6b70dc9) (w 0x1894373473f8e7e 0x16ec11682649313 0x263621e86669317 0x7a4c7c90109a9))) (q (q (w 0x4dc405c8031016 0x227a4c8c80f0272 0xc0a4c9c3d7079a 0x265e175899586a6) (w 0x266628683610d99 0x25b24cdc2eb0605 0x3ac4cb496d8226 0x267e166837e933b)) (q (w 0x69c1c049a19176 0x26961d884c69347 0x1f024d3c4b709c5 0x1efc1ad89a991ee) (w 0x26b617583229357 0x160a4d7c1f30601 0x1afc34a49b1874a 0x26ce33b86cc8d7f)))) (q (q (q (w 0x15224dac52109a5 0x26e629089b788f6 0x6e43e049bb8386 0x105449e878e937b) (w 0xe024e0c635137f 0x70c1bf49c386b6 0x271e33b86e4938b 0x272e29089c98646)) (q (w 0x1f044e6c1b906fd 0x27463ed89cf859a 0x1bfa4e9c90d0f81 0x2c39d89d58f32) (w 0x160c14c861e93af 0xda413f49d98afe 0x27760f9823e93b7 0x276a4efc5ef0ca5))) (q (q (w 0xed41f549db86ca 0x2c4ea875e93c3 0x11ec1f549d5882a 0x2796175830093c7) (w 0x194a4f3c6730add 0x185c2bf49e9859a 0x27b605180ba93d7 0x27be1b3836d04fd)) (q (w 0x1c224f8c1f30ae5 0x23c20347098e16 0x1c2e35786e4811f 0x152a4f9c6bb0d29) (w 0xa4c33349f588f6 0x1a5c35242938cde 0x199c149862093ef 0xabc12582308527)))))) (q (q (q (q (q (w 0x27e61aa83808497 0x27ee03c82cd0485 0x13624fec07907dd 0x280629089ff8252) (w 0x54a501c5f90d95 0xadc1c04a058246 0x27e2504c66f140f 0x45c0a949f9859a)) (q (w 0x283624085489417 0x1bfe38086ff0015 0x1afa380c07302a5 0x1e41f646bf897a) (w 0x284608b814e941f 0x9b2509c4330d91 0x1cec13649d793ae 0x285633d83228e77))) (q (q (w 0x105250bc6730ad9 0x2434406475f8ebe 0x286e346831c9433 0xc6250ec2cd13b9) (w 0x7242a44a1f852a 0x1e403a87a69443 0x289630c85809447 0x2a513c1210651)) (q (w 0x135a37cc6fb0df2 0x45c26c46fb8252 0x28ae09281529453 0x53a502c1b31409) (w 0x7941254a2d81c2 0x28be07681548497 0x203a518c06f02a9 0x130a519c5270a42)))) (q (q (q (w 0x1314068801f007a 0x1a5c1c784b709c6 0x1464519805f03ca 0x27ee4fd889e946b) (w 0x272251bc1c9136d 0x151251ac217146a 0x19f41934a398392 0x160a51dc12909ae)) (q (w 0x1bd43524a3d8762 0x290633e84d6947f 0x902521c07902a5 0x19dc1914a4583e6) (w 0x26ce4d98302948f 0x53a524c3610605 0x48c4064a4b81ca 0x26663588998949b))) (q (q (w 0xe02527c3b10995 0x1e40aa4a51859a 0x203403c880494a7 0x295e07084c494ab) (w 0x213252cc0791489 0x6cc4034a5b8a42 0x14341ad892c94bb 0x298616687fc94bf)) (q (w 0xc6a531c1a70a91 0xcc43554a6585d2 0x29a625d84c494cf 0x1ab2535c2d106fd) (w 0x14843724a6d8662 0x1b2a538c6b114df 0x1dea539c5f906be 0xdc23bdc415127a))))) (q (q (q (q (w 0x2740b543718682 0xdf253ac331127b 0xb2c1c04a7785a2 0x29ee09884d894f3) (w 0x90a53ec32f0d55 0x10f42c04a7f80f2 0xe542654a818b06 0x117c22c85549507)) (q (w 0x2a1e0d8837e950b 0xe02544c4b7098d 0x2a361ad8a8b8376 0x15ba547c52f0dc9) (w 0x2a4e1828a918cf6 0x2a56337843b0cd1 0x2a5e1dd852f09b1 0x2a6626b86790b21))) (q (q (w 0x1a9a54dc6250dc1 0x158c2d14a9d8dde 0x137a54fc6970b56 0x14d426f4aa18a6e) (w 0x12dc2724aa3897a 0x1e403987ae954b 0x2aa61ca8584954f 0x1d2a555c55f0b25)) (q (w 0x170c355474b8f3a 0xbd41098316955b 0x11843214aaf84e6 0x2ace14b819a9563) (w 0x2ad6317863112cd 0x25b255bc6790b29 0x16dc355496d871e 0x2aee29788fc9573)))) (q (q (q (w 0xc6a55ec6730b21 0x125c2ae4abf8216 0x22a42e488e69583 0x2b162f786d69587) (w 0x156a563c6b10dc1 0x155a564c4910a6e 0x17c43654acb8a6a 0x2b3e1da85a6959b)) (q (w 0x2b4645f852f103d 0x2b4e0b4803102c9 0x1aaa56ac035098d 0xc6256bc6970b56) (w 0x11fc1f84ad98216 0x2adc26b4adb80ee 0x2b7e1da859495bb 0x22aa570c6230b39))) (q (q (w 0x168a571c8bb0776 0x42c2634ae580aa 0x2ba63128ac695cf 0xc6a575c691062d) (w 0x1a6c2d346918d22 0x2bbe25b8ae695db 0x1382384c7090015 0x1ac43644af18a6a)) (q (w 0x16a434d85a295e7 0xeec26b4af58ac6 0x165e1dd859695ef 0xc6a57cc27906e5) (w 0x18943284afb841e 0xf542024afd88fe 0x287e50f831a95ff 0x2c06007800d0281))))))) (q (q (q (q (q (q (w 0x193a581c6850989 0xb2c3dc4b058c4a 0x11fc3294b07859a 0x2c2e2af85949613) (w 0x16cc2024b0d8776 0x5409e4b0f8946 0x14642ab413d827e 0x2b861da8ae0827f)) (q (w 0x1b52588c5630b39 0x1ac43714b138aee 0x2c3e1ea8b0e962b 0x2c5e471835b0fed) (w 0x2c66457835b0fdd 0x161258dc131103d 0x50258ec6d50d12 0xa5c1094b1f85ee))) (q (q (w 0xe44824b21806e 0x2c860f18b20920b 0xbea119c1e50465 0x17b436042fb83ce) (w 0x19162f486448d83 0xf8a31fc5e90c7d 0x17a432043e3871e 0xf861c783e08c83)) (q (w 0xf7a2b2c3930ac9 0xe341d943df871e 0x8c60f282308767 0x190a11ac1e50469) (w 0x179c30e46438bd2 0x187e2f3861e8c3b 0x84a310c5e70c41 0x78c108421383c6)))) (q (q (q (w 0x8560f182148423 0x1aaa591c6990d49 0x17a45584b258d32 0x2c9e377894e9563) (w 0x181a304c5df0c11 0x177c30246078bbe 0x180e2ef86028c0b 0x12d2113c1dd044d)) (q (w 0xe141cf44b58712 0xf161c383c4873f 0xf1a1e4c3870791 0x76c0fe43c7870e) (w 0xe761c2839c83fb 0x158231ac5e10c69 0x76c0ff45618bc6 0x8060ed820083ff))) (q (q (w 0x2ae24c5c0891315 0x48c54b4ab98d2e 0x2ca60988328952f 0x2452557c27d155d) (w 0x14b422849158846 0x2ad62f08ab488a3 0x243a489c0191225 0x1c14005490f83b6)) (q (w 0x1bf637e800a8e0b 0x9b2005c7030015 0x1ce413647038e6e 0x9b639e826c8e6f) (w 0x105239cc75b0829 0x1d8420a473d8eba 0x1d763b184148eb7 0x12d220ac7650829))))) (q (q (q (q (w 0x1dbc25a47618eda 0x15863c28560896b 0x1ce2381c79b0e05 0x1e743b947398f36) (w 0x1d963ce87888ec7 0x1cda37ec79d0df9 0x1e7439e47378f3a 0x1ca63cc87288e7b)) (q (w 0x1d32398c7990e61 0x1e643aa474d8f32 0x1d863cc87608eab 0x9b2005c7930015) (w 0x1e4c3ad426d8f26 0x1c3e3c0870e8eb7 0x1d3a38bc7810e2d 0x1e043ab474f8f02))) (q (q (w 0x1dae3c0876a8eaf 0x1dfa3b6c7810eed 0x1e04382476f8f02 0x1d763c0875c8e0b) (w 0x1c8a396c7470e59 0x1d1c39a47238e8e 0x1c963a387248e6b 0x7a3a3c891003d)) (q (w 0xe4400f441d883a 0xe361c6801e8723 0x7a3b9c88f003d 0xe3c00f43838706) (w 0xe4e1c9801e871f 0x7a20cc419003d 0x212400f44238846 0x1dfe442801e8eef)))) (q (q (q (w 0x7a3c0c879003d 0x225400f4785913a 0x1e4e43e801e8f13 0x7a3ccc889003d) (w 0x220400f479b8f96 0x1f2e430801e8f3b 0x7a3d6c7ad003d 0x74213401f8fda)) (q (w 0x1fb64148426803b 0x109a009c013084d 0x20ec3f640198032 0x1d1e41d8746884f) (w 0x1dca2b2c1e90ac9 0x209c1c147739072 0xe4e0f483928707 0x1dda2b0c1e10ac1))) (q (q (w 0x20d43bf47779042 0x1e0641587808eff 0x1e223c2c8430f09 0x20bc3c94789907e) (w 0x1e6641b87988f27 0x1e723cdc7c30f35 0x208c3e5479d9062 0x1e963d287ac8f97)) (q (w 0x245200fc7e5003d 0x5448147ad8836 0x20a600689128fdb 0x2a4a424c67b0609) (w 0x7cc2ba486183e6 0x7cc4b9830090f3 0x12ec1d3839090fb 0x2002440c4c50996)))))) (q (q (q (q (q (w 0x275a442c35306aa 0x7c4444c2ef05da 0x101a447c3070606 0x224625185bf074a) (w 0x4c00c801d1131 0x2a44180489591d6 0x23ae0988324913b 0x240e30e829d0db1)) (q (w 0x1314265843d0d16 0xa3c10a4913924e 0x8b42dd898b04c6 0x2a4617b831a922b) (w 0x1dda549c3530701 0x2c22595c0f90212 0x1012584c2d10be2 0xdea596c4a30b9a))) (q (q (w 0xeec4354b2f86a6 0xef437f4b3190c6 0x2cce26a84d90966 0x2cd6438862510d5) (w 0xc6a59bc92b10e1 0xd6c3f44b39840e 0x240c36a4b3b86aa 0x2cf624885529207)) (q (w 0x24ec59fc4bb0719 0x10f44814b418996 0xd6c47b4b438986 0x2d1e1a988f6968b) (w 0x48440e4b498f42 0x2d361ca84c89697 0x2d3e5668677135d 0x169c5a8c6230dc5)))) (q (q (q (w 0x27d25a9c6890d5e 0x45c27249f58392 0x2d5e1a2838096ab 0xbd45acc03b062d) (w 0x1d241ce4aaf955e 0x15bc2b6873903ea 0x2d6e23d83f08e93 0x18725aec4770a95)) (q (w 0x7245284b5f8532 0x86c11089d696c3 0xec14c82128443 0x1b6434683170632) (w 0x2abc18c49d78dba 0x18c0614aaf85ea 0x2d9608d86fe96c7 0x157c312821f0b25))) (q (q (w 0x2da628e898696cf 0x2dae23884770829 0x1b6a066c0cd02dd 0xc7430e8b6d8d1a) (w 0x66c59080a10146 0x2dc634584e496df 0x2aaa5b9c0e902a9 0x4844904b75843e)) (q (w 0x177c2f0864e96ef 0x1d743c5860896f3 0x1b403287088c13 0xbc408d832496f7) (w 0x87410c87410e12 0x91412181f503de 0x2dfe179832496fb 0x2dec5be4b818236))))) (q (q (q (q (w 0x14742a24b7b9702 0x2e0e33e832496fb 0x1d125c2c6bd0db1 0x2dba1b1c36304da) (w 0x6cc3f087a30222 0x191c0d381bd038e 0x2c38a4745846e 0x2e1e07981250e2b)) (q (w 0x2a25bec50516f9 0x4840a94b89887e 0x15bc0fa839c9717 0x1d141bf4b8d8ada) (w 0x2e3e01f83b28e8b 0x13125c8c43d063a 0x14643724b938222 0x16525cac4e30d5e))) (q (q (w 0x2e662af8b97843e 0xe0a5cdc5270dcd 0x25e25cec0ff0226 0xf3c1ff4979822e) (w 0x146408b8920973f 0x2e8e26f84e51743 0x2d2e03c8b4b02a5 0x1c125d2c1130989)) (q (w 0x18942c84ba781c6 0x194a5d5c55f1753 0x11ec1f882450ad6 0x7245ab456b80f2) (w 0x87419347458e8a 0x2ebe08f8152975b 0x76c0f0856f1065 0x2d960928b649067)))) (q (q (q (w 0xc925aacb5502a5 0xb343a24bb18242 0x226c2f8856c8e8b 0x2ece1c2838b1106) (w 0x177c2f286cb11d9 0x2ede3588acc976b 0x1d2633986b30e91 0x238a5dcc1b3103d)) (q (w 0x1b225ddc69b16ce 0x6cc4094bbd8bca 0x53c4bc8784977f 0x131407080ff0226) (w 0x15ac5dd88af1772 0x23f24bcc4b711b2 0x11dc3a486c90a7e 0x17c42b5865308e2))) (q (q (w 0xbc433f456b96f2 0x2ee635a86cc8e93 0x25e42b58bbf06fd 0x25e63a28bb3059a) (w 0x22cc45f82cd0ad5 0x15ae3a28bb312f2 0x1d16314821b0b25 0x1b9a4bcc2a70dc5)) (q (w 0xce418f4bbb854e 0x1ce43c386069783 0x177c143842f1787 0x2f0e2ef8bc2978b) (w 0x291c4bc4bc7850e 0x1c0c3a14a478546 0x2f2e01685749793 0x12143b3c7390ecd)))))))) (q (q (q (q (q (q (q (w 0x1cf41c58b8c979b 0x2f3e24287690e96 0x15d433d82390645 0xf4426f4bd18ada) (w 0xa1c3034bd38d36 0x8e4178832297ab 0xe2c3c385730e06 0x2f0c3038825070a)) (q (w 0x1c243a84bd78bbe 0xe761c2802d073a 0x178c1c581f513a9 0x20cc1ce856d0aea) (w 0x1474063812517ae 0x2f3c2f18b8c873b 0x1da43a5876517aa 0x10bc5e84485890a))) (q (q (w 0x1d2e1f284850856 0x11e40aa839d02a5 0x1d2c03982c30576 0x15ac1f284490a3a) (w 0xaee0e485450a96 0xb0e1c38385141d 0x12145e2842b17a1 0x15ba242c877073b)) (q (w 0x7ac20a874b8bc6 0xd141cd8bc10e12 0x494419837b17a2 0x54c5e280e1018e) (w 0x1e423982c302aa 0x15ac11b8143090a 0xaec165851d0892 0xaee0e4854b0a8a)))) (q (q (q (w 0x1652242c6350dc5 0x48440f47658cf6 0x275615183289067 0x259a5dec5df1779) (w 0x188c3368893107a 0xadc1a586f30dc6 0xa1435889790d86 0x147436485ef0bfa)) (q (w 0x15ac29e86b1125a 0x152c224846b177a 0x2ef61a58bb8907b 0x1b225e7c3c9141d) (w 0x2f462fe842b142e 0x3ca2b4c5690cfd 0x72441e47158e2a 0x165215dca390576))) (q (q (w 0x157c2b74a398096 0x54c063870897b3 0x2f6e11e81f502aa 0x15ca51cc0491471) (w 0x15b25eec1f5005a 0x7d45e54bdf8abe 0x2f86236875e9797 0x2f8e21884350ae9)) (q (w 0x1bfc3ba80e30a29 0x1b625f2c75f0eb6 0x2f1a5f3c31d0d1a 0x1e3c2424be9886a) (w 0x2f6433985e30e7a 0x2992242cbe30ade 0x55419180e10672 0x29960f5823d0472))))) (q (q (q (q (w 0x13b42928be9090a 0xaec2b582370286 0x1e325f5c2b90392 0x2fb62ef8bd50e82) (w 0x2fbe2f285e10dc1 0x29925f8c34506f5 0x29960e482370286 0x1b925f4cb6917d1)) (q (w 0x2fa42b78bf38ce6 0x2fa422586e697d3 0x2fac532c54914ca 0x2fa60e482bb0ad6) (w 0xfbc31a855f1719 0x1d3435c804b0dc6 0x1d7c4b38be50f1e 0x1ae4372474d8e7a))) (q (q (w 0x104c5eb856c971b 0x103c1c2838b0816 0x15ac15c82c117d2 0x2f961e8859c97af) (w 0x1b525f4c55f1471 0x112c3704beb8bde 0x1d2a5fac5250a92 0xa14365474b8bbe)) (q (w 0x31c5c34bf78bfe 0x8f40fa815302aa 0x1214363837a970f 0xbf40e48bf5170e) (w 0x1ac44bc850d0a06 0x2fe625b8b92970f 0x4445a64bfb8fd6 0x7843f18573096e)))) (q (q (q (w 0x285c36541db83b6 0x2fec0ed8b8683c3 0x31c38a41db8a1a 0x285e01f838c8fc7) (w 0xdea5c3cbf90fc1 0x76c5eb4bfb8696 0x5ba0edc56b0576 0x11f41f8416f8e42)) (q (w 0x17fc4f38bf68577 0x12dc52b814e8e43 0x279c090881293cf 0x2fde0328a2a97af) (w 0x76e0ed8bbf17ad 0x1dfa5dfc02b0481 0x2f5e009801d0032 0x2ff60fa806d0489))) (q (q (w 0x23f20edc1db06fd 0x7240ed4bff8a32 0x285e0f18a1683b7 0x45c600c51909c1) (w 0x30061da8c009807 0x1b8a602c5250dc9 0x741c74c078d72 0x302e0e4837e9813)) (q (w 0x1052606c7970c69 0x31c3f1870916fa 0x20f428e8bc48fc7 0x15cc33986e50a7e) (w 0x1f8c0fa8bfd1796 0xfc4025844708e6 0x384265839507da 0x227c03c815302aa)))))) (q (q (q (q (q (w 0x21ec416856b05fa 0x1f8e0ed88b3116e 0x2f1615c82c10e7d 0x2fd43ae8bfb06fe) (w 0x2f2e35885090a06 0x7d40a9874d02a9 0xae45e38485047a 0xdac5e041f58582)) (q (w 0x1fc40f5823d8222 0x7d2242c50b17c6 0x299429f84ed0a4a 0x22fc242837f1796) (w 0x20b411b81431796 0xdfa0fac8b710f6 0x76c4598545107a 0xdfc165839c890b))) (q (q (w 0x152c224851d090a 0x21ec2b581f50a8a 0x1f8c1f281db1166 0x4c00c879283eb) (w 0x203a1cec8b9003a 0x76e0ed81f50366 0x7d603c853f07e1 0x282a242c46d0a91)) (q (w 0x1e41f8456b80f2 0x259c2fe86c88e9b 0x14741bf82b90582 0x1f8e5de86b10a4a) (w 0x2e344b3483d8dca 0x299635e86da9417 0x53a5dec7110159 0x1a2c2614bc78242)))) (q (q (q (w 0x2ff61cd83ec9797 0x902607c55f0ae5 0x12dc5e94c11843e 0x304e1e8840497a7) (w 0x305624684991129 0x4ec60bc0ff0989 0x12dc27184df00ba 0xca260cc1430d32)) (q (w 0x16c44528c1b843e 0x243445786e91646 0x8dc52a812100f2 0x16c43554a5583b6) (w 0x137c02e813a983b 0x30640ed4c1f89c6 0x308628685449833 0x1b32611c0130765))) (q (q (w 0x1d72612c50d06b6 0x1f8a613c5250a3a 0x2f6c12041f583ea 0xdfa3f1cb7b17ee) (w 0x14743af4b7b8572 0x2da43af4bdb8a4a 0x2d945ed8a2108da 0x30a6194839b072e)) (q (w 0x30a4615c47307e1 0x30a43f184149853 0x1f8e4e485250a3a 0x1d7a614cb6502a5) (w 0x30a45ed8b69090a 0x2f3a614c39b072e 0x30ac2928bdb0eaa 0x1f8c10e8c29043e))))) (q (q (q (q (w 0x2f6e31186e6979f 0x30ae1bf82b70cde 0x30b631b89930b49 0x25c2617c4b70985) (w 0x16c45914c3181c2 0x283c1da8b549867 0x12dc617880d072a 0x29545c581db0d32)) (q (w 0x2d564cf88aa94ab 0x2e2c40d4c3580f2 0x15225c5ca55186a 0x2e2c23d8c358a32) (w 0x295652a8b551832 0x152223cc4790a95 0x78c18b447d88fa 0x1a3c2d14b8b83ce))) (q (q (w 0xf7427244e989d2 0x444089801e9833 0x30e608887e0986f 0x20f252ac1c914a9) (w 0xf4c604483d8d62 0x267c40d4c098796 0x1ba452f881e9877 0x2d861ad8b6094bf)) (q (w 0x297e5c38a5f1875 0x239c00e80190f11 0x30ee4cf87fc970f 0x248261ec35b06f5) (w 0x31060908c3f8a4e 0x24ca52fc1db14be 0x1acc3644c43896e 0x311e1ac8380988b)))) (q (q (q (w 0x30da624c0830809 0x27cc2134c3781fe 0x312e1c9838f03ce 0x168c2ce82b30461) (w 0x313e61a84de989b 0x314604184a70809 0x12b620289770959 0x12b6256845b0809)) (q (w 0xff22b2c5eb0ac9 0x131a629c405006a 0x12043294c5581fe 0x31661a28a5098af) (w 0x8fa5accb590631 0x31541c74c5b843e 0x310c25b83d307e6 0x138408b832898bb))) (q (q (w 0x2b161a28ac498bf 0x12dc41f8c5d1745 0x297c35285c9133e 0x29560ed8a550d32) (w 0x15bc55582390c9d 0x2e8e25f839094bf 0x1b9252ac1c914a9 0x30a40e486b103ea)) (q (w 0x72445b887b105a 0x2954459889f00f2 0x15242358c2a83eb 0x22dc43d882d179e) (w 0x1ba40e488b300f2 0x227c0ed81f5117e 0x87c3f141f594aa 0x76c0fa85b1116a))))))) (q (q (q (q (q (q (w 0x72445b887b105a 0x2954459889f00f2 0x7d652a81c91342 0xe723f1c6f50d51) (w 0x105425c83a1088a 0x142428184c50996 0xe725e7c8b710f6 0x12ec25c8391079e)) (q (w 0x2e6445a4c29905e 0x1d4c02983c5185a 0x1114246873d080a 0x1e4c1ce8c290082) (w 0x12ec25c83a1074e 0x140c26284cb0d0a 0xf9445b887b0a12 0x21ec4168111107a))) (q (q (w 0x30943f881f5116e 0x29540e488b30d62 0x1bd458186a4907b 0x30943f88111107a) (w 0x22fc0ed853d0d62 0x311420a483d94aa 0x21ec0888bcf16ba 0x20b43a087f10be2)) (q (w 0x164c3138629116e 0x157c10f834b06b2 0x22ec45a8b6114a2 0x76c41e85c90b6e) (w 0x22cc45f81f50392 0xc44262482d94aa 0x1ab434086850db2 0xadc1bf483d8d4a)))) (q (q (q (w 0x76c374883c96bb 0x29540e489a1105a 0x22ec5b388b4905b 0x7d441685c90b6e) (w 0x76e52a88b303b6 0x297a0fac121101d 0x2c0a416c55f0c4a 0x190a41ec6ab0222)) (q (w 0x1d415d49a188ba 0x297e4ea837e8577 0x89a5b0c4f10cfd 0x10f41d94bcf8e62) (w 0x30ae1dc83ea9853 0xb4a616c04d0789 0x88c1914bc99792 0x3186112832698bb))) (q (q (w 0x1cfc39d870516ca 0x112c223859098c7 0xe141c5856c98cb 0xe141f5887698cf) (w 0xb1c1c04c69870e 0x31ae29e86f2858f 0xf82636c3550d95 0x84a2cdc59b08c2)) (q (w 0x4cc1134c6f874a 0x31ce2be84c898e3 0x193263ac48b0ab5 0x1bac3544c778c4a) (w 0x31ee22f83e298f3 0x1b5263ec5f10c9d 0x182c36a4c7f8dda 0x320e2f785869903))))) (q (q (q (q (w 0x15b2572c05315c9 0x22c0b54c858bde 0x322637486a8990f 0xf82645c0870721) (w 0x323627284e308be 0x1642647c699097e 0x2622648c6270772 0x4e40b44c938a4e)) (q (w 0xfc2bd8212992b 0x594028816a992f 0x31be1d38c6e9933 0xc6c64dca1f0425) (w 0x18b435c8966993b 0x134c37386e5089e 0x183c1068580993f 0x328e2f88af29943))) (q (q (w 0x32962ce8a350b3d 0x6e4653c5230a91 0x32ae2b185809953 0x15fa656c5bd0d4d) (w 0x132a657c5ab0ac6 0x3fc3bb4cb198de 0x1ba46564cb38226 0x16ac2b18ca4995b)) (q (w 0x4a426a4cb58d2e 0x32e631586e0996f 0x1c2265dc28b1785 0x1054599811d024e) (w 0x114422b4b338ebe 0x115e31583b708a3 0x32b630589371959 0x130a65eca1f192d)))) (q (q (q (w 0x32c418d4cbf874a 0x330e25186709983 0xc8a662c4a30ab5 0x1bea0eec1dd03be) (w 0x1a520efc389070e 0xd545a74cc78ac6 0x130c01e84c49993 0x3336075814e9997)) (q (w 0x21ea667c1c9029d 0x34c1c14cd183be 0x33560ae855699a7 0xe2466bc2eb0cfd) (w 0x336e3588cd98716 0x337626b81311011 0x1314669c10919a5 0x3386251855299bf))) (q (q (w 0x130c069803d0229 0x132a671c4fd098a 0x278a672c10f074e 0x20224f1c385070e) (w 0x43c6714ce78242 0x34c5ce8cd30706 0xdea669c4fd098a 0x33a61a98ce38386)) (q (w 0x220a675cbf10db5 0xe142f7860b0ada 0x13fc37686d50716 0xe241c38cdc89ff) (w 0x11ac2528c6899bb 0x33be254855899db 0x2d45de4cf18dda 0x54c0d083590e6e)))))) (q (q (q (q (q (w 0xdfc1bd8bfb13aa 0x1c4458825081e 0x24ba05ac1210362 0x20220d0c389070e) (w 0x21ea05ac16d016a 0xf342ce492f99ba 0x2ef62b9888293ab 0x33ce1958209063d)) (q (w 0x33d61c483871369 0x1cdc0c683490fd5 0x25c38880bd0182 0x11ac05b87ab015a) (w 0x222c412840f0a92 0xdec14282b7000e 0x5b40d282a50156 0x1512055c1b906fe))) (q (q (w 0x1cdc1a583490a2a 0xb2c05687110ec6 0xa1415280ab108e 0x103c1bd837f034a) (w 0x102c003888b104a 0x149c0dc816d0826 0x12dc66f40ab9012 0x2de052891a815b)) (q (w 0x15520c6c1d102e5 0x24ba0d2c5370916 0xe1c26b40ad815a 0x18c1f642a58712) (w 0x167a207c385070e 0x4c1c14247848e 0x1c462488413803a 0x303a3b1c8f71011)))) (q (q (q (w 0x68443d4cdf83e6 0x50626681408343 0x33de1c2838707d9 0x84267cc69b09c9) (w 0xe942654cfb8532 0x251634d894499fb 0x2e5e1c58387172d 0x15ca388c49d0e21)) (q (w 0x131a67fc38b070a 0x33fc4414d01874a 0x340e1e8840299ff 0x19fa682c1b30a89) (w 0x341e1c583890d5e 0xe0a684cba9110d 0x1f22685c0d3021e 0x2ec44044d0d816a))) (q (q (w 0x344642f82eb1a1f 0x344e44d80ad1a19 0x33fe0f5820919fd 0xdac18c831d0672) (w 0x345606d80d30d3e 0x2ef268bc69b1a11 0xce40f58bbd8412 0x5d41a08319063a)) (q (w 0x34c34f838b070a 0x344c0568d1501b6 0x158c4d840db99a6 0x1f2406d8d1082eb) (w 0x12dc66840db815a 0xc7410383389a27 0x217a68acb9d0632 0xd0c1a08d15133a))))) (q (q (q (q (w 0x1a7c669817b02ee 0x2b406d83830f92 0x5de68984c481b7 0x1f2406d87eb1a16) (w 0x246436c40db815a 0x342e25b8cca9233 0x344e1c18cf510f6 0x1bac665868b1231)) (q (w 0x344c43f49198706 0xcc422a49199232 0x2d661978b589a27 0x36c44b8cd31231) (w 0x138c22f84e49233 0x346e34c84e29a33 0x131268ec32f0631 0x2ec206ec0d301ba))) (q (q (w 0x16dc4fb4d1f85d6 0x37606e89189a43 0x24664438b97108d 0x37444d890d1011) (w 0xbac42f490d90fe 0x6e42a24d238cfe 0x349e165837e9a4b 0x25da694c21f1359)) (q (w 0x1642695c3d10b6e 0x1c42696c8870c46 0x2e5c4434711911a 0x221c56b8bb2972f) (w 0x34be44d86b11222 0x1a92698c6ef0d51 0x154a699c6970b62 0x1c445ff8d358dde)))) (q (q (q (w 0x34e62d589f69a6f 0xb341bf81b11011 0x336c42f832d108e 0x1f2469b88931a5e) (w 0x226c669890d015a 0x2b606d889701ba 0x138a06dc4b709bd 0x187206ec4df00ba)) (q (w 0xf64270490d887a 0x1a6425b80dc87b3 0x2ea65d4889299a7 0x34be1c583870dd2) (w 0x167411784630c85 0x12f400c4d378b46 0x25dc27284e108b6 0x14c02d8699080a))) (q (q (w 0x34f637786a49a77 0x138469b8d3f8d32 0x1a641ee85a300b6 0x350e30585809a83) (w 0x8426a2c05b09c9 0x351e2c1861b8c36 0x35261c4838709a5 0x16026a5c6b11221)) (q (w 0x14642a9430f861e 0x1a142bb86a49a9b 0xeca6a7c9270996 0x626a8c60b0c22) (w 0x157427d845b093a 0x18942cc4d538aae 0x166610f838b070e 0x21ea6aac3a50afd))))))))) (q (q (q (q (q (q (q (q (w 0x38466e8d5792e2 0x252a6acc7c9199e 0x16544434d5b896e 0x1f246738d589abb) (w 0x356608284c499cf 0x13ec0b94d5f896e 0x35864f1887689f7 0x1b626b1c48d080d)) (q (w 0x13f42624d658d16 0x35a60ef81da9acf 0x35ae0ef8c2f10f5 0xc726b6c2e90d29) (w 0x26c212bc31904ae 0x2ac6734d6f8d06 0x5ce00a81728157 0x13fc34d8d091125))) (q (q (w 0x13ec1c5838701ba 0x5ce0b984fd002a 0x224c25b8d1701b9 0x21fc1c583870dda) (w 0x1a2c06e44ff90f6 0x63c36c4ce78d02 0x5cc67384ff0aae 0x2ac43f8cdd10f6)) (q (w 0x6c40d14173815a 0x5cc28c88090242 0x354a0b6c16d0f92 0x357c27d41738dda) (w 0x5cc5d441a3802a 0xe2c4468387031a 0x13841ee8887002a 0x3844cb41738272)))) (q (q (q (w 0x35646b3885f0fd6 0x68c0b984fd1276 0x2b466e887b02da 0x348a0b6c0ab10fe) (w 0xe2c1c486b11276 0xdea0b9c4fd1136 0x5cc68641a38376 0x11ac63441739136)) (q (w 0x13f65ff84e089f7 0x266a27fc13907a6 0x42c082885f1676 0x2d43e48ba981c2) (w 0xcac658831c9a13 0xd0c1a0892b10be 0x5ac404817904e6 0x21c27f887b1a12))) (q (q (w 0x226c05a87c9031a 0x21fc0b68173002a 0x21ea1a1c0ad0156 0xa9608b8139054a) (w 0xa942078ba902c5 0x2d43e48015031a 0x226c0b9834310ee 0x2ac43f80ad02da)) (q (w 0x2b60d8837a8157 0x202449d84b70341 0x1bb447e889a816b 0x5b62aa855d0a32) (w 0x13ea0b9c0190e21 0x42c67e418d8946 0xa965e388088343 0xd0e2d485c11231))))) (q (q (q (q (w 0x104a207c4b71289 0x6fc1c044138032 0x1244446817289f7 0x104e446841282e7) (w 0x187a1ecc13907b1 0x12ec68044ff853e 0x5dc05a87c88e23 0x1fac0dd82a4816b)) (q (w 0x38408581110f92 0x12740b640b5816a 0x1eac1688378854b 0x14d429b84129753) (w 0x155428c84d310f6 0xe241c38ba919da 0x65c0ca8345087e 0x2ea605581050996))) (q (q (w 0x2ea45e3cd0f0f91 0x2ea605a885f05d6 0x69c0e98a6b0f55 0x7445e34ba99752) (w 0x14d4269887a978f 0x336435785010a32 0x12e40558389070e 0x2f1c152816d02e6)) (q (w 0x224c05a885f05d6 0xd4c3b1416d9752 0x2d442f816d0fd6 0xd1468386da82db) (w 0x1b520b9c2eb1336 0x10e421d84c30d16 0x1d8e1ac8a02854b 0x24a2501c5b1172d)))) (q (q (q (w 0x11fc3284b978252 0xa7430f447f85a2 0x2f1e2dc86aa9753 0x18941c583870b21) (w 0x342634b888719db 0x34360b689e310fd 0x21dc2e785b71231 0xcbc4b449199a1a)) (q (w 0x1f2419886a69a1b 0x342648c81df1a12 0x1a9434b8599110d 0x166668488471232) (w 0x21ea684c2cd0ca1 0x24642cc8d0f9646 0x246669788868b33 0x335e42f86b119ad))) (q (q (w 0x191c0b686c30de9 0x34ec6264d178b32 0x211c52a8563153e 0x5b443f888d065a) (w 0x16dc43d83d10d32 0x2f4c5d0894494ab 0x348e66e887b096e 0x168a25fc4bf1289)) (q (w 0xf4434c8c4d1a76 0x348c48c4d2f8b6e 0x166668b889b0b32 0x16640b68d6110fd) (w 0x246608b83248b33 0x221c10f8a271011 0x1f241968a55108e 0x224c2e48a7d0d56)))))) (q (q (q (q (q (w 0x295634c84cd0b32 0x2c8c3748cdb1135 0x224c2e48a5510be 0x211a497c92f0b32) (w 0x166444985cb1406 0x336e66d885e94ab 0x226c52a869914fa 0x345e2cc88930dd2)) (q (w 0x21fc68b8cf510f5 0x29543528d1782da 0x272e10f89ca9a47 0x21fc6918697110e) (w 0x1ab4198884702da 0x345c6878a551a2e 0x77c3e44a5594aa 0x343e6878d1794aa))) (q (q (w 0x21ec52a83331649 0x1c5c0794d239a2e 0xdfc0aa835b178a 0x222c4128bfb06f6) (w 0x348c17e8009000a 0x343c374889b0392 0x5b443f85991126 0x24bc43b8079046e)) (q (w 0x224c5018a550f92 0x335c44d40098b32 0x2c8c59286e9065a 0x345c43d838b0712) (w 0x224c00488470b96 0x20945e440098b32 0x2fc468a40f39116 0x50c4048bb105d2)))) (q (q (q (w 0x5b443f81c90012 0x45c61f88088b33 0x16641c182f701be 0x5b443f80ab173a) (w 0x340443b40df896e 0x33fc4238d690586 0x166625b816d10fe 0x21dc63783d30805)) (q (w 0x35a41618343041a 0x37c0b6887f108e 0x3840aa8063177a 0xe2c1c281eb0b32) (w 0x16660b6887f0392 0x104c28c8ce70a01 0x1014235848d0a92 0xf4c2e6808912ee))) (q (q (w 0x12dc0b6887f0156 0x19b42da8d2c8157 0x181c3618c6b0ce2 0x7f4170872d0f1a) (w 0x17bc23587ab0516 0x15b463482bb0ae6 0xe1400283871106 0x5b443f840b0716)) (q (w 0x8dc17e86470012 0x8b46ae400990ee 0x1eac1708261042e 0xd0c67b82bb00c6) (w 0xe1c05588770012 0x21fc0e4838b070a 0x262cc80df02da 0x2ae43b83a51ad5))))) (q (q (q (q (w 0x244238d690586 0x3444668816d10fe 0x37e070899a8013 0x2aa15dc3a5185d) (w 0x21fc004889313c6 0x120461a40ab82da 0x1c3c08b807d09c2 0x6f4395814f02aa)) (q (w 0x2e743f581fd07a6 0x5cc42f8bf903b6 0x21dc003800501c2 0x319c2fa85ef13c6) (w 0x15cc5d981df10f6 0xe141c5816d10fe 0x2ac44180091126 0xe941fe400582ee))) (q (q (w 0x2631d8668800f 0x2712055c1c31525 0xf342024173856e 0x77e08489a482ef) (w 0x137a161c10b12e1 0x2d466d434387c2 0x17bc63343859136 0x3ce14180f28817)) (q (w 0xd14209cc311335 0x341c36d8cdd10f6 0x102e205838505d6 0x220c20582c310bd) (w 0x337443d80050f92 0xa8c11c80f2800b 0x33ac4d681cb06f2 0x1b6c35c83450602)))) (q (q (q (w 0x217c1758cd91a0e 0x182c0b6887f016a 0x2d61c280051126 0x2d44f182bb10ed) (w 0x21ec002816d10fe 0x12f4271400599ba 0x3ce347857e816b 0x5b62c18cfb0afd)) (q (w 0x128c20343858d1e 0x166607c87108817 0x258a388c9df0db5 0x1ba4353472d8dda) (w 0xd401e81668d4f 0x1eae20d85388f1b 0x1f2610480f70635 0x842404c09d02d1))) (q (q (w 0xd541bd4825852e 0x24be49183269117 0x138427183dd1745 0xac432149a58d36) (w 0x82417a8316938b 0x118402a83e293bf 0x842501c3fd080e 0x15fc14a8a55807e)) (q (w 0x258c36a86890b02 0x1e8a5cec6e90c16 0x26f25d1c1cb0372 0x27bc53249bd8392) (w 0x743cd4a6584fe 0x2ece3ec80130032 0x2ef624584970031 0x2e1a5e4c129131d))))))) (q (q (q (q (q (q (w 0xc0a5c3c8e70026 0x1a3c4a548899112 0x319e290898e987f 0x1352634c52f131d) (w 0x1e45024c6f8a42 0x2ce60898b38940b 0x15ba668c12318d1 0x1d543c84cd78bde)) (q (w 0x12a40ea80c099b3 0x251e4a384d499b7 0xc6a67bc07302a9 0x14645e94cfb8d26) (w 0x341e1068a2499ff 0x2f92687c4b71a01 0x10cc1f54be58ac6 0x34463ad84b48867))) (q (q (w 0xf7a68ac32f0d51 0x168a68bc59f08c2 0x15fa691c22d07aa 0x1a5c60e4d2d8876) (w 0x260e1a28982983b 0x34ee220829f0c39 0x13224ffc3bb13fd 0x3845414d538d16)) (q (w 0x358604e81629abb 0x15726b4cd650989 0xd4c1804d6b88b6 0x35ce21685149ae3) (w 0x2fd422386751369 0x12fe09b84be97eb 0x19a4338845d0c89 0x35d625b89308ce3)))) (q (q (q (w 0x1582677c1d519dd 0x110427f438b8716 0x158625b8d1a89ff 0x331a652c6971949) (w 0x1ba46564d1b8d2e 0x1f2619587c8995b 0x1fb2647c015191d 0x3448a47ed883e)) (q (w 0x2d060858b40922b 0x349a304c5df0c11 0x1a045a94d77838a 0x1c86141872096a7) (w 0x330222bc52d08ad 0x1a0c2d24cc1943e 0xbdc3e445a18b42 0x1f2625d8c168b4b))) (q (q (w 0x2e7248ac0891229 0x10b45e84b9d8b7a 0x115e237845697a3 0x305e42d80891131) (w 0x2e9a6bcc1f312b5 0x31ca074c1dd01d2 0x1b6436e8be70d16 0x4444928974974f)) (q (w 0x34ee69d819a9af7 0xc9a6bec1fb0609 0x3c0bc4d7f843e 0x5e659082130332) (w 0x1b720ccc6bb12e9 0x87c5864213887a 0x2b9c65e8abe9b03 0x42c35486850d0e))))) (q (q (q (q (w 0x87c4974cbd865e 0x3616252855c9b07 0x361e259811d09ad 0xcec1914d898776) (w 0x285650a85929b17 0xeec2c84d8d854e 0x2d326c8c55f1b1f 0x364e26983eb095e)) (q (w 0x26826cac12902a1 0x234c5eb4d978562 0x184c1b486dc97af 0x366e08e84d49b33) (w 0xc9a6cec96d0989 0x8026cfc12d05e6 0x41c64342018506 0x4dc07b8164990f))) (q (q (w 0x42c64d8abe9b43 0x17c428686ce9937 0x36960988c689b47 0x1f826d3c5f10ae9) (w 0x1e820e0c7a30382 0x6de0e081ad036e 0x19420e0cd6b0aad 0x32e26b5c2a30556)) (q (w 0x13c425a4cb98cea 0xb1e0e282c6896b 0xc9419180490269 0x16c02f84e09b53) (w 0x14402a84e09b57 0x1a6c1e88aa29b5b 0x1adc29486e09b5f 0x36ce48f86e29b63)))) (q (q (q (w 0x259a6dac759078d 0x36de0ee85290a5a 0x36e624f84930025 0x48c6ddc1b102a5) (w 0x152421685449b7b 0x370637486a49b7f 0x77455a4dc38d32 0x223e0ee888e956b)) (q (w 0x1be2110c1dd0441 0x77400546f983ba 0x1bf60ee86fc8017 0x1bfa384c1dd0e11) (w 0x77438246ff83ba 0x1cfe0ee873e8e0b 0x1cea3a0c1dd0e81 0x774381473b83ba))) (q (q (w 0x1cde0ee87368e07 0x282a136c1dd04d9 0x7744b34a0b83ba 0x2f160ee8bc492cf) (w 0x1c521b1c1dd06c5 0x7745f6471583ba 0x2d960ee8b6497db 0x327a631c1dd18c5)) (q (w 0x7745994c9f83ba 0x7760ee88889667 0x1dda444c46d12cd 0x1a646444dc581fa) (w 0x37266af87f69b8f 0x372e4b383970ad9 0x37363828733044d 0x35cc3adc75b0ee9)))))) (q (q (q (q (q (w 0x22cc0ba88b48eeb 0x16b45f24175913e 0x35ce0dc837a97cb 0x21326e7c7050e7d) (w 0x9726e8c8b303e6 0x119c05e4dd3812e 0x375630982970cd6 0x375e14c828f0cd5)) (q (w 0x1f603e86f90e19 0x1c360ff87050e55 0x19426ecc52d0dcd 0x643ce4ddb88f6) (w 0x3776463801d0026 0xfaa6efc7090829 0xc126f0c46d076e 0xa740cd4de383e6))) (q (q (w 0x36b40b1429f853e 0x1dc42884de58272 0xf8427045118e72 0xac3864739934a) (w 0x1932386c3010606 0x379e31586e10892 0x37a629683b709a5 0x37ae137827906dd)) (q (w 0x168a6f6c1f70601 0x37be34d822d07ba 0x132a6f8c2a70c69 0xffa6f9c3a70212) (w 0xc61d384cb0062 0x912567c217159d 0x17b436b4df583e6 0x2b3c53f46d78bce)))) (q (q (q (w 0x2b3e2f585e913fa 0x17ac2f385ad1aa9 0x17a412982469aab 0x17c2ce42478bd6) (w 0x17ac2f48df78b3e 0x37ee03c8d949bf3 0x234a6fec6d711dd 0x87c5134dff8b02)) (q (w 0x380e29388189c03 0x90a702c62518f9 0x14ac55a4e07843e 0x2aa2704c6e311fa) (w 0x179c12283f103d6 0x1a645564aa98bd6 0x334c25b83429c17 0x17e44b343438d32))) (q (q (w 0x17b42f386d48bf3 0x3e409b81649c1b 0x384608b8c1a9c1f 0x2772709c3b51755) (w 0x32f435649dd843e 0x38560398242997b 0x259a70bc4810ca1 0x42c49e4e1989da)) (q (w 0x386e6d28818927b 0x206270ec3b50b41 0x1c246da4e1f8a5e 0x388670d88b89b6b) (w 0x23ba554c0791551 0x7cc4374e238db6 0x389e0f585809c4b 0x15fa714cbe51151))))) (q (q (q (q (w 0x9d452ac58114aa 0x1352715c5eb0bce 0x6ac1bf4e2d825a 0x38c655d88189c5f) (w 0x37e62cf8df90461 0x1464719c1a70aa9 0x23bc15b88fd06fe 0x179c25486670dda)) (q (w 0x9d417182e50bd2 0x6e440c4e3584f6 0x38e609889209c6f 0x34c1c74e3b8a42) (w 0x14845e44e3d807a 0x39064e688189c7f 0x38d44638e43856e 0x39160d588189c6b))) (q (q (w 0xadc723ca871031 0xd141aa8dfc9c93 0x392e15b83789bfb 0x69c2ac8e41118d) (w 0x23bc47e837f0a32 0x199472583450dae 0x9d41728e350cc6 0x206236bc2b704f6)) (q (w 0x27241bf8329033e 0x1bea71ac2b7042e 0x3882720c1291706 0x17a471a859f0d36) (w 0xd547114e218bd6 0xd142f385ed1c47 0xf7472088b89c6b 0x3ec081838f0fb2)))) (q (q (q (w 0x3ee1da883b021a 0xc7c07d8e450ff5 0x91c2d38e3510de 0x96c12685eb0bd2) (w 0x38841bc834506fe 0x21ba07dc2b70dae 0x94c34383171c46 0x96c1bc834501f6)) (q (w 0xadc2f385ed1c42 0x31744b340fb8dae 0x1adc217828d18ca 0x194460386770ce6) (w 0x17743128911160a 0x3ec46e82b7111a 0x9362688328848f 0x15ba129c02b03f9))) (q (q (w 0x206212dc289051a 0x239c17087b7036a 0xde415b837f048e 0xd541bc46d7856e) (w 0xd1c1a887409077 0x388e48088f89c43 0xde2722c1211031 0x40c1b94e4d9c6a)) (q (w 0x22e2727c3170636 0x2642024e51896e 0x28862908a209ca7 0x161c4698aef1c49) (w 0x9141f681eb072a 0xadc62d4aef8bce 0x37fa62dc0fb11ba 0x316c0f5823b1616)))))))) (q (q (q (q (q (q (q (w 0xadc2f585e715de 0x8ee45480fb11ba 0x384411d83b509f9 0x3ec46e8e490fb2) (w 0x22e454788188477 0x1bb447786b10476 0x17a42f384a90cce 0x9d417182e5118e)) (q (w 0x8ee36b885704f6 0x1d9610f87650645 0x113c1e287090eb1 0x10c01282f309a2) (w 0x1d9411f83290dc6 0x87c47e8e070646 0x23bc11d83e50d62 0xb8c25486670dda))) (q (q (w 0x9d417285e90bce 0x1b5c42b88c704f6 0x223415b80fb11ba 0x4cc56e423b9c86) (w 0x6c440c42758786 0x1b5e34383168ccf 0x27223acc5191391 0x215c28c8add843e)) (q (w 0x198c33282e10ab6 0x6d446388e70f6e 0xdfc4e68247034e 0x237411d82b706f2) (w 0x206207dc81901f6 0x272211dc7d919a2 0x91e10f8765049a 0x1e5a126c05f1a89)))) (q (q (q (w 0x18a44b346658e82 0x2c2e17f838095df 0x316e2f585e70b01 0x23ba6a2c6971bf1) (w 0x37e62f385ed0daa 0x35126ffc1f317b1 0x9ee2f5827b0bd2 0x38ac46985f11bfd)) (q (w 0x2e5c59188b89a8b 0xcb443783310fb2 0x215c6a2886e9c4b 0x38944cf88569a8b) (w 0x17a407d866911ce 0xcbc3ec86670bce 0x389413d88dd1a8a 0x3ec33488e71bf2))) (q (q (w 0x1b2a6a2c5e70bd2 0x35143564df98d62 0x18940948a989a8b 0x262446e4a998776) (w 0x17ac2f48ca51c4b 0x390e29086e911ce 0x1bac4638b251172 0x27744694e499a8a)) (q (w 0x215c715886f059a 0x239c7248331065e 0x231c65288dd0dd2 0x17ac2f48d450dd6) (w 0x1bac72188c69cab 0xb244b34e439a8a 0x215c62d81da9caf 0x1bac463832d0612))))) (q (q (q (q (w 0x12dc34a8e550fb2 0x17ac2f68e431172 0x390e6a28e490d42 0x38d4724cd731031) (w 0x1bac4638e4310de 0x23f44774e439a8a 0x2c9445c85211c86 0x215c694886e9cab)) (q (w 0x237472a8331065e 0x39562f585e9194a 0x1a5c72ccd4b11b9 0x395446386ef11ce) (w 0x396e72188ef1a8a 0x21bc72ec355176d 0x1bbc4738e5b14fa 0x390c4778e55118e))) (q (q (w 0x299c7154e559a8a 0x396c53e8e5511a6 0x396e1dd8a289cab 0x231c377891111cd) (w 0x1a6446e88b914de 0x351435886ab0d2e 0x279272fce4311de 0x76a730c86f06aa)) (q (w 0x1f64196885714de 0x23bc3588e5f1caa 0xd547244e559c86 0x23bc2b38e5510de) (w 0x29bc7284e559c86 0x1a842f683090d2a 0x23bc3588d451cbe 0x234c62d85eb1c86)))) (q (q (q (w 0x316c0f58e611caa 0x390c4778e5511a6 0x23741668e048613 0x23bc196827b10ae) (w 0x1bbc4738e5f1c86 0x29be6a28309118e 0x29bc43783551599 0x239c72188ef0d62)) (q (w 0x351418488c70dde 0xcb413d8e5894df 0x239c72f8e4311de 0x351418488c70dde) (w 0x9242cf8e5884f7 0x234c62d827b1c56 0x231c37788e714de 0x23bc72f86a10612))) (q (q (w 0x17ac2f48d451c86 0xc260f5830684f7 0xd0a350c3bb1755 0x19e46c74a6f8a32) (w 0x14e41a14c5b91f2 0x1a844b488b89a8b 0x172c47385cf1152 0x16e446e85c511a6)) (q (w 0x25c3db4e0584f6 0x108461a83429c57 0x38dc4dc88b908f6 0x239c70286eb118e) (w 0x16e42e788a90b96 0x23ba702c27b10ae 0x23744738e051a96 0x9ec42b85b90b96)))))) (q (q (q (q (q (w 0x38146c088b89c0b 0x234c2d888dd1586 0x25a4473827b0b7a 0x23744e58e049587) (w 0x2b0c37788c70b62 0x22e2721c27b11ce 0x2b0c3778e431a8a 0x108447385b10b92)) (q (w 0x3892212c27b084a 0x380c13d84250b6e 0x288623d8a209587 0x22a423d8e030a91) (w 0x259a561c4251586 0x2b0a6a2c5f50be6 0x267c2124ac39c6e 0x23ba712c6671c0a))) (q (q (w 0x2b0c4638c791c62 0x38de23a86529c63 0x40c6438de50e8d 0x6d46d087fb0f6e) (w 0x20641bf81a70356 0x1f6416688fd0a32 0x234c664886f1c4a 0x38c445c8e05084a)) (q (w 0x2b0c4638c7911de 0x1a5c5b388dc8e8f 0x1d1c4698e05084a 0x237470f8a9a8e8f) (w 0x2a6c21247fb8d62 0x1d1c13d85ab11ba 0x231c63c88ef0d62 0x170c2108a6f1586)))) (q (q (q (w 0x108613d87470b56 0x22e413d85ab0ff5 0x231c63c88ef0842 0x10863a384251586) (w 0x1a6445c821f0b2d 0x237445486250842 0x9ec3a385ab0b86 0x3922210ce05084a)) (q (w 0x25ec0ed886f1bfa 0x17a4336846b0392 0x3ec2f384210d46 0x172c42b85bd0fb2) (w 0x1eda212c27b11ce 0x231c2cbc4a91aee 0x172c3368857084a 0x3ec2f385e911ce))) (q (q (w 0x1f6413d84210d46 0x10843518e0c884b 0x16e472c474784f6 0x1d1c477842504f6) (w 0xb3472387d88e8f 0x1096212874710ae 0x215c2d88d2911b9 0xcbc437827b0662)) (q (w 0xde23a3c421084a 0x1d1c47387fb859a 0xcbc42b886f1bfa 0x108435184250662) (w 0x138445c427b84f6 0x152408b85190a42 0x1edc03981c702a6 0x17341fb84a710ae))))) (q (q (q (q (w 0x17a4336846b0cd2 0x842039c0fb0bce 0x140c2a143f78076 0x109608d814e8843) (w 0x1352253c3b507dd 0x18bc3704747822e 0x1b0c63548198a4a 0x39140a94a6f84f6)) (q (w 0x1edc03a81c51587 0x179c2f4866b0952 0x1c846e74c6b81f6 0x2c541bf8b810c62) (w 0x1c865fd888d0bba 0x2b0e561806f00ce 0x14a42694dfd8cce 0x234a702c3bb0962))) (q (q (w 0x16d42e088dd1bfa 0x31ae47388c718d6 0x25e46fec7030f0d 0xe0421a82870c0a) (w 0x1ac42ee892d0d96 0x163c1f64e1f97f6 0x904110802d162a 0xd644378bc103d6)) (q (w 0x38470f834506aa 0x2fec0a98155018e 0x1e413d888d0bba 0x199c2b387d910ae) (w 0x9ec1f285890bae 0x231c42b85970cd6 0x17a447380fb0fb2 0x1c145e24e1f8bce)))) (q (q (q (w 0x291451783810092 0x31c44685dd06aa 0x389603c815502a6 0x1c141ad8bc50701) (w 0x12c1cd8e318e2a 0x22342ee89fd07e2 0x29fa721c0c700f2 0x169c3ab8217178a)) (q (w 0x17a4266869b0792 0xed446e85eb0bba 0x7bc16082449c8b 0x1b9426888b883df) (w 0x391602584471c8a 0x2a2445c81271c61 0x391450783950736 0x31c0708e251c86))) (q (q (w 0x17745fd815302aa 0x16a446986b1111a 0x3ec2cb866b11ba 0x1e42f385e911ce) (w 0x1d9e3b384869c4b 0x215c70f86671c49 0x1f6453788c718d6 0x19ac25186f298d7)) (q (w 0x3ec2f385e90b9a 0x387e454827b0d86 0x1c141108bc50485 0x31c5ee888d0bba) (w 0x54c0aa81ef17d2 0x1b439042218abe 0x215c5fd822100ca 0x1f6433387d911ba))))))) (q (q (q (q (q (q (w 0x19ac2df85b311a6 0x387c53788c70946 0x179c2f48c6b1152 0x1eda110c8e701f6) (w 0x7240e288c70952 0x128c03988c68e43 0x179c2f4866d1152 0x165c336407381f6)) (q (w 0x165e07d85e70bd2 0x140c284844d0ebd 0x165c463854b0a92 0x12c063802d0dfe) (w 0x1e41f8815302aa 0x22342ee807313fa 0x17a4336872108d6 0x2b0a039c0fb0bce))) (q (q (w 0x23742e688a90e42 0x215c2e088d30b6a 0x3ec334866d00e6 0x88447385e70bd2) (w 0xd1436d40738fb2 0x179c2f68cea81f7 0x231c110c7d90392 0x239c03988ef0dda)) (q (w 0x1d745e2837e8b2f 0x23bc2cb8e0c8e43 0x30c40aa407380e6 0x27f627786e48b2f) (w 0x29be2238cb909a5 0x1b6a333c6670fb1 0xe041a285e70bda 0x1cc42b82cd0cce)))) (q (q (q (w 0x259c27688fc9587 0x1b241a5862d17a2 0x2b3432786531bce 0x1d8c44685dd0be2) (w 0x2b3c7144bdd8d62 0xd2c6db88b90d36 0x19442fb862d06f2 0x22342ee85e90ca6)) (q (w 0x1f643588763059a 0x11ac2ac45e980e6 0x23f428c85e9159f 0xb345ee88d3034e) (w 0x146456745e980e6 0x23743128a9b0ca2 0x215c16681a70bd2 0x1bc41bf86b100e6))) (q (q (w 0x191c1668ac311de 0x9ec0398857118e 0x355455488a884f7 0x1f642f8864911a6) (w 0x12942aa45e980e6 0x9ec11088ee8fb3 0x237432585e88443 0x1ac40398a9b0dc2)) (q (w 0x14fc4f445e99c06 0x1ac42f486c911fa 0x215c039827b0442 0x1acc27686c88443) (w 0x15242818b6a84f7 0x49c384453f8a8a 0xd3c36545e9823a 0x3ec1bc48a98d6a))))) (q (q (q (q (w 0x2aa6316873a91a7 0x23bc2f385ed11a5 0x247c024822691a7 0x189439b872f1392) (w 0x177437286e7171a 0xafc1648221046e 0x88647e88d300e6 0x269c08b8d6d0649)) (q (w 0x17ae2f585ed096e 0x222a469c2c906f1 0xe5c1f54ac38392 0x31ae15f873e97bb) (w 0x1b6c1a2866706f5 0x199e47785e70bda 0x22e265cc7370e5d 0x1a6c46e423b8476))) (q (q (w 0x88428c8d4b0bd6 0x1ce11d80730cce 0x18b4110ccb9044d 0x17ae55e89108477) (w 0x3832333c1bf06f5 0x22e246ec8e70dda 0x22e60398e1b0586 0x69c0ea8a6b0f6d)) (q (w 0x38ac0b147b780e6 0x266c1bc80e105a2 0xbac192811700e6 0x8ee11d86e680e7) (w 0x179c2f680fb00e5 0x1ce3db88b910de 0x1cc42b82cd1c99 0x23bc46e88b910de)))) (q (q (q (w 0x60c2884073918e 0x1b8c1bd845309da 0x24b421a88fd1336 0x1cc35883550d96) (w 0x22e4437888d0bba 0x17760878a4e80e7 0xca22f3c69b134d 0x36fc44445ed842e)) (q (w 0x32a45b482c10572 0x164a3dbc9cd0372 0x112c4b348578ce6 0x11e628484789113) (w 0x223637c871301e1 0x1ca13ac22504e9 0x8e418040739c92 0x1c72463c379135a))) (q (q (w 0x21ba005cda90016 0x1ce0398e351172 0x98238ec1cb1a4d 0x49c0a8486f842a) (w 0x112432848b980ca 0x71453548dd88a6 0x23be091814e91cf 0x6041bc4a4f8362)) (q (w 0x4cc3844abd86fe 0x1c241e184d69973 0x113c5634d558bd2 0x17fe2ff86ca9adb) (w 0x2ca26f3c64d11c9 0x8041214b29843e 0x163c19442018482 0xd4c1834e039b66)))))) (q (q (q (q (q (w 0x7dc1834e0d83e6 0xd642ff41f786a2 0x16cc25183fc8bff 0x387e5ed85a09c37) (w 0x259a5bcc2cd16f1 0x2efa712c3c10436 0xac1224bbf8046 0x178c33f4e298046)) (q (w 0x7543d14e2b8bca 0x38d631686e69c63 0x7cc17581ed121d 0x390e0e88958921f) (w 0xb1616282bd0e75 0x161e30585bf0b0d 0x258c1a283091639 0xdc41243098c16))) (q (q (w 0xc1a412c585006f 0xfb21aec1ed06ba 0x21c2722c3bd00d2 0x15fa723c8670dda) (w 0x16a42bf4e498d12 0x2dfe0968b7e9c9b 0xf1a728c6190421 0x60c1bd4e55843e)) (q (w 0x158c72641898312 0x21ac49a88711c9b 0x1cc13f4e5990d2 0x20a6039882884ff) (w 0x27624f7c07313dd 0x1cc14949d980e6 0x276e03989da8527 0x62009c0730025)))) (q (q (q (w 0x1cc00e401980e6 0x308e0398c22803b 0x34ba604c0731811 0x1cc5de4d2f80e6) (w 0x29960398a64977b 0x1d22039c0731b71 0x4c3e546b58d6a 0x110414f861c8e93)) (q (w 0x743c244418db6 0x122c5de80131b73 0x11040cd4e5f892e 0x7400c87988883) (w 0x643a44e618026 0x743bb4749803a 0xd543674e638026 0x399633b83008d9f))) (q (q (w 0x36e600980191b71 0xc04386828306f1 0xd1c1a8873e9ccf 0x39ae1ad87e69cd3) (w 0x1e82736c09d1659 0x78c18d4e6f838a 0x28c30e4e7183ce 0x2860cd86db0142)) (q (w 0x1e8a4bfc97f0fc1 0x1204739c7e1039e 0x39de04b816a9ceb 0x1e7a73cc5cd1985) (w 0xb7413f4e7b836a 0x8240504e7d85ae 0xdac18c831f0d1a 0x7400c801e9cff))))) (q (q (q (q (w 0xa5436e4e818026 0x100621d84009d07 0x398a6f6c3511bd9 0x18a43284e638032) (w 0x3a1e15f837e9d0b 0x255a744c2d11525 0x39fc10180a70d1a 0x43418f819b0632)) (q (w 0x255e06887ca821b 0x1b8a73fc5ef0ae9 0xa2c1804e8b8c5a 0x1b8c32583789d1b) (w 0x1ac41aa8e8f8d96 0x1b8c6f883789d23 0x1bb424885589d27 0x3a5e316864e9d2b))) (q (q (w 0x32042e0860b1c91 0x10b621683ea9c93 0x168a715c2eb1c55 0x3a662dc8d179a2e) (w 0x207274dcab10b3d 0x2cc42694e9d8a46 0x8c0168b5a9d3f 0x3a8e37586d89d43)) (q (w 0x167a102c2051449 0x148c6924ea58c72 0xb5c11482649a4b 0x3aa6094814e9d4f) (w 0x1bb4755c4a90ab9 0x3abe21783ea9d5b 0x1602758c6ed1901 0x9fa759c60b0b82)))) (q (q (q (w 0x289413f4eb58c32 0xc5c2f78b6c9d6f 0x277c5758eb696db 0x98c13382af13b6) (w 0x3ade37786ac93bf 0x10f430f4eb98b96 0x3af62c18ebb8b02 0x10ec75fc53b0aa5)) (q (w 0x240c36a84170836 0x1b8c311859e9d83 0x8244c089de9d87 0x2a762e58a9c93bf) (w 0x172c762c6e90d59 0x2f1e34b8bc69d8f 0xa7421e8a9d0c3d 0xc7c2c185810d0e))) (q (q (w 0x8242e286910636 0x2a7633b86e28d23 0xc7c17a820304fd 0x88c2c94ec98632) (w 0x17dc2fc46298c52 0x3b2e37589408bf3 0xe4a48ec1c51239 0x277c7598091010a)) (q (w 0x3b3610485a50b82 0x54274bc2bf1d2d 0x188c2d04ecf80ce 0x320e1ca8c829da3) (w 0x8d2769c6830b05 0x98e1338263055e 0x181276ac5c50d55 0x12742ae4ed79bfa)))))))))) (q (q (q (q (q (q (w 0x3b6e1988eb89db3 0x3b762e585b911bd 0x3b7e0f181e504bd 0x377a74cc6971d31) (w 0x3b426efc3c30782 0x72c5354ed1876a 0xc141a881fe9dc3 0xb5413f4ee38606)) (q (w 0xb4462b42db85b6 0x28360e58a0c98af 0x194a772cab11969 0x27bc36c4ee786ea) (w 0x78c759883e9dd3 0x243e0f8890e9d67 0x1a92775c3cd0b45 0x71c3804eed8b6e))) (q (q (w 0x71e0e38cf68e03 0x2186183898310c1 0x16824c1cb211435 0xa541084a1b8c6e) (w 0x3bbe31b866e9643 0x160a778c62d12cd 0x160a728c57f1ca2 0x168a779c3a9041e)) (q (w 0x2744c04ef580b6 0x168a77bc82b1303 0x48c40e4ef99d36 0x286e1e68a1a9df7) (w 0x3bba4f5c3a313d5 0x184c13f4eef891a 0x275631b89d49dfb 0xabe15982af0cd1)))) (q (q (q (w 0x1fca03dc1cb00f5 0x341084eff8376 0x3c0e495881c9e03 0x3b42782c6bb0db5) (w 0x16a46554ed1842e 0x3c1e3828e689957 0x3ad2784c2191439 0x185c36a4eb58d7a)) (q (w 0x1b543448a549e17 0x3c3e21786089e1b 0x3c4601a80330b05 0x39a4789c2191359) (w 0x1940a94f158e0a 0x3c660e48a529e2f 0x1b7278dc43b1205 0x3ad64f786d91d6a))) (q (q (w 0x289278dcf1b0da9 0x39a2741c6191d06 0x189c5774f1d857e 0x2bbe1ed85a28c4f) (w 0x31e25c4c0391711 0x1a6c5f24f1f8d32 0x286e2d98a1a97cb 0x2022721c6ed1c85)) (q (w 0x7a475948098662 0x27562d989d49d67 0x24f25f6c28717d9 0x1a6c274493d8656) (w 0x39663618e5889d3 0x1a426dac3871b69 0xcac7664691865a 0x3b265c58ec89d9b))))) (q (q (q (q (w 0x35122fcc5df0bf1 0xe1c6ef4d458bbe 0x189e2f086269bbf 0x37526c6c2231b19) (w 0xdac0864dd585be 0xe1e1c38e24821b 0x1312537c44914dd 0x44418c8e258d26)) (q (w 0x253c30e4f2186d6 0x332c1d986d9053a 0x130c21e86ad0aee 0x1aa434086d50d0a) (w 0x12546ea4f238dd6 0x3c963758d209bab 0xdda353c5c90d4d 0x69c09f43778356))) (q (q (w 0x3ca64e588c09e4f 0x237a787cf0f0ca1 0x3bf2795c8c91396 0x27bc36c86dd0d7a) (w 0x71403a815493df 0x3cb629789889dfb 0x1012797c6bb1d81 0x18946da4f31810e)) (q (w 0xa343274f338c56 0x336666c86349e6b 0xc1279bc1bb029d 0x2b843734f3983e2) (w 0x70c0e487be95c3 0x2dbe1b58b6e9e77 0x2f9c35e829902f1 0x1e820bcc1990dba)))) (q (q (q (w 0x6660d381c519e2 0x5e61b5817912e9 0x34ec0cd89830db5 0x5e60bc86ed06d6) (w 0x29924bac6e91a65 0x276c76449838c3a 0x272476886e694cb 0x3cf629089b51d93)) (q (w 0x134a79fc6811d49 0xe3a570c52f15c2 0x2e1413f4f4187aa 0x1a2436c4b8593b6) (w 0x9ac1a3870c9e87 0x1c3608b892884d7 0x37062d98dc11081 0x21827a2cf191159))) (q (q (w 0xbbc182486183e6 0xc1608e814e85df 0x7727a3c2cd1815 0x3d260fb830703f6) (w 0x201278ecf1d06fd 0x3d2e42c847b1952 0x1a927a6c6af0dc5 0x6c440e4f4f8dd6)) (q (w 0x3d4e0d888049ea3 0x32c27aac6bb1205 0x15fc72882990076 0x29a2728c3a51362) (w 0x18e43374a6981fa 0x3d6601d84ca9eaf 0x26d27adc3b1147a 0x11b41f48b330962)))))) (q (q (q (q (q (w 0x2fd42a44f5d80de 0x3c7678e837a9ebf 0x27e04f810f0335 0x26c27b0ca4f100d) (w 0x16127b1c5630b5a 0x1f027b2c6170756 0x22527b3c6af151e 0x3da634586bb1296)) (q (w 0x21ba7b5c4750c99 0x82c51e486f84de 0x12a43d44f6d8ac6 0x3d267348f489edf) (w 0xd241ab8c6b06fd 0xd241ab873e98d7 0xe5c23a84369ee3 0x1adc27b43978be6))) (q (q (w 0x3daa27bc5290962 0x3dae6d884150be6 0x7ec6be839b12e5 0x3dce21c83b292e7) (w 0x18444a5868b18fd 0x3dde3828f1c9eeb 0x33c667881bf0f3d 0x14a43ae847517b9)) (q (w 0xdd43884bdd89a2 0xbb41814711868a 0x188c70e8e4085db 0x4a42f681291b66) (w 0x3de66d288069c3b 0x28044978ed1128d 0x3b4607e87ca925f 0x3d3a7b0cb971ec1)))) (q (q (q (w 0xa0c1c04f7b8d2e 0x24ba7bec351060e 0x212a497c5210252 0x2282776c6971dda) (w 0x23ac3e04f7f9a42 0xd444cd4f8185d6 0x8ee5c6823a9f07 0x3d867b08f810f8d)) (q (w 0x3e1629089011e79 0x4cc193804d09b1 0x3e1e1a286d8864f 0x31c64948c711359) (w 0xeca7c4c0710dfd 0x10e422c84ab00e6 0x3e360d3837a9f17 0x13520ccc19906f5))) (q (q (w 0x7cc44e4f8f895e 0x3e461668df4913b 0x109c00c801d0719 0x20727c9c3b10756) (w 0x216c7cac0791b7a 0xe442644f97915a 0x640098c23003a 0x334440e4c23884e)) (q (w 0x3e6e0e4837a9f33 0x3b409381451eed 0xecc6a94f9d81ca 0x33f448a88809f3f) (w 0x3c5e0938f16922b 0x3514016802b0ae1 0x19ec1788dcd10d2 0x2dfc74585290b5e))))) (q (q (q (w 0x115c1de83250652 0x162472089211c3a 0x8dc094891f000a 0x15c448a88628ae3) (w 0x1c522b8c82301c2 0xca45bf8e29043a 0x15c442282cd157a 0x15c6002812910e2)) (q (w 0x1cda38ac5b51c39 0x18d403c878f03de 0xbc410c886310d2 0x36cc29685b30b52) (w 0x248470e83250652 0x15c43238715108a 0x162419b8b9710da 0x20422b8c1291ec2))) (q (q (w 0x34e4489471598d2 0x2c2c12249158dd6 0x38448a8714923f 0x21fc7ce8f608e2b) (w 0x24544648715118a 0x1c562b88f6101c2 0x12ec25c8427071d 0xf341ea83a70742)) (w 0x16dc2028407098a 0x1617 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,1044961021591625926),(4,77380144848956864486310063),(5,212945635877918577219155836932),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(24,114362699792517),(27,98967322140813),(57,1013429776952729733),(61,653661659850286218500846436356),(62,178283314408939000453610389508),(71,8560226109437798129797),(79,846764701413154949),(80,5132068672287477046336167588561041),(85,53329871110173),(86,4026785817),(90,1108007568822427798),(91,65894021054729772913016965),(102,10404368998033204142103),(109,135254830145734),(110,1108007568553951367),(111,9999712309),(116,14942159953224739758086),(121,1062977070777917636),(125,139105000063037),(134,626470202216796360426579533972),(158,14362542231),(159,140752589160543),(160,83022926889047),(182,70126147164355531113824388),(183,14499546182396724600850),(185,11879063581),(186,70125593482758460514418760),(187,8560329696078257004680),(188,626466576951970530033482834068),(196,6241361941),(198,132506252353603),(204,626470505961068918559241109529),(208,125907571744921),(209,4026769433),(210,1013428127551529120),(219,85771571437601),(224,140752589545632),(227,436871705521192977),(237,8412530502476195242009),(238,2150098844208105591415719610859524),(239,125908175495301),(240,563009333827764284),(247,55528357437448),(250,117653515739159),(251,55528894341140),(254,10773132750418941878276),(255,10773348923201055662084),(256,88255274414892394825711620),(258,9335097462319832473769),(264,810742502202318980),(265,1153060606586691772),(266,1026919682631049348),(272,262474118076930293647676858374),(275,10847144907794660253702),(280,95668787273862),(281,126455515512999),(282,126455515504774),(285,279806489176274883393993629702),(286,76473708490929757775700120),(291,6912925737),(293,101716705206406),(294,1108003719927357575),(297,10773132750418941878293),(299,8597029514596345782420),(301,55531914371117),(305,70126183868677649702387846),(309,247607957310054215329660420102),(310,1806001728584532012),(314,6912925703),(317,68726725271643),(319,102266259734690),(329,633901471333153050184327495884),(335,1067448230181314708),(338,140754468610253),(340,3355828239),(343,9445818463007429484711),(349,15369691337),(353,14429888665),(354,14610330271413866733609),(355,32988368936977),(365,837766848812695697),(374,32989308690452),(375,29139474219027),(381,102266662445202),(386,391830761445163027),(388,77380587593330981645754388),(391,71335183677961894706487477),(403,51682885386247),(417,9187514498681872695496),(430,238715522013962260),(433,307041168527758110209454997532),(440,1135011022027194523),(443,32988570312733),(449,80273342496835),(450,70126147096801536703266948),(451,17614360255194815450199064448174727207),(453,224307217989731),(454,887298196832829572),(455,896305396087570564),(456,950348591616016516),(457,124804368744580),(459,4169419074803425943564),(462,981902380337037398),(463,1459221259950268420),(473,1026932878649892996),(482,12027664488512367419398),(483,12027736546106405347334),(484,12027736550504854511622),(492,999917328669024391),(495,963883583378350214),(496,1035941177416278150),(497,1035945575865442438),(507,810742502202318997),(512,71637415024765417651994760),(517,8892375602350102446216),(519,127008023060630),(521,14428897333),(522,15053020595190753755202),(524,923326993851793540),(526,932334193106534532),(528,563003286044237904),(529,986377388634980484),(530,17593863929875),(531,119860593524899),(534,418877101442646084),(537,490936345016475718),(544,626473226597592412882832957588),(552,4058707082415199346758),(554,1121531560635859113),(555,62128246087753),(572,563003284902903825),(574,436900845800652817),(575,62129789542417),(578,436900846203641888),(595,109406776270856),(598,594281344819665938696702656648),(602,1801492083522560018),(607,1040449724912705683),(624,122060220711062),(627,1013428127551529110),(628,70126220933327874010955926),(635,50583642497050),(637,32988570296337),(638,118210788769917),(639,138554573168781),(648,262472305979671133941301526556),(671,1010196855158174857030877593632),(688,136904097587350),(690,15436906723),(692,4501496501875354517541),(693,680083678659084313),(696,9150625491040107946009),(707,9335137994714801275044),(715,118199647674376),(716,125907571515539),(717,1076488417469587590),(720,1071984270166769830),(722,1031423831812808851),(750,15369216133),(755,127008492937366),(756,15089828501747556081668),(757,62129789788230),(758,1368086),(764,309519165997544756919495245870),(767,68727664844845),(769,13429788193594314358828),(770,13429734148748914294828),(771,13429788193594314162220),(772,307042076661112988414421516332),(781,71637304344289428509073540),(782,1080994217999302828),(783,1135039063399170220),(784,1135037413527748780),(787,279808000370424893023302664236),(788,62129319985199),(794,13503521126143398363182),(799,131957436235982),(800,131957436235950),(801,131957436039342),(802,131407076245678),(818,1652879341253935148),(819,4026769425),(824,77380144848956866029813934),(840,76171514145718367237251220),(848,508963389520404553),(851,9335174032860353470648),(858,68726054076475),(863,9076816018191838306482),(864,138555311210682),(871,68726725247029),(875,1112492474403037348),(892,1751936540138848260),(893,47834259308569),(894,1769950938648330244),(895,1787965337157812228),(896,436871705521209361),(897,1751958533056086060),(898,1823994134176776196),(899,3318039),(900,1842008532686258180),(901,2056286),(902,1237045),(903,3318025),(904,9335178463331651919905),(906,5132043910764837195001902190207001),(907,3318037),(909,3252503),(910,6509895697),(911,1134991228737126452),(912,262470492037476332793191800864),(913,3350811),(914,3350817),(916,3252517),(918,1139543212245655740),(920,3252519),(922,3350823),(923,1769972931565568044),(924,549710364806472495737670254724),(925,1783483730447679532),(926,14499618272979467206722),(927,1819512527466643500),(928,1842030525603495980),(930,508963389318750249),(931,83019436843090),(932,981897982156111924),(933,7181475876),(934,360328106927792153),(935,3318085),(938,3252551),(939,3318087),(940,1826854),(941,12876304794493026664514),(942,14942340130748496445506),(943,14610298737421724516418),(944,1787978535861379090),(945,68727664943149),(946,6912786473),(947,2271892347914856037619194541916176),(949,3318097),(950,3318109),(951,3318111),(953,80273342496875),(954,2515281262251981717995589676318748),(955,756685010740740136),(957,12950091770787864870978),(959,1026900988382969956),(960,900800198816596040),(962,1134987379439861884),(964,1080944183911415920),(966,887310291930628229),(969,963850593599782998),(972,1035908187637710950),(973,684627416702812184),(974,1008886589873487968),(978,657604719426961424),(981,123160269275341),(982,1153060609002791112),(987,2150175606767665251923410708406303),(996,1482899),(997,810728206269186100),(1004,1013431975439237265),(1009,9298280544712867446968),(1014,113811198795911),(1021,7583793193),(1028,9187383865151929393302),(1029,80273342496798),(1036,67077122302031),(1042,71335072983970160288530573),(1044,4422080338314117699579800034803847),(1046,508966138433806377),(1049,138546786803735),(1053,8389042224),(1054,1121523862913589405),(1060,54429382639636),(1067,67627347927078),(1072,9445872431973909471252),(1079,4706083583113257596556229586518148),(1084,486444289657053225),(1086,454900949786730537),(1088,110511791440006),(1090,138548934582325),(1092,2251609936497483573855380341899308),(1093,8389042208),(1094,19948309149407446254534660),(1095,2150098844208105591415721020260358),(1096,1085493419378811016),(1098,1117012568181407864),(1100,1116972980930379896),(1102,486444289120182313),(1108,68726724976693),(1116,391835709247488007),(1123,32988906012713),(1129,7583793197),(1134,62128782958640),(1139,7583506449),(1141,5838880799),(1143,391830761847857172),(1147,4026785821),(1148,463922444504809545),(1149,463924093772251215),(1150,1024094),(1151,6383316631413488566420),(1152,770131),(1153,9445872513900076630220),(1154,108313439240333),(1155,436896997308620825),(1156,56629546762262),(1157,463922444504735766),(1158,1080994217999245484),(1159,262463237744585285533027155974),(1160,8188207207),(1161,1153060608935755924),(1162,9335174029561147695252),(1163,102265387180181),(1164,1237042),(1165,8043501078399339872396),(1166,40133852315665),(1167,1955571067137462280200),(1168,770070),(1169,51682885394454),(1170,2056340),(1171,140754468831380),(1172,434198),(1173,5838905375),(1174,8389361724),(1175,1044962113653235737),(1176,115462211010693),(1177,115462211281029),(1178,8744567407048492089396),(1179,140754468921580),(1180,60480052568134),(1181,14094344345),(1182,905323042246492313),(1183,833250051756556328),(1184,1153058407294894249),(1185,8707894651363880632489),(1186,1040449725517078678),(1187,60479448473622),(1188,7933005284632488460420),(1189,14094541001),(1190,1153058407294869673),(1191,1153058409979388088),(1192,6825997952935096811548),(1193,84122639171612),(1194,13758963860),(1195,6641507992001781465140),(1196,1153054010859135136),(1197,3557064724),(1198,756688860037414952),(1199,900804048113434676),(1200,1116976830227611700),(1201,1153060609002873020),(1202,1080948033208582196),(1203,262470492037476332793191841836),(1204,140754200223928),(1205,103366442524819),(1206,896315842521899142),(1207,720662262310944904),(1208,1761428),(1209,454903698095767557),(1210,139104932995303),(1211,1044947826982305928),(1212,8187682863),(1213,53332153073696),(1214,9445854497302006636713),(1215,725163659088871452),(1216,8560194574892745908377),(1217,626470203840213424454034014365),(1218,8301741982433502462088),(1219,770139),(1220,7584145502),(1221,8523301086745796616327),(1222,77380144857964063808397509),(1223,6308945942),(1224,689133764974657566),(1225,1040445326731427912),(1226,29140413816852),(1227,3557007380),(1228,68725986730013),(1229,4026966036),(1230,3557007385),(1231,7583637536),(1232,131957436063918),(1233,10805018672),(1234,8523395679379461947524),(1235,135254830145686),(1236,83566910480408),(1237,85772108537880),(1238,434214),(1239,454896551270432809),(1240,1044961022799585444),(1241,563000534983155732),(1242,53332153090118),(1243,508960090515644448),(1244,508960090045882400),(1245,508960090045882397),(1246,10201341985),(1247,13540387581146570522690),(1248,2271904730338006202848682145497134),(1249,68722698223645),(1250,131957436039345),(1251,770099),(1252,770086),(1253,56631359103017),(1254,6509953055),(1255,684609272277180440),(1256,1080947479962525720),(1257,83571273113624),(1258,9076883578784056991945),(1259,77380587534761645697310888),(1260,76171182117838041390874820),(1261,1139514621721690274),(1262,463926290513526825),(1263,76473118411300978417803400),(1264,109406776270916),(1265,62128917127235),(1266,4026966052),(1267,118199647674390),(1268,62129655382057),(1269,9335097462319832735945),(1270,62871706505693199774892168),(1271,9445872508947844579485),(1272,454917442998018089),(1273,9335160511064878760114),(1274,508960090381426713),(1275,140754200363239),(1276,563012079385387040),(1277,64684910555966184312061977),(1278,6308995163),(1279,463922444504735769),(1280,53332152991769),(1281,72241878047169870420320452),(1282,3579060203602160377881),(1283,11878760480),(1284,77380144857964063807209504),(1285,262471701406026817888745537580),(1286,62128917299217),(1287,328801260268757017),(1288,83015275585556),(1289,563017029805252677),(1290,7382818854),(1291,108312969494662),(1292,109959552180296),(1293,1085494517682479270),(1294,508962286787174438),(1295,828761849185280148),(1296,508960090045882393),(1297,756683907134595081),(1298,9335097462319832473764),(1299,2550390809),(1300,83019436843078),(1301,17593863831559),(1302,81915763957782),(1303,238708374114467845),(1304,328780366661976069),(1305,14362091615),(1306,1121523314164293729),(1307,508960090515644441),(1308,56631425687559),(1309,47833453740057),(1310,1044961022799282309),(1311,9298280544712867512544),(1312,47833453846550),(1313,328785314934104086),(1314,454892702174330888),(1315,401455),(1316,562979093835128852),(1317,238708374114582547),(1318,900767759061950487),(1319,47830836387860),(1320,62126433837088),(1321,328785314934104084),(1322,71335183677961894102401192),(1323,1720341),(1324,3726571094801937383449),(1325,963862685744357416),(1326,810701262730567705),(1327,3154378774),(1328,1080949675764555804),(1329,88517196365904),(1330,76471347307691621823561876),(1331,1121531562716111001),(1332,1286291),(1333,7583563793),(1334,1153058409375146137),(1335,62128246104143),(1336,8389402711),(1337,563017031214342189),(1338,9187383865151929393300),(1339,62126433763345),(1340,32988100558865),(1341,51682885550111),(1342,1121531562716209305),(1343,328789163828887577),(1344,1044961022799618212),(1345,1212485),(1346,123708951290016),(1347,3221479449),(1348,14430011540),(1349,32988570296345),(1350,68722698199065),(1351,8187994143),(1352,828761848245551251),(1353,29140279623709),(1354,9445818464106941358256),(1355,463918595274170393),(1356,508963388580765721),(1357,67077793439838),(1358,901171),(1359,1121523316177813670),(1360,9076811512392852299974),(1361,1108009218089869510),(1362,135254360244374),(1363,900799093062967305),(1364,14610330274165867102252),(1365,60480052568102),(1366,1121531562515046584),(1367,8412562077158187901096),(1368,131957435981998),(1369,6936754985170774499476),(1370,33551491928950896100589612),(1371,56630419439654),(1372,136904701452472),(1373,8389320735),(1374,3221463061),(1375,828761849185206425),(1376,1153045213423935648),(1377,68725986730009),(1378,1153060609605869629),(1379,8389509214),(1380,9445818456958974943392),(1381,1153045214363574432),(1382,563017031214735420),(1383,1153045214564450385),(1384,138552827412575),(1385,828750302635278469),(1386,115458654150789),(1387,136904701681848),(1388,846777897163571353),(1389,508946894631018513),(1390,6912983081),(1391,109408319979558),(1392,74357498236005660052045855),(1393,8855401035659521876039),(1394,9076843046387410083975),(1395,115461875736729),(1396,68727060881502),(1397,1022420481855627428),(1398,8781690634858913120422),(1399,74357498236005668105797767),(1400,1013430327111630998),(1401,8389492828),(1402,8892371100950437871782),(1403,463918595878494230),(1404,1135011021691650204),(1405,8449437547608159715461),(1406,508963387641036817),(1407,8560329696077853819015),(1408,14362534021),(1409,2023572),(1410,62129655570480),(1411,131951059410985),(1412,563012082606874641),(1413,9187518994583978672264),(1414,463926292795432998),(1415,8892371098750474584199),(1416,9076870068535266418886),(1417,9445872513899606876357),(1418,1024110),(1419,1135033560404377661),(1420,1135017067729715261),(1421,138546787311639),(1422,9445872506202756776100),(1423,963869838073323654),(1424,851279296895164548),(1425,140754200363223),(1426,136904768676024),(1427,1121528813467541688),(1428,56630687637535),(1429,756688860038086696),(1430,8892344063958369771656),(1431,3557031965),(1432,8486403092793753395252),(1433,17614177713508382658974751463701684228),(1434,1080990366486618164),(1435,1080962874132324383),(1436,828761849185247365),(1437,98966516506685),(1438,1153054010859307215),(1439,950367834143244420),(1440,815240603264663684),(1441,77380587633869428358938834),(1442,8388861981),(1443,3557023773),(1444,702640710264021008),(1445,9150125532650148200473),(1446,14094073925),(1447,4612194980714644938793),(1448,1958010),(1449,138004213055654),(1450,1080973866563870752),(1451,12683968544),(1452,9187325324955051303045),(1453,508960089106317320),(1454,1450016),(1455,1080994217999302821),(1456,549493036985049138),(1457,7674638256168252833801),(1458,1787965337627713540),(1459,62129320009769),(1460,794715),(1461,123314603042287727034376258),(1462,9334899279194196574317),(1463,5132043909858179795871860836696209),(1464,1130538760830238870),(1465,144131132672245765),(1466,60480052568105),(1467,6308487193),(1468,7584178217),(1469,3154452512),(1470,53332421115933),(1471,712723),(1472,204819),(1473,679958),(1474,9445872475962495828130),(1475,1080983771162443888),(1476,108313439338637),(1477,103366442524835),(1478,770107),(1479,1026932878649893029),(1480,586852494772573226141796941972),(1481,14094344349),(1482,1130538760830337174),(1483,5838905369),(1484,56631627399209),(1485,7382769695),(1486,9335174030110768922792),(1487,7674777890300112208007),(1488,1826967),(1489,9664471073),(1490,14094344325),(1491,9445872502351714492564),(1492,1135039063399170237),(1493,62129320009798),(1494,27490542338055),(1495,144132232183873543),(1496,3355697177),(1497,981897982155882520),(1498,16912310332),(1499,68727060865084),(1500,68725651243067),(1501,6308634671),(1502,1013429776953188487),(1503,22542538678277),(1504,74960337607122626161082516),(1505,307042983687519092713074475052),(1506,1819512527466668073),(1507,136904701313193),(1508,6308945945),(1509,2056388),(1510,2271892346101135253292025345753104),(1511,14647174186978827886598),(1512,68726255394893),(1513,127008492937417),(1514,13429788193594314162225),(1515,1026940575633997924),(1516,59380540940324),(1517,1957982),(1518,67294459461370395915232256189612441623),(1519,59380540940356),(1520,980480551227314684194674253890),(1521,55531578957860),(1522,1071983720276877513),(1523,9445872479811256221844),(1524,56631627014151),(1525,140754468946029),(1526,37480832969660160073408558),(1527,876638),(1528,1548320),(1529,811102),(1530,436896998047211552),(1531,22542136057863),(1532,14429888669),(1533,8389091360),(1534,454903699236519941),(1535,1826941),(1536,118207567093831),(1537,118210788319255),(1538,8188076111),(1539,901179),(1540,65894390187793823386845316),(1541,6509953049),(1542,15053047628335000698926),(1543,56631627382820),(1544,56627600588808),(1545,8560329699926614810760),(1546,9150670547930928717944),(1547,74960817064825511073480744),(1548,9076838533990616055943),(1549,6912548886),(1550,136905372786872),(1551,9076798001593969737874),(1552,563003286043754525),(1553,8412697195593711812756),(1554,68727664812061),(1555,14942340134597927993410),(1556,1067478469435760772),(1557,463914747386470468),(1558,12027664488512367419431),(1559,1761476),(1560,1761301),(1561,1153058409979633879),(1562,122602056712224),(1563,99515802632220),(1564,99515801780252),(1565,1080949675227611164),(1566,8388870173),(1567,15235391689),(1568,6509813785),(1569,118210990350469),(1570,68726725247067),(1571,68722698330144),(1572,8560226109437932347527),(1573,5132058759699407531524040141357188),(1574,74357498236005667501834374),(1575,74356870952116169260793888),(1576,8892375589155761168519),(1577,1044949476249747589),(1578,115461875736723),(1579,62129655521297),(1580,103911432462368),(1581,495452590168531017),(1582,6912622639),(1583,122060220710950),(1584,56628204453895),(1585,17614360195764927892965315670062546948),(1586,56631426162767),(1587,6510272534),(1589,14905478176593420746781),(1590,68727664902197),(1591,53332153090070),(1592,10847144930335521095720),(1593,1067479019862401172),(1594,9445746397715132653728),(1595,62129655570512),(1596,1139547611433017528),(1597,1035950524204638342),(1598,563012083211083824),(1599,1139548160853377249),(1600,1153060609606951141),(1601,1044961018638082117),(1602,130298906689604),(1603,6789217058628868120709),(1604,1139547611433148600),(1605,63778253305456582278062212),(1606,74357424376962982666748038),(1607,9187514494832574906515),(1608,508963389319012425),(1609,62129319976991),(1610,7932928701997742358663),(1611,1049447026616762533),(1612,828750302635262087),(1613,68915560935102388437721220),(1614,68915560935102388437680260),(1615,2292174756914044825259623993327660),(1616,8892375604550803300525),(1617,68727060865116),(1618,9187550532977523703905),(1619,436896997979717663),(1620,53332153073695),(1621,1085497268072390820),(1622,1139547611097505976),(1623,1121526065091354820),(1624,905318094377099412),(1625,815243901531111464),(1626,1121527164602982497),(1627,51682885648409),(1628,15089828501747421822980),(1629,307042983687519092713074475045),(1630,9445854463213723517081),(1631,15369650377),(1632,7416419879480424988820),(1633,77380144848956865694474416),(1634,9445818456959444656288),(1635,9224480049372071608498),(1636,563012082606710825),(1637,1720453),(1638,238708374383042582),(1639,53327991848980),(1640,5838725145),(1641,136904097587335),(1642,9445746397713655865493),(1643,130298906689572),(1644,12064675088394053337134),(1645,72846082459332233862955144),(1646,712771),(1647,463926291520200745),(1648,1153054010859307209),(1649,6510051357),(1650,13490167941),(1651,138003609215111),(1652,6509994013),(1653,139105000063008),(1654,7584145475),(1655,9445818456959444263057),(1656,5132046384833076598902279549198360),(1657,8449455562006065258644),(1658,6510272579),(1659,184665178586120209),(1660,1040449725517054102),(1661,950360688592978068),(1662,15369576596),(1663,127008023060575),(1664,125908175888532),(1665,8560329699926145007752),(1666,436900847075713049),(1667,9335097462319832539309),(1668,62129789599785),(1669,1761413),(1670,1153058408234393753),(1671,125908511432852),(1672,262470492332655769768214151186),(1673,1121531560635736217),(1674,1153058410314768537),(1675,609136625549358436973267959942),(1676,1108003719927685270),(1677,9224493560170953719986),(1678,9187325324955051303060),(1679,3557023769),(1680,140754200355017),(1681,74357498236005667703169159),(1682,53332488675359),(1683,2751725585),(1684,6912647209),(1685,9187518998432538239112),(1686,8560320698774741164228),(1687,9187519004480523280552),(1688,1121531563320549560),(1689,140754200436967),(1690,1121528813467713744),(1691,609139043437913678975786860679),(1692,140754200355045),(1693,72544293960492768682025108),(1694,1121531563320606945),(1695,1121528813937500375),(1696,75264192600716641195188359),(1697,9335137996365948010660),(1698,279807395833728110513388732462),(1699,4807505549463016331527576549130372),(1700,6308945987),(1701,8389533799),(1702,140752589553759),(1703,9445872513349582479508),(1704,9335137999112780685444),(1705,16845930644),(1706,1012666085185398941849200246788),(1707,9932816451),(1708,14094147737),(1709,14430085321),(1710,565269),(1711,14429692057),(1712,7416352313939464470676),(1713,8892375592454497796232),(1714,140754468626620),(1715,14698111124),(1716,140754468438164),(1717,62127776063527),(1718,68725785616455),(1719,1112516666678911140),(1720,29140413874205),(1721,6510051359),(1722,118210990080133),(1723,2751668241),(1724,55528894308372),(1725,140754468380829),(1726,454892702778163205),(1727,56628204609558),(1728,463926292795433001),(1729,463922444504473622),(1730,1153045213155164305),(1731,47833453633555),(1732,463918595274121235),(1733,4094124070),(1734,6912614447),(1735,495452590436966473),(1736,495452590638293065),(1737,5460659632017125220422),(1738,47830433693704),(1739,131957436063921),(1740,1153060609002479789),(1741,423386199231766547),(1742,945865335302799494),(1743,5838782483),(1744,7932928713543084351635),(1745,4612194980717128024093),(1746,712735),(1747,563012082606833700),(1748,10256777042040268718098),(1749,122060220457095),(1750,122060220211335),(1751,1040455223679312073),(1752,7382720599),(1753,901142),(1754,30830486416546749686530052),(1755,262472003526792244406432153644),(1756,1135026966690889852),(1757,17044108132360),(1758,47830836387848),(1759,53332622811168),(1760,76473634974204077679075448),(1761,1139547611097530583),(1762,6198813155830516449320),(1763,1139547611097391288),(1764,1035946122063691804),(1765,147019596829555599771721415410340885545004),(1766,252559716987521837668862312452),(1767,262463237744553761983627837444),(1768,8412679160296561352741),(1769,55617081717386495296479377),(1770,626470506219255790949660500104),(1771,8892402627796626940069),(1772,7382687823),(1773,508967237542551600),(1774,1008926177124515936),(1775,262474421489161483201370275844),(1776,436896997912944708),(1777,454892702778335252),(1778,8191322730618124664967),(1779,1080924390957080656),(1780,47834259382345),(1781,103915929854108),(1782,55528894382125),(1783,8560329705974398263431),(1784,13503521126143398363185),(1785,13490135173),(1786,454892702644117512),(1787,9076870068535266394247),(1788,8389492796),(1789,391853302507315220),(1790,1643872141999194156),(1791,486445391383273513),(1792,56627600547865),(1793,6912794646),(1794,56630956449865),(1795,56628070391816),(1796,309521885859214903958233776159),(1797,1121522215726686392),(1798,454892702174257172),(1799,968375085693083795),(1800,10134282281),(1801,109408991109221),(1802,216195324652494865),(1803,508967237542346769),(1804,2150170654704944627616125928456236),(1805,8892371098750475092164),(1806,127558851682329),(1807,1044962120431878238),(1808,1842030525804879918),(1809,56631157776457),(1810,1466516),(1811,1062977070778040357),(1812,26391030702085),(1813,7181320245),(1814,51682885648403),(1815,3221479453),(1816,1013398437112299536),(1817,123709957996577),(1818,7584071727),(1819,508966136688746544),(1820,6308945951),(1821,6510272543),(1822,7342691439533838475398),(1823,6510272537),(1824,5839044633),(1825,9335137992515777699993),(1826,391853304319385607),(1827,9482765963555997745204),(1828,9445872508951535845545),(1829,1450044),(1830,1085497268072390852),(1831,623978001639660807331530440857),(1832,76473118411324069504254120),(1833,8560226109437932413073),(1834,98530332314965985013850118),(1835,2292174755704676234238832587186222),(1836,76471790025011701868167220),(1837,680100174890721353),(1838,68727060865077),(1839,9298172442926567202940),(1840,1035947774888738918),(1841,981897982156013608),(1842,67623992074276),(1843,247607957346947703477079523334),(1844,1819512527668027438),(1845,756690507694317608),(1846,8892344063958369771673),(1847,702640708921819161),(1848,101167217795220),(1849,725163654659670032),(1850,48664909452135469047595036),(1851,6789163015433339699345),(1852,77380144848953015792959657),(1853,684626310412361752),(1854,1085469776657326242),(1855,130298906443812),(1856,981897982155915292),(1857,9445872504003733766317),(1858,508963388110798895),(1859,7583686688),(1860,508935897098723345),(1861,8188207151),(1862,490925348289396781),(1863,68727664943164),(1864,8389533749),(1865,13503566162689427882044),(1866,9335137992517187395744),(1867,7584186415),(1868,616563963369094323334083297414),(1869,609139043437913678974176051366),(1870,1116958684795887703),(1871,69520614136170277178589236),(1872,508960089105932293),(1873,1139548161390158012),(1874,74357830281905344559308966),(1875,72846340749790159054110855),(1876,47830903496724),(1877,1153054010858799249),(1878,1139543211976687761),(1879,490934695480574020),(1880,1139548160853319905),(1881,1139536611148849264),(1882,9445872502350774812829),(1883,1121528813937500344),(1884,1121528813467402409),(1885,623994323909329235073576566948),(1886,76171182117838041390612644),(1887,9445746395516579217614),(1888,77380587633869427754934486),(1889,9076843046387410321530),(1890,1139547611097530552),(1891,1139547611097137321),(1892,127558851739719),(1893,9335174021312796885161),(1894,9335137994713458876569),(1895,328776518169952263),(1896,6641535013599545688116),(1897,1112516666678870180),(1898,1121531562514907305),(1899,277331515939669825596911108140),(1900,1153054010859167904),(1901,1121528813467279513),(1902,1121524411662205030),(1903,1044936280432255139),(1904,7584096273),(1905,88255274419400942389723140),(1906,75264487748623468070289505),(1907,508966136889974817),(1908,9445872513895646904477),(1909,74357498236005668106084518),(1910,9445854489051373568040),(1911,77380144830941916221218992),(1912,2292187139941215097370564656316460),(1913,8560320698774204096645),(1914,74357498236005667501695111),(1915,8560118005452340666440),(1916,74357793388417197140197542),(1917,1116958684124225559),(1918,40133852299281),(1919,1008892084880678937),(1920,810742502202318983),(1921,136347495620661),(1922,139104060399804),(1923,262463237855265752722788368388),(1924,508962286787223593),(1925,1153060609606852813),(1926,633901773380113489854272471208),(1927,20605326119331164229889256190315462700),(1928,1044961022799061125),(1929,3557154857),(1930,262463237855265749974009298948),(1931,391835709717291015),(1932,436889298781020180),(1933,9445872513900076630225),(1934,1819516378978623520),(1935,1139547610023649464),(1936,139100570427549),(1937,139104932864184),(1938,1139547610426384585),(1939,140752588628001),(1940,8412724160559646957609),(1941,8855473106447699206185),(1942,62129319895071),(1943,77380587588826834210087126),(1944,8560226109437932413063),(1945,34156249905595844747378692),(1946,508967235126427693),(1947,15944596504596),(1948,238718270792957957),(1949,85772108308513),(1950,1044962113653235794),(1951,75868987556423631027691686),(1952,8523301094991194112132),(1953,140754468757692),(1954,74960780054221777002504212),(1955,62128916865049),(1956,1000287592003346619396503273478),(1957,8855193813450136035368),(1958,2056302),(1959,1139547611433074913),(1960,136347495178265),(1961,92361661358105),(1962,9445872508401713111244),(1963,77380144830941916288123055),(1964,13154689157),(1965,127558718603397),(1966,17614238570640714038949529946905845769),(1967,436900846740561952),(1968,98966247759892),(1969,127008962584740),(1970,1139536614974398628),(1971,137998910545944),(1972,9335183041156771029112),(1973,8275502925988131232969930811449410),(1974,1044962122512277637),(1975,8892344068355207364624),(1976,1819512527667970077),(1977,1026935627428962436),(1978,1139543211977056457),(1979,279806487847924655903637291012),(1980,12080308276),(1981,1139547610493542625),(1982,29140078297108),(1983,9445854489055131861064),(1984,83568722616344),(1985,3557138452),(1986,127558851764311),(1987,140754468945981),(1988,119988581118646823786979334),(1989,594280135930717298614991380677),(1990,1318972),(1991,116004785676310),(1992,508962286787174408),(1993,125908712800453),(1994,9150125540348877152281),(1995,9150485872852442210329),(1996,136347495620633),(1997,6510051353),(1999,9261292457880844402820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691744,get4 s2691744 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691744 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168c57281e50721 0xd41fa868f0976 0x16dc58584c50996 0xd145044b0b8d2e) (w 0x31a66d288109413 0x15c44ba8e3f0e29 0x24564ba89148e2b 0xe84652845d0e91)) (q (w 0x16dc585868f0972 0x219c43184c50996 0x29744dc4f9d922a 0x38448a88671f3a) (w 0x26e44ba88709373 0x15c638a85711ec2 0x27c05080a31f3d 0x2ec4408409f8336))) (q (q (w 0xb3448f40a185d6 0x290a38ac0790392 0xafc6e649b98366 0xde44d68133059a) (w 0x12c426a4f619252 0x31c27cec5290963 0x33c2638c73b0e62 0x8e41134cf1834e)) (q (w 0xd4c55e8301148e 0x1bf4389872f01e2 0x26b417580050df2 0x1c4e002888c8473) (w 0x2aa2446c92b0f8d 0x11d432986510bf6 0x2232162c75f058a 0x17ee2b887c10ae2)))) (q (q (q (w 0x2f82446c4b31c59 0x2aa66df854916fa 0x1c4c78a81c306f9 0x24a47148133018e) (w 0x1f021bec005059a 0xb340554abd9b4a 0x38b6285896697c3 0x327a7cfc1c30a91)) (q (w 0x11d437289010d6e 0x6ac40e47118e22 0xb3416887a6993f 0x3e8458388589f43) (w 0x1abc1a887109f43 0x14bc547837f06f2 0x169c23380608e23 0x38bc4034fa387b6))) (q (q (w 0x3e9e4cb801e9f4b 0x3ea66d289970fc1 0x3ea27d5c9970ff9 0x17ec7d6c0e1020a) (w 0x3ec6495880a9f5f 0x206c7188e8912fd 0x29ac5a44e89834e 0x7540e88e89166e)) (q (w 0x29ae0488163034e 0x640d3843d19d5 0x8b40428fa302c6 0x1a142658a6b1f62) (w 0x12e425d868f0d16 0xcd47d785fb098a 0x3bc073823894d7 0x369440587e10082))))) (q (q (q (q (w 0x7440a185891f52 0x132c0b284bb0f1a 0x17ec5358fad098a 0x12ec0a0478d9ef2) (w 0x5062fd8fad098a 0x29ae21c845d0031 0x14642aa8da51d11 0x16c2d38a6b09aa)) (q (w 0x1a3c25c814100ba 0x13142658685095e 0x1e3408b85fb1f5a 0xac7b041419ef2) (w 0x4b4175899b0602 0x4cc5d6478d9252 0x2d264958810966f 0x5060a08bad90ce))) (q (q (w 0x20127b0c0e110c1 0x2a3a7d1c7e7168e 0x1b644bf8fa98d5e 0x69c1bd834506a6) (w 0xe441c684c29f5b 0x4c00e84271f5f 0x1eb424e8fb18032 0x1bb44ac855d0382)) (q (w 0x23ac59787e09f67 0x3ecc0e881a705d6 0x22720a0c5fb0282 0x320436a88c10bde) (w 0x2d360708b4c9f6b 0xc1a7dbc86110fa 0x35760f9887d1aba 0x8e2606c7411819)))) (q (q (q (w 0xbac4cd83010056 0x3de40a08b488473 0x3de61d984c28283 0x157476082a50d16) (w 0x3c94084815d0b56 0x24547918f4f0dd6 0x58a7dcc9750d2e 0x29c54f807f00b6)) (q (w 0x377414f8d3b07b6 0xe421f86db0f3a 0x29a42658d670d16 0x4140cb819b1ab2) (w 0x25d41a283530fe6 0x34ee1988bc6814f 0x213c16680a706f1 0x3eee4ba88c91a76))) (q (q (w 0x3eec7dec1a706fd 0x232469d884f059a 0x5044ba8fb910ce 0x7320a0c5fb099a) (w 0x18b423f8f6b0e4a 0x145ee8e691e3a 0x244a0e6c52d06a6 0x3cc680447f820a)) (q (w 0x3ce30583a50b7e 0x1e22392c4b90985 0x241c40e4bdd81f2 0x3eee0de8ea89ed7) (w 0x1a525a6cb4d10f1 0x79c0f484270972 0x184c148866c9f7f 0x4c409487c08c27)))))) (q (q (q (q (q (w 0x332c61484c29f83 0x24ac40a4fc38daa 0x3f1e2e486a49f8b 0xbac6ff8ac5135d) (w 0x3b1e1988ec6958b 0x3f0e34086851f85 0x320472486bb1f25 0x32f61978cbc9c93)) (q (w 0x3ed67db868b1f69 0x17bc264839510f1 0xd1436c86dd0d16 0x21840708fb510f3) (w 0x19ec66b8c7e9f6b 0x7cc7db89af0d16 0x21e643080e110f2 0xc2626480e10611))) (q (q (w 0x124474a84630cd9 0xfde1fb84c89d2b 0x29e43dd4fc98b0a 0x29e67d981d5034e) (w 0x28b27e5c1d51f65 0x3f364ac84c5034e 0x42c6b4834514f1 0x2e3c18d4a7990b6)) (q (w 0x132c34986111982 0x9fa5c7c4c5124e 0x1af41028e7d0012 0x262e0860b0d12) (w 0x1eb449386111845 0x1e427e7c10b1983 0x2ce41d947318e62 0x42c19584cb0d26)))) (q (q (q (w 0x332c7bc47919276 0x260048e489ef3 0x392610f83bb1475 0x169a7e8cda51035) (w 0x3f4e31e822f07b6 0x4527eac48b0aa5 0x125c2a94fd781a2 0x33360dd8ccc9fb3)) (q (w 0xc3a7edc12902a5 0x32b44b18b9d0d12 0xc3e2de860b1902 0x2f2a656c68b1ef1) (w 0x3f7636e86d91852 0x20127efc3110226 0x21127f0cdff1256 0x218a7f0cfe11b02))) (q (q (w 0x3f867f0884b1bfe 0x17bc7f08fc510d5 0xccc7d9815d124e 0x2f27f0c9751e46) (w 0x154c0eb803508ca 0x70432e8c291712 0x330449384cb0922 0x24ac4094cc19b32)) (q (w 0x33027f2c8691fc7 0x3f946bd8cbd1fbe 0x3f967918fc30d4a 0x3f9e78d82a51959) (w 0x32047f4c6811e9d 0x353c2624feb8b7a 0x1aec58987249a9f 0x1b642bb8bca9627))))) (q (q (q (q (w 0x109c1c84fed8dba 0x1b647f68fe89fdf 0x119405e81d69fd3 0x3fc66cc8b849fdb) (w 0x3fce4298f87135d 0x212c7faca5b1c45 0x3fde694884f099a 0x230a7fccda51029)) (q (w 0xaac6064ffb8282 0x240437389b5089e 0x14845f789ad171a 0x3fde1758ff71bda) (w 0x201447c8675151d 0x2fbc3db4ffd9096 0x191c7fb47b78a42 0x3fdc7da884e9fef))) (q (q (w 0x2e343db88129fef 0x220c45188510a42 0x1f527fbcff71182 0x2f3a7ffc7f7037a) (w 0x272455488f90556 0x70c09989010dce 0x215452d87e71242 0xa847b84aa9899a)) (q (w 0x40067b8837a979f 0x11cc801c50b0a95 0x401e5bd9000a00b 0x201a390cb7d0e41) (w 0x217c2908b8d0f6e 0x19e44da5009908a 0xa0c2ba856f07ce 0x259c7b8838117da)))) (q (q (q (w 0x1d746cc8b850542 0x2df4802854908da 0x296c3f38b8d0386 0x1b0c423882110aa) (w 0x1f821f3c647099a 0x36fc2a4846d0e42 0x2fb629080051af6 0x2fb4805c1c30fc1)) (q (w 0x14845f78b8d0f6e 0x40246bd83e7000a 0x2fd439043e79fee 0x70c6df87218a92) (w 0x35ec2908b8d0fde 0x21dc453884b10c6 0x7ba1f3cff707ce 0x1e3c37e873700e2))) (q (q (w 0x27246f482ab0c6a 0x223409989010dce 0x7be5c68d811242 0x7ba3dbc1ab1021) (w 0x2fb642788c510fe 0x2fb4804c52f1021 0xf9e32383e71142 0xa845f6cf710701)) (q (w 0x11b43ae8ff1178a 0x2e346df854916fa 0x35ec29087f50386 0x220c451885110d2) (w 0xf9c46088d1106a 0x12ec64543e79fee 0x3fde6f984c502c6 0x40363e381110f7d))))))) (q (q (q (q (q (q (w 0xf1a807c4cd1465 0x163c155844f19b2 0x1b9c4e38323136a 0x148463381331202) (w 0x259c1ab82c6878f 0xf1a163cbf5179a 0x113e1f383e50c8e 0x204a4dac1b91025)) (q (w 0x2df41634bcd951e 0x14845c685491b7e 0x2a5435d8ddc858f 0x16cc31c86d91dde) (w 0xdfc4618345056e 0x2fb22d9c24706f6 0x16cc7f84639978a 0x20c41f38fb510ce))) (q (q (w 0xf9e22788c1109e 0x219c6bd87b70fe5 0x213c46083e71f6a 0x2e3448743e7889e) (w 0xbac4468301166e 0xadc336444f97de 0x16ce2a4838108d6 0x1e8a487c4950f45)) (q (w 0x200c75a4a9585b2 0x184c336836f152a 0x188c2d981cb121e 0x3e4c2908d730dc2) (w 0x1a2c30582fd0612 0x320435d86bd0d5e 0x13221b7c963068a 0x201a18acb1d062a)))) (q (q (q (w 0xdbc64086af151e 0x188c80585b286df 0x35ec2908a8f0dc2 0x258c357834506de) (w 0xdbe1f3860b1902 0x20422d9c2d904fd 0x3204357836f151e 0x2d34430436f87ce)) (q (w 0x21860dc880487cf 0x35ec438490f86f6 0x70c3fd87fd089e 0x243c2908cf506f6) (w 0x1b62227c36f068a 0x113e22785210e16 0x1d1a54acbcb0db1 0x19d447c4747895e))) (q (q (w 0x6254dca9b163b 0x2e2c4114b379fa6 0x2fc40dc881a969b 0xb343db8b569717) (w 0x113c1b7884f1192 0x17641d28fc896af 0x1b5478686890d16 0x1a7c2c48b050bde)) (q (w 0x22743458bea9797 0x2f2c461489d9f6e 0x219c44e88c10282 0x2d5c3f98d7b06da) (w 0xdbc46482cd068a 0xdfa1b6c44f109e 0x2c1446147b78f6e 0x2e146ee879d1fa6))))) (q (q (q (q (w 0x1a0435d80ff0226 0x2e9c2f786190c2e 0x20c436e86d91e86 0x17bc34583e6913b) (w 0x213c1b686dd0db2 0xb343db43e7889e 0x35ec3f9884f1192 0xdbc46083e710ce)) (q (w 0x2c147fd43e7889e 0x213c46482cd0bde 0x1b741b7844f05fa 0x227443347b786da) (w 0x2324166836d0f6e 0xf9c227884f06de 0xdbe71d880486db 0x191c4238aa9078d))) (q (q (w 0x14f41b6869f0dee 0x2dcc59943e782f6 0x2eec605444f9eba 0x15245fa844f058e) (w 0x191c52d8b7d1b7e 0x70c42a8847099a 0x113e23b9002858f 0x1dd435b8a8f1009)) (q (w 0x36fc2a2854917ea 0x296c42a88470d86 0xf9e1f38861099a 0x3fda3adc75b0a29) (w 0x5823a3c4c50e8e 0x223465c416180fe 0x248c19347b79a92 0x22346a487090f6e)))) (q (q (q (w 0x21860368b728f6f 0x1c8244ec11116dd 0x191c37b4721971a 0x2aa65f9856c9247) (w 0xf9c1e3800503dd 0x23925abcbef0c8e 0x2d5c37b4b6f96f2 0x403c29e836d0d3e)) (q (w 0x70c290872096af 0x220c46883e70e43 0x13bc5e64b7396ae 0x1b0c7af85450eb6) (w 0x2dcc290888311a2 0x13be5ab89b516ae 0x148427789b51b7d 0x73c22044ef96ae))) (q (q (w 0x35546da4883820a 0x53c0a980e300ca 0x19643085e909ae 0x1d1a4dac1050995) (w 0x37c43734747820a 0x32aa5abcffd1c5e 0x1c845ab4b7383d6 0x11b45f7875d0f2a)) (q (w 0x349465489b70a0a 0x2d5e80280050a46 0x145f787211009 0x2d5c2668a33200a) (w 0x146c282854496af 0x229c6df8720970b 0x2e9c291880c974f 0x2d5e0028b571096)))))) (q (q (q (q (q (w 0x21c3d284810f11 0x16fc1da83ff0132 0x684257838509a6 0x15242358df3197e) (w 0x2d5c2908599074a 0x27f43ba448189de 0x120400286c308da 0x15242a28bef1b7e)) (q (w 0x12062668a33078e 0x14f41b6869f1245 0x1f82240c4810eeb 0x21845994b57820a) (w 0x216447287db08da 0x1f12599cd491156 0xb1e5f78721058e 0x36fc2a48b851666))) (q (q (w 0x377c6da47219a92 0x36f40718447008e 0x206c5c288ef120e 0x216447287db10c2) (w 0xb1c1f28dbf0a92 0x12046df8d490e42 0xdb434f89230a42 0x334440240e38a7a)) (q (w 0x3d7c3ad42c78f8a 0x2fbc6a48dbf0d86 0x1484071854513fa 0x12cc03486f881c7) (w 0x1dc426983ef004e 0x1d6c28a83b71bc2 0x20542d48f3c80d3 0x10c41f583bb1202)))) (q (q (q (w 0x6e4361854300d2 0xf9c07180050386 0x912034cbef09de 0xeec1f487f716e6) (w 0xdb448084d286db 0xdb65f78b8d178a 0x9140f58cab1029 0xeec1f48b8d178a)) (q (w 0xfb21dbcbef0c16 0x13241ca8e451f12 0xedc26984af0966 0x1d743af836d020a) (w 0x6e4034846d08e6 0xf9c07180050386 0x261c5f784ef0c16 0x1a607181b9101a))) (q (q (w 0x252c0438dd50031 0x1a3c1c982110f42 0x15fc0858109020a 0x16fc2c380f30e4a) (w 0x182c03483a50b32 0x38c0e581c309de 0x1dd407181b91036 0x1a680780e3137a)) (q (w 0x38e0c381831335 0x265a079c10917b9 0x3a9c5a0436d81de 0xcac04e85cd1be6) (w 0x201c401880d1fe2 0x1b0c4c3875a876f 0xaac63843e7800a 0x8e44d683510dce))))) (q (q (q (q (w 0x18d211ccbef171a 0x23e46f482270e62 0x1b9c48081330556 0x1a411b89211392) (w 0xf1e32383c70c8e 0x203440187470fc1 0x12060dc81c307d3 0x26dc277ce3b1035)) (q (w 0x39d41f44587878e 0xdec1a983e99036 0x38ec2c38549078e 0x29945e7837a8e43) (w 0x11c4085832b0eba 0x206c40b8803100e 0x31ac1bd4731800a 0x1cc23b8c75d0e8f))) (q (q (w 0x36fc2a48069170a 0x161c71d872107d2 0x6e41f4c549078e 0x1c8675087128b0f) (w 0x223403482370471 0xcac08687e08e63 0xeec1de8731100e 0x11ec0d381431b26)) (q (w 0xf1c2c381c31036 0x3d221e3c3e900d2 0x25cc398870518ba 0x1fd43fc82eb0082) (w 0x3e408289531f4e 0x70c1e380e10212 0xfa40a18005111a 0xf1e1f481a70902)))) (q (q (q (w 0x10543db836d100d 0x206c0028ecd17de 0x26dc23685051c76 0x1a42a485451b7e) (w 0xf9a1b6c1c3078e 0x11b46df836d17de 0x8e21f3c5450a92 0xbac193888d1c46)) (q (w 0x3e144808e9e8b0f 0x8dc2e08ecd0b0e 0xf941e3814300d2 0x1cc637b86dc8b0f) (w 0xd141ba86530bde 0x206c23d87211336 0x14f434f82eb064e 0x161c0dc888d0286))) (q (q (w 0x432193c3e706da 0x1ff4438810d8656 0xcac2d789de8e43 0x1e843f487f7012e) (w 0x1dd408688068eeb 0x1c8423d8d930776 0x6e40e5832712a6 0xdb41f381a70b0e)) (q (w 0x101a034c3c700d2 0x4361d2809d0b8e 0x1a41f481a70901 0x7946e987a480d3) (w 0x6c008801703c6 0x177c2f08de6864f 0x5de247817686db 0x1dc21e3c68f13d5)))))))) (q (q (q (q (q (q (q (w 0x28cc03443e7889e 0x38ec3e04069899a 0x26c2034ce3f00d2 0x9c2ba43e98b8e) (w 0x17ec3ea4027804a 0xe947a08402889f 0x78c7b6809d0b32 0xf1c4a544819ec6)) (q (w 0x100c22c83e30032 0xe9404e810d0e4a 0x3fc416b8f56878f 0x161e009839087c7) (w 0x3d8c24082090bf5 0x213c69488668903 0x1a47d647219186 0x218a3bacfb30dda))) (q (q (w 0x211443588691b02 0x1f1443c87d28f6f 0x1dd45cb888d8dda 0x1dd603487210f6e) (w 0x213c45083bb0ec9 0x28223dbc0691186 0x124431d8d69034e 0x1bb47e7810b1f66)) (q (w 0x1f546c087d28c77 0x3902480c7cd0f8a 0x214c42589238776 0x91c0d187f692e7) (w 0x275c480834512e6 0x35ec34f863b0672 0x3fc43ba87b70dda 0x18ee3ba87b70dda)))) (q (q (q (w 0x338428c8f8f1f99 0x1ede7d188448eeb 0x240637688791fc5 0x24044358b29100d) (w 0x1dd23dbce430f6e 0x1f1a3bac6ed0252 0x1c843db8775111a 0x91c427472180d2)) (q (w 0x14ea3dbc0691186 0x220425c8f31079e 0x3384251810b1276 0x130434a488d8dda) (w 0x19bc3698a030d3a 0x281c25186ed1986 0x275c5c78345061a 0x25640d3888d0672))) (q (q (w 0x18ec39087b70dda 0xc362b2869f099a 0x10143e1815f1935 0x20ac25189590eea) (w 0x208c2ca8d81076a 0x1bb42af821f10f2 0x20c44108835106e 0x1a418681e70022)) (q (w 0x42c5f88d6882bf 0x275a186c6ed034e 0x69c186833917e2 0x57c2eb872112b2) (w 0x57e3db86ed0d3e 0x3e4c24e83090e91 0xadc28c8e950ab2 0xdec0d383790dca))))) (q (q (q (q (w 0x1abc37686dd068a 0x182c63f868b0d76 0x3a52184c7b702be 0xde41bd82b7034e) (w 0xeec50745598dda 0xc542ac8f928c77 0xd1434586bb0612 0x1edc37686dd18fe)) (q (w 0x2c720afc15f0c16 0x22844088a8f0a5e 0xc563828f708613 0x2a6a2acd0091535) (w 0x42c489469d8a32 0x1c861a289a28da7 0x54c1cf85e90ea1 0x21423bac1bb10c2))) (q (q (w 0x378a446c8591756 0x91c446490181c2 0xe1a446c15f0776 0x2eac2c98db1180e) (w 0x189441685f50be6 0x22ac45388a30abe 0xe1e0af888d1096 0x18946c786731221)) (q (w 0xe12416c8590beb 0x91c416488d8212 0xe0405c8244905b 0x1da4146828b0906) (w 0x10bc537873d0c12 0xb346d88b051a12 0x21dc45588a70c4a 0xe1c2b3882d1096)))) (q (q (q (w 0x2e60af80690d86 0xd4c070809f0fed 0x27c443e8849068a 0x35e204fc8cf03e6) (w 0x27c1ca84cb01c2 0x3a2412280770f6a 0x236c443871103e6 0x237c45288cf059a)) (q (w 0x2e4436d409f80d2 0x1a2c3498379068a 0x21ac085893b0996 0x214c46f82cd013e) (w 0x27e0af87b70172 0x1f541c3ccd11029 0x27e05c809f0907 0x221c43587111029))) (q (q (w 0x237c45282cd11b6 0x182605c815f10a6 0xb941b587ed032d 0x124c05d80c10152) (w 0x1ed4058807f03aa 0x341c7c98adb1682 0x12e41ca83ab0762 0x42c49d84cb0d1e)) (q (w 0x1a7c2ec87d50c12 0x229446f883710a6 0x27c0af87b70172 0x27a4641874c8163) (w 0x1c465cb886a8c13 0x39143b4c0e91ee1 0x1dd4529838116f6 0x1c4411e87f70376)))))) (q (q (q (q (q (w 0x9140f5860908ea 0x159c058814300f2 0x237c45282cd013e 0x2e4429888711b6) (w 0x27e0af869f0bb2 0x57c42c8f2d1009 0x2e65de8f308163 0xff2058c2470161)) (q (w 0x1b6a2ecc40700aa 0x6430b8f651642 0x21c5de83ff079e 0x1c946f981a10f96) (w 0x12ec347868b074a 0xf3c7304087997e 0x12e41d08bbd1e62 0x20dc26284cb1102))) (q (q (w 0x3834085886a8c13 0x182407081050fee 0x1a7c2e988cf0906 0x230c0af8853013e) (w 0x2052241c0690162 0x26d43fb8a930356 0x2052043c3a5010e 0xb3404387d5149e)) (q (w 0x237c2418cfd01c2 0x27c05888c310a6 0x19fa043c06902be 0x364471186df099e) (w 0x1a4634409f8abe 0x57e5c18af68163 0x2c340af8321013d 0x174e2688db28907)))) (q (q (q (w 0xbac4758b2f12fd 0x4246144609834e 0xd1436e8d69152a 0x3ecc0d386ed06f6) (w 0xed428c8a7a8dbf 0xf947368ce1076e 0x1bb47d986090dbe 0x13444c443b780d2)) (q (w 0x27c45586099756 0x3eaa04fc2eb064a 0x358407081050c12 0x3a2404f8929022e) (w 0xedc03482eb11d6 0x2eac2e98988813f 0x120c45586250ba7 0x21c459a85d28907))) (q (q (w 0xdfc168881a8ba7 0x174c49e81a71c62 0xedc04f84831b4a 0x204a04fc0b1010e) (w 0x13442c843b79b4a 0x27c1db44838ce6 0x44c3cd409f957a 0x174e308879089a3)) (q (w 0x18263ed8f2d0f81 0x1b7e0948e031c81 0x3522182c0e50609 0x2ff20c6c18d1a9a) (w 0x1b7c04f471180de 0x49c1e184d8813f 0x13662598d9a824f 0x6ec79b80e92001))))) (q (q (q (q (w 0x1ede0dd87e08eeb 0x3ac23f6cced1125 0x263238eb30012 0x23221e3c5c7078d) (w 0x14bc3e0482d8ab2 0x1f441e383089093 0x27c0438069099a 0x2637680088613)) (q (w 0x36dc1f583990e09 0x1554715846b1cd2 0xeec7118519099e 0x9d41758c5d1252) (w 0x26224b9c35116fe 0x120e31289110906 0x399c13589731156 0x369413a8b7f1d12))) (q (q (w 0x8dc034892905d6 0x159c26683c7000a 0x21c04f83090012 0x21c18480090c12) (w 0xcac67d426b813e 0x17d62fa8fd08c13 0x257c10486091275 0x9ac1e385f510c6)) (q (w 0x27c1848009099a 0x1a3c1f445f5810e 0x212454d4609997e 0x1f1c10486090f9a) (w 0xc2400485f50fb6 0x27e04f808704d6 0xb241a88e8d1609 0xafc7878e9684d7)))) (q (q (q (w 0x1b7c04f426984d2 0x21ac2e98c7e813f 0x20545478b470d5e 0x21c7d981d10fee) (w 0x27c3ea80691186 0x1240e6823a8613 0x26b44948da506a2 0x221c04382370f1a)) (q (w 0xc2446f806911b6 0x73604f83e5119e 0x8a41a28e4b04c9 0xeb420c8319010a) (w 0x1f242658a650d26 0x42c49d832b0f22 0xc242e881cd10d6 0x20dc043869f07ca))) (q (q (w 0x3f120e6c09f0faa 0x2fc418c4309813e 0xcac49e8693034e 0xc24435810b1276) (w 0x1f5404381cd114a 0x18b413441cd813e 0xd4411c8c710a52 0x1e34024812d068e)) (q (w 0x1b0c22b89ad1252 0x159c46d8887046e 0x1a4461800911be 0x1f540e683c7114a) (w 0x8e604f84cd010e 0x24ec1958693157d 0x73411c886b0412 0x21e04f80870faa))))))) (q (q (q (q (q (q (w 0x21e043809f070d 0x1a604380690281 0x1a3c34285bb1a45 0x1a41868fb2813f) (w 0x3e342aa41cd8162 0xc747c5845f068a 0xeb401f8c4d1846 0x1a4c342810b001a)) (q (w 0x176c49d84b90d1e 0x3b2426942398d3e 0xdec0d385550a32 0xecc36d8439068a) (w 0x132c04382391852 0x24ec257868b0216 0x7342ed80b100d2 0x275429d41cd8d3e))) (q (q (w 0x2e211cc6ed19c2 0xf347df40b987aa 0x1a1405c8b41189a 0x24ec25c868f0d16) (w 0x2d7c18e40b99be6 0x2cdc4ed42698db6 0x38cc1c043099102 0x3efc2d382cd08c6)) (q (w 0xc240f2883f1042 0xfcc1fc8269068a 0x7341d082390172 0x1a2c349868f0972) (w 0x42c49d84cb0d0a 0x2c40348087099a 0x7bc28c8cf08173 0x1f4c3eb87cd0f7e)))) (q (q (q (w 0x6620e6c6470f8a 0x7345e481bb0a32 0xce44eb834506f6 0x1bb46bd80b90d3e) (w 0x1efa0ccc0690162 0x3d9c36c83451352 0x2c43768d7b0172 0x38bc3e041cd80d2)) (q (w 0x1c1211cc7bf03df 0x1fba186c0e91462 0xe1e6fd8ea90376 0x1f6c3df82cd03dd) (w 0x6ec75441ef8f8a 0xf1e08880e10fce 0x2c4376818d0331 0x1a3c57087c0831b))) (q (q (w 0x21c2628685095e 0x2e40c6869f0bb6 0x66408881ee8333 0x38740c680690172) (w 0x1a7c0c685db010e 0x6661848268831b 0x7be3768339171d 0x2c3c3828639186d)) (q (w 0x55445c806300da 0x2fbc5c681ef01c2 0x7341638b7b09b2 0x256467081a70a32) (w 0x1a4043869f0dda 0x736058818d0172 0x1a3c25c83a10331 0x132c342868b0d26))))) (q (q (q (q (w 0x44411c4199898a 0x1f0c3ed82cd0332 0x2a2c3f241ef8f8a 0x9a411e82cd068a) (w 0xe840f1883f1042 0x132c0cc868b0d26 0x3cdc3f04199898a 0x68a11cca4f0252)) (q (w 0x1c143f082c79ee2 0x5540a7806d023a 0x22e4527811116f6 0x20145b787b701c2) (w 0x6640708111149e 0x21c34f81cd03de 0x140c680b900d2 0x9f413c8ff08173))) (q (q (w 0x6363458440823b 0x16ec37684a307c5 0x7361a28f8c8333 0xeb41c683191932) (w 0x1f242658e710d26 0x7be195893b0f22 0xd2423a84f712cd 0x194c0c3817f06ae)) (q (w 0x1f020bfce9706f2 0x369405c806903de 0x7bc08587c083df 0x18d20f7c0691b4a) (w 0xde439b87970592 0x89c1a2872f0e6a 0xbc42f082ab04ae 0x36cc296804d05d2)))) (q (q (q (w 0x24847208329064a 0x21c2c481291c3a 0x7bc05c823700d2 0x384088823884af) (w 0x1a40f782570473 0x1e6c1958e7083df 0x12ec04f83a71102 0x98212bc4c50996)) (q (w 0x122c4e2898b0626 0x8b404484050b42 0x1f0c3cd819907aa 0x95c08580ff0226) (w 0x3bac7df41998b76 0x27c1d0888103ca 0x132c342868b0d1e 0x66411c85bb098a))) (q (q (w 0x21c03480b903de 0x31c389409f8162 0x1a4c63986da8173 0x15f418e41998d1a) (w 0xc5211cc6db03df 0x8fc122821900e2 0x66418c425786f2 0x3f4c4ed41999782)) (q (w 0x1fec41f4309871a 0x8e41a283091042 0x12e41d88f931d62 0x1a1434586930976) (w 0x158c085893b0996 0x182c1578f3e8473 0xabe2b18eb10b52 0x1f14184c1a30fcd)))))) (q (q (q (q (q (w 0x8e434f83391e42 0x2c40348087013e 0xf8e3fd87da862b 0xf8c0d18a6106f1) (w 0x1a7c19c8f21062a 0x1a4043809f0472 0x1bb415743158162 0x21c1a289db062a)) (q (w 0xabe0588069013e 0x8e434f83390332 0x21c04f80b100d2 0xc561e387c48333) (w 0xdfc0f58b6d02fd 0x104166845704ae 0x2dbc3cd87bf0fb6 0x1cb45bf8315070e))) (q (q (w 0x1a7c0028339055e 0x384043809f0472 0x664088811301fe 0x3f6a0bfc0b100d2) (w 0x8f403c87e50376 0x5fc0f188210f86 0x2c403482390d3e 0x20320bfc087013e)) (q (w 0x8e40bf87cd19a2 0x2c404f808700d2 0x3e4c1168aee82ff 0x1a1425d84b90722) (w 0x3db42b184c50996 0xcac0858e710b5e 0x16bc70e8abc8333 0x27c0bf80690332)))) (q (q (q (w 0xf541fe417f810e 0x1c9407f8391177a 0x83c0588cb1197e 0x15fc240861900d2) (w 0x3d8c1d285ad03c6 0x21c04f856302fe 0x216c6c088e080d3 0x272c422408791ae)) (q (w 0x1a9204fc86b10ce 0x21c45640b19f86 0x3ca20bfc069010f 0x2b1443141999b02) (w 0x8e645288a31096 0x21620bfc0b102fd 0x213c4298a5b1536 0x2874460423d899a))) (q (q (w 0x95e10f89cb1e56 0x1c612280711e29 0xb34099812d1336 0x237c0f9892906fa) (w 0x95c46188db119e 0x272c4334257800a 0x95e11e825710d6 0x22944258d2910c5)) (q (w 0x21c3748257055f 0x21e0a1806902fe 0xd4c0bfcd731039 0x213c7fa885284af) (w 0x1a2c52b4315899a 0x233c1758ff31bc6 0x1ba404f83150332 0x27e04385d70baa))))) (q (q (q (q (w 0x228411c85210e15 0x175c2ea86e9013e 0x39244224087810e 0x27e43587c710c6) (w 0x27fa0ccc5211535 0x133442987c514b6 0x272c5cb87d48473 0x39243e842398472)) (q (w 0xabc11c88c3109e 0x21e043809f010e 0x27e16987030e85 0x1ba411cc1990fb5) (w 0x35cc40642af8fba 0xdf6734837a862b 0x1a442d8fe110a1 0x21e446b43878dda))) (q (q (w 0x3f847f243c78dda 0x1bb40348387078e 0x3de420b853a870f 0x3cbc76085530d16) (w 0x1a8447843e39fce 0xf8c37588d707f3 0x21c1c38069099a 0x3d3c7f085d4870f)) (q (w 0x233c20cc6eb1f86 0x21c034838711c2 0x22b420c88a2870f 0xe1e0438069070e) (w 0xe1c439841910d1 0x1f12043c069010e 0x232a1c3c85b197a 0x1a404383871396)))) (q (q (q (w 0x32f44e587d08833 0x21c03483870832 0xeec500884e870f 0x216a1c3c3871c92) (w 0x1ba420cc8cb1396 0x106222bc069070e 0x2c0c53e441980d2 0xabc3e844818216)) (q (w 0x106411e84811c92 0x1a41c384570baa 0x1e47ed423d810e 0x32f47ff87d5055f) (w 0x1a447080871af6 0xe1e11e88531186 0x17542408e3f0fa9 0x238446183870dd2))) (q (q (w 0x8f60438069047a 0x32f41c3ce3f0f99 0x21c4508069115a 0x12041c34419847a) (w 0x228420c86e90baa 0x21c034823d115a 0x21c53c87dc847b 0x216c7ca8069047a)) (q (w 0x1f721c3c069115a 0x216c1c386d31f2a 0xe1e0438069115a 0x3f0c4898cc11e9d) (w 0xe1c7918cbd1fbe 0x21e11e80871af6 0x22b446b83f911c1 0x8f404386eb0dda))))))))) (q (q (q (q (q (q (q (q (w 0x38e440e408780d2 0xe1e23d8f9e847b 0x11f21fcc5ef13d1 0x1a411e44198396) (w 0x1d74803423d8a42 0x25ec236847316fa 0x8f446544578386 0x34cc043423d80d2)) (q (w 0x17ea236c23d0dd2 0x1c223fcd7b08fe 0xbac4d78133025a 0xb3400287ef1252) (w 0x2ac29081f317de 0x26ec3f44071859a 0x1c60388863025b 0x1c44348be10fe9))) (q (q (w 0x7cc1a989e480e3 0x235443887fd09a7 0xe1c3f3407180e2 0x11fc0388eed10b2) (w 0x1484043823d08da 0x1f6c4dd87be80e3 0x1c465e8e3f0f9a 0x21c11e846d08fe)) (q (w 0x1f440dd82ae80e3 0x213c7bf847f0fe6 0x32f42698866870f 0x230423f87f3070e) (w 0x21c11e8071109e 0x389468e407188da 0x2afa23fc10b070f 0x24ec2658693192e)))) (q (q (q (w 0x11fe085847f06d2 0x21c34b86ab0282 0x3ef405344d3847a 0xcbc43382eb135e) (w 0xb34460808709a6 0x8f4427846d1192 0x1ecc44e87f2814f 0x3f6c48e81a70376)) (q (w 0x1f4442780790252 0x21c45080a70bf6 0x10f413440a788da 0x132c34586930db6) (w 0x134e088836b1726 0x13de79d8b551095 0x224c47284570ff9 0x115e79d837f059a))) (q (q (w 0x115c42c8a5b136d 0x134c79d84cd09ee 0x59222bc0870bf6 0x1484637811714c6) (w 0x188c68444f788f6 0x11ec27b86a3194a 0x206a27bc68f095e 0x2e2c441453b9ae6)) (q (w 0x1a2c27b84190f72 0x106629081051ab2 0x120227bc35310f9 0x1f8223fc32f08fe) (w 0x174e23d89bb1952 0x14ee3fe83530a75 0x4b443845d38ba6 0x243a096c4190ba6))))) (q (q (q (q (w 0x3b843d3441986a6 0x243a2e9c7e7039e 0x1a2c2e98441068a 0x10643f381051ab2) (w 0x21c096884510b2 0x11b4053845708fe 0x2032038c23d00e2 0xd4c18a412d9c76)) (q (w 0x29c038812c862b 0x3f7c7dc85fa80e3 0x13343758f23122a 0x244a053c071010e) (w 0x84c30e412d9fbe 0x1c426683e28833 0x29e41e3887287c7 0x1f721e3c06910b6))) (q (q (w 0x29c1e384419f2e 0xf1e1f1807100d2 0xf8e05380690881 0x69c0bc8c9f0ffd) (w 0x23c4166837f0216 0x29c42d83c70dda 0x50403883e300d2 0x1c604380710a7a)) (q (w 0x7ec39b83470601 0x37b41138dcd0e5e 0x26b45bf83250266 0x1484711408785d6) (w 0x23440f9874a8267 0x239423d836c8283 0xf1e0d9814e82f3 0xf8e2f185e10b21)))) (q (q (q (w 0x1b9a0bcc179114d 0x18dc58844418a32 0x17842f286e288af 0x11fe0d8888a88db) (w 0x201c2e9cabb10c9 0x207c4428d728baf 0x17d6495881e8bc7 0x1fa443a8b45100d)) (q (w 0x22143fd4609865e 0x1bbc3fe46198c12 0x1bbc479461d8fe6 0x6244964639919a) (w 0x187431c868d8606 0x182417588850c32 0xc042b18e268c33 0x31b456685ef10a2))) (q (q (w 0x21646a588530d62 0x186442e884f0dde 0xbac44286a30662 0x223426146198c12) (w 0x1434496461d8996 0x1b4e6b987e08d43 0x182444285e30d42 0x1ac463645e38c32)) (q (w 0x1b7e1118aaa8d43 0x167c2ce805f0461 0xd040c781708e17 0x9f40b8418f81b2) (w 0x14041a089168e27 0x1b6435d84b9098a 0x1e8a396c5570d76 0x1c4a3a5c1c50362)))))) (q (q (q (q (q (w 0xf2c26f47138036 0x342c08a84c48f1b 0xa8c1224791896e 0x1ede0f98079148a) (w 0x1e32424c5371fa9 0x14dc63a478d8a6e 0xe346048e1a90f3 0x740098b871cc2)) (q (w 0x1a3c2d3487d8032 0xf82441c69b09be 0x30ba443c4590032 0x74213888d871a) (w 0x227624f80730032 0x2dc245cc5350e59 0x18ac373490f8d02 0x8c0a749158a4a))) (q (q (w 0xf0c51d402382a6 0x7e42b743c3844a 0x24f61608c4683f3 0x257e1ac834b1b6d) (w 0x1a5c2b185ab0b39 0x203404c87a292e7 0x3e4c261497b82d6 0x1a043458b9492ff)) (q (w 0x1140238594930f 0x373a2cacbe902a6 0x8c0a982f1008a 0x2e0452f83250652) (w 0xe3c1c884de808b 0x268e3778c329317 0xd141ad89530631 0xd4c6b949a985fa)))) (q (q (q (w 0x275e2d585829377 0x21324efc3551ae5 0x7a42d149f183b6 0x1a6c1e889fd83ca) (w 0x1a443249ff905e 0x281e3778d329407 0x26ba0b6c5bd02d9 0x1cea504c2eb06aa)) (q (w 0x1e621e2c3c50eaa 0x2bb250ec83f0c4a 0x1f2a518c1e903ca 0x5c34c8a7d135a) (w 0x1e242e4801b0022 0x5c008801b0c4a 0x79c1388e4e9477 0x27fa522c27d03c6))) (q (q (w 0x332441b88210b72 0x28243bb49ff8c4a 0x27fc3c485c91dee 0x4400d8e0b0efe) (w 0x27fe1f284cd002e 0x34bc3cc821f1475 0x4400d83310eee 0x287251dc1e9002e)) (q (w 0x4400d8ab90d4e 0x27fc3e546a7802e 0x28ec3538843148a 0x1a6400b80110036) (w 0x27fe69487988d4f 0x7a41978d2f0f96 0x4434c8d130eee 0x1e6250ec01b002e))))) (q (q (q (q (w 0x382c55c877f16ea 0x6c6898777143a 0x1a9c34c80170022 0x98c04b82e68d4f) (w 0x78c00b827104be 0xc9a131c27703ca 0x3af2173c2b705a2 0x1b0c66488350b56)) (q (w 0x20fc0f481e304e2 0x352c69f8788864f 0x287600d8011002e 0x287441b89a31df1) (w 0x7944058d731062 0x1f2c1aa827703d2 0x4400d869914fa 0x1ac45a849a3802e))) (q (q (w 0x28ee6948776943b 0x6c6a587890b96 0x1dda527c0170022 0x20dc2d885b9064e) (w 0x5c008801b149e 0x208c1978a44949f 0x268e36189a3149e 0x78c0f3832f157d)) (q (w 0x2b5c4ff8776948b 0x5c008801b0b8a 0x17541738dda949f 0x20fc3c085890c4a) (w 0xb9e00b80110036 0x2ac3f2cd5f0fc9 0x20dc2dc8777059a 0x20c441f8a4f05ce)))) (q (q (q (w 0x1a6478f8c890d56 0x4400b8a450f96 0xd4c3f240ab8036 0x29143e582eb135e) (w 0x5c00883310eee 0x3b9454f42e78036 0x6c4ff827703ca 0x27fa3f2c0170022)) (q (w 0x1f9441886eb1a72 0x29143e582e7106a 0x5c00883310eee 0x25d44ff42e78036) (w 0x2ac198877705ce 0x268c4218a450f96 0x5c008801b0d4e 0x3b6c09988308157))) (q (q (w 0x210a173cd291042 0x3bdc37487771412 0x5c008801b129e 0x28ea353c82b0b92) (w 0x6c17386a70662 0x2ac41780170022 0x4400b8a450f96 0x287442142e78036)) (q (w 0x1a5c2d8859f1b82 0x20dc0f281e91082 0x168c2cf863707be 0xb9c41b86970b62) (w 0x210405581e903ca 0x1a8442142e7802e 0x16f42c085ef0c16 0x7a40f182e7106a))))))) (q (q (q (q (q (q (w 0x5c4208a450f96 0x1e02173c01b0022 0x3c8c2e788310266 0x20bc2c4833104c6) (w 0x21046a588430156 0x20fc00d8011002e 0x29143e58a3b05ce 0x210400d8011002e)) (q (w 0x1a8628486c884c7 0x2602131c2630f85 0x5c74c83310b72 0x3be2353c1e903ca) (w 0x9dc0f481e50b6e 0x3a6c54f47e58d2e 0x1f9405389818b56 0x1a9c3bb83271086))) (q (q (w 0xb9c13188370d2e 0x2ac4178a450f96 0x9dc0f481e51082 0x5c008801b0f86) (w 0x98e3058caa8157 0x7a40f280171a2d 0xc9e6d2880a85cf 0x210c353cabb1005)) (q (w 0x10c421647e580d2 0x1f963f2882e885b 0x1f2a4d1c4350a21 0x131416180e1132e) (w 0x4425b8d5f003e 0x14ca4ffc0170036 0x27fc3f2477b8ef6 0x1ddc1668c7c8fcb)))) (q (q (q (w 0x138408b8db293ff 0x28c61e88a309477 0x29160f481e30b01 0x2ae3e187e50155) (w 0x266a3e1cc651855 0x30044e447e594ae 0x109a4e4c21f0eca 0x18bc3bd4a4f897a)) (q (w 0x5946b0833494af 0x78c2df89b094c3 0x170c4d84a6383d2 0xd141aa8b4c94cb) (w 0x29e661b831c94df 0x78c5404a7b9046 0x2a062c0861f03d2 0x169c1eb8a4f1895))) (q (q (w 0x79400b80110036 0x149c4014a4f83d2 0x2ac0e4847b0a92 0xc6c08883729517) (w 0x9c45404a8f969a 0x29ea540c1e903c6 0x143428489671152 0x79c36586c9068a)) (q (w 0x20e441381e3002e 0x28c42318bd29527 0x1e6428c89889463 0x6c545882b1462) (w 0x1382518c0170022 0x50c5188aab8276 0x2a2c41583cb0156 0x6c00880690f26))))) (q (q (q (q (w 0x1bdc4814a31802e 0x28c421386bb0576 0x20ac29e86471ab6 0x226403487931516) (w 0x28c600b801b0022 0x164e2c98c2d0b21 0xc72562cf9b0155 0x79c4118ac5068a)) (q (w 0x15d2562c0e103c6 0x2a0c0f045759506 0x17c4562857505fe 0x7860708a311086) (w 0x355420a85031889 0x10a468084af11f6 0x1e642c285ef0c3e 0x343c7b183a5105e))) (q (q (w 0x6c13880ed01ca 0x7a40f180170022 0x3844218839104e 0x2a0e2f78df88aeb) (w 0x210c0f483a50b0a 0x78c0f3831d068a 0x20d42ba8823158b 0x191c07080ab03c2)) (q (w 0x7865188a8b1056 0x11c45b58065105d 0x152c33a86b30576 0x17bc28681bd0d92) (w 0xe945628585186e 0x191c54085c70eee 0x20e441381e903c6 0x28c44218a8b1056)))) (q (q (q (w 0x19600b801b0022 0x15d633b86c50605 0x193c23882bd1525 0x15d453986270c9a) (w 0x10a445486cf0a06 0x1ddc2c285ef0c3e 0x3d8c1f483a50f32 0x7a40f182710c8e)) (q (w 0x210c545882b104e 0x1943e581e11462 0x20d400b801b0022 0x3d1c3bb40658156) (w 0x5c00d80110156 0x315c08d807c87d3 0x53c0aa8043004e 0x17c405588270392))) (q (q (w 0x28c442181e100ca 0x1961f482371516 0x1f60f481e314c9 0xb44130809b0f49) (w 0x5c008801b056e 0x29ea0f0c1e503c6 0xfa61a2835506b6 0xb3441085cf03c1)) (q (w 0x302c0328a8b1056 0x1a5c4c040658156 0x7943238ef883c3 0x11c634b827703d2) (w 0x79c1a2835b14f1 0x1ac4566801703c6 0x15722baccc91046 0x3f9c08a82130322)))))) (q (q (q (q (q (w 0x293c4b88c2f025a 0x15d44218f230dd6 0x1a5c05581430b36 0x11c42dc87770b6e) (w 0x19441881e10efe 0x191c0f281e904ee 0x11c600b80110036 0x9dc321853701b5)) (q (w 0x7940f486970b4e 0x194418864708e2 0x1a8c5378acc88e3 0x2ac442186b113fa) (w 0x20c413b86470dd6 0x27fa2bac69700ca 0x9dc0f0877f0c46 0x6c32381e503d2))) (q (q (w 0x1a922cdc0170022 0x15d434b859b0b72 0x7a413b81e10efe 0x4400d864703ca) (w 0x3a640534575802e 0x7842ba88431e4a 0x7a40f280170c8e 0x20bc032883104ee)) (q (w 0x9c4547427788e2 0x208c13e81e303ce 0x1a8c7de855a84fb 0x210c1668cc904fa) (w 0x1dfc053877708be 0x16dc2dc83df08b2 0x9dc2cf85a70b56 0x79434b8471105e)))) (q (q (q (w 0x6c032883103d2 0x1dda053c0170022 0x1e6413e832d16ce 0x5c008801b014e) (w 0x39743e541e585fa 0x4400d884303ca 0x79c1f441e5802e 0xe020f4c1e3002e)) (q (w 0xb34055880b0362 0x191c54085c50eee 0x210c0f2883503d2 0x79600b80110036) (w 0x4b46a783111fd1 0x1a742ab412d8dd6 0x4545918191105e 0x50c6a78fe90b8a))) (q (q (w 0x6c05387990156 0x4b437580170022 0x20c40f28f2307ca 0x3f72053c64700ca) (w 0x3f9c08a855d0322 0x29c19942779226 0x191c1f2812d04ee 0x2ac0a180110036)) (q (w 0x20c40f286eb1e46 0x106454a40a780ca 0x266c3e5412d8dba 0x38409683450622) (w 0x29c415807d1226 0x4400d82710c8e 0x7943758f23002e 0x1d1a032c0651062))))) (q (q (q (q (w 0x10c037811b0e0a 0xaec3c0814f02aa 0x1a43c98839104e 0x6c00880651132) (w 0x261a021c1bb002e 0x10c48686db1422 0x191c18e80e1185e 0x1e4c0f181e704e2)) (q (w 0x6ec032889900d2 0x6c00b801f0156 0x2ac0dd8bf10022 0x4400d8017003e) (w 0x10c61e88428087 0x5c00f80ab0376 0x200a00fc0110036 0xc741a28043815a))) (q (q (w 0x2ac0f181e70222 0x1ac4747401f803e 0x1f2c68f880a80cb 0x6c00880ab003e) (w 0x1a6426f401f802e 0x29e00f888c80fb 0x36ca096c01f1f5d 0x78e31289891806)) (q (w 0x168c2ce82b30c85 0x149c0d989b683cb 0x9c62db8c4c83cf 0x194a13ec5c313b1) (w 0x1a5c13843e9859e 0x10661968bc684e3 0x1614238c2951565 0x16e4533455b853e)))) (q (q (q (w 0x150a2bac6970bf6 0x14dc06e459b8a36 0x193e29a80dc8c4f 0x276234eca5111e1) (w 0x18ac56346c59a5a 0x77c1c946cf91ba 0x1a0c27180dd026e 0x1fc3c947478d1e)) (q (w 0x2443c9407f8116 0x39437e408b810a 0xb2c0da83808f4b 0x20d66a78912904f) (w 0x28b2240c5cf0901 0x14242a548398392 0x22361eb84568a13 0x9bc14782990ce1))) (q (q (w 0xa661668dda851f 0x3d62338c0e114a5 0x18342bf4981807e 0xb3441d49fd8b7a) (w 0x28b60d98ca693ff 0x1a6c2ce846309bd 0x118423184e09463 0x299603c8c10949f)) (q (w 0x29be37f8067175d 0x2a82539cef51899 0x190a53cc69b07ae 0xa1c1c042b5856a) (w 0x19c515428d851a 0x34406c81929457 0x29ee25d8c548327 0x2e22540c1d30aa9)))))))) (q (q (q (q (q (q (w 0xdc40cd4a8b852e 0x10ac1cf4195832a 0xe7e1ad84fa86e3 0x13ee37785bd0d59) (w 0x172c2dc8c8f04ed 0xcdc19986eb1646 0x14d405a4a8f9a16 0x2a862488d349527)) (q (w 0x370a4ebc56313ad 0xa0c1834ab18b92 0x23fc1084ab3850a 0x87c55b84da91ff) (w 0xeec098852f10ba 0x2ade4c488e289b7 0x1c7c06fc88501bd 0x22fa562cf23020a))) (q (q (w 0x3c8c2fa4acd8bea 0x17d44b888be8beb 0x2cfa2facac51e46 0x32640b584c5006a) (w 0x22fa562c1d1136a 0x1c7c40f89711b4a 0x17d679185f50e3f 0x287c55f8c970995)) (q (w 0x349a50fc4c50d26 0x170c0034abf836a 0x30241e58012800f 0x2b864a984c495b7) (w 0x12dc2eb4aed8a1a 0x2c361d584ca95df 0x2c3e24f84930e91 0x174a588c5c514d9)))) (q (q (q (w 0x2c762de88071a7e 0x21c469c8d4b10d5 0xddc4a94b298b7a 0x3fa441a8807068a) (w 0x211459482cd10ea 0xdde2de88711622 0x154c0ac845909c1 0x21c2594c5370382)) (q (w 0x21ac58e8b339a96 0x3cb44034b1d9a72 0x2c7443a8b9d10e2 0xddc352869910ca) (w 0xdde69c8b1110d6 0x1a0c4a583a504f9 0x1bbc599427d8d0a 0x2c461bb86eb10ea))) (q (q (w 0x65258ecbff1349 0x29605283af0ab6 0x2a4c3a48b1d0202 0x7442b188751046) (w 0x2de20d80b6875f 0xe42c08ba90335 0x29c05b89d9142e 0xf5c1d7813702ae)) (q (w 0x1bbc4388d41189a 0x16ac2b18d3b0d2e 0x21ac56b860903a2 0x2de1bb86eb1622) (w 0x118430f826f0e15 0xea450b83df0b02 0x158c539805d13b2 0x2962b180a5001e))))) (q (q (q (q (w 0x10f427f8ba90325 0x36447f89d70b02 0x55c02e80a50f96 0x34ec34b86ef14e6) (w 0x18240e885ab0ac6 0x1bac588886b15ae 0xf7a052c0b706ee 0x2b9462683f5150a)) (q (w 0x1a5c37789d912de 0x7442d585631a76 0x2c444358ad70c12 0x29405b83770dd6) (w 0x17c13781e081b3 0xe8c21e83df14aa 0x55e20b85630b56 0x7940ab8d47195d))) (q (q (w 0xddc37780d9082e 0x158c2d58d3b0d2e 0x2de05b8b1110d6 0x2dc0808f1102c5) (w 0x2b5c30481d1014a 0x2c4443585ab0ac6 0x58a052c3770dd6 0x37cc03840b78202)) (q (w 0x17d41988d0b10ca 0x332a06cc875014a 0x36a06cc0d915de 0x2cc45cc40db8d32) (w 0x21a42d885c910d6 0x40676d8845014a 0x1a920abc1d51d55 0x131443286850202)))) (q (q (q (w 0x17d47d9815d12e2 0x4065ff88750dd6 0x3c6c15286bb0e91 0x20d40ae855d0382) (w 0x21d437585f5014a 0xe7a080c10117fe 0x7443d487e905a2 0x335441a416383aa)) (q (w 0x74459d83788327 0xb340c988750aae 0x21c4080869f127e 0x58c5678c768327) (w 0x21a42fa85f10202 0x1a5c4358871014a 0x1f2a0b1c1930d52 0x349c4224193826e))) (q (q (w 0x33bc40387a9036a 0x58e08081631db6 0x21aa0c9c1390325 0x26941da83779756) (w 0x174c411819309c2 0x1bbc43886eb10ea 0x21a406c810102c6 0x201a052c807014a)) (q (w 0x36605288671c76 0x2a1a080c5cf0d49 0x1ba47e34163859a 0xb344e68806873f) (w 0x29443388710753 0x2ac406c8864875f 0x21144318875075e 0x1ba44a740d98666)))))) (q (q (q (q (q (w 0x21c41d48844875f 0x3647918867075e 0x201a06cc86310ea 0x219c1d4c7c71882) (w 0x21d434c8f4f1a26 0x36643180d90b9e 0x201c06c8da510c9 0x156e71f87c681b3)) (q (w 0x174e11b869f127e 0x6644388ec70ab5 0x21d406c857510d6 0x272c56b886a8ab7) (w 0xf942ad884500e2 0x21c22adc87501b2 0x21d40388199173a 0x32d22bac0d907ca))) (q (q (w 0x1c42ba886b17b6 0x21d429080d907ca 0x370a2adc55b0ba6 0x149c40345758b96) (w 0x15d443889890ba7 0x182643a855b10ca 0x313a30fc1b9100d 0x12dc617839513c2)) (q (w 0x156c432861f0d32 0x370c43880d908f6 0x21d4304886b0b72 0x137a304c55b10ca) (w 0x30d425b8699094e 0x36403c887108f6 0x156c4328609108a 0x187e0068114894f)))) (q (q (q (w 0x346464783e1098a 0x15ac25b869909ca 0x50c0de84a712ea 0x219406c83e510ea) (w 0x1fa430488450ab6 0x12dc665819287c3 0x21941f087c7094f 0x2cd4373470b8ab6)) (q (w 0x106c1d98b9d11ff 0x21d429e83e50a72 0x1f2c1ee80d90c12 0x25c42618ccb01f2) (w 0x1c2c2b084e51a32 0xf843e384b70ba6 0xf862ad88650d32 0x165a385cd5f0f8d))) (q (q (w 0x182442280790392 0x1c2c2ad886501b2 0xf862ad886507c2 0x29411b83331e45) (w 0x156e43a83e110ce 0x20d413b80fd1fad 0x3c7c3758d0b151e 0x21d41f2857504ef)) (q (w 0x159c1f08867014a 0x15d62ad884501b2 0x21c47f38d4d1535 0x21947e18f4f0b96) (w 0x159c2ad88450aea 0x21d437580d907ca 0x2bf22adc3e110ce 0x154c58787a905a2))))) (q (q (q (w 0x21c454d85190e5a 0x1bac06c88651fd6 0x21a41f0886710ea 0x171419945758ab6) (w 0x15d434c8f1f0d4a 0x21d4375855b10d2 0x156e1f08867014a 0x21944ba8d3904ed)) (q (w 0x1bac2ad886b0bf6 0xf941f08867014a 0x2b1a06cc87501b2 0x67c3bd43e18c46) (w 0x15d642487488ab7 0xdde1da83d106ed 0x1932304c2cf1c29 0x6d41bf464d88f6))) (q (w 0x21960bd89528e17 0x25be15b870b100d 0x35427184f90d29 0x12dc26280d581a2) (w 0x542c5630d36 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,1121522215256924358),(4,1139543212245655721),(5,212945635877918577219155836932),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,1335409),(17,17593863946245),(19,59380405968901),(24,114362699792517),(27,98967322140813),(33,10939236377),(34,3911007005393234894870),(50,8389533756),(52,16979533911),(56,1139536063473451095),(57,1013429776952729733),(61,653661659850286218500846436356),(62,1121518367436062918),(63,7895895594564756512854),(67,262474119663534943666920865832),(69,7895967656007152246870),(71,8560226109437798129797),(79,277330607474187983474303238160),(80,123151745196057),(82,1121520014354227252),(83,968354193227153521),(85,1335320),(86,4026785817),(88,9445872513349783945416),(90,1108007568822427798),(91,5903665252851260653701),(92,1033125767164584837124),(102,10404368998033204142103),(106,74357276821027540949966995),(108,136901278269492),(109,136904097587398),(110,1108007568553951367),(111,138548935303221),(113,51130847731741),(116,14942159953224739758086),(121,1080948033208762480),(125,139105000063037),(128,1153058410314932393),(134,1031438677367398553),(142,1153060609002528949),(147,463922444504342535),(150,80273342496881),(153,56631359103049),(158,14362542231),(159,140752589160543),(160,125351506649129),(171,1153054010858741905),(175,56630687899670),(176,55616491349509745386070151),(177,62125158686745),(182,616566985794377865346520776836),(183,14499546182396724600850),(185,11879063581),(186,70125593482758460514418760),(187,8560329695528098078856),(188,131954817982561),(191,136347495702588),(196,6241361941),(198,626470203840244957347201654932),(199,103914654621847),(201,7932910683750807928884),(202,76168968238295280820322444),(204,508963389251969097),(208,125907571744921),(209,4026769433),(210,1013428127551529120),(219,85771571437601),(224,140752589545632),(227,436871705521192977),(230,1548449),(237,8412530502476195242009),(238,2150098844208105591415719610859524),(239,125908175495301),(240,75264487748623469882228902),(241,118210788466791),(242,74357793388417197140459718),(243,508960089106014233),(244,10939768893),(247,71637304308265030409142420),(250,117653515739159),(251,55528894341140),(252,486444291670253573),(254,10773132750418941878276),(255,10773348923201055662084),(256,88255274414892394825711620),(258,9335097462319832473769),(264,810742502202318980),(265,1153060606586691772),(266,1026919682631049348),(272,262474118076930293647676858374),(275,10847144907794660253702),(280,95668787273862),(281,126455515512999),(282,126455515504774),(284,72541157451000251958239256),(285,279806489176274883393993629702),(286,139104865747031),(291,6912925737),(293,101716705206406),(294,1108003719927357575),(297,10773132750418941878293),(299,1116958684795543581),(301,55531914371117),(305,1139543212379906212),(308,5132068672287477118409156400136340),(309,508963386298875949),(310,1806001728584532012),(312,75264155684696749931561094),(314,6912925703),(315,5132066196407398642239043458728088),(317,68726725271643),(318,9298280545262623301833),(319,102266259734690),(326,7315234848),(327,9445818460808271995045),(329,633901471333153050184327495884),(332,508967237542551593),(335,1067448230181314708),(338,140754468610253),(340,3355828239),(343,391853302507372569),(346,131957436039311),(349,15369691337),(353,14429888665),(354,8032114009534794968867087099314217),(355,1819512526661197849),(365,837766848812695697),(371,9076843046386605293731),(374,32989308690452),(375,29139474219027),(381,102266662445202),(386,391842306787057683),(388,756690503332069401),(390,1002753497152480338513062150150),(391,9445872513350387933352),(394,900773256620318749),(403,80273342496855),(417,9187514498681872695496),(430,238715522013962260),(433,307041168527758110209454997532),(438,16107003984),(439,92365487005736),(440,1459221260285812740),(443,64987179291719238857564212),(446,1819512527131099168),(449,80273342496835),(450,70126147096801536703266948),(451,1121499673456222356),(453,224307217989731),(454,887298196832829572),(455,896305396087570564),(456,950348591616016516),(457,124804368744580),(459,4169419074803425943564),(462,981902380337037398),(463,1139547611433148617),(468,98966247841844),(471,1139547611097276600),(473,1026932878649892996),(475,15301640279),(481,56630687506439),(482,2150148367250544283765036835766278),(483,436866207963070484),(484,12027736550504854511622),(492,999917328669024391),(495,963883583378350214),(496,16040042590),(497,7181492294),(499,279806488991789446951831076893),(500,508966136889810961),(507,7748515315452566896805),(508,130299711848489),(512,71637415024765417651994760),(517,8892375602350102446216),(519,127008023060630),(521,14428897333),(522,15053020595190753755202),(524,136904701288617),(526,932334193106534532),(528,563003286044237904),(529,986377388634980484),(530,17593863929875),(531,119860593524899),(534,51132458672198),(537,490936345016475718),(544,1826926),(551,9334863232799689334808),(552,4058707082415199346758),(554,1121531560635859113),(555,74357830281905344760897734),(566,107),(568,779213455983091860),(572,563003284902903825),(574,436900845800652817),(575,68723033759769),(576,1121506820281933977),(577,62129319895063),(578,436900846203641888),(595,968372886200049716),(598,594281344819665938696702656648),(600,51683154124822),(602,1801492083522560018),(607,1040449724912705683),(616,6678405983749633261592),(617,1139542662422372509),(620,51682885181459),(621,76168525300233388897673247),(624,122060220711062),(627,1013428127551529110),(628,70126220933327874010955926),(631,131948912320599),(635,454900949316870173),(637,1121528813736173752),(638,118210788769917),(639,138554573168781),(644,563003285104599072),(648,262472305979671133941301526556),(669,1080949679992873013),(671,1010196855158174857030877593632),(684,8264650308411063984201),(685,17614218290707897344691027106951602199),(688,136904097587350),(690,15436906723),(692,4501496501875354517541),(693,680083678659084313),(696,9335092931777203462169),(698,633893310235216825860354375732),(707,65894242622850079749456006),(713,98531513046213137300832328),(714,3800484196624749502471),(715,118199647674376),(716,125907571515539),(717,436899747497435216),(720,1071984270166769830),(722,1031423831812808851),(729,8892168410377017901201),(745,98962556837940),(747,117659824791604),(748,1044949476249731207),(750,15369216133),(753,9482761497894420971673),(755,127008492937366),(756,15089828501747556081668),(757,62129789788230),(758,1368086),(762,1121520014622662780),(764,309519165997544756919495245870),(765,1139537711398584407),(767,68727664844845),(769,13429788193594314358828),(770,13429734148748914294828),(771,13429788193594314162220),(772,508929300431577105),(777,77380587593335930254500013),(780,77682782190751096599945312),(781,71637304344289428509073540),(782,8560320682280120287385),(783,6641530511650192507015),(784,1135037413527748780),(787,9076811512392852299911),(788,62129319985199),(794,13503521126143398363182),(796,9482761497890326970464),(797,3800421132488487018521),(799,131957436235982),(800,131957436235950),(801,131957436039342),(802,131407076245678),(806,508967238280945737),(807,9076811514592211124359),(818,1652879341253935148),(819,4026769425),(824,671076479404343321),(838,562982942327324701),(840,76171514145718367237251220),(846,9150665990445231054880),(848,563017030879158349),(851,10939768919),(858,68726054076475),(863,9076816018191838306482),(864,138555311210682),(866,76171182117838041390915780),(871,68727060684848),(873,85768417017884),(875,1112492474403037348),(879,60480052568111),(892,1751936540138848260),(893,47834259308569),(894,1769950938648330244),(895,1787965337157812228),(896,436871705521209361),(897,1751958533056086060),(898,1823994134176776196),(899,3318039),(900,1842008532686258180),(901,3221479441),(902,1237045),(903,3318025),(904,454903699236659205),(905,10940022939),(906,34155733401255486446313493),(907,3318037),(909,3252503),(910,6509895697),(911,138548733771828),(912,12684894256),(913,3350811),(914,1794244),(916,3252517),(918,1153060607929073883),(920,9335169525961855860924),(922,3350823),(923,1769972931565568044),(924,549710364806472495737670254724),(925,1783483730447679532),(926,14499618272979467206722),(927,1819512527466643500),(928,1842030525603495980),(930,508963389318750249),(931,1031449124137525401),(932,981897982156111924),(933,9663946777),(934,360328106927792153),(935,3318085),(938,3252551),(939,3318087),(940,1826854),(941,307041169708493860410606764060),(942,14942340130748496445506),(943,14610298737421724516418),(944,1787978535861379090),(945,68727664943149),(946,6912786473),(947,2271892347914856037619194541916176),(948,262463237855234218180017823750),(949,3318097),(950,3318109),(951,3318111),(952,279806488733480985624857280541),(953,80273342496875),(954,32038969397186930246074374),(955,756685010740740136),(957,2150173131189928875084353894891550),(959,1026900988382969956),(960,900800198816596040),(962,1134987379439861884),(964,1080944183911415920),(966,9076811512392852299977),(968,968372886401384594),(969,963850593599782998),(972,1035908187637710950),(973,684627416702812184),(974,1008886589873487968),(978,118779396986059571631013892),(981,123160269275341),(982,1153060609002791112),(987,3726571094802340061209),(993,463924642991120452),(996,1482899),(997,810728206269186100),(1004,1013431975439237265),(1009,9298280544712867446968),(1010,14093353013),(1014,16106971203),(1021,7583793193),(1028,9187383865151929393302),(1029,80273342496798),(1036,67077122302031),(1042,71335072983970160288530573),(1043,32988100550673),(1044,4422080338314117699579800034803847),(1046,8855446018328407760969),(1049,138546786803735),(1050,1153060609539834004),(1052,81920126033942),(1053,8389042224),(1054,1121523862913589405),(1060,1153045214095073481),(1067,67627347927078),(1072,184665178854596613),(1074,86321931657268),(1079,4706083583113257596556229586518148),(1084,9445746393866841956512),(1086,4564081967666118052877509807964262),(1088,110511791440006),(1089,8781690632659889864870),(1090,138548934582325),(1091,8486484173537817460935),(1092,2251609936497483573855380341899308),(1093,8389042208),(1094,74357830281905344760963279),(1095,2150098844208105591415721020260358),(1096,1085493419378811016),(1098,1117012568181407864),(1100,1116972980930379896),(1102,8302016736099592421521),(1108,68726724976693),(1116,1153060607929049303),(1123,32988906012713),(1129,7583793197),(1134,62128782958640),(1139,7583506449),(1141,5838880799),(1143,391830761847857172),(1147,4026785821),(1148,463922444504809545),(1149,463924093772251215),(1150,1024094),(1151,1080990366486478900),(1152,671091873372586025),(1153,9445872513900076630220),(1154,108313439240333),(1155,436896997308620825),(1156,56629546762262),(1157,463922444504735766),(1158,1080994217999245484),(1159,138003139313814),(1160,8188207207),(1161,1153060608935755924),(1162,7584096335),(1163,102265387180181),(1164,1237042),(1165,8043501078399339872396),(1166,40133852315665),(1167,1955571067137462280200),(1168,770070),(1169,56630687899673),(1170,2056340),(1171,140754468831380),(1172,434198),(1173,5838905375),(1174,8389361724),(1175,1044962113653235737),(1176,115462211010693),(1177,115462211281029),(1178,8744567407048492089396),(1179,140754468921580),(1180,60480052568134),(1181,14094344345),(1182,68722496970784),(1183,833250051756556328),(1184,1153058407294894249),(1185,8707894651363880632489),(1186,1040449725517078678),(1187,60479448473622),(1188,7933005284632488460420),(1189,14094541001),(1190,1153058407294869673),(1191,1153058409979388088),(1192,6825997952935096811548),(1193,84122639171612),(1194,13758963860),(1195,6641507992001781465140),(1196,1153054010859135136),(1197,3557064724),(1198,756688860037414952),(1199,309517049860838085356178350126),(1200,1116976830227611700),(1201,1153060609002873020),(1202,1080948033208582196),(1203,262470492037476332793191841836),(1204,140754200223928),(1205,103366442524819),(1206,896315842521899142),(1207,98967925194769),(1208,1761428),(1209,1121527164602982598),(1210,139104932995303),(1211,1044947826982305928),(1212,8187682863),(1213,55616491349508640773226512),(1214,9445854497302006636713),(1215,125908712833230),(1216,1351813),(1217,626470203840213424454034014365),(1218,8301741982433502462088),(1219,16846086294),(1220,7584145502),(1221,74357129229031411410845828),(1222,77380144857964063808397509),(1223,6308945942),(1224,689133764974657566),(1225,1040445326731427912),(1226,29140413816852),(1227,3557007380),(1228,68725986730013),(1229,4026966036),(1230,3557007385),(1231,7583637536),(1232,131957436063918),(1233,269902968640626434001976442908),(1234,8523395679379461947524),(1235,135254830145686),(1236,6789217068524472606781),(1237,85772108537880),(1238,434214),(1239,454896551270432809),(1240,1044961022799585444),(1241,563000534983155732),(1242,13154623641),(1243,508960090515644448),(1244,3578997135614520008726),(1245,53329870970909),(1246,10201341985),(1247,13540387581146570522690),(1248,2271904730338006202848682145497134),(1249,68722698223645),(1250,131957436039345),(1251,770099),(1252,118207567159337),(1253,56631359103017),(1254,6509953055),(1255,684609272277180440),(1256,1080947479962525720),(1257,83571273113624),(1258,9076883578784056991945),(1259,1121523316177797284),(1260,76171182117838041390874820),(1261,1139514621721690274),(1262,463926290513526825),(1263,68725986730015),(1264,109406776270916),(1265,62128917127235),(1266,4026966052),(1267,118199647674390),(1268,62129655382057),(1269,9335097462319832735945),(1270,62871706505693199774892168),(1271,9445872508947844579485),(1272,68916667739741308687400985),(1273,9335160511064878760114),(1274,508960090381426713),(1275,140754200363239),(1276,563012079385387040),(1277,64684910555966184312061977),(1278,9187564042126802657476),(1279,68727060471849),(1280,53332152991769),(1281,1139528365549494324),(1282,3579060203602160377881),(1283,136905372786913),(1284,68726255165481),(1285,262471701406026817888745537580),(1286,62128917299217),(1287,328801260268757017),(1288,83015275585556),(1289,563017029805252677),(1290,7382818854),(1291,108312969494662),(1292,109959552180296),(1293,1085494517682479270),(1294,1958013),(1295,8597011500197165080724),(1296,508960090045882393),(1297,756683907134595081),(1298,9335097462319832473764),(1299,2550390809),(1300,83019436843078),(1301,40134322102279),(1302,436896997979709465),(1303,238708374114467845),(1304,70126220951342273326080198),(1305,14362091615),(1306,1121523314164293729),(1307,508960090515644441),(1308,56631425687559),(1309,122060220711022),(1310,1044961022799282309),(1311,9298280544712867512544),(1312,47833453846550),(1313,328785314934104086),(1314,129757943210147),(1315,401455),(1316,562979093835128852),(1317,238708374114582547),(1318,900767759061950487),(1319,131406069620886),(1320,62126433837088),(1321,328785314934104084),(1322,71335183677961894102401192),(1323,18445188631978360631351094354817597470),(1324,3726571094801937383449),(1325,963862685744357416),(1326,810701262730567705),(1327,3154378774),(1328,74960817217960544197329044),(1329,132506520723619),(1330,463910896545333273),(1331,1121531562716111001),(1332,1286291),(1333,1076480171736342663),(1334,1153058409375146137),(1335,982946456523914255214187790340),(1336,8389402711),(1337,74357498236005667501834391),(1338,9187383865151929393300),(1339,62126433763345),(1340,1040455223410835663),(1341,13154820243),(1342,1121531562716209305),(1343,328789163828887577),(1344,1013431975908974737),(1345,15905824828),(1346,1040457422702567571),(1347,3221479449),(1348,14430011540),(1349,108312969576589),(1350,68722698199065),(1352,828761848245551251),(1353,1108009218089869462),(1354,140754468503740),(1355,463918595274170393),(1356,508963388580765721),(1357,508963389050642505),(1358,901171),(1359,1121523316177813670),(1360,1121528813467713743),(1361,1108009218089869510),(1362,135254360244374),(1363,900799093062967305),(1364,59380406665284),(1365,8191322751508778467462),(1366,1121531562515046584),(1367,8412562077158187901096),(1368,1139547611097391305),(1369,29140346839060),(1370,33551491928950896100589612),(1371,1135033558256984158),(1372,136904701452472),(1373,8389320735),(1374,10201260056),(1375,2751717393),(1376,1153045213423935648),(1377,68725986730009),(1378,8301863584571713593492),(1379,8389509214),(1380,9445818456958974943392),(1381,1153045214363574432),(1382,138552827412533),(1383,1153045214564450385),(1384,138552827412575),(1385,828750302635278469),(1386,115458654150789),(1387,136904701681848),(1388,846777897163571353),(1389,8043748802220925706402),(1390,6912983081),(1391,109408319979558),(1392,115458988998684),(1393,8855401035659521876039),(1394,9076843046387410083975),(1395,115461875736729),(1396,68727060881502),(1397,1022420481855627428),(1398,7748321630426986422324),(1400,1013430327111630998),(1401,8389492828),(1402,8892371100950437871782),(1403,463918595878494230),(1404,1135011021691650204),(1405,8449437547608159715461),(1407,8560329696077853819015),(1408,14362534021),(1409,2023572),(1410,62129655570480),(1411,131951059410985),(1412,563012082606874641),(1413,1121523314768552084),(1414,15369609364),(1415,8302016732799110881332),(1417,1153060608466002139),(1418,1024110),(1419,1135033560404377661),(1420,1135017067729715261),(1421,138546787311639),(1423,963869838073323654),(1424,851279296895164548),(1425,140754200363223),(1426,136904768676024),(1427,1121528813467541688),(1428,9445746393866841825433),(1429,756688860038086696),(1430,8892344063958369771656),(1431,3557031965),(1434,1080990366486618164),(1436,828761849185247365),(1437,98966516506685),(1438,1153054010859307215),(1441,77380587633869428358938834),(1442,8388861981),(1443,3557023773),(1444,123151745474613),(1445,9150125532650148200473),(1447,4612194980714644938793),(1449,138004213055654),(1451,84122638991388),(1452,9187325324955051303045),(1453,508960089106317320),(1454,1450016),(1456,549493036985049138),(1457,7674638256168252833801),(1458,1787965337627713540),(1459,62129320009769),(1460,794715),(1461,123314603042287727034376258),(1463,16107003945),(1466,60480052568105),(1467,6308487193),(1468,7584178217),(1469,3154452512),(1470,53332421115933),(1471,712723),(1472,204819),(1476,108313439338637),(1478,770107),(1481,14094344349),(1483,5838905369),(1485,7382769695),(1487,7674777890300112208007),(1488,1826967),(1489,9664471073),(1490,14094344325),(1492,1135039063399170237),(1494,123157382692951),(1496,3355697177),(1497,981897982155882520),(1498,16912310332),(1499,68727060865084),(1500,68725651243067),(1501,6308634671),(1502,1013429776953188487),(1503,22542538678277),(1505,307042983687519092713074475052),(1506,1819512527466668073),(1507,136904701313193),(1508,6308945945),(1512,68726255394893),(1513,127008492937417),(1514,13429788193594314162225),(1515,1026940575633997924),(1516,59380540940324),(1519,59380540940356),(1520,508960087763918877),(1521,55531578957860),(1522,1071983720276877513),(1523,9445872479811256221844),(1528,1548320),(1531,22542136057863),(1532,14429888669),(1533,8389091360),(1535,1826941),(1536,118207567093831),(1538,8188076111),(1539,901179),(1541,6509953049),(1542,277332120402588641210264829996),(1543,56631627382820),(1545,8560329699926614810760),(1546,9150670547930928717944),(1547,74960817064825511073480744),(1548,9076838533990616055943),(1549,6912548886),(1550,136905372786872),(1551,9076798001593969737874),(1552,563003286043754525),(1554,68727664812061),(1555,14942340134597927993410),(1556,1067478469435760772),(1559,1761476),(1560,1761301),(1562,122602056712224),(1564,99515801780252),(1565,1080949675227611164),(1566,8388870173),(1567,15235391689),(1568,6509813785),(1569,118210990350469),(1572,8560226109437932347527),(1573,5132058759699407531524040141357188),(1574,74357498236005667501834374),(1576,8892375589155761168519),(1577,1044949476249747589),(1580,103911432462368),(1581,495452590168531017),(1582,6912622639),(1583,122060220710950),(1584,56628204453895),(1585,17614360195764927892965315670062546948),(1588,15033172055),(1590,68727664902197),(1591,53332153090070),(1596,1139547611433017528),(1597,1035950524204638342),(1599,1139548160853377249),(1600,1153060609606951141),(1602,130298906689604),(1603,6789217058628868120709),(1605,63778253305456582278062212),(1606,74357424376962982666748038),(1607,9187514494832574906515),(1608,508963389319012425),(1609,62129319976991),(1610,7932928701997742358663),(1611,1049447026616762533),(1612,828750302635262087),(1614,68915560935102388437680260),(1616,8892375604550803300525),(1617,68727060865116),(1618,9187550532977523703905),(1620,53332153073695),(1622,138004011778248),(1625,815243901531111464),(1626,1121527164602982497),(1627,51682885648409),(1629,307042983687519092713074475045),(1630,1153058405952585881),(1631,15369650377),(1633,77380144848956865694474416),(1634,9445818456959444656288),(1635,9224480049372071608498),(1636,563012082606710825),(1637,1720453),(1638,29139004497942),(1639,53327991848980),(1640,5838725145),(1641,136904097587335),(1643,130298906689572),(1645,72846082459332233862955144),(1646,712771),(1647,463926291520200745),(1648,1153054010859307209),(1649,6510051357),(1650,13490167941),(1651,138003609215111),(1652,6509994013),(1653,139105000063008),(1657,8449455562006065258644),(1659,184665178586120209),(1660,1040449725517054102),(1661,950360688592978068),(1662,15369576596),(1663,127008023060575),(1664,125908175888532),(1665,8560329699926145007752),(1666,436900847075713049),(1668,62129789599785),(1669,1761413),(1670,1153058408234393753),(1671,125908511432852),(1672,262470492332655769768214151186),(1673,1121531560635736217),(1674,1153058410314768537),(1676,1108003719927685270),(1677,9224493560170953719986),(1679,3557023769),(1680,140754200355017),(1684,6912647209),(1685,9187518998432538239112),(1687,9187519004480523280552),(1688,1121531563320549560),(1689,140754200436967),(1691,609139043437913678975786860679),(1692,140754200355045),(1694,1121531563320606945),(1695,1121528813937500375),(1697,9335137996365948010660),(1698,279807395833728110513388732462),(1701,8389533799),(1703,1153060609539743892),(1704,9335137999112780685444),(1705,16845930644),(1707,9932816451),(1708,14094147737),(1709,14430085321),(1710,55529364168745),(1711,14429692057),(1713,8892375592454497796232),(1714,140754468626620),(1715,14698111124),(1716,140754468438164),(1717,62127776063527),(1718,68725785616455),(1719,1112516666678911140),(1720,29140413874205),(1721,6510051359),(1722,118210990080133),(1723,2751668241),(1724,55528894308372),(1725,140754468380829),(1726,454892702778163205),(1727,56628204609558),(1728,463926292795433001),(1729,463922444504473622),(1730,1153045213155164305),(1731,47833453633555),(1732,463918595274121235),(1733,4094124070),(1734,6912614447),(1735,495452590436966473),(1738,47830433693704),(1739,131957436063921),(1740,1153060609002479789),(1742,945865335302799494),(1743,5838782483),(1744,7932928713543084351635),(1745,4612194980717128024093),(1746,712735),(1747,563012082606833700),(1748,10256777042040268718098),(1749,122060220457095),(1750,122060220211335),(1751,1040455223679312073),(1753,901142),(1755,262472003526792244406432153644),(1756,1135026966690889852),(1757,17044108132360),(1758,47830836387848),(1759,53332622811168),(1761,1139547611097530583),(1762,6198813155830516449320),(1763,1139547611097391288),(1764,1035946122063691804),(1765,147019596829555599771721415410340885545004),(1766,252559716987521837668862312452),(1767,262463237744553761983627837444),(1768,8412679160296561352741),(1771,8892402627796626940069),(1772,7382687823),(1773,508967237542551600),(1775,262474421489161483201370275844),(1777,454892702778335252),(1778,8191322730618124664967),(1781,103915929854108),(1782,55528894382125),(1783,8560329705974398263431),(1784,13503521126143398363185),(1785,13490135173),(1786,454892702644117512),(1787,9076870068535266394247),(1788,8389492796),(1789,391853302507315220),(1790,1643872141999194156),(1791,486445391383273513),(1792,56627600547865),(1794,56630956449865),(1795,56628070391816),(1796,309521885859214903958233776159),(1797,1121522215726686392),(1799,968375085693083795),(1800,10134282281),(1801,109408991109221),(1803,508967237542346769),(1804,2150170654704944627616125928456236),(1806,127558851682329),(1807,1044962120431878238),(1808,1842030525804879918),(1812,26391030702085),(1814,17614238568165740544017971682778382365),(1815,3221479453),(1818,7584071727),(1819,508966136688746544),(1821,6510272543),(1822,7342691439533838475398),(1823,6510272537),(1824,5839044633),(1827,9482765963555997745204),(1828,463918595274252313),(1830,1085497268072390852),(1832,76473118411324069504254120),(1833,8560226109437932413073),(1834,98530332314965985013850118),(1835,2292174755704676234238832587186222),(1836,76471790025011701868167220),(1837,680100174890721353),(1838,68727060865077),(1839,9298172442926567202940),(1840,1035947774888738918),(1841,981897982156013608),(1842,67623992074276),(1844,1819512527668027438),(1845,756690507694317608),(1847,702640708921819161),(1849,725163654659670032),(1851,6789163015433339699345),(1852,77380144848953015792959657),(1853,684626310412361752),(1854,1085469776657326242),(1855,130298906443812),(1856,981897982155915292),(1857,9445872504003733766317),(1858,508963388110798895),(1859,7583686688),(1861,8188207151),(1864,8389533749),(1865,13503566162689427882044),(1867,7584186415),(1868,616563963369094323334083297414),(1870,1116958684795887703),(1873,1139548161390158012),(1874,74357830281905344559308966),(1876,47830903496724),(1878,1139543211976687761),(1879,490934695480574020),(1880,1139548160853319905),(1882,9445872502350774812829),(1883,1121528813937500344),(1884,1121528813467402409),(1885,623994323909329235073576566948),(1887,9445746395516579217614),(1889,9076843046387410321530),(1890,1139547611097530552),(1891,1139547611097014425),(1893,9335174021312796885161),(1895,328776518169952263),(1896,6641535013599545688116),(1897,1112516666678870180),(1898,1121531562514907305),(1899,277331515939669825596911108140),(1900,1153054010859167904),(1901,1121528813467279513),(1902,1121524411662205030),(1903,1044936280432255139),(1905,88255274419400942389723140),(1907,508966136889974817),(1908,9445872513895646904477),(1912,2292187139941215097370564656316460),(1913,8560320698774204096645),(1916,74357793388417197140197542),(1917,1116958684124225559),(1918,40133852299281),(1919,1008892084880678937),(1920,810742502202318983),(1921,136347495620661),(1922,139104060399804),(1923,262463237855265752722788368388),(1924,508962286787223593),(1925,1153060609606852813),(1929,3557154857),(1931,391835709717291015),(1932,436889298781020180),(1934,1819516378978623520),(1935,1139547610023649464),(1936,139100570427549),(1937,139104932864184),(1938,1139547610426384585),(1939,140752588628001),(1944,8560226109437932413063),(1945,34156249905595844747378692),(1946,508967235126427693),(1947,15944596504596),(1948,238718270792957957),(1949,85772108308513),(1953,140754468757692),(1954,74960780054221777002504212),(1955,62128916865049),(1956,1000287592003346619396503273478),(1957,8855193813450136035368),(1958,2056302),(1959,1139547611433074913),(1960,136347495178265),(1961,92361661358105),(1962,9445872508401713111244),(1965,127558718603397),(1968,9445872458365409861673),(1969,127008962584740),(1972,9335183041156771029112),(1973,9150125545847375052825),(1974,1044962122512277637),(1975,8892344068355207364624),(1976,1819512527667970077),(1977,1026935627428962436),(1978,1139543211977056457),(1979,279806487847924655903637291012),(1980,125358420099272),(1981,1139547610493542625),(1982,29140078297108),(1984,83568722616344),(1985,3557138452),(1987,140754468945981),(1990,1318972),(1992,508962286787174408),(1993,125908712800453),(1996,136347495620633),(1997,6510051353),(1998,6107619350),(1999,53332622835741),(2000,131952670801969),(2002,98959536554013),(2004,16845037599),(2008,14631420108),(2009,139104395993248),(2013,436896994557108244),(2016,10201260055),(2019,1153058410315260105),(2021,1139543211976630417),(2025,9076838540037728886919),(2026,1153045214564835529),(2027,6641530511650326749316),(2028,1153045214564819145),(2031,77380587534768242834186389),(2035,9445872508401713029320),(2036,9445872513349582594236),(2037,9445872513350387933409),(2038,4523492387239070366870912740982920),(2039,65894242622850078675615876),(2040,9445872508948314439842),(2044,15435874391),(2047,8486204919017993150497),(2050,436891499951816733),(2051,1819512526325678109),(2054,684629060466475032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2691744 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3932446c69b1119 0x2bbe7c98a8f8c1a 0x1fa257ecdf30325 0x1b2428684c901fa) (w 0x15fc43a85ef0d62 0x332c4ab44c99cb2 0x25fc549864f098a 0x1b2634d84b714f2)) (q (w 0x1a54321827905f5 0x3741ee84f90b4e 0x255e34d84b7049a 0x2a144ab8ccb0f95) (w 0x13924abc563096e 0x1f2c08a83dd0326 0x255c4bf4b118d36 0x26e43e34957896e))) (q (q (w 0x77c0c949b9908a 0x16b440388631372 0xf5c08b8a310b5e 0x1b2443389571a32) (w 0x77e2b1869b096e 0x2a144338f930991 0x191c2c485670d92 0x3db43e584b7111a)) (q (w 0x158c0ef85a91bde 0x2a147c984c68993 0x1d22263c4b701f2 0x158c52a860d150a) (w 0x13240ef85a9111a 0x255e5428f928d93 0x158c364860f0afe 0x1b260ef85a9111a)))) (q (q (q (w 0x39342c1860f07ed 0x1cea1fbc5a90ac6 0x301c3aa8283148e 0x188c1e482430482) (w 0x2bd42ce8447042e 0xf7403c83ed0e9a 0xe943e588630082 0x21b41fb83950762)) (q (w 0x1a6c2c484b7099a 0x211436485a90ac6 0x108a121c1df0992 0x3e4c0c984c71832) (w 0x1a6c25b88230762 0xfdc2d4861c87ef 0x223426482430f8e 0x254a0efc1df0b52))) (q (q (w 0x12dc36584c506b6 0x159c49a86b10bde 0xed43b242438c8e 0x21140ef886b09c2) (w 0x21d21fbc3b10326 0x6b42a28aed19d6 0x219c40384c512a6 0xfdc28c853509f2)) (q (w 0xfde7c984b70486 0x201c26281b30ce1 0x12dc29a81b390ce 0x87c5df8200898f) (w 0x1384394811702a2 0x111c23983b50ebe 0x21b442f874d07da 0xe540ef886b0ace))))) (q (q (q (q (w 0x13261d2886300f2 0x69c0e28f6f0aa9 0x219c26280e114a6 0x211425b84c70992) (w 0xfdc3e38f9309d6 0x6ca1fbc3a510c6 0x13820d9c4b70a6e 0x6cc1f683b51c22)) (q (w 0xe540ef886b00f2 0xfdc42283a510c6 0x116c44384e08367 0x1a0c2c08a551bae) (w 0x64c1218d19149e 0xfdc20f81b30f8e 0xeac1d881df096e 0x3e426241b3874a))) (q (q (w 0x12dc1ec82438f96 0x25bc3d443d98762 0xfde2be826105c2 0x9440b38fa512a5) (w 0x70c5f84251856e 0x1fa443386db098f 0x13266af80090d76 0x254c3d4835b0ccd)) (q (w 0x19a4379897119b6 0x1a7c042805904a2 0x14642708b150c46 0x160439c887511fa) (w 0x208c47e85190e8e 0xec40c986c3074a 0x132443a40598366 0x1660d98f9300b2)))) (q (q (q (w 0x1ce46d5808507ed 0x208c02c893517fe 0x64c1d286470ace 0x1fa202cc1b30762) (w 0x24d46af866b02e6 0x14dc22d886711fa 0x16452783d90a32 0xec432385670326)) (q (w 0x1bc03386fe80b3 0x6ce59d88f682e7 0x1f1a128c5270a8d 0x14d41a143d994ba) (w 0x18942f54343883e 0x13264c4887087ef 0xd1436c865f0db5 0x23fc47e837b10ea))) (q (q (w 0x14d44338807035a 0x130c4a983a10e92 0x243c28c845b098a 0x12dc57e894509c2) (w 0x10142e684c88a8f 0x1326435809d0a8e 0x15b42b986491975 0x36fc22584c3072a)) (q (w 0x12dc3f481ad0a92 0x280c434885f1abe 0x18cc6fe454790ea 0x280a2f5cbc30c0e) (w 0x21d406c8873185e 0x15b4307c3950c0f 0x217c316862b1a8a 0x1adc33986e7171a)))))) (q (q (q (q (q (w 0x181a324c8fd0dca 0x2b74422460791fa 0x181e1ca86068ccf 0x15b42b9828b0bd5) (w 0x2e34436885f0c0e 0x1b9435b86730dce 0x219a2b9c64911fa 0x10bc21a854318fe)) (q (w 0x15cc307856d0bde 0x1abc43a864910e2 0x150e47e86e50ce6 0x21d437286af1d61) (w 0x17ae51c8c608ae7 0x22e2303c1931289 0x21cc50188671c8e 0x280a307c6c301b2))) (q (q (w 0x1b0c06c88730576 0x16b415985a28c93 0x190c34d83d10ac6 0x28ec501463f8c7e) (w 0x146436180d910e6 0x19244348a0306ee 0x1b9c36180d910e6 0x248408b840e86ef)) (q (w 0x280c1bb8b350cd3 0x1b0c06c88730c8e 0x2cd41e884e08ce3 0x21cc3238a0306ee) (w 0x19c428c86c301b2 0xca410b88828d93 0x19c428c86c9022e 0xddc59a83d10c46)))) (q (q (q (w 0x3644398a030c8e 0x24c64543778d86 0x21cc6ad8a028ce3 0x1eaa364c6c301b2) (w 0x150c43446f3882e 0x1b242ba45438c92 0x219c1bb8e470c1e 0x1b0c06c88731406)) (q (w 0x2b74264884486ef 0xddc2e985428993 0x150e2d4888c86ef 0xfac1f880470791) (w 0xa6e14d80a8808f 0x15d62b185af1bdd 0x32e27880cb1a21 0xea22e9c3dd19f1))) (q (q (w 0x64e1e984e10326 0xf4c1bb84fd10e9 0x2cb4700884489fb 0x64c58a8867166a) (w 0x21d434d84dd10d6 0x1f1c1e9800d06ee 0x64e27e880700a2 0x14641bb88fd10e9)) (q (w 0x12dc431819301ba 0x138428c84c88327 0x64c303813910d6 0x218c25b800d07a6) (w 0x13260d987e88327 0x12dc121810915a9 0x21144e4886a8487 0x90c09c80850ba6))))) (q (q (q (q (w 0x30d42714243896e 0x21ac2e0866689fb 0x151c26181df00b2 0x1adc33986e7096e) (w 0x31fa02cc8fd0dca 0x342c61785731852 0x1abc1bb805910ce 0x16647e86e510ea)) (q (w 0x26120efc519100e 0x391c36c4377820a 0x132447b8875068a 0x149c43383770fd2) (w 0x138c340880700b2 0x129c12184b703be 0x30044c440598c8e 0x2c4443581df87ee))) (q (q (w 0x357c68584c501f2 0x129c25b805910e2 0xd6c49680d880b3 0x2944338aed15c2) (w 0x12dc02c887301b2 0x29637983b280b3 0x129e66582438986 0xe3a264c10f1da1)) (q (w 0x36c669856101a2 0xea602c83a889c7 0x149c682454790ce 0x3dc415f8bd48ae7) (w 0x2a1c1bd88fd1552 0x1e2c0d4886910da 0x554033806f0e0a 0x1ce440385190352)))) (q (q (q (w 0xf408a8015018a 0x384411885f072a 0xf940bd8429082e 0x25c402c84c30f8e) (w 0x106c25b841712fe 0x1b6a01ecd5b10c6 0x6c41bd8345130e 0x1f1c617843d100e)) (q (w 0x2ffc2aa406780b2 0x3bf43d48b0f03a6 0x151c033887501c2 0x1fa426481930836) (w 0x1643e38971007a 0x1ea458789ec807b 0x201c0a781a7035e 0x1f1c264805100ae))) (q (q (w 0x45c20d80e100b2 0x3160dd8c3c80cf 0x34402c80670f21 0xf62033c971007a) (w 0x19c433814f00b2 0x1643e3803d022e 0x187a01ec97101c2 0x38f42804067802a)) (q (w 0x14dc3a441af8986 0x4843e343d98a6a 0x6a42a3c14f00b2 0x201c02c80e10f8e) (w 0x69c2a3460792e2 0x1643e38555100e 0x45c4f084e08a8f 0x78c438460f829e))))))) (q (q (q (q (q (q (w 0x1d41da87a90952 0x151c23583f107d6 0x1a6c261886b072a 0x1fa4264819301ba) (w 0xea443383d90c0e 0x12dc4b880e1007a 0xdfa01ec0590f8e 0x7240228f9b050a)) (q (w 0x1d6142804480b3 0x332c0c9c4e312e1 0x189450a41e3896e 0x3040e780a88753) (w 0x16bc10240a9817a 0xcc43ef40c18ac6 0xfd44eb420590ba 0x170c12782550b46))) (q (q (w 0x1e92127c6970ac6 0x944ad425581da 0x110a1ecca2f01da 0x1e1c30143eb904a) (w 0x74c6c243f58e06 0x132649588be8887 0x144e28b840d0a25 0xc7228bc0691135)) (q (w 0x8361068581053a 0xa762c18a3d0719 0x1e222a3c0e11e6d 0xa741078603825a) (w 0x7e00f883e853b 0x2012303c4bd13e5 0x2aec40e461f9576 0x1ecc0da88108c93)))) (q (q (q (w 0x3e4c2bf4667836e 0x1b2430d89d68d93 0x186e2d585631f26 0x192c22984ed1381) (w 0xde437286e3054e 0x31b421a86c3176a 0x1ce61aa892d0d62 0x107607c81090839)) (q (w 0x101a268c0ff09a1 0x26fa3a3c3a10932 0x24b43658e93086a 0x1ac436684ed0d62) (w 0x1d2658a88fd08a6 0x19923c4c14506f5 0x3aba332cdf1148e 0x10b43828af30732))) (q (q (w 0x1e2e3188ab50e7e 0xd641bc82870d95 0x1ad42c58322850f 0x14a43c584cf05e2) (w 0x178447e8b7f02be 0x57e13a83bb000a 0x10b4579842f0865 0x10ce531801e84eb)) (q (w 0x29f2267c5af1ed9 0x42c26846b58d32 0x1e2e3758d4e89a3 0x115a3d2c6eb1fd1) (w 0x12f432744578b52 0x193e3758834897b 0x28c23d4c4931139 0x177c1fa47ab87ae))))) (q (q (q (q (w 0x1f1e2f08c0c87eb 0x21f20f0c56303c1 0x39417747cb884e 0xf9e0e183e685df) (w 0xdc0ca82950335 0x13fc14f8194806f 0xa561d18a8e832b 0xa4a14fc3590089)) (q (w 0x4c30144ff931a 0x201e1378af88fd3 0x1ace35984ed0d99 0x45c085892910d5) (w 0x1fda404c80914ea 0x21ac1bd83531ab2 0x120668986850902 0x1202411cabb1029))) (q (q (w 0x22943ea8809034e 0xdfc16480448903 0x4dc09c879c9013 0xcee19d8324904b) (w 0x27f400c83db08ad 0x24ea22bc6970ac6 0x218c19786a90d0a 0x2c645db88a2907f)) (q (w 0x20ac0858ac50d22 0x1bac45786ef1156 0x2292348c863065e 0x287c35586971a96) (w 0x1bac457832f0216 0x218c34886ef1156 0x1bb436e4691907e 0x155424886f0907f)))) (q (q (q (w 0x16f469f48458382 0x127e24f8e6090bf 0x218e79181050665 0x74c2ae8acb0f51) (w 0xadc5b1815490cf 0x28c40a8a870362 0x3840e98e610f52 0x357c3ea84b7098a)) (q (w 0x2292051c069116a 0x11ac25281b10c1e 0x28c29a8555102a 0x357c1ca80e10faa) (w 0x22d425b8c2f098a 0x127a051c1d300d2 0x14dc2aa449f8926 0x1bac47080a30926))) (q (q (w 0x982051c1d310ce 0x15f416d80810452 0x2c4c36a836710c6 0x1c9421187a51d6a) (w 0x127c7f3810f0d76 0x35ec7568a69106a 0x2384375855d0886 0x74c05188b500d2)) (q (w 0x6d41bd40a3906e 0x1b6440a81b5868a 0x1ed40e08e610d76 0x1a447086eb0146) (w 0x6443d242db916a 0x122c2488fe70c9e 0xb6c2a7872d1cc2 0x1a447086eb054a)))))) (q (q (q (q (q (w 0x3ea475142db916a 0xb6c2ae88150322 0x22d403488e10dd6 0x1c476e86a485b7) (w 0x1e2c3428647073e 0x1bac16d84c50c9e 0xb6e45a806911c2 0x6d416d8213185d)) (q (w 0x6d605187b5102a 0x13843ea81171239 0x154c452888703a2 0x398429b88490382) (w 0x28c3da88b9036a 0x357c16d41b585b6 0x237c1688a870faa 0x28c3da81b50dda))) (q (q (w 0x11346b640a3902a 0x6040c1892c836b 0x112c2248ac68303 0xb6e034885c8307) (w 0xfb203dc1c900f5 0x13221b3c3ef06e2 0xdc621c84c3096e 0x14d445f8b1b0649)) (q (w 0xbac2ab81c11b72 0x108e2fa832f10ea 0x5642a785610991 0x21d440f83710846) (w 0x207a0acc5f5065e 0x2adc47943719a3e 0x108e28c8eb9178e 0x118c310826f0c89)))) (q (q (q (w 0x1c12c82931cf2 0x252c2518d33165a 0x110e2e586a50d0a 0x1f7a224c5c91a7d) (w 0x112e45f85f50252 0x238c45f8ad11535 0x2e4c06c449f978e 0x23b43ba8b971002)) (q (w 0x157c1e186291136 0x1154342827d11b2 0x23cc471849f115e 0x17d475c8bc70fbe) (w 0xf0e22588bf10ba 0x108c03e83b51271 0x12dc75c88f30c4a 0x171446c8bc711c6))) (q (q (w 0x21741e186990d56 0xf0e0ea8e7680fb 0x814196837110e9 0x21d203ec85d00fa) (w 0x207c2fa832f1256 0xbac4d7807c8847 0x108c5e487de8897 0x334440f44238a32)) (q (w 0x127e19785f488ab 0x127c264c4550fbd 0x238c26d881e893f 0x186422588d91a72) (w 0x1f411b853d110a 0x238a225c32f10ea 0x116422e859d1a52 0x1a3c25c86a31b72))))) (q (q (q (q (w 0x15542ab84390d0a 0x74408289b5098a 0x1f419788750896 0x21d2211c4c90846) (w 0x17d424f87df172e 0x2b3443a44238846 0x1572225c5f5065e 0x17d40ac897102ba)) (q (w 0x87c1d441598896 0x24e04980b68897 0x22bc4718e5f1615 0x22fc46c842313ba) (w 0x25c434784b90b02 0x4142628195006e 0x1864351887503a2 0x1bbc16685f5065e))) (q (q (w 0x8dc29e81590c72 0x12e472f40b780fa 0xdfa0accb0b098a 0x44424fc8010376) (w 0xb3411b833302b2 0x22bc05b87df00fa 0x306c47141598846 0x1f409481590993)) (q (w 0x1f7a0acc0b70fbe 0x127a26dc0b71066 0xb340ac88bf17f2 0x8dc05b83330fbe) (w 0xd0c6dc415980fa 0x34cc76c8ac90892 0x127e29e863911e6 0x22fc2118959115d)))) (q (q (q (w 0x5644798639093e 0x9f4556449f8a7a 0x238c3128b7511b2 0x1f45938ab911e6) (w 0x248428c81e284fb 0x22bc21188bf09b6 0x127e421849f04fa 0x13222a7c55103c5)) (q (w 0x56447984c99a66 0x1a6426d854f0d52 0x127c4218423117e 0x56413e442380fa) (w 0x132224fc423115e 0x4a424f88f30c72 0x1f405b87df0a7a 0x11240ac88f280fb))) (q (q (w 0x22bc13e807d117e 0x36f440f407d8846 0x58c40f40b780f2 0x9f61ca8cde82b3) (w 0x3132211c4b9197d 0x112634786850b56 0x360a24fc3df1899 0x22ba264c1290a42)) (q (w 0x207a26dc8e30332 0x10042bf460f9b4a 0x12e449d44018746 0x1dd630788be8c73) (w 0xed462f47a98586 0x1092424c21f0eca 0x2184803870501d2 0x24541f344258376)))))))) (q (q (q (q (q (q (q (w 0x1d0c0aa806b05a6 0x3dc4381870501d2 0x46c1bf8b69148e 0x1641a48357024a) (w 0x3c1a074c1c91f36 0x3a21f3c00507b2 0x20cc02c40e9884a 0x3a2212c00511da)) (q (w 0x3a60028059024a 0x312a419c40f0fdd 0x2d4c4c9801d0032 0x1b64340868b0d76) (w 0x2dac37b854b085a 0x10a41e48df10c8e 0x1cd439e87570f2e 0x89c010872f0e66))) (q (q (w 0x301c60282171b9a 0x10941b1833d1b16 0x38fc1a2869f0a7a 0x4941f3828516d2) (w 0xdfc523800500b2 0x3a40e48f9b1702 0x17e4350433d8b12 0xd2c602866512ce)) (q (w 0x162419e86b1162a 0xa145b48a47000a 0xcf67cd81c906fe 0x1402c81211029) (w 0x1a4c1344059867a 0xdac26289550d16 0x2dac28442698222 0x14fc28f851b082a)))) (q (q (q (w 0x21cc01e8a02867b 0x175a06cc87501b2 0x312201ec0d9007a 0x16c469e40d987aa) (w 0x1096520832487cf 0x16ca1d6c3ad0995 0xd6c6d142df85be 0x1a5c60e87e2885b)) (q (w 0x4840d8829e8a13 0x14c11a429f815a 0x147e0928ece846b 0x11d42fb8ee70d95) (w 0x16ce09483288a7f 0x175e09081b11011 0x22222fbc42715b5 0x2e346df8549050a))) (q (q (w 0xdec5cd8bbb16d2 0x22d2332c1b906fe 0x11342c846a19c02 0x1cd62188a128e67) (w 0x874013847b00f5 0xdfc11f824513d2 0x26bc734870f03e6 0x3c2445b82cd05d6)) (q (w 0x18ac5b48d44804f 0x1c3c1a3807b1bb6 0x3c2417589af1cd2 0xb3411f821d048a) (w 0xc6d4407b83e6 0x1c1c43d81b900f6 0x22dc17589af1cd2 0xb341bf80271e12))))) (q (q (q (q (w 0x1ee08d8c62804f 0x91625e86270031 0x3282162c6ff0589 0xcfa25ec5630b52) (w 0x154a19fc6b905e2 0x2dfc07846278dda 0xac0ff872b0e2e 0x7fe22d8bd681e3)) (q (w 0xf2383c1390ba5 0x3f4301470f997a 0x43c4984717821e 0x1cf60948d7e8e57) (w 0x34044d8803b02d9 0x20520b6c5c9074a 0x289c40647979a3e 0x23c23f1c8a5043e))) (q (q (w 0xf645b2480980d2 0xab652382ac90c3 0xf1a431c34f1771 0x21a640d88678242) (w 0x22ec435cabb1035 0x3cc6ba860290db 0xff2079c139026e 0x1a44794871879e)) (q (w 0xf2c29b846890e7 0x21d6137862088d3 0xc1a43ec53519c1 0x220e1af8df90516) (w 0x1d6a443c7a90fbd 0x1a445a48899b7e 0x227603488b0911b 0x275a47fc0691165)))) (q (q (q (w 0x24762d585631d76 0x174a490c6f51a71 0xdf2498c3dd14e6 0x203a1bec70516f6) (w 0x277c3e0493593be 0x24824b7c03d1273 0x1bac45c497f8a7a 0xb345438810930b)) (q (w 0x26c646487d1131b 0x26e62fd86eb1161 0x1b024dfcabb0f81 0x23324e4cd1b04e6) (w 0x283c45049dd80fa 0x27b66138f1c93c3 0x4b2253c4a703c5 0x4b24f9cce514d2))) (q (q (w 0x4e40ad8403074e 0x16dc20783d1097e 0x13940ad84ac897f 0x34bc1e8868f09be) (w 0x1a3c53944ad8d2e 0xf5c29b8a7909c2 0x280e0858a1e93fb 0x1d02509c9bf0f9d)) (q (w 0x2aec4094a1586b2 0x28c61668a8c943f 0x13f219ec7090679 0x1bd44b444fd8ad6) (w 0x1c260ed803c8ad7 0x22fa51ccd73101d 0x1a3c4a24a3b9992 0x1e741d3808e928b)))))) (q (q (q (q (q (w 0x21d4335408f81b2 0x1f7a125c24b0462 0x195c4d0466b9272 0x9c41598053080a) (w 0xcca159c563153e 0x195e6f984cb0226 0x266a43acbe10079 0x33ec2624a4186aa)) (q (w 0x146c2584a4f865e 0xafc04380f08963 0x1f02043c0050592 0xcb44b740f19ae6) (w 0x25bc4ba820492df 0x43c096496f846e 0x174a096c97114d2 0xd4c3df812d1232))) (q (q (w 0x17ec3e784b701e2 0x812078c03d05d6 0x25bc3ed80f11272 0x8dc196803d0662) (w 0x624043830081e3 0x162449682eb06f2 0x21e01e83551336 0x21c48cc9710f9d)) (q (w 0x27741aa899b01c2 0x281c35286eb0fb6 0x1f5c01e80f10fa2 0x8dc34b8331065a) (w 0x137a043cbc70b72 0xbe468d40f18882 0x85c27442f98d7a 0x13a649489ad022e)))) (q (q (q (w 0xcca49cc1390c05 0x193c7918d391fbe 0x25be50386eb1e4a 0xd6c3df8bf91425) (w 0x1f4c664803d176e 0x21c3e28a070fb6 0x34dc2498a809427 0x3e4c10683db120a)) (q (w 0x132c14e8d670d26 0x29a40cb84c50336 0xd6c0d387bf0222 0xccc1bc837f068a) (w 0x284c2b185ab15ae 0x1f6c166896f0fbe 0x1f140558697140e 0x1c3a0cbc7d1010e))) (q (q (w 0x1bd4043819706aa 0x1a920cdc6c30c8e 0x66c5db88c10b56 0x1b0c34b86470dea) (w 0x231e17588c68337 0x65c34b8a7d007a 0x23242d88087109e 0xcbc284419b8336)) (q (w 0x1b0c0cd8355007a 0x29f45d6419b832e 0x357c3f945098d2e 0xf4509c353120b) (w 0x16dc2d5807094ab 0x29f452a45098a12 0x259c6a28e3694ab 0x1adc316862b04b6))))) (q (q (q (q (w 0x2e3437286e70ce6 0xba45ac4a5d800a 0x20944948325007a 0x96c6e54a63822e) (w 0x1adc316862b1a8a 0x2e3437286e70ce6 0x228446085610a32 0x231400285b70b56)) (q (w 0x22c452a834514c6 0x25d446486970a12 0x25d446482cd06f2 0x21c0cd89dd109e) (w 0x574327419b832e 0x14267f3855c84b7 0x31e4792825b84b6 0x1a5c3758d3912ea))) (q (q (w 0x29561aa88c68ac3 0x65c0cd856113ba 0x298c1f3885894c7 0xf9e043819b0d2e) (w 0x29f249cc9391349 0xf41978a039406 0x21c0cb869707ce 0x21c34b8a0287cf)) (q (w 0x27fc4284a03832e 0x2b5c501803d1cba 0x66c2b089dd07ce 0xda501c087032e) (w 0x34e42c0861903a2 0x17bc42885630b56 0xd543588c6d176e 0x27fc4ee832f007a)))) (q (q (q (w 0xf41aa899b01c2 0x27741f38a03065e 0x21c0cb819b0ac2 0x3e4383838c806f) (w 0x12dc4b88c2f1996 0xbac48084c4832f 0x24e409b89a48337 0x1a3c0ad84e4826f)) (q (w 0x1a5c69783d11a56 0x286c798824a82b7 0x92e31b848d079a 0x1eac7c980d50719) (w 0x30bc4b88f5b1262 0x158c0438697096e 0x12e426243e78b56 0x186655e87ce8ac3))) (q (q (w 0x2bfa480c6550de9 0x1a5c53e493195ca 0x26962d586191273 0xf44ef8a551009) (w 0xdc04389a513ff 0x269445943b7876e 0x295401e49a5876e 0x21c1db884d134a)) (q (w 0x21c4cf884c876f 0x24e24d2c0370372 0x282401e49398b62 0x18644d288bb1272) (w 0x203c043884d076e 0x1866085803c876f 0xda445c88b0079 0x29a1dbc3b714e2))))))) (q (q (q (q (q (q (w 0x36840818c871932 0x248440940a7865e 0x2e8c053803d1992 0x1f0440d88050fc2) (w 0xedc361853d010e 0x29e01b81c3034e 0x40e04389f91009 0xf4490c6f51a19)) (q (w 0xdc29e881b0206 0x1f0405383b70d86 0x29c0dc888a814f 0x24841db4103806e) (w 0x222e01b853d0d86 0x267c3e241038206 0xdc0dc80870206 0x251469740a7814e))) (q (q (w 0xdc361897e8207 0x2824445803c8373 0x1f6c42c81b911aa 0x1efa053c087014e) (w 0x12dc3588c251726 0x16c41db80370d6a 0xdc04389ff014e 0x34e437489d0814f)) (q (w 0xdc3e287d30fbe 0xda0dcc0a7010e 0x273440686230532 0x201214cc037059a) (w 0xdc04382991736 0xa5c51242998c46 0xadc58380bd0152 0x2a44e6881a8153)))) (q (q (q (w 0x2a7c6268053001a 0x216446a85630b56 0x118422e829911e6 0x21c34b863708ce) (w 0x105c0dc8037014e 0xa5e4e688128153 0x21444ba88d5059a 0x21c0548cb511b2)) (q (w 0x22ca054c037014e 0x21c46c8071032e 0xa660dc80a70156 0xede14c80ab07cd) (w 0x3400c8a7d0c35 0x21c34b83b7093e 0x16ac2b180a90372 0x39446dc40a98532))) (q (q (w 0x27ac14a86f48533 0x34e415984610532 0x14f40438563196a 0xa562db80a7006e) (w 0xa5401b8e3b1025 0x6e434b85b714fa 0x7fc26f42998152 0x56c256868f1ca6)) (q (w 0xa644598d2f07a2 0xa5446c89751572 0x1a5c05485b714fa 0x29c01b853d010e) (w 0xa5c01b40a98372 0x23644ba88d5059a 0x56e0438851014e 0x12e4728816d13b1))))) (q (q (q (q (w 0x1a5c53e841b074a 0x158c05481b9010e 0x346a0b6c15b0b56 0x190c25c827905f6) (w 0x1dd420f89750d76 0x32d40dc80a714fa 0x5b424f8015006e 0x107c0ad85630b56)) (q (w 0x2a634b80870152 0x2a40adc0ab032d 0x357c40040a98372 0xf40f982eb1ae2) (w 0x29c054885d0f52 0x5b60538775010e 0x213445d88750fe1 0x159c03881050216))) (q (q (w 0x25d40548037010e 0xe1a085c15b02da 0x9c1bc803d068a 0x1c442688bb059a) (w 0x5b44ba815b0216 0x2a42b38087006e 0x267c2698f3a8217 0xdc29e84a682b7)) (q (w 0x1c43e784b70156 0x1f7c04380a90ace 0x1f6a085c10b014e 0xdc3e2833302b6) (w 0x1aac0548567010e 0x42c34b839f0b6e 0x213401388ba82b7 0x3a0425c819a804f)))) (q (q (q (w 0x56c53e803d0152 0x5b634b810b0b6e 0x5b41d0849b080d 0xdc0db809902ee) (w 0x5b60ad810b0b6e 0x5b46ac81050319 0x26bc4cf8345034e 0x2a42b3803717c2)) (q (w 0x29f401e82eb073e 0x1a5c08585b702b6 0x6422e8ca482db 0x27cc34783a11616) (w 0x35644da81050ac2 0x56c08585b7006e 0x65c67487e6832f 0xf4043803702da))) (q (q (w 0x42c2db815b14fa 0xe7c01b84ef0d2e 0x3ca0b6c6970216 0x5b40138103097e) (w 0xe7c0ad8a7d007a 0x1aac0548037010e 0x9e08586970b6e 0x15844aa824b1b71)) (q (w 0x159c6b88801020a 0x42c34b85b70d56 0x1ea401e81f305d6 0x9c42e80a90fbe) (w 0x9c37a80a7010e 0x42c01b853d1a42 0xde10c895e804f 0x30fc122801d0275)))))) (q (q (q (q (q (w 0x12dc0818daf13fa 0x9c0a186971a5e 0x4a40fa40878b6e 0x14c1f085a0814f) (w 0x1f2430183d5080a 0x2a649985190a9a 0xca2079cfa106fd 0x190c2d08217014e)) (q (w 0xf5400a817104f2 0x1a2426285010222 0x252c1ea801903ca 0x1f420c80870152) (w 0x348434b8a071e4a 0x21e013803d0b6e 0x21c054c7c90c05 0x21e01e8933140e))) (q (q (w 0x1682054ca070151 0x10140548053143a 0x24cc043848b079a 0xf42db8f2500fa) (w 0x2c2c0898390810f 0x1a3c2db86971262 0x2ef42c340a98976 0x2a4085c4970916)) (q (w 0x7c04384b90976 0x3fba043c03d140e 0x28043c940a98026 0x23220adc3b50f3a) (w 0x39ac42e416d933e 0x7241ad8c3a832f 0x9c6bb87b28337 0x314452888c8836f)))) (q (q (q (w 0x213c2db835b036e 0xe7c0b641b787aa 0x4443f981b713ba 0x1c9449984c5071a) (w 0x1a5c41887c90972 0xdfa0dbc419109e 0x6406c8a1b160e 0x1a3c26183a114d6)) (q (w 0x213c34b85a30b42 0x3662db81b70832 0x64246817701e5 0x364029840512ee) (w 0x14e0db84190b6e 0x9c43ce868f1265 0x14e3e4841900a6 0x6206cc3a70cad))) (q (q (w 0x2554047848f0ac2 0x7143f987b30222 0x1e741ea80530376 0x1aac06c87c9004e) (w 0x14e20c86970b6e 0x20e2047c1c9004d 0x16720bbc0270252 0x132c34784b914d6)) (q (w 0x5dc0ed41b7898a 0x3eec0134177804e 0x7d65d08bd28373 0x1f9c0dc884d0206) (w 0xc4c0888f6302ee 0x1aac20c81b701c2 0x21320bbc5b70d2e 0x5320dbc7e70372))))) (q (q (q (q (w 0x6dc0ed81b98252 0x4440818419004e 0x2c2c031805101c2 0x10640bb8007080a) (w 0x1e029808f0b6e 0x1f24003839304e1 0x1a5c2db86ab01b2 0xf540ad40078832)) (q (w 0x1f2406c800707a2 0x1a5c2db86ab010e 0x1e01e8419004e 0x133432a8a4503b5) (w 0x16c469982e70b3e 0xe4c301838f146a 0x9c34b879d0eee 0x278442740538832))) (q (q (w 0x21c50089f0810f 0x12dc26583950762 0xed40298ba50226 0x14e3e48419004e) (w 0x3664258f4b1099 0x40e0ed812918dd 0x2edc4ee40d981b2 0x20d406c88c11192)) (q (w 0x31341a285b10d46 0x12dc224831d19f6 0x260434984af0d1e 0x9c34b8ba50226) (w 0x313206cc0530832 0x3641c986030b62 0x1f2420c869700a6 0x72475489f080a7)))) (q (q (q (w 0x277451887f281b3 0x3640adc84f1192 0x132c070811102ef 0x106401383b31206) (w 0x16ac2d88053001a 0x2eda0dbc4b70d16 0x277453f88fd006e 0x23044648071059a)) (q (w 0x231442788a11162 0x16ac2d88027000a 0x213452d8cb6806f 0x6dc21480370206) (w 0x106401384af096e 0x36401b41038b56 0x9e432185a7049a 0x10a420d82130d82))) (q (q (w 0xc441d98695082e 0x131426180e10616 0x3420c80270206 0x1aa42d585b100a6) (w 0x290c45740378d2e 0x7240cd837a81b3 0x1f9c216885c8207 0x3620cdc85110b2)) (q (w 0x66c0ed81290206 0x1c44f840d98392 0x29461740d981b2 0x6de006810381b6) (w 0x16c420c80d9004d 0x1a4c64e41ff8b56 0x37ec458424b898a 0x7fc138c84f1142))))))))) (q (q (q (q (q (q (q (q (w 0x1a8c12580e1004e 0x1064029800d0b56 0x6dc125811103ff 0x3420c80370d46) (w 0x1eca01bc5ab00a6 0x76c0cd42959612 0x7fc37980da8337 0x130c1d984c50222)) (q (w 0x14c00680370d1e 0xa544ee40db8b56 0x66c45088c11192 0x14402b81d90176) (w 0x9c0a184cd09ca 0x1a5c26281110832 0x10fc06d86d502ee 0x4441d98439087a))) (q (q (w 0x1a3c26284c301c2 0x16c42d580370d12 0x14c0068419004e 0x36e63488b0806f) (w 0x9c20c892f13e1 0x40c01b80db02ef 0x2402081c053001a 0xc4c68d85810da2)) (q (w 0x1aac4fb84c50616 0x115a0cdc5630d2e 0x7ba0ecc6371f26 0x275a0edc6930982) (w 0x1b6a0f7c4cb0626 0x9fc37a836503b6 0x7640f784c1041a 0x66c34586930972)))) (q (q (q (w 0x158c4b98a9f045e 0xdc35589f70206 0xde02980170d2e 0x40e56b8f9303dd) (w 0xe5404386fb13e1 0xf741ed84b90206 0x12bc01b83b500a6 0x56a043c0270832)) (q (w 0x1aa418880d9152a 0x9c34b85b103fe 0x12e408183dd0832 0x444029803707b6) (w 0x9c20adc0870996 0x132c070815b02ee 0x9c25c8103010e 0xdc1ee83db0832))) (q (q (w 0x16c406c408780a6 0x1064013827102ee 0x384029803707ba 0x36604384c50222) (w 0x158c2d5819b0b3d 0xdc02f808701b2 0x247201bc69700a6 0x12e413784c50626)) (q (w 0xf6c02f8f9303c2 0x7c3e48563053a 0x3dec56b81ef140e 0x272448e40538b56) (w 0x2b5c26283130616 0x36641480f2810f 0xb9406c81d301e5 0x21c34984c1041a))))) (q (q (q (q (w 0x3f4c22e8555034e 0x7944b98d37083e 0xeac5728f7b00a6 0x16ac14e8ad703de) (w 0x10643e486970ac6 0x14e01b8a07003e 0x1a8c0f2805f1d85 0x105c21c8ebf0d2e)) (q (w 0x132c2b0868f0766 0x281c0888bf9098a 0x25bc4ee86b100a6 0x14f420c80270286) (w 0x277202fc00d006e 0x9c0a1896f17fe 0xabc3f840878a7a 0x69c61e87ef0fce))) (q (q (w 0x21c0c980d98aaa 0x25bc4ee8a07003e 0x14f420c80270286 0x1c02f800d006e) (w 0x3640134087807a 0x3144ee40d997fe 0x14f4013814312de 0x1f9c6fd87f08207)) (q (w 0x14640c981030fde 0x50c4b789dd11fa 0x7c006853d004e 0x3dcc26580e1140e) (w 0x14c006805f010e 0xf400380370832 0x155c0d380f280bf 0x116c22e859d0d46)))) (q (q (q (w 0x106434b807308b2 0x246a039c03d140e 0x3641a2837b034e 0x21e29e89dd0832) (w 0x3664598bb71175 0xe40548073010d 0x12dc26583ad063a 0x2604349868f0972)) (q (w 0x17c3018ba50226 0x50c4b78a070f92 0x1c01b8419004e 0x260467d4039807a) (w 0x169a02fcba50226 0x1ac437186230bda 0x3a4a039c12907b6 0x17843ae87950ff6))) (q (q (w 0x23f437185290a5a 0x10a4043c6b1000a 0xc2406c80730032 0x10a44af40f38b12) (w 0x643fe87f90c5a 0x23f4039835b0dc6 0x1fc2039c6b1000a 0x1ce039810386b6)) (q (w 0x1a3c25c84b701e6 0x1ff43fc8ef081e7 0xd2c37185290a5a 0xa0408188fd06b6) (w 0xd140398aeb192e 0x362039c6b1000a 0x1ce2c48073010e 0x2ec553874b0299)))))) (q (q (q (q (q (w 0x153c08b805100ae 0x3cc00f80730ba6 0x1aa412580e10222 0x31e429e89dd0d56) (w 0x1a5c0138419140e 0x106c214843f1ee6 0x65c18440738766 0x44407984c300e6)) (q (w 0x277402f86030496 0x281c029803918f2 0x1a5c3e480370a7a 0x1c01e8419004e) (w 0xde50e8df6800f 0x277201cc0190fd1 0x7401c40539946 0x1ce35b877a8073))) (q (q (w 0x1082043c1211b75 0x44401e40bb8a36 0x2a600c80a881b3 0x376a079cd1f101d) (w 0x8c2088c2a30556 0x18f454f82491e02 0x53600382fd08c2 0x56e25c86bb198d)) (q (w 0x56c36486170739 0x12ec17c415b85f6 0x64e1a3822082ef 0x1b9a0cbc06f145d) (w 0x4946e6419b8c66 0x76608889291702 0x1bcc2d085b70765 0x1b9c12683dd0c46)))) (q (q (q (w 0x30bc6658519071a 0x7c34b84b703c6 0x26b400341e192ea 0x1aa42dc833283df) (w 0x9c0a1869713ee 0x64a0ffc00705fa 0x3e0c52983030222 0x44645b88bb113e)) (q (w 0x16242658c2f01c2 0x50c17e857105d6 0x64e0038975004e 0x38408883dd036d) (w 0x30a436d868b098a 0x162430180410326 0x50c17e857105d6 0x14f40038975004e))) (q (q (w 0x4462b381ef14d2 0x227c426871514a5 0x1a3c25b8e991176 0xbf42b8800d1996) (w 0x25d40138143000e 0x64c5f881108327 0x21ba088c1ef042e 0x10142d089a10562)) (q (w 0xccc301808907aa 0x4442db8ab919ca 0x9c0a181ef042e 0x29a44ba800705fa) (w 0x44601381c90ace 0x7620c9c99d0fe1 0x11ec0cb89ad09fa 0x7d441941b7800a))))) (q (q (q (q (w 0x26743fe81b70fde 0x12dc04786970b12 0x15c44ba81110326 0x9c003814305fa) (w 0x1fcc53481e0811f 0x7fc37589b9133a 0x9c0a18567011e 0x1e72047c00705fa)) (q (w 0x15d42678c2f12ae 0x16ac56b87ab0666 0x26e446084b70ac6 0x9c0a181ff0dd6) (w 0x1a088c00705fa 0x174a0c9c027133a 0x25c409680e11422 0x25d446a81930fea))) (q (q (w 0xbf42b888b3096e 0x4440e48143000e 0x340c1ce412d804e 0x27ac127814d0e4a) (w 0xbf42b88f63074a 0x158c0138143000e 0x5360608ad70b56 0xf7c13c801502b5)) (q (w 0x56e2b181e50c86 0x9fc11681770f25 0x1a5c0ad863d1df2 0x50c00382fd0ae2) (w 0x158c4ba801f004e 0x53426780c10b56 0x180c4ab8c2e8183 0x30425b87ab0aea)))) (q (q (q (w 0x2b5c65a8333099e 0x44409685630b56 0x1c17e80270286 0xe32047c08f12ea) (w 0x130c665850101a6 0x4a449480068183 0x4b65cb88ba8223 0xf1a0a6c4970071)) (q (w 0x1e142e9881f022e 0x23c26280e101fa 0x200468584b7004e 0x2b0c013415b811e) (w 0x56e003819302b6 0x5de4b880e11481 0x56c04789dd000e 0x22ec72e800682b7))) (q (q (w 0x56c04788bf140e 0x177401b8792836f 0x6dc45985630b56 0x64c3f8869714d2) (w 0xde047815b117e 0x22fc0138ac3000d 0x56c01b88b1011e 0x1c0888026800f)) (q (w 0x9e196803c800f 0x1a3201bcbff00f9 0x22aa047c35b05d6 0x146400388a51312) (w 0x32fc4a589028223 0x56e35286810d0a 0xdc37581110b9e 0x2cb404d81d6806f))))))) (q (q (q (q (q (q (w 0x25640c8806718f6 0x1a0434284c50db2 0x3b6c0038dc30d4a 0x446377894d0b96) (w 0xac413786211985 0x13fc12c840a8327 0x19120dbc4a30cde 0x22444881b70326)) (q (w 0x1a1463d845f1296 0x4443528b230886 0x1bbc2e58007164e 0x24a401e4111806e) (w 0x3ae444f832d0252 0x1f3437785cb1646 0xde01b81111db6 0x22ac088cd4b00f9))) (q (q (w 0x22941988edb1e46 0x2e5c44f4193800e 0xdc196803d03c6 0x244445541b79056) (w 0x1ac400388a51d72 0x6de0db8f2300fa 0x64e0db81930f99 0x6de0038d4b0901)) (q (w 0x29b47ec8fd51765 0x6dc4ee86eb0e5a 0x64c2e780370a7a 0x173c592886c836f) (w 0xcc4765807d1db6 0x1bbc67041d98326 0x6dc0ec87db03c3 0x1cb20dbc193006e)))) (q (q (q (w 0x3fc54841d98dd6 0x7c0f141e5865a 0xd5449641ef9a7e 0x7fe0dd8e6e83eb) (w 0x32fc20384bb0215 0x7fa106c3a50846 0x1ff20ffc1a70fb2 0x2c5c1ad822f9a96)) (q (w 0x1b0c00381ff06f6 0x173c196883c83ff 0x352c5cb88b48463 0x7fc118803d025a) (w 0x173c0f781b7000e 0x64c0f080370326 0x338401c412d806e 0x1bac0ec8fd91faa))) (q (q (w 0xdc29e812d13ba 0x106c7aa40378326 0x64e7c98c2e825b 0x19920f0c98910a5) (w 0x43c6e241ef8a4e 0x8c61d2861c83ff 0x45c2e98b2b0989 0x24ec01e82eb064a)) (q (w 0x2cac4b84249896e 0xbac52487e6849b 0x25c4070895d020a 0x9665fc803c849f) (w 0x9c65648ed91cc5 0x189a140c5371541 0x14344d94295893a 0xbdc01e429786aa))))) (q (q (q (q (w 0x1aac2bd8c9c8533 0x132c34286930567 0x24fc527805f1276 0x33ea172c03d0d3e) (w 0x1a14265805f0566 0x1512159c4c50d26 0x288c1f742e78a06 0xdbc42642f78776)) (q (w 0xc26308883e85f3 0xc2e31689790ca1 0x2c12196c06911d9 0xa0c732428b8516) (w 0xd44146838118da 0x14a4295880e86cb 0x80e101803c86df 0xf217dc2fd05f5))) (q (q (w 0xc5c01e432f865e 0xc6e18d803c862f 0xf218cc3190079 0xc7c01e431d863a) (w 0x45617e8114863f 0xf207bc0f70079 0x41c01e40ff81fe 0xc46188803c820f)) (q (w 0xf2089c1130079 0xcac01e43138626 0x81e103803c8657 0xf217ac2f50079) (w 0x83c01e42098412 0xcce17e8332841f 0xcd219bc2fd066d 0xbf4108433585fa)))) (q (q (q (w 0x85617e82148423 0xf21b5c36b0079 0x24ec01e436986d2 0xe3e4be803c870f) (w 0xf21d3cae70079 0x2bec01e43ad93b6 0xf1e5c9803c876f 0xf21e6caaf0079)) (q (w 0x1f2401e43db963e 0xf7e499803c87bb 0xf21f0cbe70079 0x30e401e43e79966) (w 0x6860d0803c8817 0xf220cccf30079 0x2ce401e42c38586 0xe1617e83848837))) (q (q (w 0xf220fcc430079 0x366401e44218b4a 0x10e66ce803c885b 0xf2221cd7b0079) (w 0x1b5c01e444992da 0x117e17e8dea88af 0xf2230cf210079 0xbf42b844679de6)) (q (w 0x113e17e844e8903 0xf208ec11d0079 0x26a401e44979fe2 0x129e17e85fa893f) (w 0x1e42256c2fd1fad 0x134c01e44bf85fa 0x133e17e8a608983 0xf2269c6b50079)))))) (q (q (q (q (q (w 0xbf459044df95b2 0x13fe53d803c89fb 0x9da28dc96b0079 0xa7401e427785fa) (w 0xfae17e83ea853b 0x19a268c4d10079 0xbf40ca406785fa 0x6ce17e81b2832b)) (q (w 0xf22a2c6390079 0x9a401e454d99f6 0x153e443803c84d3 0xf225ec4bd0079) (w 0x92c01e45719a2a 0x76e0ed803c8497 0xf202fc05f0079 0xbf411841e583ca))) (q (q (w 0xf6159803c8463 0x6ec1bf8a47058d 0xb1e5d8880e8567 0x1dea17ec1eb0639) (w 0x1ac437188fd08a6 0x60c0da83ee8aeb 0x161e0768f388af7 0x19342f9875b13e9)) (q (w 0x267437385250a3a 0x3f9c22085528b3f 0x22dc2b3859f1162 0x18941f2864710f6) (w 0x1cfa220cd4b117e 0x13cc299876f0446 0x1b8c603898904d6 0x26b46d981211922)))) (q (q (q (w 0x88e31282eb116e 0x88c4d6858d07ed 0x1bc1cc8b5a8447 0x2e046038c6312ce) (w 0x1b9c28e852505d6 0x31746ed82c90c4a 0x1a82135c2eb0c4a 0x294442d4399800e)) (q (w 0x536245814c89e7 0x112414e868f1a01 0x13fc1fe840700aa 0xff61a58a14853b) (w 0x1a3c08484fd0b09 0x1ffa27ec4c30996 0xe22c6c89919ca 0x10e22cfc7cb0c8e))) (q (q (w 0x91455180b50e1a 0x36bc29a8837096e 0x15b42988d448873 0x19ec17889c71d16) (w 0x233c46f83250cee 0xce408a83cc8b47 0x15540c58917031e 0x4e42d184a3165a)) (q (w 0xf4c40a84e1022e 0xe5406080d31b5a 0x332c26184c50a02 0x20dc0f184390d02) (w 0x12dc2758daf0a6a 0x36ca060c0050576 0x1e6402b84690c46 0x45c01884c501a2))))) (q (q (q (q (w 0x139c2458a790796 0x3042cf4031896e 0xc625b894b0062 0x138400d81af0039) (w 0x332c256811509ce 0x3066ad84b70d02 0x2f414d8a8b062d 0x314402b83390cc6)) (q (w 0x36b434384e1165a 0x34e251824507a6 0x13920c5c6251b65 0x91409d8a930bee) (w 0x14d4280418f8f1a 0xe342738713084e 0x4ee0c786810276 0xf4c2738af10031))) (q (q (w 0x155406981d6835f 0x332c6ad84a319c2 0x75a069c4b70986 0x1bc42a98557094a) (w 0x9cc1a0890d0db6 0x20a40eb417182e2 0x11a4320826f0562 0x140401c814d034a)) (q (w 0x14402b80d302e2 0x45409d81af09ba 0x1a0434c8ccb0986 0x162415d84b7031e) (w 0x2d2018cd5b0062 0x139c00e85350182 0x356c00a83dd01a2 0x4e40d7401d8062)))) (q (q (q (w 0x3e405584c3071a 0x356c25b81431be6 0x356c38681ae8063 0x15e018801d04b2) (w 0x208415b85cd1dbd 0xcdc6f1880b150e 0x1dfc301838d05d6 0x1a6426180570f36)) (q (w 0x339407082bb096e 0xc400e80fd04b2 0xc400e80fd031e 0x12dc2628d5b096e) (w 0xc63588e08803b 0x1c44302405785e2 0x1cfc13d87870e0a 0xbc413a8ab50e06))) (q (q (w 0xca4192858f044a 0x23f45c08b150c62 0x23f42838a56816b 0x24b2060c92d162a) (w 0x3061ad80c10a1e 0x14ca068c21f0b65 0x1b9427887610efa 0x354461740d38cfe)) (q (w 0x4ee00e883f1a16 0x51437f8dbf0ebd 0x1a440f417181da 0x2b043968038831f) (w 0x2a4c7c941a590f2 0x6be25b8c2f1a32 0xc92122c6870635 0x16fc2bf419d833a)))))))) (q (q (q (q (q (q (w 0x1f1a14dc3a30c1a 0xcec1b142b18a62 0xe21a0c37b1252 0x1ba422c868f13d6) (w 0x2a5420384030986 0x22ca1b1c3a50e4a 0x22fc1b183a39afa 0xcc43e7835501da)) (q (w 0x173c17582b704ca 0x3f468083a286c7 0x3b425d83530fe2 0x27404487cf0f26) (w 0x3f6175802106c6 0x1bac3778a3b1175 0xb2c385880e86c7 0x24403f87b1109a))) (q (q (w 0xf6c0b3400f801e 0xf0c58487b080ff 0x42458081668747 0x2afc3d843c38662) (w 0x21340b581d5101e 0x1b7445f43cb8786 0x17bc6ae834506aa 0xcbc1b1c3631bfe)) (q (w 0x213400388b50796 0x34a442643cb8786 0xf0e00388b50786 0x34197807f076d) (w 0x4241e588b30786 0xd8c426400f801e 0x1fe4598007116a 0x22d476d8d4b1175)))) (q (q (q (w 0x1fc19885f5000e 0x18641d1407f917a 0x6dc76d88bb0bea 0xd8e19788b30286) (w 0x92e19786190495 0x92a1d1c6251175 0x22f403f800f06c6 0x13ec1d488ba801f)) (q (w 0x1fe00388b5043e 0x92e3f888f7101d 0x87c03f89ad065d 0x3c4268007116a) (w 0x352c45f407f917a 0x171445d86ad0dd6 0x3c03f8edb0662 0x3e45e8007116a))) (q (q (w 0x1fe45e85cb14cd 0x1a1c198849f1259 0x1b0c00786f500fe 0x1a144588aed117a) (w 0x1b0c00786f500fe 0x1fe00788b1126a 0x352c45d85cb14d9 0x1fc45e8007116a)) (q (w 0xd8e649880e80ff 0x3b1c45d800f1162 0x22f400388b5117e 0x2c04569407f80fe) (w 0x3c38e88b0876f 0x1c3a1e1c07f109a 0x26ec45d83cb8dd2 0x1ec40e787f11312))))) (q (q (q (q (w 0x22f400388b50786 0x3c458852700fe 0x26643f843c3917e 0x22c451988fc879b) (w 0xf0e40783c3001e 0x22f40038d291169 0x22fa1edc07f109a 0x22f41ed807f0796)) (q (w 0x254c01e43cb9176 0x1fc00788b10a1a 0xf221cc8bd065e 0x219445e832f00fe) (w 0x40c496403d87b6 0xf6c1e58439007a 0xf2e4e68990807b 0x21941bf81c30fe1))) (q (q (w 0xf6c19783c302ca 0xf4166800f1162 0x59603f88bd109a 0xf0c0b283b70795) (w 0x3c45883db065e 0x22f4426803d059a 0xaac4d6403d80fe 0x1084045816a82cb)) (q (w 0x7bc45843b78c32 0x21ec41788b7158a 0x23dc3f843c38c32 0x45c0b043c38786) (w 0x1e4c55f83250f62 0xc6428d820f05d2 0x21341e18345063e 0x10620b0c619076e)))) (q (q (q (w 0x5840d3861917e2 0x209c3d8420f901e 0x5846b988b103aa 0xd14107884d101e) (w 0x83e349838682c3 0x58630c81610632 0x4d218cc86502d5 0xc8c194804b05e6)) (q (w 0x1f1c38d821f0eca 0x310440741358e76 0x95e12b87fe85e7 0xffc1e7841d19f9) (w 0xe942cc84330ce2 0xf0e34e885a876f 0x37a1e5c8851335 0x33f41f589b50c2e))) (q (q (w 0x4341db80a90342 0x166425c868f074a 0x4e22c801281bf 0xc0c447867b0e89) (w 0x1fcc462836106ba 0x43642788c31192 0x7c433d874503b9 0x7b6183830303da)) (q (w 0x17e215ec2bd1d09 0x2a21dbc6c70b36 0x259c3d08429091e 0xedc32980bb059e) (w 0xd7c3f888fb057a 0x12bc0f68361069e 0x1fdc3f387fd08d6 0x11ac086836d052e)))))) (q (q (q (q (q (w 0x152c0d6881e8177 0x4342828e2c821b 0x23ec0f682bd069a 0x238c40088cd06ba) (w 0x23b445f88f310ba 0x16fc2d680410176 0x8c44da839101c2 0x141d28df319fa)) (q (w 0x42c23584b7095e 0x166425c843301be 0x10ec22c80a88177 0xe942e389430806) (w 0x10cc33884b90d1e 0x4a085c0df0b32 0x1a3c201838513d6 0x43627e86da8027))) (q (q (w 0x12e434580a90876 0x436345810c835b 0x213445d83e90f61 0xfa43dd41ed80d2) (w 0x17bc0f6885b11e2 0x16fc0d6848f021a 0xe9405d80130b86 0x37c2358671096e)) (q (w 0x42c2cc84b90866 0x123c5cf40138342 0x4e0098cbe8177 0x45206fc74b02a9) (w 0x132c34784bb1eb6 0x16fc00983a50986 0x2246b180188217 0x12e41c283910536)))) (q (q (q (w 0x130c2ee8a690d1e 0x42c2df83a50866 0x6424688708217 0x4361c884c28033) (w 0xe9408584ff0866 0x6424c85d88343 0x119c34783de8033 0xe9400c81a0835b)) (q (w 0x1c942df810b035a 0x12e40544019874a 0x7bc40740a98976 0x20720d0c8b70217) (w 0x3d443ee41ad9b4a 0x2ea118c01303db 0x3840dc40838106 0xe9415d84cb117a))) (q (q (w 0x4c3ee80630462 0x107c07f86028177 0x216a0dcc0191a1e 0x53414e85c7133e) (w 0x23c41d284330846 0x1bea14bc2310032 0x22f41d284c3095e 0xed400987dd0576)) (q (w 0x1cc44e188f48537 0xaf647882cd0af2 0xaf418b82e90e79 0x1ffc470885b18b2) (w 0x100c06c85ad0b8e 0xaec45e829b0996 0x8c400987dd074a 0x6447882970176))))) (q (q (q (w 0x1ffc7dd87dc852f 0x22f400980e101b2 0x3a7426a429b8576 0x340415d88bd095e) (w 0xaec45e8efb0536 0x23d214dc0130fba 0x216c05486171462 0x11241e787ff0b0a)) (q (w 0x1a3c06c83130b8e 0x32fc67e820d07fe 0xa6c4658423029a 0x23c41d28433052e) (w 0x2ec00987dd0032 0x23d41aa83c2841b 0x13ca14bc3eb0c2e 0x2a41e7858d06a6))) (q (w 0x32fc34784bb052e 0xffc106823111e2 0x108c0a684070b8e 0xe9405d80191196) (w 0x52f 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,67),(3,2040039),(4,1139543212245655721),(5,212945635877918577219155836932),(7,1013427574171172950),(9,15369576601),(12,16175112393),(14,15101255881),(15,1966243),(17,17593863946245),(19,136901614182452),(24,37782732234546205333749791),(27,136904298537032),(28,131956026753228),(30,117658012811350),(33,10939236377),(34,3911007005393234894870),(35,98531217821736868141146180),(41,9298280471586015019100),(43,37782732234546204863987743),(44,4464589503479815667737),(47,12349120564),(50,8389533756),(51,702645114753835061),(52,16979533911),(56,1139536063473451095),(57,2494998853555208902241349538431006),(58,32038969464751920242696214),(61,17614360195764927892965315670062587908),(62,138555177050236),(63,963863239258472534),(65,932355636938809479),(67,2080579592),(69,7895967656007152246870),(71,8389042205),(73,7416311779893550694533),(79,277330607474187983474303238160),(80,123151745196057),(81,1139537164662710374),(82,8412724226537056411780),(83,14361501719),(84,14161658060),(85,1335320),(86,4026785817),(88,9445872513349783945416),(90,2535578531065593306040900746682390),(91,9297717507337063047193),(92,1033125767164584837124),(93,1117018615159267448),(96,309517050156026528429735395357),(98,8388845593),(101,262472003489930288054682533909),(102,10404368998033204142103),(104,56630687637529),(105,302086991810375560094663557138),(106,74357276821027540949966995),(108,10537312308),(109,15034138720),(110,1108007568553951367),(111,79166515085320),(113,51130847731741),(116,58280626069529),(120,1108003719927611502),(121,117653515968537),(123,84122639949876),(125,139105000063037),(126,338956798379371802981118929131324035178501),(127,10000425012),(128,1153058410314932393),(129,963856090553565245),(131,84122639835188),(133,963828600883822658),(134,882794597205459076),(136,1135044010395443303),(137,10000310324),(138,5756068780064155664437),(142,1153060609002528820),(147,463922444504342535),(150,1153060608935755995),(153,56631359103049),(154,152464945569170314589356026785678915518488),(155,72544072572557129944342660),(157,1139543211977138364),(158,14362542231),(159,140752589160543),(160,125351506649129),(166,1080987620258488521),(171,1153054010858741905),(172,1134975283401924633),(173,9445872513350320849097),(175,4612185974616713928748),(176,8449572657244570042420),(177,62125158686745),(178,7449518127),(182,1080987062314016800),(183,14499546182396724600850),(184,1182071540700742911100902374766373612128714758),(185,14647043593583743614985),(186,70125593482758460514418760),(187,14429429813),(188,131954817982561),(191,136347495702588),(192,68721691566101),(193,8389271631),(196,6241361941),(197,7584145430),(198,626470203840244957347201654932),(199,68177841807390),(201,125908712874190),(202,76171182140318101745598517),(203,328791912003870725),(204,508963389251969097),(205,6308880431),(206,27490005540891),(208,117654254436418),(209,4026769433),(210,633901773527655913400615641248),(214,16643981399),(215,1108011417515778198),(217,702630264903557149),(218,8389255239),(219,1121520013615366168),(220,1031442525657808948),(224,140752589545632),(227,436871705521192977),(230,1548449),(236,1139547610023706843),(237,8744788131264694026292),(238,2150098844208105591415719610859524),(239,118207567241319),(240,1035920280856018984),(241,136904097587362),(242,1121489226954858548),(243,508960089106014233),(244,10939768893),(246,136349643374625),(247,58280626372639),(250,8389361717),(251,55528894341140),(252,486444291670253573),(254,10773132750418941878276),(255,756691059061342248),(256,88255274414892394825711620),(257,95119098552372),(258,9298280511169976664088),(259,92919806599220),(260,125905424130100),(262,1117018615159128116),(263,12013740084),(264,774711505958502453),(265,1153060606586691772),(266,1026915284114505781),(272,262474118076930293647676858374),(273,529872492769008542963305193497),(275,10847144907794660253702),(279,1080949680865337372),(280,1117018615159128097),(281,126455515512999),(282,126455515504777),(284,72541157451000251958239256),(285,279806489176274883393993629702),(286,139104865747031),(289,8412724226537727524996),(290,1112490274037334068),(291,6912925737),(292,1040449722698113064),(293,117658213859388),(294,968366289130143784),(295,968366289130070056),(296,436899746758787103),(297,10773132750418941878293),(298,14499438108649850052614),(299,1116978477548707893),(300,14429691956),(301,5192923331459193766060065518198937),(305,1139543212379906212),(308,9335133490565417771060),(309,279806489213181898284958392345),(310,1806001728584532012),(312,633898146196763218252968230952),(314,68724644716614),(315,5132066196407398642239043458498613),(317,68726725271643),(318,887265758219247657),(319,102266259734690),(320,1121528813467656399),(323,8389607469),(325,508963385963290661),(326,7315234848),(327,9445818460808271995045),(329,633901471333153050184327495884),(330,1139543211977195725),(331,1117018615159128160),(332,12013690932),(334,594281345004065825439253545012),(335,563008231967023129),(338,140754468610253),(340,3355828239),(342,60476293955598),(343,391853302507372569),(344,277332120254983152427275223071),(345,222108462587929),(346,131957436039311),(349,15369691337),(353,14429659188),(354,153825243944818340660871594896876508332036),(355,117653515943961),(365,756672915240050728),(367,1085469776657268881),(370,9187235237567327010856),(371,563003286044237856),(374,32989308690452),(375,29139474259987),(377,117654254436377),(378,12550823988),(379,50780197550026249432801305),(380,117659019255848),(381,102266595065909),(382,846774596413063205),(386,391842306787057683),(388,1139543211977056444),(389,67077793251375),(390,1002753497152480338513062150150),(391,9445872513350387933352),(392,103916265185332),(393,101715899752500),(394,900773256620318749),(396,6789122481387425824820),(397,828760198978109492),(398,846774597487591476),(399,846777896022474804),(403,80273342496855),(405,101716168220724),(406,68177841971287),(407,136901614051380),(409,101716101103669),(410,136351858360373),(411,136351858229301),(413,4094124054),(414,20771479608897131142536888386639151108),(415,4027015194),(416,37480611324986905103400982),(417,9187514500331408646344),(433,963832449577263190),(434,68723033874464),(435,11953940559863398596612),(436,139100905906228),(437,139100905775156),(439,14362075227),(440,138546787033113),(443,1013396238090027144),(446,262463237560063796651325702148),(449,80273342496835),(451,14094114868),(453,224307217989731),(454,887298196832829572),(455,9445854497302006538292),(457,124804368744580),(459,4169419074803425943564),(460,9187442366309365702681),(462,981902380337037398),(463,1139547611433148617),(465,1080981565763018838),(467,115461875507252),(468,7584145446),(470,1139514621251829812),(471,1139547611097276600),(473,1026932878649892996),(482,2150148367250544283765036835766278),(483,14094147636),(484,12027736550504854511622),(485,138548934516756),(486,7895909093815544889397),(492,29139205824517),(494,1204276),(496,9445872479810115239988),(497,7181492294),(499,756686660007526440),(506,37480832969673354212917292),(507,7584145478),(508,130299711848489),(510,1842040974185308206),(512,70126147164360480325681288),(517,81917106176028),(519,127008023060630),(521,14428897333),(522,15053020595190753755202),(525,828760199313530932),(529,15369724105),(530,5839044630),(531,119860593524899),(534,1153060609002414132),(537,15369576611),(544,5192826731027596659591457771266073),(545,140754468184116),(549,7584145449),(551,9334737104521325355032),(552,4058707082415199346758),(554,138546787311641),(555,1112492474402897972),(559,103915594154037),(560,139100570230836),(566,107),(568,779213455983091860),(572,563003284902903825),(574,436900845800652817),(575,68723033759769),(576,9335092916379678318617),(577,62129319895063),(578,436900846203641888),(587,9445872508947844579380),(595,1139537709519003701),(598,5756068781163868618805),(600,53332421566486),(602,1801492083522560018),(606,1085494519158644788),(607,968359691993366581),(608,1139542662422175796),(611,12684369949),(612,463924093771915289),(615,74960817127884703157878837),(616,81922609283096),(617,1121523864993734708),(620,51682885181459),(621,76170813038783647179350103),(623,846777896962039860),(624,122060220711062),(625,9187478466033005797508),(628,8560329703775375245365),(631,131948912320599),(635,454900949316870173),(637,1121528813736173752),(644,77380587588826834209931424),(648,262472305979671133941301526556),(649,1567320846489067548),(651,68177841807427),(655,40133852299271),(669,1080949679992873013),(671,4612235519709502054433),(673,1085494519158989007),(674,14698094644),(675,81915562631190),(678,950360687451996212),(679,138546787024920),(684,8264650308411063984201),(685,17614218290707897344691027106951602199),(688,1794196),(690,15436906723),(692,4501496501875354517541),(693,9298280541413258748088),(696,1153058410314539060),(697,53332488216601),(698,309517049897745089800708833310),(701,68724778934280),(707,238718270792998917),(713,98531513046213137300832328),(714,3800484196624749502471),(715,118199647674376),(720,1071984270166769830),(729,5838782489),(747,508965036438577177),(750,15369216133),(753,9482761497894420971673),(755,127008492937366),(756,15089828501747556081668),(757,56631425908743),(762,1121520014622662780),(764,309519165997544756919495245870),(767,68727664844845),(769,131951194325124),(771,9335160511064878801074),(772,508929300431577105),(775,16912449623),(777,77380587593335930254500013),(780,10268876852),(783,92367366053928),(788,62129319985199),(794,13503521126143398363182),(797,3800421132488487018521),(799,8855513641600037798089),(802,131407076245678),(804,136347831435351),(807,1139547611030364308),(819,123155772473377),(820,127008023060574),(821,1134990675491069976),(840,9187491968584946090036),(851,10939768919),(857,68725852823612),(863,9076816018191838306482),(866,76171182117838041390915780),(871,68727060684848),(873,85768417017884),(879,60480052568111),(892,1751936540138848260),(894,1769950938648330244),(895,1787965337157812228),(896,436871705521209361),(897,1751958533056086060),(898,1823994134176776196),(899,1040449725516685447),(900,8412152194057900466201),(902,1237045),(903,1153058405080047668),(907,131951932645510),(911,138548733771828),(912,12684894256),(913,3350811),(914,1794244),(916,3252517),(917,115462211084421),(921,495452590437032015),(922,68727664648261),(923,1769972931565568044),(924,68726322380853),(925,1783483730447679532),(927,1819512527466643500),(928,1842030525603495980),(931,1085495067304075400),(932,4612190479866615316540),(934,360328106927792153),(935,3318085),(938,3252551),(939,3318087),(940,1826854),(941,307041169708493860410606764060),(942,14942340130748496445506),(945,68727664943149),(946,6912786473),(947,2271892347914856037619194541916176),(948,262463237855234218180017823750),(949,3318097),(950,3318109),(951,3318111),(952,279806488733480985624857280541),(953,80273342496875),(955,756685010740740136),(957,2150173131189928875084353894891550),(960,900800198816596040),(962,1134987379439861884),(964,32987026743317),(965,1139547610292166804),(969,963850593599782998),(971,126450682732569),(972,1035908187637710950),(974,1008886589873487968),(978,1139547610292166844),(982,1153060609002791112),(987,3726571094802340061209),(993,463924642991120452),(995,33854018585804027250196524),(1009,1035937870290165785),(1010,14093353013),(1014,16106971203),(1021,7583793193),(1027,138551150108828),(1028,1139547061273624663),(1036,67077122302031),(1041,126452226637911),(1042,8265109703064537825376),(1046,8855446018328407760969),(1053,8389042224),(1055,1139543212715417788),(1058,9298276029567159885984),(1060,122060219932713),(1067,67627347927078),(1071,1121528813736173783),(1072,14647012061239996260375),(1073,68725651234869),(1074,86321931657268),(1075,53328394526740),(1076,1080925489729839124),(1077,131949784858711),(1078,131955757654128),(1081,1080932088410931287),(1086,9445818456959243444425),(1088,110511791440006),(1089,68723033874452),(1090,138548934582325),(1092,20605184110272963916698429520840228892),(1094,1139537163924217958),(1098,1117012568181407864),(1100,1116972980930379896),(1102,1139533865389334624),(1108,68726724976693),(1116,1153060607929049303),(1123,4026966057),(1129,7583793197),(1134,62128782958640),(1139,7583506449),(1141,5838880799),(1143,391830761847857172),(1147,4026785821),(1148,463922444504809545),(1150,1024094),(1151,1139536064412590180),(1154,1008924524299419676),(1155,436896997308620825),(1156,56629546762262),(1157,463922444504735766),(1158,1080994217999245484),(1159,138003139313814),(1160,8188207207),(1161,1153060608935755924),(1162,7584096335),(1164,83572816527384),(1167,1955571067137462280200),(1169,56630687899673),(1170,2056340),(1171,140754468831380),(1172,434198),(1173,5838905375),(1174,8389361724),(1176,74357498236005668173193351),(1178,963839046244286517),(1179,140754468921580),(1182,68722496970784),(1184,1153058407294894249),(1187,60479448473622),(1188,7933005284632488460420),(1189,14094541001),(1191,1153058409979388088),(1192,6825997952935096811548),(1196,1153054010859135136),(1197,3557064724),(1199,309517049860838085356178350126),(1200,1116976830227611700),(1201,1153060609002873020),(1202,1080948033208582196),(1203,262470492037476332793191841836),(1204,140754200223928),(1208,1761428),(1211,1044947826982305928),(1212,8187682863),(1213,55616491349508640773226512),(1217,626470203840213424454034014365),(1218,1139547610023682263),(1219,16846086294),(1220,7584145502),(1221,74357129229031411410845828),(1222,1008868445380747289),(1223,6308945942),(1225,1040445326731427912),(1226,29140413816852),(1227,3557007380),(1229,4026966036),(1230,3557007385),(1231,7583637536),(1233,269902968640626434001976442908),(1235,135254830145686),(1237,85772108537880),(1238,434214),(1240,1080987066072563753),(1242,13154623641),(1243,508960090515644448),(1245,53329870970909),(1246,10201341985),(1247,83571273031704),(1248,2271904730338006202848682145497134),(1250,131957436039345),(1251,770099),(1253,56631359103017),(1254,6509953055),(1255,684609272277180440),(1257,83571273113624),(1258,9076883578784056991945),(1260,76171182117838041390874820),(1262,138555176222816),(1263,68725986730015),(1265,62128917127235),(1266,4026966052),(1267,118199647674390),(1268,62129655382057),(1270,279806488991811963850456473632),(1271,9445872508947844579485),(1274,508960090381426713),(1277,64684910555966184312061977),(1280,53332152991769),(1282,3579060203602160377881),(1285,262471701406026817888745537580),(1286,62128917299217),(1287,328801260268757017),(1289,8265109703060846256181),(1291,108312969494662),(1292,109959552180296),(1294,1958013),(1295,125352714993751),(1296,508960090045882393),(1299,2550390809),(1300,83019436843078),(1301,40134322102279),(1302,436896997979709465),(1305,14362091615),(1307,508960090515644441),(1308,117654254436412),(1310,1044961022799282309),(1311,9298280544712867512544),(1312,8389042196),(1313,328785314934104086),(1314,129757943210147),(1315,401455),(1317,238708374114582547),(1318,900767759061950487),(1320,62126433837088),(1321,328785314934104084),(1322,8389042217),(1324,3726571094801937383449),(1326,34156065568772144920764464),(1327,3154378774),(1330,463910896545333273),(1332,1286291),(1335,982946456523914255214187790340),(1336,8389402711),(1339,62126433763345),(1343,328789163828887577),(1345,15905824828),(1347,3221479449),(1348,14430011540),(1350,68722698199065),(1354,140754468503740),(1355,463918595274170393),(1356,508963388580765721),(1357,508963389050642505),(1358,901171),(1362,135254360244374),(1365,8191322751508778467462),(1366,1121531562515046584),(1368,1139547611097391305),(1369,29140346839060),(1370,33551491928950896100589612),(1373,8389320735),(1374,10201260056),(1375,2751717393),(1377,68725986730009),(1378,8301863584571713593492),(1379,8389509214),(1380,9445818456958974943392),(1381,1153045214363574432),(1383,1153045214564450385),(1391,109408319979558),(1393,8855401035659521876039),(1396,68727060881502),(1399,8892371100950639263949),(1401,8389492828),(1402,8892371100950437871782),(1403,463918595878494230),(1409,2023572),(1414,15369609364),(1418,1024110),(1419,1135033560404377661),(1420,1135017067729715261),(1425,140754200363223),(1426,136904768676024),(1427,1121528813467541688),(1428,9445746393866841825433),(1429,756688860038086696),(1431,3557031965),(1438,1153054010859307215),(1441,77380587633869428358938834),(1442,8388861981),(1443,3557023773),(1444,123151745474613),(1445,9150125532650148200473),(1447,4612194980714644938793),(1451,84122638991388),(1454,1450016),(1456,549493036985049138),(1458,1787965337627713540),(1459,62129320009769),(1460,794715),(1463,16107003945),(1467,6308487193),(1468,7584178217),(1469,3154452512),(1470,53332421115933),(1471,712723),(1472,204819),(1476,108313439338637),(1478,770107),(1483,5838905369),(1485,7382769695),(1492,1135039063399170237),(1496,3355697177),(1499,68727060865084),(1503,22542538678277),(1506,1819512527466668073),(1512,68726255394893),(1513,127008492937417),(1516,59380540940324),(1519,59380540940356),(1521,55531578957860),(1522,1071983720276877513),(1528,1548320),(1531,22542136057863),(1533,8389091360),(1535,1826941),(1539,901179),(1541,6509953049),(1543,56631627382820),(1545,8560329699926614810760),(1546,9150670547930928717944),(1547,74960817064825511073480744),(1551,9076798001593969737874),(1552,563003286043754525),(1554,68727664812061),(1555,14942340134597927993410),(1556,1067478469435760772),(1559,1761476),(1560,1761301),(1566,8388870173),(1568,6509813785),(1577,1044949476249747589),(1581,495452590168531017),(1582,6912622639),(1585,17614360195764927892965315670062546948),(1588,15033172055),(1590,68727664902197),(1596,1139547611433017528),(1599,1139548160853377249),(1600,1153060609606951141),(1602,130298906689604),(1606,74357424376962982666748038),(1607,9187514494832574906515),(1609,62129319976991),(1610,7932928701997742358663),(1612,828750302635262087),(1620,53332153073695),(1622,138004011778248),(1634,9445818456959444656288),(1636,563012082606710825),(1637,1720453),(1638,29139004497942),(1639,53327991848980),(1640,5838725145),(1643,130298906689572),(1646,712771),(1647,463926291520200745),(1648,1153054010859307209),(1649,6510051357),(1650,13490167941),(1651,138003609215111),(1652,6509994013),(1653,139105000063008),(1659,184665178586120209),(1663,127008023060575),(1668,62129789599785),(1669,1761413),(1671,125908511432852),(1676,1108003719927685270),(1679,3557023769),(1684,6912647209),(1688,1121531563320549560),(1694,1121531563320606945),(1697,9335137996365948010660),(1698,279807395833728110513388732462),(1701,8389533799),(1705,16845930644),(1707,9932816451),(1708,14094147737),(1709,14430085321),(1710,55529364168745),(1711,14429692057),(1714,140754468626620),(1716,140754468438164),(1717,62127776063527),(1719,1112516666678911140),(1720,29140413874205),(1721,6510051359),(1724,55528894308372),(1726,454892702778163205),(1728,463926292795433001),(1731,47833453633555),(1732,463918595274121235),(1734,6912614447),(1735,495452590436966473),(1738,47830433693704),(1739,131957436063921),(1743,5838782483),(1746,712735),(1747,563012082606833700),(1748,10256777042040268718098),(1749,122060220457095),(1750,122060220211335),(1751,1040455223679312073),(1753,901142),(1755,262472003526792244406432153644),(1761,1139547611097530583),(1763,1139547611097391288),(1764,1035946122063691804),(1766,252559716987521837668862312452),(1767,262463237744553761983627837444),(1768,8412679160296561352741),(1772,7382687823),(1773,508967237542551600),(1775,262474421489161483201370275844),(1778,8191322730618124664967),(1782,55528894382125),(1785,13490135173),(1786,454892702644117512),(1788,8389492796),(1791,486445391383273513),(1792,56627600547865),(1794,56630956449865),(1795,56628070391816),(1797,1121522215726686392),(1799,968375085693083795),(1801,109408991109221),(1803,508967237542346769),(1804,2150170654704944627616125928456236),(1806,127558851682329),(1807,1044962120431878238),(1808,1842030525804879918),(1812,26391030702085),(1815,3221479453),(1818,7584071727),(1823,6510272537),(1824,5839044633),(1828,463918595274252313),(1830,1085497268072390852),(1834,98530332314965985013850118),(1835,2292174755704676234238832587186222),(1837,680100174890721353),(1838,68727060865077),(1841,981897982156013608),(1844,1819512527668027438),(1849,725163654659670032),(1853,684626310412361752),(1854,1085469776657326242),(1855,130298906443812),(1857,9445872504003733766317),(1859,7583686688),(1861,8188207151),(1864,8389533749),(1867,7584186415),(1874,74357830281905344559308966),(1876,47830903496724),(1882,9445872502350774812829),(1883,1121528813937500344),(1890,1139547611097530552),(1897,1112516666678870180),(1898,1121531562514907305),(1899,277331515939669825596911108140),(1900,1153054010859167904),(1905,88255274419400942389723140),(1908,9445872513895646904477),(1917,1116958684124225559),(1918,40133852299281),(1919,1008892084880678937),(1921,136347495620661),(1922,139104060399804),(1923,262463237855265752722788368388),(1925,1153060609606852813),(1929,3557154857),(1931,391835709717291015),(1932,436889298781020180),(1934,1819516378978623520),(1935,1139547610023649464),(1937,139104932864184),(1939,140752588628001),(1945,34156249905595844747378692),(1946,508967235126427693),(1949,85772108308513),(1953,140754468757692),(1954,74960780054221777002504212),(1955,62128916865049),(1956,1000287592003346619396503273478),(1958,2056302),(1959,1139547611433074913),(1961,92361661358105),(1968,9445872458365409861673),(1972,9335183041156771029112),(1973,9150125545847375052825),(1976,1819512527667970077),(1977,1026935627428962436),(1978,1139543211977056457),(1979,279806487847924655903637291012),(1980,125358420099272),(1982,29140078297108),(1984,83568722616344),(1985,3557138452),(1987,140754468945981),(1990,1318972),(1992,508962286787174408),(1993,125908712800453),(1996,136347495620633),(1997,6510051353),(1998,6107619350),(1999,53332622835741),(2008,14631420108),(2009,139104395993248),(2016,10201260055),(2019,1153058410315260105),(2021,1139543211976630417),(2037,9445872513350387933409),(2038,4523492387239070366870912740982920),(2044,15435874391),(2047,8486204919017993150497),(2050,436891499951816733),(2054,684629060466475032)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2691744 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x276420083b51ed5 0x2ec1d285630b5a 0xa5c15d88bd0032 0xcf205dc0130fba) (w 0x23a444b81270046 0x8c440e81230a46 0x22f400c88f111ea 0x4c3ee82970576)) (q (w 0x8c418280bb11c2 0x22f400987dd041a 0x3b40a740bb8576 0x4c3ee820d0462) (w 0x48e00987dd1df6 0x48e09182bb1179 0x8c62908625128d 0x13646ef84771459))) (q (q (w 0x12c440e8523120e 0x23c414b812311d2 0x2ec24088e10032 0x1f7410682bb117a) (w 0xaec45e8efb0026 0x2cba05dc0130fba 0x48e1618fb3034e 0x1f9c091824f10b9)) (q (w 0xcd40b441239abe 0x9346d681390586 0x9240f041398d3e 0x48c42c81390a32) (w 0x1e9c1688e2e8273 0x4e40e881d50fce 0x48e402812310b2 0x1f140908f53029d)))) (q (q (q (w 0x131440280e10246 0x187c16d4123896e 0xb9a091c123109a 0x21540f741398a3a) (w 0x2014091884f108e 0x9264c488588247 0x2cac3bb84ad191d 0x131468581ff07ce)) (q (w 0x48c42d84b7000e 0x2164649884e83ff 0x214c0ff839f003a 0x48c42d8699000e) (w 0xe7c12441ff900a 0x37428c800710a6 0x48c42d869903fe 0x924429424d896e))) (q (q (w 0x7fc06e8519000e 0x48c42d84b70d32 0x3429e82428493 0x12dc34c81ff01ba) (w 0x48c42d8dc30b7a 0x12fa121c249049a 0x9c4188815d0322 0x1314121884f0276)) (q (w 0x9243748dc70f5a 0x54091885b096e 0x78a00ac24d03fe 0x2ffc091885b1042) (w 0xb9200ac01510ba 0x124c17b41ff8c32 0xa940a68e631096 0x1bac0ec855308d6))))) (q (q (q (q (w 0x48c42d800710a6 0x21720ecc015109a 0x21340ec82439576 0xbda0ecc805002a) (w 0x154c425846b0952 0x214c0ec86ef19c2 0x216c00a884d000e 0x2cbc3f341d98246)) (q (w 0x7643e281ff03a2 0x766091885b034e 0x7642ab86eb0485 0x48c42d8015109a) (w 0x16f403841d9900a 0x7fe374839f0d4a 0xcca0f0c00703c1 0xe7c4a786851ab2))) (q (q (w 0x1ba4221830f00e2 0x92600a82f88487 0x216a0ecc1d9109e 0x76428c812303c2) (w 0x1b6418884c483b3 0x936340868503c3 0x213c79181ff0666 0x1ba400a884d0492)) (q (w 0x48c42d81d910b2 0x926374830e83ff 0x48c42d81d910b2 0x9c60ae84c4849f) (w 0x1c3c674884f1f66 0x1a1412181ff0fce 0x93c038839f129e 0x21340ec88590dd2)))) (q (q (q (w 0x48e091885b002a 0x217400a861f1099 0xd1c17640158246 0x76614189e48247) (w 0x7fe0dd830d0565 0x18941858d6b10ad 0x14ac29884148487 0x19cc3a98592849f)) (q (w 0xa5e60386e30e6e 0x24a214dc0070685 0x1b6a024c9ad0092 0xace3578673190a) (w 0x22f215ec1ad1179 0x3c8a167c8ad1216 0x1a43ee42db804e 0x1b6434583870f9e))) (q (q (w 0x151c1f042e585b6 0xc9433d856f03d6 0x4a446b84430ffe 0x2e040ff42e780d2) (w 0x1fc40ffc1bb1456 0x110c2f782e7116e 0xb9416d80050dba 0xcac10784de85cb)) (q (w 0x1f3c2eb880e841f 0xb9e00288b71176 0x83c17380690359 0x83e17286ed0dd6) (w 0x92a16dc2db1039 0x83e107836b068a 0x1a41078da505b5 0x3aa43e0420f841e)))))) (q (q (q (q (q (w 0x142407081a71256 0xcc405885cb1226 0x3c0c1f286eb1e46 0x172c22088ba8497) (w 0x1c37588b50162 0x22cc03f88bd0f9e 0x1fe10783e50496 0x2e0406986b918c5)) (q (w 0x1460787c303f6 0x157c45b8ded0a7a 0x34e1758bb118ba 0x1c147a48e690f11) (w 0x22dc00289291702 0x17ac62e80d30736 0x1fc2069c2eb0abe 0x132c4da80e1132a))) (q (q (w 0x249436d424b872a 0xc0c3f88345020a 0x98216dc5ef132a 0x1bb415b808b0ba2) (w 0x131449383790976 0xc8c17f82170d3e 0x17bc0f582db01c2 0x1f3c1258bdf181e)) (q (w 0xbac1f2858901a6 0x22e03f88ff041e 0xd1417f8e7f0db5 0xb6e024822081a7) (w 0xa8c172c0491b99 0xc92151c00506f2 0xa8a173c2eb018e 0x34c4f282e703f6)))) (q (q (q (w 0x384262868b135a 0xbac3e7824b046e 0x13147d9818c81a7 0xd140c6c1d1020a) (w 0x34c4ca83030fe2 0x23fc10782eb0f9e 0xbac163808b00fe 0x1fe03f8069041e)) (q (w 0x2a5436c82131959 0x15747f685528117 0x197432d839d006a 0x249c5c4843d1852) (w 0xda418887ad0996 0x22c19985d50886 0x1c3758f230162 0x1fc1f28071117a))) (q (q (w 0x34c038800e81a7 0x1ec2007c07f07ca 0xb3416588bb1f96 0x3ecc390808a81a7) (w 0xe5c3bd41fb8dda 0x1fc40d58187030a 0x6341bf836f11ba 0x22ec1bc834514ba)) (q (w 0x1a445b80d303f6 0x23fc1f2853d000a 0x34e007807f002a 0x1f3c03c8087101d) (w 0x1c403f80d3002a 0x1c2043c3e500fe 0x1f7a038c0970132 0x14b42284097937e))))) (q (q (q (q (w 0x25a04cc1830c5e 0x2ab43e6409780d2 0x46c09286f881a7 0x1724007889e8307) (w 0x1a920c2c69f0b7a 0x227c6948b27049a 0x1ba400388b5001e 0x8dc124869f030a)) (q (w 0xdc004807e830b 0x2792004c185002a 0x1c2403fc2371ba2 0x1f3c2de80091162) (w 0x1b720c2c69f007a 0x37440c2834519ae 0x16f445987090abe 0x22c43748007116a))) (q (q (w 0xf43e782370012 0xccc35641858d3e 0x1a7c01e86e9030f 0x1a920c6c237030a) (w 0x1c2430585810d06 0x22c434f803d0f9e 0x614374818d0012 0x1f3c00c8708830b)) (q (w 0x24458869f007a 0x299444f418d831a 0x22d40c281eb031a 0x1a7c01e87cf000e) (w 0x1ba401386ac830b 0x6360c280150b96 0x85401d803f1aa5 0xd144b186d9051e)))) (q (q (q (w 0x542e586e9000e 0x6344f2818d030a 0x8a43c9403b83d6 0x1a1c73e841b04be) (w 0xe3c0f2811d092e 0x172c374882f004e 0x6361a28a38823b 0x22c437486810db2)) (q (w 0x3e6c3e741e58012 0x24458869f007a 0x1c145b28a4a83f7 0x27bc1508e690e76) (w 0xd4c1a383510fe2 0x227c51581fb032e 0xec08e81e50202 0x1ba4417887b116e))) (q (q (w 0x5400488b10392 0x1a7c01e87cf030a 0xee0d8880e8013 0xf43e78399101d) (w 0x395a080c0150d3e 0x27d46ed85250a16 0x1b8c37386b70d72 0x21ec45b83ad0542)) (q (w 0x11843f8882f0c4a 0x2445d8007116a 0x3c8c4588941113e 0xf43e78101004e) (w 0x3d3436c411d8d3e 0x22ec00388b50c4a 0x22ea08ec11d0012 0x61600388b506c6))))))) (q (q (q (q (q (q (w 0x47400486eb1162 0x22c41118036832f 0x1a7c01e87cf031a 0x22d400488bb0202) (w 0x2d920c6c197000e 0x85c1a0837f01fa 0xd1c1a889ad0e76 0xbac62e837b06a6)) (q (w 0x22d443d88b70d86 0x72444f818d000e 0xf43e780371162 0x3f608081970d3e) (w 0x3f411180090309 0x1f3c00488bb032e 0x1c34f88b5007a 0x69c5f889628013))) (q (q (w 0x275444640fd8dda 0x1aec1ca839d17be 0x1b6454a85ef0d02 0x69c5f8883f1e86) (w 0x21c44f89591eea 0x3eca080c6ed1166 0x40608080fd81fa 0x25e41bf4185807a)) (q (w 0x4e420a837b07fa 0x4e635881cb08f2 0x520c6c2670029 0xa6418d41978412) (w 0xb344e640f781ee 0x520f2c8f10397 0xcc30141fb9daa 0x2282019cc9902d6)))) (q (q (q (w 0x21400a42098032 0x83e5a186d4810b 0x52109c0071029 0x2b120dbc1b7169e) (w 0x3da436c4223820a 0x92e22987c68493 0x19dc4e3824d8dc6 0xa3e217807284cf)) (q (w 0x124015c02b0171 0xa6600388b48173 0x1f42150ce7b0f81 0xa8e4de88110362) (w 0xb1e79d8eff0fa1 0xb9e3ff81bb0fb9 0x14ca17bc0690fe1 0x1cd45ef42f9881a))) (q (q (w 0x69c56742ff8bfa 0xc2e12c880e860b 0x262a186c0191019 0xc3e25b80dd1a16) (w 0x2aac29a8537084d 0x37e218bc1430756 0x291419ec5ef03d2 0x180c6a18785071a)) (q (w 0xc5a1a0ca170726 0x541ca8a0f076a 0xe341a080ab0b82 0xc5e00e87810c06) (w 0xe3405581e90085 0x22c0e68ed88087 0xecc02188430dda 0xe34301801d062e))))) (q (q (q (q (w 0x3e034800e8087 0x2ac3cc863b0029 0x3c3538784862f 0x1e4c1d083ab0f02) (w 0xc5a007c38d0086 0xe5430185c10b52 0x1a9c3c94317871a 0x7821a0c38d0086)) (q (w 0xdc3408685030e 0x21041cf8b270b92 0xd0442186ed00d2 0x1e4c30183b307ca) (w 0x2ac0a1800f0086 0xcf43c2400f871a 0x180c2de8d43148a 0x3c1c68a170726))) (q (q (w 0xc5c5418a44806f 0x1e04034878503d2 0x21020c3c38d0866 0x10c3c98187006e) (w 0x200a007c00f071a 0xe341c1877303de 0x30bc007c00f0f3a 0x10e2e68014806f)) (q (w 0x2bba0a6c4a30299 0x7c09b4187882e 0x4de66281a4803f 0x1b7a0d2c5df1dad) (w 0x35c06a41e18c62 0x32e1c480ca81ab 0x6ca06bc5e11381 0x96c79141b382f6)))) (q (q (q (w 0x2661e0809883d3 0x165212dc01d04ed 0xcc400a42778abe 0x52198c6ad062f) (w 0xb7400a433d8b96 0x80e101801485bb 0x521a0c5c50029 0x170400a43438b9e)) (q (w 0xd762d78014869b 0x521afc5c70029 0x16ec00a43638b6a 0xb86170801486d3) (w 0x5216bc2d70029 0x26c00a42d585aa 0x27604e80148137 0x52048c0910029))) (q (q (w 0x20400a408d811a 0x22604480148103 0x52103c2070029 0x8ac00a42298452) (w 0x8b611680148457 0x52105c20b0029 0xcac00a4095812a 0x9e01380148657)) (q (w 0x5212fc25f0029 0x99400a425d84ba 0x56130801484cb 0x842119c2370465) (w 0x8dc1714211846e 0xb8e11b833884c3 0x175219cc2370bb5 0x8dc199436d846e)))))) (q (q (q (q (q (w 0x8de11b83348667 0x6c454380750159 0x1d41bd43358242 0xbc409a407586fe) (w 0xdbe0cb8582826b 0xe0e34c83170d55 0x50c00780ab0219 0x4361a6836e8157)) (q (w 0xdbe18b833d1d6d 0xde01b83270f25 0x27a193c6ef12d1 0xaac133438592f2) (w 0x17fc192832905e2 0x1012133c6b10dc6 0xd9a1c4c09d0086 0x13c05f438d8ea2))) (q (q (w 0x37e445f404f8186 0x30e52687cc817f 0x1f7a1c7cabb1019 0x1ce440f439180d2) (w 0xe4e495800500d2 0x2b1c54d8069115d 0x352c40f43978c4a 0xe4c1cb852f00d2)) (q (w 0x45c0428376872f 0xdde34f8929046e 0xda1ccc35111a5 0x18fc22e893118a6) (w 0x1a6c5f285ad0ac6 0xd041c1439b87a2 0xe761a186aa8707 0x8b42d043b7862e)))) (q (q (q (w 0x82c51e43c187aa 0x2a92105c35d0ac6 0x12b21e1c3d300a2 0x2a745d843db9996) (w 0xf86155822087bf 0x2c0a1f3c7591091 0xcc21f4c5710c32 0xc7a1f5c6e9067a)) (q (w 0x2a92083c107040e 0xcf2103c6991c26 0xffe6e18dc70666 0x25c4534810f006d) (w 0x100625b8c8c821f 0x2a9202ec05d01e1 0x632028c05100aa 0x10ac3b3405585ba))) (q (q (w 0x101e41688c285bb 0x256a206c0650e91 0xbb2016c02f005a 0x113426a402f869e) (w 0x67c1bd42ed89ae 0x69220bcaf711f2 0x18c458a41a5886a 0x49e29081268833)) (q (w 0x106e1b1822b1d49 0x1de03b82cb1c0d 0x19b2165c5371679 0x986322861304c2) (w 0x3a0c01fc03f0421 0x107e2488fb0883b 0x108624e86150cd9 0x2b245658ed91f61))))) (q (q (q (q (w 0x2460488036884f 0x2e047bb442b810a 0x48403a442f800a 0x3df403d4075800a) (w 0x10e605187f68867 0x58203ac1b100e9 0x192c6c741618656 0x19d433c883b18da)) (q (w 0x1d440a4417882e 0x3f4043443b91b6 0x4bc11289088883 0xb4470b4225877e) (w 0x14430814e85a3 0x15610180548893 0x1572101c1d10631 0x8b400a4319829a))) (q (q (w 0xb5c115826488a3 0x1d440f422b86c6 0xbd435f44598fbe 0x51c393820088cf) (w 0x36520c1cbbf0306 0x266a036c06d1c52 0x130c070843d01f6 0x10cc66740fb898a)) (q (w 0x8060e482eb18ba 0x10ce3ed80751035 0x180a21ec0751021 0x3dc2040c081011a) (w 0x4647bb408d9b1a 0x55408f806f029e 0xd1c100406f829e 0x4660e483d91336)))) (q (q (q (w 0x6c0088017006d 0x22bc14f880c8023 0x6e462843c802f 0x294a00bc005002d) (w 0xdf208fc079123e 0x7245218bf70236 0x2aa100c2eb0b0e 0x23b422c40ab8212)) (q (w 0xdf647284328213 0x10ce021809d0e8d 0x4e65fd81390709 0xe1637f80c71dc5) (w 0x3c1a21ec1650dcd 0x11a678988c70092 0x11de292862f0dcd 0x1de40bf819b1c41))) (q (q (w 0x23a43ad85150a4a 0x11f43dd417f912e 0x18c404f419b915a 0x1b9c1a883470166) (w 0x149c6b989cd0336 0x1f7440e81c911d2 0x1f1a04fc6471abe 0xd441a380b3854e)) (q (w 0x149c6b989cd0dce 0x5fc204809f103a 0x191c0bd86c316d2 0x3c1432f8248813f) (w 0x10141a28c15091a 0x38460b89491336 0x25c4672804314d2 0x1d4a021c09f0022)))))))) (q (q (q (q (q (q (q (w 0x207204fc3c904aa 0x23c4456817f83ce 0x79e0218d5f0fba 0x83c4a4870d121d) (w 0x12dc05d8ce514d2 0x10c37b81e70022 0xcf459140438a7a 0x83e02186e903cf)) (q (w 0x3846af88690fb5 0x26243ea424992e2 0x203212ac519000e 0xa9e45286251736) (w 0x72428c8007136e 0x260a12acd5f04aa 0x181c17d827304f2 0x1594202845b0072))) (q (q (w 0x356c15d834307a6 0x29a4028824904aa 0x1a6400381e3021e 0x10e0088043041e) (w 0x159406a420f84ae 0x34646ad82bb1f62 0x12b403381150802 0xe740524067896e)) (q (w 0x332c0338383062e 0x12dc0f18c2f12e2 0x10c10780070d32 0x2072021c0110a7a) (w 0x10c47a80d593be 0x83e1ae8580822b 0x277c40d89b71019 0x78c28c853d0546)))) (q (q (q (w 0x1b4c0088971020a 0xd0c51f425586aa 0x143412a42738d32 0x15aa12ac53d04e6) (w 0x22bc4798a37040a 0x78c28c827304aa 0x45402180110a7a 0x384433881e84ab)) (q (w 0x814592427992e2 0x9540bb833d04f2 0x2252021c043022a 0x203208ac543030e) (w 0x25c407089df1e32 0x337c40941778086 0xaec1ca89df102a 0x3540bb8007185e))) (q (q (w 0x4143ea40d58086 0x2d5c3e041778fee 0x143406a897113be 0x1db45e289cc81ab) (w 0x11cc2a441878a2a 0xce47a1859c840b 0x2cc5cd42558dee 0x9543238279939a)) (q (w 0xd441a288e10a7a 0x79212acd73068e 0x238434d8255022a 0x13ac29c846307ae) (w 0xd1c10281870822 0x724474853d1ae6 0x35447a851911c2 0x19a440e8043115a))))) (q (q (q (q (w 0x9e208ac8e10a32 0x8140c384110396 0x149c6b98351068e 0x22b40e488e901aa) (w 0x10c470811517a6 0x2da44444115903a 0x207429381c908ee 0x45406a889711d2)) (q (w 0x61e0758f44822b 0x61c4b883db081d 0x61e0bd84b70286 0x2ec46b827d0985) (w 0x3ac0c388e11e8a 0x2ee02184b7022a 0x2ec3ee8d5f04ad 0x4564dd88148177))) (q (q (w 0x25c40708f1902ee 0x1c02188a5000e 0x3d1c0bb41878176 0x1fda0bbc00702f6) (w 0xe54467817709ee 0x237c61789710576 0x2ec0218187000e 0x2c8c2de80a482ef)) (q (w 0x12dc0f18c2f1996 0x5dc0088ab10dd2 0x1c06a853d11c6 0x34a402140a58176) (w 0xfc2bf4043814a 0xfe64086891a86 0x370a052c27d185d 0x332c03340bb8b7a)))) (q (q (q (w 0x1a6400384b712e2 0x2c942f18b2280cf 0x16f4305803e81ab 0x64409d403f8dd2) (w 0x2944608971084e 0x1ba44f7826f007e 0x28c461403f8022 0x1ba401f81e68147)) (q (w 0x25a201fc0070146 0x1bac4d840a58666 0x2302052cd5f014a 0x3c74464417784b6) (w 0xd047a782a3118a 0x17410341878d32 0x96c0bb88c90c4a 0x12dc4b88717030e))) (q (q (w 0x357c00380a30d32 0x144c3b6803f014a 0xfe0bd80430d86 0x176377887d0535) (w 0x27740088bff03c5 0xfe021803f014b 0x10820c3c70d03bd 0x1af413f864505be)) (q (w 0xc2463f845f04c2 0xa047d88611093a 0x444c286eb000e 0x79e01f806683cb) (w 0x23242de8dc301a9 0x230440881ab14a2 0x1fcc00388c319be 0x230a06ac3951426)))))) (q (q (q (q (q (w 0xe0c4608007040e 0xc5c355833d1192 0x332c41280d50d32 0x7a206ac4b7185e) (w 0x2614617801d1f26 0x7a678f86eb1652 0x3e342ae41e583ca 0x1bbc02e8fb1093a)) (q (w 0x3e4c467405d8502 0x30bc66485370a6a 0x17469488df03c6 0x1c0f289dd110a) (w 0x325202ec01101aa 0x3e401b85510856 0x78c4b88ccb0d52 0x4418b8699096e))) (q (q (w 0x79c06a805d03cb 0x109a01fc043007e 0x25c409d86ed0322 0x1f7423f881c80bb) (w 0x7b478e40d591ea 0x17428988f10eda 0x232c0bd88e90d86 0xfc06a8043007e)) (q (w 0xb2c7d840439abe 0x35637682951172 0x5ee3ff8c31132d 0xd4c0f3c8f71039) (w 0xfe01f80430ffe 0x10e29a85370325 0x96a0c9c3b90a65 0x78a102cf4f0682)))) (q (q (q (w 0x35ac15641e38022 0x49421742078552 0x4413f42559252 0x98600883ac84af) (w 0x3ad213cc0111101 0x44774427d8022 0xa0600884e284ff 0x88a14ac0110539)) (q (w 0x444a442238022 0x46008830e8537 0xa7640e8d1f0fb9 0x2a06ac04301a9) (w 0x2e17580e701de 0x39e0bd8d5f0539 0x3be097812b0dfd 0x27d2095c3410d49))) (q (q (w 0x92429d412f807e 0x61c3ea412f825e 0x4bc07380070fb6 0x1f5464987c0825f) (w 0x22ac00382a682f7 0x2032097c12f01ce 0x92645582cd139a 0x1a641a08f4f0141)) (q (w 0x1a6470980f08143 0x230c078c625096e 0x28412d88c1053b 0x1a6410240a1800e) (w 0x1f4405088c8840b 0x28609780e7040a 0x284102c1f513b9 0x286073803f025e))))) (q (q (q (q (w 0xa02153c98d1191 0xa9c2628d0b0086 0x284073812f096e 0x23247c888c08503) (w 0x3d3c10242a780f2 0xfc140836d054e 0x1c050812f0d32 0x10c0f1428181ce)) (q (w 0x14a153c7d103c7 0x1f4415387d304b6 0x4bc01f82810fb6 0x2a1c406405381ce) (w 0x14c45587cd059a 0x4543fb40538142 0x14ea08ac0070143 0x12dc6ac8115030e))) (q (q (w 0xa7208ac0e700a6 0xe0c46088c9000e 0x7940738053022a 0x28208ac05301ce) (w 0x34a425b80071ab2 0x79669488c2825f 0x1f212dc007025e 0x45412d81e903ea)) (q (w 0x14e01f80e700a6 0x94208acd2911bd 0x101440a81e988d6 0x43c534829b0112) (w 0xd0c00384b70e56 0x1f540e4899d0fee 0xfc0738053000e 0xaec5cd881284a3)))) (q (q (q (w 0x14c073862501e2 0xaec0bb425184a2 0x1c12888c301e2 0x14c13980e700a6) (w 0x3c6029801d01ce 0x22420281e91035 0xd4c3fe810f07a6 0x39c1a18c311336)) (q (w 0x232401f80530392 0x14c00e80f10fb6 0x34a460587d481e3 0x1f2087c115059a) (w 0x230c4678c791992 0x43c08a80071a52 0x1a6400383331c16 0x3c6073805301e2))) (q (q (w 0x3c2087c699076d 0x372208ac0530026 0x43c0f982eb1ae2 0x34a400388cf000e) (w 0x14c0788115021e 0x8d40c6405381ce 0x15cc40f40f184be 0xffc029410f83ea)) (q (w 0xfc087411581ce 0x174033410f822a 0xfc08a820480cf 0x39a01fc10f01ce) (w 0x45433540a5814a 0x19c052410f807e 0x14c01f810f0fa2 0xcf4355403f81ce))))))) (q (q (q (q (q (q (w 0x238a033c699062e 0x4bc03340a594aa 0x109c1388d30821f 0x79425b86990dde) (w 0xfc0878067000e 0xaf401fc0e700a6 0x19e10c8a7e80a7 0x1b2a073c563041d)) (q (w 0x43e358892d1346 0x2792055c0f90155 0x365c13240f98056 0x6643f74115880a) (w 0x8c2097c7fd0fee 0x1eba061c1990186 0x1ee43da87b30332 0x6643e641778f62))) (q (q (w 0x2a64461418d8fb6 0x205423d8a2c83cb 0x206a0f4c00711be 0x3ac0f4819911de) (w 0x8162ac88c283eb 0x4ba107c8c91142 0x1c01f83cd1842 0xf3445f423580a6)) (q (w 0x8d426d88f284a3 0x94402980070a42 0x6640504235807e 0x6640f4844e84b7) (w 0x7a6029803f0012 0x240f481f50fb5 0x3ffa0f4c053007e 0x4bc0f481bd0472)))) (q (q (q (w 0x14c003803f0012 0x229406188aa83d3 0x1c01f800903d2 0xfc004820f00a6) (w 0x8d4061c053000e 0x6f40c68ffe83d3 0xfc128812f03d2 0x30e0618053000e)) (q (w 0x228445880070409 0x14c01f80c31192 0x14c003825a8187 0x26ec40d803f007a) (w 0xf40298007025e 0xf40978315007e 0x31a40298007007e 0x30e01f80c3007a))) (q (q (w 0x233a0b4ce7302d1 0xcc20c6c7d50026 0x45c0b441e98686 0x14844958929141a) (w 0xfc3f8809d062e 0x1fdc69480530f7e 0x30c71f8053000e 0x33a43fe803f0fe2)) (q (w 0x1f3a061c03f01b6 0x2d1c40a4169807a 0x29c66641f5800e 0xc5c79140a7807e) (w 0xfdc102c0070faa 0x1b52102c2050776 0xa947d884f907f2 0x15742ab81c108d6))))) (q (q (q (q (w 0x3c8c327833302ba 0x14c4ee82050dd6 0x81601f81690a7a 0x14c1028d4b03e9) (w 0x2032053c0a70186 0x206a053c0a7168e 0x29e05381f5968e 0x1bac102c34302b5)) (q (w 0x4b418c420f80a6 0x56c19985c302ba 0x83c3758f230c9e 0x14c061853d13ba) (w 0x352c0c6420f814e 0xf9400380c5036e 0x29c02983610186 0x1fc2053c1f5041e))) (q (q (w 0x63600387f71532 0x1efc0c682050fdd 0x3c8c37587fd12a2 0x1fda0c6c53d13ba) (w 0xfc0c680071a52 0x30e05380c300a6 0x30c003822f0fed 0x22fa053c053014e)) (q (w 0x20c7d840098012 0x281440a40838e4a 0x11ec65488148187 0x3564342839d114a) (w 0x230c5cb87d5062e 0xb5400a418d800e 0x8c20dbc34104fa 0x123c7d841f58252)))) (q (q (q (w 0x240fa8b48841f 0x240c68053007e 0x7d602980a7007e 0x73c31282d102ed) (w 0xc5c082842b02d6 0x63400387cd14d2 0x36c02980a70012 0x1aaa0b5c03f03ea)) (q (w 0x3e0418b8d590d0a 0x6340cc816b0686 0x36c02980a70012 0x7a20b5c03f03ea) (w 0x72c40a41778dea 0xfc06d8053000e 0x23220b5c16b1a52 0x14c004816b09de))) (q (q (w 0x644284416b807e 0x2040db418d8116 0x3c2c26184ab0afa 0x1a1449b81c10aba) (w 0x4ac0c882290d02 0x8140c687a504fa 0x193c38b8a690dd6 0x20408283328103)) (q (w 0x5ac03e8f230c9e 0xda040c0a700a6 0x20204ac0950112 0x2e5c458412b9586) (w 0x36a095c03f0256 0x4ac01f81690a42 0x2ba44ef821282d7 0x36c040805302d6)))))) (q (q (q (q (q (w 0x28a40b3416b807e 0x206c2918a690856 0x29c3ed8105062e 0x14c00388df15c6) (w 0x4ac06d816902d6 0x1c46f8d29007e 0x5da0c6c05302d6 0x63400988d51aba)) (q (w 0x4ac0b587db06aa 0x4ae04086c300a6 0x1c01f8d4b1169 0x5ae5cb808100a6) (w 0x1f520bbc3170445 0x5dc0c6c0071a96 0x204053805302d6 0x2b440741918256))) (q (q (w 0x16042388210836f 0x17747c981c10d46 0x706262868f0ac2 0x6540e08d29119d) (w 0x4140e889b50446 0x1c66486c3031a 0x14c040819102d6 0x21b2053c0a70256)) (q (w 0x20604080a7007e 0xfc02989350011 0x1a9434287e4814f 0xcf405388b10dde) (w 0x14c00483550102 0x13ec03f412b807e 0xfc02980810666 0x50c095800906aa)))) (q (q (q (w 0xfc02980a71162 0x85400a407f972e 0xdc13782d70452 0x3394534827f012a) (w 0xfc51940a78032 0x3c8c4a788a08257 0x3ec20b5c9dd0dd2 0x34f4450418d8942)) (q (w 0x3f1a0c8c0190b7a 0x64445188c10dde 0x7062f4838c832b 0xfc03f813302d1) (w 0x72e0038ff88267 0x72a0e7cfc11251 0x1fc0b480530266 0x1ba46b24133807e))) (q (q (w 0x4144718345098a 0x205405089df1ae6 0x20402980070faa 0x643e940a180fe) (w 0x29c3df41cb8f9a 0x1f343528ce90d02 0x20419e83eb0dd2 0x5a4307807f00a6)) (q (w 0x4ac47e807f007e 0xccc35640a78266 0x1f343ef85c90dd2 0x4ae029808100fe) (w 0xfc03f89cb02d1 0x292050c0a1014e 0x1b0c6948053000e 0x5a41b78f80814b))))) (q (q (q (q (w 0xfc03f80db0102 0x1bbc7f5407f80a6 0x2044ee8087014f 0x29401f80db00a6) (w 0x233a099c0a100fe 0x37fc02980071aba 0x1a142f78345032a 0x57426289271ad2)) (q (w 0x5ac09580a71f66 0x36c04086ef13ba 0xfe03f8053007e 0x28401f80a500fd) (w 0x594103403f8266 0x1e24181405385d6 0x1c147348f9a80ff 0x72407680e51456))) (q (q (w 0x2861428f348103 0x14943ab8431008d 0x28844db8f1d13da 0x7244f1847b13ea) (w 0x224c0f7881a808f 0x11e1f28179008e 0x1fb40f7826b1035 0x11e02383e502f2)) (q (w 0x3b40728a6f0e75 0x1bc1cc8347057e 0x2044037c37b06fe 0x11c464887f118a) (w 0x7bc3e040478546 0x4ae3eb8005014b 0x27a023c0470fa2 0x283c3a684470096)))) (q (q (q (w 0x54c0708a89072a 0x1a403c800514a6 0x238a025c03f113a 0xbdc400409f911a) (w 0x5761ec82548267 0xe541f881491251 0x3e0c11d4149985e 0x38428c851f0646)) (q (w 0x11ac17589710aaa 0x5740d380470292 0x576037880e8293 0xee0a4803b10f6) (w 0x283c08b83b51549 0x30bc070839502a2 0x52634d807912e2 0x46e494811b08d1))) (q (q (w 0x6c421c8149101d 0xec166811f0376 0xec0ac804708da 0x1cea01dce9108da) (w 0x30c43128c070892 0x47c0508412823f 0x1cc4c4411f8c4a 0x90c745846f08ea)) (q (w 0x47e29e811f00e7 0x30c4559828b060d 0x47a050c6250142 0x1fb4023815d00de) (w 0x1adc0c9406f8076 0x1dbc31286e307ee 0x189460386e70e7e 0x203c050853d00e6))))))))) (q (q (q (q (q (q (q (q (w 0x6c401d87ed008e 0xe5a01dc46d00de 0xfc01d806f87ca 0x1ce0a381c08077) (w 0x2c5201dc03b06f9 0x381413a8883156a 0x156a017c02f0776 0x10f446e86b708ea)) (q (w 0x291c74580531d0e 0x32427a816e80a7 0x266c1bd819d02fa 0xd1c19f8b8d0e5e) (w 0x1240298221044e 0xbac19183250732 0x14023853d00a7 0x28601d87db0fae))) (q (q (w 0x113c3ef80050e71 0x28601d80a10193 0xec3ed81870f9d 0x105c3e0411f8142) (w 0x2843ed839106aa 0x28601d811f007e 0x6bc4c380fb0765 0x1f7c08b84c31a16)) (q (w 0x141758739064a 0xf943ea869b096e 0x11e01d87cf008e 0x1f6a08fc03b0f81) (w 0xec01f804700de 0xea410d8740808f 0x47c4c4824f0732 0x18946848c0708ea)))) (q (q (q (w 0x2843eb87db000a 0x204201dc03b008e 0x11e01f8d1f00b2 0x1be01d813b08b1) (w 0x1fa050c441117d 0xbac0378929068a 0x11e01d80470142 0x42a037c1ef1029)) (q (w 0x11b4023410b90f6 0x47e0348454808f 0x2bd2023c03f008e 0x9045078217076a) (w 0x98c72681eb072a 0x8020a3c0790c16 0x373a0a8c141000a 0x3b40a2833b050a))) (q (q (w 0x35746fa821d05de 0x29640f98d790f6e 0x140a8804b1182 0x51c023814100f2) (w 0x3cc3cb80470076 0x12c0a480a08097 0xdc4023803b0f2e 0x12c03480b68097)) (q (w 0x1439c803f008e 0x22a44d18862808f 0xd3c5c686b30a62 0x28624e841e8097) (w 0x163c24382f90dcd 0xb41f883ed0772 0x318c3b5876f02e6 0xd1c73481190e76))))) (q (q (q (q (w 0x26b40028b810512 0x317468f895b1336 0x2de77e846d05d6 0x2da08ccd8d1815) (w 0x2de023803b0c8e 0xd9a040c1190101 0x1c140b983bf04ee 0x20208cc73b0e9e)) (q (w 0x2060708d5708da 0xc940248f0700fd 0x39407682eb18ba 0x46608c873e828f) (w 0xd1c08c8d8d06fd 0x2dc23681468233 0x1743f54151808e 0x54443f887b1136))) (q (q (w 0xec05b80eb0102 0x30c44074081808e 0x2045208355015a 0xbac62e807a8103) (w 0x242c317817080f7 0x3624290812718b6 0x2de70283bb07c6 0xfc54b802f031d)) (q (w 0x46608c837a81d7 0x2f6433e807315ed 0xa341c082830602 0x3b46c4811906a2) (w 0xb72039c3bb07c6 0x242c1f683ef0a5a 0x1cc0e281450296 0x191c70280eb016e)))) (q (q (q (w 0x20466e83bb07c6 0x1d72023c0470076 0x40145be8c27090a 0x7ac13187de80e7) (w 0xb84150837e8103 0x7ac110825f148e 0xcdc0248347042e 0x1a7c4cd89ad12b6)) (q (w 0xec3ea83630fae 0x1ca05bc03f008e 0x11c09540738386 0x2043e940eb8fa2) (w 0xec0fb83071106 0x1f5405b8351008e 0x11c48c4081808e 0xde2040c08101c2))) (q (q (w 0x32205bc35103b2 0x97a040c081008e 0x3e1c36d86590cc2 0x157c0f5867f0d5e) (w 0x7741c2895b068a 0x36a400180c7019e 0x1cdc39d87190e52 0x24a41758c5d0076)) (q (w 0x85c024869f066e 0x143eb81ef135a 0xe023803f0102 0xc1a380f90245) (w 0x11c024892919d2 0x3de44c380fa8007 0x1f42063c4b701aa 0xec1f280c70006)))))) (q (q (q (q (q (w 0x11c3e78929022e 0x2792001c0470fbe 0x24a40478a410172 0x15045fd408f86aa) (w 0x20642818a0b12ce 0x12c01840b98d62 0x1f5c00287c1168e 0x31b41aa892d086a)) (q (w 0x31b421a80b90d62 0x10643588355125a 0x2043eb80050006 0x43a001c0b7008e) (w 0x106401780b90312 0x26413a8e05125a 0x1f5c00283550776 0x20400180470722))) (q (q (w 0x26f41b24031807e 0xc02383910062 0x604087404b807e 0xd5404c8e05005e) (w 0xe4401883650096 0x1401f80810006 0x3932001c0470fae 0x16a4131860b083a)) (q (w 0x25c2017c6ed0ac6 0x1bb401787d31ec2 0x3ac00180470076 0xa017c0470fbe) (w 0x11c3ea802f14aa 0x11c3e780031a52 0x11c52a8390805f 0xe01f8003005e)))) (q (q (q (w 0xbe47180a30fed 0xc02018c2e51359 0xb6c4d6403b8ad2 0xc2025c123008f) (w 0xc602580ed01ca 0x23747458c0b051d 0x18b471a8a870ca2 0xc601882bf1d2e)) (q (w 0x12e452801d013d 0x2034207811713cd 0x7240f7806f101e 0x18c04d80de80df) (w 0x30c46d7814d1826 0x22ac45d88c906d2 0x1ecc376813680c7 0xb843d787bd0f62))) (q (q (w 0x5144ad81eb04be 0x14641bf81a7038a 0xd1c023843d148e 0x24a419b807f042e) (w 0xc34f82eb135a 0xbc0318363007e 0xc4001899d00de 0x18e00e88aa8063)) (q (w 0x229c45b8cff0dc1 0xc42f285e111b6 0x146470f40318006 0x1be4d684e9042e) (w 0xfc08f80050061 0xc46188f828063 0x129c1a881b680ff 0xfc03f809f0062))))) (q (q (q (q (w 0x20622a88be8063 0x46a018c07f0062 0x236c618895b03e2 0x3104406407f800a) (w 0xbac2c3811a8133 0xc4453809b800a 0x16b40a040a38006 0x1fc1e8806f0136)) (q (w 0x83a018c0a30062 0x129c079406f8936 0x20401f8031013e 0xd1c03d40318062) (w 0x11b449480b706f6 0xc40e483d9000a 0x1fe19688b680f7 0x105435b8b610dc9))) (q (q (w 0x18bc2c58489086e 0x1cca04dc9ad05d6 0x1b8c14b86e70ce6 0x7141ec409f88da) (w 0x27c31283f50136 0xb46be80290a26 0x3884382876b0eda 0x2e0402481231cd2)) (q (w 0x51c4ad899b18ba 0x133423682eb016e 0xc018807b133a 0x14cc3aa877c8053) (w 0x1adc2c8844d0b26 0x1b8c3738a870ce6 0xe8a016c6311b1a 0x2e5c05b809f0202)))) (q (q (q (w 0x26e01f889d007e 0xfc04d80690059 0xc018807b0052 0xb607e88ba8053) (w 0x21dc43f801d10f5 0x1ec014803f0a2e 0x7404040298006 0x1ec00188cd115e)) (q (w 0xc656180298052 0x11fc406801d101d 0x1ee5cb80290006 0xa403d847f1021) (w 0x743e640298062 0x7ba001c0030052 0x1f443eb8031800a 0x1f3c3e080290006))) (q (q (w 0x22fa001c1cf0052 0x7a014c0db030a 0x101203dc20b0086 0x182040c9930916) (w 0xdc1ea83c1056a 0x45c04984cf01ea 0x1a7c4d68929042e 0x24e001809d007e)) (q (w 0xd5445b80050e91 0x26e00188bb0052 0x12dc38380ab0989 0x2c4ca409f8006) (w 0xc0a18005168e 0x26a005c04905d6 0x2c017409b813e 0x28e0018143011e))))))) (q (q (q (q (q (q (w 0x2c482409b8136 0x20604080928157 0x1fc404e836903a2 0x22fc043800b113e) (w 0xc06d86471cba 0x24e04d88b51166 0x24e049809f0145 0x7441f2809d0101)) (q (w 0x14c44f40818006 0x1400587f10102 0x191c45a835d116e 0x24a029c0930136) (w 0x14c04d864700f6 0x36a029c0a30006 0x14e02980030156 0xc07081050795))) (q (q (w 0xfc1c9805280f7 0xc0401583028103 0x28ca015c0030286 0xaac37385190bce) (w 0x11b40158347008e 0x33a405b83230092 0x16240408929022e 0xac192404785d6)) (q (w 0xd5417581b3044a 0x14a407185108103 0xdec2ef84350a5a 0x146fc892d11fa) (w 0x1a43078a7106aa 0x15042ba4093807e 0x24b447e843509da 0x14040837b1bf2)))) (q (q (q (w 0x32a040c355116e 0x2c542fe803b08a6 0x22cc6fc899b11fa 0xbac040889f0026) (w 0xd5435888b70006 0xee0498047116a 0x3a040c093101d 0x88c4da8a6906ee)) (q (w 0x3bc01080311162 0xac1a3873b0102 0x2dc49480490266 0x22dc00180050016) (w 0x22d41758c5d0076 0x3e01f80470126 0x860018143011d 0x2c0018d5f0fc1))) (q (q (w 0x1334236800503de 0x31c3fe403b801e 0x24a408b80031abe 0x1ec2624047803a) (w 0x1240158a13008e 0xbac0058929030e 0x133402984b70006 0x3722007c03b001e)) (q (w 0x3c0018d290016 0x203a005c09f099a 0xae005803f031e 0x4cc01882231139) (w 0xc4758b47117e 0xbac01f800b00fe 0x3c34f82370056 0xf9a001c021007e))))) (q (q (q (q (w 0xc161400b843e 0x864cf88f0801f 0x1a4014807f0215 0xa6001800f0e3e) (w 0xae001836b0db5 0xc015836b03b5 0x1fc4717880e8063 0xe1c49284cb0062)) (q (w 0x58401488bb059a 0x3c38f861900d2 0x15341c340298006 0xc30c81970656) (w 0xc37483e88063 0x3e7c3ff403b835a 0x23c437b847b0886 0x148429e8013115a))) (q (q (w 0x3fe201dc0030076 0xec01fc0071396 0x6b2018c03d0062 0x186401880db0f16) (w 0x3c0148003007a 0x119a014c0030e3e 0x4347c982570006 0x158c25e85430836)) (q (w 0x422018c0030d36 0xb14799403b8052 0xca4315833b009a 0xde47ce8e411702) (w 0xb3403681291b66 0x16b43628294807b 0x11e0018563074a 0xd7c1e980890805)))) (q (q (q (w 0x12600183a50372 0x1cc671808d06fd 0x1a2401587bf058e 0xc46a187d10faa) (w 0x65c06a860b069a 0x1243e687d7000a 0x14e00180690f9e 0x18946d9811703bd)) (q (w 0xb1c802877080db 0x24545b484430f7e 0x1434f87d10dee 0x1ce00187db0fae) (w 0x1b406e869b0fa9 0x1cc4b884d10086 0x1f6c03487cf096e 0x1f3402980738006))) (q (q (w 0xec03487cf0092 0x3a43f740538052 0x824344802b00f7 0x354305834d1a86) (w 0x229c01d8053032e 0x1ea040c0030092 0x1a7c45086f70886 0x1ee0018049114e)) (q (w 0x4434d806d1149 0x1ec4b880ff0086 0x20400180491156 0x1f8203dc0530076) (w 0x11b40ff807504b2 0x1ec040c003000a 0x1d4407407b80a6 0x1ec029806900fe)))))) (q (q (q (q (q (w 0xe6c0bd40538076 0x343c3ed87d101fe 0x159c3e681cb003a 0x82203dc0030052) (w 0x1fe06a80190132 0x38404181c70f45 0x343c6ad83a50372 0x384433408d8006)) (q (w 0x23604c8d0f011a 0x20c3d9866719ed 0xe940dc80e101b2 0xc00e8d0f1ab6) (w 0x12c34d80108107 0x25c403680ff0086 0x23404188ab1142 0x14c01d807b00fe))) (q (q (w 0xa409540118006 0x1f4406a807280f7 0x4401d802900f6 0x1f3a008c0110102) (w 0xec034801105e6 0x267c01640738052 0xb8c23087f10376 0x1cc458869f00a6)) (q (w 0xec03480110f9e 0x7ea008c0030052 0x207a016c003004e 0x1a64016821f144e) (w 0xa43ef800711c6 0x100a029c01111ea 0x6e41e985c30786 0x1ce0018699074a)))) (q (q (q (w 0x1f7403dc6990059 0x1ffa03fc0110052 0x1a2401586db098e 0x23c4305834d1a86) (w 0x5fc03d8003032e 0x1ec456805300fe 0x52015c0110092 0xc0cb857716ba)) (q (w 0x36ac67381bb19d6 0x226402187ff1b5a 0x342c12c8c2f01fe 0x1ec01588cb12e2) (w 0xc029801100fe 0x1f6c4e782a6802b 0x4401487dd0176 0x2d2a015c01500a6))) (q (q (w 0x834456802b0392 0x10e00180150022 0x96406a82e70041 0x4401480431196) (w 0x86001801500a6 0x10e05d80730491 0x72402180790b2d 0x78c163816c8087)) (q (w 0x841e380bb0086 0x14c25b80290056 0xaf400ac003002a 0x9c76240118022) (w 0x1f32010c0030682 0x1f6c0cc80d31ade 0xd0479180db0042 0x1c3ea8197004e))))) (q (q (q (q (w 0x272c06d402b8006 0xac00387d5014e 0x10e29089888057 0x1e92029c0070faa) (w 0xc3c58f230622 0xac02987da80ff 0x1fc06d80290012 0xae00a803b0022)) (q (w 0x65c1d28ed30739 0x14e0018341004e 0x2802041ce3f1141 0x26dc46f408d8776) (w 0x148409781bd011a 0x2340f288c8811b 0x8423080530106 0x240158007004e))) (q (q (w 0xec008807f002a 0xabc04140218006 0x643748443058e 0x1ed2029c00300fe) (w 0x1c9403781290e02 0x22941d285c3052a 0x20e00180070992 0x1bc10f86090f65)) (q (w 0xe942e182950e4a 0x20c46488a11186 0x1be001807f000e 0x101c0038e490185) (w 0xa4010805300de 0x54004802b000e 0x2601d801100fe 0xc16187d70149)))) (q (q (q (w 0x5843e74011800a 0x2d1406040158006 0x1f5c3ea82590f7e 0x540048031001e) (w 0xd6c03240218006 0x843ed82590f7e 0x5400780050022 0x2200ac0030012)) (q (w 0xa600a802194e2 0x21412e805b02cd 0xdcc1d88291006e 0x88c07b83a705ea) (w 0xcac18f854d0636 0x65c00486c30c32 0xa406d8abd0006 0xa5200ac015099a))) (q (q (w 0xe941af8423029a 0x3c0d040298006 0x7542aa402b800a 0x1dc45d87b10922) (w 0xee47e85191a96 0x103408181d11089 0x3ec447e85190076 0x22c444f8545161a)) (q (w 0x24361800f116e 0x4c30c8015000a 0xbf2009c0030056 0x864191823f05d2) (w 0xd141a580b30f8e 0x17841238749050e 0xc3588005162a 0x3ec422286470057)))))))) (q (q (q (q (q (q (w 0x2430c8b0d0a8a 0x17e4329403b8006 0xdfc1bc83050696 0x1464294862d059a) (w 0x1bc447e8b150056 0x111400286c30076 0x186458685451f62 0xc004802118d2)) (q (w 0x1d22009c0150026 0x9643df884906b6 0x1432388fd0a32 0xc3e780090fae) (w 0xd6c12c87be8043 0x1f3c01087db0ff6 0xaa010c0030012 0x1d24296835b201a))) (q (q (w 0x24323824711fa 0xc01087d7000a 0x257c29f87cc8077 0x18b402387fb06fe) (w 0x244447e8b150faa 0x8401d87db059a 0x1436180130fae 0x4e00a80090d62)) (q (w 0x302c0e482870271 0x228200ac6b1000a 0x8600480191432 0x8445d80491155) (w 0xee6a580088043 0x12445380591141 0x227c1af8174808f 0x65c2b3803b008e)))) (q (q (q (w 0x22010c0030042 0x2064009846d002a 0x4a00ac0090d62 0x16200ac0150036) (w 0x54009803111b6 0xec47280588077 0x232201dc0150026 0x5401d88c30062)) (q (w 0x22dc02c88b08063 0x5600980150062 0x240bc8d4b00b1 0x8400d864707ca) (w 0x204200ac013002a 0x540048da514e2 0x1fbc58c81a2802b 0x1b0c00c889f04b2))) (q (q (w 0x22ea010c0030012 0x86010803180c6 0x1423683350615 0x9ec2ba403b8006) (w 0xed42c082750bde 0x1fc44d384e10d06 0x146405a81170076 0x11b419a88fd050e)) (q (w 0x14f40cb80050d62 0xc1a680090042 0xba4205831c8077 0xd2c3e382ab0646) (w 0x65c01d8749068a 0xa1c002846d066a 0x23f435886e308a6 0x2406280030012))))) (q (q (q (q (w 0x9640ff87fc8077 0x1401d88bb11ca 0x4c00a80030042 0xca42c788a48043) (w 0x1ac43718e1d084a 0x229c00b403b8252 0x243618019002f 0x11c01488aa808f)) (q (w 0xbc41de83e0808f 0x109414383290bc2 0x1ac449186e3064a 0x2402380498252) (w 0x8600a80130042 0xc7407380d9162d 0x19fc13d82e90bde 0x1e0c1c584b50a66))) (q (q (w 0xd2c1fe862b04da 0x352c5c08e8b068a 0x23f437187630bae 0x159c358846d00ca) (w 0x240cb80050d86 0x2292023c53d0006 0x1240c5803b06ba 0x2432380290252)) (q (w 0x4c00a8021008e 0x241ad81e6802b 0x5445e82590ffe 0x5600a81ad0006) (w 0x2dec5fd81b50789 0x8645388a50eca 0x2c545fd857b0f8d 0x54c0c1821f0432)))) (q (q (q (w 0x24f4010807914a6 0x86001800517ee 0x2dec5fd824d11f9 0x162449e80298d62) (w 0x242b380190042 0x343c2c480208077 0xd6c3fe80d90052 0xec45d837b06b2)) (q (w 0x8600180090ace 0xbc436681a50d95 0xae41ba83230cee 0x87c5328e070506) (w 0x9643fb403b80f2 0x1b0c00b803b116a 0x1f1a01dc0030376 0xa1c1a5837500ce))) (q (q (w 0x11b420686e30af6 0x162400b80790d62 0x1b0c2b380190076 0x1ff200bc009000a) (w 0x6ec00b88bb04b2 0x227a00bc0030042 0x8600187ef04b2 0xee3f080030615)) (q (w 0x5c1668163151a 0x5e00980150012 0x367c6c382ed1ca9 0x143aa86ff0966) (w 0x6445340478252 0x1e4023873b16de 0x2fec0118f17127a 0x24094815314be)))))) (q (q (q (q (q (w 0x8c0d8830c8047 0xdf45b7803c8047 0x8e0a180050046 0x3872023ce490875) (w 0xdf401180470b52 0x2de401e40238286 0x4c00280170046 0x60c0aa4013802a)) (q (w 0x1e4002821f0652 0x27a200ac0030392 0x134c4e940178bf2 0x16f426987d10006) (w 0xc009800910be 0x1f5448887da8047 0x2435880230586 0x5a40018013000e))) (q (q (w 0x962011c0130d3e 0x30943fb40498006 0x14e35880150092 0x230c10f8a271021) (w 0x1c2b387e300a6 0x24009807b00e6 0x3c2029c01303c6 0xeac4038ba90cc2)) (q (w 0x914769858101b2 0xb422b86ad0d06 0x1b0c0cb80270682 0xc00980070012) (w 0x1a9434283c6805b 0x1fc400a88b10dde 0x642de889f018a 0x1c45a80090ace)))) (q (q (q (w 0x130a00ac0030026 0x170c14a86c50d1e 0x4c00486c3074a 0x5445d89fb0006) (w 0x14c45a802d043e 0x5600980070046 0x26fa00cc003078d 0x29c406d86ef07d2)) (q (w 0x62011c003099a 0x11c00981910d0a 0xb40118a71000e 0x14e00a80090026) (w 0x2fec22982c10165 0x6ec371838111fa 0x14c06887f7162e 0x1c00a86c30046))) (q (q (w 0x191c00486b1005a 0x244443540238026 0x8c00486b1002a 0x4c00380091046) (w 0x70c3fb4009802a 0x5653883908027 0x362011c0030639 0xc07f402d8006)) (q (w 0x166001831080a7 0xc4a02dc0030225 0xc0fe40638006 0x19e00182f480cb) (w 0x2582037c003070d 0xc4b240738006 0x1e6001826080ef 0x10b203dc00307b9))))) (q (q (q (w 0xc221407f8006 0x23600184c08107 0x1a42047c00309bd 0xc2a640938006) (w 0x26e00182688133 0x118204fc0030a9d 0xc30c40a38006 0x29e001832e814b)) (q (w 0x17a055c00310c9 0xc013405f8006 0x2ce001832a804f 0xfa205bc0030239) (w 0xc08340b98006 0x30e00182028177 0x94a02ac00300a9 0xd6412540038006))) (w 0x1d2447e8b150696 0x18b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1315075283132653589),(2,67),(3,2040039),(4,229),(5,14429249577),(7,1761433),(8,14429200408),(9,1035913683048079393),(10,684613670324068376),(11,2535581002109120070633542283280425),(12,1720477),(13,15033171993),(14,15101255881),(15,8855477608954727702660),(16,109956934729756),(17,103366039732372),(19,16711622696),(20,4612190477663699542048),(21,5460799257349938855977),(22,1286293),(23,1035896090862026780),(24,1080987613143941192),(25,72542338321878785312587922),(27,9798992004),(28,131956026753228),(29,5771608092),(30,4169441590052045266969),(31,136895707930665),(33,62129319977047),(34,3911007005393234894870),(35,1035875747950305305),(36,1761437),(37,8486515652000394035272),(39,7674638256168252833927),(40,135254359744647),(41,1220755),(42,8892375579808234537000),(43,37782732234546204863987743),(44,12685090965),(45,1220741),(46,1139543211977138333),(47,1507461),(49,12416491669),(50,1315075283132653572),(51,1532083),(52,16979533911),(54,14429331559),(55,1720473),(56,9335079406134445023319),(57,136349710721144),(58,7113793561),(59,131951664210032),(60,16980091054),(61,147),(62,138555177050236),(63,140754468872365),(64,14429003801),(65,17181941917),(66,84121834545192),(67,1139536065151549513),(68,110510113611816),(69,1153060608130220220),(70,139104328908957),(71,103366442500249),(72,689131016531525672),(73,1121520015696404552),(74,110510717607976),(75,83571004596248),(76,116010826104980),(77,1139542662422536349),(78,110511187370024),(79,16912449560),(80,132506252427473),(81,16980050077),(82,1253525),(83,16711622809),(84,14161658060),(85,10537345173),(86,4026785817),(88,9445872513349783945416),(89,12416393256),(90,2535578531065593306040900746682390),(91,1153060609539620950),(92,17181909145),(93,846777895284154408),(95,1135024761089998908),(96,309517050156026528429735395357),(97,1013411081765462152),(98,4612190479866615316526),(102,10404368998033204142103),(104,56630687637529),(107,277332120254960645426268094510),(116,58280626069529),(128,9335137992516649820246),(129,963856090553565245),(135,309517049897745085401991184412),(136,1135044010395443303),(138,4868370110340293334098757893029928),(150,1153060608935755995),(154,152464945569170314589097772368646981795864),(157,1139543211977138364),(158,14362542231),(159,140752589160543),(164,1040449716321853465),(166,123709689569481),(171,1153054010858741905),(173,9445872513350320849097),(175,4612185974616713928748),(180,117655797940248),(187,1121520012810723368),(198,1085487370991157393),(199,68177841807390),(202,9187586566713552666696),(205,74960780162320816201777184),(208,117654254436418),(209,4026769433),(230,1548449),(240,6913040431),(246,136349643374625),(252,486444291670253573),(255,477421697105109017),(272,262474118076930293647676858374),(273,123707407442073),(277,8892371076208741384232),(278,127004801294376),(281,126455515504681),(286,139104865747031),(291,6912925737),(295,15053020597939398524959),(299,12483674284),(307,563011532918398998),(316,13490094214),(317,68726725271643),(323,8389607469),(329,633901471333153050184327495884),(332,136903559790678),(335,563008231967023129),(344,277332120254983152427275223071),(345,1139514068072964164),(359,74961296923356459604623382),(369,136351858229289),(371,1116978479696379937),(377,117654254436377),(383,563017030543646797),(386,1153045214563803169),(403,1121528813467656376),(406,68177841971287),(413,4094124054),(414,136905372803112),(415,4027015194),(433,132506789404712),(436,128108608430120),(438,8855486620552901754921),(452,8892267502764704342056),(455,109959552098376),(456,684615321202122776),(462,1121531560635858984),(463,1139547611433148617),(471,1139547611097276600),(473,1026932878649892996),(480,8781695141206379520040),(495,7382229017),(510,1842040974185308206),(518,563008234383228988),(522,15053020595190753755202),(524,8389451823),(531,1153054010859249824),(537,1085480223628271656),(549,7584145449),(552,70126220726134249444401192),(566,107),(577,62129319895063),(624,122060220711062),(651,68177841807427),(729,5838782489),(755,127008492937366),(762,1121520014622662780),(767,68727664844845),(788,62129319985199),(794,13503521126143398363182),(804,136347831435351),(807,1139547611030364308),(871,68727060684848),(894,1769950938648330244),(897,1751958533056086060),(913,3350811),(922,68727664648261),(925,1783483730447679532),(928,1842030525603495980),(932,4612190479866615316540),(948,262463237855234218180017823750),(982,1153060609002791112),(995,33854018585804027250196524),(1021,7583793193),(1028,1139547061273624663),(1077,131949784858711),(1081,1080932088410931287),(1116,1153060607929049303),(1139,7583506449),(1150,1024094),(1151,1139536064412590180),(1158,1080994217999245484),(1160,8188207207),(1171,140754468831380),(1179,140754468921580),(1189,14094541001),(1203,262470492037476332793191841836),(1208,1761428),(1211,1044947826982305928),(1212,8187682863),(1213,55616491349508640773226512),(1220,7584145502),(1223,6308945942),(1231,7583637536),(1237,85772108537880),(1243,508960090515644448),(1250,131957436039345),(1262,138555176222816),(1294,1958013),(1295,125352714993751),(1299,2550390809),(1315,401455),(1336,8389402711),(1339,62126433763345),(1347,3221479449),(1354,140754468503740),(1373,8389320735),(1375,2751717393),(1391,109408319979558),(1401,8389492828),(1418,1024110),(1419,1135033560404377661),(1427,1121528813467541688),(1442,8388861981),(1458,1787965337627713540),(1459,62129320009769),(1467,6308487193),(1469,3154452512),(1471,712723),(1472,204819),(1476,108313439338637),(1496,3355697177),(1499,68727060865084),(1512,68726255394893),(1521,55531578957860),(1533,8389091360),(1535,1826941),(1551,9076798001593969737874),(1556,1067478469435760772),(1559,1761476),(1566,8388870173),(1568,6509813785),(1588,15033172055),(1620,53332153073695),(1640,5838725145),(1651,138003609215111),(1669,1761413),(1698,279807395833728110513388732462),(1701,8389533799),(1728,463926292795433001),(1746,712735),(1747,563012082606833700),(1753,901142),(1755,262472003526792244406432153644),(1766,252559716987521837668862312452),(1772,7382687823),(1778,8191322730618124664967),(1785,13490135173),(1788,8389492796),(1792,56627600547865),(1799,968375085693083795),(1804,2150170654704944627616125928456236),(1815,3221479453),(1823,6510272537),(1824,5839044633),(1828,463918595274252313),(1837,680100174890721353),(1890,1139547611097530552),(1935,1139547610023649464),(1937,139104932864184),(1939,140752588628001),(1959,1139547611433074913),(1977,1026935627428962436),(1980,125358420099272),(1996,136347495620633),(1998,6107619350),(2019,1153058410315260105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2691744 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xbe01781ff1149 0x3c7a011c2e90045 0x19dc5d840c7804e 0x33419240c99222) (w 0xbc41a5833f0e46 0x22b2065c967082a 0x23d2049c7cd0126 0x4fc47e40cd93ba)) (q (w 0x34e14c88bc819f 0x2f605e84950319 0xdc04a806308a1 0x23a031c07b098a) (w 0x440d040958166 0x3c3e84011800a 0x1f82008c0111162 0x310440b80e90092))) (q (q (w 0x4400d801105e6 0xb4c03581548023 0x4945b287430ed2 0xd24022873b0e06) (w 0xdec523846d050a 0x16c01b401b86fe 0x93c372404580a6 0x3dcc21f804e80a7)) (q (w 0x13e004800d0766 0x243e98b670fa9 0x1a4538809e80b7 0x2cc00a87dc80d7) (w 0x2a41e78036802b 0x37cc1c4806f00f6 0x11ac16780d58866 0x4c429084cd1952)))) (q (q (q (w 0x440348011103a 0x4404f80690fba 0x36e538801081b3 0x1ac47840d981b2) (w 0x4471f801101b2 0x95c033808e80d7 0xd8c115805500f2 0x1c404e819a80ab)) (q (w 0x1ffc47081c300aa 0x1ac29080a300d2 0x1f740048011002a 0x2024008809f00d2) (w 0x38fc06d8011013e 0x1a404f40158022 0x9c19e8ec480ab 0xe74342806e80cf))) (q (q (w 0x22ac72d816680d7 0x1a1401b839d010a 0x9c037807b00be 0x1f6c03b800711be) (w 0x54290809f00ce 0x38fc00840158022 0x4471f8014806f 0x8f404f401581b6)) (q (w 0x36c0088e3f0022 0x1a0402c86d880cf 0x1f6c374839f075e 0xfc0084071814a) (w 0x23c200ac067002a 0x23fc46c403f90e6 0x233a03bc00911ae 0x21600480071312))))) (q (q (q (q (w 0x1f54452802700d5 0x4c4cf406b800e 0x1484042401396ce 0x540218010810b) (w 0x70c4db806a8087 0x4429080430fee 0x54323808d000e 0xdc033809f0012)) (q (w 0x23400980848087 0x543238011013e 0x240218067000e 0x42009c0db006e) (w 0x204a008c01318d2 0x234400787d300ea 0x4ea009c0091166 0x56193897100b2))) (q (q (w 0xde36c80590989 0x39240ca86810d0a 0x233c05380270fa6 0x133403b80071e46) (w 0x14f446c86ed0026 0x4e00488d50022 0x2dda00dc1bb0035 0x7400840438a32)) (q (w 0x204c5a287f480cf 0x4c45980090092 0x2450f406b8012 0xac29688fc80eb) (w 0x4c03a806a8057 0x9c19e86ac8027 0x4ec0e6842680d7 0x1f6a042c6ed0202)))) (q (q (q (w 0x23604288bb001e 0x14ac12783fd021d 0x23f4008853d168a 0xea04ecb150bc2) (w 0x18bc17f809d0182 0x14f40f08b150bc2 0xee35880050022 0x1243e780b30445)) (q (w 0x1efc00787f081b3 0x3c45b874881b7 0x143eb874881bb 0xec06c80db06b6) (w 0x44009808d013e 0x36406d835b01ba 0x23404f80050076 0x4d201dc0110026))) (q (q (w 0x78417f8323013a 0x114c2f08005043e 0x1ac42ff88fd162a 0xb4011409d8026) (w 0x8fc06d832303d6 0xdd41a2835b0432 0x2740148749018a 0xec58a85e10bfe)) (q (w 0x44046809f0d62 0x242011c013000a 0x7440618de51c1e 0x259a014c0b30156) (w 0x114c29580c505fe 0xdfc58a88fd12f2 0x4c35885ff17f6 0xc9417f80568077)))))) (q (q (q (q (q (w 0x17fc01d819f04ce 0xee00988fd0d62 0x4202bc01d06d9 0x74c2ae4015802a) (w 0x2afc3cf89ab0952 0x1ac3e0801500fa 0x3c3ed87dd0dde 0x56008802302d2)) (q (w 0x8e25b807b183d 0x143c046c0490f7d 0x2002048c5fd15e6 0x4402480850036) (w 0xac200dc005002a 0x2ddc5bd82c10676 0x48454383df015a 0x2032042ce010362))) (q (q (w 0x14f4005802f0292 0x19c04280050022 0x2e00a801b08da 0x19fc270832115bd) (w 0x32c05a84f1022e 0x30420c82ff0042 0x114c28c853d0abe 0x2c542f0803b11fa)) (q (w 0x4c3588287000a 0x6e0088015003a 0x99c58b81170bcd 0x1464024801b0e92) (w 0x4c58a88fd0bc2 0x2e00586c3000a 0x2c0088101117d 0x21ec01d880e8037)))) (q (q (q (w 0x2e005801b116e 0xc200dc04504f1 0x2c008802f87ca 0x22ac04088ba8063) (w 0x2e0058031002a 0x14405782d90179 0x10fc02281d7126e 0x109c7bc80791852)) (q (w 0x4ec6858c2f12e2 0x2437688b9096e 0x7429e80cd00ba 0x2c00a80110286) (w 0xc405b88bc8063 0x4429e80cd0dda 0x30f43ff40318016 0x540a181ed0092))) (q (q (w 0x8a028c0310016 0x5402ec14317fe 0xc602886990062 0x1aa028c1a91879) (w 0x380403540798dde 0x22f406986ef101e 0xc400880150016 0xc402488ba8063)) (q (w 0x12402887fc8093 0x2c47880c700fa 0x5401888bb0022 0x3d3c017836c80a3) (w 0x2400388bb0d32 0xbc61e807c805f 0x6c402880490ffa 0x23c400880151036))))) (q (q (q (q (w 0x1f02005c0310016 0xe443eb80050076 0x4200ac00b0166 0x25ea017c0150446) (w 0x1d240d381bf02be 0x1ac41438b1506f6 0x1f8440f80a506b6 0x2c6d28069102e)) (q (w 0x540178031800a 0x35200ac00b012e 0x249c02f8c290946 0x29405986ed0996) (w 0x2aec04f402f8012 0x1f74008881d005e 0x390200ac00b002a 0x36cc2d982670b1e))) (q (q (w 0x63c00581290026 0x54017c00b19a2 0x5600580151f32 0x1bf201dc0550015) (w 0x1f1c3c7860103f2 0x19ec17880d70c6a 0xca4226804d0556 0x36cc4c783251f3a)) (q (w 0x4a41238b811c82 0x2c00985170076 0x294015800a8077 0xae00a803b05c6) (w 0x443e082230061 0x5401d8abb0056 0x1eea015c02f0016 0x1bb40ab881d157e)))) (q (q (q (w 0x192404f402f8022 0x5400587dd005e 0x3e6400540158056 0x1e400ac0150056) (w 0x1c4262402b8022 0x1f450e8292805f 0x1a144a5802f0063 0x1bbc25185c91f8e)) (q (w 0xbe0048011002a 0x24c05c8d810fa9 0x1c0058013005e 0x4400a86ef0d3e) (w 0xdc01840138056 0x3f1c34086851296 0x1bbc59384a30b92 0xbe0048011002a))) (q (q (w 0x119401a80bd03ad 0x197405483b31712 0x249c26284cb0c22 0x28402c855d0aa6) (w 0x1eb404580b100fe 0x243778f230106 0xc41c7807c8063 0x1c02380110286)) (q (w 0xac00a800b005e 0x21ac01f40138026 0x17d200ac0130016 0x4c00580a710d6) (w 0x9a015c011002a 0x237c0058f2301a2 0x1f6c0088015000e 0x2a015c0130056))))))) (q (q (q (q (q (q (w 0x44015807d1576 0x2e009881b002a 0xdec16683450129 0x1fc43498e2f0356) (w 0x7404d87cf00de 0x2400586470022 0x56225800a8027 0x1f3a009c013013d)) (q (w 0x21c010401d811a 0x27c0088009001e 0x227a00ec01d0026 0x3c010c009010e) (w 0x10a4029402b8022 0x30bc1ca83b30566 0xafc3a080091a16 0x38bc1a283570692))) (q (q (w 0xac3e987d706f6 0x1400580110042 0x4c00e80090356 0x3c3e04013813e) (w 0xdea009c013101e 0x7600888fd1e4e 0xa405d801f162d 0x4400586470166)) (q (w 0x17c4409401f868a 0xdfc0d380ce8053 0x23f428c801f059a 0x1b0c0058d4b003a) (w 0x191c36186f10022 0x7442ab401d8016 0x23f405f85190206 0x4400e88b30be2)))) (q (q (q (w 0x191c00986c30de2 0x386200ec0090016 0x18b4315834b06b2 0x2c546fc809111fa) (w 0x1f4c3eb85f115e6 0x2c009801d0f9e 0x233a009c009000a 0x2eda00ec009002a)) (q (w 0x2c00a801f962e 0x1a7c0078168802b 0x31c088400f8026 0x2c00787d500b6) (w 0x4c34f8169000e 0x1b4025400f8022 0x3c00580110102 0x8c021880c8027))) (q (q (w 0x4c34d81430102 0x339a009c00f00ce 0x22c02786db0aa2 0x342c61780451852) (w 0xadc1a2800912e2 0x14f40668a87015a 0x2c47387bb0022 0x4c0078067103a)) (q (w 0x14cc014827a8027 0x10341fe8783053e 0x2c542f0862d0c56 0x4429e8d4b11fa) (w 0x4c002800f0016 0x15c7a740138012 0x2c323807d018e 0x240088699000e))))) (q (q (q (q (w 0x4c34c800f00ba 0x884020801a8027 0x32415f82c90676 0xdec1bf8121144e) (w 0x8445b800f0362 0x2c0098011117e 0x552010c013101e 0x194012800306ea)) (q (w 0x2f445f187270ca6 0xd2c1ac89670e06 0x37e4276862d0c56 0x3c47e8b1515e6) (w 0x842f888b710f6 0x2400988b30016 0xb34543880e8007 0x4c007800b0006))) (q (q (w 0x1c0c39380648007 0xc2418db2801f 0xa009c00b0c4a 0x18ac6ec402180aa) (w 0x7e2011c0030016 0xbc41108dcd1a8a 0xca4026862d0cf6 0x39047ce8db3064a)) (q (w 0xcb428b80210252 0x2c0118b7f0026 0x1a7c00184cd00ee 0x4c01e80208027) (w 0x2c001832d0a2e 0x4c03a80028027 0x411083228043 0x2f8c2b6800f0cf6)))) (q (q (q (w 0x17843168db70e6a 0x2c5447e834b06b2 0xc2f88af31bf2 0x4c0058d4b0d62) (w 0xc1400b40018042 0x14a43fd837f0696 0x23f4367862d0a32 0x4400082cd162a)) (q (w 0x2c32386f10006 0x1434f80130d86 0x235c003801c8003 0x442007c0090002) (w 0x233c00780271e46 0x2c00888d7000e 0x1f72007c0090002 0x1eea009c0270166))) (q (q (w 0xcc1a281d514ee 0x1a4c04c81ab011e 0x1cc037807b103a 0x3c8c05187dd0ffe) (w 0x400586470026 0x1da40a740138022 0x3c002855f0c52 0xb9c3ff812911d2)) (q (w 0x50c00586470136 0x21c456801b0082 0x440008003099a 0x271403140058012) (w 0x10144bb845d0152 0x191c1b483d50782 0x36044800d0016 0x16470800506f5)))))) (q (q (q (q (w 0x26c00d82e7001a 0x191c0138087115a 0x2c0008003099a 0x2400981430022) (w 0xf5408a83c0801b 0x2c3238369045a 0x22b400d80050112 0x3c8c05182e7010e)) (q (w 0x440098143001a 0x240008003099a 0x366a5800a800b 0x4429e8005019a) (w 0x5dc00f40138002 0x33400580070faa 0x5e00080110a7a 0x1406686490005))) (q (q (w 0x6e00080110a7a 0x3c00d8013002d 0x36940014013800a 0x9c00bc001103a) (w 0xe540f58da68037 0xb400c84cb0132 0x2c5c0d140198016 0x4066800d0fee)) (q (w 0x1c00c80110a7a 0x334009801b002e 0x4008853d000a 0x29c02d4005801e) (w 0x52006c00b000e 0x3479180cd0032 0x429e8017000e 0x3600780050022)))) (q (q (q (w 0x1194119813d00c1 0xe41f983fb04de 0xe840ad890d0aa6 0x22c36e8a95029a) (w 0x1bac02c8045025a 0x191c17180070c9e 0x4400184cd0016 0xb9c1bf40098012)) (q (w 0x40048f230146 0x2c00282cd0022 0x2052004c00d0286 0x3c003800b16ce) (w 0x400480cd1576 0x4400280030a7a 0x240668abb103a 0x400180110a7a))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h28 h32 h44 h52 h58 h59 h63 h64 h79 h91 h96 h106 h108 h110 h122 h127 h188
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u31 := (R u63 (R u32 (R u27 Z1560 27) 32) 63)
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
  have u140 := (R Z3437 u213 213)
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
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2691744 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3959,(R u1 Z3 1),(R u1 Z3 1)⟩,Z908,Z1867,Z2772⟩,⟨⟨Z173,Z4086,Z173,Z173⟩,Z1076,Z2031,(R u121 Z2935 121)⟩,⟨Z496,(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2325 u110 110),Z3322⟩,⟨Z683,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z2589 u122 122),Z3756⟩⟩,⟨⟨⟨Z35,Z3982,Z35,Z35⟩,Z946,(R u101 Z1896 101),Z2804⟩,⟨⟨Z287,Z4105,Z287,Z287⟩,Z1129,Z2053,Z3085⟩,⟨(R u27 Z518 27),(R u27 Z1355 27),(R u63 Z2388 63),Z3443⟩,⟨(R (R Z745 u31 31) u143 143),(R u106 Z1749 106),Z2643,Z3896⟩⟩,⟨⟨⟨Z88,Z4012,Z88,Z88⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1941 101),(R Z2854 u127 127)⟩,⟨⟨Z404,Z4133,Z404,Z404⟩,(R u32 Z1193 32),(R u106 Z2152 106),(R Z3155 u127 127)⟩,⟨(R (R Z564 u79 79) u91 91),(R u85 Z1481 85),Z2439,Z3525⟩,⟨Z792,Z1782,Z2686,(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z139,Z4037,Z139,Z139⟩,Z1038,(R u101 Z1996 101),Z2900⟩,⟨⟨Z459,Z4151,Z459,Z459⟩,Z1227,(R Z2218 u108 108),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨Z612,Z1519,Z2511,Z3666⟩,⟨(R u21 (R u1 Z849 1) 21),Z1814,(R u37 (R u21 Z2716 21) 37),(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3967 u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,Z924,(R u37 Z1873 37),Z2778⟩,⟨⟨Z177,Z4090,Z177,Z177⟩,(R u21 Z1081 21),Z2036,(R u121 Z2939 121)⟩,⟨(R u106 Z500 106),Z1316,Z2343,Z3327⟩,⟨Z690,(R u37 (R u1 Z1677 1) 37),Z2594,Z3811⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3992,(R u1 Z41 1),(R u1 Z41 1)⟩,Z968,Z1905,Z2813⟩,⟨⟨(R Z298 u69 69),Z4109,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1141 21),Z2057,(R (R Z3101 u108 108) u122 122)⟩,⟨(R u27 Z522 27),(R (R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59) u155 155),(R u63 Z2394 63),Z3491⟩,⟨Z778,Z1754,Z2674,Z3901⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4021,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1017,(R u37 Z1960 37),Z2862⟩,⟨⟨(R u1 Z411 1),Z4137,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1197 32),(R (R (R u106 Z2168 106) u110 110) u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z570,(R u32 Z1503 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3632⟩,⟨(R u32 Z796 32),Z1791,Z2690,Z3926⟩⟩,⟨⟨⟨Z151,Z4042,Z151,Z151⟩,(R u21 Z1044 21),Z2009,Z2907⟩,⟨⟨Z470,Z4156,Z470,Z470⟩,Z1235,Z2222,Z3301⟩,⟨(R Z616 u108 108),Z1544,Z2548,Z3690⟩,⟨(R u85 (R u65 Z875 65) 85),Z1825,(R u101 (R u85 Z2742 85) 101),Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3972 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,Z930,(R u37 Z1879 37),Z2793⟩,⟨⟨Z181,Z4094,Z181,Z181⟩,(R u85 Z1104 85),Z2045,(R u121 Z2943 121)⟩,⟨(R u106 Z504 106),Z1326,(R Z2351 u42 42),Z3384⟩,⟨Z709,(R u101 (R u65 Z1703 65) 101),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3821⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4000,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z983 u91 91),(R u37 Z1910 37),(R u63 Z2824 63)⟩,⟨⟨Z333,Z4124,Z333,Z333⟩,(R u85 Z1159 85),(R u57 Z2076 57),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u27 Z531 27),Z1440,(R u63 Z2402 63),Z3501⟩,⟨(R u32 Z783 32),(R u106 Z1758 106),Z2678,Z3908⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4026,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1026,(R u37 Z1971 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u32 Z1202 32),Z2188,Z3186⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u32 Z1511 32),Z2471,Z3641⟩,⟨Z816,Z1799,Z2694,Z3931⟩⟩,⟨⟨⟨Z157,Z4046,Z157,Z157⟩,(R u85 Z1061 85),Z2019,Z2911⟩,⟨⟨(R Z481 u42 42),Z4162,(R Z481 u42 42),(R Z481 u42 42)⟩,(R u57 (R u27 Z1248 27) 57),(R u37 Z2287 37),(R (R Z3312 u96 96) u127 127)⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1548 u96 96),(R (R Z2564 u52 52) u178 178),Z3742⟩,⟨Z897,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2764,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3976 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u27 Z941 27),(R u101 Z1890 101),Z2797⟩,⟨⟨Z185,Z4098,Z185,Z185⟩,(R u85 Z1109 85),Z2049,(R u121 Z3028 121)⟩,⟨Z513,(R Z1337 u122 122),Z2382,Z3424⟩,⟨(R Z722 u110 110),Z1725,(R (R Z2620 u59 59) u179 179),Z3854⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4007,(R u65 Z68 65),(R u65 Z68 65)⟩,Z990,(R u101 Z1932 101),Z2839⟩,⟨⟨Z371,Z4128,Z371,Z371⟩,(R u32 Z1187 32),(R u121 (R u106 Z2096 106) 121),(R u63 (R u57 Z3118 57) 63)⟩,⟨Z547,(R (R Z1445 u91 91) u96 96),(R (R Z2432 u79 79) u127 127),Z3519⟩,⟨(R u32 Z787 32),Z1771,Z2682,Z3914⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4030,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1032,(R u101 Z1985 101),Z2896⟩,⟨⟨(R u65 Z443 65),Z4146,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1218,(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3207 u110 110) u122 122)⟩,⟨Z597,(R u32 Z1515 32),(R Z2485 u110 110),Z3651⟩,⟨(R (R Z826 u79 79) u96 96),Z1809,Z2698,Z3935⟩⟩,⟨⟨⟨Z161,Z4080,Z161,Z161⟩,(R u85 Z1066 85),Z2026,(R u57 Z2926 57)⟩,⟨(R u106 Z489 106),(R u121 Z1280 121),(R u101 Z2316 101),Z3317⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R u32 (R (R Z1628 u28 28) u31 31) 32) u64 64) u160 160),Z2580,Z3749⟩,⟨Z902,Z1856,Z2768,Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3962 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,Z920,(R Z1868 u108 108),Z2775⟩,⟨⟨Z174,Z4087,Z174,Z174⟩,(R u21 Z1077 21),Z2033,(R u121 Z2936 121)⟩,⟨Z497,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2332,Z3323⟩,⟨Z684,Z1659,(R Z2591 u122 122),Z3757⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3984,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u27 Z954 27),(R u101 Z1898 101),Z2806⟩,⟨⟨Z288,Z4106,Z288,Z288⟩,(R u21 Z1130 21),Z2054,Z3096⟩,⟨Z519,(R (R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59) u155 155),Z2389,Z3449⟩,⟨(R (R Z747 u31 31) u143 143),Z1750,Z2644,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4014,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R Z1957 u110 110),(R Z2856 u127 127)⟩,⟨⟨Z405,Z4134,Z405,Z405⟩,Z1194,(R (R (R (R u106 Z2164 106) u108 108) u110 110) u122 122),Z3158⟩,⟨Z565,(R u85 Z1490 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3545⟩,⟨(R u32 Z793 32),Z1785,Z2687,Z3921⟩⟩,⟨⟨⟨Z141,Z4038,Z141,Z141⟩,Z1039,(R u101 Z1998 101),Z2903⟩,⟨⟨Z460,Z4152,Z460,Z460⟩,(R Z1229 u96 96),(R Z2219 u108 108),(R (R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R Z613 u108 108),Z1525,(R u121 Z2516 121),Z3668⟩,⟨(R u85 (R u65 Z862 65) 85),Z1817,(R u37 (R u21 Z2719 21) 37),Z3941⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3968 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z925,(R u37 Z1874 37),Z2790⟩,⟨⟨Z178,Z4091,Z178,Z178⟩,(R u21 Z1083 21),Z2042,(R u121 Z2940 121)⟩,⟨(R u106 Z501 106),Z1317,Z2344,Z3328⟩,⟨Z698,(R u37 (R u1 Z1678 1) 37),Z2607,Z3816⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3994,(R u1 Z43 1),(R u1 Z43 1)⟩,Z969,(R u37 Z1906 37),(R u63 Z2814 63)⟩,⟨⟨Z300,Z4110,Z300,Z300⟩,(R u21 Z1142 21),Z2060,(R (R Z3102 u108 108) u122 122)⟩,⟨(R u27 Z524 27),Z1434,(R u63 Z2398 63),Z3495⟩,⟨(R u32 Z780 32),(R u106 Z1755 106),Z2675,Z3904⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4022,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1020,(R u37 Z1961 37),Z2863⟩,⟨⟨(R u1 Z415 1),Z4138,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u32 Z1199 32),(R (R (R (R u106 Z2169 106) u108 108) u110 110) u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z576,(R u32 Z1504 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3633⟩,⟨(R u32 Z797 32),Z1796,Z2691,Z3927⟩⟩,⟨⟨⟨Z152,Z4043,Z152,Z152⟩,(R u21 Z1046 21),Z2011,Z2908⟩,⟨⟨Z471,Z4157,Z471,Z471⟩,(R u57 (R u27 Z1239 27) 57),Z2276,Z3302⟩,⟨(R Z617 u108 108),Z1545,Z2560,Z3694⟩,⟨Z883,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u101 (R u85 Z2745 85) 101),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3973 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,Z932,(R u37 Z1882 37),Z2794⟩,⟨⟨Z182,Z4095,Z182,Z182⟩,(R u85 Z1106 85),Z2046,(R u121 Z2944 121)⟩,⟨(R u106 Z505 106),Z1328,(R Z2352 u42 42),Z3412⟩,⟨Z718,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4001,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z984 u91 91),(R u37 Z1911 37),(R u63 Z2826 63)⟩,⟨⟨Z353,Z4125,Z353,Z353⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨(R u27 Z532 27),(R (R Z1441 u91 91) u96 96),Z2404,Z3505⟩,⟨Z784,Z1761,Z2679,Z3909⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4027,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1028,(R u37 Z1972 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨(R u65 Z437 65),Z4143,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1205,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3193⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u32 Z1512 32),(R (R Z2482 u108 108) u110 110),Z3644⟩,⟨Z818,Z1800,Z2695,Z3932⟩⟩,⟨⟨⟨Z158,Z4047,Z158,Z158⟩,(R u85 Z1062 85),Z2022,(R u57 Z2923 57)⟩,⟨⟨(R Z484 u42 42),Z4163,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u57 (R u27 Z1251 27) 57),(R u37 Z2290 37),(R (R Z3313 u96 96) u127 127)⟩,⟨(R (R Z666 u69 69) u79 79),(R Z1550 u96 96),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3743⟩,⟨Z898,Z1847,Z2765,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3977 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,Z943,(R u101 Z1891 101),Z2798⟩,⟨⟨Z186,Z4099,Z186,Z186⟩,(R u85 Z1110 85),Z2050,(R u121 Z3039 121)⟩,⟨(R u27 Z515 27),(R Z1338 u122 122),Z2383,Z3425⟩,⟨(R Z723 u110 110),Z1728,Z2626,Z3866⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4008,(R u65 Z69 65),(R u65 Z69 65)⟩,Z992,(R u101 Z1934 101),Z2842⟩,⟨⟨Z401,Z4129,Z401,Z401⟩,Z1188,(R u121 (R u106 Z2100 106) 121),(R u121 Z3137 121)⟩,⟨(R (R Z559 u79 79) u91 91),(R u21 Z1452 21),(R (R Z2434 u79 79) u127 127),Z3521⟩,⟨(R u32 Z789 32),Z1773,Z2683,Z3915⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4031,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1033,(R u101 Z1986 101),Z2897⟩,⟨⟨(R u65 Z449 65),Z4148,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1220,(R (R Z2196 u59 59) u171 171),(R (R Z3209 u110 110) u122 122)⟩,⟨Z599,(R u32 Z1516 32),(R Z2486 u108 108),Z3661⟩,⟨(R u21 (R u1 Z836 1) 21),Z1810,Z2699,Z3936⟩⟩,⟨⟨⟨Z163,Z4083,Z163,Z163⟩,(R u85 Z1068 85),Z2028,(R u57 Z2927 57)⟩,⟨Z491,(R Z1282 u91 91),(R u101 Z2317 101),Z3318⟩,⟨Z671,(R (R (R u32 (R (R Z1629 u28 28) u31 31) 32) u64 64) u160 160),Z2583,Z3752⟩,⟨Z903,Z1860,Z2769,Z3956⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z3963 u79 79),(R u1 Z7 1),(R u1 Z7 1)⟩,Z922,(R Z1869 u108 108),Z2776⟩,⟨⟨Z175,Z4088,Z175,Z175⟩,(R u21 Z1078 21),Z2034,(R u121 Z2937 121)⟩,⟨(R u106 Z498 106),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2333,Z3325⟩,⟨Z685,(R u37 (R u1 Z1666 1) 37),(R Z2592 u122 122),Z3774⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3989,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u27 Z956 27),(R u101 Z1901 101),(R u63 Z2811 63)⟩,⟨⟨Z291,Z4107,Z291,Z291⟩,(R u21 Z1132 21),Z2055,(R (R Z3099 u108 108) u122 122)⟩,⟨(R u27 Z520 27),(R (R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59) u155 155),(R u63 Z2390 63),Z3475⟩,⟨(R (R Z748 u31 31) u143 143),(R u106 Z1752 106),Z2645,Z3899⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4017,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1958,(R Z2858 u127 127)⟩,⟨⟨Z406,Z4135,Z406,Z406⟩,Z1195,(R (R (R (R u106 Z2166 106) u108 108) u110 110) u122 122),Z3168⟩,⟨Z566,Z1500,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3602⟩,⟨(R u32 Z794 32),Z1787,Z2688,Z3922⟩⟩,⟨⟨⟨Z149,Z4040,Z149,Z149⟩,Z1040,(R u101 Z1999 101),Z2904⟩,⟨⟨Z462,Z4154,Z462,Z462⟩,(R Z1230 u96 96),(R Z2220 u108 108),(R (R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R Z614 u108 108),Z1533,Z2537,Z3670⟩,⟨(R u85 (R u65 Z868 65) 85),Z1818,(R u37 (R u21 Z2720 21) 37),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3969 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,Z927,(R u37 Z1875 37),Z2791⟩,⟨⟨Z179,Z4092,Z179,Z179⟩,(R u21 Z1085 21),Z2043,(R u121 Z2941 121)⟩,⟨Z502,Z1320,Z2345,Z3351⟩,⟨Z699,(R u101 (R u65 Z1692 65) 101),Z2610,Z3817⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3997,(R u1 Z44 1),(R u1 Z44 1)⟩,Z972,(R u37 Z1907 37),(R u63 Z2815 63)⟩,⟨⟨(R Z323 u5 5),Z4111,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1154 u31 31) u151 151),Z2061,(R (R Z3104 u108 108) u122 122)⟩,⟨(R u27 Z528 27),Z1435,(R u63 Z2399 63),Z3496⟩,⟨Z781,(R u106 Z1756 106),Z2676,Z3905⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4024,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1022,(R u37 Z1969 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z417 1),Z4139,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1200 32),Z2170,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R (R Z586 u28 28) u140 140),Z1506,Z2469,Z3635⟩,⟨Z799,Z1797,Z2692,Z3928⟩⟩,⟨⟨⟨Z155,Z4044,Z155,Z155⟩,(R u21 (R Z1059 u5 5) 21),Z2016,Z2909⟩,⟨⟨Z473,Z4158,Z473,Z473⟩,(R u57 Z1242 57),(R u37 Z2278 37),Z3304⟩,⟨Z618,Z1546,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3701⟩,⟨Z894,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u101 (R u85 Z2746 85) 101),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3974 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,Z934,(R u37 (R Z1888 u5 5) 37),Z2795⟩,⟨⟨Z183,Z4096,Z183,Z183⟩,(R u85 Z1107 85),Z2047,(R (R u121 Z2945 121) u122 122)⟩,⟨Z506,Z1331,(R Z2354 u42 42),Z3417⟩,⟨(R Z719 u110 110),Z1712,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z988 u91 91),(R u37 Z1913 37),Z2829⟩,⟨⟨Z359,Z4126,Z359,Z359⟩,(R u85 Z1171 85),(R Z2086 u42 42),(R u57 Z3112 57)⟩,⟨Z534,(R (R Z1442 u91 91) u96 96),Z2409,Z3506⟩,⟨(R u32 Z785 32),Z1765,Z2680,Z3911⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4028,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1029,(R u37 Z1974 37),Z2887⟩,⟨⟨(R u65 Z440 65),Z4144,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1214,(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3205 u110 110) u122 122)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u32 Z1513 32),(R (R Z2483 u108 108) u110 110),Z3645⟩,⟨Z821,Z1801,Z2696,Z3933⟩⟩,⟨⟨⟨Z159,Z4048,Z159,Z159⟩,(R u85 Z1064 85),Z2023,(R u57 Z2924 57)⟩,⟨⟨Z486,Z4165,Z486,Z486⟩,(R u121 Z1268 121),(R u37 Z2291 37),(R (R Z3314 u96 96) u127 127)⟩,⟨(R (R Z668 u69 69) u79 79),(R u32 Z1620 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3746⟩,⟨Z899,Z1848,Z2766,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3978 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u27 Z944 27),(R u101 Z1894 101),Z2802⟩,⟨⟨Z187,Z4100,Z187,Z187⟩,(R u85 Z1111 85),Z2051,(R (R Z3050 u91 91) u127 127)⟩,⟨Z516,(R Z1339 u122 122),(R u63 Z2385 63),Z3427⟩,⟨Z725,(R Z1734 u42 42),Z2641,Z3868⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4009,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1001,(R u101 Z1937 101),Z2851⟩,⟨⟨Z402,Z4130,Z402,Z402⟩,Z1189,(R u121 Z2102 121),(R u121 Z3138 121)⟩,⟨(R (R Z561 u79 79) u91 91),(R u21 Z1456 21),Z2435,Z3522⟩,⟨Z790,Z1774,Z2684,Z3916⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4032,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1036,(R u101 Z1987 101),Z2898⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1221,Z2215,(R (R Z3210 u110 110) u122 122)⟩,⟨Z603,Z1517,(R (R Z2487 u108 108) u110 110),Z3663⟩,⟨(R u21 (R u1 Z842 1) 21),Z1811,Z2700,Z3937⟩⟩,⟨⟨⟨Z164,Z4084,Z164,Z164⟩,(R u85 Z1069 85),Z2029,(R u57 Z2928 57)⟩,⟨(R u106 Z492 106),Z1288,(R u101 Z2320 101),Z3319⟩,⟨Z672,(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),Z2586,Z3753⟩,⟨Z904,(R Z1865 u108 108),Z2770,Z3957⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3964 u79 79),(R u1 Z11 1),(R u1 Z11 1)⟩,Z923,(R Z1870 u108 108),Z2777⟩,⟨⟨Z176,Z4089,Z176,Z176⟩,(R u21 Z1080 21),Z2035,(R u121 Z2938 121)⟩,⟨Z499,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2339,Z3326⟩,⟨Z687,(R u37 (R u1 Z1672 1) 37),(R Z2593 u122 122),Z3810⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3991,(R u1 Z39 1),(R u1 Z39 1)⟩,Z959,(R u101 (R Z1904 u69 69) 101),Z2812⟩,⟨⟨(R Z296 u69 69),Z4108,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1133 21),Z2056,(R Z3100 u122 122)⟩,⟨Z521,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u63 Z2392 63),Z3488⟩,⟨Z777,(R u106 Z1753 106),Z2646,Z3900⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4020,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1016,(R u37 Z1959 37),Z2859⟩,⟨⟨(R u1 Z408 1),Z4136,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1196 32),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3178⟩,⟨Z567,(R u32 Z1501 32),(R (R Z2459 u64 64) u176 176),Z3613⟩,⟨Z795,Z1788,Z2689,Z3923⟩⟩,⟨⟨⟨Z150,Z4041,Z150,Z150⟩,Z1041,(R u101 Z2000 101),Z2906⟩,⟨⟨Z465,Z4155,Z465,Z465⟩,(R Z1232 u96 96),(R Z2221 u108 108),(R (R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64) u191 191)⟩,⟨(R Z615 u108 108),Z1536,Z2541,Z3689⟩,⟨(R u85 (R u65 Z873 65) 85),Z1819,(R u101 (R u85 Z2736 85) 101),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3971 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,Z929,(R u37 Z1878 37),Z2792⟩,⟨⟨Z180,Z4093,Z180,Z180⟩,(R u85 Z1103 85),Z2044,(R u121 Z2942 121)⟩,⟨(R u106 Z503 106),Z1325,Z2349,Z3357⟩,⟨Z700,(R u101 (R u65 Z1698 65) 101),Z2613,Z3820⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3998,(R u1 Z45 1),(R u1 Z45 1)⟩,Z981,(R u37 Z1908 37),(R u63 Z2823 63)⟩,⟨⟨Z332,Z4112,Z332,Z332⟩,(R u85 Z1156 85),Z2064,Z3105⟩,⟨(R u27 Z529 27),Z1436,(R u63 Z2401 63),Z3500⟩,⟨Z782,Z1757,Z2677,Z3906⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4025,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1023,(R u37 Z1970 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u1 Z421 1),Z4141,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1201,Z2183,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1507,Z2470,Z3639⟩,⟨Z814,Z1798,Z2693,Z3930⟩⟩,⟨⟨⟨Z156,Z4045,Z156,Z156⟩,(R u85 Z1060 85),Z2017,Z2910⟩,⟨⟨Z476,Z4159,Z476,Z476⟩,(R u57 Z1245 57),(R u37 Z2284 37),Z3307⟩,⟨(R Z640 u5 5),(R Z1547 u96 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3703⟩,⟨Z896,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2753,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3975 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,Z936,(R u101 Z1889 101),Z2796⟩,⟨⟨Z184,Z4097,Z184,Z184⟩,(R u85 Z1108 85),Z2048,(R u121 Z3027 121)⟩,⟨Z512,(R Z1336 u122 122),(R Z2355 u42 42),Z3418⟩,⟨(R Z720 u110 110),Z1724,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4004,(R u65 Z67 65),(R u65 Z67 65)⟩,Z989,(R Z1931 u166 166),Z2838⟩,⟨⟨Z363,Z4127,Z363,Z363⟩,Z1182,(R u121 (R u106 Z2093 106) 121),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z542,(R (R Z1443 u91 91) u96 96),Z2413,Z3517⟩,⟨Z786,Z1770,Z2681,Z3913⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4029,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1030,(R Z1983 u167 167),Z2893⟩,⟨⟨(R u65 Z441 65),Z4145,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1215,(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3206 u122 122)⟩,⟨Z594,(R u32 Z1514 32),(R (R Z2484 u108 108) u110 110),Z3649⟩,⟨(R (R Z824 u79 79) u96 96),Z1808,Z2697,Z3934⟩⟩,⟨⟨⟨Z160,Z4079,Z160,Z160⟩,(R u85 Z1065 85),Z2025,(R u57 Z2925 57)⟩,⟨Z488,(R u121 Z1271 121),(R Z2299 u173 173),(R (R Z3315 u96 96) u127 127)⟩,⟨(R Z669 u69 69),(R (R u32 (R (R Z1627 u28 28) u31 31) 32) u160 160),Z2579,Z3747⟩,⟨Z901,Z1850,Z2767,Z3954⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3979 u79 79),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u27 Z945 27),(R u101 Z1895 101),Z2803⟩,⟨⟨Z284,Z4104,Z284,Z284⟩,(R u85 Z1112 85),Z2052,Z3052⟩,⟨Z517,(R Z1340 u122 122),Z2387,Z3428⟩,⟨Z731,(R Z1737 u42 42),Z2642,Z3895⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4010,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R Z2853 u127 127)⟩,⟨⟨Z403,Z4131,Z403,Z403⟩,(R u32 Z1191 32),(R u121 Z2106 121),(R u121 Z3150 121)⟩,⟨(R (R Z563 u79 79) u91 91),(R (R Z1470 u31 31) u157 157),Z2437,Z3524⟩,⟨(R u32 Z791 32),Z1775,Z2685,Z3918⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4036,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1037,(R u101 Z1995 101),Z2899⟩,⟨⟨Z455,Z4150,Z455,Z455⟩,Z1224,(R Z2217 u108 108),(R u63 Z3225 63)⟩,⟨Z608,Z1518,(R u57 Z2490 57),Z3665⟩,⟨(R u21 (R u1 Z847 1) 21),Z1813,(R u37 (R u21 Z2710 21) 37),Z3938⟩⟩,⟨⟨⟨Z172,Z4085,Z172,Z172⟩,(R u85 (R Z1075 u69 69) 85),Z2030,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u106 Z495 106),Z1305,(R u101 Z2322 101),Z3321⟩,⟨Z674,(R (R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64) u160 160),(R Z2588 u122 122),Z3755⟩,⟨Z906,(R Z1866 u108 108),Z2771,Z3958⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
