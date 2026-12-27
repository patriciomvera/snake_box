import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2707088 : Store4 := (node (node (node (node (node (lf 57349) (lf 43985364631620) (lf 3326245) (lf 57349)) (node (lf 12147957909) (lf 114912724066449) (lf 10200793112) (lf 12147957909)) (node (lf 10994736881380318609442) (lf 6510313552) (lf 1376310) (lf 10994736881380318609442)) (node (lf 4094124061) (lf 62129856946257) (lf 15033262176) (lf 4094124061))) (node (node (lf 4630585349) (lf 1695939) (lf 3350935) (lf 4630585349)) (node (lf 30238650327047) (lf 52232641470535) (lf 10940022812) (lf 30238650327047)) (node (lf 3288719399) (lf 129757943210180) (lf 12080431156) (lf 3288719399)) (node (lf 1135011022429847708) (lf 1007667) (lf 138554572243056) (lf 1135011022429847708))) (node (node (lf 13745036271623) (lf 15906480269) (lf 3178845) (lf 13745036271623)) (node (lf 121508719763613) (lf 53332555702301) (lf 1335326) (lf 121508719763613)) (node (lf 132503030849705) (lf 128108407095464) (lf 13422362691) (lf 132503030849705)) (node (lf 581699) (lf 140754468831452) (lf 581699) (lf 581699))) (node (node (lf 5570207763) (lf 53331750395977) (lf 3342703) (lf 5570207763)) (node (lf 10773132750418740527108) (lf 53332690034775) (lf 12080930868) (lf 10773132750418740527108)) (node (lf 103366241058964) (lf 110016824881924623630434348) (lf 16913031292) (lf 103366241058964)) (node (lf 15369543813) (lf 3326211) (lf 15369543813) (lf 15369543813)))) (node (node (node (lf 1106053) (lf 1044949476249747652) (lf 3309863) (lf 1106053)) (node (lf 17044108140563) (lf 123709085524113) (lf 10200989720) (lf 17044108140563)) (node (lf 1053944579064430754) (lf 1153045214564941984) (lf 15033761888) (lf 1053944579064430754)) (node (lf 4094074909) (lf 62129789829168) (lf 15301656676) (lf 4094074909))) (node (node (lf 10000343173) (lf 1053962173398220994) (lf 3293509) (lf 10000343173)) (node (lf 1253401) (lf 47834259308566) (lf 10469531676) (lf 1253401)) (node (lf 7449468967) (lf 1062977070777794724) (lf 138550545711156) (lf 7449468967)) (node (lf 4228309039) (lf 67076786634802) (lf 4228309039) (lf 4228309039))) (node (node (lf 9739988966106397196292) (lf 7449747535) (lf 3211615) (lf 9739988966106397196292)) (node (lf 123705863938201) (lf 12839492372788972978204) (lf 548894) (lf 123705863938201)) (node (lf 3557187603) (lf 876643) (lf 15033172035) (lf 3557187603)) (node (lf 1630403) (lf 140753462083774) (lf 1630403) (lf 1630403))) (node (node (lf 29139004465171) (lf 53331750395921) (lf 3309947) (lf 29139004465171)) (node (lf 6641602578041397330052) (lf 53332689936415) (lf 1335363) (lf 6641602578041397330052)) (node (lf 34088551858214) (lf 139104127590573) (lf 15772221512) (lf 34088551858214)) (node (lf 56630151028807) (lf 3227913) (lf 56630151028807) (lf 56630151028807)))) (node (node (node (lf 1204359) (lf 1044949476249747592) (lf 3244331) (lf 1204359)) (node (lf 30238650343447) (lf 6107619411) (lf 123155503644696) (lf 30238650343447)) (node (lf 4094009381) (lf 6913040483) (lf 16107503728) (lf 4094009381)) (node (lf 8389107741) (lf 9445818464107210014928) (lf 138553766936676) (lf 8389107741))) (node (node (lf 4764803079) (lf 7315529805) (lf 3162443) (lf 4764803079)) (node (lf 1677901832) (lf 8255152219) (lf 123155772080156) (lf 1677901832)) (node (lf 3288719377) (lf 60480052543526) (lf 704566) (lf 3288719377)) (node (lf 4228358193) (lf 2072701) (lf 4228358193) (lf 4228358193))) (node (node (lf 92919001325701) (lf 14966989007) (lf 3178861) (lf 92919001325701)) (node (lf 319523) (lf 15101305037) (lf 15033171998) (lf 319523)) (node (lf 33538661720085) (lf 1941613) (lf 1597542) (lf 33538661720085)) (node (lf 55530236715013) (lf 141304224686305) (lf 55530236715013) (lf 55530236715013))) (node (node (lf 29139004465157) (lf 101553901283135817486237712) (lf 11275468816) (lf 29139004465157)) (node (lf 10846928735012479320070) (lf 12913148743045081579550) (lf 15033720928) (lf 10846928735012479320070)) (node (lf 101716973658265) (lf 1957999) (lf 15301640278) (lf 101716973658265)) (node (lf 56630687948871) (lf 3178773) (lf 56630687948871) (lf 56630687948871)))) (node (node (node (lf 1597587) (lf 12175328519692063703106) (lf 3178801) (lf 1597587)) (node (lf 47832447000599) (lf 1802388) (lf 15771828248) (lf 47832447000599)) (node (lf 15906218149) (lf 59380406698052) (lf 109963242962996) (lf 15906218149)) (node (lf 139100906021045) (lf 9445818464106941382832) (lf 16107044971) (lf 139100906021045))) (node (node (lf 10134560903) (lf 3984911095072614285324) (lf 3293515) (lf 10134560903)) (node (lf 102265051635858) (lf 68725987057755) (lf 15771861020) (lf 102265051635858)) (node (lf 7583703085) (lf 132506789388457) (lf 876598) (lf 7583703085)) (node (lf 507952) (lf 68727664902236) (lf 507952) (lf 507952))) (node (node (lf 42333143965709) (lf 1712209) (lf 3211631) (lf 42333143965709)) (node (lf 1351717) (lf 14832738461) (lf 1925150) (lf 1351717)) (node (lf 32988905898004) (lf 68727060930605) (lf 1925315) (lf 32988905898004)) (node (lf 15369576645) (lf 3227907) (lf 15369576645) (lf 15369576645))) (node (node (lf 10537312403) (lf 132506252353743) (lf 13087408144) (lf 10537312403)) (node (lf 8560081976655523119240) (lf 53332690051153) (lf 1925283) (lf 8560081976655523119240)) (node (lf 12819341499) (lf 13503516619794991923246) (lf 16107044950) (lf 12819341499)) (node (lf 113812943986823) (lf 3178789) (lf 113812943986823) (lf 113812943986823))))) (node (node (node (node (lf 155655) (lf 40136872591368) (lf 3211559) (lf 155655)) (node (lf 12147990677) (lf 132506252353741) (lf 10939990040) (lf 12147990677)) (node (lf 1417379) (lf 141302345474209) (lf 1597608) (lf 1417379)) (node (lf 8389107771) (lf 62129856946225) (lf 15772418144) (lf 8389107771))) (node (node (lf 2483200005) (lf 1794255) (lf 3178821) (lf 2483200005)) (node (lf 47830836371463) (lf 52232641372183) (lf 11275567132) (lf 47830836371463)) (node (lf 4228259887) (lf 129757943210148) (lf 12080472116) (lf 4228259887)) (node (lf 1564735) (lf 811091) (lf 1564735) (lf 1564735))) (node (node (lf 40133852209159) (lf 1695823) (lf 3195229) (lf 40133852209159)) (node (lf 8117414157133615890572) (lf 68725987057693) (lf 1376286) (lf 8117414157133615890572)) (node (lf 132503030833321) (lf 1925227) (lf 13423370312) (lf 132503030833321)) (node (lf 680003) (lf 140754468831420) (lf 680003) (lf 680003))) (node (node (lf 1220629) (lf 62127843418185) (lf 3252619) (lf 1220629)) (node (lf 10773348923200854310916) (lf 53332690034719) (lf 442403) (lf 10773348923200854310916)) (node (lf 846777897163456660) (lf 110016824868412175078228012) (lf 13422477384) (lf 846777897163456660)) (node (lf 8412634141899923931268) (lf 3350935) (lf 8412634141899923931268) (lf 8412634141899923931268)))) (node (node (node (lf 1204357) (lf 936859236700815496) (lf 3326247) (lf 1204357)) (node (lf 30238247673875) (lf 132505178546321) (lf 13087473688) (lf 30238247673875)) (node (lf 3288703013) (lf 9445746397716005126304) (lf 15302197348) (lf 3288703013)) (node (lf 8389107765) (lf 62129789599792) (lf 15301697636) (lf 8389107765))) (node (node (lf 13221666949) (lf 1679437) (lf 3342661) (lf 13221666949)) (node (lf 13745439023113) (lf 51682885550102) (lf 13087506460) (lf 13745439023113)) (node (lf 7449600047) (lf 56631493189671) (lf 548918) (lf 7449600047)) (node (lf 4228309023) (lf 8389615707) (lf 4228309023) (lf 4228309023))) (node (node (lf 9740205138888510980100) (lf 6375989319) (lf 3277151) (lf 9740205138888510980100)) (node (lf 123705863938193) (lf 15101305051) (lf 1597470) (lf 123705863938193)) (node (lf 3959873587) (lf 1007723) (lf 15033983072) (lf 3959873587)) (node (lf 1613893) (lf 17249050865) (lf 1613893) (lf 1613893))) (node (node (lf 15944596496389) (lf 62128917192777) (lf 85771570872336) (lf 15944596496389)) (node (lf 1368103) (lf 52232909938719) (lf 1597603) (lf 1368103)) (node (lf 34088551858198) (lf 8855504637150434525356) (lf 131954818023496) (lf 34088551858198)) (node (lf 56630687899719) (lf 3260681) (lf 56630687899719) (lf 56630687899719)))) (node (node (node (lf 1335431) (lf 1044949476249731208) (lf 3260715) (lf 1335431)) (node (lf 47830836387863) (lf 5839151123) (lf 125354526933016) (lf 47830836387863)) (node (lf 7315234853) (lf 1876069) (lf 16912810108) (lf 7315234853)) (node (lf 68723570810925) (lf 9445818464107210014896) (lf 876646) (lf 68723570810925))) (node (node (lf 2617434119) (lf 6241755205) (lf 3195211) (lf 2617434119)) (node (lf 1677885448) (lf 6376087635) (lf 125354795368476) (lf 1677885448)) (node (lf 7583703087) (lf 56631426072614) (lf 15033172022) (lf 7583703087)) (node (lf 4161241136) (lf 68727732019293) (lf 4161241136) (lf 4161241136))) (node (node (lf 110511187435657) (lf 16040730831) (lf 3244397) (lf 110511187435657)) (node (lf 417827) (lf 16980386013) (lf 15301640222) (lf 417827)) (node (lf 32988906012708) (lf 68727060930661) (lf 876611) (lf 32988906012708)) (node (lf 11953832472922519257092) (lf 3162371) (lf 11953832472922519257092) (lf 11953832472922519257092))) (node (node (lf 10182728842672787832836) (lf 123709085573321) (lf 98965710602256) (lf 10182728842672787832836)) (node (lf 10847144907794593103878) (lf 15101321435) (lf 15302156388) (lf 10847144907794593103878)) (node (lf 12416614552) (lf 62129856897103) (lf 835670) (lf 12416614552)) (node (lf 56630687883271) (lf 3277077) (lf 56630687883271) (lf 56630687883271)))) (node (node (node (lf 873787397950718084) (lf 1695949) (lf 3211569) (lf 873787397950718084)) (node (lf 30238650327059) (lf 1605780) (lf 131951596797976) (lf 30238650327059)) (node (lf 15906349229) (lf 59380406698020) (lf 12080300084) (lf 15906349229)) (node (lf 139100905971885) (lf 9445818463007429755056) (lf 16108052592) (lf 139100905971885))) (node (node (lf 13355786375) (lf 14832771277) (lf 3342667) (lf 13355786375)) (node (lf 1286173) (lf 53332555816989) (lf 131951865233436) (lf 1286173)) (node (lf 62125695672337) (lf 128108474212521) (lf 1925174) (lf 62125695672337)) (node (lf 491568) (lf 68727664902204) (lf 491568) (lf 491568))) (node (node (lf 1187857) (lf 53331750412361) (lf 3244399) (lf 1187857)) (node (lf 29140078338053) (lf 16980353181) (lf 16107044894) (lf 29140078338053)) (node (lf 101716973625493) (lf 68726792429645) (lf 16107044931) (lf 101716973625493)) (node (lf 13490495621) (lf 3252619) (lf 13490495621) (lf 13490495621))) (node (node (lf 12147925139) (lf 123709085573265) (lf 15771762704) (lf 12147925139)) (node (lf 8560118009301034123400) (lf 53332622934096) (lf 16107462768) (lf 8560118009301034123400)) (node (lf 12685107355) (lf 16175194319) (lf 16912449622) (lf 12685107355)) (node (lf 113263053914246) (lf 3195173) (lf 113263053914246) (lf 113263053914246))))) (node (node (node (node (lf 548871) (lf 43985364631560) (lf 3227943) (lf 548871)) (node (lf 12147925125) (lf 123709085556881) (lf 11275534360) (lf 12147925125)) (node (lf 1532079) (lf 1153045214564942032) (lf 13423149128) (lf 1532079)) (node (lf 68723570860085) (lf 62129856716849) (lf 131956428636256) (lf 68723570860085))) (node (node (lf 4630683653) (lf 1925327) (lf 3227973) (lf 4630683653)) (node (lf 47832447049751) (lf 51682885648454) (lf 98966515908636) (lf 47832447049751)) (node (lf 7449485359) (lf 127558718357668) (lf 15772057652) (lf 7449485359)) (node (lf 4228341815) (lf 811059) (lf 4228341815) (lf 4228341815))) (node (node (lf 40133852209157) (lf 5436465223) (lf 3244381) (lf 40133852209157)) (node (lf 52231030431767) (lf 68725718491165) (lf 12080021534) (lf 52231030431767)) (node (lf 3691421747) (lf 893035) (lf 704579) (lf 3691421747)) (node (lf 811075) (lf 140754468700348) (lf 811075) (lf 811075))) (node (node (lf 15944596496403) (lf 44535388905489) (lf 3187075) (lf 15944596496403)) (node (lf 125906229469349) (lf 53332690001999) (lf 1335350) (lf 125906229469349)) (node (lf 34638307680295) (lf 139104396091621) (lf 123158724870216) (lf 34638307680295)) (node (lf 1630279) (lf 3178761) (lf 1630279) (lf 1630279)))) (node (node (node (lf 1335429) (lf 8560226109437932765320) (lf 3162411) (lf 1335429)) (node (lf 47830433718291) (lf 132506252353681) (lf 109961363914776) (lf 47830433718291)) (node (lf 4094042157) (lf 1153045214564843680) (lf 1376358) (lf 4094042157)) (node (lf 4094009373) (lf 62129655382064) (lf 15772450916) (lf 4094009373))) (node (node (lf 1543577607) (lf 5436448837) (lf 3293511) (lf 1543577607)) (node (lf 1677901844) (lf 6376104027) (lf 109961632350236) (lf 1677901844)) (node (lf 12819226791) (lf 61029808136231) (lf 1597494) (lf 12819226791)) (node (lf 4228243487) (lf 8389615675) (lf 4228243487) (lf 4228243487))) (node (node (lf 92919001325703) (lf 7449862223) (lf 3293535) (lf 92919001325703)) (node (lf 123705863905425) (lf 16980353243) (lf 13422362654) (lf 123705863905425)) (node (lf 3691405331) (lf 1941739) (lf 15301640259) (lf 3691405331)) (node (lf 55530505183301) (lf 17249050849) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 29139004497941) (lf 62127843385361) (lf 9663922192) (lf 29139004497941)) (node (lf 56628540203047) (lf 52232641437727) (lf 13423108168) (lf 56628540203047)) (node (lf 30239925518358) (lf 9298240007368015970476) (lf 138551887888456) (lf 30239925518358)) (node (lf 47833655336967) (lf 3293449) (lf 47833655336967) (lf 47833655336967)))) (node (node (node (lf 1597575) (lf 647245) (lf 3309867) (lf 1597575)) (node (lf 30238247673863) (lf 12470404365078690807826) (lf 10201382936) (lf 30238247673863)) (node (lf 7315365933) (lf 59930162520101) (lf 12080037940) (lf 7315365933)) (node (lf 68723570810909) (lf 8892402629997261095088) (lf 1925222) (lf 68723570810909))) (node (node (lf 4764917767) (lf 7315497029) (lf 3244363) (lf 4764917767)) (node (lf 828750302635278484) (lf 122060556427418) (lf 10469818396) (lf 828750302635278484)) (node (lf 62125695688721) (lf 60480052314150) (lf 15301640246) (lf 62125695688721)) (node (lf 4161241136) (lf 68727731888189) (lf 4161241136) (lf 4161241136))) (node (node (lf 110512261177481) (lf 14966972615) (lf 3309933) (lf 110512261177481)) (node (lf 1351843) (lf 15101304989) (lf 835614) (lf 1351843)) (node (lf 32988906012692) (lf 62129722662989) (lf 1925187) (lf 32988906012692)) (node (lf 11953940561512599404548) (lf 3187075) (lf 11953940561512599404548) (lf 11953940561512599404548))) (node (node (lf 10182836931262867980292) (lf 132505178595529) (lf 9664118800) (lf 10182836931262867980292)) (node (lf 6789194545579406164104) (lf 15101321423) (lf 1335398) (lf 6789194545579406164104)) (node (lf 4228358203) (lf 62129856897071) (lf 876630) (lf 4228358203)) (node (lf 98530627489893313900199942) (lf 3293461) (lf 98530627489893313900199942) (lf 98530627489893313900199942)))) (node (node (node (lf 1409359877) (lf 1679555) (lf 3244337) (lf 1409359877)) (node (lf 47830836371475) (lf 14765555860) (lf 138548666662936) (lf 47830836371475)) (node (lf 15906218125) (lf 55531914428452) (lf 123157382692916) (lf 15906218125)) (node (lf 139100905971869) (lf 1007715) (lf 16912449643) (lf 139100905971869))) (node (node (lf 13356032135) (lf 14832738501) (lf 3178833) (lf 13356032135)) (node (lf 103914654638235) (lf 68725718605853) (lf 138548935098396) (lf 103914654638235)) (node (lf 7583703057) (lf 132506789159081) (lf 16107044918) (lf 7583703057)) (node (lf 1597507) (lf 68727664771132) (lf 1597507) (lf 1597507))) (node (node (lf 1204243) (lf 62127843434569) (lf 3285391) (lf 1204243)) (node (lf 55528894341157) (lf 9298167940976811278492) (lf 16912449566) (lf 55528894341157)) (node (lf 103366442524820) (lf 68726792429613) (lf 16107724912) (lf 103366442524820)) (node (lf 125907571875973) (lf 3260675) (lf 125907571875973) (lf 125907571875973))) (node (node (lf 10537345173) (lf 123709085556937) (lf 138548129792016) (lf 10537345173)) (node (lf 483373) (lf 6510329948) (lf 16912769148) (lf 483373)) (node (lf 1548349) (lf 16175194287) (lf 125359358771296) (lf 1548349)) (node (lf 1646665) (lf 3227941) (lf 1646665) (lf 1646665))))) (node (node (node (node (lf 9518817198302440767492) (lf 43985364615176) (lf 3260711) (lf 9518817198302440767492)) (node (lf 6641530511650192507012) (lf 132506252353737) (lf 98966247473176) (lf 6641530511650192507012)) (node (lf 1532067) (lf 1013431976714698912) (lf 1376342) (lf 1532067)) (node (lf 4094074925) (lf 62129789829200) (lf 138553498501216) (lf 4094074925))) (node (node (lf 4630814725) (lf 1794243) (lf 3260741) (lf 4630814725)) (node (lf 47832446984199) (lf 51682885648406) (lf 10469425180) (lf 47832446984199)) (node (lf 4228243495) (lf 129757741613220) (lf 131953475846196) (lf 4228243495)) (node (lf 4228341791) (lf 679987) (lf 4228341791) (lf 4228341791))) (node (node (lf 40133852274697) (lf 6376005711) (lf 3277149) (lf 40133852274697)) (node (lf 88521223381137) (lf 12839366271999406604316) (lf 442398) (lf 88521223381137)) (node (lf 3959857203) (lf 909419) (lf 1597526) (lf 3959857203)) (node (lf 1614019) (lf 139104060407996) (lf 1614019) (lf 1614019))) (node (node (lf 29138736029715) (lf 62128917192781) (lf 3219847) (lf 29138736029715)) (node (lf 125906229436549) (lf 53332690001951) (lf 548899) (lf 125906229436549)) (node (lf 34638307581975) (lf 139104396091597) (lf 13422649416) (lf 34638307581975)) (node (lf 47834058006599) (lf 3211529) (lf 47834058006599) (lf 47834058006599)))) (node (node (node (lf 1597573) (lf 1044945627757707400) (lf 3195179) (lf 1597573)) (node (lf 17044108140551) (lf 8855446076609906966672) (lf 10201251864) (lf 17044108140551)) (node (lf 7315267629) (lf 1153045214430625952) (lf 1925288) (lf 7315267629)) (node (lf 8389107757) (lf 132507057660081) (lf 131956697071716) (lf 8389107757))) (node (node (lf 2617319431) (lf 6241787981) (lf 3342663) (lf 2617319431)) (node (lf 13745371906056) (lf 6241869907) (lf 10469687324) (lf 13745371906056)) (node (lf 1450033) (lf 60480052543558) (lf 13422362678) (lf 1450033)) (node (lf 11732412989545260630046) (lf 13946297033705294348346) (lf 11732412989545260630046) (lf 11732412989545260630046))) (node (node (lf 110511187370119) (lf 14027448519) (lf 3318163) (lf 110511187370119)) (node (lf 303139) (lf 14832853149) (lf 704542) (lf 303139)) (node (lf 1482805) (lf 1958123) (lf 15302418532) (lf 1482805)) (node (lf 42336097181701) (lf 17248952545) (lf 42336097181701) (lf 42336097181701))) (node (node (lf 29138736029701) (lf 62128917192721) (lf 10939924496) (lf 29138736029701)) (node (lf 56628540137479) (lf 12913153249393756454942) (lf 1335382) (lf 56628540137479)) (node (lf 34088551759894) (lf 9298226494919463764140) (lf 15033172054) (lf 34088551759894)) (node (lf 56629748359175) (lf 3326217) (lf 56629748359175) (lf 56629748359175)))) (node (node (node (lf 1335443) (lf 647235) (lf 3326251) (lf 1335443)) (node (lf 47830433718279) (lf 1802436) (lf 10201423896) (lf 47830433718279)) (node (lf 15906250925) (lf 59930162274341) (lf 13087703092) (lf 15906250925)) (node (lf 103916399665309) (lf 9445818464107209818288) (lf 16912449638) (lf 103916399665309))) (node (node (lf 4765048839) (lf 7315628109) (lf 3260747) (lf 4765048839)) (node (lf 828750302635262088) (lf 1810525) (lf 10469859356) (lf 828750302635262088)) (node (lf 3288702993) (lf 132506789388489) (lf 835638) (lf 3288702993)) (node (lf 507964) (lf 68726792364093) (lf 507964) (lf 507964))) (node (node (lf 110512261243017) (lf 16040714439) (lf 3342701) (lf 110512261243017)) (node (lf 1368227) (lf 16980353229) (lf 876574) (lf 1368227)) (node (lf 29140413874196) (lf 68727060930637) (lf 1597547) (lf 29140413874196)) (node (lf 13758963909) (lf 3195139) (lf 13758963909) (lf 13758963909))) (node (node (lf 10268876947) (lf 114912858284177) (lf 9664225296) (lf 10268876947)) (node (lf 8560118009301034123428) (lf 1843297) (lf 1335403) (lf 8560118009301034123428)) (node (lf 8254906427) (lf 13503521126143666798638) (lf 1925206) (lf 8254906427)) (node (lf 98531217785703672605851654) (lf 3326229) (lf 98531217785703672605851654) (lf 98531217785703672605851654)))) (node (node (node (lf 2483101701) (lf 1794253) (lf 3277119) (lf 2483101701)) (node (lf 47832446984211) (lf 14765555860) (lf 10469228572) (lf 47832446984211)) (node (lf 1433647) (lf 59380406452260) (lf 125356405981236) (lf 1433647)) (node (lf 851282596235411612) (lf 1007699) (lf 16913358972) (lf 851282596235411612))) (node (node (lf 1122313) (lf 15906480325) (lf 3277139) (lf 1122313)) (node (lf 103914654638229) (lf 68725987057741) (lf 286750) (lf 103914654638229)) (node (lf 11216124826914795126800) (lf 131957033566408) (lf 16912449590) (lf 11216124826914795126800)) (node (lf 565315) (lf 68726725247036) (lf 565315) (lf 565315))) (node (node (lf 1543675923) (lf 62128917192783) (lf 3309935) (lf 1543675923)) (node (lf 55528894275589) (lf 1826911) (lf 1376419) (lf 55528894275589)) (node (lf 101167217803412) (lf 110016382146554406048989228) (lf 16912449603) (lf 101167217803412)) (node (lf 15369609413) (lf 3293443) (lf 15369609413) (lf 15369609413))) (node (node (lf 10268876933) (lf 132505178579145) (lf 85772107743256) (lf 10268876933)) (node (lf 876591) (lf 6510329936) (lf 12080971828) (lf 876591)) (node (lf 4094124085) (lf 1974385) (lf 15033221216) (lf 4094124085)) (node (lf 44535120453641) (lf 3309861) (lf 44535120453641) (lf 44535120453641))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6da1d7c34b075d 0x7ac15245a38356 0x169e17382aa8b4b 0x16a619983a502d9) (w 0x78a2d5c1eb0555 0xa5c14c83650056 0x11c058402b8782 0x16be1d0816a8b5b)) (q (w 0x5aa2d8c3a7054d 0x16d605285b3828a 0x16de0c4806d02a9 0x101a2d3c0930b4d) (w 0xc44197440788ba 0x16ee04082988b73 0xa5a2dec4670865 0xf341e245bf83ae))) (q (q (w 0x170e04084a48b83 0xc3a2e2c1d7053d 0x5140ab45c7850e 0xadc1a883c68b93) (w 0x173604085148b97 0x86420a844f0871 0xf8c20b45cf8202 0xe9418e44178202)) (q (w 0x174e0ce83c48ba3 0xa622e1c07d0b85 0x5c428045d585b6 0xb6c2e945d78a2a) (w 0x176606484d08ba7 0x170220ac4150201 0x132c00d45db85a6 0x6240aa44cb8982)))) (q (q (q (w 0x5522efc1450bbb 0x4bc0dd45e1828a 0x96401f82128bc7 0x179e2d184808bcb) (w 0xc922f4c13d0375 0xe841de45eb83b2 0x17be13582fe8bdb 0x11622f8c1ab0901)) (q (w 0x8022f9c2190b7a 0x6440dd45f58396 0x17e60a281688bef 0x1c208846307b1) (w 0xc9408c836c8bf7 0x66c08441198642 0x17f615b829c8337 0x8020cdc1990335))) (q (q (w 0x5140a945ff84d6 0x180e1ce831a8c03 0x15e21f0c3e307c1 0x9ac18043e386a6) (w 0xe6408b83908c0b 0x6ea08bc39106de 0x5140b6436f8316 0x181e1ac83ba8723)) (q (w 0xc02304c0930161 0xf64003460b84b2 0x8d41dc43d987b6 0x17ee2fd810087b7) (w 0xc62208c4110201 0x10d410c460d873a 0x183e01f80b2886b 0xf4e1ea83d3000d))))) (q (q (q (q (w 0x2c21eac0990551 0x18c0564611812a 0x18560d5816e8c27 0x2ca30bc093098d) (w 0xe9c0b6461980de 0xc9230dc0990552 0xb9c263461d83c2 0x17b62f681548c3f)) (q (w 0x1312310c06d0165 0xe840aa46238b46 0x189e0d581b88c4b 0xd4c1dc4629827a) (w 0xd640c983ba8c57 0x8642de84488c5b 0x15c05b45bd85e2 0x18c605282aa8c5f))) (q (q (w 0xa7a319c39f0549 0x6ac26846358396 0x18e62d184d08c6f 0xcba31dc3a50635) (w 0x18fe154863d8746 0xcc2320c26d0409 0xe8c19946438622 0x191e040815e8c8b)) (q (w 0x572324c3530775 0x9b4103464b8102 0x193632282a884db 0xa6a327c3650785) (w 0xf8400346518102 0x194e0f582a887c3 0xcca181c303016d 0x195e0f586558622)))) (q (q (q (w 0x129a32cc2d30531 0x7ea32dc53f0322 0x71c0f141fb8392 0xdae1a6836a83c7) (w 0x3a21b6c34d06d9 0xd141b140e981aa 0xd861a2836086c7 0x3c21afc34506bd)) (q (w 0x34407940f181a2 0xa560e1829481e7 0x7d20eac1bf03a9 0x7040fb41f58382) (w 0x38606780e083ef 0x74a1bbc34706ed 0xd1c1bc41d3837e 0x33e06780e286f3))) (q (q (w 0xaa071c0a50c29 0xb0c17e402b844e 0xf7e1ef80068c2b 0x1a1ebc3d7000d) (w 0x1034080400787ba 0x1036207810087bb 0x862080c4130201 0x10cc10c440f8862)) (q (w 0x10c621b82188827 0x862219c4390431 0x10fc14a42198876 0xebe23483ae852b) (w 0x103a1eec46507b9 0x119c1fd440f88ca 0x10de233844287f7 0x10321ebc46707ad)))))) (q (q (q (q (q (w 0x119c209440d88ce 0xfa623183e88827 0x10121fec46307f9 0x118c212440588c6) (w 0xfae22e83ea884b 0x1a213c45d084d 0x1174080400788ba 0x10c622e84308203)) (q (w 0xfd21f6c44f07d9 0x113c21443f5889e 0x10b6227842c8853 0xf7a21cc44f0899) (w 0x113c21943df889e 0x100621084008867 0xfba205c4210815 0x10841fb43ef8842))) (q (q (w 0x10862ac801a87ef 0x6a110c2210035 0x155c00d41c7838e 0x6f60de801a8877) (w 0x6a0e4c1c90035 0x89c00d421d843a 0x10fe281801a844f 0x6a221c54f0035)) (q (w 0x158400d444d8a86 0x11762ae801a889f 0x6a231c5470035 0x154400d44658a5a) (w 0x11a6245801a88cf 0x6a245c54b0035 0x11e400d45038a2e 0x6e255801a88f3)))) (q (q (q (w 0x8a200cc0190451 0x3c11444ab89d6 0x5600a8228801f 0x1082114c4f90955) (w 0x13dc21d442189f2 0x6f627481bc8877 0x110a21fc4df087d 0x13b4226444389e6)) (q (w 0x113e27e844e889b 0x118a22ec4fb08b9 0x1394232446389de 0x119e27a846688cb) (w 0x122a234c48308d1 0x1384281448b89e2 0x11be23784788957 0xaa00dc4a10035))) (q (q (w 0x6ac2da402b843e 0x6240c584bc843f 0x5240a385fa88f3 0xcdc0ec82128943) (w 0x2940b544eb850e 0xbd400a44ed8356 0x46c1e244f985e6 0x57a281c36b09f7)) (q (w 0x6240dd451781ca 0x150e19e82108a5b 0x8d42e74547850e 0xc6c18e8345021e) (w 0xa4c0f683d88a97 0x8e22a7c2a70556 0xb140e6805904ca 0xbac219405986b6))))) (q (q (q (q (w 0x644252423985da 0x140c1e042658316 0xbd413c83048a07 0x13340d5852e8aa3) (w 0xa5c11f85028aaf 0x168a2acc2d30782 0xe741dc455d8322 0x9ac10345618636)) (q (w 0x197e13383008cbb 0x862330c08b07b1 0xe32331c25f04ce 0xbf22e5c3010b96) (w 0x11541b142e385c6 0x5340b543638866 0x5aa333c08b0ccb 0x1c1f94669874e))) (q (q (w 0xb6c0418298800f 0x19ae0fc820a87e7 0xf7a2dfc2d70b7d 0xd1c1c3466d80ca) (w 0x254330466f868a 0x19861a98318812b 0xd141a583bb0b39 0x19ce03182988ce3)) (q (w 0xea233ac34b0771 0xeb41de46778296 0x103c22883608cf3 0x19ee1a2810f0462) (w 0x10f233ec3dd0831 0xd82138c271081e 0xf842154361821e 0x10f60df802503a6)))) (q (q (q (w 0xcca33fc3490635 0x4840b74681874a 0xd1433a46838246 0x1a1608683be8ceb) (w 0xee2343c1830cf1 0x1a261ad822d0c1a 0x1d218ac3150751 0xd41994007800e)) (q (w 0x4940908642806b 0x1a2e188831a80eb 0x92c346c24d065d 0xd601980348d1f) (w 0x74a20ec3d90839 0xc4418c4691845a 0x8cc11b831e8d27 0x111c03282c88d2b))) (q (q (w 0x1a5e21a843107b2 0xd141b0841708ad 0x115e11b831886c3 0x83234cc3110069) (w 0x5f40db420d8516 0x19fe1a2867e8d37 0xeea18ac3b30629 0x69c0db43b38c1a)) (q (w 0x54221460d8306 0x1a1234ec00f0032 0xd2418c4685821e 0xf2c1e2469f868a) (w 0x10cc22a835e8d43 0x3c00a846288ab 0xbfa351c5770032 0x107c0d746a584b6))))))) (q (q (q (q (q (q (w 0x60c0d281b6835f 0x1a9e0e88202883f 0x78a354c3110639 0x1ec14c829b047a) (w 0x3c0f1423d8016 0xbc615682f08d57 0x6a356c2690601 0x6da042c083010a)) (q (w 0x1ec04246af8322 0x1ac603d829a810b 0xf02359c37b022d 0x6e235ac36705ae) (w 0x1d40dc46b78d06 0x1a360f4868c8d73 0x1aee0e6835b0631 0x1af604881ab02d5))) (q (q (w 0xbfa35fc1e90401 0x19f409f468f8d1e 0x1b0601f80f88cfb 0x1b0e0d480ed02d1) (w 0x254362c0ef02d9 0x25620a841107be 0x9261248245065d 0x11641bb468f8d1e)) (q (w 0x6fc10085408d8f 0x4dc0dd45418382 0xba617482fe8d93 0xef2365c11301c1) (w 0x62c1dd46cd873e 0x1b4617382fc8d9f 0xa7a12ac25503f5 0xd941e046d385a6)))) (q (q (q (w 0x62c1a983b28dab 0x1b6613783008daf 0x1b6e1b981e9065d 0xe605a8039016d) (w 0x169205ac2e705f5 0xb9c17f46458c8a 0x23404b83e08dbb 0x1b7e21a82190a9e)) (q (w 0x9b2370c1d9052d 0x11c320426d808e 0xae417082fc8c83 0x63c34281ba8dc7) (w 0x34406981688d0b 0x34e03680ac81a3 0x132615480a50991 0x17fa372c2870609))) (q (q (w 0x13222ffc1bf0382 0xc2a264c1c30382 0x58a185c3d1051a 0x6da373c17101ca) (w 0x132429546e98316 0x964183452b8a8a 0x70c0e082a88dd7 0xdec17a83c88ddb)) (q (w 0x6fc0e082028ddf 0x1bce0ec829a8de3 0xca237ac3fd019d 0x5142db46f783b2) (w 0x1be60c581528b6f 0x1bee0e181c10549 0x1bf618782590401 0x55237fc1d90641))))) (q (q (q (q (w 0x1f42ea470180c6 0x1c1603e82988e07 0xa7a2a0c2590a81 0xbcc15a470783b2) (w 0x94412983c8856b 0x181e0c7860684a7 0x139e2a984e70cf9 0xc0233ec0630bc1)) (q (w 0x84a2f2c0b30bca 0x6240db4709850e 0x1c3603b86f28e17 0x1c3e1b283cb0781) (w 0xa5a388c12906ed 0xf341e0471385a6 0xc641a8871585a6 0x12238bc1c5037e))) (q (q (w 0x9e435943ed87da 0x5b2359c3cf0436 0x17c2fd47198b62 0x5a4361816d034a) (w 0x95c01d81fa82d3 0x3c22fdc2090426 0x1c6e19783330252 0x98c1dc82330401)) (q (w 0x64234471d86ae 0x1c7e24c800f002a 0x1c86139827d0029 0x552391c5b102d5) (w 0x64c1de44a18942 0x1bd637a84108e4b 0x64c0a98113077d 0x5b401b82a88e4f)))) (q (q (q (w 0x4bc0dc4729814e 0xa2614482128e57 0x138c06881ab097d 0x12fe0be83c681a3) (w 0xe340dd82b706a2 0x138e09e826f0602 0xdda14ac4310529 0x944187472d8be6)) (q (w 0x1cbe11782c884a3 0xaa2a8c3cf0aa1 0x894359402b859a 0x15661e68558844b) (w 0x1a221b1c34506c5 0x1ac3364689845e 0x10940e9406b81a2 0x37c0ab466d886a))) (q (q (w 0xa4c04682a88d67 0x139c20e473183d6 0xcba20ec0d1027e 0x1cce18884e783d6) (w 0x1a7239ac099015d 0xbc078469d8b1a 0x1ce604682a68e6f 0x103c1e982e10522)) (q (w 0x1cee06881d30846 0x1cf6209844905dd 0xc622fac5f5053d 0xd561d181cd06aa) (w 0x1cfe04f814d02d9 0x8021bcc12906f1 0x78c14e474183d6 0x1d0e17384d883c7)))))) (q (q (q (q (q (w 0x180e1a986030c91 0xc2218fc353063d 0x4a41c5425184a2 0x43c1b147458242) (w 0x8f21b1c3870716 0xa9a28bc07b0a2e 0x7da3a3c09305d6 0x8bc17e41f7885e)) (q (w 0x3442a5442f85fe 0xf4e06883d28a97 0xf821ebc0d107ad 0x3441ec43e181a2) (w 0xf7e06883de87b3 0x105a20ac0d10829 0x344208441781a2 0xf7606883dc8823))) (q (q (w 0x402206c0d10819 0x3442a7410181a2 0x173e06885ce8a9f 0x1a5a21ec0d10879) (w 0x344003469781a2 0xd860688360800f 0x1b7a04ac0d10129 0x3440b446df81a2)) (q (w 0x128606884a082d3 0xe6a068c0d10de9 0x3ca1cdc12f04b2 0x111a37ac3df0812) (w 0x1d2639784318862 0x3c23a5c3df0829 0x17c01a83df0812 0x9c409b85ce8e9b)))) (q (q (q (w 0x12c1e983e4826f 0x1d461ef83fe8e9f 0x10140784753819e 0x5424540f18822) (w 0x1d562c18019001e 0x30a3abc3e10431 0xb1a08ec11d0236 0x1d4a3acc40f0882)) (q (w 0x1d4e0a981550046 0x25c00f810b0941 0x1d6e05680b302b2 0x10d23aec0dd02a5) (w 0xa7a3afc2e505c2 0x5aa3b0c1db00fe 0x1bfa3b1c1450132 0xb4c1e046ff869a))) (q (q (w 0xd661ac85ce8ecb 0x15a43b3c33b0dfd 0xf840fb47698b56 0x5b41d383d483ef) (w 0x1db61a683c08ed7 0x7223b7c09f054d 0x19a41ea477180ee 0x13b426c47738132)) (q (w 0x14ec0d584d88eeb 0x1de609781b90eef 0x19123bdc18b0369 0x29c326464583d6) (w 0x105c230464d83e6 0x3640a9477d86ee 0x1e061ba85ce8eff 0x173a39dc0270e75))))) (q (q (q (q (w 0xf7c20447838272 0x20c2fa47858e36 0xe9c2d245f58ad2 0x8140f585768f0f) (w 0x15a412c847b008e 0x1e2e03380948f13 0x1b2c18c478d80de 0x51c0a9478f863a)) (q (w 0x15dc339875a8f23 0x62c0dd81b70246 0x1d6e24c85550686 0x17d62bb81eb0be9) (w 0x149416184b903fa 0x96418082b70eb6 0x1de41a6834f072a 0xadc3ad47938b36))) (q (q (w 0x1b8c209475b8602 0x1ccc094837708b2 0x1aec34785770cae 0xd0c19c858d0622) (w 0x1e4c287859b0aaa 0xf7422847938b2a 0x1e4c1e7858288a3 0x26438d47938b36)) (q (w 0x1e5618886990546 0xc7418c80670d95 0x7402081d307c2 0x15dc3ca80b1015a) (w 0x10d41ff8409084a 0xc4434784330432 0xae415f86ff0b1a 0x15541a1830105fe)))) (q (q (q (w 0x160c23d85950ad2 0xe5412c82870516 0x1de41a6834f067a 0x1e4c2cd850f0ad2) (w 0xa343c441d38932 0xe5c2878595067a 0xd341a787790726 0x17d4292428b8b36)) (q (w 0xadc16184b90eb6 0x165414585830602 0x964287833d0ad2 0xd3c0e98393072e) (w 0x12642cd8779069a 0x81c119830083a7 0xf2c2cd428b84c2 0x167a146c1d30b3e))) (q (q (w 0xd3414681d30eca 0xc0415b876c863b 0xe5c12c831d0b06 0x1de41a6834f051a) (w 0x74e0e9859f0b36 0x9840e684570601 0x10c1eb841a851b 0x1c5218ec13f008a)) (q (w 0xab41dc434f869a 0xadc25f43938756 0xbfc15c8662872f 0x25c1f0445785fa) (w 0x6141dd447b811a 0xd3c2c144bf875a 0x74003459b8b3e 0x62c0c880310526)))))))) (q (q (q (q (q (q (q (w 0x6ec15582a7015a 0x155426c86090126 0xf622fac4990b36 0x2b40188293003a) (w 0x24c20882ab054e 0xd0c26c86090c1a 0x4e42cd84990aaa 0x15dc2fa81d30266)) (q (w 0xe2c08783868beb 0xcbc01b873a8d97 0x1a2c18886430632 0x6da321c5550686) (w 0x17d41a682fd072e 0x190a1a6c7770b3e 0x16341a983b9057e 0x17bc3b4832d03e2))) (q (q (w 0xaac153839f0b2a 0xd3428780990e32 0x14ec0e985f50932 0xbc3b5432d8aee) (w 0xcb21a6c0990062 0x15dc2cd83978e86 0x15541a1873c8b37 0x190e20684028beb)) (q (w 0x1d9c2b486530b29 0xacc1c983530b1a 0x74c2cd832d0a1e 0x92c126863e83a7) (w 0xace0d585f50b2a 0x6dc3338191000d 0x63c364804a8ad3 0xf5c20683eb0e62)))) (q (q (q (w 0x85417784490896 0x6940d482b30b2a 0xd340e985690356 0x26405680b1003a) (w 0xcb42aa83430a76 0x74e2bb859b0932 0x5cc0c5877f01e9 0x5b405880eb007e)) (q (w 0x53c29d81450132 0x12643bc857703a6 0x3ca07ac59b0a1e 0xe5c07a41738c86) (w 0x74e04080f58aee 0x32426c855d0971 0x145c210421581ea 0xe405b862f00a2))) (q (q (w 0x14ec10a850f02e2 0x3d41a7859f03a6 0x5143ba40398b06 0x15dc01c85250a76) (w 0x2942d884ec8073 0x173a0e9c2e701eb 0xafc356421585c2 0xe40e984d88567)) (q (w 0x4ac1c540398a76 0xd0e05383d8865b 0x1ca1a7c1a50821 0x19321c5c3d307e2) (w 0x4ac198439781de 0xe42bb43eb824e 0xfc604980ac8073 0xaa2210c0a707c1))))) (q (q (q (q (w 0x126623d83e103e6 0xeea158c2b10751 0xeb41dd44b986ba 0x143e1c3859889b3) (w 0x56228bc32b0751 0x12e2292c18701ba 0xa1c10444b9831e 0x1556179871e8a77)) (q (w 0xea22b4c18309b1 0x11b22bbc34b0692 0x6143c840cd819a 0x69c0d684108b07) (w 0x5de0bb83a88b1b 0x147c294870f0a4d 0x166e36a853c8b2b 0x19922cfc09f0551))) (q (q (w 0xda407445f5813e 0x42601c810881d3 0x45a08cc0390231 0xe40cd41178072) (w 0x3e01c800e8337 0x6200ac0390029 0xe427c40198072 0x18be01c86aa89f3)) (q (w 0x19da01cc0390e41 0x3c2554643875a 0x19960d484148c9b 0xf1c120811d06d5) (w 0x3c00c8464823b 0x11d4185853c8483 0x30e08e80c28617 0x1c2208ec1450e51)))) (q (q (q (w 0x193223ac057067a 0x10fa33bc019002a 0x1c6a355c00f0032 0x62c1df46ad806a) (w 0x1bfe1d081528dab 0x1c260bf81870829 0xef238cc1910945 0x15c2a3471f8dfe)) (q (w 0x7b60f682a88a8f 0xf22390c0d502bd 0x29c0f6473b86e2 0x17662ec849e83db) (w 0x1d0e24f80c708d9 0x422020c0410161 0x34a3adc1410286 0xfe406747678126))) (q (q (w 0x100c188871a8ed3 0x6400a801a8ed7 0xcf41cc476d801e 0x61c3ae4775850e) (w 0x1aae00a86aa8ebb 0x6e2120c0150481 0x3ca3bbc1a90266 0x1cfc2fa8779824e)) (q (w 0x1e4608981528f13 0x2b23c9c22f0401 0xce419147958132 0x3b4198479786ca) (w 0xd623cdc3750f33 0x1d1437a435986ae 0x3ec09683c88e8b 0x6640cd875b06fa)))))) (q (q (q (q (q (w 0xcca096c17102ba 0x11441af4199805e 0x11461ec858c8793 0x173a3adc283061d) (w 0x7c43ab479d81ba 0x3bc3a5475783e6 0x55c0c380ce8f3f 0x69433247a182aa)) (q (w 0x1e8e00f81588ccb 0xc923d2c0a5054d 0xc92074c32101d2 0x11320eec1dd01ce) (w 0x1e9e00c800f002a 0x131230bc0990c2d 0x5e40cf47a98356 0x1eae099870882f3))) (q (q (w 0x10f23c0c3730f01 0x43c1b047ad8466 0x1d1e148874686c3 0xd620fbc1c103ed) (w 0x7043ab4359868a 0x1d5e1a387808383 0x572001c0030f11 0x20c0ae478182e2)) (q (w 0x1d440704789833a 0x1e5e07287968ea3 0xbcc27c80190c99 0x105a3d7c2f50c9b) (w 0x5723d8c1390266 0x66c1e247b38336 0x126c02b856a8f6b 0x1ee60ff82fe8f6f)))) (q (q (q (w 0x14940ac80df0941 0x1eee36e84808a4b 0xf023dec17d0789 0x1eac0dc44fb89f6) (w 0x24c26247ab836e 0x44c085838c8f7f 0x1f0e0be85c08f83 0x1052080c101035d)) (q (w 0x17420c0c181031a 0x63606f86b303a2 0x1eea0d7c14702a9 0x76414445d184d6) (w 0xa4c2bb840c8513 0x5d407986f50806 0x49c00f834d0222 0x1d8c0b687350bc2))) (q (q (w 0x26429581450b92 0x5d61f884d081e7 0x61c0ac810b0375 0x1eee27684d08e6b) (w 0x1f160a284ed0901 0xaaa3e3c1870bc1 0x1f26053816d006e 0x8a400a8019038d)) (q (w 0xa723e5c1e103be 0x2ac376462f8c5e 0x8b410146f18de2 0x1f3e0bd819e8f9b) (w 0xe2a3e8c291054d 0x28c2a7438b8a56 0xa4c3b747d387b2 0x69416085ce8edf))))) (q (q (q (q (w 0x42c17282e10246 0x17bc0dd81b70602 0x9ac0a2818902a6 0x1f5e09e84708fab) (w 0x122a3ecc06907bd 0x131a03bc07700fe 0x12c23edc49f0bbe 0x18c03e85e10312)) (q (w 0x8a40e387128fbb 0xa0c00a800f0032 0x171c18782510056 0x1342114c3d105a6) (w 0x1c4359430f8b6a 0x1f8616682968fbf 0x17523f1c06d0f29 0xe8c15247e580c6))) (q (q (w 0x554011874c8fcf 0xe9c1d180a502a6 0x7ac32285a50556 0x1fae10f84c28fd3) (w 0x13323f6c3a70ca5 0x6404347ef83a6 0x87c26847f1801e 0xbcc372802a8fe7)) (q (w 0xb4c2a847f585a6 0xd9c3fa86ab0fef 0xe943dd47658eca 0x20414e81cb0632) (w 0x184e30986588f77 0x14ca3fac2910b49 0x1fe628e87f38fe6 0x14cc1e083510f75)))) (q (q (q (w 0x6ca3ddc57d0ff2 0x3641d2814b0a96 0x1e040af84ed02fa 0x1ecc08f872305d6) (w 0x1e060d580a502e2 0x1fe404084d10a66 0x1eec16687550486 0x1ad42be84f10a92)) (q (w 0x26433980ac8f77 0x5d2339c4910a66 0x10523fcc51d00da 0xe940a5854b0216) (w 0x6ac35e87470366 0x152408f818109a2 0x15fa121c2430b02 0xd440b080d90d16))) (q (q (w 0x1ac121819b0786 0x2b403180b1069a 0x13c429980990a92 0xb3416b87548337) (w 0xf041b3862e8487 0x5f433e83678056 0x1dc21e0c2d30bb6 0x1d840eb865909f2)) (q (w 0xf0e372854708ea 0x1ad42aa447585a6 0xb4c1e086e508ea 0x67c0bd82b48783) (w 0x1ad42e084fb0cee 0xb4c24382290192 0x1ad412043c18782 0xf0424483c30056))))))) (q (q (q (q (q (q (w 0xd341ef402b85a6 0x18221e0c06700de 0x131c297830b008e 0xad40bd819f017a) (w 0x13ec2e0837f05e6 0xac35a824105a6 0xbcc05f87f0817b 0xb4c35a85c10cb2)) (q (w 0x2c03d81e2817f 0x11a2005c2b50172 0x1ee03184cb07e2 0x18bc00a80190102) (w 0x174c35a800b001e 0x2e16987b5020a 0x2e6169808106cd 0x504005837d0ee9))) (q (q (w 0x1052005c2d30f6a 0x2c40d481a50782 0x2643b1875d015a 0xb4c2dd4105828a) (w 0x16ec38187ce82f7 0x67e16985c1056a 0x5e20f1c1c7052d 0xc1406482530b76)) (q (w 0xa720bcc2f504a2 0x184a120c5e100c6 0x68c39d42518132 0x94e04c87730c7e) (w 0xf1414c817d0e01 0xc1610f84d4856b 0xc2e05287ed09d9 0x26412982df0555)))) (q (q (q (w 0xd9e0e984c284a7 0xc021e0c11f0301 0xf1613083c38582 0x1e721b3c3670a01) (w 0x11d6188868b0d1e 0x13ee26981d30a69 0x18e22a5c3670a11 0xe2a2aac53302fa)) (q (w 0x20414e46138ede 0x6dc09c86648c5f 0x99c1e146398376 0x153c04e87d28cb3) (w 0xb2621882c88a9f 0xb6c06144318d2a 0x1bec3b784208187 0x10842d887c88843))) (q (q (w 0x10863b786fb07c2 0x16c61b981f10b71 0x30a33ec2930551 0xa7a063c07d018e) (w 0x1c3c26d469580fa 0xe8c35682aa8d6b 0xbf235ec5a503d6 0x1b8239dc2e10576)) (q (w 0xd1c3964761856e 0x3b41d1829109ce 0x198a322c6450b4a 0x1dc617f82fd0576) (w 0x177a0c6c0710319 0x74c26a45df80e2 0xdfc295825b0c8a 0x1052322c2ff085e))))) (q (q (q (q (w 0x6941ef87530d3e 0x1eb401181230216 0x17840a981bb036e 0x1f243de879d828a) (w 0xadc3b7852b028a 0x16ec26247ad85fa 0x19143d681d30f9f 0x1eca322c2fd056e)) (q (w 0xf2c32247ad82e2 0x48c3f485368c8b 0x1f4e0c4852d036e 0xa4420184370e5d) (w 0x1f4c29b85a50d7a 0xbfc322852b0762 0x1914263443785fa 0x1af429b4437886e))) (q (q (w 0x14ac29c8435080a 0x14542e984a68d7b 0x96c1e586bd0576 0x10dc17f82fd085e) (w 0x14e423a44378c8a 0xc6223ac52b0a6a 0x28c1d18525087a 0x91415582a5013a)) (q (w 0x13ec23a8593026e 0x14ac1d881a706c2 0x1cec21782ff06fe 0x6240db852d0246) (w 0x19142638645086e 0x1a7c06f8690813b 0xc44347840f0cfe 0x1cbc2208447084e)))) (q (q (q (w 0x14bc02b85428147 0x28c14882a503ca 0xbf429583670762 0x14dc17f8259085e) (w 0x27432284370a6a 0xe6419e852e813b 0x1ecc0a083cb06fa 0x96428a80810e42)) (q (w 0xd9c04e85d705fe 0x127a04ec4370c8a 0x74c26d40a38e0a 0x28a1b0c09d0bde) (w 0x5143e4879d0312 0x1dbc17e82b70a56 0x18e21b0c1d306c2 0x5c421987b30782))) (q (q (w 0x1304262825f0102 0x1cec29584db09ae 0xdf621782ff06ce 0x2740e983610146) (w 0x14f2051c2fd056e 0x14e42e743618bde 0x69c29e825f0272 0x62429681b70246)) (q (w 0xadc14c43998a56 0xe642e682fd0783 0xbfc051842f0e76 0x1f4253409d813a) (w 0x131a1ccc2fd0782 0x2760518399013a 0x17bc15b81d30d69 0x1c3a051c09d05fa)))))) (q (q (q (q (q (w 0xd8404e82fd056e 0xcec10940a38146 0x1edc2b581d906c3 0x15c1b043998152) (w 0x177c210436183b2 0x1c3c1cc837d0ee2 0xadc1b0856703a6 0xd9c17f82fd04b2)) (q (w 0xdf6051809d0a56 0x1d2414887a50999 0x159c387839904be 0x10bc12c82b706c2) (w 0xd9c1d882ff05fa 0x9dc3b643998a56 0x7641b082810fc2 0xe62140c4ad08d6))) (q (q (w 0xdf6051809d06fa 0xdf412c83610a5d 0xd9c04e80a305fe 0x28e04f8342813b) (w 0xc44076828d0e59 0x135c26a86570e66 0xb9c17082e509a6 0x1ccc2c9428d86fe)) (q (w 0x14ac1464343868e 0xfb431c428d813a 0xa2c1aa817d023a 0xb2403e80c301be) (w 0xc0424f87430862 0x136c13587d509c6 0x14ac1d884d309ae 0xb9c17082e50152)))) (q (q (q (w 0x143a061c28d013a 0x1eb2145c345068e 0xd5626284c10102 0xdf620981290d8d) (w 0xd0e1a187330cae 0x10cc0c0c1810c71 0x47c24f83c50733 0x136c1aa81710f12)) (q (w 0xf0629584c509ae 0xb8417380c3051a 0x30e1b3809d05ca 0x5f4180839b0375) (w 0x1c3c1e5864f056e 0xd9c146c33906ca 0x840ea439b8186 0x5b21f6c2050402))) (q (q (w 0xfb415181eb06f2 0x104c212845906c6 0x9ac17082e50ebe 0x8040f584d48547) (w 0xa8c13583010466 0xc4c17384d709b6 0x5141cd852b0762 0xf02151c09d0186)) (q (w 0xd9c06182a3051a 0x27417382e105ca 0x30c30f809c8187 0xfb4212875e8187) (w 0xc0410082330547 0xf64051867c86c7 0x8040e881cd0ebe 0x167a1bcc1eb072e))))) (q (q (q (q (w 0xe5c1c5839b8526 0xe6c1eb43c183d6 0x814010804907ce 0x14ac0f583970402) (w 0xad61e582b48093 0x62416084330c71 0xb04381849e8583 0xc0415b82b509b6)) (q (w 0x51417082e50a56 0xe6e04e82e709ae 0x127c18c867b0a59 0x84c16d83110396) (w 0xdfc19e82b509aa 0xb84172852b0762 0x27417384cd00ae 0xad612c83670186))) (q (q (w 0x5f40c480c7093d 0x99c23684330c72 0xe6c15a84db09c6 0xb84172852b09a6) (w 0x27417384d7028a 0xa0403e8706818f 0xc0427182c1056e 0xd84146825909b6)) (q (w 0xd9c26684d7018e 0xb9c17082e50a56 0x4b2063c0c3013a 0x131402b833d0102) (w 0x4b61e584cd0982 0x47c24f86590731 0xd5426d81710f12 0x4b429584d7098a)))) (q (q (q (w 0xb8417282df06ce 0x31c061809d05ce 0x27604e82e7098e 0x30e037806707c1) (w 0x1d7c17f81ff0555 0xaec34b40c7878a 0xbf421782ab048a 0x9a41e1412d85fe)) (q (w 0x31c025812d0ebe 0x1941ec83d707ce 0xe5c3a540c7803a 0x1a40d481a50216) (w 0x6dc0a98497092a 0x177c0c487e30bc2 0x4b60a2852b0a5a 0x7ac295837906c5))) (q (q (w 0x99e0e9848083ff 0xa443974269813a 0xa0617f82fd054e 0xd1c1bb826b03fd) (w 0x7fe17281eb0c7e 0xddc31f82a10a2d 0xebc0ff874f09c6 0x110414082e505c2)) (q (w 0xf5c1e983df08b2 0x6a40d2834d0dea 0x2c40b6806f00ce 0x9a404c80ad0ec6) (w 0x4b40a2852b0762 0x135c063412d813a 0x174a0ffc0b10762 0x131426d849f0796))))))))) (q (q (q (q (q (q (q (q (w 0xd340e9852b03fe 0x9a404c80ad0162 0x9ac33741ff825a 0x7403280c70e9e) (w 0x13141f9849e80cb 0xd340ff84e300ca 0x9a404c80ad0162 0x4b40e9852b0762)) (q (w 0x27604e848900cb 0x1d1c2d381f10e91 0xec429c84c70ece 0x10bc37d809d00ca) (w 0x1a096c2ff05fa 0x7401880c70526 0x2c405682a70556 0x148c3df80c78df6))) (q (q (w 0x4b604e812d0762 0x4b609680650a6d 0x4b41738065098d 0x53c30b80c6825b) (w 0x14e404e83b1025a 0x3640b0409d80ca 0x31e1e383510d16 0x196032861f0139)) (q (w 0x5204ec33b0bd5 0x83c12781fb0b7e 0x76402b83610fc2 0xf4c2a983dc825b) (w 0x52404b80cf07f2 0x1cd40ac8123028e 0x6ec0db8155015a 0x2ca0a4c18900da)))) (q (q (q (w 0x62403681490f46 0x14241e887648293 0x38c26841ff80ca 0x93e032850881c7) (w 0x9a627f87eb0a01 0x5ec24282530a01 0x93c134850503d6 0x5ee286824f079a)) (q (w 0x7fc03285590a11 0x19428482d30dc2 0xe941f5417b82f6 0x84c01d820883ff) (w 0x94e1f884d4849f 0x1eea134c6690ca5 0x18e2140c3cb00ca 0x177c2f0806907be))) (q (q (w 0x1f742ea84b10312 0x1342146c5850b02 0xa3428e80810f02 0xa042c285b109e2) (w 0xe5c0bd852b0922 0x14ca140c0650afa 0x1b12140c28100ca 0x199420883df0146)) (q (w 0x1a40db828d834a 0x17643ed81890bbe 0x1d7436184ed09ae 0x2e426242a1828a) (w 0x2e61e881ab0fee 0xb4c05c87bd036d 0xb7c31840b987a2 0x151c37287cf03ca))))) (q (q (q (q (w 0x8a406482a10172 0x1564169806507a2 0x2e6140852b02f6 0x1c2c3fb800b0b29) (w 0x32425984d30356 0xec41bf83d10452 0x2e42ac84f305a6 0xaa05cc28102f6)) (q (w 0x2a015c3d10fee 0x1d42005c3d10fee 0x1a4c0da810b004e 0x17041a8817d0d16) (w 0x17c42fa82d30e2a 0xe5c05c84930f8a 0xaa05cc2810a56 0xa040bd84e50016))) (q (q (w 0x1564140402b8172 0x66c3fc402b8056 0x19cc16d82430962 0x1942be80a90796) (w 0x9d413f800e8173 0xac12880b88337 0x1b9405f85c6836b 0x6d4272800b017a)) (q (w 0xf443fb82d30152 0x2e0bd802b0172 0x1ce205cc0450d4d 0x41429940bd8526) (w 0x60205fc5810a92 0x31a082c0ad00d6 0x31e16d819d0106 0x60604c83970209)))) (q (q (q (w 0x147406384b10a66 0x152418883eb017e 0x12c205fc0650b02 0x1d8c0c0851d018e) (w 0x16042a483110f36 0x1cc43c240c780ca 0x31c299419d83d6 0x2fe0328585017e)) (q (w 0x31e005802b04a2 0x1d1c0d387830375 0x14f42d884c70a72 0x1704281817d0456) (w 0xfac38b82d3079a 0x2c05f80c70622 0x1a6c2e040c78056 0xac00580bf05a6))) (q (q (w 0x90429a40bf818e 0x15f416985c102fa 0x60429a40c780ca 0x174c3da84b3023e) (w 0xdac11f80c70a3e 0x1c541e685c10236 0x13cc2c5858f05a6 0x19405f857d0a9a)) (q (w 0x18da005c02b0016 0xae032853300ca 0xac2998065061d 0x1f2c369402b80ca) (w 0x17041e68179033e 0x120438a836905a6 0x17040be85e100c6 0x31e0d580bf85a6)))))) (q (q (q (q (q (w 0x5e40cf87cb0e25 0xda416985c1079a 0x47e244811b8e2a 0x31e015800b018e) (w 0x31c08f85b5017d 0xcd2015c00b0056 0x58a05fc63f02ce 0x39404081710aaa)) (q (w 0x2c01584910a3a 0x46c015c06502f6 0x5f42f340c78016 0x31c24482d30b82) (w 0x1f941f8402b8056 0xc4c0a484b109a2 0xfcc25840c780ca 0xe5c30d80ed020a))) (q (q (w 0x1942c085490132 0x2742b2410583d6 0x1e5c2c28533020a 0x194063851d01ca) (w 0xb4c1e6859a813b 0x4161d1819c818f 0x112c10284070e6d 0xccc39e82ef04c6)) (q (w 0x16ac32983a30522 0x1b84266411b83d6 0x73c0228202823f 0x606169811e82f3) (w 0x1cf4224817907ad 0xa441a3824d05de 0x14ac31f82ab0356 0x2641cb826907aa)))) (q (q (q (w 0x4120bcc73103d6 0x194c02180450386 0x46a082c0930c12 0x70c1a3837506e6) (w 0x185c0f586530c7e 0x1940bc80c7020a 0x1f0c2d140c7813a 0x274063818105a6)) (q (w 0x606383852e8237 0x60403183f1023d 0x27416980c70236 0x2e015817b0016) (w 0x17040be85a309a9 0x194005857f05a6 0x1342005c00b0a6e 0x17c1c5402b8c4e))) (q (q (w 0x2762e8849a80cb 0x31e2cc826b0515 0x46e1a48347065d 0xd2c1a286cf0b39) (w 0x31e0638566823f 0x5ee1a2834b0d9d 0x1b3a0c0c21f09b9 0xaf41c5419f86a2)) (q (w 0x6d629583d9086a 0x161c2c884eb0ad9 0x92412387e6839f 0x8ae00584ee8453) (w 0x8fe058801d0159 0x7ce07781f30c35 0x90634286870821 0x2dc266805308d9))))) (q (q (q (q (w 0x90e15c821880a7 0x2c401780310665 0x4cc13842518d32 0xbc3a541318262) (w 0x5bc11f80b10296 0x98e33386b702d6 0x5f40c885c302b9 0x67c1944269829e)) (q (w 0x5640aa80d90742 0x1d841de419f8316 0xa06005851a84e3 0x582145c6c109bd) (w 0x62c0c884e10b86 0xa92150c0d502fa 0x1e4a15ac291055a 0xadc1df42bb8466))) (q (q (w 0xcf422e42bd853e 0x9c4221864909be 0x20425581550742 0x4c006801700c6) (w 0x117419e843e84e3 0xadc38384430c92 0x4c0068017077a 0x119427684c08583)) (q (w 0xe8400680170026 0x13f415082710582 0x178c07c42718016 0xa8406b84df00ae) (w 0x9c406a800b09fa 0xb0606a832284e3 0xe5412c828b0409 0x6ec06b80d5025e)))) (q (q (q (w 0x7ac1a8835308ba 0x13f439983710542 0x3400b80130016 0x102405186ac81af) (w 0xa941268433086a 0x7441cf83ab0ca6 0x1aec06b86930776 0x13dc27483110e66)) (q (w 0x2c27e82a103d6 0x139c1be83328147 0xeac15d824906fe 0xefc100836d073a) (w 0xd440e581df0776 0x28c27982c1064a 0x13dc27480d50206 0x2c27e82a103d6))) (q (q (w 0xfb41c281ba8147 0x103c22f842306ee 0xa94094824d0866 0xeac15d84e70666) (w 0xeec1df839d073e 0x13f40f584f709d2 0xce421f40d78016 0x132a0e8c38108ba)) (q (w 0xbe43ac86af018a 0xe8c1de82a5056a 0x13a4197863f073a 0x804114823109ee) (w 0x35c1a883270396 0x13f427980d50542 0x3400b80130016 0x72c10081d103d6))))))) (q (q (q (q (q (q (w 0x13cc06b8351064e 0x13f415081eb01aa 0x9c422680a30016 0x4c006801709ea) (w 0xad41a140d78906 0xeac1a141d1877a 0x7ac274822903a2 0x13f418886bb0542)) (q (w 0x5c432341d18016 0x136420a428b81aa 0x1a418b80dd07be 0x80401083c10c02) (w 0xd0414584ab0a4a 0xdfc0e88205005e 0x7ac0518313067e 0x4a427482a109ee))) (q (q (w 0x113406b87330cae 0x13f424184f504e2 0x4c00680170016 0xaa414983d68583) (w 0xb0439b874d0806 0xbc14584ab0a4a 0x74410282010042 0xd0419f812906fe)) (q (w 0xc4c18887330cae 0x7ac15080a301ae 0x2c27e8271089a 0x3400b84f709d2) (w 0x8624184f50026 0xbe0e583170579 0x1302051c2490d7d 0x5c23140d78b46)))) (q (q (q (w 0x860108013001a 0x118a0e8c1950035 0x18ec35942718016 0xb5414f428b81be) (w 0x41c11581a08543 0xfc426041038206 0x584031808108d2 0x5c00680d50206)) (q (w 0x5c00984630026 0x35c2324103801a 0x20c0b0817d01af 0x4c006801701aa) (w 0x62c06b40d58206 0x5c009800b09fa 0x3406a84ab001a 0x4c2318013002e))) (q (q (w 0x78c006c017001a 0x5e36884ca8027 0x2343a740d5856e 0xc4405980ad04a2) (w 0x119c14581bd00b6 0x1a8c005844f06a6 0x34113821d0442 0x4ec17285ce80b7)) (q (w 0xe3417f82b9026a 0x35e13786d90566 0x18b40c980dd0dfd 0x35c02d846e8207) (w 0x12fc0de843b0eaa 0x87411086a306a6 0x1d5a02dc00d044e 0xe1c06e83ab058a))))) (q (q (q (q (w 0x1a2c25f8649077e 0xa3a06bc19506a6 0x41e104820f00aa 0x11a419d805b0885) (w 0x2c22782dd00fa 0x7240e3837f020e 0x88411387a70d46 0x4c21f800d043a)) (q (w 0x35c221405b80c6 0x82c10782590676 0x113c00d808700ae 0xa6c02d871305aa) (w 0x1e9c0e481c7037a 0x884009843f029e 0x119c0068227043a 0xb0c042829c80b7))) (q (q (w 0xfc42654085856e 0x1ec14d40d780c6 0x16c25581c70ca2 0x89c10e82210d46) (w 0x35414b405b801a 0x88435181c70eaa 0x1ee0068227043a 0x132a06ac2f702f1)) (q (w 0x1a8c23380d5020a 0x34113821d0442 0x1ee03d846900b6 0x35614883930549) (w 0x10941f681eb08cd 0xee417d83570ebe 0x113c0de843b0c56 0x87411086a30016)))) (q (q (q (w 0x16c135800d044e 0xb0c34a876c820b 0x113c0e38105056e 0x87411086a30016) (w 0x41603d800d044e 0xadc16a81d10779 0x1d5432884ab0026 0x2c22781c7020a)) (q (w 0x89c10e82210d46 0xc9a009c07b001a 0xd441a9869d0efe 0x71c00d8195077e) (w 0x884351800b089e 0xe840068227043a 0xb9c26541058026 0x1a8c02d826b05f6))) (q (q (w 0x34113821d0442 0x16c150875480b7 0x8840e3810500fa 0x1ec0068227043a) (w 0x16c32884aa80b7 0x16e006807b038e 0x1c0400681c70bfa 0xadc1da862f0956)) (q (w 0x1ec00983a100b6 0x874351800b089e 0x3411381c70442 0x16e1cf82a88027) (w 0xf5a03dc07f0535 0x1d40d9407f80ce 0x1a082c31107d6 0x41e29585f50ec6)))))) (q (q (q (q (q (w 0x4d618883eb0d71 0x10c0ce413b8b9e 0xafc180419d808a 0x18020d9c2610343) (w 0xb9415541d18316 0x16e4094877c83c7 0x1d6a115c3110666 0x43c0dd426f85a2)) (q (w 0x10c3084115822a 0x25c020813e8517 0x105420683df0836 0x1060dd81b70246) (w 0x32e16a80cb060d 0x8b40ea429b85be 0x1ee0ed807a83ab 0xa820edc2cf0531))) (q (q (w 0xb5414c422d80fa 0x86c11182dc853b 0xa1413d86768437 0xa861688676850b) (w 0x129409ec13d0bed 0x2404342bd88e6 0x9e414186768013 0xa0e132862284f3)) (q (w 0xf62160c0bb0b85 0xc3e02282ef8086 0xb4c28e82b70c15 0x2d605a84c4862f) (w 0x100c3bc43198a3a 0x2d2191c16d02d6 0xb2c13c40b584b2 0x99613285a284f3)))) (q (q (q (w 0x2d615b80b50a35 0xb5416582850579 0xc5c29480b50a3a 0x149c13c8318816b) (w 0x146c15b8259016a 0x14540e984c4816b 0xa16140852884f3 0xc2215ec0350d89)) (q (w 0x22184c30d016a 0xbbc21a40098022 0xbbe18780b08023 0x6dc0dc810d04c5) (w 0xc3612d82e8821b 0x1d2a150c2cb0541 0x1d6188807504a2 0x8a203fc06f00fd))) (q (q (w 0x7c2e44229848a 0x12ba18bc61900de 0x1ab218cc48f00da 0xc9e15582a50746) (w 0x114219fc00b0a25 0xf621a0c089011e 0xf721a4c089011e 0x157a1aac1ad034e)) (q (w 0x18740e343638016 0x4c22e4367864a 0x39e1b380e706d3 0x1aaa1b3c7cb0641) (w 0x84a1b5c2cb05a2 0x173a1b6c1d704fe 0x6dc1df81230462 0x8c634286870376))))) (q (q (q (q (w 0xdc632a87110b71 0x5bc11f8037020d 0x41e04c87730f2a 0x153a0b7c1e703c5) (w 0x6a435b41e38df6 0x4dc07f813086f3 0x4c633a824081ff 0x98a09bc6750461)) (q (w 0x3c1b44231831e 0xeac15683bc8483 0xdf6085831a84c7 0xcd21c0c0790531) (w 0x80a1c2c1270256 0x199a1c9c20503aa 0xf4c0a5806102ee 0x44c3c783f907ba))) (q (q (w 0xc4435486930046 0xe5616586e082ef 0x192a146c6c30519 0x14fc0b885a302fa) (w 0x1d7c3b8439989ba 0xebe16585ba8737 0x6821ccc3990a25 0xb9417082190cc6)) (q (w 0x1f405b41a188ae 0xc3c3e68204876b 0xddc22c845b0826 0x9bc3d783088773) (w 0xf3c372426f879e 0x73434482068613 0xf063d48514840f 0x86208bc257022d)))) (q (q (q (w 0x4dc18042578452 0xcd209bc2c30322 0xe140dc8121024a 0xf0e031860e866b) (w 0x2f41e2c23f0381 0xf2e17385a70126 0xf721e6c0930555 0x9e428e43d18352)) (q (w 0x9be13782798a36 0x32426282650509 0x9be13c851504de 0x8c62d180910461) (w 0x9e417b81790a31 0xa1628d85150a42 0x17ec37281d70c99 0xa841428287067a))) (q (q (w 0x13fc137848706f6 0x1dd2150c279079e 0x9bc24382850e56 0x9e41e783c109fe) (w 0x2d414c426f8542 0x14a41418514816b 0xa1605a807d0502 0x146c3ca80630169)) (q (w 0x2d628a8285090e 0x14a428a80cb0505 0x2d605a82790502 0x2d416f80f50989) (w 0x131205ac51b0a2a 0x9bc29385150c52 0xf6a05ac0b508e6 0xbd435140f58466)))))))) (q (q (q (q (q (q (q (w 0x22c04a423385e6 0x256012866c8117 0x1cc2fa81a9069d 0x33c1ff83fd07ea) (w 0x61433c426f8046 0x5b4093879e84f3 0x1712093c1450b66 0xa0e040828185a2)) (q (w 0x7da142c1f90411 0x10bc12280310796 0xb9c37185a705fe 0x16820fbc23f0162) (w 0xb541c042a18016 0xd3e089815885bf 0x15ca1bdc3990939 0x2c2b743818016))) (q (q (w 0xf5e00585708783 0xf6e0aa80670ea5 0x105a1f3c3a10d9d 0xf9c0aa43eb831e) (w 0x17821fac18b07e7 0xb843e844078316 0x103e0c585a28813 0x1994053802307bd)) (q (w 0x1cfc0a981550eba 0x51429585f902da 0xecc0178602814f 0x20405a441386a6) (w 0xe2e161838a8103 0xab617f82ad0591 0x144a164c2db095d 0x5412042db8e32)))) (q (q (q (w 0x7b400342418032 0x7b629583a7029a 0x902041c0830169 0x90216bc2cd05ae) (w 0x103c267427d84fa 0xc8e03f8322881f 0x10860c987910775 0x10d21e8c1a507a1)) (q (w 0x1ca41ec875306b6 0xe7c1d5806900e2 0x1c9c1de85e1077e 0x18ca038c145032a) (w 0x65403883bd048a 0x21604280b4848b 0x7da196c6830659 0x2ba05ec0bd0126))) (q (q (w 0x10520fbc04500de 0xb9c05e406b80d6 0x130c16d85a2817b 0x8c60d582308847) (w 0xec416d818b0105 0x109e0d581b7084b 0x1a92218c2b70bd9 0xb0c2f6443785ca)) (q (w 0x10fe251843d8316 0x1672220c2b905f9 0x42c37f44478016 0x61c08a81bb0d9e) (w 0x3e40ad80fa822b 0x57e0af80b482b7 0x2d20b0c1610169 0x53c043416382c6))))) (q (q (q (q (w 0x5c60b880b4810f 0x2d20cbc1970169 0x16ec05a40e581ca 0x112e32880b48893) (w 0x2d211ec23d0169 0x57405a44518dce 0x115e32380b482bb 0x2d2074c14f01d1)) (q (w 0x9a405a41dd83ba 0x116632580b484d3 0x2d222dc6b10169 0x53c00440e781ce) (w 0x53e0a782648013 0x2d2132c3af0169 0xdec05a43998732 0xa0e14180b486f7))) (q (q (w 0x1c205ac15b0169 0x91417d40718586 0xef41a5807105ca 0x1c60ca852b0586) (w 0x5820adc27304f9 0xec0734197832e 0x39e22d82090426 0x17b20c1c18307d5)) (q (w 0x43c1be4245832a 0x9ce00584dc821f 0x62c0c482c90af5 0x1b3c11b835e84fb) (w 0xca211bc18b077a 0x84a164c33b01ca 0x133a0cdc3370336 0xf443b442fb8b46)))) (q (q (q (w 0x4a409585f88653 0xeb41a980d08257 0x3461de8727077e 0x1144298817d0b45) (w 0xd2e28384cf0102 0x1bca160c2c1016d 0x2c283435f80fa 0xa3e11d828f0436)) (q (w 0x15bc257843d0af5 0x168436c847c86fb 0x7e416b8509087e 0x7e615b828f0416) (w 0xb4401c866b0481 0x13c37081d9072a 0xe603d870d06d2 0x127a105c2770cd5))) (q (q (w 0xbf417384dd087a 0x9de0c585ec8483 0xb5c1be82410a11 0xadc03181f90416) (w 0x8ec08c41f9809e 0x7e419d812d06c2 0xda401c86f30896 0xd7c370807b0e1a)) (q (w 0x13c0e4403983b2 0x12c208cc2130412 0xb3418081cf048a 0x7f4189804f002a) (w 0xadc379806306be 0xa1c370823b04b2 0x1ec19b811904ea 0x112c01c800d0e1a)))))) (q (q (q (q (q (w 0x15c074404f83b2 0x724113820f05ba 0x46411d8287009e 0x1b8403d8039066e) (w 0x34386844b06be 0xd941b3403983b2 0x1884248404f85ba 0x96414383010962)) (q (w 0x7641078209007e 0x1ee15b83370072 0x2c074c21b03f5 0x123a08cc2f700f6) (w 0x76408c83190bca 0x46615b83370072 0x1ea096c2d30781 0x1ee08c812d01d2))) (q (q (w 0x1ec27583c30de5 0xa601486f280f7 0x1bcc24e8063033d 0xe40ec812d00f6) (w 0x10c203dc119066e 0x1bca074c19500da 0xa5c01c807b0012 0x9d4142400983b2)) (q (w 0x1794245407b802a 0x1bcc031807908d2 0x1ec16a82b70072 0x2437082d9059e) (w 0x66a03cc1d9066e 0x1b8416780790052 0x1bca004c1d90012 0x13a014c0090106)))) (q (q (q (w 0x8841048297050e 0xcdc00681c9043a 0xa40ec800908b6 0x1ec13f824e8053) (w 0x240ee81d90052 0xc042484029866e 0x9641808508809f 0x89c12782b7072a)) (q (w 0x116c006833703ba 0xa40ec8009052e 0xb241c780b480f3 0x93c01d803d00f2) (w 0x116c00681dd044e 0xcdc00480290de6 0x2cc027403b83b2 0xec107803f04b2))) (q (q (w 0x1bcc03183950072 0x89c1278297056e 0x116c00681dd0052 0x260ec83370012) (w 0xa629c80bd098d 0xa9201dc7470795 0xb941b981f10c7a 0x2c2118500807b)) (q (w 0xbd4065404f8a0e 0x1bba027c27b009e 0x6dc28881a3079e 0x2c25182db027a) (w 0x13c2388507067e 0x142c0ec850480f3 0x3640e5831f04da 0x5f42128161053e))))) (q (q (q (q (w 0xcfc24285e906de 0x14143a0850c80f7 0x72c183825902b6 0x1f5c03d822d0192) (w 0xb5417a85510a22 0x141c027847100f2 0xdac14c404f8446 0x130c213850080f3)) (q (w 0x141c19f804f00f2 0x91c30a404f8a96 0xef41d58301026e 0x13c28340798586) (w 0x54c0898388809f 0x3c203dc1870272 0x5fc0d740b5806e 0x44e12e83868197))) (q (q (w 0x4662fc80330b65 0xbea096c3a10e4d 0x4de2ed817d0016 0xa340b382930ca5) (w 0x66e0db81618a56 0x13a072c0e5009d 0x1f414e404d809a 0x38e07580e28347)) (q (w 0x464032c02300c9 0x2c25741cf8b66 0xd6c07a869283bb 0x7e6005853081eb) (w 0x71a105c22f0eb1 0x8fc36f41c7801a 0x84e04982e70e8e 0x113a10dc339009d)))) (q (q (q (w 0xcf4027421d84e2 0x56e143815a8443 0x9a2111c3450791 0xd1422a42278316) (w 0x2560df80948477 0x9420a7c0bb029d 0x50c02741bf8622 0x90619d804e8287)) (q (w 0x13a0a0c141009d 0x15c027405580aa 0x146028804e80af 0x13a0b8c171009d) (w 0x3ec02740f781ee 0x13e07c804e81f7 0xb8a07cc3470771 0x39419242458572))) (q (q (w 0x88402a820c848f 0x15c110820e841b 0x94610d8324841f 0x1be2010c0a90041) (w 0x9a61a8825987ce 0x7240e3820f06d1 0x9c60c5821c84db 0xeac2e7802f0145)) (q (w 0x10ec0de83a90c86 0x28e10e83110d76 0x186030838b0d99 0x18403180dd0145) (w 0xaf42f0860101be 0x8740548311028a 0x184095879880c3 0x9b4226846504e2))))))) (q (q (q (q (q (q (w 0x118a030c3110916 0x1840428017802e 0x186245821d038e 0x94419080d904d1) (w 0x8740e383690436 0xbdc0308466810b 0x4fa030c0850886 0x78c20c823900b2)) (q (w 0x45420a841107ba 0x1abc0d681a70376 0x6f40c684630996 0x21422180130876) (w 0x874116801b032a 0x83c22680610916 0xda401081c70392 0x91a010c1c70896))) (q (q (w 0x3a414f40598436 0x71c10e80870036 0xa7a00dc02108d2 0x71c00d82d501ae) (w 0x6e231802108d2 0x5e00d80170915 0x132c05e830d0425 0x10ec0de8017057e)) (q (w 0x118c10e802108d2 0xd0a00bc01b0916 0xf5415582910d1a 0x6e18881eb0132) (w 0xdc4148849908c1 0x18639881eb0686 0x6c0ce82050492 0x6f40f586bb0172)))) (q (q (q (w 0x11a423383110026 0x6e231821d0042 0x11a423187470995 0x3d41e240858042) (w 0xe841d3814d07aa 0x87423380850876 0x8423484630132 0xacc04a8176810f)) (q (w 0x14ec237848b0f2a 0x6f40f281f1041a 0x88400b81c70876 0x6c0428369089a) (w 0x21c0b680ed072e 0x8423484670132 0xdc200dc463043a 0xaac12680f50be6))) (q (q (w 0x26400d863f00b6 0x214009843b037a 0x874010846908ce 0x164221846508c6) (w 0x4e1b481c7002e 0xdc0f581f70de9 0x2bc00f8156802f 0x504084401b80de)) (q (w 0x88410840218286 0x10ac1c9403780ae 0x40411c841480b3 0x21e1b98112810b) (w 0x2641ea832b0721 0x2c24e40958746 0x2be01180ce8147 0x6140a3858302aa))))) (q (q (q (q (w 0x20206bc3fb081a 0x104c32480630c4a 0x3a62ee84b081bf 0x5c411e80e502bd) (w 0x18c03e80e881db 0x3d60b8816281d3 0x9601380250b91 0xa9a084c185035d)) (q (w 0x54a089c2a90496 0xbc0ea412b8d02 0xf8410282030856 0x1742bf839703d6) (w 0x15c02885650026 0x1524027803f009a 0x3640a280e90316 0x5c40e884070046))) (q (q (w 0xbe1e085870a66 0x15fc053875d0335 0x88410d85650afa 0x7442038023005e) (w 0x16040b8818b028a 0xbe1e085870a66 0x134202ec16502c1 0x8842b2857f0616)) (q (w 0x74407640e98a66 0x14406c80770026 0x3ec07b804d00ae 0xf042c3802f01d2) (w 0xbe29980e30a66 0xbc097802b0a65 0x169406281b68057 0x5c40af402f8ca6)))) (q (q (q (w 0x1fcc026c08101ca 0x161406f80518afa 0x1de1e085870056 0x15840e582b70d29) (w 0x12c407a80d9063e 0x5f40c581910102 0x1614028835300ee 0xae1e085870056)) (q (w 0xc6a028c731061d 0x18203bc35d01ba 0x1aec05c82050452 0x18618881eb033a) (w 0x6400a800f0025 0x1eaa009c2f3001f 0xe943d0401587be 0xae015856e8033))) (q (q (w 0x5205cc7b10431 0x43200ac52b0cce 0x24629581ab0122 0x31606783fd08a5) (w 0xac2045c7350115 0x1141a040dd855e 0x6ec05980ad0272 0xd0417740e3836e)) (q (w 0x454033806f0822 0x38e07181a7035a 0xa4436786db06b1 0xbc0d3839f0746) (w 0x139a074c1eb070a 0xe8c3bd86cf0706 0x3a601780e9073e 0x1352062c0c5046d)))))) (q (q (q (q (q (w 0x3c2076c5930122 0xbb407c40f58252 0xf343a3863f066a 0x3de39881eb0126) (w 0x7bc05080ef0b51 0x7c00e85c881df 0xba2012c0250cba 0x23c02540fb84be)) (q (w 0x2cc0ac80ad003e 0x1cdc018812a803f 0xd2403a80b1019e 0x7c033806f07be) (w 0x10541f483fd080a 0x17a409181a70b1a 0x69409c878a803f 0x5140db81bb0bc2))) (q (q (w 0xfd203ac3170eee 0x962086c1090446 0x163411183fd019e 0x160a095c1150c1a) (w 0x4ac08083ad018a 0x4fc159810d00de 0x6dc09180d70836 0x3160c581150376)) (q (w 0x17743ef87d90cc9 0x1b5206bc189036e 0x8bc01d410d86b6 0x40201dc6dd0da2) (w 0x4ae084815503fe 0x101c0e8811504dd 0x6fc0fa871a825f 0x32416041398622)))) (q (q (q (w 0x1d1209fc05702e2 0x506295802504d6 0x160c0848353015d 0x4cc20084170ad2) (w 0x62c0dd81a1022a 0x101400183d8815f 0x6cc3af85ee8007 0x62c07181b68287)) (q (w 0xe7c08e817281c7 0x40c32480a7097e 0x1be4194818b06a6 0x24426e40a7828a) (w 0xafc32f4103893a 0x57e0e781d0823b 0x514361808b0159 0x11e023831c8117))) (q (q (w 0x101a0b0c09109a1 0x38c263415f82be 0x5860b0853282c7 0x1141ef87090941) (w 0x2b4059808f0112 0x64403c408f8e6a 0x17840bf808a80f3 0x42c332408b862e)) (q (w 0x39410d804e82cb 0x15b411884cc809f 0x19c00841738a5e 0x91407d80b1023a) (w 0x582008c1f7015a 0x4640a041618b02 0x173a08cc6670bf2 0x13420bbc7590e4e))))) (q (q (q (q (w 0xab4180418981c6 0x5ce2958172832b 0x3f607e823b097d 0x19c1a080470161) (w 0x48c047811500de 0x11e0c5836f036e 0x40a0cdc3f70855 0x15c1b641af8b3a)) (q (w 0x3407341bd8442 0x36006802081cf 0x86050809b07b1 0x2ca04dc2d1001d) (w 0xc22050c30f0186 0x15c1da41c785aa 0x11ec1ec839a8393 0x23632c8097011a))) (q (q (w 0x5462b08151077d 0xcca0e7c47b00b1 0xbe415141d58252 0xb84172834283cb) (w 0x1234004849283e3 0x82412781fa83eb 0x7fe021820483f7 0x5c0ff41ef83de)) (q (w 0x19c0b6832d0282 0x51408c80f30132 0x17fc1c0853f0af6 0x114046401784d6) (w 0x17fc03680d30166 0x17fc07184ce811b 0x17fc05781fd018e 0x5e00b81fd018e)))) (q (q (q (w 0x6cc21b821309b5 0x16842bc85990ab6 0x5e00b85790016 0x12f2057c3810b2d) (w 0x6c42e540d383ba 0x9403a801502fa 0x7bc2ff85310af6 0xaec0ca401584d6)) (q (w 0x17fc0f5803d011a 0x31c00a860504d6 0x15e200ac01703fa 0x10d200ac0150542) (w 0x3ec04482190142 0x181415c81b30022 0xe941db83da8023 0x1b6c04386cb0b72))) (q (q (w 0x442de81e906e6 0x6cc2f786050572 0x9ac0f781fd018e 0x50a008c5790a8a) (w 0x17fc135820500a2 0x7ac2d384db03d6 0x7f406380150022 0xa2c1914011802e)) (q (w 0x560a280f30132 0x161c2a485810311 0x4600885850782 0x44248809d091d) (w 0x23 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,119989651124392437494104068),(3,19949194611137382822494212),(4,16175112393),(5,2072663),(6,16174760113),(7,14631420108),(8,1080987066072375349),(9,123710025089228),(10,30830818462440929790173209),(12,10773348953438497701892),(13,238718269719232517),(15,10323037393353323545023769135733658907186232025113),(16,14647012062339440762884),(18,4169401049958079438853),(20,4612122915424830930969),(21,15033639008),(23,3800421137436625043487),(26,56631425687559),(27,1085481872896082073),(28,15369576601),(29,3911173667720196775961),(32,18611342091828325623268568280858771460),(35,309518863655332821028336558105),(36,31133049948873632765902864),(38,15369183284),(39,8892362064610836152372),(41,55616491349508640773226512),(42,13490069641),(43,13490135177),(44,15052993564246603268100),(45,67625804152854),(46,2150190459931999938285000047517700),(48,2535578530158825217407878577963033),(50,1365185175439756402694),(53,2150098843603384418175927833501702),(56,4612122915423690072093),(59,563005485335617581),(60,68725986836509),(61,508967234589573165),(63,14499438108649850052614),(64,10268876852),(65,10537312308),(66,17614197988487021086148540720000385068),(67,508966138433626185),(69,32040334546334672830537748),(71,262465353659917519061812191252),(72,58277807513625),(74,3800475183379724541977),(77,123709890969806),(81,83571205922840),(83,170159960956097677719944466603690227499012),(87,1015910),(90,32039153918684608174850087),(92,279806488733480985624857493553),(94,37782843009597785577349145),(95,4058747614811174461495),(97,15089733919008555704326),(98,309518863655454435260773081113),(101,3959857172),(102,1013398437112299536),(103,1315106069726666756),(104,20771479608895618989079653222183116804),(105,10469998620),(106,563009333156831302),(107,2150185501824318115961698687098886),(110,53882311630898),(111,689119470048550972),(112,1315079681447600132),(113,309519165886787724685630234649),(114,15369281588),(115,72544109497566629081940020),(116,2535581006038387216280121032220703),(118,6845554713),(119,463910897484816391),(120,32038674285319895036256262),(122,33551602465288054177587206),(123,33853723370342105244491801),(124,18611443511307611374461214762048102418),(126,2535578529251724983796537707946037),(127,18611342099260499994968271632409772081),(128,32038858770779428822024222),(129,1134990677303443511),(130,56631627317295),(131,391847256132911129),(132,68723436593172),(134,563005484933161013),(135,55531914272813),(137,47834259382294),(138,8389042221),(139,5192920853160968408155732638793927),(141,7181492294),(142,68727060832333),(143,16912310325),(147,17614360195764928077464281604348329988),(149,20771337624591988479486703129273286676),(150,563017579560869933),(151,309517050045305514547529089048),(152,217711691661358),(154,6913040431),(155,16980385847),(156,6612793470667110846540488922021913),(157,2150190464163867563800249042944044),(158,68727060275217),(159,1013420427614298164),(164,450407795049865241),(167,562980193548099613),(168,4612172462718655569941),(173,123709689569481),(174,103366442254388),(175,4611965271844411637784),(176,15033171993),(177,309519165886787724685697523737),(178,14905446627756126642213),(180,17614360195764021198591594200123359236),(183,436896997912944662),(184,12416393268),(185,1135017064374272025),(186,1008859098927800340),(187,1393940870584299983679428142381370126870364188),(188,3800461672582050406425),(189,8389484597),(192,1134975281657208885),(193,1842040974185308206),(198,454903698095841285),(203,842263300809064500),(204,463924642386616327),(205,2662677),(206,255045269985431162929767718921),(207,8560320682276428357652),(208,123315045795675641727344706),(209,15100780697),(215,138548666662967),(217,68725986926665),(218,20771337599837721755763337266649415684),(222,132504910110873),(223,56631627030535),(224,262474421489161483201370275844),(227,1085491220154228893),(228,905324690909929625),(231,2028456383997481747951180197199876),(232,68723168157732),(233,53332152868895),(234,499956190064197679),(237,14698127508),(241,14647138180724011819012),(242,17614299425299583524083711711071748162),(246,215423631761240198142985674756),(248,2271884921786035917328206134845506),(249,463918594066161671),(250,1085451079791476760),(251,328791911534084101),(252,2072630),(253,1044949476585316548),(259,563005483926495240),(261,262472305979671135590703185948),(266,17614238573116594006839822205619388460),(271,47832447229983),(272,16175145161),(273,33853944789819433645621292),(274,9298244508218461790415),(275,101165338435645),(276,56630687965263),(277,277330609134629154882717171756),(278,123708212748441),(280,4612163436275464134681),(281,123710025072726),(284,122407650373614628820762655),(287,1677901829),(288,15638241481),(289,1010196854899879905402200621122),(290,68725987041311),(297,56080931692564),(298,14966907014),(299,1010191112391524742975638306882),(305,68725852823612),(306,123709756219444),(307,684600475513184280),(313,8322211870),(315,68725651185684),(316,68725651234869),(318,121501806731317),(320,123708817088660),(321,1013422629590343732),(324,8560320698224447987848),(325,40135865606151),(326,17614360247760827874246398087079804932),(330,262470492332655769768214151186),(333,1013424275904929887),(345,68725986926609),(346,51133398310982),(349,51132458672198),(350,463924641380319239),(367,15100780691),(376,12913148744694349021214),(381,5771853879),(385,77681785940469776760602760),(386,56080931938357),(388,1085491220154384585),(389,463918595274367007),(390,53331616145439),(391,14647043593583743614985),(394,37782953708079925550268453),(403,10847149437785721061430),(416,262463237929012188375112933380),(417,2271884921785777626877429379833922),(421,125904349741108),(422,391843405828792327),(423,490925348289355796),(426,1751958533391613983),(428,309519165997544756919495245870),(433,8322211907),(439,8389042224),(443,1648379043718479918),(444,3691372566),(445,138546787024920),(450,56629546967087),(456,30240126844950),(457,11953940559863398596612),(458,125909182669001),(459,56630687752199),(460,138548733771828),(473,563009333827764284),(489,1751936540138848260),(490,391858252256043033),(491,16980410468),(494,1751958533056086060),(495,1823994134176776196),(497,1080932637361348694),(500,3252489),(502,11953940563712092479558),(503,3350793),(504,47830836387860),(505,563009331076177940),(506,68726724927508),(515,68723168157716),(516,53332421566486),(517,3350823),(518,1769972931565568044),(519,68725248548917),(520,1783483730447679532),(521,666601471911698492),(522,1819512527466643500),(523,1842030525603495980),(526,2271773491464582780496249394085892),(527,8389091383),(528,563017027187785773),(532,3318085),(534,3318087),(535,6510329933),(537,14942340130748496445506),(538,14610298737421724516418),(539,53332153065545),(540,3318111),(544,68725987065947),(547,8322375767),(548,14765203508),(555,101166076862516),(556,103366442295348),(562,80273342496822),(572,138548934582325),(573,15089828501747556081668),(588,1012666085185398941849200246788),(604,68727664844845),(607,68726724976693),(612,5839020087),(627,495452590436966473),(630,47832447205407),(636,123710025072775),(661,67),(662,3557163037),(672,14027391043),(680,132506252443855),(683,13422362687),(686,68723167977501),(692,8389492795),(699,7181320242),(705,68723436593188),(710,1783483730783207455),(721,4026982431),(722,463922444504809545),(723,436896997308620825),(725,463922444504735766),(726,40133852315665),(727,67624126308374),(728,508963389520404559),(729,34088551882774),(731,30240126771225),(737,84122639171612),(740,30240126828564),(742,84122639188020),(743,262470492037476332793191841836),(747,101715093667892),(748,725163659088871452),(752,32989040254996),(756,7583793169),(758,563000534983155732),(759,62128917299273),(763,8389001245),(768,32989040255012),(771,68727664943149),(772,47830836387848),(774,8389091359),(777,232759023551496071958751133700),(790,563017031214342189),(794,14765162565),(796,1819516378978680887),(799,495452589698629654),(800,508946894765105169),(804,563017031214735420),(809,463918595878494230),(811,463926292795432998),(813,138548934582326),(816,563012082607079492),(818,1819512527802261548),(824,16912310332),(834,8389361709),(836,68726255394893),(837,59380540940324),(838,463924644064911433),(839,56631426293839),(848,139104395952316),(854,10847149439983603335191),(855,8389115933),(861,563005485335814217),(865,56628540227631),(868,4026900497),(870,68725651431484),(871,68727664902197),(872,53332488675359),(874,68726725247029),(875,563012082606833717),(877,508963389319012425),(878,53332153073695),(884,8389115957),(885,1013431976714305617),(886,5839020054),(888,391853304252145685),(889,15369576596),(890,30830043577577798159613956),(891,1062977070777835684),(893,6308945987),(894,77379554481049320330674244),(897,16979828889),(899,125908846977172),(900,1819512527668027438),(901,4161183773),(910,4612235519709502054470),(911,563000534983155748),(913,423386197889835030),(914,563017029805056045),(915,563000534513369133),(916,391858251249369095),(920,463918595274121235),(921,495452590638293065),(922,3557138452),(927,47832447107091),(929,725163654659670032),(931,50033617788953),(937,247607957346947703477347958790),(940,262472305979671133941301526556),(942,55528894382125),(945,391847256133115929),(949,14462711280079942893574),(953,391851654649405465),(955,7583752239),(957,68723637919792),(963,463922444504735795),(966,144296838723706290810587421937615168020501),(973,508963389318815791),(988,436900845800972297),(992,62127776047141),(995,30240126902292),(996,423386197420032007),(1015,900773257627107383),(1018,463922444773285961)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2707088,get4 s2707088 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2707088 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xe0c19780b50661 0xe94095877b0266 0x133c0488530802f 0xe8c0ce403d8aea) (w 0x166055805880a3 0x1d640f3825d0409 0xc3c2224075840e 0x1b541d582c700ea)) (q (w 0x1b5c1a98649039a 0x3543ac40758316 0xd4c2d886bb02a2 0x2360f5811b0622) (w 0x24c30480510ca5 0xbdc0bc84dd00a3 0x4405783630016 0x52425a409d807a))) (q (q (w 0x62c0aa83a10c92 0x2d61f884d28143 0x11aa063c2530079 0x58a079c18b0bd2) (w 0x31c378817b002a 0x11b200ac09d007a 0x190408d847701c6 0x1b6c3ac40c783d6)) (q (w 0x5541ab82b5074a 0x7ac08d83f504ee 0x1c743ac40e38316 0x16c13186cd06e6) (w 0x46c2d586530c7e 0x2ac0e740fb83d6 0xfcc1a981488157 0x1bc02c411980da)))) (q (q (q (w 0x25c03a80e30186 0x62c08c84a901f6 0x1660f5811b0e62 0xdd438e818502ed) (w 0x3ec1d3829106e6 0x46c329863f00b6 0xbdc071407583d6 0x23405540e38176)) (q (w 0xbdc03a80e300de 0x1bea03ac0bb03d6 0x16403a85410536 0x4417b81fd018e) (w 0x4600a809d007a 0x16642ad804709b5 0x442bc800b0b42 0x125200ac48f0023))) (q (q (w 0x3a424040598022 0x126c051852b0316 0x46008801500b2 0x11a00ac2950629) (w 0x133c1bf85750a8a 0x2c2023c0af0022 0x24c2d382e70f72 0x19c0d6841c80b3)) (q (w 0x18340db81bb022a 0xfc40fb85ad0086 0x62c26a80930c12 0x11c057801106fe) (w 0x1d60a2878c808f 0x9e415c801501f9 0x560a38583097e 0x4941ff80190661))))) (q (q (q (q (w 0x4d40dc83df0242 0x133c04783410112 0x2b40598043008a 0x662ba80470e6a) (w 0x18040dd8165036d 0x1b0c14583df0e12 0x14c42a28575028a 0x151400c806f00ce)) (q (w 0x7e429f4019808e 0x10a402183928113 0x2361fc83ff07a6 0xccc329803301e9) (w 0x55c1d283a709ce 0xce0f5811b019e 0x17840fb8111024d 0x46c39880990b92))) (q (q (w 0xcca047c10903d6 0x64c1d284e701ea 0x80c013815902ae 0x7ac08d8001008a) (w 0xd3c1f940458212 0x234019809d8326 0x4240478061008a 0x9ca019c73103d6)) (q (w 0xce1bf803301ee 0xe14148868d01f1 0x2541ea85ab0c7e 0x1cc40f580990ec6) (w 0x9340ea80f8808b 0x194c31f83a30522 0x23639881eb0b56 0x25c055807f0ed5)))) (q (q (q (w 0xcc0378045011a 0xdda019c1eb06fe 0x1ab4094840b08c2 0x132437684e70666) (w 0x7ac0198217038a 0x11c008837f0032 0x125200cc48f0023 0x9342d240338022)) (q (w 0xe741cf81b509ce 0x1c9c21080db0576 0xe5c3e38601013e 0x1160c981eb028a) (w 0x8c0b4805d0dd1 0x5141cb840703a2 0xaec0f240478a56 0x7ac2d586530d9a))) (q (q (w 0x1fe0f2878680bb 0x2360f585ed02aa 0x1943a9807f0e3d 0x174046805f03d6) (w 0x8d41df408f8a56 0x25e13082bf0402 0x28c24b80470911 0x45401980190022)) (q (w 0x4600c80110146 0x514022805b0841 0x35412b401983d6 0x10ac0f5822307da) (w 0x2442674033882e 0x111c2ba40458aea 0xc4434781388123 0x61c0bf8074813f)))))) (q (q (q (q (q (w 0x2ae0a286c30a56 0x180408581a500e9 0x22c05581bb036e 0x22e0a286c30a56) (w 0x24605780910112 0x15cc0bd80bd09a9 0x1bda055c0910022 0x1a3c00a40af8482)) (q (w 0x2bc2b8831106a6 0x19c15f80d906a2 0x42413c8583097e 0x27c06240158a8a) (w 0x10342168403003e 0x158c00a8101082a 0x45404581230a8a 0x62c374817b0376))) (q (q (w 0x5605580910022 0xbfa00fc2bf0485 0x2c204fc2e50452 0x126423d83a30332) (w 0xae400f81c10186 0x27c033806f057e 0x30e09687248167 0xea2059c17b0165)) (q (w 0xeb405981c3038a 0x4040a3810904f2 0x45405e808b0246 0x62c374817b0376) (w 0x24400880ab002a 0xbcc0eb800e802b 0xd64367408b83f6 0xc4155805b05da)))) (q (q (q (w 0xd541f2804b000a 0xdbc08a81b70266 0xfc40498747003a 0x17a40bd86090c1a) (w 0x72c36b40058316 0xb54383829f09a6 0x2bc05a401d893e 0x5641a8835301b2)) (q (w 0x62c00e806307ea 0x28200ec005099a 0x134400e80bb00da 0x1c1c269401d800a) (w 0x904144403185aa 0xc407984b300aa 0x552018c0630826 0xfd4065809d002e))) (q (q (w 0x133200bc17b0316 0x5c268806d0062 0x16002818b003a 0x1bd4316839f0e51) (w 0x13240a2817b014e 0xdcc10540178352 0x1d403d87c101ba 0x3440338017012a)) (q (w 0x6940d483910036 0x13243b18099080e 0x140a281d10b6e 0x131a002c17b0316) (w 0x1bb4020401787e2 0x62c3068093022a 0x6e033806f02f6 0xb540e385510025))))) (q (q (q (q (w 0x4e26d849f0502 0x18c036801b099a 0x742038016803b 0x5c00d84d0802f) (w 0x440488015000a 0x44002801702ea 0xeca002c091002a 0x15c40e5830907c6)) (q (w 0xa04383829f0466 0x442b184af05aa 0x18c00280910316 0x1400a856f00da) (w 0x894165809a802b 0x5e11080090612 0x540c585e10a61 0x123c002c091000a))) (q (q (w 0x5c112808a802b 0x1244143800b0012 0x442468221002a 0xafc07f401b800a) (w 0x27c12281bb0c1a 0x62c24086d10dba 0xdfc24b852b0022 0x1405184950036)) (q (w 0x18c1fa401b802a 0x760c583530826 0x7640cf80630de5 0x6c24d801d0926) (w 0x140518011091a 0x742494031802a 0x123405180310482 0x6c24d80150022)))) (q (q (q (w 0x7429a4005800a 0x11e42f040118112 0x56002806300fa 0x14da00dc08503c5) (w 0x55200ec573060a 0x14054815300ca 0x2a43e486128063 0x5540a98023000a)) (q (w 0x7c0864041828a 0xb9417084170866 0x57c02081a50cca 0x1b0c097875d0316) (w 0x51400280a90a56 0x2c08f801d00e2 0x2a400c80468083 0x87c2664019800a))) (q (q (w 0x2c08f801d0032 0x103c00cc00b0302 0x16cc01082f0808f 0xe340d885ef0602) (w 0xd441358025010e 0x1a841e384390af2 0x5fc13e87090822 0x1b0c2ba852b02fa)) (q (w 0x11c2bd82fb028a 0x8600c85630ae6 0x64010818705f5 0x3bc018816a8043) (w 0x62c0a2814f0356 0x15bc09b857a804b 0x11c01284ce808f 0x642b985630042))))))) (q (q (q (q (q (q (w 0x4c06f84d28033 0xa32010c0050072 0x1a40dd86e90216 0x180408f80230042) (w 0x14ac00a85e1043e 0x2c00e818b028a 0x1400c80410056 0x103c00ac00b0302)) (q (w 0x1d7429580d68043 0x1c0c0694023828a 0x15d4010857b0046 0xe42b88311057a) (w 0x15cc0a280050032 0x19240f84015802a 0x7ac29585ab00b6 0xc40a380f08033))) (q (q (w 0x1aec0948019006a 0xc4403b87330cae 0x110404f813a8033 0x1334173860d085e) (w 0x62c18880770032 0x1ca00cc52b00f2 0x401683930336 0x1fc061400180be)) (q (w 0x234000808f0062 0x14ac0f5805d012e 0x3fa000c0050152 0x11041b7809f0172) (w 0xb9c36e860d085e 0x62c00c8001099a 0x2c08f852b00f2 0x1bf2000c015003a)))) (q (q (q (w 0x8b406482d50396 0x69c00d4019800a 0x634263870b0b1a 0x14f41e78019094e) (w 0x195c35d81290a56 0xc4403b80df0e66 0x660f580050316 0x80423284f90dd5)) (q (w 0xb7c0e581e103be 0x6e11680c905aa 0x1b3408a82c50065 0x3a4017860d0246) (w 0x62c295852d0e16 0x14d400d84a7098e 0x47c00c81eb000a 0x4015852f0016))) (q (q (w 0x22400a8005003a 0x27c07f4001802a 0x914306842f06de 0x14ac26382e70dba) (w 0xe4008853903fa 0x9541084019800a 0xac00b828709f2 0x14f411081bd0032)) (q (w 0x2c00a85370022 0x1400080570072 0x5429880150112 0x163a180528003) (w 0x41cc800b0695 0x1cc420480f88023 0x7ac3b981a9017e 0x6ba00ac09902de))))) (q (q (q (q (w 0x123a00bc0890022 0x4600880170016 0x4400b800b0089 0x402640118112) (w 0xe540ad80e6802f 0x6600081d90482 0x5c24782670921 0x12340fa80188037)) (q (w 0xc2c240401d8626 0x6c247801d092a 0x6e0b08017802e 0x5c2958231099d) (w 0x3200ec5750022 0x2402784ad032e 0xc92006c00101ca 0x342b581d90482))) (q (q (w 0xd34003873f01d6 0x2c411f8063007e 0x3942958079015a 0x5c00e80990022) (w 0x15dc21a400d8002 0x7b400380030526 0x10dc058823f0086 0x5403c80ad0366)) (q (w 0x404c84090a56 0x5c00e800d0022 0x15940bc857e8007 0x5c00185850012) (w 0x60c31c4003803a 0x15dc08981a10866 0xd34003814d0526 0x1ddc08e80b1047e)))) (q (q (q (w 0x10242958079015a 0x44006c0010132 0x6c0018017003a 0x242b381728007) (w 0x15aa00dc0110762 0x3b200dc01b0032 0x6c17b802182f2 0x8e0d581068037)) (q (w 0x6c00e40258aba 0x5ca00dc003002e 0x6401085670762 0xbdc022801106fe) (w 0xe00b80030036 0x407285d708ad 0x14c200bc0030912 0x164263401b8006))) (q (q (w 0x740148010803b 0xc00b85330036 0x14ac02884c68023 0x6200ec52f0a6e) (w 0xc00d801d0012 0x1aa001c011002e 0x20a004c3f10c1a 0x407040118002)) (q (w 0x6600085c2802f 0x173200dc0010891 0x4003401d8002 0x86000815c800f) (w 0xdea014c00108b1 0x4141402d8002 0xc60008264805f 0x5c2019c0010101)))))) (q (q (q (q (q (w 0x409f40358002 0xae01584908003 0x164201cc117001d 0xda01fc00307ae) (w 0xc0c00d40378072 0xbc01b803300ae 0xc11082870062 0xf741fc8016805f)) (q (w 0x68c2ae84b2802f 0xc2b881d30afa 0xd40e4403189a6 0xfc0188492806f) (w 0x8c426940318006 0xfc01880030b16 0xc6001852b0a6a 0x123a01cc035091d))) (q (q (w 0x168c0be80390052 0xa201cc531099e 0x2c01c4029806a 0x40c044403f805a) (w 0x2a401e800b088e 0xf401c403f807e 0x6c06080208073 0x6e0088035006e)) (q (w 0x7c2e781830d91 0x1a1410a40218572 0x1a3c159802105fa 0x86188841f026a) (w 0xde0e9801b0901 0x72c2a886610935 0x40ed829f001e 0xdc01582d50502)))) (q (q (q (w 0xc4008803f0622 0x1fbc01540018072 0xe4000848d0346 0xd0c0f887f48003) (w 0x84024825b04d6 0x7ac08d83110d76 0xac0d18480806f 0x14ac000830b006e)) (q (w 0x60188039007e 0xd400c80210009 0x1e401b847f096e 0x37c25d400583a6) (w 0x11fc01a802f044e 0x661d881ab0d5e 0x136c24f813d0199 0xcc02b802f016e))) (q (q (w 0x6424083b1006a 0xc2c2ae84ac806f 0x8ac12685aa807b 0x107c357810f02ce) (w 0x127c0be80df0bee 0x139c32b803d0052 0x12040f5811b0622 0xac01b803d099a)) (q (w 0xfc2958001000a 0xd0a000c0310072 0xb9c18682450bde 0x6c29786bb098e) (w 0xc4429581a30056 0x12240188039007e 0x8e419340058002 0x10540f586bb0806))))) (q (q (q (q (w 0x18342ab810f081a 0x1abc01781350376 0xac20984c70a7a 0x14253865b00f2) (w 0x14e4244801d006a 0xec4188852b0002 0x601c8031007e 0xfbc1f4801f0261)) (q (w 0xa4c2bb80210096 0x8fc00a8007029a 0x1a3c05681350162 0x7cc04c8311001a) (w 0x440098160800b 0x14ac05d80050046 0xeac3448758800f 0x63c30387c1077e))) (q (q (w 0x135c1a98569002e 0x1a2c2d8879b004e 0xc4400383530cc2 0x14ac05d80050046) (w 0x8c0028179099a 0x1aa002c52b0176 0x19c4082841f021e 0xc440c885f7015a)) (q (w 0x14012849f0762 0x16295809903e6 0x1429c803b098d 0x76c2a8800e800f) (w 0x14f4030852f0502 0x3616a80110a56 0xb5400686350cc1 0x1c29983110022)))) (q (q (q (w 0x242634007800a 0x17dc08281bf021e 0x14e400384a70cb6 0xc442958001000a) (w 0xe4018803f0762 0x401a84948003 0x400d8494800b 0x260e9849e800f)) (q (w 0x2401580190bb1 0x12cc0198057016e 0xb4002800708fe 0x1352002c0030016) (w 0x2c01685890032 0x1e401540078006 0x400280bb000e 0x429b800b005a))) (q (q (w 0x1352002c0390a56 0x1e01c81d30002 0xef41dd835b0eb1 0x1c8c2d782ed05d6) (w 0x127c0be80a50356 0x68c01484b3096e 0xb429580070056 0x1e00180390016)) (q (w 0x12e435d83790b9d 0xe940a582ed05d6 0x6ac27687230b5e 0x124c005802d014a) (w 0x12342408003092e 0x1401c852b000e 0x1352001c0010a6e 0x4005802d0aba)))))))) (w 0x429b80390006 0xc00080ec8007 0x10a6e 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h16 h20 h28 h32 h44 h52 h58 h59 h64 h79 h96 h106 h108 h122 h123 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u63 := (R u127 Z3211 127)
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
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2707088 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1839 u44 44) u52 52) u164 164),Z3496,(R u1 Z3 1)⟩,⟨(R u106 Z501 106),Z2050,(R Z3919 u79 79),(R u106 Z501 106)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R (R Z4018 u20 20) u91 91),(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u32 Z1503 32),Z2862,Z4135,(R u32 Z1503 32)⟩⟩,⟨⟨(R u1 Z39 1),(R u101 Z1894 101),Z3613,(R u1 Z39 1)⟩,⟨Z529,Z2181,Z3942,Z529⟩,⟨(R u21 Z1130 21),(R (R Z2588 u113 113) u122 122),(R Z4043 u115 115),(R u21 Z1130 21)⟩,⟨(R Z1550 u96 96),(R u57 Z2925 57),Z4163,(R Z1550 u96 96)⟩⟩,⟨⟨Z146,(R u101 Z1941 101),Z3742,Z146⟩,⟨Z713,Z2344,(R Z3962 u79 79),Z713⟩,⟨Z1215,(R (R Z2697 u115 115) u124 124),Z4079,Z1215⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z3205 u122 122) u125 125),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨(R u1 Z415 1),Z2022,Z3825,(R u1 Z415 1)⟩,⟨(R Z904 u20 20),Z2383,Z3984,(R Z904 u20 20)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2777,Z4100,(R (R Z1339 u89 89) u122 122)⟩,⟨(R u106 Z1758 106),Z3327,(R u106 Z1758 106),(R u106 Z1758 106)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1865 u108 108),Z3505,(R u65 Z19 65)⟩,⟨Z513,Z2055,(R Z3924 u91 91),Z513⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2484 u108 108),(R Z4025 u20 20),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u32 Z1512 32),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4141 u115 115),(R u32 Z1512 32)⟩⟩,⟨⟨(R u65 Z63 65),(R u101 (R Z1904 u69 69) 101),Z3639,(R u65 Z63 65)⟩,⟨Z565,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3947,Z565⟩,⟨(R u21 Z1142 21),(R Z2593 u122 122),Z4048,(R u21 Z1142 21)⟩,⟨(R u32 Z1558 32),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u32 Z1558 32),(R u32 Z1558 32)⟩⟩,⟨⟨(R Z162 u20 20),(R u37 Z1961 37),Z3752,(R Z162 u20 20)⟩,⟨Z816,(R Z2354 u42 42),(R Z3967 u79 79),Z816⟩,⟨(R u57 Z1245 57),(R u37 (R u21 Z2719 21) 37),Z4085,(R u57 Z1245 57)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R u127 (R Z3261 u125 125) 127),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z465,Z2026,Z3871,Z465⟩,⟨Z930,Z2391,Z3991,Z930⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2797,Z4109,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨Z1771,Z3353,Z1771,Z1771⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1869 u108 108),Z3521,(R u65 Z25 65)⟩,⟨Z518,(R u57 Z2076 57),Z3931,Z518⟩,⟨(R u21 Z1081 21),(R u57 Z2490 57),(R Z4030 u20 20),(R u21 Z1081 21)⟩,⟨(R u32 Z1516 32),Z2906,Z4146,(R u32 Z1516 32)⟩⟩,⟨⟨(R u1 Z92 1),(R u37 Z1908 37),Z3661,(R u1 Z92 1)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u37 Z2284 37),Z3952,(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u32 Z1190 32),(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z4055 u91 91) u107 107),(R u32 Z1190 32)⟩,⟨(R u32 Z1608 32),Z3158,(R u32 Z1608 32),(R u32 Z1608 32)⟩⟩,⟨⟨Z181,(R u101 Z1986 101),Z3810,Z181⟩,⟨(R u21 (R u1 Z842 1) 21),(R u106 Z2366 106),(R Z3972 u79 79),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1305,Z2753,(R Z4090 u115 115),Z1305⟩,⟨Z1728,Z3304,Z1728,Z1728⟩⟩,⟨⟨Z476,Z2034,(R Z3900 u20 20),Z476⟩,⟨(R Z957 u20 20),(R Z2408 u63 63),Z4000,(R Z957 u20 20)⟩,⟨Z1434,Z2806,(R Z4125 u107 107),Z1434⟩,⟨Z1782,Z3412,Z1782,Z1782⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u37 (R Z1888 u5 5) 37),Z3545,(R u65 Z32 65)⟩,⟨Z522,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3935,Z522⟩,⟨(R u85 Z1109 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z4038,(R u85 Z1109 85)⟩,⟨Z1533,Z2910,Z4154,Z1533⟩⟩,⟨⟨(R u65 Z116 65),(R Z1931 u166 166),Z3668,(R u65 Z116 65)⟩,⟨(R (R Z665 u69 69) u79 79),Z2332,Z3956,(R (R Z665 u69 69) u79 79)⟩,⟨(R u32 Z1197 32),Z2686,(R Z4059 u91 91),(R u32 Z1197 32)⟩,⟨(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z3179 u58 58) u64 64) u190 190),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨Z262,Z2011,Z3820,Z262⟩,⟨Z883,(R u106 Z2373 106),(R Z3976 u79 79),Z883⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2768,Z4094,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩,⟨(R u106 Z1752 106),Z3321,(R u106 Z1752 106),(R u106 Z1752 106)⟩⟩,⟨⟨(R u106 Z492 106),Z2045,Z3905,(R u106 Z492 106)⟩,⟨Z1038,Z2437,Z4008,Z1038⟩,⟨(R u85 Z1475 85),(R Z2832 u63 63),(R Z4129 u107 107),(R u85 Z1475 85)⟩,⟨Z1798,Z3488,Z1798,Z1798⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1842 u44 44) u52 52) u164 164),Z3500,(R u1 Z9 1)⟩,⟨(R u106 Z504 106),Z2051,Z3921,(R u106 Z504 106)⟩,⟨(R u85 Z1061 85),Z2477,(R Z4021 u20 20),(R u85 Z1061 85)⟩,⟨(R u32 Z1504 32),Z2863,Z4136,(R u32 Z1504 32)⟩⟩,⟨⟨(R u1 Z43 1),(R u101 Z1895 101),Z3632,(R u1 Z43 1)⟩,⟨Z530,Z2188,(R Z3943 u20 20),Z530⟩,⟨(R u21 Z1131 21),(R (R Z2589 u113 113) u122 122),Z4044,(R u21 Z1131 21)⟩,⟨Z1553,(R u57 Z2926 57),Z1553,Z1553⟩⟩,⟨⟨Z150,Z1958,Z3743,Z150⟩,⟨Z723,Z2345,(R (R Z3963 u20 20) u79 79),Z723⟩,⟨Z1221,Z2700,Z4080,Z1221⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R Z3206 u122 122) u125 125),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩⟩,⟨⟨Z459,Z2023,Z3854,Z459⟩,⟨(R Z906 u20 20),Z2386,(R Z3985 u91 91),(R Z906 u20 20)⟩,⟨(R Z1340 u122 122),Z2778,(R Z4104 u107 107),(R Z1340 u122 122)⟩,⟨Z1761,Z3328,Z1761,Z1761⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1866 u108 108),Z3506,(R u65 Z21 65)⟩,⟨Z515,Z2056,Z3927,Z515⟩,⟨(R u21 Z1077 21),Z2485,(R Z4026 u20 20),(R u21 Z1077 21)⟩,⟨(R u32 Z1513 32),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4142,(R u32 Z1513 32)⟩⟩,⟨⟨(R u65 Z70 65),Z1905,Z3641,(R u65 Z70 65)⟩,⟨Z567,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3948,Z567⟩,⟨(R u21 Z1144 21),Z2610,(R Z4051 u91 91),(R u21 Z1144 21)⟩,⟨(R u32 Z1559 32),(R u57 Z3111 57),(R u32 Z1559 32),(R u32 Z1559 32)⟩⟩,⟨⟨(R Z164 u20 20),(R u37 Z1969 37),Z3754,(R Z164 u20 20)⟩,⟨Z818,(R u106 Z2356 106),(R Z3968 u79 79),Z818⟩,⟨(R u57 Z1248 57),(R u37 (R u21 Z2720 21) 37),Z4086,(R u57 Z1248 57)⟩,⟨Z1712,(R u127 Z3292 127),Z1712,Z1712⟩⟩,⟨⟨Z470,Z2028,Z3896,Z470⟩,⟨Z936,Z2395,Z3992,Z936⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2802,Z4110,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨Z1773,Z3355,Z1773,Z1773⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1870 u108 108),Z3522,(R u65 Z26 65)⟩,⟨Z519,(R u57 Z2080 57),Z3932,Z519⟩,⟨(R u21 Z1083 21),Z2541,(R Z4032 u20 20),(R u21 Z1083 21)⟩,⟨Z1518,Z2907,(R Z4148 u115 115),Z1518⟩⟩,⟨⟨(R u1 Z102 1),(R u37 Z1910 37),Z3663,(R u1 Z102 1)⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u37 Z2287 37),Z3953,(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u32 Z1191 32),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4056 u91 91),(R u32 Z1191 32)⟩,⟨(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z3166,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160)⟩⟩,⟨⟨Z185,(R u101 Z1987 101),Z3813,Z185⟩,⟨(R u21 (R u1 Z847 1) 21),(R u106 Z2367 106),(R Z3973 u79 79),(R u21 (R u1 Z847 1) 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2764,Z4091,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩,⟨(R Z1734 u42 42),Z3317,(R Z1734 u42 42),(R Z1734 u42 42)⟩⟩,⟨⟨(R Z481 u42 42),Z2042,Z3901,(R Z481 u42 42)⟩,⟨(R Z959 u20 20),(R u127 Z2411 127),Z4002,(R Z959 u20 20)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z2812,(R (R Z4126 u107 107) u115 115),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z1785,Z3417,Z1785,Z1785⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u101 Z1889 101),Z3546,(R (R u65 Z34 65) u69 69)⟩,⟨Z524,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3936,Z524⟩,⟨(R u85 Z1111 85),(R (R (R Z2563 u52 52) u58 58) u178 178),(R Z4040 u107 107),(R u85 Z1111 85)⟩,⟨Z1544,Z2911,Z4155,Z1544⟩⟩,⟨⟨(R u65 Z118 65),(R u101 Z1933 101),Z3670,(R u65 Z118 65)⟩,⟨Z671,Z2333,Z3957,Z671⟩,⟨Z1198,Z2689,(R Z4060 u91 91),Z1198⟩,⟨(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨Z353,Z2016,Z3821,Z353⟩,⟨Z900,(R u106 Z2374 106),(R Z3977 u79 79),Z900⟩,⟨Z1328,Z2770,Z4095,Z1328⟩,⟨(R u106 Z1753 106),Z3322,(R u106 Z1753 106),(R u106 Z1753 106)⟩⟩,⟨⟨(R u106 Z495 106),Z2046,Z3913,(R u106 Z495 106)⟩,⟨Z1040,(R (R (R Z2456 u44 44) u64 64) u176 176),Z4010,Z1040⟩,⟨(R u85 Z1481 85),(R u127 Z2840 127),(R Z4131 u107 107),(R u85 Z1481 85)⟩,⟨(R (R Z1817 u107 107) u115 115),Z3489,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z1843 u44 44) u52 52) u164 164),Z3501,(R u1 Z11 1)⟩,⟨(R u106 Z505 106),Z2052,(R Z3922 u20 20),(R u106 Z505 106)⟩,⟨(R u85 Z1066 85),(R Z2482 u108 108),(R Z4022 u20 20),(R u85 Z1066 85)⟩,⟨Z1507,Z2869,Z4137,Z1507⟩⟩,⟨⟨(R u1 Z44 1),(R u101 Z1896 101),Z3635,(R u1 Z44 1)⟩,⟨Z531,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3944,Z531⟩,⟨(R u21 Z1133 21),(R (R Z2591 u113 113) u122 122),Z4045,(R u21 Z1133 21)⟩,⟨(R u32 Z1554 32),(R u57 Z2927 57),(R u32 Z1554 32),(R u32 Z1554 32)⟩⟩,⟨⟨Z156,(R u37 Z1959 37),Z3745,Z156⟩,⟨Z743,Z2349,(R Z3964 u79 79),Z743⟩,⟨(R u57 Z1239 57),(R u37 (R u21 Z2710 21) 37),(R Z4083 u107 107),(R u57 Z1239 57)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z3207 u122 122) u125 125),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩⟩,⟨⟨Z460,Z2024,Z3866,Z460⟩,⟨Z924,Z2387,(R Z3986 u91 91),Z924⟩,⟨Z1352,Z2790,Z4105,Z1352⟩,⟨Z1765,Z3351,Z1765,Z1765⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1867,Z3517,(R u65 Z22 65)⟩,⟨Z516,Z2057,Z3928,Z516⟩,⟨(R u21 Z1078 21),(R Z2486 u108 108),(R (R Z4027 u20 20) u115 115),(R u21 Z1078 21)⟩,⟨(R u32 Z1514 32),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4143,(R u32 Z1514 32)⟩⟩,⟨⟨(R u1 Z90 1),(R u37 Z1906 37),Z3649,(R u1 Z90 1)⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u37 Z2278 37),Z3949,(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1166 85),Z2613,(R Z4052 u91 91),(R u85 Z1166 85)⟩,⟨(R u32 Z1561 32),(R u57 Z3112 57),(R u32 Z1561 32),(R u32 Z1561 32)⟩⟩,⟨⟨Z175,(R u37 Z1972 37),Z3755,Z175⟩,⟨Z821,(R u106 Z2361 106),(R Z3969 u79 79),Z821⟩,⟨(R u57 Z1251 57),(R u101 (R u85 Z2736 85) 101),Z4087,(R u57 Z1251 57)⟩,⟨Z1724,(R u127 Z3293 127),Z1724,Z1724⟩⟩,⟨⟨Z471,Z2030,(R Z3897 u79 79),Z471⟩,⟨Z954,Z2400,Z3994,Z954⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2803,Z4112,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,⟨Z1774,Z3357,Z1774,Z1774⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u37 Z1873 37),Z3524,(R u65 Z27 65)⟩,⟨Z520,(R Z2086 u42 42),(R Z3933 u115 115),Z520⟩,⟨(R u21 Z1085 21),Z2548,(R Z4034 u91 91),(R u21 Z1085 21)⟩,⟨Z1519,Z2908,(R Z4149 u115 115),Z1519⟩⟩,⟨⟨(R u1 Z103 1),(R u37 Z1911 37),Z3665,(R u1 Z103 1)⟩,⟨(R Z614 u108 108),(R (R Z2325 u105 105) u125 125),(R Z3954 u115 115),(R Z614 u108 108)⟩,⟨Z1192,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4057 u91 91),Z1192⟩,⟨(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z3168,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨Z186,(R u101 Z1995 101),Z3816,Z186⟩,⟨(R u85 (R u65 Z862 65) 85),(R u106 Z2368 106),(R (R Z3974 u79 79) u115 115),(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2765,Z4092,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩,⟨(R Z1737 u42 42),Z3318,(R Z1737 u42 42),(R Z1737 u42 42)⟩⟩,⟨⟨(R Z484 u42 42),Z2043,(R Z3902 u91 91),(R Z484 u42 42)⟩,⟨Z1036,(R u127 Z2416 127),(R Z4004 u115 115),Z1036⟩,⟨(R u21 Z1449 21),Z2813,(R Z4127 u107 107),(R u21 Z1449 21)⟩,⟨Z1787,Z3418,Z1787,Z1787⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 Z1890 101),Z3547,(R u1 Z37 1)⟩,⟨Z525,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3938,Z525⟩,⟨(R u85 Z1112 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4041,(R u85 Z1112 85)⟩,⟨Z1545,(R u57 Z2923 57),Z4158,Z1545⟩⟩,⟨⟨(R u65 Z130 65),(R u101 Z1936 101),Z3689,(R u65 Z130 65)⟩,⟨Z700,Z2339,Z3959,Z700⟩,⟨(R u32 Z1202 32),Z2692,(R Z4061 u91 91),(R u32 Z1202 32)⟩,⟨Z1659,(R (R (R Z3181 u58 58) u64 64) u190 190),Z1659,Z1659⟩⟩,⟨⟨Z406,Z2017,Z3823,Z406⟩,⟨Z901,Z2379,(R Z3979 u79 79),Z901⟩,⟨(R (R Z1337 u89 89) u122 122),Z2771,Z4096,(R (R Z1337 u89 89) u122 122)⟩,⟨Z1754,Z3323,Z1754,Z1754⟩⟩,⟨⟨(R u106 Z498 106),Z2048,Z3916,(R u106 Z498 106)⟩,⟨(R u21 Z1046 21),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z4014,(R u21 Z1046 21)⟩,⟨Z1500,(R u127 Z2841 127),Z4133,Z1500⟩,⟨Z1818,Z3491,Z1818,Z1818⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1844 u44 44) u52 52) u164 164),Z3503,(R (R u1 Z18 1) u5 5)⟩,⟨Z506,Z2054,Z3923,Z506⟩,⟨(R u85 Z1069 85),(R Z2483 u108 108),(R (R Z4024 u20 20) u107 107),(R u85 Z1069 85)⟩,⟨(R u32 Z1511 32),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4139,(R u32 Z1511 32)⟩⟩,⟨⟨(R u1 Z45 1),(R u101 Z1898 101),Z3637,(R u1 Z45 1)⟩,⟨Z532,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3945 u91 91),Z532⟩,⟨(R u21 Z1140 21),(R (R Z2592 u113 113) u122 122),Z4046,(R u21 Z1140 21)⟩,⟨(R u32 Z1556 32),(R u57 Z2928 57),(R u32 Z1556 32),(R u32 Z1556 32)⟩⟩,⟨⟨Z159,(R u37 Z1960 37),Z3746,Z159⟩,⟨Z814,(R Z2351 u42 42),(R (R Z3965 u79 79) u91 91),Z814⟩,⟨(R u57 Z1242 57),(R u37 (R u21 Z2716 21) 37),(R Z4084 u107 107),(R u57 Z1242 57)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z3209 u122 122) u125 125),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z462,Z2025,Z3868,Z462⟩,⟨Z929,Z2389,Z3989,Z929⟩,⟨Z1358,Z2793,Z4108,Z1358⟩,⟨Z1770,Z3352,Z1770,Z1770⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1868 u108 108),Z3519,(R u65 Z23 65)⟩,⟨Z517,Z2061,(R Z3930 u107 107),Z517⟩,⟨(R u21 Z1080 21),(R Z2487 u108 108),(R Z4029 u20 20),(R u21 Z1080 21)⟩,⟨(R u32 Z1515 32),Z2901,Z4144,(R u32 Z1515 32)⟩⟩,⟨⟨(R u1 Z91 1),(R u37 Z1907 37),Z3651,(R u1 Z91 1)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z2281 37),(R Z3951 u107 107),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z1182,(R (R (R Z2615 u52 52) u59 59) u179 179),(R Z4053 u91 91),Z1182⟩,⟨(R Z1579 u63 63),(R Z3129 u63 63),(R Z1579 u63 63),(R Z1579 u63 63)⟩⟩,⟨⟨Z176,(R u101 Z1985 101),Z3756,Z176⟩,⟨(R u21 (R u1 Z836 1) 21),(R u106 Z2362 106),(R (R Z3971 u79 79) u107 107),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1288,(R u101 (R u85 Z2742 85) 101),Z4088,Z1288⟩,⟨Z1725,(R u127 Z3298 127),Z1725,Z1725⟩⟩,⟨⟨Z473,Z2031,Z3899,Z473⟩,⟨Z956,(R Z2406 u63 63),(R Z3998 u107 107),Z956⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),Z2804,(R Z4124 u107 107),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩,⟨Z1775,Z3359,Z1775,Z1775⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u37 Z1878 37),Z3525,(R u65 Z31 65)⟩,⟨Z521,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3934,Z521⟩,⟨(R u85 Z1106 85),Z2560,Z4037,(R u85 Z1106 85)⟩,⟨Z1532,Z2909,(R Z4152 u115 115),Z1532⟩⟩,⟨⟨(R u1 Z104 1),(R u37 Z1913 37),Z3666,(R u1 Z104 1)⟩,⟨(R Z617 u108 108),Z2329,Z3955,(R Z617 u108 108)⟩,⟨(R u32 Z1196 32),Z2685,(R (R Z4058 u91 91) u115 115),(R u32 Z1196 32)⟩,⟨(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z3178,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160)⟩⟩,⟨⟨Z187,(R u101 Z1996 101),Z3817,Z187⟩,⟨(R u85 (R u65 Z868 65) 85),(R u106 Z2372 106),(R Z3975 u79 79),(R u85 (R u65 Z868 65) 85)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2767,Z4093,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u106 Z1749 106),Z3319,(R u106 Z1749 106),(R u106 Z1749 106)⟩⟩,⟨⟨(R u106 Z489 106),Z2044,Z3904,(R u106 Z489 106)⟩,⟨Z1037,Z2435,Z4007,Z1037⟩,⟨(R u21 Z1462 21),(R Z2830 u63 63),(R Z4128 u107 107),(R u21 Z1462 21)⟩,⟨Z1788,Z3420,Z1788,Z1788⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u101 Z1891 101),Z3610,(R u1 Z38 1)⟩,⟨Z528,(R (R (R u106 Z2169 106) u108 108) u122 122),(R Z3940 u79 79),Z528⟩,⟨Z1129,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4042,Z1129⟩,⟨(R Z1547 u96 96),(R u57 Z2924 57),Z4159,(R Z1547 u96 96)⟩⟩,⟨⟨Z141,(R u101 Z1937 101),Z3703,Z141⟩,⟨Z709,Z2343,(R Z3961 u79 79),Z709⟩,⟨(R Z1205 u20 20),(R (R Z2694 u115 115) u124 124),(R Z4063 u91 91),(R Z1205 u20 20)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨(R u1 Z408 1),Z2019,Z3824,(R u1 Z408 1)⟩,⟨Z903,Z2382,(R Z3982 u20 20),Z903⟩,⟨(R (R Z1338 u89 89) u122 122),Z2776,Z4099,(R (R Z1338 u89 89) u122 122)⟩,⟨(R u106 Z1755 106),Z3325,(R u106 Z1755 106),(R u106 Z1755 106)⟩⟩,⟨⟨(R u106 Z500 106),Z2049,Z3918,(R u106 Z500 106)⟩,⟨(R u21 Z1052 21),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z4017 u20 20),(R u21 Z1052 21)⟩,⟨(R u32 Z1501 32),Z2859,(R Z4134 u115 115),(R u32 Z1501 32)⟩,⟨Z1825,Z3495,Z1825,Z1825⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
