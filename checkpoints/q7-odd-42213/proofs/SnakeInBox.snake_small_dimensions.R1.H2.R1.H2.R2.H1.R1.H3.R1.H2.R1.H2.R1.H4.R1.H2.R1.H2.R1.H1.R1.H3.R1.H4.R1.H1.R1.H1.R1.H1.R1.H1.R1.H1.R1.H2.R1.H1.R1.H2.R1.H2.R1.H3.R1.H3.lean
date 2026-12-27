import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2756142 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138548935098396) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 162730271342600) (lf 1794253) (lf 203417839091762)) (node (node (lf 11745239183) (lf 16913031292) (lf 11745239183) (lf 11745239183)) (lf 3691421747) (lf 14295916691) (lf 3227907)) (node (lf 1261025489527685128) (lf 16845889723) (lf 68725987057749) (lf 3375425)) (node (lf 53328528777233) (lf 140200551833775) (lf 1585320401457348688) (lf 3359091))) (node (node (node (lf 9463472261) (lf 15033720928) (lf 9463472261) (lf 9463472261)) (lf 1053944579064430754) (lf 14832771277) (lf 16577667257)) (node (node (lf 10134659219) (lf 138553498501216) (lf 10134659219) (lf 10134659219)) (lf 169328347856932) (lf 990909030104334484) (lf 3211543)) (node (lf 7969714099905612644488) (lf 68723570810909) (lf 121510733455517) (lf 3260747)) (node (lf 88521223381137) (lf 106115557171361) (lf 128658095751330) (lf 3408255))) (node (node (node (lf 13355786375) (lf 15772057652) (lf 13355786375) (lf 13355786375)) (lf 15906349229) (lf 14027448519) (lf 68726792364093)) (node (lf 99516339626117) (lf 1396149973036711974) (lf 9076798002144061571222) (lf 3457321)) (node (lf 86322065875085) (lf 103915996946589) (lf 1826911) (lf 3539287)) (node (lf 1466531) (lf 1613893) (lf 1941739) (lf 123154966773776))) (node (node (node (lf 139273) (lf 117660629778496) (lf 139273) (lf 139273)) (lf 8781505959783715618958) (lf 15101206735) (lf 1720444884832075870)) (node (lf 10256777044238822162438) (lf 106115288719513) (lf 6376104027) (lf 3506485)) (node (lf 10403111055) (lf 69823216672815) (lf 140202833862863) (lf 3506533)) (node (lf 1368103) (lf 581639) (lf 17114718383) (lf 10201423896)))) (node (node (node (node (lf 1597573) (lf 12214255651) (lf 1597573) (lf 1597573)) (lf 483375) (lf 1925327) (lf 2056403)) (node (node (lf 927837190414786694) (lf 123159530176596) (lf 927837190414786694) (lf 927837190414786694)) (lf 3691405331) (lf 1744981) (lf 3318163)) (node (lf 153933775577096) (lf 35738222026781) (lf 68725987057693) (lf 3506497)) (node (lf 53330676293657) (lf 1581121) (lf 1585320401457250336) (lf 3449251))) (node (node (node (lf 11074117765) (lf 16912449571) (lf 11074117765) (lf 11074117765)) (lf 3288702989) (lf 13758931085) (lf 8523849851)) (node (node (lf 86321931657363) (lf 17046683755) (lf 86321931657363) (lf 86321931657363)) (lf 103916265447573) (lf 52232641372183) (lf 3408153)) (node (lf 7969822190145161560200) (lf 106115557187765) (lf 123709890928797) (lf 3293521)) (node (lf 123705863938193) (lf 869299194305118368) (lf 23891312676) (lf 3539327))) (node (node (node (lf 13355901063) (lf 12214362166) (lf 13355901063) (lf 13355901063)) (lf 4228259887) (lf 14966972615) (lf 14020088513050138345532)) (node (lf 6641530511650192507012) (lf 105015777091735) (lf 123709622509781) (lf 3195179)) (node (lf 121506840682645) (lf 7084401006900703232156) (lf 69825498701911) (lf 3318163)) (node (lf 3020201989) (lf 5704818693) (lf 1941613) (lf 139647641436176))) (node (node (node (lf 79174032212100) (lf 138551351017536) (lf 79174032212100) (lf 79174032212100)) (lf 4362477613) (lf 123709085556881) (lf 140204578824415)) (node (lf 14429659287) (lf 12953526453) (lf 16846135515) (lf 3424567)) (node (lf 14966513807) (lf 12953575611) (lf 14967070935) (lf 3424615)) (node (lf 450599) (lf 113263053914246) (lf 1958125) (lf 10469269532)))) (node (node (node (node (lf 1335443) (lf 1597475) (lf 1335443) (lf 1335443)) (lf 1417379) (lf 1679437) (lf 2089207)) (node (node (lf 6493974569610265067656) (lf 139652204838996) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12550840499) (lf 1531274456545771588) (lf 3449251)) (node (lf 119307817394327) (lf 35738221977645) (lf 68725718491165) (lf 3408201)) (node (lf 12953329821) (lf 1441187619047702576) (lf 123709890961617) (lf 3391869))) (node (node (node (lf 13221798021) (lf 100067638165556) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 1695823) (lf 8523833403)) (node (lf 117108525670547) (lf 846777897163571348) (lf 1540282755446259734) (lf 3522841)) (node (lf 12550643867) (lf 139100906021045) (lf 139103053717709) (lf 3473749)) (node (lf 123708011454617) (lf 1597507) (lf 24025874470) (lf 10939924496))) (node (node (node (lf 1677795335) (lf 123157516910646) (lf 1677795335) (lf 1677795335)) (lf 11879702695) (lf 16040714383) (lf 139104127525053)) (node (lf 30238247673875) (lf 9076653869361651925158) (lf 123709622509721) (lf 3326251)) (node (lf 8117288054694580748428) (lf 9298023808193998979228) (lf 12913153249393756520526) (lf 3473761)) (node (lf 303109) (lf 117111747289221) (lf 16980484301) (lf 98966247473176))) (node (node (node (lf 9887797121271134814221) (lf 14362001475) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12953460911) (lf 1728595) (lf 1148555360443678910)) (node (lf 14429642899) (lf 4228358203) (lf 1810525) (lf 3178813)) (node (lf 999903581619568782) (lf 140200686117047) (lf 17114587351) (lf 3178861)) (node (lf 100617059360903) (lf 5436399625) (lf 1958065) (lf 105563585773596)))) (node (node (node (node (lf 2483101701) (lf 14228414548) (lf 2483101701) (lf 2483101701)) (lf 1532079) (lf 6241755205) (lf 17114783927)) (node (node (lf 7674638256168252850312) (lf 138552827412566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 6863008549520194945170) (lf 121510599237781) (lf 3547567)) (node (lf 119307817394325) (lf 68723839311917) (lf 123709890978005) (lf 3539273)) (node (lf 15100813465) (lf 106115691421873) (lf 1013431976714764448) (lf 3506557))) (node (node (node (lf 2617434119) (lf 116560312827956) (lf 2617434119) (lf 2617434119)) (lf 12684992677) (lf 6375989319) (lf 17114816731)) (node (lf 117108525703317) (lf 1499191) (lf 119311441649815) (lf 3522845)) (node (lf 1286173) (lf 139101174472885) (lf 9298167940976811344076) (lf 3408215)) (node (lf 319523) (lf 1614019) (lf 1925227) (lf 9664225296))) (node (node (node (lf 1677795333) (lf 139650191573046) (lf 1677795333) (lf 1677795333)) (lf 11745419407) (lf 6510223437) (lf 1139548160517701820)) (node (lf 47832447000599) (lf 9076653868811560468630) (lf 14564368537) (lf 3375413)) (node (lf 12819112087) (lf 35738356211759) (lf 15101321435) (lf 3375461)) (node (lf 810742502000967812) (lf 5839118407) (lf 8523735119) (lf 13087473688))) (node (node (node (lf 112710479126669) (lf 1925187) (lf 112710479126669) (lf 112710479126669)) (lf 11879686289) (lf 6107619411) (lf 9408965512754617893054)) (node (lf 14429905047) (lf 8254906427) (lf 68725718605909) (lf 3211583)) (node (lf 18143888220177) (lf 12819325111) (lf 53332690051153) (lf 3211631)) (node (lf 2617548809) (lf 180325276221448) (lf 130857723101360) (lf 117658213859356))))) (node (node (node (node (node (lf 1106053) (lf 139648446742556) (lf 1106053) (lf 1106053)) (lf 162730942447624) (lf 1925325) (lf 2056439)) (node (node (lf 13892722831) (lf 17046683715) (lf 13892722831) (lf 13892722831)) (lf 3959857203) (lf 14698602707) (lf 3252619)) (node (lf 153933775577110) (lf 9224227824150620029082) (lf 53332555767837) (lf 3408193)) (node (lf 53330676293661) (lf 17114325175) (lf 12986944728738600452128) (lf 3391859))) (node (node (node (lf 10000343173) (lf 1925155) (lf 10000343173) (lf 10000343173)) (lf 1417261) (lf 15906513101) (lf 1777849)) (node (node (lf 10403094675) (lf 139653010145376) (lf 10403094675) (lf 10403094675)) (lf 1387141674136125476) (lf 990910679573102740) (lf 3277079)) (node (lf 7969822190145161576596) (lf 68723570745373) (lf 139103053766813) (lf 3293515)) (node (lf 106113677893785) (lf 106115557105825) (lf 7315431461) (lf 3441023))) (node (node (node (lf 11208351879) (lf 138550545711156) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488437388) (lf 14966989007) (lf 1711436586065690716)) (node (lf 117108525670533) (lf 1396149973036711958) (lf 9076770979996205891734) (lf 3506473)) (node (lf 103914386186381) (lf 139100905971885) (lf 53332690034775) (lf 3178845)) (node (lf 1859747) (lf 5704884293) (lf 1958123) (lf 9664552976))) (node (node (node (lf 204809) (lf 123158187999296) (lf 204809) (lf 204809)) (lf 1450033) (lf 123709085573265) (lf 1720444884832075838)) (node (lf 10268893331) (lf 12953526455) (lf 6376087635) (lf 3522869)) (node (lf 12819062935) (lf 11732417495893935570990) (lf 15101321423) (lf 3539301)) (node (lf 3691372583) (lf 5839118407) (lf 16040714415) (lf 15771828248)))) (node (node (node (node (lf 1204359) (lf 12215148598) (lf 1204359) (lf 1204359)) (lf 876603) (lf 1794243) (lf 2056371)) (node (node (lf 82209907429036952849072136) (lf 14227955796) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3959840787) (lf 1531274456545771588) (lf 3326211)) (node (lf 101715094462613) (lf 68723839311931) (lf 68725718556749) (lf 3522881)) (node (lf 53330676293649) (lf 35738356260913) (lf 1585320401323032608) (lf 3187075))) (node (node (node (lf 13221601413) (lf 16912769148) (lf 13221601413) (lf 13221601413)) (lf 7315267629) (lf 15906611405) (lf 8389615707)) (node (node (lf 99516071190675) (lf 17047576702) (lf 99516071190675) (lf 99516071190675)) (lf 101716973625493) (lf 1540282755446358086) (lf 3424537)) (node (lf 50029725442067) (lf 106115557187741) (lf 139103322218701) (lf 3375445)) (node (lf 123708011454621) (lf 869299194305052832) (lf 195720318058532) (lf 83572547584016))) (node (node (node (lf 13356032135) (lf 13087719478) (lf 13356032135) (lf 13356032135)) (lf 7449485359) (lf 16040714439) (lf 1711436585126035516)) (node (lf 7822122132367603810436) (lf 105015642841255) (lf 14564384981) (lf 3244331)) (node (lf 103914386137229) (lf 9298023808194401697948) (lf 69825498701903) (lf 3375457)) (node (lf 368677) (lf 565253) (lf 8389501005) (lf 85772107743256))) (node (node (node (lf 83572078723204) (lf 139650862661696) (lf 83572078723204) (lf 83572078723204)) (lf 4362477585) (lf 14027432081) (lf 140204578693311)) (node (lf 100615582834823) (lf 12416622745) (lf 14832853147) (lf 3473719)) (node (lf 855771900466610318) (lf 140200686117051) (lf 17114587355) (lf 3457383)) (node (lf 319495) (lf 117661100425350) (lf 16040960209) (lf 10940022812)))) (node (node (node (node (lf 1597587) (lf 1335363) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 5436448837) (lf 2023639)) (node (node (lf 7674566190327676371080) (lf 123159664394326) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12148170899) (lf 186923151433796) (lf 3482023)) (node (lf 119307280507017) (lf 35738221977629) (lf 105180088500219139439820828) (lf 3424585)) (node (lf 15100813469) (lf 1441187619047702560) (lf 123709890961569) (lf 3416479))) (node (node (node (lf 1105927) (lf 105565196386356) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 5436465223) (lf 17114833147)) (node (lf 117110136283283) (lf 828761849185206420) (lf 12617996332616565440534) (lf 3293467)) (node (lf 14698127515) (lf 139100906021021) (lf 121510330736797) (lf 3490133)) (node (lf 123708011454609) (lf 565315) (lf 196819963920422) (lf 98965710602256))) (node (node (node (lf 73735) (lf 12214689846) (lf 73735) (lf 73735)) (lf 12819243183) (lf 8781650092566125265038) (lf 139105000063196)) (node (lf 47830433718291) (lf 9076653869361651925142) (lf 14564384921) (lf 3178801)) (node (lf 8117414157133615939732) (lf 1564735) (lf 12913288357382577635406) (lf 3490145)) (node (lf 3557138469) (lf 112163408068740) (lf 16980484269) (lf 100065759117336))) (node (node (node (lf 86321394720901) (lf 14362894422) (lf 86321394720901) (lf 86321394720901)) (lf 11879702673) (lf 5839167571) (lf 1148555360443547838)) (node (lf 118209782145171) (lf 4094124083) (lf 53332555817045) (lf 3195197)) (node (lf 999903581619536014) (lf 12953575599) (lf 17114587343) (lf 3244397)) (node (lf 100067236438178) (lf 180325276237892) (lf 1941713) (lf 10469531676)))) (node (node (node (node (lf 4630585349) (lf 14362001443) (lf 4630585349) (lf 4630585349)) (lf 1925295) (lf 7315497029) (lf 16577650871)) (node (node (lf 7674638256168252833928) (lf 139652339056726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 990910679573217476) (lf 3383707)) (node (lf 101715094446217) (lf 68723839311901) (lf 139103322218715) (lf 3162443)) (node (lf 12953329809) (lf 106115691421857) (lf 1013431976714698912) (lf 3539325))) (node (node (node (lf 4764917767) (lf 117659824472116) (lf 4764917767) (lf 4764917767)) (lf 11611185293) (lf 7449731143) (lf 17114816699)) (node (lf 99516071190661) (lf 34638307680279) (lf 122609976533143) (lf 3375401)) (node (lf 10478164982626875817996) (lf 106115557073053) (lf 8265136760400524181660) (lf 3424599)) (node (lf 417827) (lf 1630403) (lf 893035) (lf 13087408144))) (node (node (node (lf 73733) (lf 12885450816) (lf 73733) (lf 73733)) (lf 16040452263) (lf 5436448785) (lf 139104060407996)) (node (lf 47832446984211) (lf 106115288719541) (lf 15101272217) (lf 3391797)) (node (lf 14966595735) (lf 69823350956087) (lf 123710025162959) (lf 3391845)) (node (lf 98967590576290) (lf 647239) (lf 8523735087) (lf 116558433779736))) (node (node (node (lf 95118293049477) (lf 1597547) (lf 95118293049477) (lf 95118293049477)) (lf 12953460881) (lf 5839151123) (lf 3162371)) (node (lf 118209782145159) (lf 12819341499) (lf 51133398294557) (lf 3277119)) (node (lf 35736342732825) (lf 140200551866551) (lf 53332690051105) (lf 3285391)) (node (lf 3288653833) (lf 12175328519692063703106) (lf 1007699) (lf 123155772080156))))) (node (node (node (node (node (lf 1204357) (lf 12080021539) (lf 1204357) (lf 1204357)) (lf 162730942431240) (lf 1695939) (lf 2023635)) (node (node (lf 11745222791) (lf 17047249022) (lf 11745222791) (lf 11745222791)) (lf 3557187603) (lf 14430134419) (lf 3260675)) (node (lf 153933305790472) (lf 1548349) (lf 68725987057741) (lf 3440961)) (node (lf 35736342700049) (lf 17114325167) (lf 1585320401457348640) (lf 3506547))) (node (node (node (lf 11074084997) (lf 1335403) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 14832738501) (lf 16510550200)) (node (node (lf 14161207443) (lf 16912449643) (lf 14161207443) (lf 14161207443)) (lf 169328817643556) (lf 1761367) (lf 3293463)) (node (lf 7969822186296669536392) (lf 95507501207548606221221916) (lf 123709890928845) (lf 3342667)) (node (lf 123705863938201) (lf 7121298999747529801888) (lf 23891640388) (lf 3473791))) (node (node (node (lf 13355835527) (lf 139650057355316) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 16040730831) (lf 1711436586065690684)) (node (lf 117110136348821) (lf 1396146124410372118) (lf 9076798002144061472918) (lf 3522857)) (node (lf 121506572230797) (lf 139100905971869) (lf 69825498701915) (lf 3277149)) (node (lf 1351717) (lf 630853) (lf 1925347) (lf 15771762704))) (node (node (node (lf 84122371432583) (lf 12885778496) (lf 84122371432583) (lf 84122371432583)) (lf 4362477615) (lf 14027448465) (lf 1720444884831944766)) (node (lf 10268893319) (lf 12416639129) (lf 14967087323) (lf 3359031)) (node (lf 14966546583) (lf 11732696719620923932718) (lf 17114603743) (lf 3359079)) (node (lf 385063) (lf 5839052807) (lf 140203773255855) (lf 138548666662936)))) (node (node (node (node (lf 1335431) (lf 12885426211) (lf 1335431) (lf 1335431)) (lf 10994736881380318609442) (lf 1925339) (lf 1728691)) (node (node (lf 114908697059465) (lf 15772319828) (lf 114908697059465) (lf 114908697059465)) (lf 92484965266054652776169490) (lf 186923151433810) (lf 3350935)) (node (lf 119307280507029) (lf 33539064504349) (lf 51132995575837) (lf 3547567)) (node (lf 10805813401) (lf 35738221944865) (lf 123710025212065) (lf 3219847))) (node (node (node (lf 11074183301) (lf 17046683683) (lf 11074183301) (lf 11074183301)) (lf 4094009381) (lf 14832738445) (lf 8389615675)) (node (node (lf 117108257235091) (lf 139654889193596) (lf 117108257235091) (lf 117108257235091)) (lf 103915996881045) (lf 1540282755446358038) (lf 3473689)) (node (lf 1270064576834265106) (lf 139101174472891) (lf 123709890863261) (lf 3391829)) (node (lf 106113677861009) (lf 869299194036617376) (lf 7449665575) (lf 85771570872336))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (lf 7449468967) (lf 13893165199) (lf 139105067180221)) (node (lf 7822230220957683957892) (lf 105015642742935) (lf 119311441764505) (lf 3260715)) (node (lf 121508719730829) (lf 9298023808194401632412) (lf 69825364451415) (lf 3408225)) (node (lf 3557072901) (lf 5704884293) (lf 8389500973) (lf 10200834072))) (node (node (node (lf 1155085) (lf 14227767363) (lf 1155085) (lf 1155085)) (lf 11215908654132681342992) (lf 15101206673) (lf 140203773386943)) (node (lf 118209782161559) (lf 12953526425) (lf 14967070875) (lf 3506487)) (node (lf 999887088542466190) (lf 106115691372719) (lf 140202699579599) (lf 3506535)) (node (lf 3691372583) (lf 5436399685) (lf 16040960177) (lf 98966515908636)))) (node (node (node (node (lf 873787397950718084) (lf 1597603) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925293) (lf 6241787981) (lf 2023607)) (node (node (lf 7674638247921714299016) (lf 14362173526) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12550856883) (lf 121510599237843) (lf 3514795)) (node (lf 88520954912905) (lf 68723839311925) (lf 105181121531399715726917660) (lf 3457353)) (node (lf 10805780625) (lf 1441187619047604256) (lf 123709622460577) (lf 3441021))) (node (node (node (lf 1543577607) (lf 12080144436) (lf 1543577607) (lf 1543577607)) (lf 12685025453) (lf 6376005711) (lf 16980599003)) (node (lf 86321931657349) (lf 846776247694688404) (lf 122610110882003) (lf 3440925)) (node (lf 14698373275) (lf 106115557138605) (lf 139103053717661) (lf 3539285)) (node (lf 1335331) (lf 581699) (lf 24025546790) (lf 100065222246416))) (node (node (node (lf 1140924421) (lf 15772074038) (lf 1140924421) (lf 1140924421)) (lf 16040468655) (lf 1712209) (lf 139105000063164)) (node (lf 30238247673863) (lf 9076626847213796245654) (lf 15101272277) (lf 3211569)) (node (lf 8117414157133615890572) (lf 35738356244535) (lf 123710025195735) (lf 3514795)) (node (lf 3557072901) (lf 116561454579844) (lf 15906480301) (lf 105563317338136))) (node (node (node (lf 95117487743109) (lf 15033172035) (lf 95117487743109) (lf 95117487743109)) (lf 106114751766673) (lf 6107603027) (lf 1148555359906676926)) (node (lf 12282159239) (lf 8254890043) (lf 68725987057755) (lf 3244349)) (node (lf 999903581216882830) (lf 140200686117039) (lf 9371954918371161194702) (lf 3309933)) (node (lf 95668720124038) (lf 180324605132808) (lf 1941681) (lf 13087506460)))) (node (node (node (node (lf 4630814725) (lf 14362632278) (lf 4630814725) (lf 4630814725)) (lf 1532067) (lf 7315628109) (lf 2023641)) (node (node (lf 3422740499) (lf 15033262176) (lf 3422740499) (lf 3422740499)) (lf 1387141674136125476) (lf 990910679573217428) (lf 3326221)) (node (lf 119307280490633) (lf 33538661785629) (lf 123709890977949) (lf 3195211)) (node (lf 15100813457) (lf 106115691389105) (lf 1013431976446263456) (lf 3359103))) (node (node (node (lf 10134560903) (lf 123157382692916) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 7449862223) (lf 9372081034554964132026)) (node (lf 117108257235077) (lf 30239992635415) (lf 9076798002144061571270) (lf 3408169)) (node (lf 10478164998020239958042) (lf 139101174472877) (lf 9298167940976811278492) (lf 3473751)) (node (lf 1351843) (lf 1728707) (lf 909419) (lf 116557896908816))) (node (node (node (lf 1677860873) (lf 13087801408) (lf 1677860873) (lf 1677860873)) (lf 12819226767) (lf 6510223377) (lf 2089087)) (node (lf 47832446984199) (lf 101717107974297) (lf 1008925627905638552) (lf 3424565)) (node (lf 14966595727) (lf 69823350956079) (lf 140202833862871) (lf 3424613)) (node (lf 94569074278532) (lf 712775) (lf 13503584176538449985582) (lf 117657945423896))) (node (node (node (lf 112711552966797) (lf 1925315) (lf 112711552966797) (lf 112711552966797)) (lf 864788446912544912) (lf 14430150867) (lf 3187075)) (node (lf 1253401) (lf 12685107379) (lf 68725718605853) (lf 3309887)) (node (lf 53328528777241) (lf 17114325179) (lf 53332689952801) (lf 3342703)) (node (lf 162730942447652) (lf 1695949) (lf 1007667) (lf 10469859356))))) (node (node (node (node (node (lf 1335429) (lf 12080930868) (lf 1335429) (lf 1335429)) (lf 483373) (lf 1794255) (lf 2023603)) (node (node (lf 13892706439) (lf 117661971955796) (lf 13892706439) (lf 13892706439)) (lf 3959873587) (lf 8043744303020015894674) (lf 3293443)) (node (lf 1261025489527685128) (lf 35738222026805) (lf 53332555702301) (lf 3473729)) (node (lf 53328528744465) (lf 9371810785588751548590) (lf 12986944728738600452128) (lf 3252619))) (node (node (node (lf 13221568645) (lf 1925283) (lf 13221568645) (lf 13221568645)) (lf 4094042157) (lf 15906480325) (lf 2056315)) (node (node (lf 7748434236364146507923) (lf 16913358972) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103916265447589) (lf 52232641470535) (lf 3375385)) (node (lf 7969822190145161576584) (lf 95509714816837451367415836) (lf 139103322218709) (lf 3178833)) (node (lf 106113677893777) (lf 869299194305118384) (lf 23891640356) (lf 3506559))) (node (node (node (lf 11208417415) (lf 105565330604086) (lf 11208417415) (lf 11208417415)) (lf 3288719399) (lf 14027448463) (lf 1711436586065559612)) (node (lf 117110136283269) (lf 1396149973036613654) (lf 9076798001593970114710) (lf 3162411)) (node (lf 103914654638229) (lf 139100905906333) (lf 53332690001999) (lf 3211615)) (node (lf 3557138469) (lf 696389) (lf 2056427) (lf 138548129792016))) (node (node (node (lf 84122371432581) (lf 15772155968) (lf 84122371432581) (lf 84122371432581)) (lf 3288719377) (lf 15101206733) (lf 1720444884026638398)) (node (lf 12282175639) (lf 106115288703129) (lf 14832853203) (lf 3408183)) (node (lf 12819030159) (lf 106115691405495) (lf 140202699612375) (lf 3408231)) (node (lf 3691307015) (lf 118211393151111) (lf 1144045712696787118) (lf 139648178307096)))) (node (node (node (node (lf 1597575) (lf 12886237248) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 1053962173398220994) (lf 1126035161941164210)) (node (node (lf 114909770817679) (lf 138552693194836) (lf 114909770817679) (lf 114909770817679)) (lf 12282405043) (lf 186922681647172) (lf 3416479)) (node (lf 88520954929289) (lf 68723570860085) (lf 68725718556701) (lf 3375433)) (node (lf 10805813393) (lf 11806208975238779502624) (lf 123710025179297) (lf 3375485))) (node (node (node (lf 13221666949) (lf 17046986878) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 8707854109071898083468) (lf 8523833435)) (node (lf 99516339626131) (lf 846777897163571364) (lf 1540278906820018198) (lf 3490073)) (node (lf 10537361555) (lf 103916399665309) (lf 139103322218653) (lf 3424597)) (node (lf 123705863905425) (lf 869298094524989600) (lf 24025874502) (lf 9663963152))) (node (node (node (lf 1677795335) (lf 117659958689846) (lf 1677795335) (lf 1677795335)) (lf 7449600047) (lf 16040845519) (lf 139105067049149)) (node (lf 1237015) (lf 7010591510958326464662) (lf 15101272279) (lf 3309867)) (node (lf 6936696433977169445004) (lf 9298010295745849426076) (lf 69825364418639) (lf 3440993)) (node (lf 434213) (lf 5704818693) (lf 13429788191944845393964) (lf 10939990040))) (node (node (node (lf 9887797121270329483268) (lf 14228676692) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751783057) (lf 1008921229322190992) (lf 1148555360443678942)) (node (lf 12282159251) (lf 864792845495992472) (lf 9224371956933029675162) (lf 3522871)) (node (lf 999903581619568790) (lf 12953575607) (lf 14967038159) (lf 3539303)) (node (lf 3691307015) (lf 4765294601) (lf 1958097) (lf 100066027552796)))) (node (node (node (node (lf 1089541) (lf 14227767331) (lf 1089541) (lf 1089541)) (lf 1433763) (lf 7315529805) (lf 17114783959)) (node (node (lf 7674638256168252850316) (lf 15772336214) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12282388627) (lf 119311307530389) (lf 3522821)) (node (lf 101715631349909) (lf 35738221912093) (lf 105181121517887267174711324) (lf 3490121)) (node (lf 12953329817) (lf 1441187618913386528) (lf 1013431976714764496) (lf 3473789))) (node (node (node (lf 2617319431) (lf 13087703092) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 7449747535) (lf 16980598971)) (node (lf 99516339658901) (lf 846777897163456660) (lf 122610110881943) (lf 3490077)) (node (lf 981886983818403986) (lf 106115557138589) (lf 139103053652125) (lf 3359063)) (node (lf 303139) (lf 680003) (lf 196819963920422) (lf 105562780467216))) (node (node (node (lf 1677795333) (lf 138550679928886) (lf 1677795333) (lf 1677795333)) (lf 12819226791) (lf 6510223439) (lf 139104999932092)) (node (lf 47830433718279) (lf 9076653869361651826838) (lf 123709622493337) (lf 3227955)) (node (lf 10805797015) (lf 69823350956091) (lf 140202833862875) (lf 3539297)) (node (lf 99517413499013) (lf 1630279) (lf 1957999) (lf 10201096216))) (node (node (node (lf 95118293082253) (lf 15033983072) (lf 95118293082253) (lf 95118293082253)) (lf 12953460909) (lf 5704933395) (lf 1148553160883421374)) (node (lf 14429642887) (lf 4228341811) (lf 53332555816989) (lf 3277117)) (node (lf 1318945) (lf 17114341567) (lf 1843297) (lf 3342701)) (node (lf 3288653861) (lf 180325276237832) (lf 1712305) (lf 116558702215196)))) (node (node (node (node (lf 9592613182895642705925) (lf 15033172003) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 1925307) (lf 14027432133) (lf 2023609)) (node (node (lf 5570224147) (lf 15772418144) (lf 5570224147) (lf 5570224147)) (lf 169328817643570) (lf 972894631594852500) (lf 3457297)) (node (lf 6789122479188201341064) (lf 68723570810925) (lf 139103053766869) (lf 3244363)) (node (lf 15101075617) (lf 106115691323553) (lf 1013430876934635680) (lf 3383707))) (node (node (node (lf 11208302727) (lf 12080472116) (lf 11208302727) (lf 11208302727)) (lf 12684992653) (lf 7449731087) (lf 2072701)) (node (lf 117110136316053) (lf 34638307581975) (lf 8191327264458147414166) (lf 3424553)) (node (lf 10478164998020239958028) (lf 139101174472861) (lf 9298154428528259072156) (lf 3490135)) (node (lf 1368227) (lf 1859779) (lf 1007723) (lf 117657408552976))) (node (node (node (lf 1677860873) (lf 116561118134336) (lf 1677860873) (lf 1677860873)) (lf 16040583343) (lf 12396644407632502292496) (lf 69826438225983)) (node (lf 10256632912558071889926) (lf 12416639157) (lf 1794139) (lf 3473717)) (node (lf 14966841505) (lf 69823216705591) (lf 15101321431) (lf 3457381)) (node (lf 98967120789636) (lf 5839052807) (lf 17114718415) (lf 123155503644696))) (node (node (node (lf 9731956871) (lf 16912449603) (lf 9731956871) (lf 9731956871)) (lf 1466419) (lf 14698586323) (lf 3195139)) (node (lf 18143619768329) (lf 12819325083) (lf 53332555767885) (lf 3350935)) (node (lf 35736342732817) (lf 12819292335) (lf 53332555735073) (lf 3482023)) (node (lf 1333091880531165192) (lf 1679555) (lf 679987) (lf 15771861020))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x12aa457c3dd0955 0xb5a458c3e30a8e 0x1d3a167c2cf0c0e 0x22ce35582d78f12) (w 0xd0415b48b58b0a 0xb4a45bc0c103ae 0x18a433248b9851e 0x22f623984ac9177)) (q (w 0x22fe1b583750441 0x1d6a460c5fb0cc9 0x1cdc25848c38f26 0x231608386a70d36) (w 0xac2463c281053d 0x12f2464c33705ce 0x1cda465c6170ada 0x233e38788cd8f3e))) (q (q (w 0x1a4e349876b0b69 0x234e25888d18e7a 0x1b9246ac3dd03d2 0x236635388d78f3e) (w 0x236e14081030586 0x1d3446ec7930f21 0x1614470c64311bf 0x2471c5cb0a0a)) (q (w 0xb02472c04f00ae 0x8341b088e783c6 0x434086830d96 0x1814304866e91d3) (w 0x127401783d291d7 0x1a9a476c47f0936 0x23c625688ef919a 0x23ce33285fd0585)))) (q (q (q (w 0x1a4434a87a30dda 0x103a47ac73b0e7e 0x12b247bc5630ab2 0x182424e48f98bfe) (w 0x18cc32948fb8ca6 0x23fe239848c91fb 0x3a4480c6170981 0x24163cf879c9207)) (q (w 0x241e07180e50029 0x12fe25f86050989 0x13162ff8313053d 0x242642188fd1089) (w 0x242e450819f10d1 0xdce1b483730441 0x195a486c197024d 0x2fc24e490f8c66))) (q (q (w 0x1cdc3cf872a9223 0x24563c987029227 0x243a48bc78d0e39 0x1e7c3a549198672) (w 0x162448ec79d1237 0x2486489848e923f 0x1e0634d87810c01 0x2402491c7890db9)) (q (w 0x20e4422847d0ae2 0xddc33949259076 0x1dac3bf873c924f 0x24ae46b86d89253) (w 0xb4a496c383059d 0x1cb2497c6190706 0x24ce3a689318f26 0x12ac48dc91b0e6d))))) (q (q (q (q (w 0x24de34d86d8926b 0x1c243a9c7550ea5 0x24ee48a86da9273 0x24f634786db0541) (w 0x130249fc7890e5d 0x1a543d349418abe 0x251631986549287 0x1c024a3c35b0cc9)) (q (w 0x1e7c3c749498f3e 0x1a8635080de9297 0xa924a6c8d70e01 0x253e1c787051246) (w 0x25463f680bf0fed 0x5b24a9c6070561 0x1b941604955831a 0x256614082a092af))) (q (q (w 0x256e30886131135 0xe52344c6890d49 0x1a5435b46a5929a 0x223c05f88428d6f) (w 0x211405f889092bb 0x1b3c3a4872292bf 0x18924b0c20d07f6 0x185431249638c26)) (q (w 0x2cc14982b092cb 0x1a44397849292cf 0x4ee281813b0d6a 0x1ad6106868d0da1) (w 0x195a368c8c10955 0x15c44814969868a 0x25ae0c681209207 0x254405b80b91071)))) (q (q (q (w 0x25b629a849c92a3 0x1b6a4b7c2330441 0x174432d49718f26 0x1b824bac53712e7) (w 0x1cc24bbc7330eaa 0x123c4bcc75f0efe 0x24cc2c5497b8b52 0x25fe1a282b092fb)) (q (w 0x1e721bdc37b0441 0x24ec1cb49499292 0x260e2ff84909303 0x25f424942a38546) (w 0x26163aa873292fb 0x21824c3c5010fc9 0x196a4c4c8930362 0x157c25f498b8b92))) (q (q (w 0x263e3cf8764931b 0x18bc33249918eb2 0x181430682d49327 0x265e4c885b4932b) (w 0xb524ccc52b0b2d 0x17fc247499b8c32 0x1b3e367820c933b 0x16724cfc6110c49)) (q (w 0x16624d0c1990aca 0x14bc4b449a389d6 0x269e46084ac934b 0x3a440e8873120d) (w 0x26a630d82d4920f 0x26ae0df81c11016 0xe4a4bfc28f12fd 0x1b94162494d929a)))))) (q (q (q (q (q (w 0x248c3ca49ad8d36 0x1e524d7c29f1247 0x248c32349b18f12 0x191a4dac2a51367) (w 0x235c3c749b78a12 0x18a41ad86470582 0x1f6c17588389373 0x1f4416f87d29377)) (q (w 0xb941758830937b 0xb9442649bd937a 0xd6c16049bf8fb6 0xd6c4a682c09383) (w 0x245648a8790929b 0x1e4c35e49c38726 0x1c124e3c6db138b 0x15d24e4c6bf0f12))) (q (q (w 0x26cc14e49cb89da 0xc4c0c1894c939b 0x1e8c39f86d0939f 0x1ba437686910d2a) (w 0x1b461ad85490582 0x1e8c39dc7890e75 0x17fc4a389d18956 0x1b462a486d10bfa)) (q (w 0x1d3c389c7890e25 0x16244eac3f713a7 0x2766319866e93af 0x1ba63d187890dd1) (w 0x1eaa4edc6650582 0x1e1c34049dd80c2 0x278600086cb13bf 0x1afa4f1c3430441)))) (q (q (q (w 0xcc44f149e58f12 0x44ef871e93c7 0x23842c049df87f6 0x279e305867891c3) (w 0x27a634787910c8d 0x162c46fc8df0c8d 0x27b6140829c93d7 0x12aa4f7c28f0565)) (q (w 0x1e4c38849f18a92 0x148c27749f38e5a 0xd6c1ca49f58266 0x27e614082c093ef) (w 0xcce19983470441 0x19924fdc1cf0b51 0xbfc1c349fd923a 0x1a2a1c3c17302da))) (q (q (w 0x1d6c2d2468b8d1a 0x8e4110468d8d1e 0x22e415982b106f2 0x23343c7475b851e) (w 0x28063aa873e93ff 0x25fa501c1cf03f9 0xd6c4fc4a058182 0x28263148646940f)) (q (w 0xe4a505c3670751 0x1612506c5851272 0x270c3234935926a 0x24ee49d8392941f) (w 0x237c2c24a11853e 0x284e48d858491bf 0x88250ac3830ce1 0x2454322463b8c76))))) (q (q (q (q (w 0x286646e86a8942f 0x1b0c50dc7550e2d 0x1ac250ec20307ee 0x287e08486b18d32) (w 0xdca510c5690981 0x6441d783ad0676 0x289606781069447 0x1e52513c3c70915)) (q (w 0x17ec2464a29927e 0x1e5439986471457 0x1b7437086910d2a 0x1a0c34080008d2b) (w 0x1cce34d89568dbb 0x17fc348872f0919 0x1a54323829f0f2a 0x1cbe35481088d23))) (q (q (w 0x124c10089c50e59 0x9441d34957878e 0x22d408449c584ae 0x28b61b782d2916b) (w 0x41a517c13102dd 0x33c1634a3180ba 0x28d603183f49467 0x190a51bc3150d21)) (q (w 0xa3c1574a398836 0x28f622e87b29477 0x1b1216bc2d70d7d 0x1a6437746bf8d32) (w 0x1a6634c86e28d8b 0x278410646e392b2 0x25662e486428ddf 0x162a4f0c2df13dd)))) (q (q (q (w 0x1a5414f49ef93a6 0x28dc18a86958bfa 0x1b2e365820c946f 0xfea51fca290919) (w 0xca4110471f8e3e 0xd0419782209483 0x291643387f11487 0x1e4424585fb0c8d)) (q (w 0xfca523c68f0e5a 0x13ba524c58b13a6 0x18e42b58a4b8266 0x1b6c3c986a8949b) (w 0x29464618710949f 0x1af2529c6bf0401 0xb41584a559186 0x296611c82b094af))) (q (q (w 0x1a961ad86a51381 0x1ab438ac77f0e29 0x123a52ec10914b7 0x17f44a34a5f93e6) (w 0x1b943ce89c114c3 0x6242c4874b0d36 0x298e03981548d37 0x2996347872d0925)) (q (w 0x162a533c2df1475 0x2392534c1091166 0x22e2535c6830d02 0x5f43f84a6d85be) (w 0x17f43324a6f8312 0x41a539c9c114e3 0x24c43544a7591b2 0x122a53cc48f14ef))))))) (q (q (q (q (q (q (w 0x19ec0004a7b89fe 0x1cb4246467b8cfa 0x1dfc360467d8d1e 0x161253ec6ad0d83) (w 0x1a641504a7f82fa 0x18ee2e3863a9503 0x4541c0d5020d 0x1a06341868111ca)) (q (w 0x1c14341c7890d55 0x27c2472c1030d57 0x19c2509c5491426 0x11cc4f84a858c66) (w 0x2184171884e950f 0x42452782a09513 0x2a3602c81089517 0x552547c2810589))) (q (q (w 0x1d2c2c24a91831e 0x2a5603181069527 0x2a5e314835b141d 0x25a54cc1cf0401) (w 0x17f43234a9b80ee 0x1b6c3c88a9d853e 0x246c2c4468f8d1e 0x296c08346db8962)) (q (w 0x296e13c80968f23 0x29a54fc0631531 0x287c3ab4aa1825e 0x1e643708a9c9547) (w 0x2a9649c858a953b 0x1b94553c79f0d75 0x2aa602683f68dcb 0x130249dc93b0539)))) (q (q (q (w 0x245c3a34aab88fa 0x154e2a9874787f6 0x1fc248bc26b072d 0xcd45204aad8642) (w 0x2abe11c834c9483 0xd42052c0a5090d 0x19ba1a5c34b0426 0x28a424543518aca)) (q (w 0x239647283969563 0xe5a559c47d093d 0x1d6255ac31b02f6 0x39c169479f8f3e) (w 0x28a43234ab785ca 0x18c1014a2991fe 0x21f4052860e9573 0x2962e3840d0b8a))) (q (q (w 0xeb41d4826f1481 0x2af626789629577 0xaba55fc4f10b35 0x8dc32a860b0466) (w 0x2b0613883ac846f 0x262561c27b0759 0x1e243d14ac58102 0x2b2626a8624958f)) (q (w 0xea24a1c9431175 0xfe2565c3ad046a 0x26c43ae49f393e6 0x7fa566c6451363) (w 0x295c53341ff8d7e 0x155425e4a57851e 0x244c2464acf8906 0xce44538a4095a3))))) (q (q (q (q (w 0x2b563aa876c95a7 0xcae195833b0441 0x40256bc5650ce5 0x9dc1104ad98d62) (w 0x2b7613b83ae95b7 0x1d9256fc3c7091d 0x28fc323494b9296 0x16d456a8716947f)) (q (w 0x7741574ad587ea 0x1d9a570c2130522 0x252c2d74ae38f26 0x12402582d49297) (w 0x2b9e52883f495cb 0x2ba62ec85db12c1 0x7d2575c03103b9 0x18344ca82d304ae))) (q (q (w 0x2bbe01f812695db 0x2ec09480250565 0xc8428782a295e3 0xebc1b6832a8547) (w 0xcac5054af3875a 0x2bcc13b82710442 0x2bd61388a409417 0x2b7257bc8d1095d)) (q (w 0x1e243ae4add866a 0x19244d885a68ebb 0x1d8257cc5cd0396 0x25e42d24afb8eaa) (w 0x1e7649b879c92f3 0x1da249bc5c90ca9 0x210447b4ac7958e 0x9dc1b948f7906e)))) (q (q (q (w 0x1daa57ec3a9075e 0x2b8c396476b8efe 0x2b8e2398ade8e5b 0x167257fc4610b39) (w 0xc8c57c4b018abe 0x11842ad859c9607 0x2c1e296859e960b 0x22ea3b2caa70ec9)) (q (w 0x26c43244aa786a6 0x1b7c15146498b56 0x25dc24842a38e62 0x78406782d492ef) (w 0x1d7e3bf875e9613 0x2c2e09380230245 0xacc15882fb155d 0x2c3605b82b6955f))) (q (q (w 0xdcc587c2510759 0xdca588c3351482 0x2c4e1d483af04ea 0x9bc58ac08104c1) (w 0xcd45208b1106e6 0xdb456d4b119626 0x2b6e1d483af06ce 0x8822c7c58f0759)) (q (w 0x4c41814b1786ce 0x18641b882d08607 0x2aae2648aaa9633 0xada58dc3c10b51) (w 0x54a58ec023004a 0x19544534b1f8262 0x1cde3cf87369643 0xf741e384af0b52)))))) (q (q (q (q (q (w 0x25be129896e8f3f 0xebc15882b70522 0x1d5438b83f69647 0x2c9605f849e8e2f) (w 0x2c92593c8bf1581 0x108c2cf4b2988fa 0x1a2e34580009657 0xfe2596c55d097d)) (q (w 0x2c3c1684b2f80c2 0xdb45204b0f86da 0x2bda598c3af075a 0x2040b94b3387ba) (w 0xdee1c0837a966b 0x19c259bc2190699 0x2cee1a98b398bae 0x19c412dc25b05a1))) (q (q (w 0x2cf630c86330702 0xa3c45c825705a9 0xaca5a0c221167f 0x15744804a5994b2) (w 0x297e52f83f49203 0x5ca385c70d0e15 0x2d0e1bf82cf04b2 0x26a5a2c251059d)) (q (w 0xf742da4b4788da 0x1d6e59f875a9693 0x2d2e1b886191171 0x2d361478b3d13c5) (w 0x1cfa5a7c63b0ce1 0x2bec357473f9286 0xfc02180909287 0x67c1b983ac95f7)))) (q (q (q (w 0x2c00180ca96a3 0x2d5602382d096a7 0x12723b4c7890ed1 0xdb456047898a4e) (w 0x2b0619e832d0442 0x166212ac2550c75 0xcb41104b578a82 0x8641a74b59867a)) (q (w 0x2d141d64b5b841e 0x9c24f4b4586da 0x181405e812916bb 0x2d861b782ce96bf) (w 0x1fba5b1c6290cc5 0x18ea5b2c8570636 0x2d9e33b86730bc2 0xaca5b4c3530ce5))) (q (q (w 0x23ec30685d315d6 0x135c29389110946 0x39c4974911817e 0x2bd456d4aeb851e) (w 0xdf43394af59662 0x19525b5c63b0442 0xac4591860b0b82 0x19da591c3390752)) (q (w 0x77233ac6750c06 0x19de0de80290476 0xa620f9c1bf03e5 0x171c31e42998382) (w 0x179e2e185e68c7b 0x16821f4c3bb07d1 0xef424345a1877e 0xf4e1dc83d2890f))))) (q (q (q (q (w 0x7d21eac3b907a9 0xeec1f541f5837e 0x7760de81dc87d7 0x77a0ecc1bd03b1) (w 0x6f40ed41df837a 0x29b630a8a6c83b7 0x2baa5a5c2db1695 0x13345944aeb85ba)) (q (w 0x25be0de896e9653 0x173a464c0b71191 0x6ec14645cf8b76 0x17762de85dc851b) (w 0x295a522c80f1489 0x185455b4a5785be 0x8de1a18236956f 0x2c4a570c21d15c1))) (q (q (w 0x18145764b138336 0x23b620588ec95db 0x2c42574c5bd15d1 0x6dc4744b118336) (w 0x1a1e343800091d3 0x233fc67f0001 0x1a5c00f40018d0a 0x1a16363820c803f)) (q (w 0x83234bc6c90419 0x1b5c146420d8d9a 0x1b1e38d83fa851b 0xfea364c71d07f5) (w 0x1c8c1fd46cd8e42 0xfee39283fa8daf 0x180238dc7830c01 0x1e4c38d46018f0a)))) (q (q (q (w 0x1a7e3bf869e8e37 0x1ae2357c7550d5d 0x1c3400f46b98e1a 0x1a163c58684803f) (w 0x1bca363c78b0d8d 0x1e3433f46f38f1a 0x1a5e3c686968cff 0xa32364c78d0d91)) (q (w 0x1dec000428d8f0e 0x8363bd820c8003 0x1aca366c77b0d99 0x1d2439446b38e92) (w 0x1a1e3a486868e1b 0x1a7236bc7490dad 0x21f400a469d8dfe 0x101620280148dff))) (q (q (w 0x521dec3bd0029 0x204400a43b98772 0x1c8643d80148e3b 0x521d8c3b10029) (w 0xefc00a43bb8776 0xffe1ff8014877f 0x52205c40b0029 0x217400a472390de)) (q (w 0x1ca644080148e4b 0x523a4c8850029 0x212c00a475590e6 0x1dfe3ec80148ef7) (w 0x523c1c8770029 0x1eec00a4785906e 0x563fa80148f0f 0x103a009c013081d)))))))) (q (q (q (q (q (q (q (w 0x24207478b902a 0x3e007840e8013 0x1bfa207c8270f15 0x70c2d046ff904e) (w 0x1c760da871c8b43 0xec2390c8250e41 0x70c1df43b19026 0x1c8e40c8722877f)) (q (w 0x1ca2392c80f0e49 0x20bc3a447299056 0x1d5640e87548e93 0x1dfa3bdc80b0ef5) (w 0x20843c1477f8f9e 0x1e1640387848f07 0x523c3c7b10f0d 0x100447640158fd6))) (q (q (w 0x1e360e785a68f17 0x177c00780090779 0x20023c9c48111d6 0x1bba3d8c313062a) (w 0xa7c0e682850506 0x940ee47bb854a 0x27ea3ecc2b314b2 0x1b1416147f59186)) (q (w 0x90432b48118f52 0x8ac20d8960902b 0x106e2d385a90b76 0x12c423d83df0db9) (w 0xc6c3f64827895a 0x11842cb4837862a 0x95611a82549097 0xeb41d486730cea)))) (q (q (q (w 0x217630b857106ee 0x21be36f875f0b4d 0x2c5a439c9810539 0xebc1d4826f04ea) (w 0x9bc1b683ac90ef 0x24243dc87716b2 0xaba43ec25304ba 0x2b841488881805a)) (q (w 0x8dc1298221110b 0x23b659183af0752 0x260623b847513bd 0x4244efca770925) (w 0xfe258bc50315c3 0x150426349ef93de 0x24c44ce829e9647 0x1a54348499d92e2))) (q (q (w 0x184c26586248d23 0x7940f586ee8d2b 0x2dbe319867296db 0x772476c33911d9) (w 0xabc158802d047a 0x2dc632d86570c16 0x221614888850561 0x9d613a826f0441)) (q (w 0x264a5b9c0d10db9 0xafc08249938a8a 0x18242614b758406 0x4140fd82c696ef) (w 0x2de60f485b083f7 0x80a181c2910605 0x19ba5bdc107057e 0x1bba5bec5d70a82))))) (q (q (q (q (w 0x80416081d1050e 0x6e40db81fc8ddf 0x15a424189f496ff 0x3c405349f58c6a) (w 0x2bc0978293090a 0x1afc3588b7a814f 0x38400086a296f7 0x1ed40d387ee8003)) (q (w 0x79c4c0848a81c3 0x81410181d10b46 0x2e0606881028d47 0x264c5c1c91d0b09) (w 0xb0a5c2c4f30a8a 0x28b25c3c0d10512 0x186c14782db01f2 0x2e2e279848a9713))) (q (q (w 0x13cc5c6c5450b09 0x185c2b88b6e971f 0x2e4e30b8b6e9723 0x41c10182bd0e35) (w 0xdbc1bb8858857b 0x2e5e16d8a3a972b 0x24145ccc8c10919 0x16143a6874b1262)) (q (w 0x195a5cec4f11737 0x83437b4b9f8c6e 0x1a0c08446f7864e 0x2e3627b8b8c9743) (w 0x1fc25d1c23303b9 0xf4a5d2c7b7031e 0x31c3924ba78062 0x2dec53586ca9753)))) (q (q (q (w 0xc5c1ca835506b2 0x1afc5bf870b072e 0x16d2535c6b11702 0x31424e4bab83d2) (w 0x12725d7c535175b 0x4c3924bb1818e 0xb025d9c009001e 0xf1c1fc4bb58bfa)) (q (w 0x79c1624bb780c6 0x2400787489773 0xddc1d54bbb9156 0x29bc5c487ee977b) (w 0x3545b94bbf82fa 0x1b1448288f296e7 0x162a479c7570e96 0x19144524bc18a02))) (q (q (w 0xc925e1c5bb0b7e 0x191c17886850de2 0x1bea0fdc1fb1456 0x8361788365041a) (w 0x191a1b2c5bf0c85 0x92c33146f18c5a 0xecc24546fb8492 0x22fc5c94a2b876e)) (q (w 0x130a5e2c9450ba6 0x1dc42e74bc781f2 0x8ac20b8bc98d8e 0x16ec5e44bcb8b76) (w 0x8025e6c22b1793 0x1a143694bcf838a 0x1b1c39346d384da 0x2f4611585ce8e4f)))))) (q (q (q (q (q (w 0x2f4e14782db0561 0x2f1258ac37f1629 0x2f1642c88551016 0x2f561da83b31469) (w 0xa3617b828d0d95 0xdc41d3833516cd 0x91c16342f785b6 0x9b20fdc1fb0492)) (q (w 0x19fc10086d5048e 0x35424983cf0b46 0x8ac0fd80ff01a2 0x74410040ff9456) (w 0x2f5e12482c083f7 0x8021b2c5bb06c9 0x192a5ecc1b9036e 0xf343464bdb844e))) (q (q (w 0xc2c3784bdd8b96 0x2f7e0cd8bbc8de3 0x16d25f0c57110d5 0x10f42d74be38076) (w 0x18c08444398872 0xce419b880097cb 0x2fa619c8bd297cf 0x2f425f1c03917c5)) (q (w 0x15c44564beb882e 0x2fbe1a982c097db 0x1c7a5f8c0630401 0x4c3bd4bf388ae) (w 0x10ac2b68009001e 0x243c4a28bc509ca 0x211c42c88550672 0x34433f4bc590ae)))) (q (q (q (w 0x182c32b4bf581aa 0x1ad43bb4bf7856a 0x19825e8c5bb17a2 0x19925fcc5bf0b7a) (w 0xb125fdc3570c62 0x9b414386d517ea 0x10742d24bf58da6 0x2ffe03183f697fb)) (q (w 0x152c2c484370cc1 0x300e2dd85a69803 0xc92602c3570725 0x1b541058bc30de6) (w 0x2162105c26d17ea 0x115c1fb426d8ae2 0x1b5601883b8864b 0x169a379c45d07f1))) (q (q (w 0x174c0ee4c078b9a 0x2a0e0278a829813 0x2f6a04fc09f0919 0x15c1024bdb8456) (w 0x1abc0814c0b83a2 0x2ea65d4885e981b 0x303e35686c10405 0x424608ca7d0409)) (q (w 0xce44158ad29827 0x30561a9866495a7 0x12fa36ac1bd0da9 0x219c5d94c178a82) (w 0x30665c4884c9767 0x190a60bc3d7182d 0x2fb44934c1b8b46 0x9ec3da4927915a))))) (q (q (q (q (w 0x307613d87c897db 0x14f260fc5bb0b49 0x2762610c49f084a 0x174c4a24c238bbe) (w 0x22141104c258686 0x5b40a28096984f 0x1fc007856f08ca 0x119404b414581ee)) (q (w 0x9dc1d54c298106 0x30ae1bb819116ce 0x33c2c288b3020d 0xc2c6024c2d8a82) (w 0x99413486ce980b 0xbdc13b8b66985f 0x1d5217bc61906e2 0x225c0098009001e))) (q (q (w 0x274e4e983f89863 0x2e843824c338b12 0x301261ac3971743 0x24143324c378e16) (w 0x1ac45f24c398e02 0x30f62c58c3b8eae 0x80a61dcc3b0b09 0xfe261fc3951392)) (q (w 0x4b409e4c4194ba 0x191c617862b0d66 0x1ae446e8b810de2 0xc6c3ab874d0d62) (w 0x1b2c0fd86dc825b 0x41c1aa80d1057e 0x1ac435f83931506 0x4f6323879b0e16)))) (q (q (q (w 0x30fa0fdc3c715c1 0x162a359c1e306b2 0x2e841c946b993aa 0x2e8661c839293ab) (w 0x162261cc1e10401 0x2fec4b04aa39546 0x310e23a848a97f7 0x2eda613c9e3184d)) (q (w 0x2e1c3404c4594ba 0xf1436286b10e3e 0x162c4f787570796 0x2414333468180c6) (w 0xe544a48666988f 0x241453082c29893 0x22fc5b34a6191ae 0x31363b282029897))) (q (q (w 0x313e356871507f1 0x9dc13888bf169d 0x31461e583f4969f 0x35426386dd07ae) (w 0x802629c0cf01a2 0x31560f485a914aa 0x2f4e19b80c517a5 0x197c62bc98f16f1)) (q (w 0x152c2c586810e96 0x7a410046818a8a 0x29d653a82c698b3 0x2de262dc35f0d9d) (w 0x263c62ec2c70cbe 0x7a408386a711ae 0x9ec0cd83aa98bf 0x2de421d85b498c3))))))) (q (q (q (q (q (q (w 0xf5c25f4c6383d2 0x1bbc3438c5a98cb 0x80c100826703a2 0x1a8a133c6c50d7e) (w 0x24c45ee868d01fe 0xb7c34a46a391ba 0x8f45ce865a98b7 0xb7c51d8a5703ba)) (q (w 0x127c21283d2973b 0x140598c67893a 0x14f40c78092800b 0x31a6203808308ca) (w 0x22ea4e1c9c31411 0x97c5b54b839706 0x31ae6128b9313b2 0x7d246cc8d9170d))) (q (q (w 0x22e416885e101f6 0x2b82636c28f0cea 0x1ab438a8bb70af2 0xb7c45c80cf020e) (w 0x14045704c6f878e 0x250e4a1810898e3 0x772639c1c50b52 0x31d616f8a3b14ae)) (q (w 0xe4c0e2830514cd 0x1a0c36087050402 0x29b41a981090d5a 0xa3c16f82d503c2) (w 0x31e653e820098ef 0x31f60e28c7b8212 0x20044538a431476 0xa3c16a81e1167e)))) (q (q (q (w 0x32062e9865498ff 0x31da641c22113c6 0x32163098c7781f2 0x1c5424f83c107e9) (w 0x41c1dd86ad018e 0x12f406780f707ae 0x11f426580050982 0x17343244c878c26)) (q (w 0x215a644c1cb0632 0x202c42a8c6b18e2 0x17240e585aa9917 0x287c32d89610ec6) (w 0x16ae57084f109e6 0x2fea645c6131915 0x16ac50f82070f52 0x914622857908ae))) (q (q (w 0x196c31b85d30442 0x13c427984ff12d2 0x31c442b8ae1068a 0x1fbc6458859040f) (w 0x321c42683c7162e 0x2154405884910a6 0x16ae0318c851012 0x2f3e3608bcf13c1)) (q (w 0x41c39286ad0182 0x33c07d80f303c2 0xa3c30988b905a2 0x18a446f4c8585be) (w 0x28ec0f08c7c9917 0xdfc07c8a4505aa 0xf1c58b87f1190a 0x316c14782df10be))))) (q (q (q (q (w 0x18c30985ab108e 0x29b4335860e8b57 0x189425a84b70b42 0x31f616f828f0c26) (w 0x316c3098c7710bd 0x171425a860e98b7 0x184c63e86250b8e 0x25d225ac2df051e)) (q (w 0x200c4558bbb1486 0x278c1a287fe98ef 0x7d40058c77173a 0xf1c6388b1718fe) (w 0xa3c16f82d5167e 0x15bc4d58a6d06a6 0x150430980f90ad2 0x12d625a8c5b05be))) (q (q (w 0x22d624d84f11169 0x1fbc5b2850911bd 0x316e00483d2973b 0x13c40628b6511bd) (w 0x31de42b849b093e 0x127415a8425174d 0x2e765ce885698fb 0x316c06284250939)) (q (w 0x215c3148c77173a 0x109462d4b9d90aa 0x25ca63bc49d093e 0xaa43bd800f0a62) (w 0x2e7434a8c77018e 0x142b4856f04da 0x211c2a0847d0996 0x81c1364b9d90aa)))) (q (q (q (w 0x21341e38b170fde 0x202c4248853173a 0x12d4423880910aa 0xb1a103c0630b56) (w 0x177c33a835303d2 0x235c07b84bd07d2 0x130406781070d4e 0x12d623e86130996)) (q (w 0x106a2d5c82f190d 0x7dc60085a90766 0x6ec2fe828703c6 0xb0c1638993072a) (w 0x1aa446185ab06b6 0x1c14353890511ae 0x33c08386830e9e 0x11f430984cb0982))) (q (q (w 0x314c08341f7896a 0x1dbc3b686b11436 0x182411186cb16f2 0x19d43398b670bae) (w 0x20641a9835506b2 0x12d6436888b102e 0xb042d5c6c50edd 0x175c13f8b9d8b62)) (q (w 0x2f92629c66f0c1e 0x32163618c7f8d5e 0x290c646c38516cd 0x71415a8c8f8682) (w 0x223440c8c850402 0x142418d8a0e9923 0x235c5c386ee941f 0x42439186a70066)))))) (q (q (q (q (q (w 0x80c060826504d2 0x222c40b8c851922 0x1fdc05387f710da 0x314c3058627141e) (w 0x20644468c6b111e 0x1bba642c1e9096a 0xe545c38a8304ca 0x1c2c36286b10d7e)) (q (w 0x16c45b5876f0446 0x321447585d70bc2 0x206425a85a103d2 0x21b4445888d102e) (w 0x285c1c944b58c26 0x152c2a286d6942f 0x1ace13286b2990b 0x32462a585450e3d))) (q (q (w 0x1ac435f8c2f0579 0x1ea43d085ff050e 0x1c7c317899313b6 0x1a1c648869b08ae) (w 0x3441e583c516e6 0xaf61ad8a7501aa 0x310615e84591881 0x32445b981d118a9)) (q (w 0xaf41ad8a751882 0x16a40e586ee9883 0x1e8436286bf1186 0x2582377c6650f52) (w 0x18bc4a686a5044e 0x116437785fd0c62 0xaf4620869b08ae 0xd6c53a80d101aa)))) (q (q (q (w 0x2364083469b8d66 0x1a6a352cb730dba 0x12d4448869b83d2 0x7dc40b888b10da) (w 0x203c643885e83ef 0x7de103806303ee 0x31c225ac4f115c1 0x2dcc08348d9878e)) (q (w 0x41c23b8a789883 0x72c3658b730dba 0xd541e38c5503a2 0x11d45c54a7986b2) (w 0x115c22c86d71717 0x1c541018bb7185e 0x1aa435689310d82 0x2a0c53c4c87878e))) (q (q (w 0x2f0a53cc355190e 0x2e4c5bd87970716 0x307c45487630ebe 0x31525bdc35b06a6) (w 0x175c2d94b93836e 0x220c3878675131e 0x2e4c53c83b517aa 0xf1c1a9835b16f6)) (q (w 0x16945f58bb68b67 0x1b9c37588c30e2a 0x1dcc36582870582 0xf1c62a81d10d4a) (w 0x23643b9ca7501aa 0x29e63598c3f04d2 0xa1c399c7330d75 0x72c3b986cb0406))))) (q (q (q (q (w 0xf1c62a81d10d4a 0xe3a3b9ca7501aa 0x99419382031392 0x1a9437a87730412) (w 0xf1c62a81d10396 0x29e2104ca7501aa 0x29745ea43278b66 0xc9c4a18c1e8b67)) (q (w 0x16a2193c5b3078e 0x1bd60db8bd914aa 0x1dce45580131775 0x1cc453cc7151469) (w 0x1bd40f4832696f7 0x31e40834327878e 0x1cce39982009727 0x21a25ddcc470e95))) (q (q (w 0x184c6358bd598e2 0x80a5f5c867101e 0x235c360845d17ea 0x317c35386ad1866) (w 0x72c3658b73020e 0xd7c1b08c5503a2 0x311e432885b101a 0x8842bc82450ddd)) (q (w 0x174c3138637188a 0x21a41a2865b12d2 0x35457084f10a02 0x21ac6238a7501a2) (w 0x219442d880d17d6 0x2c5c3f88867101e 0x7dc19383c703d2 0x22d20fbc20700c6)))) (q (q (q (w 0x2242193c47d0996 0x222c15e86ef8ae2 0x150419383b3102e 0xf5c1fa42bd8782) (w 0x3dc35684c30e2a 0x31c1ff88b58212 0x15a42b78c7718b6 0x142b8882f1156)) (q (w 0x1bbc23e84cb064e 0x2fae2a0861306b6 0x130c1eb8a5d1469 0x184c377847d0996) (w 0x235c4828a72988b 0x11f4265849c94e7 0x317e3538108988f 0x33c6228a7394e6))) (q (q (w 0xaf42a08beb14ea 0x2fae3d48666857b 0x28d215ec1e90579 0x2ea2622c71507ae) (w 0x15a42b78c77116a 0x150430983270782 0x11f4265800510ce 0x81c03182bd10be)) (q (w 0x15c445442bd83ee 0x321c62086ca864f 0x82245ac3c70dea 0xc9c45a835511b2) (w 0x1bd462a81d10396 0xf1c2d98b170d66 0x24e42c242098536 0x8260f48208864f))))))))) (q (q (q (q (q (q (q (q (w 0x7a42a0835b14e5 0xd144ba42098412 0x15bc5d98bd50b67 0x22d658b87f10ad2) (w 0x24e62b4856f1765 0xaf410483c71169 0x7de031820703ee 0x81e0f48c4d0b69)) (q (w 0x41a104c0f9125d 0x22d610182bd94fa 0xb4445c81e1019e 0x78416a4a73851e) (w 0xa3c16f820894fb 0x2f5627885849753 0x59e0b381590125 0x2c4455d825f1481))) (q (q (w 0x161255dc19b1626 0xddc1d34b118a02 0x312c19a82771883 0x206417b8890989b) (w 0xcdc1d34c87909a 0x31b433a87ef0be2 0x38422e8bb698db 0x14045328add0e22)) (q (w 0x21544058bc50442 0x31b41b8837506d6 0x18c1c483c7162e 0xdae6398a3a81c3) (w 0xf1c58b8803066e 0x18c64380e110b2 0x2f16284858481c3 0x306617486951831)))) (q (q (q (w 0xc145f385011915 0x29cc6378263074e 0xba403183c7162e 0x31be46185a898db) (w 0xcd43ff87eb0441 0xdb41b3836b066e 0x18c1e38b1718da 0x9c4110436b85d2)) (q (w 0x2214511827784ee 0x215440587ef066e 0x18c1e38b1706d6 0x3841b5cc1905d2) (w 0x38630982e90d2a 0x20644468c4d1121 0xddc0c888029833 0x171c33788aa989b))) (q (q (w 0x7040de82ae98db 0xe9c62683ae98e7 0x3064626cb1704ee 0xba463986130d2a) (w 0x31b62e18c6c990f 0x31b41748885190d 0x312c4014c878c26 0x321c19b83350fd6)) (q (w 0x18c60c83c7162e 0x184c63682e90d2a 0x1c7c27b85829833 0xf2c1e286a51922) (w 0x1d5c3b783f918c6 0x88c133845d0e32 0x34406a87bd0fee 0x29d455d819106e6))))) (q (q (q (q (w 0x7a41d383af06a6 0x2234445886d04ee 0x99a352c063102e 0x29d438c80d101aa) (w 0x88c22e81e9176e 0xdcc3d687fd0fe6 0x1bd458b8abb0322 0xebc1a98063078e)) (q (w 0x229a133c277074e 0x171c2e0865518e2 0x31cc03183c704ce 0x99e4428c730d4a) (w 0x1a0455d845d0f79 0x1fdc314850911be 0x2234445886d111e 0x1a961748819102e))) (q (q (w 0x2c5c638cc7117cd 0xcdc3528063078e 0x99e13383050672 0xba434a80e11832) (w 0x309445f40e183ee 0x31342b888aa8d4b 0xaca60cc88518e6 0x31c460c4c4d8c16)) (q (w 0x1bbc03183c7162e 0x3840fb82e90d2a 0x5260a480ca81c3 0xe9a1b5c61306d5) (w 0x99c1b546ef84ee 0x7dc174869501c2 0x33c1eb84c681c3 0x18a434088e083ef)))) (q (q (q (w 0xdae280885684cf 0x306646f86270ce1 0x9c04184410125 0xf4c5d984bd00e6) (w 0x311c21285211272 0x11f426580c5093e 0x1afc3514c718c26 0x1c6438886c50d62)) (q (w 0x5f42be854b07f2 0x140403181870312 0x274e4e985808d47 0x78451d81c512ad) (w 0x3e459f82d5148a 0x89c3244957851e 0x2dd436981cb0b9a 0x1e84332835f06c2))) (q (q (w 0x192631486a90d7a 0x2dd606280c70029 0xba45378c710f6d 0x61c0c481770d2a) (w 0x1a3407f820298e3 0x1ac435f893111ba 0x3fe38c87110d8a 0x80c5bc824b0415)) (q (w 0x1b1435f898f0f2a 0x122c39a872b127e 0x115c22c83e11302 0x5f407f8bb7146a) (w 0x7a428081870312 0x18c62a81cb03a2 0x92c5fa40ff878e 0x1afc4c7820316f2)))))) (q (q (q (q (q (w 0x82e38c870f0d8a 0x21a407f8ba9108d 0xa6c4358be118d6 0x219442d880d0c26) (w 0x3fe0c48867101e 0x14043518a650c91 0x18c1e381870312 0x2f2434687108c93)) (q (w 0x15fc27984ff176e 0x7a4105468d878e 0x1a8e3968b788417 0x114c4c085d70916) (w 0x28d422c83d707c2 0x72c346820b176e 0x20c2328c5503a2 0x16cc49c8bb30862))) (q (q (w 0xa6c324886913ea 0x219442d880d14de 0xf1c0c381890f6e 0x2dc4434420b80c6) (w 0x255c52284f10a02 0x184c16f80f9167e 0x211c10580fe8d1b 0x5f442f80630d1a)) (q (w 0x1ef207fcc710312 0x82e40c888d1576 0x31cc1d7885d1839 0x1fac2b88c4a8d1b) (w 0x1a3419b88030ffe 0x9ec1d7468d95ba 0x255e13d87c490bb 0x291663983af15fa)))) (q (q (q (w 0x18c1e386f50c91 0x2f9c5df87fd0fe6 0xa6c3468a45066e 0x19260c3817d02ee) (w 0x1a363f5833718e5 0x3fc17486490415 0x184c070818718e2 0x1c0446b82c281c3)) (q (w 0x82e05983ba81ff 0x2dd2324c915072d 0xd6c53046f58166 0x33c4798588922b) (w 0x23ce25e84c30a82 0x1682530c9330925 0xb5c10145a18b8a 0x2dd60f48c3e85af))) (q (q (w 0x16145d4c9330919 0x220644082b0977f 0x24da5f3c9050cc5 0x1ac43b74937860a) (w 0x161448e866097eb 0x30763148660923b 0x314a104c28f0411 0x2be409e4b6996d2)) (q (w 0x4b4535413d8d66 0x11642a9412d8eae 0x4b42c2858b08ae 0xc6c284813d0c56) (w 0x23f2096c0630312 0x2f3a09ec5d10a62 0x41c3aa86ad018e 0x33c07a80ef03c2))))) (q (q (q (q (w 0x13741c1892f05a2 0x3f414782df0c4a 0x184403181890aee 0x2da22a9c0e110c2) (w 0x323c158860b0c1a 0x9cc04080968d67 0x1efc521818f14d7 0x71422e82b715f3)) (q (w 0x10a420f8c551866 0x2f3e40e88970782 0x314e2f083850ce1 0x182430682b11486) (w 0x30c42998bcf0942 0x1acc2a085730ad6 0x15dc26e8623018a 0x7a4308881d112e))) (q (q (w 0x127c3058c7c8d67 0xf0462a4b6996d2 0x14cc0e284a3179f 0x183423f8793056a) (w 0x3140f48c8f16d2 0x117457c82b48f27 0x107c62a8c33038a 0x183425183c10852)) (q (w 0x15ac6188c770a66 0x3143c985410ae6 0x221a3c9c81d112e 0x1fe4359879311b2) (w 0x22642a9884f025a 0x2254438881b01fa 0x184432e80630312 0x4b607085a110c2)))) (q (q (q (w 0x154e16f8b4d18e9 0xdf44a285e90ce1 0x18cc6298c8313c6 0x184440e8897025a) (w 0x290c158412d81c2 0x1ac451246b3818a 0x28241a9879b14da 0x62418d8509141e)) (q (w 0x78463c47938c52 0x33c0e282d1020e 0x1acc3ad89e106fe 0x62446c4af9818a) (w 0x2be444348d980c6 0x225c3c987f911b2 0x18c4308189103a 0xa3c30a812d1136))) (q (q (w 0x1e4e070884f05be 0x1ab416886c11871 0x714613810706fe 0x1d6c4f08a59019e) (w 0x236616f828f0c2a 0x2dc407a8b3f13c5 0x2cc06384990eaa 0x226431284dd11b2)) (q (w 0x213c30a82df0f26 0x207444b857701fa 0x38403188610312 0x2254438881b0d36) (w 0x4b444d80630312 0x191a096c0e110c2 0x33c18281071432 0x195411e8a668d37))))))) (q (q (q (q (q (q (w 0xb7c3198b4d0aa6 0x168c52987568aa7 0x1a044f7858504ce 0xbdc6168b4a84cf) (w 0x29b434d83a68d03 0xdbc539826305d2 0x1854340889b0c52 0x20741748af502ee)) (q (w 0x2f4c3fc8509112e 0x3f430a862509ba 0x4b403182e90aee 0x2f3c250468181c2) (w 0xac415b860d038a 0x221c3fc8337018a 0x1a6e27885010a12 0x312c2f085411831))) (q (q (w 0xe9c18283351482 0x1e4c2f88b4e8f27 0x207444b861106ee 0x2aec3df479385d2) (w 0x1e4c44d826708ba 0x21c440d881d112e 0x18c34d81e9112a 0xcdc522426785d2)) (q (w 0x5dc0be81870ff2 0x1bbe44286ee8d37 0x1a6c3408267109d 0x99e070812d05d2) (w 0x2fa4312849909b9 0xaba340c2e90c2a 0x181c32a88811812 0x1b94100469b8c06)))) (q (q (q (w 0x9fc0e287328f27 0x12640f482b1056e 0x1a6c31284dd00c6 0x1bbc1a98681109e) (w 0x99c44c833916e2 0x207444b857701fa 0x38609682e901c2 0x1692133c05f0de5)) (q (w 0x21b2340c3c50b96 0xf5c25e46ef9456 0x1cce21383d28de7 0x239a46cc4390b11) (w 0x10cc2d748e786b2 0x236646c8a19886e 0x1772522c5dd0b61 0xecc1f94a538ef2))) (q (q (w 0x8404b4a73876a 0x159c25e40978132 0x2da618a864495f3 0xeea5e7c44b07d1) (w 0x149428c80a10012 0x3026024849b093e 0x1892180c3010c79 0x162260cc61309a6)) (q (w 0x30e60c38c2d88ba 0x31c60f080cf059d 0x259263cc6191509 0x149c2514c7d89b6) (w 0x2b065608ada990f 0x4a2649c5f30ca5 0x2f3c3374c958fb2 0x326602083e8992f))))) (q (q (q (q (w 0x195264dc4db133d 0xc1464ec3af0bea 0x32861ee89d6993f 0x328e16a803f0249) (w 0x246e2c2891b0959 0x2512652c5c90b49 0x17845ac83a70bda 0x27a43d045ed950a)) (q (w 0xc8445d89e98c52 0x174c32d4ca78a12 0x32ae03381289953 0x32b607689950985) (w 0x32be26183d713ad 0x32c6260844907d1 0x184c2428cb38986 0x6540728126996b))) (q (q (w 0x22fc1d44cb780ca 0x13c448d4cb995ba 0x32f601881dc9977 0x32fe091803d0251) (w 0xf744578b7d0b5d 0x330e07481229983 0xacc662ca5903b9 0x332603b809a998f)) (q (w 0x2ada2dbc98f0b6d 0x2b444574ccb86fe 0x1cc43af85a895a3 0x333e3058672999b) (w 0x334604082510121 0x130a12dc25f04b5 0x2d545364cd388fa 0x2d225aac28f0c2a)))) (q (q (q (w 0x11542fc4cd5931e 0x124a66cc5c919af 0xf742584cdb878e 0x337e02381f499bb) (w 0xe9a4fec9fd0b09 0x8bc5e445f58bea 0x34c06b868a99c3 0x209e38f83fb104e)) (q (w 0x338e25889290b5d 0x126a66bc5d719ad 0x18445b74ce58782 0x19cc12d863a99cf) (w 0x32f2674c37b0cea 0xf1c4bd4ceb94b2 0x96c0fa8b1899db 0x185433986750c16))) (q (q (w 0x33c64c785ae99df 0x180c31b823d1681 0x2d0651d86570cb6 0x33ce51d836712dd) (w 0x196a67ac70f07ed 0x2b1c3314cf78a4e 0x21ee0d9887a99f3 0x263267dc0fb19a5)) (q (w 0xa3c57284cf01f6 0x5940a84cfd8c2a 0x2f6c1cb416582b6 0x6ec1604bdb8632) (w 0x3642574cff8372 0x303660686e09a03 0x340e24d802f0939 0x2c5a349c6930dd5)))))) (q (q (q (q (q (w 0x277c0814b1782fa 0xac414986d493bf 0x6240814d05856e 0x342628184929a0f) (w 0x342e2a4835b11e9 0x1dac686c3b51755 0xedc1da8d009a1f 0x28ae2878a2a9a23)) (q (w 0x240a689c5e10ce9 0x19d268ac47d099a 0xec268bc5df0ac2 0x118468cc0130012) (w 0x25de4bb829e9a37 0x111e2ce844702e5 0x195a68ec33f0cb5 0x119c68d4d1f867e))) (q (q (w 0x34862b286749a37 0x348e2ef85730ce9 0x27ea692c5350cb1 0x18cc6294d278766) (w 0x18cc1c28ad69a53 0xba44404d2b8c22 0x34be231859c9a5b 0x127a698c6990ec5)) (q (w 0x65c1d44d338c0a 0x130422484c29a6b 0x184c26584c09a6f 0x34ee17582b09a73) (w 0x34f63c086d9053d 0xac269fc4cf1281 0xbb460c4d4185d2 0x351638d86e69a87)))) (q (q (q (w 0x25da6a3c70b072d 0x1e224bbc3b3076e 0x109424f4d4989aa 0x308424e4d4b893a) (w 0x35362b68d389843 0xe4a6a7c5df0ce9 0x175c2d740ff81fe 0x354e13583949aa3)) (q (w 0x251a68dc8791a35 0xbb43124d558c52 0x2b1e56385ae9aaf 0x35663b68a1b1469) (w 0xedc1da80d90965 0x35762af88709ab7 0x11b46afc19d0b39 0xed4103826b0f72))) (q (q (w 0x358e07b89009ac3 0x359625e80490981 0x1c3c6b3c98f1a19 0x12fa6b4c06307ea) (w 0x35926b5c0f707ce 0x35b6309847d0996 0x167a6b7c0470985 0x6942cc4d7188ce)) (q (w 0x35d60c985989ae7 0x1f5c6888d0f0e79 0x15042cb4d1189b6 0x35e62e883d29aef) (w 0x35ee3b786c51381 0x1b42276c4ed1345 0x15246aa49a383d2 0x35fe1f384c69afb))))) (q (q (q (q (w 0x13346c0c0b912d9 0xc8414f4d8388fa 0x361e30486569b0b 0x35926c4c30512e9) (w 0x196a6c5c6030c12 0x3c68d4b2b9656 0x36360cc859e9a37 0xed468081990fad)) (q (w 0x120424e4d8f876e 0x34660078d189b23 0x108423088791a35 0x346643c8d189a37) (w 0x346c68c85630b39 0x155c31c84ee9a37 0x110c22286749b27 0x158c2ac8d189b2b))) (q (q (w 0x25de19089769a33 0x108c24d86090ca5 0x6642ce4d97883e 0x21fc14089769b33) (w 0x12ac4898a2a92ef 0x20d41758abd10e2 0x21b443f87f312ee 0x13c4292852b0a5a)) (q (w 0x36642a083b7076a 0x149437749139b1a 0x5dc08146ef89e2 0x1ac449886ef0b3e) (w 0x356c06c87410e72 0x15046ae89130fae 0x12446b3872a8ddf 0x165c278852510da)))) (q (q (q (w 0x21241d983b70dde 0x244e1ad82c28ddf 0x1f5c42d80631ac1 0x27ea4bbc2eb05d2) (w 0x25dc41a8d0d1322 0x212437783b31a32 0x167c2ac8d1a92ef 0x2af44388d8f0b3a)) (q (w 0x25dc686876d1402 0x3592377c6ef1092 0x359c42449778906 0x28ac3878a729457) (w 0x21c2377c6ef08aa 0x1bbc42484cf1a22 0x28ae3628bea8ddf 0xac25f5c91f0ccd))) (q (q (w 0x22ba688c6070c42 0x267c43888830a92 0x34343b68a011a86 0x21d442483b705da) (w 0x1b444414d198dde 0x306431288710c22 0x216c3778875076a 0x20d417581e91a32)) (q (w 0x34343b388c313f6 0x311a68cc3b31092 0x15e45394d1b8172 0x1db44578a271436) (w 0x343c68687310e7a 0x21b43778875076e 0x3464269887109b2 0x1e404d46ef9092)))))))) (q (q (q (q (q (q (q (w 0x412686c46b14e7 0xed46b44d0f94ee 0x1bbc3eb88490766 0x212630b8d288ddf) (w 0x12f268cc1830725 0x120c5104d5b87d2 0x35761a982d89443 0x1bba6b0c4830981)) (q (w 0x3ac6514d6785ca 0x328e0d2812281d7 0x24ba6b4c61b05b1 0x24b2667c383199e) (w 0x220c6c6c0cf03c2 0x366626c86249b1f 0xedc6cc848f10d9 0x1cac37786150766))) (q (q (w 0x12bc6c785b49b37 0x366c466898f13e2 0xb9437783b7076a 0x186c3124d8f8dde) (w 0x21c46b384d30dde 0x57c0934d679b1e 0x7d4572803f097e 0xb2c26980ed0c36)) (q (w 0x31f443a42cb84ae 0x359e37782e51ace 0x126a6c7c60d05a5 0x2fc1594d9b8a4e) (w 0x367e0cc81229b3b 0xbe013802f0249 0x18546d0c2e51b31 0x3696135838e9b47)))) (q (q (q (w 0xb62611c5611845 0x2d826d3c6190706 0x279c6d34b61819e 0x16d42d781e10bae) (w 0x36a618a839293cf 0x1c8a6d5c8f90589 0x223400780090026 0xc0e1be83029b5b)) (q (w 0x9cc110863b1486 0x2ec3914daf84f2 0x2d43914db18156 0x15ec4ed4db38152) (w 0xd6c314894d1372 0xf740fc83f49b6b 0x13841fd4db79692 0xd844b04db9883a))) (q (q (w 0xd143f84dbb86be 0xb7c06282b29b7b 0x18a448e4dbf851e 0x1404523491d8a02) (w 0x3c009877e9b83 0x4da6e1c7e30012 0xdec63c42ff85fe 0x36447c82c298f3)) (q (w 0x8826e2c8cd11ae 0x194c1208dc785f6 0x120c57c42418cae 0xbfc0b64af98c2e) (w 0x1364056849e85ff 0xc844db4dc98c0a 0x3745dc49b78c52 0x372e36786871773))))) (q (q (q (q (w 0x184441683dd0da1 0x6dc67646d18372 0x136440d881708e6 0x2af440f4dcd89a6) (w 0xb7c40d80e11b9f 0x1e7e239879e9ba3 0x374e0db8ac9102e 0x1524469c3dd11a5)) (q (w 0x374e0dc8dd3103e 0x18946eac49916e1 0xb7c30a8be90672 0x6e40318c7a9baf) (w 0xc6c46f4c7b836e 0x62463d4dd98a12 0xac4050871c9bb7 0x3d438e4ddd94ae))) (q (q (w 0xb7c14782b10142 0x208c1bf89e314ae 0x208c2a94ddf836a 0x7d416a4de1836a) (w 0xa3c1bf86151bbe 0x4640a44de385be 0x18946eb83af1682 0x295c30a8823036a)) (q (w 0x375e16f828f0562 0x32c6ed8ac9103d 0xac452b86150f9a 0x206a6f2c2df051e) (w 0x18942698b9b0a92 0x207c40b81830a06 0x1fa46f28c7d017e 0x2c6eb880d06a6)))) (q (q (q (w 0x377c61382331bc6 0xac41578615105a 0x6d4411837f13c6 0x2e6e6f082df051e) (w 0x376c40f852f1681 0x20345cd80b70f9a 0x8cc6f1800b1bae 0xabc1588ddf184e)) (q (w 0x6d4411837f13c6 0x207a5a0c2df051e 0x5ec63d4b9b9bb6 0x1fa407387cd184f) (w 0x29b45f4897f101a 0x20326ebc2df1682 0xce4613c7e9184e 0x1c743e68a57140a))) (q (q (w 0x18946eb80a1021a 0x18545a08a6d16aa 0x11cc5994b4185be 0x2af4564881b102e) (w 0x2e6c16f86150372 0x56c5984b33819e 0x18546e9882d19de 0x11c16680cf05be)) (q (w 0x6d44118a4104a2 0x3774599880d1ba2 0xb3616f828f008e 0xb34598c36f05a1) (w 0x203416f8615051e 0x290c61342cd9666 0x2cfc41181b51482 0x2cce16682df0c2a)))))) (q (q (q (q (q (w 0x25bc38e823b15f5 0x1ebc1bc80af0442 0x5dc0bd81850fd2 0xb5463d8823036a) (w 0x2ccc1588a57055e 0xb7c30a8b3f051e 0x31ea11dc2cd14da 0x203467983af02ee)) (q (w 0xb345368b330476 0x1f3211dc2df1046 0x2d22166c23b15d6 0xb7c63e471d8372) (w 0x1fa626c8b248f5f 0x11c41e083c7102e 0x6ec461871b0b52 0xb2c5364b33836e))) (q (q (w 0xf5c26980ed195a 0x1d9c38e85b51036 0xb7c30a81b91666 0x20a4314823b0f9a) (w 0x8ee166882d1682 0x2fc2165c0ed0985 0x16a2166c1b70372 0x2d060db8b33878e)) (q (w 0x25125cdc05d0211 0xbac60c4c278ba2 0x24445a0881698f7 0x1c743b388c3036a) (w 0xaca488cc7b1036 0x1345ec4cef8c1a 0x244617589109ba3 0x374e16280d91035)))) (q (q (q (w 0x278c4a285c90b4d 0x6ec4e0882d1a56 0x1af44618823036a 0x18c10086bb11ae) (w 0x24443e681b70372 0xb120dac23b1012 0x2af46e9482381b2 0x235c0da880d05d2)) (q (w 0x6e403182010d76 0x8ec40481b70376 0x2fc20dac9110f9a 0x36416286eb0d82) (w 0x20240db81bb0372 0x1dac38e49118476 0x37343124d2b8dd6 0x6e44e0882d0c22))) (q (q (w 0xce469a4dcd8376 0x33fc1a98dcd101a 0xbac11d88091a56 0x1f32488c9110f9a) (w 0x207c60c8d3581c2 0x3736488881b036a 0xbac174812d0f99 0x6d440f89111b9a)) (q (w 0x24461a98b90836b 0x33c41683d71659 0x263c16289c10b6a 0x37360dd81b911ae) (w 0x133c6e686bb17e1 0x8ec40481b70372 0xbac3e682e9101a 0x207c252812c97e3))))) (q (q (q (q (w 0xba417587cd17e2 0x175c2a08674825b 0x3736374866297e3 0x374e33c8609098d) (w 0x33626ebc4cf133d 0xf5c5914cd984c6 0x12942698d349647 0x373c09686130c4a)) (q (w 0x6c41d6412d825a 0xd4c03182630f9a 0x1afc67f8bd916fe 0x202438e876f0d8a) (w 0x2f66096881b0476 0x136c4cf89c11059 0x8ec40481bb0372 0x1f32416cbd9101a))) (q (q (w 0x6ec0dc882d1046 0x4b440d823b1012 0x208e096881b1a56 0xb1437586c10599) (w 0x208c17587cd01b2 0x8ec40481bb0372 0xeb2166c12d1036 0x23fa411ccff06a6)) (q (w 0x2dfc28086bd1262 0x208c26c8263102e 0x207c0da8829121a 0x65c06782e9059a) (w 0x6e416280d90f9a 0x206c11d88090376 0x1b1435f8dd1025a 0x4b440d871d0ede)))) (q (q (q (w 0x208e1758d98836b 0x2d0406c88170f9a 0x1d9c36288c3058a 0x2034368871d0ede) (w 0x20240dd81b9036a 0x206c166881f0476 0x1524330412d825a 0x11742c541b58c52)) (q (w 0x2b745938a408477 0x1a6414e42cd9972 0x1c76182898a8da3 0x31f23e6c38b0539) (w 0x1824250480985ca 0x205e34c876e901b 0x2d2240dc93d0d79 0x34cc6cc481f8eca))) (q (q (w 0x20b629a86569053 0x167a49ec5e116b1 0x105428b498b8886 0x10cc2fd89f08a2f) (w 0xfbc2da4b279802 0x1b043af82010b52 0x6e436c86df131e 0x6dc0dd82a1036e)) (q (w 0x2c02096c12d100a 0x14ac59541b788da 0x6ee63285b48373 0x20160d7846d0b39) (w 0x2cae23e84c90f11 0x1f5a5a0c33f12e9 0xb7c5aa47d79ace 0x2dfe23e8d3896ab))))))) (q (q (q (q (q (q (w 0x2f7a5ecc0bf1b61 0x11f46a64bdf84f6 0x31f62108d9698cb 0x19ca65cc6131a7d) (w 0x186c67d4cff8c22 0x34ae2dd8db899f7 0x32b23c5c51f0f15 0x2c65a4cad8c36)) (q (w 0x2bd616d8af4996b 0x301a507c183141d 0xff46344c07844a 0x33a630c8ce898d3) (w 0x120a2c18f0289 0x185c63540058902 0x33f616f8cfc98d7 0x526001800b0291))) (q (q (w 0x34ce27984ff07f5 0x182411e8cbd0941 0xd144b48bf70cb6 0x277269ac535018a) (w 0x3e442349dd80c6 0x73c140881a9a73 0x1d8c1f785a89037 0x206c1f7c2010dc6)) (q (w 0x34fe0e781e90b6a 0xfbe0f483ef0b69 0xa826a6c47315a1 0x27cc2454d6783aa) (w 0x8026cbc473078e 0x2daa6d8c1eb009e 0x21ac3088c251a52 0x219c40785410a92)))) (q (q (q (w 0x373e0f482c49b73 0x25a26e8c1990251 0x26024b4c6350a46 0x2b7c24983e1082a) (w 0x286c4c285b5176e 0x7443ac8761131e 0x21940f48c550b4a 0xf1c32d85c910b6)) (q (w 0x1f54423812d00c6 0x2dc421882eb05be 0x376e1a28d3510be 0x218463d80e10fa9) (w 0x377642381e91692 0x299c0e28ccd0925 0xf1c53287671bba 0x14d4431885f068a))) (q (q (w 0x2ecc6ed84f10a5e 0x1dd26edc5b312d2 0x72c2e7845f0e1a 0x2edc2d485a5082e) (w 0x2b8438a875f02f2 0x1c3666d80630e62 0x23fc396c72d1691 0x31ec423886103d2)) (q (w 0x15dc38687d51012 0xff420384310a76 0xf1c6ed87f10c7e 0x16a2386c4f110be) (w 0x1c543af8db79b6e 0x289c3958731131e 0x1bc09d4ddd88e6 0x4ac4318a6f04ce))))) (q (q (q (q (w 0x2ecc33d869d0a56 0x173c26f87710eee 0xf840e881cb1792 0x16a42d284170866) (w 0x1c543af8bb7146a 0x31ec3ea8cdb0e62 0x13c43868ddd10c2 0x376c3f8863f10b6)) (q (w 0x1be096885f078e 0x914342828b0c01 0x1dc431389e30cf6 0x173c4c086530cb6) (w 0xf840e881cb0b92 0x16a42d284170866 0x1c543af8bb7146a 0x1f5466d8731130a))) (q (q (w 0x203c6ee886118f6 0x18fc42d886510ce 0x17642d7412b825a 0xf6c319886b0277) (w 0x72c2e48bc90ca6 0x1d7c3b585a90b4a 0x32e2133c63f10b6 0x18c082828b819e)) (q (w 0x11cc4308c7b0faa 0x1cc43568adf08e2 0x140c286886304ce 0xf1c037812b09f6) (w 0x1be6ed87f110be 0xf4c095c4270cb5 0x366c29380c70552 0x1f5407088631a92)))) (q (q (q (w 0x31ec23e86950996 0x11541fb426790c2 0x1db42a08a1b0b2e 0x7a406c8b4911aa) (w 0x259226fc06307ba 0x137c423860185be 0x375226fc4d50a4e 0x1d6c59f862513c6)) (q (w 0x36442382df0c2a 0x29bc6dc88c5019e 0x219c40784df10c6 0x1bc13383dd1bb6) (w 0x3672133c7d500c6 0x18143038b2519d6 0x136417580bf0c4a 0x1be037826709bf))) (q (q (w 0x99e46b88cd1b55 0x19ee23d80d3095d 0x33642d3468587ba 0x1c543af820507ee) (w 0x34c42d4470d8d82 0xbcc16047718542 0x92c2d842f385e2 0x33ae1ee85ae8eef)) (q (w 0x183a6a4c0d90209 0x196a6d5c6330c32 0x12b21a1c5d30686 0xc0664db981a6) (w 0xf7425740cd8016 0x2d242d582c4895f 0x82e063820a9bab 0x376e30b8483098d)))))) (q (q (q (q (q (w 0x377e06d82890589 0x24c42858a390915 0x2ec6554a3991ba 0x2fc6628d9c9957) (w 0x378606788d2998b 0x173a6f1c5d704c1 0x8be2d485a5045e 0x3c00480130f0d)) (q (w 0x262c2cc45cf8f8a 0x119c296859a9317 0x379e2648d9a9bcb 0x371a6f4c8c30f19) (w 0x5440a9825d047e 0x12fa0a9c16f12aa 0x12fa12ec0470096 0x25826e3c03d0082))) (q (q (w 0x37ae096854d0a9e 0x226f6c283053d 0x1612231c46908c6 0x2ba26f7c589082a) (w 0x4b43dd4ae9825a 0x2db60968b6c8f77 0x19fa20dc12d0835 0x4b44c0467f825a)) (q (w 0x1a2e096868a9303 0x1a1a36ec12d0db9 0x4b43674687825a 0x1ad609686b48d9f) (w 0x1a5a365c12d0d95 0x4b40004697825a 0x2fee0968bfa8003 0xa324b0c12d12c1)))) (q (q (q (w 0x4b4617428d825a 0x1b4e09686d2985f 0x2f4237bc12d0ded 0x4b41064bd1825a) (w 0x2dce0968b72841b 0x36ea413c12d104d 0x4b46e54dbb825a 0x132c26c87dc825b)) (q (w 0x221c26987da9b97 0x145c36687449be3 0x37ce34386ce8a2f 0x1f1a6f8cdcb1be1) (w 0x18444ec4df588ba 0x2400787829bef 0xfea6fcc89f0026 0xd546174dfb8d16))) (q (q (w 0x2f126fec393072e 0x113c6e14bc58306 0x10ac6258a8509ca 0x1a9419c89451232) (w 0x184461287e30f9e 0x1a960d383aa8857 0x27e248cc98f0b61 0x7b42ed83611b9a)) (q (w 0x186c07984c09897 0x10940954dcd890a 0x37fe0e782a08257 0x194a49ec93d1509) (w 0x2b9c2d24e018c16 0x380e16e8b3e95cf 0x144e36387430a25 0xd22350c67f0d41))))) (q (q (q (q (w 0x1c7a363c20f0432 0x37ea3a1c5470a86 0x3641614dfb8786 0xdbc42a4e058502) (w 0x1cd43628e051c0f 0x171c32a4e0586a6 0x73c1024e098b82 0x34143068b249c17)) (q (w 0x341605f8cbf0562 0x2232706c3771155 0x3752707c4d90f3e 0x7147074e1183d2) (w 0x30c2709c0bb056e 0x4a40678e1301d2 0x100c58e80bb023e 0x2a1a709c40d0812))) (q (q (w 0xf7470685490e7e 0x136426d888d1bf2 0xd4c20684090806 0x225c1cc8e09114e) (w 0x774157473f89a6 0x85431286071c2b 0xe741cf83991c26 0x2840944e138e7e)) (q (w 0x1b941014e17824e 0x98c02681e913f2 0x385c07286fe8dcb 0xe7c1a986e5024e) (w 0x1bfe1ce8e131082 0xe7437f896510a9 0x38246c288a68dff 0x1b9409480b50ffe)))) (q (q (q (w 0xa0416186e712e2 0xdbc42a8b0b019e 0xe7c1ce83530dfe 0xb0e70988410732) (w 0x198a1cfc1e913f1 0x1cfc16146e595d2 0x1bfe02e89568587 0x9fc4208d2d1c29)) (q (w 0x1aec46b82c1073e 0x381c10a81e90406 0x9ec2e7805d06a6 0xb0c6e1839d04c6) (w 0xe642018409081a 0x35b423e8d5a8587 0x1844338439d8c26 0x171c2e182c30e7f))) (q (q (w 0x2c2e0fa82d092af 0x73c696c81b03f9 0x21544208e0783d2 0x384e13182e305d2) (w 0x5dc0d18b9b1b85 0x1ffc13d85cf0752 0xc1470488a70642 0xb0c20684090806)) (q (w 0xb4466f82d29c2b 0x385414e827f19bf 0x25c4357881b10aa 0xb0c10d86bd0d86) (w 0x10242068c310c26 0x1b0e0e78e130806 0xb3c07686ff1b85 0x7f40f081e910aa)))))))))) (q (q (q (q (w 0x98c0e786c3040a 0x10242068c310586 0x37e2361ce130806 0x31ec55e8dc301c2) (w 0x100c204840d1862 0x1bfc36188408dff 0xa3c58546c39c26 0x22ba37fc61516aa)) (q (w 0x11cc585cb491252 0x377270acd99111a 0x140c6a64e17878e 0x10242018df90a92) (w 0x38663ff888d081a 0xce429f85f70b3d 0x232470c81b10752 0x1b0c206840309be))) (q (q (w 0x22ac16186250c0e 0x2b4c70448c992ae 0x81a569c21b114e 0x23246e183dd00c6) (w 0x1b0c20684090806 0x86c16186ff10aa 0x317413348c984c6 0x80c35d88d7131e)) (q (w 0x31760f480d900ba 0x38662a485011a99 0x136c26c8df9111a 0x173c4648c5d0fc6) (w 0x1bfc42a8ad304f6 0x1024201821b04c6 0x255c45582c3081a 0x18c08246ff8d86)))) (q (q (q (w 0xa7437086af1193 0x8124abce09060a 0x2b4e36f86c100c6 0xc841d481910ffd) (w 0x229c569829d060a 0x33c7078dc312ae 0x73c20684090806 0x1dbc03081fe92af)) (q (w 0x98c13d8b490b9e 0x1b0c20684090806 0x18944ab82cf03c2 0x98c30a8cdf04fe) (w 0x73c36182c30436 0x34b20ffc6ff1082 0x73c0ff885503d2 0x384c13186ff1082))) (w 0x3ff 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25994340335139282386731012),(2,118761551470739),(4,1053962173398220933),(7,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(15,15975186632399147565061),(23,7969880750134456926341),(55,139101107298368),(75,7674638256168252850309),(79,1531274456545288211),(82,9076856547839504171159),(83,118209647976595),(102,954862087519248519),(112,99512312578073),(117,609131788111892360949530787975),(127,19647332235249081641074710),(149,139101979844796),(150,421967749017640905964235237204143015870468),(157,196821104844870),(158,140204712829133),(162,4746631082646245205065238886621319),(164,8154415732221512163463),(169,38884422116383384638197439641393741972),(178,8228238735114278961292),(179,7674705805214861066376),(218,14093884498193632993367),(219,1013428677843878033),(220,9335065929974206136480),(221,13208868674655000641574),(236,98967590576260),(237,12081004709),(238,11544076420),(239,12080947332),(249,12215238823),(250,11678310534),(251,9076798001593969074199),(253,414377897109954568),(255,15772164273),(259,38486598352904),(260,1148536114828992693),(261,7859209291242790887558),(262,38085074315869460290191404),(279,1639505985754726468),(283,1139511872942645421),(285,1585320401322639377),(288,76473782516625421978943650),(298,9408970012502665863330),(301,9076874545743393079471),(302,999917878961823879),(307,15237433991081509568534),(310,1004420926618452022),(314,8633945523490613641361),(315,1053948428160475298),(325,123709488250903),(326,262462330902642123870004674578),(332,837769598330101906),(337,128150748948012475185659933),(350,1337586683192983560),(357,74356907868128918665355417),(358,77077654945955001257967776),(359,855785096552431766),(363,194067023839240),(377,1396149423549374502),(379,9408839382824302059682),(383,549711270947254737214635131022),(384,1144052860663316671),(385,9408965480865357799581),(402,1477234009393643528),(403,1445708813008863264),(405,8633945525139679756445),(409,9335106447525364908189),(417,139102986346669),(421,1135012671898681500),(424,1148555360443678945),(434,208915598762076),(437,9297978721614351212598),(441,1053948428495978658),(445,9408893424920318804130),(451,628940642424331266672850813070),(462,999917878962200782),(463,170428463505461),(472,80273342496835),(476,887298196832829572),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(489,13691822212),(490,14228693124),(500,13826056326),(501,14362927238),(503,1612451398010970148),(509,15053020595190753755202),(511,923326993851793540),(514,932334193106534532),(517,986377388634980484),(519,119860593524899),(525,881440511680121429847829757988),(533,9408978994412616089624),(540,24025751631),(547,68010268680582949835636886),(561,8634089656273022886021),(579,981902380739747986),(599,188022327492630),(602,8153843723933491339272),(607,999917878962077846),(610,1387154319325175837),(623,14295670937),(630,1013430327178428571),(649,2150173130585465956269840052797468),(651,20605184100368234344513846969725632540),(681,9408979016952738914466),(711,68010305578567000300912816),(720,227),(725,2941239),(729,139101979713693),(731,227056533684262),(750,1648386740299874350),(755,139654017433774),(758,631425893670486598187381883042),(762,1067459227311112376),(768,14497013941),(797,1148555905367113890),(798,1144052860663316666),(804,1715907196182986784),(826,140203706269886),(827,1351821),(829,1540278906014343187),(830,229254349103186),(831,1769950938648330244),(832,23891779661),(833,3449113),(834,188022327025683),(835,1823994134176776196),(836,3318039),(837,1842008532686258180),(838,869295895300300828),(839,1878069770264739893),(840,563000536660934709),(841,20871430182),(842,14430150840),(843,1769972931565568044),(844,3547445),(845,1139546508028739765),(846,3350797),(847,3481873),(848,19949268380100378662846468),(849,22885023799),(850,7121298999746992775313),(853,2629913),(855,3514649),(856,3547417),(857,579420320474669516182225436829),(858,1842030525603495980),(859,3514653),(860,3579082725450534092808),(863,3547433),(864,3481897),(866,3547447),(867,864795044384989340),(868,14499618272979467206722),(869,1783483730447679532),(870,14794766178158820032578),(871,1819512527466643500),(872,1950091627557437476),(873,32038895664264827462058000),(874,108312969494662),(875,14942340130748496445506),(877,29319919505397767626555414),(878,1787965337157812228),(881,238047958835236),(882,7748194942240474843026991641739308),(884,3137847),(887,1491011),(888,1711436584052072507),(889,9076798002144061571143),(890,959366236432547868),(891,307041168527758110209454997532),(893,1720444884831576111),(901,3547457),(902,1914160688214081544),(905,3449161),(906,3481929),(907,235850613440520),(909,229256362344498),(910,139102985756733),(911,14610298737421724516418),(912,80273342496875),(913,954843394345042004),(914,864771401797632064),(915,12433582936723997425730),(916,1134987379439861884),(918,22884835366),(919,228700566265864),(921,15906414724),(923,2924887),(925,3449175),(927,140204511707326),(929,119687567288493311217205314),(931,12950091770787864870978),(932,1143994578694602878),(937,3514721),(938,963850593599782998),(941,609137228278080628430688403604),(942,3449189),(943,3481957),(946,2941225),(948,3449191),(949,3481959),(952,37386952523812),(953,1144034165945630846),(955,196815870091302),(957,819735405523927094),(959,684627416702812184),(960,227057339088946),(961,1008886589873487968),(962,810728206269186100),(963,657604719426961424),(964,9335065929974743187604),(965,139102919524565),(966,23891640373),(968,1481701871268839432),(969,170976608550920),(974,3137845),(975,47834460356630),(983,123707340529817),(984,1134992872366907445),(989,762603103169254499858438782982),(998,93089686470811945632407588),(1003,548888),(1004,828761849185075337),(1012,959382182505652377),(1018,27984953397),(1026,1013431976445812881),(1028,15100993689),(1030,1130524467044843668),(1032,1724912745834758166),(1034,1139548160584810669),(1035,2941237),(1037,19931783221),(1039,19932045350),(1041,135254225887385),(1043,56826646987983072070380302455355416580),(1044,7969952814327645020308),(1046,1139548158973935773),(1051,810733703222796349),(1060,140204712845487),(1061,1013431976714764495),(1070,869298094524858513),(1079,20737523748),(1081,19647258416744840498020384),(1083,579414275993158909172884177041),(1085,626468390340754003970409906321),(1086,7047444454062500708488),(1088,846777897163571333),(1090,103366643876021),(1111,188022797295698),(1112,1540284404713799759),(1113,2892057),(1114,1771058585455820980232),(1115,828761848849604741),(1116,9076653869361651949718),(1117,1720444885033271358),(1118,1540282755446382614),(1119,9408893426020367302818),(1120,1720444882952806462),(1121,3416421),(1122,28412966809682178847457288),(1123,169328817659957),(1124,18790686742),(1125,9408812373322977894598),(1126,3383639),(1127,2810185),(1128,23018913830),(1129,51682885287958),(1130,51682885427222),(1131,3383607),(1132,1612482187155333152),(1133,2287643992258695602198),(1134,3416445),(1135,37783433305411993916112928),(1136,37783433354953239219109968),(1137,4612235510914549915680),(1138,2398346971950310694934),(1139,1396151622304153647),(1140,3456788386828252150479121184780894575161032708),(1141,140203706269907),(1142,76473192036147686670614688),(1143,2810137),(1144,1265563178176757782),(1145,334873742567327700224651998179619003359264),(1146,12655038443398636167190),(1147,1013432525396541492),(1148,1540282755446104086),(1149,9335115471769868869780),(1150,140204713017564),(1151,186923151450197),(1152,9408852906269715611798),(1153,1148536666665402521),(1154,3383679),(1155,84122774044758),(1156,8707854093673433104436),(1157,1134995625105686592),(1158,7969862735735947444360),(1159,140204712886460),(1160,140204712845375),(1161,11437553318590417354774),(1162,15237582613718174720022),(1163,1441187618913255441),(1164,27716861990),(1165,29319919527919614859411478),(1166,38388006954232195318456352),(1167,1724931989905735712),(1168,188571949088836),(1169,3121461),(1170,65288635762665729982890036),(1171,76171551115762211568468092),(1172,2941271),(1173,2548021),(1174,1148519072331514006),(1175,1148519072331612310),(1176,3416405),(1177,2892117),(1178,29319919527919614859722784),(1179,139104999022653),(1180,1004420928095387712),(1181,19647332235247982129479712),(1182,631425893670486598187381924002),(1183,3449173),(1184,9076811512942943682710),(1185,196264973246472),(1186,140204713017532),(1187,14093884496543291547703),(1188,3137857),(1189,25569378374),(1190,38385793119740276106379296),(1191,19647332235247981995261984),(1192,689132662241525788),(1193,1112492474403037332),(1194,8191061518541202309262),(1196,1711498158918287452),(1197,16576921686),(1198,9297848145814540156980),(1199,9371635122109512581172),(1200,262470492037476332793191841836),(1201,14497276088),(1202,14497022135),(1203,959370087072440467),(1204,139102919237789),(1205,7969700589106730533000),(1206,9335025395928627650708),(1207,1053947328648847525),(1208,3416373),(1209,139102986543292),(1210,139101979771037),(1211,9076798003793396162695),(1212,22885007428),(1213,46734747664420),(1214,3579082728199984545824),(1215,9334881264245931221140),(1216,262468981064678267941168398340),(1217,1531274456545656883),(1218,3514709),(1219,9297843613625530097688),(1220,7895931627206777421888),(1221,1013430876934627488),(1222,1013428677844189334),(1223,3383655),(1224,2941285),(1225,1720444883154198590),(1226,950360688727212182),(1227,23958437926),(1228,9335065933273479381197),(1229,9408668240540568174742),(1230,1878047778421571637),(1231,17114529976),(1232,1148541614534819993),(1233,4685909891719535009847),(1234,1139548159779184797),(1235,115465033918152339079282710),(1236,7932928714643804045462),(1237,968375085894385718),(1238,1860016886029533206),(1239,209460992057394),(1240,3121509),(1241,1391681012522254396),(1242,4612235508163488948260),(1243,14020097521897922011165),(1244,314474552304843223513463930918),(1245,954864831465685016),(1246,101708449873944),(1247,954864831465701400),(1248,11437553318590417354790),(1249,38388006873149807692054560),(1250,869298094524981415),(1251,2531625),(1252,2629929),(1253,9371954918370892693659),(1254,37783433282875301464260644),(1255,314466088827936701284025155613),(1256,1724930340168548422),(1257,3579091739247529984008),(1258,2398355985746635202568),(1259,3579091732649788833800),(1260,1148557009711120606),(1261,38387896201690914952200230),(1262,10201726985),(1263,3394583752916427022358),(1264,100617461989524),(1265,9335106447525834768546),(1266,3449129),(1267,886442146226130697285922897990),(1268,1724948484660625468),(1269,37783433305410893599178784),(1270,1387141674270367780),(1271,3579082725450399875080),(1272,12618144956902162448454),(1273,187472101801992),(1274,139102919516317),(1275,11806488200064608370720),(1276,1396149973036736550),(1277,23891312693),(1278,38387896215219308503482400),(1279,3121495),(1280,3514711),(1281,162731278073894),(1282,9334881264245931221125),(1283,11437553318590417379366),(1284,1711437685778513980),(1285,70729281719431206230294685),(1286,29319919527907518889558048),(1287,4612235510912603635741),(1288,2398355985748044693536),(1289,38386973855493775927328800),(1290,1148555360443678903),(1291,37783433354935644885319712),(1292,24025636943),(1293,3514697),(1294,360326456318148616),(1295,238046415101960),(1296,1108005919353659542),(1297,8633945522391034904733),(1298,1261090910939324424),(1299,186923151433810),(1300,4612235508165301149756),(1301,1400689310483333182),(1302,9076667380160534036630),(1303,8191210155471317213334),(1304,1261025489527685137),(1305,1396198901773951014),(1306,180324605132825),(1307,563000536660975669),(1308,15385147574503101579341),(1309,846777897297813668),(1310,810727104274112564),(1311,4612235508165166907452),(1312,8633945525140149616802),(1313,8633927506343123763357),(1314,13504629019896457838630),(1315,15385147558010427047996),(1316,3579082725450534387744),(1317,9224371956933029675165),(1318,1148538865957093533),(1319,2531609),(1320,2924873),(1321,1765480330611507246),(1322,2924841),(1323,103366375415941),(1324,828761849185280148),(1325,7674624745369370738828),(1326,180871810457608),(1327,382851053001408520),(1328,194069977014340),(1329,66497856775238581375606917),(1330,229254349103172),(1331,103366375415972),(1332,3579082725447983898632),(1333,936844940499099788),(1334,104465887043734),(1335,864776896871931929),(1336,1720444882952634419),(1337,62871706577752443885592712),(1338,18740379517029239962648584),(1339,2793753),(1340,233650919079961),(1341,12544222866021097775172),(1342,9076626847213796114471),(1343,12986944728738600034329),(1344,238047824592932),(1345,1261038134381191175),(1346,1148557009711120574),(1347,12618144956902162473030),(1348,963872030854742070),(1349,1955580071587937984520),(1350,153933775577093),(1351,1396146124611698710),(1352,8117414155483744444556),(1353,1855536379099578400),(1354,153933775577110),(1355,38388006873149807557795872),(1356,162731277991944),(1357,62870636653085369849487502),(1358,1927609366165815349),(1359,162731277991961),(1360,7748434238013413949587),(1361,3579091732647238639624),(1362,1445708812874547232),(1363,1720480069539831902),(1364,180329101525062),(1365,9076811516241478590614),(1366,7084252354570109820981),(1367,623979815286658158755778363540),(1368,1715922041267961924),(1369,972895731307806868),(1370,11806479192864883712025),(1371,104465887019161),(1372,162730942447641),(1373,8633945522391370449041),(1374,15101255864),(1375,1013431975908999261),(1376,76473192036147686804832416),(1377,869299194036486289),(1378,7674638264415596716168),(1379,25703596102),(1380,135255031455928),(1381,869299194036592800),(1382,1607853794636169276),(1383,9076811514592278274246),(1384,423388948346871890),(1386,38487470686216),(1387,1148555360443572414),(1388,1950076232515371016),(1389,70729281737446155904893088),(1390,869295895300382880),(1391,22817710162),(1392,3394583752916427022344),(1393,22817726549),(1394,9076694401758298259591),(1395,59378326077448),(1396,38387490355314592152240172),(1397,140200014946457),(1398,7785354762053053759622),(1399,65288783413198209519108231),(1400,65288783476258500376731781),(1401,579414275845580449135289696413),(1402,8633945521841614635168),(1403,391858252255903766),(1404,1148538315999994054),(1405,6494006103054195196039),(1406,8633945524590595031200),(1407,1013431976446255264),(1408,1013428677844271264),(1409,563017029804990493),(1410,1013428677844263072),(1411,8302007725051778171037),(1412,9076626847213795205143),(1413,51682885648422),(1414,6936804533563037032601),(1415,74356059178275094828277920),(1416,12987070831177568526368),(1417,8633945524590595031185),(1418,8781474434586324025489),(1419,3579051193653321211912),(1420,9408708773487305965734),(1421,23892369444),(1422,846777897163235461),(1423,8117414171977224265876),(1424,1126029664986824828),(1425,9076766473643772076103),(1426,7969952822025031950489),(1427,7748752081750438496603893685411872),(1428,968391031027835033),(1429,1139534415213011092),(1430,9408852906269715513494),(1431,180325276221457),(1432,9076667380160534036646),(1433,23891451940),(1434,8191210148874247389329),(1435,9298023808193663434908),(1436,1148555360443285615),(1437,1148555360442638399),(1438,9408978989464948195503),(1439,9076626847213997645974),(1440,139101979811997),(1441,8191183131675536392342),(1442,7121271975400382398614),(1443,8301827554674377588872),(1444,24025686054),(1445,1148524020133961878),(1446,631425893227562073486848860322),(1447,77078097870502242115002530),(1448,70730462351584870983368866),(1449,954848893111279751),(1450,104465887043719),(1451,1013430876934242399),(1452,9335106449725394895010),(1453,1135011022027219100),(1454,7969952822021810364549),(1455,74659139314011080502747269),(1456,869295895434543127),(1457,1720444885033402430),(1458,9297978754048064987190),(1459,9408947485158747242658),(1460,14020088513050138124341),(1461,77078097852481245260644514),(1462,32038969451238373051219972),(1463,1148557009710989502),(1464,1139531664621764789),(1465,14647012062339038109700),(1466,2398355982998929932296),(1467,9261373529272213880982),(1468,24025874487),(1469,187471430713369),(1470,1148555360442638431),(1471,122060220833942),(1472,1261038134381191187),(1473,38388006895683750760792096),(1474,4685909893919564873760),(1475,1396149973036507155),(1476,118210453495989),(1477,1531277205727518788),(1478,12987079838376621506589),(1479,12987079838376621940768),(1480,140204712845502),(1481,1402114696782375206920),(1482,106115690905654),(1483,869298094457921700),(1484,115464960131176044576809022),(1485,153933775577105),(1486,495430047562612774),(1487,139102986404027),(1488,38387896201692564689485856),(1489,11879620740),(1490,864779643436367888),(1491,13691822245),(1492,194069977014354),(1493,24025546807),(1494,8117540287063797440669),(1495,9335025395928627847325),(1496,8117540287063797440645),(1497,981897982156210240),(1498,1396183508611162150),(1499,180325611864089),(1500,1396163716932059143),(1501,1589840494832894014),(1502,1148524020469465248),(1503,3579091739247865643040),(1504,12987070831176964505632),(1505,208924121587772),(1506,12987070831177568362525),(1507,9076770979996205891767),(1508,37480722203628425615786028),(1509,37480722203630075017445425),(1510,37480722203628425615786033),(1511,16040648838),(1512,37480722140567033904218156),(1513,959372835784401053),(1514,1585388571379613728),(1515,11437229051170506792998),(1516,815235655193903188),(1517,114859759342597481028755488),(1518,229256563695693),(1519,140200686092433),(1520,1004420927289540672),(1521,24025161735),(1522,18790744089),(1523,1860056473280561214),(1524,1139516820879220884),(1525,38387453493361538668937248),(1526,869294795519344656),(1527,1396220891536703526),(1528,140200484135007),(1529,119687567288490562035482690),(1530,2941209),(1531,9335043396581295685780),(1532,210015244607582),(1533,519972560299795235629690440237428496515116),(1534,195719311499332),(1535,180325276237849),(1536,115465402853049207104331808),(1537,23891632164),(1538,11806488233050628382752),(1539,195721458753581),(1540,38884482953724090928020864300525830295),(1541,162730942341125),(1542,169876694179862),(1543,154484605239304),(1544,154484605222920),(1545,216192575470772232),(1546,1720480069539807326),(1547,972895727079120967),(1548,14429913241),(1549,14020088513049064415269),(1550,1720444885033402462),(1551,23891632196),(1552,623989487689483388551901184148),(1553,1148557009711014095),(1554,140204712566957),(1555,140204712763580),(1556,932341890627543180),(1557,77078097798422107753037981),(1558,1585320401456857105),(1559,1819512527936503857),(1560,981902380337037398),(1561,3579091732649654616072),(1562,2398346971950310694920),(1563,15975452393708987047968),(1564,1585320401456799761),(1565,436900847075721241),(1566,436899746758787097),(1567,2398355979149968146440),(1568,1148524020469530800),(1569,1531274456948449348),(1570,233659576123417),(1571,120960709206164),(1572,38387453479834795660148768),(1573,572024226576769071),(1574,1130504673687797908),(1575,154486752968712),(1576,180324604641285),(1577,140204511772847),(1578,37387086626824),(1579,27716862007),(1580,162731412193288),(1581,1053962173398220997),(1583,226501543010312),(1584,106115624304785),(1585,24025620535),(1586,1148536116775346326),(1587,972894631594459268),(1588,76170591772475986719899784),(1589,77078356106898279945904290),(1590,135255702618238),(1591,27984953380),(1592,855785096551391255),(1593,103366442524835),(1594,103366375415980),(1595,70730204200766575679750292),(1596,77078356124919273377595554),(1597,14429888665),(1598,1139529467276435661),(1599,28789964825),(1600,139104999669933),(1601,76473782516606729610182818),(1602,122408425186410819356295234),(1603,9335065929974743072916),(1604,4612235508164025917485),(1605,38388006895683750760775712),(1606,9408947485157740609698),(1607,631423777607526369422141046941),(1608,119688342092277903713206338),(1609,139104999932113),(1610,65288783476258500376731796),(1611,9408965512753543962758),(1612,13826056329),(1613,140202833543321),(1614,9335178507319365796000),(1615,9335178507319097163837),(1616,3579091736498750619656),(1617,68010047175511386971357332),(1618,23892697156),(1619,38388006895683748747452445),(1620,139102986404013),(1621,65288783476248604302254213),(1622,65289927250955564112724121),(1623,40878142403238242885307048907329765384),(1624,74356907868128918732193926),(1625,9076770979996205498502),(1626,118761685434515),(1627,972878684850626695),(1628,123709488251030),(1629,66796730625444760787353622),(1630,13221855397),(1631,7969822190145161560199),(1632,108211479577011088911949906),(1633,7969961814928219381908),(1634,7859141737249454104708),(1635,828761849185075332),(1636,62870636653085369849487496),(1637,100617260753049),(1638,22884679716),(1639,9408947485158344679574),(1640,6457112614906776092808),(1641,9076770979996407218326),(1642,27716673574),(1643,129754184147025),(1644,130849199235121),(1645,22817767509),(1646,188022797295638),(1647,9076653869361651925166),(1648,37480722203628425615786021),(1649,495447641896304662),(1650,990910679573217349),(1651,140204712902846),(1652,631420150387174527681011482786),(1653,24025874519),(1654,5704925220),(1655,950360688592978068),(1656,27716862022),(1657,579414276103857388564816240817),(1658,226504764604424),(1659,1139540463198052540),(1660,1616862093402554430),(1661,7969961830873688367239),(1662,1013428125940752519),(1663,140204511576254),(1664,12617964804669589348377),(1665,990910679573217413),(1666,65289853418943272866545817),(1667,1261061226339966998),(1668,1531277205324726301),(1669,103670074941846170930438166),(1670,7563957791726800871560),(1671,187468410437640),(1672,1112508417590075540),(1673,140202632265903),(1674,140202162692249),(1675,140202833731774),(1676,11806353092076257116189),(1677,990910129816969369),(1678,1139540462862344349),(1679,1139548159443738781),(1680,140203706294462),(1681,17114456254),(1682,9335178530960543547549),(1683,23891304501),(1684,140204713099439),(1685,15053034108739421585474),(1687,8302034751047723122833),(1688,2924853),(1689,123314344747336099095494722),(1690,139102516584605),(1691,9076770979996205965462),(1692,968379483134885942),(1693,846776247694598292),(1694,549484238542905394),(1695,24025423925),(1696,869298094323679380),(1697,14429986969),(1698,170982246072370),(1699,1950094376806252576),(1700,1261055728110739464),(1701,972894631594926228),(1702,51683221233749),(1703,140202632405182),(1704,24026931270),(1705,1441187619047473169),(1706,14093884498192558989367),(1707,135254427312281),(1708,197367035363353),(1709,74357129233564152391909510),(1710,9076622340864584368191),(1711,1013431976446263441),(1712,9076798003793396162710),(1713,9408852906269715611783),(1714,9076798002144061571207),(1715,169328347856901),(1716,7932955736241568268438),(1717,999917878962151559),(1718,122060220833927),(1719,74356907868128918665224327),(1720,1013430876934611104),(1721,8302034753247350333593),(1722,1013431976714764445),(1723,1013430876934635615),(1724,139104127328388),(1725,13245334237813953413158),(1726,115457101809195093984813111),(1727,74357129229057803783684231),(1728,9335025395928627650713),(1729,1139528917520195737),(1730,1387177408264028189),(1731,139102986592444),(1732,139101979516989),(1733,1130525566757953671),(1734,1148519072330473495),(1735,9076748448252428738710),(1736,990910679572709523),(1737,9408852908469007302810),(1738,140201759989950),(1739,414379000178802696),(1740,135254225911961),(1741,9335065929974743187652),(1742,7859141737249454194841),(1743,8302007711854148894868),(1744,135254225903769),(1745,14295687321),(1746,11806208975238779371537),(1747,1148518522240155798),(1748,11806479192865823432736),(1749,9408979012556504359090),(1750,981901280825409620),(1751,77077654891907956163715217),(1752,162730137034759),(1753,7822126636516986896468),(1754,314474552489310664250559447078),(1755,1612484401680801860),(1756,12617996332616565071891),(1757,2576128490155799620174094440783916),(1758,9334917296341484306460),(1759,959367338091905181),(1760,15385147560759206117436),(1761,981897982155882520),(1762,15237433991081979469849),(1763,999917878961578119),(1764,1112506219103461523),(1765,119311306506264),(1766,999917878961954963),(1767,170427993702422),(1768,8302007711854148878472),(1769,631423777755100336306609701014),(1770,391843407506751510),(1771,140202833797304),(1772,37783433305411992103944221),(1773,9408839397120100843670),(1774,50583374045252),(1775,1396163716931960851),(1776,83019436843046),(1777,7010555477762455486575),(1778,1013431975707672733),(1779,9335065929424987373764),(1780,27985281077),(1781,2576128491667288936085707345477676),(1782,169328817692725),(1783,1585320401457225760),(1784,119302783664152),(1785,262463237744553761983627837444),(1786,1134986279256858705),(1787,140204713033950),(1788,1008926177124515936),(1789,2150158272886700103058918511525892),(1790,122113314174702019414515744),(1791,20669964338),(1792,139104060407987),(1793,9076622342514455814294),(1794,103069596961161517914824729),(1795,3691421744),(1796,16980467900),(1797,162731278073864),(1798,129205569839230),(1800,47832447205398),(1802,74357608704760788118331430),(1803,6174728277),(1804,572025878663061589)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756142,get4 s2756142 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756142 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x171c23e861b0c1d 0x36425842c38b8a 0x229c69287fe8b9f 0x17042e386528d87) (w 0x12b606d84ac8dff 0x2bba4abc0610405 0x1141c34ad3808e 0x342c2584aef8092)) (q (w 0x2a41dd4c5d8a92 0x34960d08121016a 0x357a696c55f1009 0xb746624e0f8abe) (w 0x11f46f34cc5851e 0x149c23e8d029bcf 0x26564ca84c09c27 0x1b0a58dcb1b0941))) (q (q (w 0x171c1828313062a 0x8c42d346c38b82 0x29416a422d845a 0x1ad2052c615051e) (w 0x22ba70dc3070622 0x387646689051182 0x1bfc4534e1f8e02 0xa0c1428b6c8dff)) (q (w 0x388e2808a369c43 0x38960c48063187d 0x2582713c5491941 0x176c3654e298632) (w 0x38b61e389fa9c57 0x38be5a48571112d 0x1bfa718c3e50b69 0x38ba37fc4f10a02)))) (q (q (q (w 0x38be4c7885503d2 0x184450a4e338706 0x210250ac5c30b8e 0x225c0e78e1505d6) (w 0x7a42b886bb03fa 0x98c50a88551c5e 0x171c308866f0a82 0x38cc3804a158b86)) (q (w 0x219c1318189072a 0x1f8a70ac35303fe 0x19c43378e15142a 0x28562e185c70c22) (w 0x186470ac38315ad 0x34861a98d209c5f 0x38b2719c98f0b69 0x11cc42084ab0e6e))) (q (q (w 0xf74564888d014a 0x18441a84737912e 0x171c50a889f06a3 0x17644134a158b86) (w 0x33ac23c83cb078a 0x230c4c784ab0b52 0x1c3435e86bb0e7a 0x210403181cf040a)) (q (w 0x170c17282df0fc6 0x22ac13188790b72 0x1f8a2dcc3dd142a 0x81c420806305d6) (w 0x357a386c2631c0e 0x1c3442a85b90a82 0xf742fb827d0c46 0x1c3610d81ff042a))))) (q (q (q (q (w 0xf1c0ce8abf1bb9 0x1cdc5648541111a 0x49a39bc4a50c2a 0x1b1426d81af1466) (w 0x134031876f0fc6 0x7a41ad82071692 0x98c386873710aa 0x9f450a88ab10ce)) (q (w 0x7fc10a83dd0bee 0x1b443d445f78436 0x27c444688c10d86 0x2232368c549150e) (w 0xe44716870d8d86 0x1d0439c870b1186 0xa3c42081cf0da2 0xb3c16a835304fe))) (q (q (w 0xf744d1885504c6 0x7fc4338a151156 0x39c68387e28da3 0x33c25887410d62) (w 0x268c42a85490da2 0x219c50a88ab07ba 0x268c42a861503fe 0x22ac1ee85f7113e)) (q (w 0x16e40ff8867142a 0x227c2a489a310aa 0x22ac43383dd0bee 0xe5a2dcc1ff142a) (w 0x230c3838e2d0e1a 0x73c10286bd0d82 0x21040c480630bef 0x98c17282df0fc6)))) (q (q (q (w 0x2b82368c1ff10ce 0x1c361e3818900c6 0x1bfc3868c190fc5 0x1b4434a888d0e6f) (w 0x7fc43385b9112e 0x210463d87e28da3 0x7a41ad8e071c4a 0x225c13186d110aa)) (q (w 0x22ac0ff88670b72 0x34b413e46d1942a 0x854368889f099e 0x16e444b81ff0436) (w 0xb0c13f829c90f3 0x230c716888d0d86 0x215410286bd12e2 0x225c1318e07039e))) (q (q (w 0x1f8c03188670b72 0x2632161c1ff10f2 0x235c16386c3819e 0x81c10183d70d76) (w 0xb7c42a81e906b6 0x18c16188410c4a 0x227c26788790fc6 0x16e444b86130da2)) (q (w 0x22ac0ff886704c6 0x3a425f42c3942a 0xc1418a8b208b73 0x33ea368c5c10b8e) (w 0x21e60fa81f30096 0x1df2460c04b1add 0x12c1f44a158d6a 0x38b452a8a02957f)))))) (q (q (q (q (q (w 0x295616181e104c6 0x2af43f18e25113d 0x784433826318f6 0x2d541a982df03fe) (w 0x171c147860f090e 0x21040f986150b8a 0x86c0fa800b14aa 0x7fe244840d0586)) (q (w 0x1f8a243c4cb10f1 0x1dbc35f8ab91b42 0x223424388971692 0x18540f0826303fe) (w 0x7ce161821b03e6 0x7fe2e185c706a1 0x342c47c88110ccd 0x86e2a480d906b6))) (q (q (w 0x317447c85ad13b5 0xd6c10d85491a16 0x13d4574421b81b2 0x22346cc87e28587) (w 0x366426d853a86a3 0x1b82243c40d0806 0x9fc14f866798fe 0x5f429d84950c1e)) (q (w 0x103420185c70aee 0x121c3f187ff0b8a 0x381466d440d8c4a 0x164c4468897075a) (w 0x103444f84d5099e 0x2104278830503e6 0x189424387e30672 0x17043298e09067e)))) (q (q (q (w 0x335436c440d8b8e 0x73c0f4829d090f 0x261447f453b8502 0x14ea2e2c29f0dc2) (w 0x21543098897060a 0xce4420840d0c2a 0x2a1c455440d9c12 0x1cac466898f1982)) (q (w 0xf7437f8473144e 0x350c6cc8897111a 0x383439f453b8b8e 0x21e62e185c71156) (w 0x5dc4828aa70759 0x2ffc0318e270e1e 0x170c2fc83dd08aa 0x29562a481f30b82))) (q (q (w 0x230c716487990f2 0x2edc07087111082 0x132c44685f908aa 0x14ec3f18879112e) (w 0x7cc2e085c30c4a 0x210229dc40d114e 0x1c443ff87f5066e 0x377451a83af0a1e)) (q (w 0x17042e185f90b2a 0xf1c26d87e303e6 0x229c1ee8ac9111a 0x189455e8897081a) (w 0x49a29dc53b113e 0x33c0d6870f1552 0x7a446a87e319aa 0xf7422a846f14aa))))) (q (q (q (q (w 0x102420185c30bf2 0x103445381f30b82 0x15dc30a88550c3a 0x22ac30988970a92) (w 0x1db20d6c53b0c22 0x1f142da80610e2e 0xf7422a846d03d2 0x7cc2e085c30bf2)) (q (w 0x215444b81ad113e 0x6b629d86150c26 0x100e3d1876919d5 0x32144ed41b5836a) (w 0xc3c1d286cf06a6 0x29441f943a5860a 0x17fc457440d8b4a 0x1b1450082c10a77))) (q (q (w 0x7a45a4876f0eda 0xd4c2a0838310aa 0x171c30886710cde 0xd422cac8970b86) (w 0x23343898a8717fe 0xd4230ec74b0e9e 0x16242c081890dfe 0x152442a86150c3a)) (q (w 0x219c2ca88ab1346 0x170c2fc8455035a 0x225c1ee81f30b82 0x784052884086a3) (w 0x1afc46182031c5a 0xf1c1f987190e22 0x215430a8ac9111a 0x1f14030826b040e)))) (q (q (q (w 0xf741a8889f08da 0x11540d68867112e 0x7cc2e085c30bf2 0x6b439b8866814b) (w 0x6b60528695111a 0x2940d68abd113d 0x6b605c8122814b 0x2042193c327072d)) (q (w 0x3646aa88f511f2 0x7a43c9435186b6 0xe7c2cac1cf00c6 0xb8c42087e310aa) (w 0xd4c05282e905da 0x210436883928c3b 0xf743ab80e10e16 0x15040c489d70b12))) (q (q (w 0x17e422a835318da 0x187443381f30b82 0x29430f88ab0ce2 0x1bfe03185c30b8e) (w 0x22ac37f81ff113d 0x1bfe495829c83ff 0x73c3688281073e 0xb9417588551082)) (q (w 0x187443381ff0fc6 0x187c455867106a6 0x7fe2e185c7014a 0x2a6230ec1cf0539) (w 0x21540f487179036 0x29417482e31082 0x14d4386888c8e6f 0x3824329834909e2))))))) (q (q (q (q (q (q (w 0x170410f85c7042a 0x32ba10ac0e110ce 0x22341ce847d0a82 0x3e410a88a71c46) (w 0x225c070884105de 0x188c20481891c4e 0x170c2fc84550c3e 0x219c0f985c1014a)) (q (w 0x7fc3f180630e6e 0x87e1ad8b74842b 0xe5c204c9c90409 0xb7c2fb88408b8f) (w 0x9ac0c2821f10aa 0x85444f846d0f8a 0x17e4031873710ce 0x2940f985c10b86))) (q (q (w 0xfa20f9c7e303fe 0x73c37f4215808a 0x1b440ff835b073e 0x210414082ed10ce) (w 0x7cc172885505d6 0xdbc1d640a5814a 0x7fe5b986ca83e7 0xa722e0c5490b9d)) (q (w 0xa1c16045c38506 0x152c2ec86608b9f 0x11541eb8bfe8bef 0x1bfe1e3899c8da3) (w 0x1c361e384f91885 0xf7423c854d0955 0x1e4e3438c2e8e6f 0x1f160e582690409)))) (q (q (q (w 0x16a222fc72708bd 0x162a1e7c1d1079e 0x106622c83f90832 0x11641e28bfd0b15) (w 0x27e04f80008e4f 0x1f8e08480570d0d 0x1b723ffc06307f1 0x1b72408c6cb03ce)) (q (w 0x35c345484188f6 0x6246d4485581a6 0x21e62848a7e90cf 0x162a446c3c507e5) (w 0xd5c367489789fe 0x2e3c5e4489f86ba 0x22ae0f48cd4914f 0x38c247ac0dd0db9))) (q (q (w 0xa5c550492b83de 0x1b8e0e786e29393 0x354a0d1c1a30359 0x37434541ad8316) (w 0xf345fe848a94a3 0x12ac21d8c1c879b 0x1d1428a443b8a9e 0x173432245158d9a)) (q (w 0x1d1619c8dbc8d9b 0x198a52ac33916e1 0x4c40b54a7f86b6 0x20c44978844950f) (w 0x2a9e5b488649543 0x2aa60e783130549 0x2c86615833b16cd 0xc445bac1d30549))))) (q (q (q (q (w 0x1b3618c86cc97fb 0x25fe05b82dd12fd 0xeba4cdc2dd1335 0x10ac3f34c2b8672) (w 0x882621c7d10fca 0xb541b3836d037e 0x266a62ec0a505a6 0x6c4615499b851e)) (q (w 0x8ac1024c2b85ce 0x1a863eb86a098db 0x23a263fc36f0751 0x1992474c281038e) (w 0xb62657c63105e2 0x203c1bd4cc18c32 0x1c7a683c0a506e2 0x170a696c50b09f2))) (q (q (w 0xbe43c045c3861e 0x10c0fa42f98582 0x19d430585e11982 0xe0c0b986190ce6) (w 0x6fc1684cc181ce 0xc741524d5f8382 0x29445f4d6f838e 0x8860528220917f)) (q (w 0x1d6a1b9c0a506e5 0x294511475b814a 0xcce05283329447 0x2902521c0a51485) (w 0x2941954a41814a 0x2bce0528af28657 0x2bd257ec0a515f9 0x2944b74af5814a)))) (q (q (q (w 0xdee052837a92df 0x2c4a56dc0a515b5 0x2945a84b13814a 0x2d660528b5896a3) (w 0x2daa4f1c0a513c5 0x2945a64b6b814a 0x260528008969b 0x21da476c0a511d9)) (q (w 0x29413a4877814a 0x3e052800e84eb 0x31aa009c0a50025 0x2945a74c6b814a) (w 0x320e0528c82969f 0x31da0a2c0a50289 0x2946474c77814a 0x316e0528c5a991f))) (q (q (w 0x17b2359c0a50d65 0x29455d45ed814a 0x9de05282769577 0x154a604c0a51811) (w 0x2941664553814a 0x2b060528ac0859b 0x33a2505c0a51415 0x29443d4ce9814a)) (q (w 0x33ce0528cf290f7 0x31e2120c0a50481 0x2946d74c79814a 0x118e05284629b43) (w 0x24f20a9c0a502a5 0xa1c17c40a5814a 0xb6c17387d285f3 0x65c0cf87de927b)))))) (q (q (q (q (q (w 0x36be00487849b53 0x1b3a6dec0f5059d 0x4c3bd4ddd86b2 0x4c3944e058012) (w 0x66c0c887ac9c13 0x67c3fd4ba5974a 0xcdc4014e0d8322 0x36be0078dae9c4b)) (q (w 0x39c6674e278026 0x341c5b34ccf8c32 0x314c5b54d078c32 0x38d61c28d129c63) (w 0xe141104e3793c6 0x108e21186529c73 0x39404382ff02e5 0xbfe2fe829c810f))) (q (q (w 0x3826004800f1c11 0x38ee18383110d9d 0x1eb217fc2ff0c8d 0x9fc38d4e3d830a) (w 0x7040de82b29c7f 0x390e2eb86749c83 0x24ba487ce37121d 0xde41104e37819e)) (q (w 0x310c3ea4e4586fe 0x15ac2b98bb29887 0x4c00780149c8f 0x4bc0a94e498012) (w 0x2bc060877e82a7 0x3c7024e4b8f96 0xd9e1b382209c0b 0x2282726c19f10a1)))) (q (q (q (w 0x54a727c85117d2 0xdb41b3415381c6 0x37ee1e48dfa86cf 0x394607780f50f05) (w 0xf320a9c01102a5 0x166a1e6c8c31262 0x28bc110459b88c2 0x1bec1c84a2f9c8a)) (q (w 0x394e0c987f08df7 0xeaa72ac1931415 0x39c6cf4e5784ee 0x6f44f088069b3f) (w 0x396e073875a9cb3 0x2aba72ec0ef0029 0x53a72fc2b113c6 0x1cb4571407b80f6))) (q (q (w 0x39861438dea8e5b 0xc0a247cd0f091d 0x8ea181c2210c76 0x2344680423b8316) (w 0x343e236859e8c77 0x17e22cdc5630b35 0xd145864e638bc6 0x39961298172961b)) (q (w 0xada733c0e30ef5 0x33b2734c0b71486 0x24a46754e6b88e6 0xf940f78af69253) (w 0x1b966dd86e49cdb 0x39be28e852d0025 0x33fa4bcc9790915 0xcfc4194e7186ee))))) (q (q (q (q (w 0x179433c4e738fda 0x19e60c9859c8bcb 0x902627cc4f020d 0x97e67389d904be) (w 0xfda73ac6110c66 0x14bc6ba4e778e2a 0x32366468b6a9cf3 0xdca4bcc3c712f1)) (q (w 0x39bc6d74e7b8ba6 0x24a42574daf8a3a 0x39be30889d90bae 0x39f628d852b1c4d) (w 0xf1c2398921095d 0x1bee1ae86fa9cff 0x3a062a783e319c5 0x16c2733c0e51ccd))) (q (q (w 0x24a44574e8399f2 0x3a1657283ba9253 0x24861e38921115d 0x1cd2743c4a90b69) (w 0x293c4634a1f943e 0x35d62b28d749d13 0xea2745c383156d 0x641fa4e0d9c1a)) (q (w 0xd541ac8df28033 0x244e14089129d1b 0x3772747c5d30441 0x19f43734ddd86aa) (w 0x3a4e26d859c9d23 0x381274ac6a70205 0x195a74bc56b0ae6 0x63c0484e998666)))) (q (q (q (w 0x3a764c783ee9d37 0x73c40d82a10db2 0x7344744e9f8502 0x11cc0e78cec91d3) (w 0x2cbe22e8b2e9d43 0x1d8c3ac86bf1d39 0x2d3a74ec1cf0b4e 0x235c17c4b4f8be2)) (q (w 0x177c2b989d885f3 0x113c5b74ea38c22 0x36da5b7c6330ce2 0x1cf446187150ed6) (w 0x20f41e389f10e72 0x23b26dbc3dd08e6 0x13c470b4ea5832e 0x23b42c98b709d4f))) (q (q (w 0x8dc1b94ea98672 0x7a439642378752 0x3aae03788328e5b 0x2e6a518c1871461) (w 0x13743124ead830e 0x28416a4eaf85c6 0xcb413a4eb183ea 0xdbc0cd8877075a)) (q (w 0x304660881049d67 0x1a6a6fdc3b31bf5 0x337a75ac2e90672 0x1eea4e2c2d1138a) (w 0xb8c4184eb79ade 0x1a641524eb985d2 0xa9438e878c9d77 0x3afe26d8d569d7b)))))))) (q (q (q (q (q (q (q (w 0xe9a760c5d3117d 0x2512761c6551cf6 0xcf41b94ec19d82 0x1b043b583ee9d8b) (w 0x2d12763c1cf0dd6 0x395a5a2c19701ce 0x3647264e5786e6 0x3b2e1b78d5e9d93)) (q (w 0x111a766ca4f0549 0xf1c24744478ac6 0x364247c06308e6 0x102613584089d9f) (w 0x882768c5230cad 0x9cc5624ed386fa 0x3b56763839e958b 0x178463c4ed786b6))) (q (q (w 0x29c21a3c333068e 0xd6c4a683931292 0x31e62f48c789db3 0x4b276dc17b0ff5) (w 0x148c32c4edd86aa 0x174c63c46598c6a 0x19841ab8ae898f3 0x241460a4edf8cca)) (q (w 0x38e61be8e38982b 0x5ca770c3dd1345 0xb943124ee39c8a 0xa72773c6151dcb) (w 0xc142e4886f90de 0x3bae2b185969dd3 0x3bb617280e7024d 0x3bbe02e81851825)))) (q (q (q (w 0x2b5a778c6871c75 0x13c0834ef386a6 0x136c0d2859e809f 0x3bde06d8ef09deb) (w 0x30d6031817b1869 0x39141108295156d 0x3bee0e3829c9df3 0x80a531c0b514c5)) (q (w 0x2e46d94efd80a6 0x376e2b38dda9b67 0x399a709c4c91c25 0xedc4c04e6781ce) (w 0x31ae2b88c6a9303 0x33ca5e8c22b17a1 0x132c1ce43998732 0x265630d8994873b))) (q (q (w 0x1d6a181ca430605 0x2c0434cf39c82 0x39b606e8e6c810f 0x2c823bbc1ed0eed) (w 0x390472f4b2186ee 0xfbe0e783ee9c83 0x126c2138d0307a5 0x194c26a86051cbf)) (q (w 0x3bfe56486030a4e 0x21a1ccc2db0731 0x2a40a94087880e 0x35260318d4882a7) (w 0xb7c59e838319bd 0x335259ec28f0c2a 0x33b452f872b03f2 0xf7423983c715be))))) (q (q (q (q (w 0xd1405b895299db 0x38c674b8e3092a7 0x3c061a2852f16e1 0x32c107800b1d61) (w 0xb7c52b82b118ea 0x2d5a065c28f0c2a 0xf1c52f4b5782ee 0x297e031847307ba)) (q (w 0x3a3a63ac1e119a9 0x3a3e32b865b0c6e 0x6145cd43338666 0x21643088d569737) (w 0x182c16c4eb1908e 0x2cd45174f038c06 0x38cc3954a2f9c8a 0x38ce0bd8102966b))) (q (q (w 0x2b024d6c9ad0d4d 0x6243e54f0585c2 0x103c5b54f078306 0x18444ec85df0bc2) (w 0xcc6198888496d7 0x17962b983850bc9 0xe1a784c0670241 0x28ac47343879cca)) (q (w 0x1662515c35b0bb6 0x343a732c51b0ab2 0x2e7c1104f0b833a 0x73c5404b9f93c6) (w 0xc1e1838bd09503 0x1d5c152878d0832 0x9944b888c30e2a 0x304c35486ad0d62)))) (q (q (q (w 0x73c54544198212 0x2a2e41e878d80c6 0x10625e8c28317a1 0x10660e780630312) (w 0x73c4b888c31d79 0x23c647881029d7b 0xa140698c0d0541 0x11ec06988f0981b)) (q (w 0x2ff65fe87ba91e3 0x167c2cc8c7d11ed 0x25b2786c52702ee 0x18924b6c0b10902) (w 0x3abc4264f0f85c6 0x3c461718efe9d5f 0x1f02789cebd0e5d 0x3c5641081791d66))) (q (q (w 0x3472459c8b30205 0xb42514f178a6a 0x3af43548be49e33 0x18cc40a88fc9e37) (w 0x1fac29a8722902b 0x3c760088007001a 0x3c7e0e081bf05a9 0x552416c82d0f95)) (q (w 0x24a790c0730186 0x586099816108c6 0x118e28d852b1b59 0x20c0b984430131) (w 0x94e12982209e47 0x392273bce770d59 0x582724c51f0a62 0x2ff20b0c0730326)))))) (q (q (q (q (q (w 0xc5c3674f259c76 0xc743674f278612 0xf2c2d44f29861a 0xf4a796c1d51e57) (w 0x2c43c2441f883e 0xa9411283969e5f 0xcb413b43118622 0x167c63e8dc29e63)) (q (w 0x15dc6d48e651316 0xc4c4164da98a4e 0xf2c3b8482d860a 0x3a6629a8e989ccb) (w 0x1282799c26b0409 0x2462d8013077a 0x12aa79ac40f001e 0x231279bc3b5076e))) (q (q (w 0x22ba1efc05107be 0x152422b882708f2 0x13e06b804e9e73 0x4b21efc0d707bd) (w 0x15dc706412d838e 0xed41db89f09c1b 0x342c37489a6876f 0x1ba62a4835b1226)) (q (w 0xe5c1c98357185d 0x1bbc140812c9227 0x14c4713412d8572 0x9c04949a78a3e) (w 0x12b2685c3d30056 0x2e345f944ad88f6 0x27e25f9cdef0b12 0x24a6f7c36103c6)))) (q (q (q (w 0xee46cd4f3b80fe 0x24009840f077a 0x262c3c58467001e 0x3cf626b85270b3e) (w 0x65c7824f3f8332 0x18dc2e98e569e83 0x366a72bc6570cb6 0x271c1524f4387a6)) (q (w 0x3d16182861c938f 0x1d9c2e488c30b4d 0xbac4194f478caa 0x3a240814f4985da) (w 0x195c09a83489d13 0x181428f84ef102a 0x3a6469186731766 0x18cc09e8e471c6a))) (q (q (w 0x23e414f4135901e 0x1aa43538971119a 0x25c475b43498206 0x5f403181090d52) (w 0x395a723c0d711f3 0xb4274cc5350322 0x22327a5c6050c1a 0x11c458d488d88b2)) (q (w 0x5ac4e581729637 0xfea4e5c0811e46 0x13646ab4f2388f2 0xcf445f80a49e9b) (w 0x103c23f860e814b 0x3b0245fc1c10386 0x183a760c611014a 0x8d42fc42fd85fa))))) (q (q (q (q (w 0xc4c3f74f4f8ba6 0xef417e4f51908e 0x4c004800f0442 0x348c2b585a1081e) (w 0x1844694863319ce 0x101c2b98b6a85fb 0x195c17e8241117e 0x34a409e8633102a)) (q (w 0x263c67542fd8c22 0x9fc2eb861d0db2 0xef41df83130c1e 0x4c004800f1c92) (w 0x348c5428135081e 0x14d409e86110c66 0x37da09ac2fd0a3e 0xe0c14c48158bbe))) (q (q (w 0xef4307813506fa 0x3c1df8611081e 0x3a8c00986330012 0x4d609e82fd0a3e) (w 0xa6631983850481 0x19521bece5f0ca5 0x98c70345f58bea 0xeb41a98ed496d7)) (q (w 0x2140b54b6b96d6 0x399c3bd837316b2 0xcb45b581371016 0xf4c6e48c9d067a) (w 0xdf4298819716be 0x180c302878b1b02 0x13641768f4d1dce 0x32761828348810b)))) (q (q (q (w 0x1874673c5ff13e1 0x1d8c3ac8699119a 0xb4c0f08de09c93 0x339c6ff4de185a2) (w 0x1aa43538971119a 0x339e1ee80630212 0x1b2c36980550db9 0x2ee46f7822b06be)) (q (w 0x3a744fc82011bbe 0x7a440d8e071d8e 0x73c15c86ef0502 0xe243f087e700ab) (w 0x7a476382c49773 0x3d4e06c8e5f8502 0x172474e4bb99772 0x39de73b81089eab))) (q (q (w 0x1c642fa86991e89 0x37841fb827f0c16 0x1eac4ee845d07ba 0x1854171836f1d66) (w 0x1f3c3f387d30a92 0x32741228e469e8b 0x202c377830516b2 0x5f442c854910a6)) (q (w 0x318475687b4993b 0x174c6f483730d52 0x1fbc64e86550b92 0x174e30186151016) (w 0xc14333c6670549 0x339c42c4c6182fa 0x182c4e24c9d82fa 0x3274171836f0bea))))))) (q (q (q (q (q (q (w 0x18724e2c1cf18c2 0xfdc18287190d32 0x9fc305845d0bea 0xf740318de10f5a) (w 0x1524171836f1d66 0x271440187ef0fd6 0x174e5dc8f450ba6 0x3b2a2fac2470da5)) (q (w 0x195c405860305c6 0x14d40c8833f1cae 0x174e0428bb90ba6 0xa0474e89370c39) (w 0x38047748656926f 0x271616c8f0304fe 0x1d965a487651531 0x1aa434388c31e59))) (q (q (w 0x23e447881091e52 0x216c43287f114de 0x18c3b281e503d6 0x2ee6766810891f3) (w 0x3646ea4c618626 0x327642c87e70502 0x3a52673c5351a3d 0x18841be426784ce)) (q (w 0xfda310c6030c0a 0x1a4c16247918f22 0x15042ff8e6e8d27 0xf740f488d50d26) (w 0x3a8c28f8dc29a3f 0x1844411813d05fa 0x347a411c4df0fce 0x38c268fc82301b2)))) (q (q (q (w 0x18443198b3d1016 0x2cf609e8d1f184a 0x18ee31d85ff0d25 0x189268fc3431c89) (w 0x3b0a6f4c2e91d6a 0x9dc24c8d410c16 0x31cc6f4833116e2 0x3506037833905d2)) (q (w 0x3cf2718c0130191 0x149c75e4e478362 0x3cd40048e309caf 0x167c4c5878b08ce) (w 0x391c293833f0742 0x391e304849a9c63 0x398a698cd310549 0x398e1968b5904ee))) (q (q (w 0x2d22737c14711f5 0x15cc71a4e9583d2 0x3ad60e88f2a9d5b 0x3a62747cb591d1d) (w 0x2c245a44e99867e 0xf74466898f0962 0x3b361bb8d229d87 0x3ba628f85311bf1)) (q (w 0x1e2c47d85d11e69 0x149c6818f429e53 0x18ee06c863a9e57 0xf7431d4f3583d2) (w 0x11c4257463b83d2 0x390e1a98e429e7b 0x3c6a7a1c0a10191 0x3d3456087df02ee))))) (q (q (q (q (w 0x3c6e410861505c6 0x2ffc675826319ad 0x1af43888767040a 0x73c031864d1d7a) (w 0x73c630464d87ba 0x193c3074cd782f6 0x3c54084464f8562 0x3c3e30a8f0e9e2b)) (q (w 0x36a626a8ebf1b51 0x20cc72b87671d29 0x3c3c3e94da99b52 0x368c4234ebf9d7e) (w 0x3afc7abc7d51e8b 0xba40374ebf89aa 0x188475f8eff1b52 0x3caa037ceff0a4e))) (q (q (w 0x33dc32b85d10c12 0x36a62938e310c43 0x195c39986091b35 0x366e15480c719ee) (w 0x3bfc15c8f3f05dd 0x20b41524e318712 0x3cac3b186090d32 0x73c2e485d10b4e)) (q (w 0x3afe3af89fa905b 0x2ff424d86df0782 0x33dc32983050c12 0x3bae2308eea9e57) (w 0x366a794c5271e52 0x103c1de4d9b8a4e 0x1dbc34c89369eb3 0x7842434f5b9d2a)))) (q (q (q (w 0x39c13f892d0c3a 0x12ba243c2e51d16 0xd0c5cf492d8bfe 0x36b42ab825e973f) (w 0x308c23186530ba2 0x97e40c86330c22 0x155e6918ead1da5 0x162a6fecf271bf9)) (q (w 0xe52745c4590a0e 0x3b4e1ac8ead84ca 0x1847994dfd9bfa 0x38e07183b89e67) (w 0x1f4474c817d0fd9 0xd747564f5d900e 0x201c7318e269d5b 0x98c2fc4e638672))) (q (q (w 0x9cc1104f5f88aa 0x1f2c0c087aa9ec3 0x2d161708b449ec7 0x195a3a2c7451ce5) (w 0x31cc4034e479c8e 0x2fc16e8e5a98e7 0x39ce0678f3c9cb7 0x215279ec5d719d5)) (q (w 0x12b45284f6580ae 0x2c9c2c44a519e6e 0x27c2593c905119a 0x300421987a30e76) (w 0xc5c13483969803 0x8fe11f82209ecf 0xf742388ce507e9 0x7942ee4ce5915e)))))) (q (q (q (q (q (w 0x1a2c2d785b50efa 0x272a253c47b094e 0xb7467949cb84e6 0x3dae0bb83ac9ed3) (w 0x3c927b6c45907f5 0x23d2792c68711ce 0x16f467548f581b6 0x1b241268a529edf)) (q (w 0x9367b78ceb1692 0x20c2529c51f1c4d 0xf7451a4f719d2a 0x3dd623d86a09ee7) (w 0x1f9a526c47f1499 0x105c5e4495f92be 0x1dfa7bbc5a507e6 0x186445f4f79818e))) (q (q (w 0x202c4178633027a 0x314602c8c50917f 0xf9606b83e50961 0x1b3a6dcc47b1b71) (w 0x2144354f7b8fc6 0x180c7ad4085908a 0x12c45f18f749efb 0x3af439c8767115e)) (q (w 0x16c7ba4f7f87ba 0x81445784b117c6 0x23344c78e1d0716 0x1d8c3ac8e490d7e) (w 0x3dd62a483dd039e 0x1d042ec8bcd1a8d 0x284c4f8892909ee 0x284e0c1854907ba)))) (q (q (q (w 0x18cc4cf8f5b1e91 0x21443280549a8f 0x15626c8d470ba6 0x218c7ad86031e99) (w 0x1154731405580aa 0x65c57e85810ca2 0x1d4c1be84f10a62 0x1db42a486030c0a)) (q (w 0x3d247b888451e9a 0x15441e88071066 0x1364773878b1a8e 0x3ac432e85d280ab) (w 0x3b9c42388511062 0x389a02ac05509b2 0x1e2c09e81351d46 0x21602a838909b2))) (q (q (w 0x1c2c34381831bf9 0x36043b7805b1006 0x37406d8e950eca 0x3d6c34988a90c12) (w 0x1f5c1ee81e91dc2 0x281a349c28101fa 0x351e0f48e950b56 0x2112349c6931146)) (q (w 0x1a4c41e83dd1346 0x216042805509b2 0x10c419384791799 0x3814349c1831426) (w 0x14d42988f510fde 0x3ad41e28f7f09e2 0x15247ba89fb0b4e 0x20c40e7813510b2))))) (q (q (q (q (w 0x1f5c31f808510a2 0x1364773878b01fa 0x3d6a02ac0550712 0x174c3ea40858c66) (w 0x154042863b0fbe 0x284e31d87d0810b 0x17b2042c055010a 0xb8c74b4bcd9d82)) (q (w 0x33fc5b788bf0bda 0x1844319865d172a 0x22fe0428135027a 0x33c2588ebd0e71) (w 0x14d4199837f138a 0x15243b288f903c2 0x21ac0e7861500c6 0x174c40788470faa))) (q (q (w 0x22fc042805507ba 0x3b0c2a6841a8ba7 0x1a9c13f82831186 0x3c545458c130d52) (w 0x3ba40bb87fb0862 0x79478d8ac10a6a 0xb8c30a80630eca 0x228c42887df039e)) (q (w 0x174c43a882110c6 0x106e45f808500aa 0x211422e854913ad 0x3acc2f687b31eba) (w 0x18c75c861506de 0x201c41983dd1062 0x21420d87d1107a 0xe2409a408580aa)))) (q (q (q (w 0x3b8464e4135810a 0x1ba220dc2b903d2 0x18ec3ef443181b2 0x15404281350836) (w 0x1a4a20dc0551426 0x14c43e58dc30626 0x3dfc27885350a3e 0x169c2d48eb5078a)) (q (w 0x1f9c0e785491eea 0x10622e9c63f0fae 0x3c0c32b45ed8c7e 0x5ac035814303e2) (w 0x9cc562809714d6 0x63c199837f0102 0x10642e941438a6a 0x2c6c25744198c7e))) (q (q (w 0x1aa435388c3119a 0x19342f586528ba7 0x9cc7908261012e 0x5dc0c287c10102) (w 0x394406185d3020e 0xccc1bf89c5019e 0x78430a81cf1042 0x335c3fd85350eca)) (q (w 0x106442887df00c6 0x106c02a8085026a 0xbf47518a52826b 0x2e3457442fd827a) (w 0x1d5c67583570f8a 0x1ac44c78e1d0d82 0x106608486a70d5a 0x33c3d981430fda))))))))) (q (q (q (q (q (q (q (q (w 0x231422a845908ba 0xbf4422854913ae 0x18c0c48835100e 0x20f41ee88310fa2) (w 0x154042841b026a 0x7ac0f28f2a80ab 0x395c3b38b49105a 0x3cfc3f084d500de)) (q (w 0x1be02a87d70a4e 0x1ce40848b5719c9 0x135472b86a90e22 0x1bc02a80630a4e) (w 0x119c6bb8ce480df 0x1ab471388cd0e2a 0x3c340848eeb0d4e 0x38c43c589bd00c6))) (q (q (w 0x135477f8da91066 0x1be02a852700de 0x1d2c2c284f11a3d 0xa3c30a8de11d86) (w 0x15244d189bd0fa6 0x1f3c3e581831046 0xa6c26f8d410fbe 0x2160378d3507ba)) (q (w 0x4d64668eb51e71 0x7840838bf51691 0x391459f82d1019e 0x50e1478343173e) (w 0x50c24c84950c9d 0xb7c300828f0c2a 0x2cf442c882f05fb 0x106e1ee8f3500c6)))) (q (q (q (w 0x3cd437784190fdd 0xf742a489d708b2 0x1d6a20cc0630312 0x185478f81430932) (w 0x33c20c82df0c02 0x62420d8549118a 0x1bc69a83dd0b42 0x5ec17e414380c6)) (q (w 0x50c41087fb10a2 0x3cd40318d350b42 0x1bc6a0808507ba 0x50e1ab8960810b) (w 0x135477f8d9b1e51 0x1eb2037c08500de 0x1992042c1830316 0x25ea17ec63106be))) (q (q (w 0x73c1e387710bfe 0x1d7c3cb8b688833 0x16fc2dd81cf1806 0x125655f82ce8837) (w 0x1a542e9c4191115 0x18c663c89448bd7 0x82441f464d969a 0x22a444a88530bd6)) (q (w 0x2400987208413 0x2a043b145eb801e 0x73c6d58c0304fe 0x193e16f883f0b42) (w 0x11f4327841b1149 0x20fc43284191116 0x22a410482df05c6 0x12f2104c853112a))))) (q (q (q (q (w 0x267a20dc47d0992 0x2a9c41f464f89a6 0x1ba66c784c08d27 0x208e26982e512c5) (w 0x106441f482d90a6 0x149c2c9888b0c02 0x133c2cb48bf90a6 0x22fe2308895117e)) (q (w 0x225445f84cf1609 0x23e61e38c1e917f 0x3e40c98aab0a7d 0x186c230859d0b2e) (w 0x22fc267840707fa 0x316a45fc853112a 0x1c8468183d10a32 0x2aac20d8d6d1812))) (q (q (w 0xf46267882508fa 0x23e63ca875d11f1 0x25162df85bb0c86 0x20fa4bdc1ab0b31) (w 0x268e1828a57062a 0x21944d188f91785 0x13c428787fd12f6 0x251645284cf128a)) (q (w 0xb7c17188f90d25 0x1c8407d825d132a 0x37342df85bb128a 0xf4444588a5099e) (w 0x225430d84cf1b9a 0x17aa1e8c8bf10a6 0x17aa2dfc51b0a56 0x358430484238846)))) (q (q (q (w 0x120c21145eb8982 0x18c3c844238c12 0x33c21184bd07ae 0x166422a81770bd6) (w 0xf442df84cf0b2e 0x1f84429861b117e 0x22542af8895105a 0x1f84070889c87a3)) (q (w 0x11f42658bc68847 0xb8c51645bf8c36 0x20fc2df85d28bd7 0x2dfc2e9883e8b7f) (w 0x2fe22e9c54101f2 0xf5c2e985bd158e 0x264460145bf8b7e 0x174e2de81cf0b5e))) (q (q (w 0x20b41e884230b7d 0x82642988950412 0x237a211c6150bd5 0x5f42f5c5090642) (w 0x20460f188108d27 0x1b1434c812d0539 0x7b4741412d8502 0xca413b41ed86c2)) (q (w 0x2b7457e8b510653 0x18d428d8c92905b 0x183a45fc51b0b2e 0x32a20e1c1c10386) (w 0x133c45f48f9867a 0x33b441d49458aaa 0x1ef24cac83912f7 0xb8c560405f80be)))))) (q (q (q (q (q (w 0x271678888189347 0x268e4e2819f1345 0x132470980c90f11 0x91c102478988fa) (w 0x27160e780631532 0x2af21d0c3a10cb5 0xf1c2d24a2d85c6 0x38841f085b494a7)) (q (w 0x3adc14f82a5003a 0x25c44ce898f1ade 0x5e408486a90d4e 0x2d643fc883b048a) (w 0x2074182833f0672 0x2b024cecced10e2 0x164e676881d0b26 0x164c75e8a551075))) (q (q (w 0x1f7403181090d52 0x268c67682e31e1e 0x26741b78e0c8b27 0x21ec03187bf02f2) (w 0x20743ee859305c6 0xae44d18ced07a2 0x196a2c9ca2d07a3 0x206243dc8c3194a)) (q (w 0x268e40e899d99da 0x36b2165c61b0595 0x164a516cc3119da 0x3c1f445939012) (w 0x119c7134a818882 0x2a9e2ad8d2e9517 0x2dda563c555117d 0x17443298b1b8c06)))) (q (q (q (w 0x42400d8492967b 0x1d3449887570d62 0x29362908a4c8037 0xee21f5c4b907d5) (w 0x171a25cc0fb01e6 0x171e0c482690632 0x2d365ed86f10d95 0x38a25a8c31f1df5)) (q (w 0x2d5e46e8a470de2 0x12f201bc0371be5 0x6da5acc6070c1a 0x2f3c25e4b77833a) (w 0x21325e3c4cf1787 0x300e4278bf599da 0x1f6c75785ed10bd 0x185415c8889094a))) (q (q (w 0x1a643e68a029813 0x2d240e7876f0d7e 0x22e413f81e11072 0x18541a98ab7059e) (w 0x3d1a3e6c0e705ca 0x78449d8b49060a 0x2adc167827f0c16 0x22e60e780e705ca)) (q (w 0xe4c1ca8ead060d 0x27ec2d38701078a 0x22442a48f751c3a 0xae40e788b90706) (w 0x2a4a183c63f01fa 0x2e7c2a484f11c3a 0x20e42a98b3f1122 0x206407387cd060e))))) (q (q (q (q (w 0x2b4a183c2e50c2a 0x29b45ec825d02be 0xb9414780ed05aa 0x37c4076875b0c2a) (w 0x3f430a8819110e 0x4643ad425d85ca 0x2e7c44741118222 0x1d2c2c28bc509e2)) (q (w 0xd4c4a88e1d0306 0x39c55b8ccb19e6 0xa3c14d8af510be 0x1ebc44488910a92) (w 0x1804575811104ba 0x44640c861505ca 0x9da12ec3470c61 0x337c1d68347852a))) (q (q (w 0x154e1b88adb16b6 0xc1a318c8191e81 0x223c404888902ee 0x7f43058a7c9173) (w 0x24ee182838d0caa 0xe4430e826517a1 0x1b641e285c91276 0x27ec2d387010d76)) (q (w 0x9744488f751c3a 0x1f3418381830fee 0x73c07382b91032 0x18546f8863110be) (w 0x2024444896501fa 0x223c088883905ca 0x1524660889084bb 0x217c45c825d0a82)))) (q (q (q (w 0x25944448df10c62 0xb9407e888f1012 0x1524667889084bb 0x1cec29d43078a82) (w 0x22ec36c87a30c3a 0xc5424388911c3a 0x4463e681111072 0x972183c2e5060d)) (q (w 0x3be2088c3070222 0x2d140cb836f1596 0xb9440c811110be 0x221a088c8091112) (w 0x33aa088c1111046 0x23344c784b316fa 0x9dc2c7425d87ba 0xb8c1b88cff1e1e))) (q (q (w 0x129a183c2950c16 0x1d7c25884391d6a 0x1b7c466898f04ba 0x217c18a861d0db2) (w 0x18c3b281eb060e 0x2064436827f0c16 0x197408887db0c2a 0x97612f888f07ba)) (q (w 0x1f1430e8eb51c41 0xc1e35d86d90eb2 0x10f42ff8e65094d 0x263c67884b1095e) (w 0x1d940f58307119a 0x21b418a8063039e 0x197408887db1116 0x121e12f888f07ba))))))) (q (q (q (q (q (q (w 0x6cc3b7805f15b1 0x7842a98b4902ee 0x217c1718b191caa 0x206414d825d090e) (w 0x97c08887db0c2a 0x12bc271824c80bf 0x230c466898f0d02 0x1e4435486a7086a)) (q (w 0x9761ee88c5020e 0xe0c2b28e3519bd 0x17c41c828f05be 0x18c3b2405f8c2a) (w 0x3c0c53681e11072 0x17c067838315ae 0x17e08887db0c2a 0x3c0c4c78f3d0ce1))) (q (q (w 0xc54067830704bf 0x624604888f04ba 0x7841c18f0f10be 0x180441c80630eca) (w 0x197402f888909ba 0x1f6c30a888b10da 0x4d202fc4a50222 0x275c22c83071c92)) (q (w 0x6242a483dd00c6 0xc542f6888e826b 0x33c5368839026a 0x222c4368063118a) (w 0x17c44883dd0a92 0x1d9408887db0312 0x23140678a6d1072 0xf7403185490312)))) (q (q (q (w 0x17c4488f0f10be 0x12942bb84dd0fb6 0x387462f41358222 0x62409a848786a6) (w 0x15240318f0f10be 0x2244252857709ba 0x4d608887db00be 0x245a253c36f1bc1)) (q (w 0x175c66c44b3830a 0x33ac1028bff0b4e 0x263c36087150ebe 0xc8415286d90dbe) (w 0x138e1ee8063039e 0x138c41c819f15e9 0x223c3ed88190fee 0x129409a888907a2))) (q (q (w 0x20641718e550222 0xfea1e8c1351112 0xf1434585d90e6e 0x27ec75a868519d6) (w 0x1aec46188cd131e 0x1a1477844e38d7a 0x1a64466861d0a77 0xf2c3b187591c42)) (q (w 0x73c1ee8ae70b4e 0x18c3b281e503d6 0xc1c75a853a8aa7 0x1db44c788c31402) (w 0x17e42eb8ceb0ece 0x1ef423685530b92 0x1f14102826304d6 0x1d940f581e509c6))))) (q (q (q (q (w 0x18c445886d039e 0x3bc45b8722860f 0xb4416a8e4501ea 0x29aa271c28f1032) (w 0x28ec0a58a4308da 0x9ac0e287bd13c2 0x18c40c8ab90402 0x7840c981110fb6)) (q (w 0x1afc30a82df09c6 0x138c0f08b490ede 0xe4a271c2df0c2a 0x3b0c3848ceb0cbe) (w 0x42435386af131e 0x32c3fb830502f6 0x20e414782df09c6 0x18c1e8885f060e))) (q (q (w 0x224408887db0c2a 0x17e09a888900be 0x25c446684c5095d 0x32e71986a90d4e) (w 0x389a09acbb71071 0x268a183c56d0ace 0x12fa1e8ceff157a 0x15c4304866f179e)) (q (w 0x184c25289071206 0x12be006800709a6 0x443bd82e51355 0x1dec076800d000e) (w 0x138e00680070022 0x1e1229dc2eb0c49 0x138c1ad8c7b1daa 0x4439284af105e)))) (q (q (q (w 0x3a52257c00d000e 0x3c7a271c39f0b56 0x1dec30a82e51cce 0x154e00680070022) (w 0xbac1598ced17b1 0x20740de800d0382 0x154391458f895e 0x1c0088ced07a2)) (q (w 0x351c2a94055801a 0x12bc40e8725105e 0x1c006858f0f0a 0x10e445745538022) (w 0x13e439c8767049a 0x11cc70b87f50a16 0x20ac6cc8819078e 0x343c2881300aa))) (q (q (w 0x184432e8011000e 0x10e640b8d3e80ab 0x36c02d83150259 0x20ac1ac83550ede) (w 0x138c74a8dd50eca 0x7a4676872300de 0x154172877b0502 0x207439288250aa6)) (q (w 0x342c78785095e 0x1f3c02ac011000e 0x12be23e81c2825b 0x12ba289c41d0a25) (w 0x1d1c2a844af8c66 0x28641ed83f28aa3 0x12be30b84ae8aa7 0x374a2c7c5d90aa1)))))) (q (q (q (q (q (w 0x5cc30b844d08a2 0x4b46a187ce88a3 0x1c00680110eaa 0x18c60c08c2c8bdb) (w 0x446d98d850029 0x26da3a3c00d000e 0x205e3a387cd9246 0x204c0f488e90401)) (q (w 0x24ac25682fd104a 0x23344c789050d82 0x20bc36c86df11ae 0xbf464f829e85fb) (w 0x205c4158d570c06 0x20bc24482810a92 0x340d18015133e 0x13409180070022))) (q (q (w 0x4b417684d9024e 0x235c1cf42fd8f9e 0x1d1c1d486d906a6 0x20841e8882b069e) (w 0x13640d1812305fa 0xa6c10e821105da 0x4b43e781970502 0xa0470841a38912)) (q (w 0x68e2f681a3019e 0x123217ec5011c2d 0x68c4ce434f966a 0x150437941a38bda) (w 0x177c1f484c687a3 0x185c33986750c12 0x17b622083e8895b 0xb841b78e67059d)))) (q (q (q (w 0x1c00881a30ef6 0x4b43e781bf001a 0x201c19c8c728347 0x31ec70b881c837f) (w 0x367440c868d0a1e 0x6fc0de81c11056 0x4b40d1880705ce 0x29842c041a38f9e)) (q (w 0x201c37a82b485c3 0x70c203863c8d1b 0x11f410e8613073a 0x201c17381be8de7) (w 0x1f3e2ae8aaa8e8f 0x87437985550c79 0x70e309847d0386 0x1662379c19f1601))) (q (q (w 0x3141a648138842 0x7041088c730566 0x846403821d037a 0xc1418a831b0d19) (w 0x7060de800d0382 0x6ee067855f0375 0x292a10ec5190b31 0x133c25e468d8c06)) (q (w 0x3a44c648178c26 0x132c24f44d189a2 0x20961748abc9047 0xea245cc55d102d) (w 0x95633a83ad04aa 0x1282474c5290935 0x241e27885090dea 0x21a491c4d5133d))))) (q (q (q (q (w 0x3592043c5630332 0xdd41a6492b8aaa 0x25e21bac2fb041e 0x11c58c493b8bf6) (w 0x25e614782db1696 0x1d524c6c93b0c85 0x1d524cec0ab0176 0x29124d1c06700ca)) (q (w 0x1ad4314877d03f2 0x192a0fcc2f50dee 0x216217ac70311ba 0x18544ad86f78c76) (w 0x352c5d3849e8efb 0xbfe46e82fe9357 0xbfa48bc18b122d 0x140445642ff92e2))) (q (q (w 0x211426f8890948b 0x29864c7824c9497 0x115c22c86a70a86 0xf743c88107118a) (w 0x5f4712886a94fb 0x32f424f4a938312 0x2aae26a86250c0a 0xa9c11c8a931146)) (q (w 0x220c53e4a93855a 0x21643ad80cf00c6 0x1df441783dd1e6a 0x2aac45186951136) (w 0x8e415382ad1526 0x189c50742a78fce 0x1bc2d088ad0c1e 0x2d541a9836f10d6)))) (q (q (q (w 0x31424b87491006 0xb7c52b82b112ce 0x1df479a8859051e 0x226c26a88a307ba) (w 0x162a156c7e70996 0x21aa3adc4590a0a 0x1bdc44d477d9e1e 0x226a37bc6950c02)) (q (w 0x29f64d5847d0c76 0x1bdc16f82ab10b2 0x1bde31d895a8557 0x1f9c15382ad0555) (w 0xa9e44888451496 0x77a155c4d514f9 0xa6c15582ad805a 0x292e14d82ac8557))) (q (q (w 0x318253ec03103bd 0x14a44018a9382f6 0x3c3c4358a7d0946 0x18c15588591496) (w 0x1f9c26a829b038a 0x29f60f48a8e8557 0x14d4456831505fd 0x1df42788a931006)) (q (w 0xbfe3f38063038a 0x21ac3bec1890211 0x18c17f86a91e1e 0xbfe15588a30fce) (w 0x26aa547c63b0fcd 0x2a3c44d847d055a 0xab614d82ff10b2 0x2ee217fc0311e31)))))))) (q (q (q (q (q (q (q (w 0x77a547c189062a 0xab614d82ad05fe 0x22204c4090965 0x2a44290853318d2) (w 0x9418a84090f92 0x76c0ef88ad0472 0x2a4c401867700de 0xaac14d81c510d6)) (q (w 0x1f9c03184cb1136 0x188c51144099496 0x2ee2417c233105e 0x20bc401817d0642) (w 0x71403781db115a 0x226c15588a30536 0x10243f380630996 0x9be137832a83b7))) (q (q (w 0xeba0edc1db0559 0x7641198239032e 0x366430289ab017a 0x76617684d90536) (w 0x136405e80311051 0x77a119c29b03be 0x2a9448b41df8536 0x200c3e4831308ba)) (q (w 0x8e60bb818d032a 0x8e409080cf1c21 0x13c417288590502 0x136424f847d1136) (w 0xc417f886b017a 0x136411981df004a 0xbfc0ef41d983b2 0x1184749423389b2)))) (q (q (q (w 0x149428c87730ac6 0x76445181990466 0x115c36d41d983b6 0x11f441141db8a8e) (w 0xc401688228467 0x764153402d88fa 0x149454040319122 0x7662cc859d0a32)) (q (w 0x160211cc44f0979 0x3162153c3f3182e 0xaf454c42ab80c6 0x148400442ad80c6) (w 0x14946b842bd8a66 0x102619082a487e7 0x9da0a9c18d02a5 0x5fc1cb444f910a))) (q (q (w 0x73c3b846db8636 0xbbc30d89408ee7 0x3582411c47d1b52 0x148424e482f8aaa) (w 0x27ec0f489969283 0xa0421c861c932f 0xb9426c81229497 0xd6c1408a109523)) (q (w 0x222464d88909533 0x228c77f88ac954b 0x2a9655284d9133e 0x9ac0bf81cf129d) (w 0x253e400835b0f62 0x1344ae81e90ec9 0x136c0cc81270246 0x394555c4891dfe))))) (q (q (q (q (w 0x1ca44348d431132 0x39677f80bd015a 0x3944a78cb70f8d 0x2f44ae80b90e52) (w 0x2a9477f84db015a 0x2262072c5770912 0xd6c77f869509c6 0x253e2bb8489154a)) (q (w 0x136c4a78ee710ad 0x137c421494f9dfe 0x38a4a7ceff129e 0x394555849f197e) (w 0x226442b8b5f0c0a 0x350c78781b10c4a 0x3bfc415894f10d2 0x2f1c33a40e389b6))) (q (q (w 0x18246c589010592 0x375c2ae84cf0c2a 0x14f2072c6151c2a 0x322a4a7c3fd080e) (w 0x1084713495d8a92 0x1622552c4e50886 0x254424e4aab9166 0x2ade24484f10a12)) (q (w 0x166423085191c4d 0x136c1f988f71d26 0x119c47b4acb8332 0x20ea56cc5990b3e) (w 0x2b2c41c8c191b2e 0x136c0cc8ad909e2 0x11b43d9806108aa 0x7a42db870095b7)))) (q (q (q (w 0x20ec1c785d707ba 0x18444818ef30cde 0x9ac41b8a97108a 0x2b6c7a489bd02fe) (w 0x13a4273851d0fda 0x39f471387b31086 0x119c552846108da 0x66456c84f101fa)) (q (w 0x27a46aa44e789b6 0x3d244de85b7906e 0x385c41d490381fa 0x13c42738b0113d3) (w 0x136c5658ad91072 0x33e45bc44e78332 0x2b6670b88389597 0x28ca0d7c1af1a1d))) (q (q (w 0xf5c35d84bf11ae 0x2b6e10382031467 0x2bae26c8f49133d 0xa246ef847b1a89) (w 0x19742f48908968b 0x18445b789a7150a 0x201c14c49099086 0xa6475189a68533)) (q (w 0x2c5a14cc9091086 0x15c46fb490980c6 0x2c5e07282ee950b 0x184426784e70c4a) (w 0x389a5b7c299132a 0x14dc2918307102a 0x19b63368a84860f 0xb0440ac5ff144d)))))) (q (q (q (q (q (w 0x1dbc3b386c51262 0x37dc2eb81e916f2 0xd4c41c88310cda 0x201c319824109e2) (w 0x19b614c8843132a 0x24243e889bd0c9d 0xf1c3f6866d0572 0x18cc4038241060e)) (q (w 0x210c14c89951072 0x26544248b6f107a 0x3b02120c8430532 0x9064218241100e) (w 0xc1e0818c570d4d 0xa644ca82411721 0x1d4c3b042419086 0x7a45da8aca8533))) (q (q (w 0x193e5bc876f0d8a 0x210c252806f1329 0x15040748b7e8cdb 0x2a162328e269093) (w 0x342250fc063143d 0x287e0be8a1f078e 0xc0644acb8fda 0x32d41f48c7716df)) (q (w 0x132c30984c31a6e 0x3e44184b7d88fa 0x263c1eb85b503d2 0x2df40678a950d4e) (w 0x1fb40be80fd0f16 0x20ec56588390996 0x340a5c8c8430cda 0x20ec23e84cb17aa)))) (q (q (q (w 0x3d0c6334b9f8cda 0x2e4425e8541173e 0x33c54a86b10eae 0x132c23e878b16fa) (w 0x3f40be8acb1072 0x19b441d86131086 0x3a43e84acb8fda 0x2df6336883b1596)) (q (w 0x26f418281e91db1 0x15a471386250256 0x2dfc69b89a70936 0x211423e884916fa) (w 0x355c41981830482 0x210c56587d109a6 0x1fb4336883b0c26 0x26f41ad8b989093))) (q (q (w 0x1d2c49889050c4a 0x90442285850e9a 0x134c6ab88330306 0x20ec3098acb0fa2) (w 0x212441c85030cda 0x7a41a749a78fda 0x20e42818625137a 0x130423887ed1092)) (q (w 0x3a425f83d70c26 0x1f4426989a70a82 0xd3e336883b1596 0x126c68187331e2d) (w 0x2126265847d0a6a 0x269e07480f905dd 0x288a42ec1a710b9 0x172432a863704ee))))) (q (q (q (q (w 0x2cbc38888c314a6 0x1d14311885d0f66 0xd3c09c88071066 0x132c41c83c71086) (w 0x2f22565c66d1076 0x2e2c52988d90e4e 0x230c4c787510f8a 0x1c3c38a86bf1262)) (q (w 0x8ba393c7190e22 0x1dd408486a91186 0x24cc5c5422f8dae 0x115c22c822f171e) (w 0x624117c727026a 0x1f441e380631596 0x20d426584d31072 0x2114336883b107e))) (q (q (w 0xf1c11747758482 0x18c41f88350912 0x3114356422f8312 0xf0425c81091636) (w 0x14d424d8d0306fa 0xbbc117883908fa 0x201c07e80630312 0x18941a78241108a)) (q (w 0x19b441d86130eea 0x1d62117c3891086 0x26044b085a505f2 0x74422c8bcb07c2) (w 0x315411283f907ea 0x8960f48c3f0e4e 0x1dac599822d03f1 0x1b9c37588c30e36)))) (q (q (q (w 0x7e614489c1129a 0x7e43458d3312f9 0xf5c1f888f308e2 0x7e61ad883f106a) (w 0x286c1c9822d1eed 0x1d9c3b6870b1186 0x14c0fc85b50ede 0x20d45c2822500b6)) (q (w 0x17642ed81e9107e 0x26020fcc35b0c9e 0x89656f849309fe 0x2704153857b14e1) (w 0x241438a874d07e2 0x1cc44988b350d8a 0x14c11287350e56 0x193c2ec81e900b6))) (q (q (w 0x14dc59e422d86b6 0x27d425f856f1c4e 0xa9c1eb8ad4854f 0xf1c0fc80e9045a) (w 0x26f46c181e91072 0x4e441f822f0fa2 0x18941208845069e 0x19b441d86130eea)) (q (w 0x35642da41f99086 0x1c444988224845b 0x18c62a81d1107e 0x7a411683db07c2) (w 0x8be4038e7a844b 0x17e430482391c4d 0xeac11786550cb2 0x11543d981a704f6))))))) (q (q (q (q (q (w 0xf5c1128135165e 0x20e40f483c7045a 0x21245a08eb90fa2 0x7e441987451e92) (w 0xd3c09c87750c4a 0x210c336883b0c26 0x39f46b88e2683f3 0x2a2a112cac7160a)) (q (w 0x12d42cb422f88c2 0x89411781770abe 0xf1c4ca84cf158e 0x1f4403188430912) (w 0x8960fc883d09ce 0xbbc07d80f30f09 0x20ec6d488231c26 0x20e403784d51dfe))) (q (q (w 0x7e441e84e7044a 0x157c2cc41f99086 0x8e62968e26844b 0x2c146f28daf0b31) (w 0xa9e2af81930483 0x32d217cc4e7162d 0x311c68180c91e86 0x13c4287883908fa)) (q (w 0xd3e3f684e703f2 0x9ac1178e0f0f65 0x1c2c07c8ab5105e 0x282454b879b1062) (w 0x1fb441b817b069e 0x20cc17c8845054e 0x184c27387d103f2 0xbe611786f2854f)))) (q (q (q (w 0x1f421a7c613105e 0x1eca1bec4e7020e 0xdf40bb8179036e 0x139c3e8834f019e) (w 0x8942aa8238869f 0x8960d58b050482 0x120c40b86d10b39 0x139c3e882f90aaa)) (q (w 0xd3c3568715033e 0x1f4403182250fda 0x22e2112c2a709ce 0x8e63048d8b179e) (w 0x9062678225133d 0xbe626782251579 0x20e41a7c50f1c2d 0x185472a8ac90fda))) (q (q (w 0x201c31d88311d72 0x20ec27387d103f2 0xf841fa437d85f2 0x12d65f3872a8757) (w 0x9ec2bdc19b0759 0x12dc41d465586e2 0x267c3058c5d1bc2 0x178468386710a82)) (q (w 0xe24403832b0676 0x1d2a19dc3710c22 0x160c41d82cf18ea 0x19cc2a0857102b6) (w 0x2d6c2848cdf0c16 0xeb41d3833b0fda 0x1ecc0c383710c22 0x20f40fc863f0caa))))) (q (w 0x9ec0f9433b8fa2 0x201c5a78a2283e7 0x284c75c44b78c22 0x20ec25b865985da) (w 0x96f 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,25994340335139282386731012),(2,118761551470739),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(12,1477219165248200709),(13,13023815693936053395461),(15,15975186632399147565061),(22,118211795525765),(23,7969880750134456926341),(24,139649050722388),(27,2150098843603384418181424921780228),(39,1261055726567235591),(42,12886237337),(47,116560514179156),(55,16980287575),(61,56825896815999337094086789),(66,702640713217089569),(67,1013423726082072711),(75,7674638256168252850309),(79,6896247072203837819586968520015876),(82,9408979023550479835298),(83,118209647976595),(101,3210026231940245561366),(102,954862087519248519),(112,99512312578073),(113,1013427026496004220),(114,140202833797303),(117,609131788111892360949530787975),(127,19647332235249081641074710),(136,116560514719828),(149,139101979844796),(150,12886237208),(154,12102018974435884040217),(157,196821104844870),(158,140204712829133),(161,21103644591356310488466182758950354988),(162,547235391754325861582085693575),(164,8154415732221512163463),(169,999920074092650643),(176,68007870329103000978653317),(178,8228238735114278961292),(179,7674705805214861066376),(209,1335320),(214,1441205211435089937),(215,1013430876934185105),(218,572025879535558743),(219,1013428677843878033),(220,9335065929974206136480),(221,13208882185453881835543),(223,1139516820946182196),(224,959356339216719933),(225,9372081020260037861539),(236,8302034751048126095520),(237,3579060206902641426454),(238,11544076420),(239,11074043957),(246,572024230267772975),(249,869295895434494097),(250,11678310534),(251,9076798001593969074199),(252,12080611380),(253,414377897109954568),(255,2150098843603716468584700197396484),(259,38486598352904),(260,7181353014),(261,7859209291242790887558),(262,38085074315869460290191404),(264,9298118385435709562932),(266,13826056335),(269,38387896215215458400788505),(270,8302034752697594978464),(271,4685765758937796444168),(272,102266259734690),(274,8302007728898726854708),(278,38487470686233),(279,1013429776953016372),(281,118211795779732),(283,626455997486003358520545919136),(284,77078282342441632982040791),(285,1585320401322909713),(287,851282595832676493),(288,1148541614467481652),(294,108203509840387686397476930),(297,860289795288826018),(298,631425288321948426100343586976),(301,9076874545743393079471),(302,311998672041809510431021252616),(303,1022615550547378408487319158871),(307,28412966742131483441569814),(310,1004420926618452022),(311,7121294490099111927953),(314,869296994543485073),(315,106115355779234),(325,123709488250903),(326,262462330902642123870004674578),(332,2924897),(337,128150748948012475185659933),(339,68010047315142219021058100),(341,162731412193305),(342,238711673119252502),(350,995412629462950021),(353,2576175538224854070442836162461740),(357,7969961829224420925593),(358,9408708773487171616928),(359,855785096552431766),(363,194067023839240),(368,3579091739247865626692),(377,1396149423549374502),(378,1445724207111176252),(379,9408839382824302059682),(380,123709488005172),(382,68725987008597),(383,990910679572848773),(384,1144052860663316671),(385,9408654724793481052317),(387,495426197728206870),(392,11807303351597028188192),(402,1477234009393643528),(403,29319919527907518755242016),(404,869298644079485090),(405,869298643609600157),(408,139100771778741),(409,1139531663682060445),(413,42373686103295883927161948961669513268),(417,139102986346669),(419,869295345410384034),(420,28412966764657727915630614),(421,1135012671898681500),(423,68725315903517),(424,38388006882169101775986713),(434,208915598762076),(435,869299743725289634),(437,9297978721614351212598),(441,106115691282594),(442,9408974489714014150812),(445,1148522920622260386),(446,123708011610164),(451,628940642424331268322118254734),(460,869299743725363377),(462,122060220833998),(463,170428463505461),(464,9335115471768325136545),(466,650484415393786096138983359742919062796929667785531121689795741712422),(469,180324470423559),(472,80273342496835),(475,1540300898059345987),(476,887298196832829572),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(486,229253879316557),(487,23891451909),(488,9076770979996205047879),(489,13691822212),(490,14228693124),(495,423386195876323335),(498,1540282755445891079),(500,13826056326),(501,119310367514758),(503,196832446046261),(505,1013428677710028960),(509,15053020595190753755202),(511,923326993851793540),(513,25703596119),(514,932334193106534532),(516,1387177408263913501),(517,986377388634980484),(518,59378997182532),(519,119860593524899),(524,696373),(525,9076811516241478590662),(527,14027366532),(529,106115154460822),(533,9408978994412616089624),(536,38386973832963681350492185),(540,20737089589),(541,115465033918169381509677135),(547,8302007724501015724182),(551,7121289990349050486946),(552,77077212323189069018562710),(559,262472305868950137102397882384),(561,9335065932723455115348),(579,57730893782979461194653704),(583,47834460266518),(586,7600954879160136163478),(595,74356059178275094827614295),(598,9408839394919399473286),(599,1148557007630540963),(601,1441187618913198097),(602,1535797300109885502),(603,9408803354027081572404),(604,7932987261437885997188),(607,999917878962077846),(610,1387154319325175837),(616,123709488152729),(623,14295670937),(625,47832917008437),(627,123707138973748),(630,1013430327178428571),(649,2211045119104011747347490360803356),(650,2515281263158786803703400460992540),(651,20605184100368234344513846969725632540),(669,135254427213977),(680,262472306053458114634320543810),(681,196834593726532),(683,140201625485474),(701,869299194036617361),(711,2576140874392559920803602277957698),(713,139103321989303),(714,170977749540889),(717,123709823770784),(720,227),(725,2941239),(729,139101979713693),(731,445705566935737865860366737463),(732,999917878962077849),(735,968374537279234155),(736,103367843486942513972305945),(737,1387177408666705956),(738,3394592769463409877042),(739,37782510824066178569412616),(743,1396149973305188390),(745,7181221941),(750,1648386740299874350),(754,1148555360443424943),(755,139654017433774),(757,37783433305411991298637853),(758,14027382918),(762,32038895664264827327799312),(763,1720444884831969359),(768,14497013941),(782,169328817643570),(784,9335065932173967794364),(792,1585320401456832529),(797,5838921753),(798,1144052860663316666),(804,1715907196182986784),(806,9408978989464948220066),(807,69826370846775),(810,1148524020201087121),(812,869296444988383284),(819,270245117116547097),(826,140203706269886),(827,1351821),(828,1013431976446263453),(829,1540278906014343187),(830,229254349103186),(831,1769950938648330244),(832,23891779661),(833,3449113),(834,188022327025683),(835,1823994134176776196),(836,3318039),(837,1842008532686258180),(838,9113691492490772365469),(839,1878069770264739893),(840,563000536660934709),(841,37783433305411991298613273),(842,14430150840),(843,1769972931565568044),(844,3547445),(845,1139546508028739765),(846,3350797),(847,3481873),(848,1992356458997280194564),(849,22885023799),(850,7121298999746992775313),(853,2629913),(855,3514649),(856,3547417),(857,64382089111547529435299997),(858,1842030525603495980),(859,3514653),(860,3579082725450534092808),(863,3547433),(864,3481897),(865,1013428677844189207),(866,3547447),(867,864795044384989340),(868,14499618272979467206722),(869,1783483730447679532),(870,1711436586065338413),(871,1819512527466643500),(873,32038895664264827462058000),(874,108312969494662),(875,14942340130748496445506),(877,11806479192864883712017),(878,1787965337157812228),(881,29058588725),(882,519972560624343499849060016147181626384428),(884,609133602681357525397930434710),(887,1491011),(888,1711436584052072507),(889,1013428677844271297),(890,959366236432547868),(891,135798142197785),(893,115464222261428487545389103),(895,229253879136309),(901,3547457),(902,186925366075477),(905,3449161),(906,3481929),(907,30240126844936),(909,229256362344498),(910,139102985756733),(911,14610298737421724516418),(912,80273342496875),(913,954843394345042004),(914,864771401797632064),(916,1134987379439861884),(918,5839167543),(919,228700566265864),(921,15906414724),(923,188025011920983),(925,3449175),(927,140204511707326),(929,119687567288493311217205314),(931,1139516819536814132),(932,1143994578694602878),(937,3514721),(938,963850593599782998),(941,1585335794821341216),(942,3449189),(943,3481957),(946,47832312889352),(948,3449191),(949,3481959),(952,37386952523812),(953,4563836978),(955,196816272760879),(957,819735405523927094),(958,1261061226339966984),(959,684627416702812184),(960,227057339088946),(961,1008886589873487968),(962,810728206269186100),(963,657604719426961424),(964,626465669888815059372287918226),(965,139102919524565),(966,29140413841433),(968,2951794321361308139528),(969,262463238002862224959869075460),(974,3137845),(975,47834460356630),(983,123707340529817),(984,1134992872366907445),(989,762603103169254499858438782982),(994,162732083355656),(998,11400659863431165681693),(999,9408947486809692741782),(1003,548888),(1004,828761849185075337),(1009,122414069709917650558271494),(1012,959382182505652377),(1018,27984953397),(1023,180325276221465),(1026,1013431976445812881),(1028,15100993689),(1030,1130524467044843668),(1032,262463237744594294381683556356),(1033,8302034751047857709216),(1034,186923151433779),(1035,1013431976379171014),(1037,19931783221),(1039,19932045350),(1042,123709488111797),(1043,56826646987983072070380302455355416580),(1044,7969952814327645020308),(1046,8301904129064598519968),(1047,9076811514592278274198),(1051,810733703222796349),(1056,14647106653327127003140),(1060,1139528917520490653),(1061,1013431976714764495),(1066,15089828501747556081668),(1070,869298094524833937),(1075,96718677692073663508422681),(1079,486421748662026276),(1081,19647258416744840498020384),(1083,58337607600940520094040209),(1084,12987070831177568067609),(1085,1878140147599900740),(1086,7047444454062500708488),(1088,846777897163571333),(1090,103366643876021),(1094,180326417145926),(1099,12986944723789992796192),(1103,14905541226988472623148),(1107,479138676634403133196872564140243677446176),(1109,27716673591),(1111,188022797295698),(1112,1540284404713799759),(1113,194065949990934),(1114,1771058585455820980232),(1115,828761848849604741),(1116,1148541614467727558),(1117,1720444885033271358),(1118,1540282755446382614),(1119,1139534415682822360),(1120,9076770979996205637767),(1121,3416421),(1122,28412966809682178847457288),(1123,169328817659957),(1124,18790686742),(1125,9408812373322977894598),(1126,3383639),(1127,2810185),(1128,23018913830),(1129,51682885287958),(1130,51682885427222),(1131,3383607),(1132,1612482187155333152),(1133,2287643992258695602198),(1134,3416445),(1135,37783433305411993916112928),(1136,37783433354953239219109968),(1137,4612235510914549915680),(1138,2398346971950310694934),(1139,1396151622304153647),(1140,8302007727800893079709),(1141,140203706269907),(1142,9334921797192333410464),(1143,2810137),(1144,423386195876323347),(1146,14647106643980540108804),(1147,1013432525396541492),(1148,139102986444973),(1149,9335115471769868869780),(1150,140204713017564),(1151,186923151450197),(1152,9408852906269715611798),(1153,3752691482243454006012176570744884),(1154,3383679),(1155,527425932573040667241065750621),(1156,436895897662758937),(1157,1134995625105686592),(1158,7969862735735947444360),(1159,9408979010358152175778),(1160,140204712845375),(1161,122113314269300151913250848),(1162,15237582613718174720022),(1163,1441205211435073553),(1164,27716861990),(1165,29319919527919614859411478),(1166,38388006954232195318456352),(1167,1724931989905735712),(1168,51682885673042),(1169,140202833780920),(1170,65288635762665729982890036),(1171,76171551115762211568468092),(1172,60479448473682),(1173,74357239927539943622721671),(1174,188022327238678),(1175,1148519072331612310),(1176,3416405),(1178,29319919527919614859722784),(1179,1387247790228693045),(1180,1004420928095387712),(1181,67627213619285),(1182,869296445055221784),(1183,3449173),(1184,8080646798916378140820),(1185,196264973246472),(1186,139103322202327),(1187,14093884496543291547703),(1188,3137857),(1189,25569378374),(1190,38385793119740276106379296),(1191,1135030266232430748),(1192,689132662241525788),(1193,9335164991572211376281),(1194,8191061518541202309262),(1195,162730942447633),(1196,1711498158918287452),(1197,16576921686),(1198,38388006895682650913603616),(1199,9371617095063800545304),(1200,262470492037476332793191841836),(1201,14497276088),(1202,14497022135),(1203,959370087072440467),(1204,139102919237789),(1205,7969700589106730533000),(1206,1139529467276009619),(1207,105015844151461),(1208,3416373),(1209,139102986543292),(1210,139101979771037),(1211,9076798003793396162695),(1212,1148524020133961863),(1213,117659824463924),(1214,3579082728199984545824),(1215,1139511323186667673),(1216,32039670540121858879045636),(1217,1531274456545656883),(1218,3514709),(1219,9297843613625530097688),(1220,7895931627206777421888),(1221,1013430876934627488),(1222,1711436585126035541),(1223,3383655),(1224,2941285),(1225,1720444883154198590),(1227,38487470825525),(1228,9335065933273479381197),(1229,9408663735840623763606),(1230,7896021699202881994838),(1231,17114529976),(1232,1148541614534819993),(1233,7895895594564756512854),(1234,1139548159779184797),(1235,968379485417537687),(1236,7932928714643804045462),(1237,972894631594598548),(1238,1265541735216627734),(1239,209460992057394),(1240,3121509),(1241,1391681012522254396),(1242,4612235508163488948260),(1243,14020097521897922011165),(1244,314474552304843223513463930918),(1245,954864831465685016),(1246,101708449873944),(1247,954864831465701400),(1248,11437553318590417354790),(1249,38388006873149807692054560),(1250,162731278065689),(1251,163281503690788),(1252,7748456756011550802067),(1253,5152286701149666038394332898271368),(1254,37783433282875301464260644),(1255,314466088827936701284025155613),(1256,1724930340168548422),(1257,3579091739247529984008),(1258,2398355985746635202568),(1259,3579091732649788833800),(1260,1148557009711120606),(1261,38387896201690914952200230),(1262,10201726985),(1263,3394583752916427022358),(1264,100617461989524),(1265,1139514621721690274),(1266,3449129),(1267,886442146226130697285922897990),(1268,963869282478497844),(1269,37783433305410893599178784),(1270,1387141674270367780),(1271,3579082725450399875080),(1272,12618144956902162448454),(1273,187472101801992),(1274,139102919516317),(1275,11806488200064608370720),(1276,1396149973036736550),(1277,23891312693),(1278,38387896215219308503482400),(1279,3121495),(1280,3514711),(1281,162731278073894),(1282,9334881264245931221125),(1283,11437553318590417379366),(1284,1711437685778513980),(1285,7121271975399509983389),(1286,29319919527907518889558048),(1287,4612235510912603635741),(1288,2398355985748044693536),(1290,1652879341253935148),(1291,37783433354935644885319712),(1292,24025636943),(1293,3514697),(1294,360326456318148616),(1295,53332018438169),(1296,1108005919353659542),(1297,869295894964748445),(1298,1261090910939324424),(1299,186923151433810),(1300,4612235508165301149756),(1301,4685896368825018236975),(1302,981902380739707084),(1303,549700692145365843807141281937),(1304,1261061223655587857),(1305,735403486688466248008510922790),(1306,180324605132825),(1307,563000536660975669),(1308,15385147574503101579341),(1309,846777897297813668),(1310,810727104274112564),(1311,4612235508165166907452),(1312,869298644079460514),(1313,851279847053607069),(1314,9372080965826292457557),(1315,15385147558010427047996),(1316,3579082725450534387744),(1317,4026982453),(1318,140202431127709),(1319,2531609),(1320,123625283051928447866822660),(1321,23891640405),(1322,1139531664957309109),(1323,103366375415941),(1324,828761849185280148),(1325,7674624745369370738828),(1326,180871810457608),(1327,5839167513),(1328,124826239860088837549686850),(1329,66497856775238581711151237),(1330,229254349103172),(1331,103366375415972),(1332,3579082725447983898632),(1333,936844940499099788),(1334,104465887043734),(1335,864776896871931929),(1336,1720444882952634419),(1337,62871706577752443885592712),(1338,18740379517029239962648584),(1339,2793753),(1340,233650919079961),(1341,12544222866021097775172),(1342,170427993726998),(1343,14093884496544365289527),(1344,119860794851527),(1345,1261038134381191175),(1346,8043721780621751754804),(1347,7010605009111415439502),(1348,963872030854742070),(1350,153933775577093),(1351,37782510824070576615923720),(1352,7859137222103276896404),(1353,2398315440155648008200),(1354,153933775577110),(1355,38388006873149807557795872),(1356,4685765761687045447712),(1357,62870636653085369849487502),(1358,1927609366165815349),(1359,162731277991961),(1360,55617229331862682975256628),(1361,3579091732647238639624),(1362,1004424226965717044),(1363,8302007728900203085969),(1364,169329153187869),(1365,3579091732647238639638),(1366,7084252354570109820981),(1367,623979815286658158755778363540),(1368,1715922041267961924),(1369,972895731307806868),(1371,534854480019500388186961190964),(1372,162730942447641),(1373,869295895300292753),(1374,15101255864),(1375,13826056359),(1376,9334921797192467628192),(1377,869299194036486289),(1378,936844940499099784),(1379,1139534415481471191),(1380,135255031455928),(1382,1607853794636169276),(1383,9076811514592278274246),(1384,423388948346871890),(1385,7969822193993922060423),(1387,1148555360443572414),(1388,954862083223773236),(1389,549710667369347237142440755208),(1390,869295895300382880),(1391,22817710162),(1392,3394583752916427022344),(1393,22817726549),(1394,9076694401758298259591),(1395,59378326077448),(1396,38387490355314592152240172),(1397,1148535013236015156),(1398,7785354762053053759622),(1399,628940642682630724100044357767),(1400,65288783476258500376731781),(1401,58337460022480482499559581),(1402,869295345544478880),(1403,391858252255903766),(1404,1148538315999994054),(1405,6494006103054195196039),(1406,869298094524874912),(1407,1013431976446255264),(1408,1013428677844271264),(1409,563017029804990493),(1410,1013428677844263072),(1411,8302007725051778171037),(1412,9076626847213795205143),(1413,51682885648422),(1414,9334881263145278742681),(1415,74356059178275094828277920),(1416,12987070831177568526368),(1417,869298094524874897),(1418,8781474434586324025489),(1420,9408708773487305965734),(1422,846777897163235461),(1423,8117414171977224265876),(1424,9408947485158948487325),(1425,9076766473643772076103),(1426,7969952822025031950489),(1427,1022644862607760090003017424928),(1428,968391031027835033),(1429,1139534415213011092),(1430,9408852906269715513494),(1431,180326417072145),(1432,9076667380160534036646),(1433,23891451940),(1434,22884696102),(1435,9298023808193663434908),(1436,1148555360443285615),(1437,1148555360442638399),(1439,9076626847213997645974),(1440,139101979811997),(1441,8191183131675536392342),(1442,549486986986307603),(1443,8301827554674377588872),(1444,24025686054),(1445,1148524020133961878),(1446,8032775134194596109512938606673952),(1447,1148553157863153826),(1448,1387177408264028205),(1449,954848893111279751),(1450,104465887043719),(1451,4649875532691232542930499839874992763935662126),(1452,999917878962077875),(1454,7969952822021810364549),(1455,74659139314011080502747269),(1456,869295895434543127),(1457,1720444885033402430),(1458,9297978754048064987190),(1459,9408947485158747242658),(1460,14020088513050138124341),(1461,869295893890129973),(1462,32038969451238373051219972),(1463,6641530511650192507015),(1464,1139531664621764789),(1465,14647012062339038109700),(1466,169328817643565),(1467,123709555400849),(1468,24025874487),(1469,187471430713369),(1471,122060220833942),(1472,1261038134381191187),(1473,38388006895683750760792096),(1474,4685909893919564873760),(1475,1396149973036507155),(1476,118210453495989),(1477,1531277205727518788),(1478,12987079838376621506589),(1481,1402114696782375206920),(1482,106115690905654),(1483,869298094457921700),(1485,153935990169617),(1486,495430047562612774),(1488,38387896201692564689485856),(1489,11879620740),(1490,88514981232656),(1492,194069977014354),(1493,24025546807),(1494,8117540287063797440669),(1495,9335025395928627847325),(1496,8117540287063797440645),(1497,981897982156210240),(1499,180325611864089),(1500,2213847999418753818632),(1501,1589840494832894014),(1502,1148524020469465248),(1503,3579091739247865643040),(1504,12987070831176964505632),(1505,74357756449884806372278406),(1506,12987070831177568362525),(1508,37480722203628425615786028),(1510,9408979023550479794338),(1511,16040648838),(1513,959372835784401053),(1515,11437229051170506792998),(1517,114859759342597481028755488),(1518,229256563695693),(1519,140200686092433),(1520,1004420927289540672),(1521,24025161735),(1522,18790744089),(1524,1139516820879220884),(1525,38387453493361538668937248),(1526,869294795519344656),(1527,1396220891536703526),(1528,140200484135007),(1529,8032705751221024315005588545470493),(1530,116560447070262),(1531,9335043396581295685780),(1532,210015244607582),(1533,519972560299795235629690440237428496515116),(1534,762603103169277021705336111110),(1535,180325276237849),(1536,7139722654131183034273999306219552),(1537,117661972742198),(1538,11806488233050628382752),(1539,195721458753581),(1541,162730942341125),(1542,3209972179399069605907),(1543,154484605239304),(1544,216192575000985608),(1545,216192575470772232),(1546,1860091657988292702),(1548,14429913241),(1549,14020088513049064415269),(1550,1720444885033402462),(1552,623989487689483388551901184148),(1553,1148557009711014095),(1554,140204712566957),(1555,140204712763580),(1556,932341890627543180),(1557,9335065917328211706009),(1559,1819512527936503857),(1560,981902380337037398),(1561,3579091732649654616072),(1562,292766964349378585),(1563,15975452393708987047968),(1564,1585320401456799761),(1565,436900847075721241),(1566,436899746758787097),(1567,2398355979149968146440),(1568,1148524020469530800),(1569,5608377720134768689176),(1571,120960709206164),(1572,38387453479834795660148768),(1573,572024226576769071),(1574,1130504673687797908),(1575,2951785314162053398536),(1576,180324604780549),(1577,140204511772847),(1578,37387086626824),(1583,226501543010312),(1585,24025620535),(1586,1148536116775346326),(1587,972894631594459268),(1588,76170591772475986719899784),(1589,1148557007630278818),(1590,1333125416105574408),(1591,27984953380),(1592,855785096551391255),(1595,8043753310768959438996),(1597,14429888665),(1598,1139529467276435661),(1599,869298094525046944),(1600,139104999669933),(1601,9335178503470605254818),(1602,122408425186410819356295234),(1603,9335065929974743072916),(1604,4612235508164025917485),(1606,1148553159809269922),(1607,77078097798419908260020381),(1608,119688342092277903713206338),(1610,65288783476258500376731796),(1611,9408965512753543962758),(1612,13826056329),(1613,140202833543321),(1616,3579091736498750619656),(1617,68010047175511386971357332),(1618,23892697156),(1619,38388006895683748747452445),(1621,65288783476248604302254213),(1622,65289927250955564112724121),(1623,1720444882952626235),(1624,74356907868128918732193926),(1625,9076770979996205498502),(1627,972878684850626695),(1628,123709488251030),(1629,66796730625444760787353622),(1631,7969822190145161560199),(1633,7969961814928219381908),(1634,959367338091815044),(1635,828761849185075332),(1636,62870636653085369849487496),(1637,100617260753049),(1638,22884679716),(1640,6457112614906776092808),(1641,9076770979996407218326),(1642,27716673574),(1643,292763114783580168),(1645,22817767509),(1646,188022797295638),(1647,9076653869361651925166),(1648,37480722203628425615786021),(1649,495447641896304662),(1650,846850126905948794679338917896),(1651,1139548158973976733),(1652,77077212183564285625335970),(1653,24025874519),(1654,712789),(1655,950360688592978068),(1657,9076626847213997441172),(1658,226504764604424),(1659,1139540463198052540),(1661,7969961830873688367239),(1662,1013428125940752519),(1663,140204511576254),(1664,12617964804669589348377),(1665,990910679573217413),(1666,65289853418943272866545817),(1669,7674764377299790995598),(1670,7563957791726800871560),(1671,1013430876934242449),(1672,1112508417590075540),(1673,140202632265903),(1674,140202162692249),(1675,140202833731774),(1676,11806353092076257116189),(1677,990910129816969369),(1678,1139540462862344349),(1680,140203706294335),(1681,17114456254),(1682,4381493223491685054086858595696774),(1683,23891304501),(1684,140204713099439),(1685,15053034108739421585474),(1686,119688268305299409180672066),(1688,196266852524068),(1690,139102516584605),(1691,9076770979996205965462),(1692,968379483134885942),(1693,846776247694598292),(1694,549484238542905394),(1697,14429986969),(1699,572004985794388021),(1700,153937466810393),(1701,972894631594926228),(1702,51683221233749),(1703,140202632405182),(1704,24026931270),(1705,1441187619047473169),(1706,14093884498192558989367),(1708,197367035363353),(1709,74357129233564152391909510),(1710,9076622340864584368191),(1711,1107989974287311011),(1712,9076798003793396162710),(1713,9408852906269715611783),(1715,169328347856901),(1716,7932955736241568268438),(1717,999917878962151559),(1718,122060220833927),(1721,8302034753247350333593),(1722,1148541614803320989),(1724,139104127328388),(1725,13245334237813953413158),(1726,115457101809195093984813111),(1727,74357129229057803783684231),(1729,1139528917520195737),(1731,139102986592444),(1732,139101979516989),(1733,1130525566757953671),(1734,1148519072330473495),(1736,990910679572709523),(1737,9408852908469007302810),(1738,140201759989950),(1739,414379000178802696),(1740,135254225911961),(1742,7859141737249454194841),(1743,8302007711856162185364),(1744,9408654726442077364369),(1745,14295687321),(1746,11806208975238779371537),(1747,1148518522240155798),(1748,76472860098353095052304564),(1750,981901280825409620),(1752,162730137034759),(1754,314474552489310664250559447078),(1755,8264952062779633344564),(1756,1540282755445891091),(1757,2576128490155799620174094440783916),(1758,855785096552431751),(1759,959367338091905181),(1760,15385147560759206117436),(1761,981897982155882520),(1762,15237433991081979469849),(1763,999917878961578119),(1764,1112506219103461523),(1765,119311306506264),(1767,170427993702422),(1768,8302007711854148878472),(1770,391843407506751510),(1771,140202833797304),(1772,37783433305411992103944221),(1773,1148538315932745878),(1774,14905446628856175190060),(1775,1396163716931960851),(1776,74355948497810652570304599),(1777,7010555477762455486575),(1778,1013431975707672733),(1779,1139534415213011140),(1780,139102718009525),(1781,2576128491667288936085707345477676),(1782,169328817692725),(1783,1396185707164639279),(1784,119302783664152),(1786,1134986279256858705),(1788,1008926177124515936),(1789,32039855016569794759639046),(1790,122113314174702019078783005),(1791,20669964338),(1792,139104060407987),(1793,9076622342514455814294),(1794,981897982156128310),(1795,3691421744),(1796,1135026966690889852),(1797,162731278073864),(1800,47832447205398),(1801,1139534415213011077),(1803,6174728277),(1804,572025878663061589),(1805,15089914069593136472110),(1806,1860056471401324606),(1807,1445725305683238974),(1808,32038969428724223540781060),(1809,563003285440045109),(1811,981897982156111924),(1813,14610393324560650289196),(1814,23891451957),(1815,140204511600823),(1818,17114579119),(1819,1148519072331612183),(1820,140200551743650),(1821,14905446628856040955950),(1822,5756032705080064180249),(1823,229260187877458),(1824,475426708082689692630238068884),(1825,140202631618623),(1826,105015642783906),(1827,9335043411976606220476),(1829,6678405983748827086872),(1830,869294794445946934),(1831,67706967156864590407270454),(1832,1008906931979452512),(1833,1013415480079679516),(1836,100616253898804),(1837,9076757451603191283865),(1838,6752210975541687255068),(1839,3691421718),(1840,21103644603738430964414112925221240876),(1844,55617266207344130883035289),(1845,5839167524),(1846,47834259185671),(1847,626468994619299969282652512413),(1848,140204511576257),(1849,188030649557079),(1850,1148557008100360354),(1851,360326455244300296),(1852,1139534415682797725),(1855,5839167510),(1856,572017631654699030),(1857,572024230267830310),(1858,609126650177158998776142250116),(1859,1612340899239739415),(1860,2213857015963857395734),(1861,1585320400316006429),(1862,2150098845719631841347876782391300),(1863,1139531664957227170),(1864,170980232831058),(1865,1013431975908999321),(1866,24025686071),(1868,1139527816666431645),(1869,6493961058811382956168),(1870,7248207925),(1871,450613),(1872,5839167541),(1873,17114833103),(1874,9334921797192333410457),(1875,14831771733),(1876,76472860102845698959384738),(1877,139101106339892),(1878,1441221704109383712),(1882,2916357),(1884,106115287662644),(1885,238048294379556),(1886,229265154736181),(1887,28521824309),(1888,1148557006153965730),(1889,124830667502057676084068439),(1890,1139516821416157346),(1891,20871307317),(1892,58337386136381010359820311),(1893,1107991623554752675),(1894,17114456257),(1895,47834460512281),(1896,1139548159376588957),(1897,1441187618577834016),(1898,4161200181),(1899,69823350890549),(1900,38386863053417298511839264),(1901,8264843959344669401113),(1902,3456759799952514318992593649296348929809596420),(1903,7748194942240622480035473927970860),(1904,572010484829003831),(1905,67102135271651103980306574),(1906,135254427230361),(1907,14497013913),(1909,123709823844559),(1910,972878135564640392),(1911,292760366474272785),(1914,1013430876397346969),(1915,144294180267732053952854139556379268005892),(1918,162730942447623),(1919,139103322153144),(1920,1139534413132374173),(1921,1130507972356915350),(1922,9334921796641302511769),(1923,702645111263600673),(1924,65287897906426778783719557),(1925,123709823844497),(1927,14497095863),(1929,9335043322354260451336),(1934,1139532212699037724),(1935,1107986675685154966),(1937,123314344702294604793872450),(1938,422001312409900259675027994226010085179396),(1939,14905446628856040898589),(1942,23891189765),(1943,64381941429492603098791988),(1944,1139516821281841314),(1945,162732083281937),(1947,188022797295683),(1949,7674566190327542120583),(1951,139103322153113),(1953,6641530511650326749316),(1954,959372284014362678),(1957,950363987329343654),(1959,1139541561568633005),(1960,7084369465202650300469),(1961,47832447229977),(1962,15905251381),(1963,959372278041591832),(1964,65894242622850078675615876),(1967,130857722060849),(1968,837766849014022289),(1969,5756068777312087449624),(1970,15089828501747556081673),(1971,1441187617906622493),(1972,9076622342512979394708),(1973,869299194036617249),(1974,123314344747334449559617602),(1975,24025849943),(1977,180325745983513),(1980,64381978300462753186365464),(1981,46525129951315658936051424686912978950),(1982,1139546501249687605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756142 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2de2336c5711641 0x1b464c783771672 0x201c336c6110cd9 0x30643e844b7896e) (w 0x12dc3f683c71212 0x90441e86951072 0x3540f389ac8e4f 0x1d162ff81e79506)) (q (w 0x28523bac0cf1249 0x189c14385dd1606 0x263c36882c518c6 0x1a9c183824f11ae) (w 0x1dd40318a9514ea 0x129432e883f0912 0x1fb40be81f90a12 0x20f417687d1096e))) (q (q (w 0x3ae40f486110482 0x287c41c43078e4e 0x12dc3f683070da3 0x20f439382ed0fa2) (w 0x132c36843078482 0x1c9c17687d1060e 0x12dc3f68241107a 0x1fb41a781f88483)) (q (w 0x90441d8839096e 0xcec32a8a3c860f 0x188c5a7863b1062 0x1354575883d0fa2) (w 0x18441c48807060e 0x267a183c2411076 0x90441d83070cb2 0x3c404b87848483)))) (q (q (q (w 0x130c25e80f702d2 0x41415d866482d3 0x1cac35889050f02 0x11f441c84910e6a) (w 0xf5c0cd816908e2 0x3ae431481e9045a 0x20ec3098241108a 0x1f4403181f90cb2)) (q (w 0x306c155416985da 0x1dbc3b386bf11ba 0x7a40b483ed0b6a 0x115422e87b304f6) (w 0x3ae417687d10c52 0x5a60fc8241108a 0x41410082bf0cc9 0x168c35886bf120a))) (q (q (w 0x274c47087570e96 0x18a403181690b02 0x211475c82ed0fa2 0x26020b4c1f90482) (w 0xf5c11642bb98c6 0x11f40f480f70986 0x340c05887850782 0x1fb423e8c470936)) (q (w 0x13c428085091072 0x28d215fc61303f2 0x1b92183c3d7078e 0x191c2e685cb05e6) (w 0x1b1446e87a50c86 0x18a43b787670ed6 0x20e474882c68677 0x12fc238847d019e))))) (q (q (q (q (w 0x16d432f83d7097a 0x20fc41a833b16f2 0x152c0f4861303f2 0xafc0b485410a8a) (w 0xbb43e886591076 0x5a612088451d72 0x140438685f70675 0x1dac41c89310f4a)) (q (w 0x20ec2d886950ece 0x18a441f8835036a 0x904422816903f2 0x294479142bf83d2) (w 0x280475a8681115e 0x3354469876d0eb2 0x258c41d85491d2a 0x20d40f482bf0bb2))) (q (q (w 0x21140b481f9107e 0x3e437441698482 0x3c3c41842bf86de 0xc144ae416982d2) (w 0x1fb41d3850902fa 0x21140fc88071446 0x1f44265883b0482 0x37841a3816909b2)) (q (w 0x18ec418861506de 0x152426c87d1100e 0x21140b484cb1076 0xcee0b486230482) (w 0xcaa1a3c62302d1 0x288c0c88afd04e2 0xf1c48487ed069f 0x386441d84d30fa2)))) (q (q (q (w 0x90442281f9100e 0xd1c19d883902d2 0x2bcc137887682d3 0x5a41be883c8483) (w 0x9be2b8884482d3 0x162a098c131029d 0x1a34263433b9166 0x2be44bb83e8868f)) (q (w 0xfb654084be86fb 0x124607c861b098d 0x12de02c80510db9 0x11cc2a48ba90b01) (w 0x19660748d608cab 0x28a2346c8eb1195 0x146428e8839106e 0x20cc31484f1045e))) (q (q (w 0x1892368c1f902d2 0x1b4441d8613054e 0x20c2153c59102d2 0x1f4468086d18706) (w 0x1cac466883d09ce 0x20e41ee8473091a 0x13c427485190ce6 0xa9c4228611154a)) (q (w 0x36436846e5907a 0x20f4372822e8da3 0x1114220868c845f 0x25dc2f68af8888b) (w 0x8bc41d84451c4e 0x164415388450c22 0x8be2108aa5107a 0x2a9430885ef0cdd)))))) (q (q (q (q (q (w 0x1c4c09a42a789d2 0x1154265858b0e9e 0x20cc117818909e2 0x92c01b413582d2) (w 0x2e1c16381070cc6 0x1b143588905072a 0x2f043ab874b0e16 0xc6418585211072)) (q (w 0xd6c54b8017106e 0x3e407888310816 0x4d44bb8d61019e 0x201c41f88350c26) (w 0x18a455284f108aa 0x6240fc82a7108a 0x5e0b48833045e 0x20e45048521106d))) (q (q (w 0xde2a484f1117a 0x5bc0ba808f08dd 0x22ec1a98037019e 0x1d2c46e88cd120a) (w 0x20ec2a485870e9a 0x13c422a8189002e 0x8bc2bb8421154a 0x13ac20381691066)) (q (w 0x5e0fc82a7108a 0x35f44188da315b1 0x1d2c48287d103f2 0x184c2698658806f) (w 0x162c01b883b011f 0x195441d40f18fa2 0x1fb42908839011e 0x5c3e880f10306)))) (q (q (q (w 0x13c422a82a7108a 0x5a4419822f154a 0x3c62108a85002f 0x21146ca83530359) (w 0x13c43ab80370e16 0x5c71381691066 0x62c2c58421045e 0x5a441984f108aa)) (q (w 0x3c43d94037845e 0x11f425e4037806e 0xdc41d861301e3 0x14e455287d109b2) (w 0x7e431f822f0aee 0x108400b8e270882 0x184c26580f0802f 0x11542788c3c806f))) (q (q (w 0x20cc11780170312 0x35f4418401782d2 0x7e43088615108a 0x4d6458896081e3) (w 0x101c22080370a71 0x23c3e8416f8842 0x15541ce41ad8312 0x185c4ec422f880e)) (q (w 0xe5613d86a4854f 0xa9e2ef856d054d 0x2ccc52983cd19c1 0xf0c53d446f9186) (w 0x13a60328f3a8787 0x13ae2a584570b01 0x5e2ce80170b31 0xb5229ccdfb0915))))) (q (q (q (q (w 0x161e30d829701e6 0x176445788410e3d 0x2f45ae45918a92 0x196668a88448cab) (w 0x13041eb854113ad 0x352c1e9468d8986 0x1043c280ad0466 0x11f430986550986)) (q (w 0x81a056c0e9099a 0x25444b546a584d6 0x1ba624486e58fda 0x20c43c78c15059d) (w 0x18a455f85b71412 0x4e418d890303f2 0x20f455b86590dd2 0x20cc2618d370a82))) (q (q (w 0x7e43098b7f09ce 0x133405680e902d2 0x89434a40ad88fa 0x1a544d38b7e844b) (w 0x13d476f45b782d2 0x1b043ab87c50b0a 0x1a9c35686b1120a 0x18c084862911c6)) (q (w 0x20f40c481f9106a 0x20cc05687d1044a 0x8962db854102d2 0xeea32cc0c31e5d) (w 0xdc6b68b7f0142 0x258418c83628143 0x199460e824f195e 0x199636b86fd0c52)))) (q (q (q (w 0x2dba374c0411e75 0x132c11246fd8016 0x1c9e2358f3a844b 0x9ba3baca790d59) (w 0x284623426f844a 0x208e23e84cb1a06 0x9be40384f104de 0x12722f5c6290bd5)) (q (w 0x3a448648419b96 0x22ce2a48b2690ef 0x8d617d823504a5 0x94e69b8c990985) (w 0x63c13a8369150d 0xda60c18dd885f7 0xf2c23c8be30b21 0x1a042d488af0962))) (q (q (w 0x1e8c461873b0ed2 0x6d41ee85490f42 0x16441e58018917b 0x12c4340803908f2) (w 0x22f45a488af19d6 0x1e84461854907ba 0x1e8c3b487130e76 0x1da43eb8f6f0033)) (q (w 0x156470440398f46 0x1f6c67687dc8e77 0x232e0598f78917b 0x258236dc26b0db5) (w 0xe4c3258249082e 0x23865ed86f1072e 0x23b20d9c1b3154d 0x10042ba48ed833e))))))) (q (q (q (q (q (q (w 0x13c36e440187fa 0x185c3e74575951a 0xe4411586448f9f 0x93c60e48f38632) (w 0x149c231424f9176 0xfae02483ea88c7 0x1962047c569011d 0x2fc4654659818a)) (q (w 0x240e0d08a629197 0x23a2484c4831255 0x15b422248e989aa 0x11462b98450888b) (w 0x3a020b7c44302dd 0x63c517490d8bb2 0x76e1ec81da924b 0x3bba495c3c718dd))) (q (q (w 0x364133493384d6 0x145e20a851684cf 0x19924b5c3651699 0xd94470466597f2) (w 0x18641bd8b6686cb 0x23861078b3686f7 0xeec1de82cb0ef5 0x18ac27086468597)) (q (w 0x18ae22c889689c3 0x1640288b810d15 0x175421748978212 0x2f5c0fe407d80fa) (w 0x14a426a8d7492ef 0x269e28e8d72932b 0x354a4d6c0b11b21 0xb8c50549d382fe)))) (q (q (q (w 0x157c4098b0093b3 0x284e0d48d0e9027 0x356a50ac55b1095 0x182430183fd1b16) (w 0x288e07d8d68943f 0x33c0738a7d10ad 0x18e42108e089453 0x15944d08ad70b32)) (q (w 0xd6c22388ad0c22 0xe7c0cc84db06a6 0x28be29d81f89343 0x382210ec5590439) (w 0x23c7044a3d88c2 0x16647498421088a 0x6643f284cf0aba 0x5642ce4a638fca))) (q (q (w 0x2f3c7048675088a 0x2dfc6b685250a32 0x133c4158823006e 0x18c0fd4a798aba) (w 0x29f653c888f14f7 0x358424181571b25 0x165c22286131c12 0x19ca0abc4cf0aba)) (q (w 0x12fc45c860902b2 0x2a162ae84cf0c26 0x165c543c4f114f5 0x2f3c6b6888f0bde) (w 0x1574309866f099e 0x2a2e5318a8502ee 0x24045e781590ce9 0x2a1454586091b16))))) (q (q (q (q (w 0x19e2542c55d099e 0x133c28e8e09088a 0x29e429f44458aba 0x184c493453f888a) (w 0x5ec53e46798cba 0x14fc31c867910d2 0x298c27884451002 0x11140ab8598888b)) (q (w 0x16720abc55d099e 0x2a14210c5990842 0x55e267855d02ae 0x1c7c4c084b70755) (w 0xeae23a84770aa6 0x111623985411241 0x14fe23981e91615 0xbac33ccd471085))) (q (q (w 0x22b4222888f01c6 0x1a9c6a444458aca 0xd6c22287e51b8a 0x11162a08565115a) (w 0x11140cc8ea70b31 0x38c447844589b6 0x18ec3f2867905d6 0x111476787e481c7)) (q (w 0x28bc51489a0888b 0x28ba33cc4db0c22 0x1b0426d861107de 0x19e633c86eb0ed6) (w 0xbb442b844510d1 0x55c44c8c9b05ca 0xbb433c88689243 0x223c6d18ac910ae)))) (q (q (q (w 0x382233cc6111242 0x23c4098b010882 0x11060cc84db09a2 0xbb442b80e310d1) (w 0x119c51e492185ca 0x1f1c0308d96924f 0xa042e249a188aa 0x2aec5898843060a)) (q (w 0x248407188691342 0x226433c88ad1056 0x13c410e888f0882 0x136c49385590b32) (w 0x23404445c58332 0x3bb45a1816d019a 0x39c17286011b3e 0x13b410e85c510ae))) (q (q (w 0x249c2038559134e 0x2b42044c19909b6 0x223c23984f10a82 0x382429284411132) (w 0x167c74985590ac6 0x22626d81990112 0xfcc582822f1c11 0x38c44c408d89aa)) (q (w 0x18ec44c408d811a 0x234066c8ad02ae 0x29d2046c0890fca 0x226423e828b03d2) (w 0x2340bb835b01c6 0x33404487e500c6 0x29d2046c0890fca 0x157c0bb84bf019e)))))) (q (q (q (q (q (w 0x8b422a83d71602 0x18c1e381e90ffe 0xd6c26780890fca 0x111444c8157115a) (w 0x33650d808d111e 0x1db40f481bb058d 0x22b41ad80cd0dda 0x111444c84cf02ae)) (q (w 0xfb2046c08d111e 0x242c2af86f31026 0x21a42bb80cf105e 0x3342ca82c4819b) (w 0x133c41288430502 0x1f9431d88990c26 0x7a404688690112 0x336174882c811b))) (q (q (w 0x2b8c39887151ee5 0x22452f87e481c7 0x135444784cf1132 0x5b647788c882af) (w 0x215c20c860103f1 0x21a20ddc157011a 0x11a439d422f9e1e 0x14a42cf85991316)) (q (w 0x24cc40081770f8e 0x210c0e78cd71826 0x2243f280630c02 0x55c0dd888f045e) (w 0x167a145c08d10ae 0x20040d4846d0a52 0x210c1358cd70f8e 0x1f9403186010516)))) (q (q (q (w 0x6ec447822f0112 0x226046885702ae 0x13ba046c0cf0845 0x22ca0abc1330a3a) (w 0x6a635386b10eae 0x6ee05d80ab0e51 0x2bf2117c8e71db9 0x9ac61f428b85da)) (q (w 0x2d24237876687db 0x151c0f4847310fe 0x224450853f0a86 0x33c0e2879e8847) (w 0x200405b8cf313c2 0x180426e8e170a06 0x2244508489094a 0x215c0fc82df0c2a))) (q (q (w 0x13cc23744238846 0x24a470b87390bb2 0x1524239887f115e 0x19ca220c0891142) (w 0x932222c6390ad6 0x13fc466898f1162 0x38b470b875909e6 0x11cc43f84230882)) (q (w 0x33ca211c0891142 0x2bc208ec113023a 0x1ca2220c6550c1a 0x2282234c06700ca) (w 0x94677446f8112 0x37ea276c0bf0caa 0x124c246847508ee 0x13fe14789a889e7))))) (q (q (q (q (w 0xb8229fc0250e51 0x37d42818541078e 0x6ec03288011b8e 0x22840918127016e) (w 0x226426982eb0112 0x3a426f888f0846 0x137c44784231132 0x121429f8cee8377)) (q (w 0x30ca170c4c11b8e 0x22840bb8df5078e 0xb842a0804d0112 0x134c0dd810f022a) (w 0x108c44c82eb0c26 0x331a170c4df111e 0xb8423480670526 0x45617581bb022a))) (q (q (w 0xb8603083c713dd 0x140c0ca87c71bea 0x5dc09280b71002 0x228426982eb0376) (w 0x223c21188990112 0x226408a80e909be 0x45626f888f0846 0x5dc0bd82cd10c1)) (q (w 0x3d7c1fc41bb903a 0xfc44be43f98406 0x294c2eb85c907f2 0x1c543af8b790b6a) (w 0x1cac39886bf131e 0x7a41e38cdb0e6a 0x19c413f8bee87e3 0xfc2234cc4d0566)))) (q (q (q (w 0x2dc3fc85030306 0x207408c82cd10c2 0x38046e088988233 0x110c2358c3109ca) (w 0x19bc37382350bf2 0xacc23483050ce2 0x71408c82b7189a 0x38b42d485c91076)) (q (w 0x7a440e875f14a6 0xf1c38a8b2f0f7e 0x71408c846887e3 0x7a47168b331076) (w 0xf0a221c3f10dd6 0x1de433f86c908ee 0x7f402d87770bba 0x46423481c50402))) (q (q (w 0x16d437183e11076 0x1afc4c78b7918c6 0x2e2c22187630eb2 0x224c1f886eb0e62) (w 0x7a444a887109b6 0x4661e3865d12b6 0x124c56f84150755 0x263c50d8985176e)) (q (w 0xfc61e387590ec2 0x124c56f841d1301 0x1c541fc441d878e 0x107439a87310d7e) (w 0x7441f88a530b92 0x8b462a83e107b6 0xf1c08c87dd00c6 0x4660f4889510e2)))))))) (q (q (q (q (q (q (q (w 0x24c4461841d14a5 0x175c1f08b790ece 0x22540f48119045a 0x46631181d1078e) (w 0x6ee28781bb15c1 0x2bc1c08b550ea9 0x6ec3fc8a430182 0x2784533864d1132)) (q (w 0xf1c40e8119109e 0x188c0e7883b038a 0x34b4504411980c6 0x27415786dd060a) (w 0x1e043cc810504fe 0x1cd439589850d62 0x2254438841d1302 0x35642d7409d8c52))) (q (q (w 0x2720ddc5d907b6 0x21c41f88a530d02 0x106441d8063112a 0x169204ec3c70376) (w 0x2edc51a84331792 0x230c36087150f8a 0x1aa4356850d09f6 0x21840bd810915c2)) (q (w 0x207443888991d52 0x106441d8063078e 0x6ee24480fd09ba 0x5dc0bd882d10c1) (w 0x20740dd850f15c2 0x106441d8063078e 0x6ee24480fd09ba 0xcdc4428277075d)))) (q (q (q (w 0x226a0d5c81d0356 0xf3c0e2809d0232 0xf845db84330b52 0x1c204ec3c7146a) (w 0x302c49982290d3a 0x7c28583fb0d7e 0x26140e884930e1a 0x2743b1876107e2)) (q (w 0xf1c5db8a350866 0x21c444a813900c6 0x2f8c15d8000803f 0x41456f83cf08ee) (w 0x24c44618bdd131e 0x1c64388870f0d62 0x18c44a8871003e 0x40d588608003))) (q (q (w 0x3f426e84191076 0x3c0444c40018912 0x137420c883b0002 0x1fe2000c48901fa) (w 0x2602000c0010376 0x28d43a28433079e 0x230c38a8adf176e 0x1aa4356850d1262)) (q (w 0xf1c0bd810915c2 0x188c000401f80c6 0x13e4285845e8003 0x16742b18c3080e3) (w 0x11b4687852d0a3a 0x5dc0bd87bf0ff2 0x18c00081091736 0x106441d80e11126))))) (q (q (q (q (w 0x6e4618409d8d62 0x116c28a41199316 0x2edc51a84750866 0x1ab4498871515be) (w 0xf1c0848ae10d52 0x4620dcc57700c6 0x6e40bb89a50c6a 0x4e4000889510e2)) (q (w 0x106441d83450a5e 0x284c3df41199132 0x2264000852f0232 0x10646f4883a8233) (w 0x213a0dcc8990002 0x6e4430801f0c02 0x38444981190ff2 0x106441d88950002))) (q (q (w 0x190401d88e48003 0x1694345818504d6 0x11dc1fd8071079e 0x124c3868433082a) (w 0x1d8c5db8a3515be 0x21c404e87190e6a 0x38400083c7112a 0x6aa01dc4191076)) (q (w 0x124c28787f905d2 0x3844498001078e 0xec43084191076 0x5dc40e80cc8003) (w 0x439a86b10212 0x224c031803b10c2 0x620c883b01c2 0xee0c5845d05c1)))) (q (q (q (w 0x2760818f650211 0xc642e682f5072d 0x152412740cd84d2 0x6ae31386468233) (w 0x6e6280826f1071 0x20dc3d9826b1869 0x6ee0c9819d0fda 0x205a114c3f311ed)) (q (w 0xf64192426f8abe 0xb8631d88308577 0x337a17ac54906a1 0x9e47b0425b84b6) (w 0x139c52f87d0864b 0x7e40dd822886a3 0x139c3e881691066 0x8a61a8883909aa))) (q (q (w 0x5a441981bb03f1 0x8a400b84e70fa2 0x5e1a8883909aa 0x165a0ddc193160d) (w 0xbe441d42298abe 0x15a40d64017802e 0x20f40dc81f8835b 0x11c424641b9802e)) (q (w 0x6243e880e90986 0x1e9c49887530b0a 0x8946aa88390f42 0x5c41e8571108a) (w 0x184c0b4883303f2 0x2b4a17cc5410372 0xb4c12b81f5031a 0xb9465684c30c1a)))))) (q (q (q (q (q (w 0x2efa1a8c61301da 0x62407c84c308e2 0xda43f683510fa2 0x5a44198017107a) (w 0x20c42a081b90c26 0x89441c862905f2 0xbe62b881f9108a 0x2c443a78713060d)) (q (w 0x5c41e87d10312 0xbe42a081691066 0x15c442282251072 0x11d45df430783f2) (w 0x2474185831915d2 0x336a1a8c62911be 0x16143a683af9262 0x15040dc8017107a))) (q (q (w 0x15c442282251072 0x291c182814e87c3 0x1e14388812f0152 0x3494026806707ea) (w 0x1ba41eb81f9100e 0x1fb42358079078e 0x62c0c18e270f66 0x20cc1f08177035a)) (q (w 0x6e400b883d02d2 0x20e417c84bb0892 0xc1c2b88845044a 0xf5c5bd8a26835b) (w 0xbe626084bf08e2 0x29d4523838b1169 0x41c41886a903d2 0xf1c17c80cf01f2)))) (q (q (q (w 0x62403185b71072 0x184c0b4883303f2 0x5c41e81ad0372 0x26f45728aec85f3) (w 0x1cac4c78bab1062 0x183423883d7144e 0x20e407484c1097e 0x201c17c87d1015a)) (q (w 0x2b60d681b90c26 0x20cc00b877d1079 0x2d220d6c06302d2 0x263c378868516da) (w 0x1aa435388dd119a 0x20fc06683cb035a 0x20cc41d8189106a 0x20f40fc80ad02d2))) (q (q (w 0x15e467241ad802e 0x13c44bd883907ee 0x1ab438a86a7119a 0x2b441d80630212) (w 0x20cc00b883d0312 0x20ec0d683dd02d2 0xa3438d41ad815a 0x16141ae80d30e9a)) (q (w 0x62406689fd1236 0x2fea066c5490c52 0x241475686cd0876 0x1d2c38588dd119a) (w 0xa3631487570e9a 0x2fec4b08c370f51 0x1524600858885f3 0x9a432486cc860f))))) (q (q (q (q (w 0x252475643e18632 0x227c17c88bb07e3 0x13d414683070dae 0xae441a883f019a) (w 0xf842a488e305c2 0x5c41e81890c52 0x3360fc81691066 0x46675689490231)) (q (w 0x1c0438487531165 0xa346028f7a851b 0x46417c81a9009e 0xf84066847908f6) (w 0x20fc314854911c6 0x20cc41d8189106a 0x5c41e80ad02d2 0x1b4412f40cd83f2))) (q (q (w 0x97438781e1019e 0xf740318a35045a 0x62441a80cd108a 0x20ec1708615035a) (w 0x7e405681691066 0x171a066c017107a 0x2b44f441198392 0x5c41e81f90a02)) (q (w 0x2f1406786e4835b 0x1a0436e874311aa 0x1b1446187531bbe 0x3a543b787670eda) (w 0x7e441a883f03d2 0x3343e881691066 0x20f4056883b009a 0x14c02d81ad002e)))) (q (q (q (w 0x14c6d1883080a7 0x6b441c80cd0fa2 0x20ec66a870e80a7 0x3344de81e9015a) (w 0x4845008e72835b 0x20e44a8876d093e 0x1ecc0d083c71d2a 0xfdc1fa845d0782)) (q (w 0x5c41e83dd035a 0x1f4402980ad1076 0x7263f680cd137a 0xf1c41c8481093d) (w 0x1ecc03380650f0a 0xfdc1fa845d0782 0x72408d81ad07ba 0x2b441d8017107a))) (q (q (w 0x46e06687d100a6 0x20c4073818d1521 0x20d441f80191afa 0x1fb40b4883303f2) (w 0x5c41e80ad1076 0x3343e889511072 0x21143088d988393 0x3343e888390392)) (q (w 0x20ec0fc82fd0236 0x46e00b883d015a 0x21143a985491789 0x7e407886110f4e) (w 0x5c41e81691066 0x189408d80ad1076 0x8042d1864a81e3 0x1dbc3b386bf11ba))))))) (q (q (q (q (q (q (w 0xf740f483f51d2a 0x142407889bd035a 0x334029811b0636 0x5c41e80ad1076) (w 0x14e0b4883303f2 0x20e428084d313d1 0x20f40fc805309b2 0x5c6db40ad802e)) (q (w 0x134c41d84d91072 0x1d3431540cd80a6 0xfea08dca3901e3 0x1e843588bdd112e) (w 0x20fc4188a7f0f52 0x5c41e8189106a 0x7e431481691066 0x115c1ec89d6835b))) (q (q (w 0x1abc38489f68393 0x20c40d688970496 0x5c41e8189106a 0x2afa0d6c1691066) (w 0x182431e8491080e 0x289c57484b484bf 0x46e28086290236 0x97c08d84710c1d)) (q (w 0xde44e182230616 0xb4c16a83531c8a 0x140432e863f01f2 0x3c65ee80f08237) (w 0x20c45ab86a9112d 0x15141fd811b035a 0x3c41a885410a96 0x122428083c709ba)))) (q (q (q (w 0x14c41a883f100e 0x20f405687d10312 0x16840b48833002e 0xd4c6f0411b83f2) (w 0x152400c88311176 0x20e4112883b05ea 0x20f441a883f0236 0x5a441981f9002e)) (q (w 0x14c31180ad0fa2 0x6b631180528237 0x89622b83db1491 0x3dcc12fca610e1d) (w 0x20cc0c48225106a 0xbe600b883d02d2 0xc1e22c85cb0819 0xd462a184791269))) (q (q (w 0x6241a8830705f1 0x20f40b4883303f2 0x18c35c42f9802e 0x1dac12643d988ae) (w 0x12dc12e43f98e7a 0x1c7c42a83f90d0a 0xf141e583d907f6 0x20d441f835105f2)) (q (w 0x5c41e818903f2 0x1e42206c1691066 0x1a2c25b83df0af2 0xfe4342441590aa) (w 0x5a44198189082a 0x20fc28283fb0e3e 0x20f420684f5106a 0x31421fcc1f9002e))))) (q (q (q (q (w 0x13d441a83f904be 0x20f40fc840d0a0a 0x364550425f802e 0x76c12f43f9819e) (w 0x1f440c483dd07f2 0x20cc00b883d015a 0x29ec41c41db82d2 0x76c41d84cb0372)) (q (w 0x624029811b035a 0x5c41e80ad0fa2 0x161208dc1691066 0x1c543a68a351646) (w 0x33c24987311262 0x20e41e3818913be 0x1f4402984cb0372 0x20cc00b883d015a))) (q (q (w 0x6e608d860d02d2 0x86c2a480190cc9 0xbe40edc62912ba 0x20d441f83d906a2) (w 0xc1c0b488330312 0xbe60fc8017107a 0x173436689b10b49 0x18a42a480191dbe)) (q (w 0x8b46c68a9487f3 0xfe442281ad05c2 0xc1c17c84f50eea 0x6240fc8835107e) (w 0x5c41e80ad0fa2 0x20ec1ee81691066 0x297415d41ad8372 0x1f440c4806304be)))) (q (q (q (w 0xf740b48833107a 0x2b400b81b91076 0x16444ff86cc84bf 0x152400c81b51dbe) (w 0x1964019825f0c52 0x13d428484a10fda 0x20f441a883f09e2 0x18340fc81691066)) (q (w 0x6e426e883b0236 0xf040568053002e 0x660d683cb078a 0xd44206818903b5) (w 0x20d441f801907b2 0x2b43e8818903f2 0x5a44198017107a 0xf140dc883b07ba))) (q (q (w 0x86c3e84019835a 0x211441d8629019a 0x185430886131062 0x5a441981f90032) (w 0x296a00bc017107a 0x115c2c4401980ee 0x14e05a8f088067 0x142418d83650b15)) (q (w 0x33630c89e6815b 0x14142c084170c85 0xb140fb85b48237 0x2b20b4c5ff08e2) (w 0x113410a40ad8306 0xea419483ac835b 0xce411b8c2a8373 0x113a0edc1b105ce)))))) (q (q (q (q (q (w 0x207475241f78672 0x1afc4bb41f985ce 0x2bfa0f1c1e30d8a 0x290400b42158ac2) (w 0x8de4068ce68437 0x97e28d852b1861 0x221a170c339002d 0x140c44742f98002)) (q (w 0xca63028f68860f 0x90a19cc3d30941 0x43c22043d9838a 0xb746ce410f8226) (w 0xe445d4113851e 0x8ac2e583a48073 0x3a745258c4b04c6 0x18a41408e0703d2))) (q (q (w 0x2264211888e874b 0x103602e86d287f3 0x103220ac3c113f5 0x16ec1158def05e6) (w 0x206c7638a4b0402 0x7a40e78e9d1c0e 0x10362b88e7085e7 0x105e6018f53110d)) (q (w 0x55a20ec7cd0811 0xb6c00b41578ab2 0x10ce2ae837a8847 0xb3a21dcaf5002d) (w 0x5a220c03f007a 0x2e2400b42f785ee 0x112672d80168887 0x5a226cbd3002d)))) (q (q (q (w 0xb6c52a444f9906 0xd8e37c836285b7 0x9c413b832b163d 0x4543f2445b8322) (w 0x140428487f6822b 0xb0e28282c288d3 0x5ca1b1c69706c5 0x38ec48940498092)) (q (w 0x4443ed44759d5a 0x12362fe8b68890b 0x2a4a248cced1125 0x36e42ba44a180c6) (w 0x12ee297865a896b 0x2b8435484f110f5 0xb8c3ea44e58212 0xc6435a44e785ca))) (q (q (w 0x69405b8c948a2b 0x1236246829e8a37 0x39e228ec4d51e1d 0x33b43fc453f8abe) (w 0x221a2bcc7f70ac3 0x106442f45818832 0x73c4b882a48b23 0x143c0bd8ae08b2b)) (q (w 0x1b7c3af8b328b33 0x16de29a8c468b47 0x33c55583d10f21 0x5a1e8c0630d1a) (w 0xdbc6de45c581c2 0x6060c085ea8c7b 0x221a2f5c0631725 0x3afc151405f80be))))) (q (q (q (q (w 0xda43f742a3839e 0x148c29b8dac8c87 0x14de15e8d028a47 0x14dc39280b118cd) (w 0x192614087728163 0x48402980650779 0x11f4265849a8243 0x14de29b8c668c97)) (q (w 0x222232ac315118d 0x33c69b44918922 0x19e623f89408cb3 0x5a274c19509d1) (w 0x1404532467f9a76 0x2041c281708d1b 0x53c03b830282e3 0x247ac438582e2))) (q (q (w 0x31c17f8cee8d3b 0xc6c3fc42ff9762 0x38444946c990c2 0x1b3648a86a681c3) (w 0x1b465138a77020d 0x3dea21ec43d0aa1 0x30147568b871506 0x1bbc38586c50d62)) (q (w 0x21822a8c35b0572 0x30a2372c863099e 0x17fc4e046e9864a 0x1a76007869c8de7) (w 0x1be61ad8629141d 0x359a38dcbbb0b09 0x1cee02c8109149e 0x1d1637686af0209)))) (q (q (q (w 0x1c7a38bc0630e2d 0x2dfa1e2c6dd078a 0x15a46fc474f8a82 0x13bc05183b88ad3) (w 0x21ba051c49b1a06 0x98c70544ef862a 0x19cc11c86748eeb 0x8e62ae84cf0c22)) (q (w 0x2b3a3bbc17b1c79 0xc9404b477d8c26 0x1e1663580168f03 0xb3219bc337002d) (w 0xba400b42cd85d2 0xba426a8da88f33 0x133c0ec803685d3 0x137e26f801683b3))) (q (q (w 0x1dc23d9cd05002d 0x9ec53941d583aa 0x241c00b4771834e 0x1f4644080168f9b) (w 0xea61d68f310751 0x199645d8dbb0cc9 0x25e04c809700d5 0x2a6c04880410bd9)) (q (w 0xd923f6c1ad00ee 0x31400b436589c2 0x13862338998818b 0xd423ffc5711919) (w 0x151c019435189ea 0xa0c1248134900f 0x13d443383970bfe 0x2334384829f0622))))))))) (q (q (q (q (q (q (q (q (w 0x1a9c35789710d1e 0x4d60c483150d52 0x5a05bc0b7002d 0x1414347424994da) (w 0xdea09ac6a9026a 0xdee16f828f14b2 0xdf6203856706f9 0x331a149c293002d)) (q (w 0x203624e860d05fe 0x5a075c2e501d5 0xe0c222482f94ae 0xb9e17380169063) (w 0x5a1a0c341002d 0xbac00b41d783ae 0xabe157801685d7 0x5a159c2b3002d))) (q (q (w 0xac400b4833916e 0xb7e16f80168563 0x5a19ac335002d 0xad400b40bf817e) (w 0xade15b8016856b 0x5a064c29b0191 0x2bc00b40c18182 0x2ae0558016815f)) (q (w 0x5a059c0b3002d 0xaa400b40bb8176 0x31e06380168553 0x5a16ec2dd002d) (w 0xa4400b428f851e 0xcbe19780168523 0xd2a177c29b05dd 0xd1400b434b8536)))) (q (q (q (w 0x20d651d8016868b 0x5a41bca67002d 0x281400b483999e6 0x20f652180169077) (w 0x5a41fc9e1002d 0x2d2c00b484395ba 0x219e58e8016908b 0x5a437cb25002d)) (q (w 0x296400b487b9652 0x221655780169103 0x5a458c9e3002d 0x2bc400b48b3967e) (w 0x23265d78016916f 0x5a053c0a7002d 0x2fa400b47d98fb2 0x2396612801691ab))) (q (q (w 0x5a473cb97002d 0x1400b45b38b66 0x23be6478016800b 0x5a47bcbf7002d) (w 0x1bd400b46b38d66 0x241e4d280168deb 0x5a485cabb002d 0x1a6c00b491396aa)) (q (w 0x245667e80168d37 0x5a1ccc399002d 0x344400b491b98f6 0x24866df8016923b) (w 0x5a493cda1002d 0x25a400b43438686 0x250665580169253 0x5a4a4cd35002d))))) (q (q (q (q (w 0x10ac00b420b8416 0x25a666280168857 0x1b1a4bbce03002d 0x25fc00b46c78536) (w 0x25fe4cd801692f7 0x5a49ec93d002d 0x243c00b49819c9e 0x262e7258016921f)) (q (w 0x5a181c303002d 0x39a400b49999c82 0x268658680169337 0x5a4a9c953002d) (w 0x37a400b43318662 0x269e14d8da8934b 0x5a416c82d002d 0x180400b464d8c9a))) (q (q (w 0x16fe14d85be8c03 0x3d0a3d7c7af002d 0xa6c3c449a98536 0x1fa63f480168f13) (w 0x5a412c825002d 0x259c00b49b1998e 0x25e64bc801692cf 0x5a476c8ed002d)) (q (w 0xa6c37e48cb9196 0x13fe27f80168537 0x5a37ecc4d002d 0x13b400b411d823a) (w 0x44e089801689db 0x5a08ac115002d 0x6e400b41db83b6 0x7e60fc80168373)))) (q (q (q (w 0x5a4cec99d002d 0x43c00b43298652 0x7de0fb8016821f 0x5a16dc2db002d) (w 0x146c00b49e196e2 0x14ee29d80168a37 0x5a1c2c385002d 0x38400b42ff85fe)) (q (w 0x278e5d6801681c3 0x5a166c2cd002d 0x203400b437b86f6 0x198c21e88ba802f) (w 0x2074416443d8c52 0x279e1408dfe901b 0xa041628def03fd 0x1c5e0f4871683ff))) (q (q (w 0x27a63cc83891512 0x7fa162c7450589 0x7340e389f906be 0x1b7c46b86c10556) (w 0x7a44f381ff8db2 0x256c155c871112a 0x27be40488928e8b 0xd341ba83a304c1)) (q (w 0xc2c28a42198432 0xd362b885b884c3 0x5c61c281711079 0xdd64088efd0d0d) (w 0x1c1446686830969 0x3d9c44f43858e02 0x1b5c38f83851a32 0x141c27b85490306)))))) (q (q (q (q (q (w 0x13c47886dc870b 0x3ab454683570d96 0xa340d48d191ece 0x13e2a48183070a) (w 0x12320d4c5fb06d1 0x26a2146c97111ba 0x9ac10f43859a06 0x123627e858e8747)) (q (w 0x221a25ac1931bc9 0x189228ac91b1d2a 0xd6477b458f9efa 0x3754525803500b6) (w 0xa040f4876509c6 0xbb442f886d1116 0x118a01ac4db0b1e 0x3b5c44888fd1846))) (q (q (w 0x221c6a1861310be 0xd674e80350b92 0x1ef453885411009 0x1e941ad89d31382) (w 0x22443fb870b0d8a 0x254c42f876f0ed6 0xbac0ed85150c22 0x136c0f480350a76)) (q (w 0x159c33740359032 0x379a1acc6170c72 0x145667b8e131af2 0x146629285191765) (w 0x268a2c7c6070565 0x49e09181270152 0x25a2dcc50f15c1 0x71c636409788da)))) (q (q (q (w 0x2d405483fe8cdf 0x27a417687dc8153 0xea47628afc900b 0xc54175886691fb) (w 0xc140aa852f1132 0x860d280210046 0x556175858f0a75 0x15dc4f78e9f109d)) (q (w 0x26244028129133a 0xc26d857710c2 0xa8e1e382a2834b 0x22624e9c4db1ba1) (w 0xc4c18a87f90976 0x10e42e488c7060a 0xbac42784bb9d3a 0x274e0d289d305ca))) (q (q (w 0x2aa436f875f1c59 0x2f44ce87f9110e 0xc0d289d3016a 0x8c26d8d9e816b) (w 0xf1c62a40bd816a 0x55444381a5839e 0x136c05e884f1052 0x9c0128023009a)) (q (w 0xc4c3fc40bd816a 0x73c21c89ed0042 0xb941758861109e 0x8605a80bd100a) (w 0x2d625d8809109d 0x2f626d86070a75 0x97e329808704bd 0x5dc3df870b1b49))))) (q (q (q (q (w 0x294c2cf81af0ec6 0xc142e485f30ca2 0x180c1ad869b04be 0x28242ff8ab0835f) (w 0x2264364850f1372 0x267431283c7035e 0x2f428d89b10ff2 0x136c0f484df110e)) (q (w 0x326c44d83890042 0x1ebc427402185d6 0x2032010c0b50042 0x20144c48b6b100a) (w 0x8443089ef109e 0x267c44d40218aee 0x17f46bd85b0816b 0x3a0a05ec35b1d06))) (q (q (w 0x26aa0d7c1e906b6 0x7e212fc1550c0a 0x27944ab41f99daa 0xc4c13589170e0a) (w 0xb94175884f03d2 0x6343fc80211126 0x65c43081950f7e 0x37c4281803a8977)) (q (w 0x87c30a884e8a37 0x146c4cf889b0c4a 0x5dc010889301fa 0x2184135818d0ff2) (w 0x1efc03084bb032e 0x18ac36b421f832a 0x1d4c23a88d91716 0x1d84385898f130a)))) (q (q (q (w 0xf1c71687630eb2 0x21c444a86251be2 0xb94010889301fa 0x372c2c044bb8c2a) (w 0x1efc07381270be7 0x12ec0c1818b0ff2 0x87c010889301fa 0x17cc4cf412785ca)) (q (w 0x3f417281271136 0x18cc21c8936824f 0x10e6093884f1136 0x7a421c8ec7140d) (w 0x2052093c127109e 0x168c3b0829d130a 0x368c44385011c5a 0x213a14ec0211126))) (q (q (w 0xc540e7829d1496 0x1c0a093c1271132 0xc142818d19075e 0x254c34d835b0ff2) (w 0x2594517829d909e 0xbac44c84df110e 0x10e60108893024e 0x253438185ff0cf9)) (q (w 0xd6c0c185031a32 0x185414e44bb83d2 0x49c26f888705d6 0x50a14ec0211126) (w 0x60c68c8ead1ece 0x19dc45888348287 0x162c22a809b158a 0x213c08e83af0e9a))))))) (q (q (q (q (q (q (w 0x146c3df83250976 0x87c40e81830a06 0x224c19884df110e 0x3f444d829d0042) (w 0x270204dc12705d6 0x7a4495827f0dce 0x2dc42781c50cfe 0xbac4bd83451342)) (q (w 0x24ec331429d824e 0x1b5c5748bc9113e 0x1d343d08e8b171a 0x89418b830914ca) (w 0x1fe40c185030136 0x225444d8439053a 0xf1c010889310e2 0x49c44c84df110e))) (q (q (w 0x18cc629844e8137 0x2264198809b0c22 0x26e09382eb103a 0x25444438df1002d) (w 0x3f427885090a02 0xa7617580211126 0x43c03486e91861 0x32fc1978533029a)) (q (w 0x19e400b81230252 0x20744438df10f66 0x2dc175821f01fa 0x1f6414989a2802f) (w 0xa3c6e7884e80d3 0x1e5c0d5410f84fe 0x178443e875f0ce2 0x19dc182883d0b52)))) (q (q (q (w 0x43c159867f038a 0x1b9c034811f019e 0xec1e3868d0f7e 0xbac10f881d0c22) (w 0x5c0108893053a 0xee09380b70136 0xa1c13483c312c1 0x264c2fb81fd0bfe)) (q (w 0x24fc0f4835b1b6a 0x1e5442786bf120a 0x914665879b0f1e 0x714182883d1412) (w 0x207444a82b30cfe 0x18a405b82eb10e2 0x844498127053a 0x18ac1c681fc80d3))) (q (q (w 0x2ba43608753038a 0x151437586ed056e 0x270418283190616 0xd6c6da89db1d06) (w 0x9fc147884f03d2 0xec44d862900d2 0xbac43880b7002e 0x84449809b024e)) (q (w 0x346459d85b0802f 0xf1c52387030ece 0x253444d84df110e 0x182c147884f03d2) (w 0x49c14e860704fe 0x60c04d83890d92 0x8444980170ff2 0x2de47218d188077))))) (q (q (q (q (w 0x264021897e80d3 0xdec13c810d133a 0x1a4427811d19d2 0x2f142c5854108aa) (w 0x1efc381874d0ece 0x14ec443851b075e 0x3f440e861109be 0x49c14e82eb043e)) (q (w 0x60c04d83890d92 0x8444980170ff2 0x22dc4b440698076 0x24fc66d88871be2) (w 0x87c07e8a090f2a 0x1b24093829d05d6 0xec00b809b0712 0x213a01dc0691136))) (q (q (w 0x1a444d803b152e 0x5c3fc86c90306 0xa741c480211126 0xa2a00bc1270136) (w 0x5c430821f103a 0x6e440e83728077 0xcd440e8805043e 0x5c01dc8610076)) (q (w 0x3c3c1d2884e80d3 0x844498871112a 0x267c44d8069043e 0x218440280fd1be2) (w 0xd4c1d44099802e 0x201410f881d03f2 0x26444c8f0f109e 0x3f46f8801710c2)))) (q (q (q (w 0x140c19086908133 0x213c1a981f88137 0x26c44c8f050752 0x224c40e80690132) (w 0x2184402821f0042 0x20741a74069802e 0x1fe400b8861100a 0x9fc3c6401780d2)) (q (w 0x20742f0825b0436 0xb4a034c3710fba 0x1cfc33a860b02b6 0xe9c1d6817700d2) (w 0x20744028b4f06e2 0x3a7c07040698c22 0xbe45648069109e 0x5c3ee88050c22))) (q (q (w 0xaac427406990c2 0x26e56482f88133 0x20b2070c80501c2 0x264070410d833e) (w 0xc8442b40999136 0x142434740e18fde 0x11fc34e410f8642 0x1a0c04e411d8902)) (q (w 0x1ab43608db0824f 0x1932094c09d0d16 0x75c15a414d85be 0x5640ec41ab8682) (w 0x24241f441d78472 0x76630984cf0efa 0x12f42cb8a1f1501 0x91c2d841f98c12)))))) (q (q (q (q (q (w 0x76620381d8843f 0xd9211cc3131531 0x124a122c435062a 0x24c4571425b8c82) (w 0xa1e295897284f3 0x166a149cced0041 0x69214ec19f0a4e 0x1f6c26781b313ba)) (q (w 0xd20d2c29d117a 0xa740d28d430526 0x33c1a98446834b 0x105c72f8ed5099e) (w 0xa7420c819f0572 0x18ec45e41a5834a 0xd60378ced006a 0x1f7403487450131))) (q (q (w 0xe2415c80350042 0xa4e20c8dac8367 0x694149429d88ce 0x17441d0859e8527) (w 0xba414e82930a56 0x6cc2678abd128a 0x1d1c0ed41a5834a 0x18ec44341b3834a)) (q (w 0x20940d987db03b7 0x1e644f041b3834a 0x6cc29381a505c2 0xa4e0d288248367) (w 0xae437783750d9d 0x20743cc88ec853b 0x6940d98ced0526 0x16428683aa8367)))) (q (q (q (w 0x26140848cdb15be 0x1d84358898f1436 0xa4e1e387630eb2 0x30c2155c5270c41) (w 0x321c47d84271dd6 0xaac17782a90f16 0x149c0378eff09aa 0x22f431d82f885d3)) (q (w 0xba60d982b905d2 0x8617480350041 0x333201ac6170ffd 0x11d2174ccdb078e) (w 0x35a218cca8d0d0e 0xcc607d81f106fe 0xfb219ac0231565 0xdac426436580c2))) (q (q (w 0x11a4183880086d7 0x9ac78587be860f 0xc142ca86bd1c16 0x135429382df0556) (w 0x218417c80631dfe 0x1f74010884f0b26 0x6245dc4371802e 0x224c03185c5039e)) (q (w 0xdd600b87dd06e2 0x196c2e489430b4d 0x1fe429a8375060a 0x16040e7806319ae) (w 0xdc444981890b8a 0x2ee21bac0170fba 0x126432b405780ae 0x2621bdc603123a))))) (q (q (q (q (w 0x195c1d3860306ce 0x5c3ee89e900d2 0x2074747827111f2 0x199a1d0c37510c2) (w 0x1fe40be83a5839e 0xe8418282e1067e 0xdc4449837510c2 0xb821d0c0170fba)) (q (w 0xdd44308305074a 0xdc444987f902fa 0x2a7a1d4c0170fba 0x1e3418e8f2d1c42) (w 0x1ab41d288c30d82 0x21c444a81090d52 0x1fe400b87dd00c6 0xdec46a80988757))) (q (q (w 0xeac4d284dd0932 0x1a43fc817d0752 0xdc4449837510c2 0x2661d080170fba) (w 0xe8404c853505f1 0x15ea04cc0170fba 0x1a444d427584ea 0xdd62d58baa86e3)) (q (w 0xc0a1bdc19715f9 0xe8656289271992 0x65c0dc884306e5 0x6e607e81a305ce) (w 0xd3a12ac25519fd 0xb9e07e81a305da 0x5a1d4c1e91439 0xebe67683ab9a86)))) (q (q (q (w 0x206c3ac898f07dd 0x94c43b43c39c5a 0x184c26982ed01d2 0x292c182837a84a7) (w 0x6e41fc8da310ae 0x350c07e81a305da 0x350c037801686f7 0x1b8c3b7437b86f6)) (q (w 0xdec088884d1d2a 0xebc0dc8d43002e 0x78c369829c86f7 0x16c030830f0d7e) (w 0x1d94525876f01b6 0x7a41408e951baa 0xa7674e85cd039e 0x222c1bd81b90712))) (q (q (w 0xebc1d58111109a 0x94e23e82528757 0x1ed21d7ca4b0fdd 0x1e6c1a98ac30dc6) (w 0xebc4db8ca70302 0xb9c14583050a92 0x65c6a180171e1e 0x3f40d182ed0372)) (q (w 0x6061d584d906f6 0x3a0cbca4b0ef5 0x21e1f9821d010e 0x382a145ca4b10a1) (w 0x65a1d7c1cf138e 0x2d7c1e98dc9010e 0x6e414581b107e6 0x13641738f0f0302)))))))) (q (q (q (q (q (q (w 0x21e1d582ed1b32 0xc8407087fd0539 0xb9c34a8017010e 0xbb40dc83891e1e) (w 0xeac26c837b0c7e 0x3c3c14e8858810f 0x22a41bd81b90712 0xeac26c899f010e)) (q (w 0x94c00b408785da 0x3a043c3ab010e 0x15a2070c5310a3e 0x9a435a41818ade) (w 0x386c1c9839706ae 0xaf40b241b19d5a 0xb7c49141658ae6 0x1f444708cde84a7))) (q (q (w 0x60c00a428b851e 0x3b6c3ef429d8f06 0x220472242bd9e0e 0x1fea173c28f0882) (w 0x266c04287c102fe 0x19c012858f12ee 0xb740bb80bb023e 0x1ebc1c480fd025a)) (q (w 0x27243c1406781ce 0x2dc08f832905ce 0x2ee07e812d05ba 0xb7408fc6151071) (w 0x134c24842e781ce 0x2fc055829d196e 0x1fec0bf87c105ce 0xe2416e81770176)))) (q (q (q (w 0x2ee03380e70f5e 0xa7465b84d30ac1 0x2dc0558951010a 0x60c03387af05ba) (w 0x39c16e80bb023e 0x219c0b0814e80cf 0xfc79d408580e6 0x1eac0c487c08157)) (q (w 0x6140c587de8177 0x20dc4b78afa81cf 0x2bc41e80770f06 0x22cc72283790182) (w 0x1854124811f05aa 0x20da0a7c28f1042 0x20f403b8afb1746 0x22cc72280c11316))) (q (q (w 0x1854124811f05aa 0xa3c0a78189025a 0x2ec09c81770712 0xb420a7c06701ce) (w 0x391441e802519a2 0x220415882b300e6 0x262c3bf861502c3 0x5fe09c828f025a)) (q (w 0x394430a80c102c1 0x3bc0bf81891042 0x39c05d814f01ea 0x19c0bb8389051e) (w 0x3d41288096829f 0x185416840978102 0x25e147837f012e 0x28b2042c0c10109))))) (q (q (q (q (w 0x21420583ff080a 0x3e414786b3107a 0x59a042c0ef01ea 0x20dc0a58cdf00d6) (w 0x6f472c846d0c2a 0x3d404b8085000e 0x5dc033814f051e 0x78440f81fc80d7)) (q (w 0x39140e282d104d6 0x1f744c58881107e 0x1eac30a80f901ea 0x19c1c4828f025a) (w 0x17a042c06b0272 0x20fc0e28ac90f3e 0x18543df87870182 0x61407c80f501de))) (q (q (w 0x53c067806b010a 0x245473587be80d7 0x1ef43c38837038a 0x30406280af107a) (w 0x185408f8f1f1166 0x216035814f030a 0x1f740fe82790d79 0x20dc0e2826b122a)) (q (w 0x262c0f0883d090a 0x47c16a88b3018a 0x21409687ab0c2a 0x4e40338389051e) (w 0x2aa042c06b029e 0x20dc23681f50cee 0x3c7c16a88b3107a 0x53c0bb828f0c2a)))) (q (q (q (w 0x3cea035c08500d6 0x2b245a9408580f2 0x3d415e8615023e 0x32e204bc06700d6) (w 0xe2409680f915da 0xb5445981f481eb 0x52e30a811f851e 0x232c77f88850515)) (q (w 0x1dfc45e8615051e 0xe2407a814b01de 0x19c0358097057a 0x1d40118b4681df) (w 0x23847228999046a 0xe2414787d10516 0x15e2011c6150fd6 0x8c72e40759dfe))) (q (q (w 0x8e03a8615023e 0x1ddc01180f9023d 0x25c30a80ef02f6 0x19c0bb806b057a) (w 0x1dc1b9402385be 0x1fc17d81730122 0xcfc481877b00ca 0x19e0a981a11016)) (q (w 0x25540b9814110f9 0x2bbc022812100ca 0x12fc26080530776 0x6842698e750c26) (w 0x202c033815301d2 0x684393404581d2 0x15bc702806500f2 0x134c029406593ea)))))) (q (q (q (q (q (w 0x1dea033c0e90342 0x2a40a88067025e 0x1e40d0880b00ca 0x1144fa856f1c0a) (w 0x213c0378c02808b 0x14d42914045808a 0x15542ad840e80cb 0x1ae32485c480cf)) (q (w 0x11f41fe83e91171 0x1d61ea83d30386 0x1dea03fc63b0ea9 0x1d2048c5930366) (w 0x258a03ac3b90c7e 0x51c02a87890552 0xaac595809107e6 0xf4c26480751056))) (q (q (w 0x68a02ac3b907aa 0x1dec02a83b900fe 0x7042ca871080eb 0x68c40786011ee6) (w 0xf0403a851d09aa 0x1543aa806f0e52 0xa9202ac3d50772 0x3c3c34c880f0382)) (q (w 0x27ec0e7880b0ec6 0x1e0c1e085c500d6 0x1d541ea84cb00aa 0x1af43ba40558772) (w 0x179c3fa80630bf2 0x319c09583fd0552 0x258c1e9841f0e66 0xf0402a882b095e)))) (q (q (q (w 0xee4265847d042e 0xee40d1875507aa 0x1ae0d183b880ab 0x27ec16f8ecb0421) (w 0x1c4440588c30c2a 0xee41e08f730c76 0x1bc035805507aa 0x357202ac05507aa)) (q (w 0x3c74325406b8c36 0x1714244806319ae 0x12944078de70f06 0x1d5203ac055025a) (w 0x1d603a807f80de 0x241c2d9806703f1 0x1dec00f80150a5e 0x2af4267894505be))) (q (q (w 0x10642e287830c26 0x1d54096880f0e42 0x1ca403a872319da 0x1540648232803f) (w 0x1d542e280fd0272 0x19e048878300de 0x188c72340758346 0x5478e833f10ba)) (q (w 0x1d640c805500ea 0x8da04bc4991e25 0x25c72340a98a6a 0x3c7419f89490152) (w 0x61c02e8067002a 0x2443c180550efe 0x3f40d140679032 0x1ca403a878700ce))))) (q (q (q (w 0x1e640df4067803e 0x1ca400f80670832 0x184c08584c2803f 0x1542668ab31832) (w 0x1fc00f83bd0776 0x1bc39440678e52 0x126c29a80c880df 0x132c2e28075893e)) (q (w 0x1bc3aa8de70f06 0x7c1de80670efe 0x38ea033c0550e52 0x1064391406f9456) (w 0x1e0a048c06700ff 0x9bc3c140978b8a 0xeec48d877f0b8a 0xffc2058a2d077a))) (w 0x1c8c676801f080a 0xfc09100ce 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,117653516230681),(2,118761551192116),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,702641815212294172),(11,14362550358),(12,7674624745370176069774),(13,13023815693936053395461),(15,80273342496892),(16,139103322161207),(17,100609676443681),(22,118211795525765),(23,7969880750134456926341),(24,139649050722388),(25,1585320401457242144),(26,140202162356386),(27,122060220833990),(28,38388006895683750425247768),(29,963854438668697652),(34,76472675477759181615931446),(36,8191250689517230866567),(39,21103644608692004916113431088351911961),(41,65287897924442826694860933),(42,108311694327940),(43,2213847999418753818629),(47,117661972750420),(50,1139532215585316948),(52,140202094542912),(53,7932924208294592167999),(55,8194407948685255838305558997671986),(56,2535563672762438451610998977085456),(58,5131984484203892311316472209113141),(61,56825896815999337094086789),(62,8117504253867792375965),(63,954843394345041973),(66,62871706505693199774843015),(67,1581209),(68,16913277052),(70,106115154460695),(71,14698602649),(75,67705232951243680579485721),(76,16980295766),(77,9076811511841350664217),(78,15090697708023262216217),(79,6896247072203837819586968520015876),(80,8191322759755786788996),(81,41542878107970445643222130849226072198),(82,9408979023550479835298),(83,118208037281844),(85,7674597723771606499463),(86,63145470000283397004500115044417675293),(87,86321663205428),(88,534854480019739115804878225472),(89,117107988783156),(90,972895179605262422),(91,86321931657268),(93,8264825971334438985744),(94,572017630178107430),(95,117108257234996),(96,86321663090740),(98,117108525670452),(99,117107988668468),(100,5756068780064155664437),(101,3210026231940245561366),(102,108208269694890486170566726),(112,1139532216055480455),(113,47834460618777),(114,140202833797303),(115,1008889883777048593),(117,74356907723996135383269511),(120,563003285440143392),(127,19647332235249081641074710),(134,1013416031379800116),(135,1878069770600226845),(136,116560514719828),(137,959367336950964276),(138,138546787024920),(140,37782510824066177831075845),(141,114860939934234693262360653),(142,117112150016204),(147,15534000530144222248985),(148,1012661248707150047962143539204),(149,139101979844796),(152,6936818032816577216652),(154,46691668915618234484206231573882118169),(157,196821104844870),(158,140204712829133),(161,435582533303409924331009249875999374934045),(162,547235391754325861582085693575),(164,8154415732221512163463),(166,1148557005482639412),(170,972867689734373428),(171,1126023616599310493),(178,631416825509007579339870535813),(180,886458768956150412174258790438),(182,23018545174),(183,9298167940976609992911),(184,5172564143276018026594486747013172),(192,1008928926507565152),(203,6715272442052010803253),(209,1335320),(210,1139534413735321653),(212,4612122919273859915805),(213,6567820099297731452980),(214,1630351),(215,572024230267854903),(216,123624471543818438381576224),(217,139103321989175),(218,572025879535558743),(219,1013428677843878033),(220,12953264180),(221,1013428677374484637),(223,1139516820946182196),(228,3579091736498683510792),(234,37386952523781),(235,9408852909568250519703),(236,15101288663),(237,963886874127425561),(238,11544076420),(239,11074043957),(241,1950088878577016868),(243,247725469443760135),(246,572024230267772975),(249,869295895434494097),(250,11678310534),(251,9334921797192064974900),(253,414377897109954568),(255,765085331584144785805913931801),(259,38486598352904),(260,7181353014),(261,7859209280796557885492),(262,38085074315869460290191404),(264,9298118385435709562932),(266,1148541614534811808),(268,42374254122180900571708623038769758350),(269,869298643609600052),(270,1013430327178862752),(271,196819963748399),(272,102266259734690),(274,436899746691973152),(276,1013430876934693072),(278,38487470686233),(279,421967749017640908080150591955120584540164),(281,118211795779732),(284,4685765758938131988509),(285,1585320401322909713),(287,851282595832676493),(288,58337460022472785783922833),(290,63144820480370397701593152072028954656),(292,104465886789684),(294,108203509840387686397476930),(295,1720444885033271343),(297,1148541614333288500),(298,77077212224100530964938912),(301,12544348980005004935229),(302,311998672041809510431021252616),(303,9113664467040287752244),(304,15089999660526313381934),(307,3468379729264097099801),(310,1004420926618452022),(314,7121298998648018059409),(315,106115355779234),(323,139103322087612),(326,15385147566805177827381),(327,12282388532),(328,12550823988),(329,107900540493191534625398809),(332,2924897),(333,702645114753835061),(337,68725181423645),(339,140204712845519),(340,103916265185332),(341,1139534415280119996),(342,238711673119252502),(343,846777896962129972),(344,846777896961998900),(345,828760198978109492),(346,846774597487591476),(347,846777896022474804),(349,1477234009930588168),(350,1008892088639037473),(351,74357129233564151250878647),(353,314474553005963631645182869548),(354,2029367048981818032136),(357,534855082711522775972787028022),(358,1148524018724503604),(359,855785096552431766),(363,194067023839240),(365,1139531664957300788),(367,12416639028),(368,139101174472756),(372,6174711844),(373,12416393268),(375,864792845495762997),(377,571992340739563545),(378,38388006895679900658098201),(379,9408839382824301903924),(380,117661971955737),(382,68725987008597),(383,8117540287062052216884),(384,1144052860663316671),(385,9408623198495906701364),(387,1135023664799686749),(392,11807303351597028188192),(396,435607955214782188190436114298690389295110),(402,102266460979345),(403,29319919527907518755242016),(405,869298643609600157),(407,103916399468596),(408,968374537145409671),(409,1139531663682060445),(410,7969961830873553772677),(411,106115556941876),(412,8117526774615244963972),(413,3579082725447983898646),(416,103915459944500),(417,139102986281012),(418,139100905775156),(419,549711876443429940326498017430),(420,28412966764657727915630614),(421,1135012671898484789),(422,1148536666665304217),(423,106115221438621),(424,4612122917624860950560),(428,140203706245335),(433,32038895686787773938122796),(434,292768063189942289),(435,869299743725289634),(436,4612235510914549817373),(437,9298113876332685008950),(440,117656200593472),(441,106115691282594),(442,20871430199),(446,1148553159608303831),(450,4462664967283387007182228157538357),(451,628940642424331268322118254734),(458,869299194304897169),(460,869299743725330484),(462,122060220833998),(463,170428463505461),(464,631412290155629643059306758196),(465,4685765758936722579464),(466,32988905865241),(468,360326456787992584),(471,32988905996296),(472,80273342496835),(475,1540300898059345987),(477,896305396087570564),(478,950348591616016516),(479,124804368744580),(481,5704704053),(482,262470492037444807593115566084),(486,229253879316557),(487,23891451909),(488,609131789255712046174341169177),(489,13691822212),(492,8707709976289488240677),(495,423386195876323335),(496,563017027993051168),(498,1540282755445891079),(500,13826056326),(501,14564253847),(504,1724948480633724960),(505,1013428677710028960),(509,15053020595190753755202),(511,923326993851793540),(512,1144037465621446861),(513,25703596119),(514,932334193106534532),(516,1387177408263913501),(518,140204511518913),(522,23892369461),(524,696373),(525,9076811516241478590662),(526,4686035998005518434333),(527,14027366532),(528,1013431976446238880),(529,106115288719412),(533,9408978994410669113368),(536,38386973832963681350492185),(537,9408852905717812002978),(541,869295344269393972),(542,63473212974266446591045718230008610878),(545,118210453495860),(546,140204243116222),(548,9076757451601916141620),(550,959372835784204340),(552,9408807865323961450646),(557,8117436684477937197204),(559,262472305868950137102397882384),(561,1139534415615606868),(567,16912449632),(570,122113314269300151913193504),(578,116560514154520),(579,57730893782979461194653704),(582,172884213834880817061297311244233092907037),(583,47834460266518),(584,123159665344608),(586,7600954879160136163478),(592,292763115253375001),(595,74356059178275094827614295),(598,9408839394919399473286),(601,1441187618913198097),(602,123709957972125),(603,1787965337627672585),(604,7932987261437885997188),(607,999917878962077846),(610,1387154319325175837),(616,123709488152729),(623,14295441460),(624,1139534415682797773),(625,47832917008437),(626,76471494449240363961098248),(627,101717107015704),(628,936832844864520327),(629,1585336894333091919),(630,65289853400911828973822004),(631,4612172442924828999716),(633,12544263402266236141574),(639,7932928714642998607924),(649,2211045119104011747347490360803356),(650,1139534415213011132),(651,2515281262251981731508037960089628),(652,8302030245798761463872),(654,123709353894071),(667,7969952822025702842516),(668,6896281736338511092681136326983686),(669,135254426984500),(671,1139534415280136349),(680,8782597832933994645623987620806681),(681,196834593726532),(683,140201625485474),(698,119996218165282676551131154),(707,968375087236694163),(712,116561117970485),(713,139103321989303),(714,27984887861),(716,37782068115730203068801032),(720,227),(729,139101979516980),(731,1139528917520195732),(732,37782068115712061126942728),(735,968374533722300469),(736,103367843486942513972305945),(737,1387177408666705956),(738,53332085735449),(739,37782510824066178569412616),(743,1396149973305188390),(745,7181221941),(750,1648386740299874350),(754,1148555360443424943),(755,139654017433774),(757,171156579197067286),(758,14027382918),(762,32038895664264827327799312),(763,1720444884831969359),(768,14497013812),(782,169328817643570),(792,1585320401456832529),(797,5838921753),(798,869295895434543239),(801,450657327019078901515644575798),(804,4563853365),(805,120960709206212),(807,69826370846775),(810,1387177409069375541),(812,9076770979996205965335),(818,519972560685190729869383577904118933987372),(822,1148536115432800413),(823,1333125416642519048),(826,140203706269886),(829,1540278906014343187),(832,23891779661),(834,188022327025683),(835,1823994134176776196),(836,3318039),(839,1878069770264739893),(840,563000536660934709),(841,37783433305411991298613273),(842,14430150840),(843,1769972931565568044),(844,3547445),(846,981900731069595794),(847,3481873),(848,1992356458997280194564),(849,22885023799),(850,315287711734964232),(853,2629913),(855,3514649),(856,3547417),(857,64382089098034530724585524),(858,1842030525603495980),(859,3514653),(860,3579082725450534092808),(863,3547433),(864,3481897),(865,1013428677844189207),(866,3547447),(867,864795044049289269),(868,7896071240446439505981),(869,1783483730447679532),(870,10367642178258853093398),(872,27808430166941764950343688),(873,32038895664264827462058000),(874,108312969494662),(875,14942340130748496445506),(877,1441220604597608465),(878,1787965337157812228),(882,977386678698819648),(887,1491011),(888,1711436584052072507),(889,11437553328486693134374),(890,959348643239198748),(891,135798142197785),(892,4686035998006323896349),(893,115464222261428487545389103),(894,1130504672546816052),(895,229253879136309),(901,3547457),(902,186925366075477),(905,3449161),(906,3481929),(907,3691421721),(909,38387453493361539474243616),(910,139102985756733),(911,14610298737421724516418),(912,80273342496875),(913,954843394345042004),(914,864771401797632064),(918,5839167543),(919,228700566265864),(921,15906414724),(923,188025011920983),(925,238718270189019141),(929,119687567288493311217205314),(932,1143994578694602878),(935,118211795402847),(937,3514721),(938,963850593599782998),(941,1585335794821341216),(942,3449189),(943,3481957),(946,47832312889352),(948,3449191),(949,3481959),(952,7674768878700193783944),(953,4563836978),(957,819735405523927094),(959,684627416702812184),(960,62871005538427247334113413),(961,1008886589873487968),(962,1148557007630123060),(963,657604719426961424),(965,139102919524565),(966,29140413841433),(968,2951794321361308139528),(969,262463238002862224959869075460),(972,12953526324),(974,3137845),(983,123707340300340),(984,1134992872366907445),(989,762603103169254499858438782982),(994,162732083355656),(998,527425932572828993108897931316),(999,1148541614467752086),(1000,846777896961876020),(1003,548888),(1009,122414069709917650558271494),(1012,959382182505422900),(1014,7342596869989313257617),(1018,27984953397),(1026,117660697698390),(1027,1585320400987480096),(1032,262463237744594294381683556356),(1033,1013428677844246688),(1035,1013431976379171014),(1037,19931783221),(1041,999920077985456290),(1042,123709488111668),(1043,56826646987983072070380302455355416580),(1047,103366375022644),(1048,140204243116215),(1049,828757449729155124),(1050,846777897297674292),(1051,103366375276596),(1052,9076626847211917049908),(1053,9334881264244320411700),(1055,100616321007668),(1056,8117526774611486359576),(1058,1148524020133707828),(1060,1139528917520490653),(1061,1013431976714764495),(1066,15089828501747556081668),(1070,869298094524833937),(1079,7969952822025031721012),(1081,19647258416744840498020384),(1084,12987070831177568067609),(1085,968391031027605556),(1088,828760199582089268),(1094,180326417145926),(1099,15090697696477651927065),(1103,14905541226988472623148),(1107,479138676634403133196872564140243677446176),(1109,27716673591),(1111,188022797295698),(1112,1139514621251829812),(1113,9076626847213594787892),(1114,1771058585455820980232),(1115,65288783462737805420044340),(1117,1720444885033271358),(1119,1139534415682822360),(1120,9076770979996205637767),(1121,3416421),(1122,28412966809682178847457288),(1123,169328817659957),(1124,9335025395928627650612),(1126,3383639),(1127,2810185),(1128,23018913830),(1129,51682885287958),(1130,1139516820878950452),(1131,3383607),(1132,1612482187155333152),(1133,2287643992258695602198),(1134,3416445),(1135,37783433305411993916112928),(1136,1135012671898640540),(1137,4612235510914549915680),(1138,140204712501300),(1139,869298094457782324),(1140,1013427028241186973),(1141,140203706269907),(1143,77078097798419906984910900),(1144,423386195876323347),(1145,114859759342613973703311405),(1146,14647106643980540108804),(1147,9335043396580154703924),(1149,9335115471769868869780),(1150,1139516820946174112),(1151,186923151450197),(1152,9408852906269715611798),(1154,3383679),(1157,869295894025084980),(1158,69824827482134),(1159,9408979010358152020020),(1160,140204712845375),(1161,104465886666804),(1163,1441205211435073553),(1164,27716861990),(1165,14429659188),(1167,1724931989905735712),(1168,959367336950997044),(1169,140202833780920),(1170,67102135271651103778979985),(1171,9408636703796895031348),(1172,139102919041076),(1173,27985092644),(1174,188022327238678),(1175,1148519072331612310),(1176,3416405),(1177,35736544026641),(1178,29319919527919614859722784),(1180,1004420928095387712),(1182,869296436532379672),(1183,3449173),(1184,65288783381669163299807284),(1185,196264973246472),(1186,139103322202327),(1187,14093884496543291547703),(1188,139102516387892),(1189,25569378374),(1190,38385793119740276106379296),(1191,1135030266232430748),(1196,1711498158918287452),(1197,16576921686),(1198,38388006895682650913603616),(1199,9371617095063800545304),(1200,262470492037476332793191841836),(1201,14497276088),(1203,959370087072161844),(1205,980563370873363775201135149088),(1206,1139529467276009619),(1208,3416373),(1210,139101979771037),(1212,1148524020133584948),(1214,3579082728199984545824),(1216,67706967008232606685118516),(1217,1531274456545656883),(1218,3514709),(1219,9297843613625530097688),(1222,1711436585126035541),(1223,3383655),(1224,2941285),(1225,1720444883154198590),(1226,140202833780893),(1227,38487470825525),(1231,17114529976),(1235,76472860098353095052304437),(1236,5756068781163868618805),(1237,972894631594598548),(1238,990910679572783251),(1239,209460992057394),(1241,1391681012522254396),(1242,4612235508163488948260),(1244,314474552304843223513463930918),(1245,954864831465685016),(1246,101708449873944),(1247,954864831465701400),(1248,11437553318590417354790),(1249,38388006873149807692054560),(1250,162731278065689),(1253,5152286701149666038394332898271368),(1254,37783433282875301464260644),(1255,314466088827936701284025155613),(1256,1724930340168548422),(1258,2398355985746635202568),(1259,3579091732649788833800),(1260,869295344269394077),(1261,38387896201690914952200230),(1262,10201726985),(1263,3394583752916427022358),(1265,8117540287063797243956),(1267,20669980725),(1269,37783433305410893599178784),(1272,12618144956902162448454),(1273,187472101801992),(1275,11806488200064608370720),(1277,23891312693),(1278,38387896215219308503482400),(1280,3514711),(1281,162731278073894),(1283,11437553318590417379366),(1284,1711437685778513980),(1285,7121271975399509983389),(1286,29319919527907518889558048),(1288,2398355985748044693536),(1290,1013430876934693071),(1291,37783433354935644885319712),(1292,24025636943),(1293,3514697),(1296,1108005919353659542),(1297,7932955736241568268423),(1298,1261090910939324424),(1299,186923151433810),(1304,1261061223655587857),(1305,735403486688466248008510922790),(1307,563000536660975669),(1311,4612235508165166907452),(1314,9372080965826292457557),(1315,15385147558010427047996),(1317,4026982453),(1318,140202431127709),(1320,123625283051928447866822660),(1321,23891640405),(1327,5839167513),(1330,229254349103172),(1332,3579082725447983898632),(1333,936844940499099788),(1335,864776896871931929),(1336,1720444882952634419),(1338,18740379517029239962648584),(1344,119860794851527),(1347,121501739384857),(1351,37782510824070576615923720),(1354,153933775577110),(1355,38388006873149807557795872),(1358,1927609366165815349),(1359,162731277991961),(1361,3579091732647238639624),(1366,7084252354570109820981),(1372,162730942447641),(1374,15101255864),(1375,13826056359),(1376,9334921797192467628192),(1379,1139534415481471191),(1380,135255031455928),(1382,1607853794636169276),(1389,549710667369347237142440755208),(1392,3394583752916427022344),(1395,59378326077448),(1396,38387490355314592152240172),(1403,391858252255903766),(1407,1013431976446255264),(1408,1013428677844271264),(1409,563017029804990493),(1410,1013428677844263072),(1412,9076626847213795205143),(1415,74356059178275094828277920),(1417,869298094524874897),(1418,8781474434586324025489),(1420,9408708773487305965734),(1424,9408947485158948487325),(1429,1139534415213011092),(1430,9408852906269715513494),(1431,180326417072145),(1432,9076667380160534036646),(1433,23891451940),(1434,22884696102),(1440,139101979811997),(1442,549486986986307603),(1444,24025686054),(1447,1148553157863153826),(1448,1387177408264028205),(1449,954848893111279751),(1452,999917878962077875),(1456,869295895434543127),(1457,1720444885033402430),(1458,9297978754048064987190),(1462,32038969451238373051219972),(1465,14647012062339038109700),(1466,169328817643565),(1467,123709555400849),(1468,24025874487),(1471,122060220833942),(1473,38388006895683750760792096),(1474,4685909893919564873760),(1478,12987079838376621506589),(1482,106115690905654),(1485,153935990169617),(1486,495430047562612774),(1488,38387896201692564689485856),(1490,88514981232656),(1493,24025546807),(1500,2213847999418753818632),(1502,1148524020469465248),(1505,74357756449884806372278406),(1508,37480722203628425615786028),(1510,9408979023550479794338),(1518,229256563695693),(1519,140200686092433),(1520,1004420927289540672),(1521,24025161735),(1522,18790744089),(1525,38387453493361538668937248),(1526,869294795519344656),(1528,140200484135007),(1529,8032705751221024315005588545470493),(1530,116560447070262),(1532,210015244607582),(1533,519972560299795235629690440237428496515116),(1534,762603103169277021705336111110),(1535,180325276237849),(1537,117661972742198),(1538,11806488233050628382752),(1539,195721458753581),(1542,3209972179399069605907),(1543,154484605239304),(1544,216192575000985608),(1545,216192575470772232),(1548,14429913241),(1550,1720444885033402462),(1552,623989487689483388551901184148),(1553,1148557009711014095),(1555,140204712763580),(1556,932341890627543180),(1559,1819512527936503857),(1562,292766964349378585),(1564,1585320401456799761),(1565,436900847075721241),(1567,2398355979149968146440),(1568,1148524020469530800),(1569,5608377720134768689176),(1571,120960709206164),(1572,38387453479834795660148768),(1575,2951785314162053398536),(1576,180324604780549),(1578,37387086626824),(1583,226501543010312),(1586,1148536116775346326),(1587,972894631594459268),(1588,76170591772475986719899784),(1592,855785096551391255),(1595,8043753310768959438996),(1598,1139529467276435661),(1599,869298094525046944),(1600,139104999669933),(1602,122408425186410819356295234),(1604,4612235508164025917485),(1608,119688342092277903713206338),(1611,9408965512753543962758),(1616,3579091736498750619656),(1617,68010047175511386971357332),(1618,23892697156),(1624,74356907868128918732193926),(1625,9076770979996205498502),(1629,66796730625444760787353622),(1631,7969822190145161560199),(1633,7969961814928219381908),(1641,9076770979996407218326),(1642,27716673574),(1643,292763114783580168),(1645,22817767509),(1646,188022797295638),(1648,37480722203628425615786021),(1649,495447641896304662),(1652,77077212183564285625335970),(1653,24025874519),(1654,712789),(1658,226504764604424),(1661,7969961830873688367239),(1663,140204511576254),(1665,990910679573217413),(1669,7674764377299790995598),(1670,7563957791726800871560),(1673,140202632265903),(1674,140202162692249),(1675,140202833731774),(1676,11806353092076257116189),(1677,990910129816969369),(1678,1139540462862344349),(1680,140203706294335),(1681,17114456254),(1683,23891304501),(1684,140204713099439),(1685,15053034108739421585474),(1686,119688268305299409180672066),(1688,196266852524068),(1691,9076770979996205965462),(1692,968379483134885942),(1694,549484238542905394),(1701,972894631594926228),(1702,51683221233749),(1703,140202632405182),(1704,24026931270),(1706,14093884498192558989367),(1709,74357129233564152391909510),(1711,1107989974287311011),(1713,9408852906269715611783),(1715,169328347856901),(1716,7932955736241568268438),(1717,999917878962151559),(1718,122060220833927),(1727,74357129229057803783684231),(1729,1139528917520195737),(1731,139102986592444),(1732,139101979516989),(1733,1130525566757953671),(1740,135254225911961),(1745,14295687321),(1747,1148518522240155798),(1761,981897982155882520),(1765,119311306506264),(1771,140202833797304),(1773,1148538315932745878),(1774,14905446628856175190060),(1776,74355948497810652570304599),(1777,7010555477762455486575),(1781,2576128491667288936085707345477676),(1782,169328817692725),(1784,119302783664152),(1788,1008926177124515936),(1789,32039855016569794759639046),(1790,122113314174702019078783005),(1792,139104060407987),(1795,3691421744),(1797,162731278073864),(1800,47832447205398),(1803,6174728277),(1805,15089914069593136472110),(1806,1860056471401324606),(1807,1445725305683238974),(1808,32038969428724223540781060),(1809,563003285440045109),(1813,14610393324560650289196),(1815,140204511600823),(1818,17114579119),(1819,1148519072331612183),(1820,140200551743650),(1823,229260187877458),(1826,105015642783906),(1830,869294794445946934),(1832,1008906931979452512),(1833,1013415480079679516),(1839,3691421718),(1840,21103644603738430964414112925221240876),(1846,47834259185671),(1847,626468994619299969282652512413),(1850,1148557008100360354),(1851,360326455244300296),(1855,5839167510),(1857,572024230267830310),(1858,609126650177158998776142250116),(1859,1612340899239739415),(1860,2213857015963857395734),(1861,1585320400316006429),(1862,2150098845719631841347876782391300),(1863,1139531664957227170),(1866,24025686071),(1868,1139527816666431645),(1869,6493961058811382956168),(1870,7248207925),(1872,5839167541),(1873,17114833103),(1877,139101106339892),(1882,2916357),(1885,238048294379556),(1886,229265154736181),(1888,1148557006153965730),(1889,124830667502057676084068439),(1892,58337386136381010359820311),(1893,1107991623554752675),(1894,17114456257),(1895,47834460512281),(1896,1139548159376588957),(1897,1441187618577834016),(1898,4161200181),(1899,69823350890549),(1900,38386863053417298511839264),(1903,7748194942240622480035473927970860),(1904,572010484829003831),(1905,67102135271651103980306574),(1906,135254427230361),(1907,14497013913),(1909,123709823844559),(1910,972878135564640392),(1914,1013430876397346969),(1919,139103322153144),(1921,1130507972356915350),(1923,702645111263600673),(1925,123709823844497),(1927,14497095863),(1929,9335043322354260451336),(1935,1107986675685154966),(1938,422001312409900259675027994226010085179396),(1939,14905446628856040898589),(1942,23891189765),(1945,162732083281937),(1947,188022797295683),(1951,139103322153113),(1954,959372284014362678),(1957,950363987329343654),(1959,1139541561568633005),(1960,7084369465202650300469),(1962,15905251381),(1963,959372278041591832),(1969,5756068777312087449624),(1973,869299194036617249),(1974,123314344747334449559617602),(1977,180325745983513),(1981,46525129951315658936051424686912978950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756142 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10aa033c0130d39 0x15bc6b540918372 0x3be30c88308153 0x2ea07ac55f0301) (w 0x68402940bb81ce 0x39e0df81f680a7 0x14ea085c61706f9 0x11ac3b8411f89b6)) (q (w 0x4b63088bcc8243 0x3aa097c1a70481 0x1c3c040eb8c2a 0x52e2ed81ec8283) (w 0x87a0a7c5470391 0xc5414641518496 0x586061816482a7 0x1c20b2c61f192d))) (q (q (w 0x18a437d40718a02 0x5c60c7817082cf 0x28a0b9c20f0431 0xc5409a40a388fe) (w 0x5fe5fc8664826b 0x6065a489911665 0x1d543c182fd0e45 0x7c26984db09b2)) (q (w 0x184c07484c2837b 0x3f40d183bb077a 0x74436e41bf837a 0x6045a28e6d1a5a) (w 0x6fc3aa84731c2e 0xec431481af0bb2 0x1fa4391801f0e42 0x3f40d183bd00aa)))) (q (q (q (w 0x6060f480870e4a 0x1e0a0d7c6110a75 0x1dec70b87af0a02 0x1d240df81810eaa) (w 0x7c3f48723035e 0x3f40d183bd00aa 0x36643914181837a 0x185417287551d42)) (q (w 0x68c525877b0596 0x7c18a81bd01fa 0x60604387250302 0xf1c529825b0dfd) (w 0x2a5a0d1c8c31262 0x1c5c3bd41bd862a 0x18c54787251e1e 0x3244748783039e))) (q (q (w 0x15400f84cb0466 0x1c8c23e81810efe 0x301c2fa40c98832 0x1dea0dfc2050402) (w 0x6043bf851d0c76 0x12820e0c0c90eaa 0x1dfc00a81c3839e 0x7260e087250302)) (q (w 0x38845b6862d1a79 0x1c4439c867b18a2 0xebc13483dd0eca 0x23a423880630b2a) (w 0x3243aa87210762 0x704392801f062a 0x1540e481810efe 0x27641718f1e8383))))) (q (q (q (q (w 0x1dec06781910c2a 0x6043bf85c10962 0x65a0e4c54907ba 0xe541d6830505c6) (w 0x1e1c1a9827b034e 0x1d2c3d38c391176 0x540e488cd1402 0x7c31485490d26)) (q (w 0x3243aa81810efe 0x26a429e8338832f 0xb3c7a583ff069e 0xb8c07781e11abe) (w 0x18ec3bd8b950eca 0x65c3a4861100c6 0x1dfc00f863f0e4a 0x1e0c06487550302))) (q (q (w 0x172c27741978382 0x1d940a783fb1c42 0xf7403183510b8e 0x73c02b8c0d0252) (w 0x1c841d88189062a 0x7043c180c90eaa 0x7c0cb81810efe 0x2c24116407f80fe)) (q (w 0xb7c1e38e7f0253 0x18ec3bd828f0c2a 0xf740c0877f00fe 0x60431d877e832f) (w 0x3b0c2a4824c834f 0x1ae43538459131e 0x53c1de87cd0212 0xe240c4821106a2)))) (q (q (q (w 0x7c31f80550762 0x18545648783051e 0x1c8c16f806307ba 0x1fc0d3877b032e) (w 0x2ba20e0c1810efe 0xd444718b8305e2 0xf742a481b512ba 0x21140ad82f68393)) (q (w 0x189c58181c90e92 0x10ec0be85090c1e 0x11347658015077a 0x7c1d881c10e4a) (w 0x2b243c1828f077e 0x1dec30a807f05be 0x1dfc0cb8723034e 0x2af404b40158302))) (q (q (w 0x6043bf875505be 0x240204bc01500fe 0x2a5c3a4855d03ae 0x1bd4278831b02f6) (w 0x7c23e82330c96 0x209439284cf00aa 0x25c3bd85c50f06 0x543aa81810efe)) (q (w 0x6dc3c3405580fe 0x1c942678177030a 0x1dfc2e28783104a 0x1fc00a87550302) (w 0xf5c26786c2832f 0x15439183c7045a 0x543aa85c50f06 0x25c3bd81e900fe)))))) (q (q (q (q (q (w 0x291a0d3c1810efe 0x1aa41c5826b00e2 0x41c62788b514ea 0x8b41ed8197034e) (w 0x18c02a8723078e 0x7a43c188250e4a 0x1d5404b877b0b8a 0x7c39083b1002a)) (q (w 0x5603f81810efe 0x7e30580c10355 0x38e40b1834100f5 0xc0a02ac0c102b2) (w 0x30441986fd0bca 0x18d419f8ed080f7 0x3c004801480ff 0x2c140ec80098026))) (q (q (w 0x2852009c4cf0842 0x157c4434097899e 0x60666e884e82c7 0x11f46698d370929) (w 0x164c3e941978c36 0x6ae76b82f2834f 0x3320dbc2850541 0x15c45bf40cd8b5a)) (q (w 0x28606180a08383 0x33c07c8e5f10a1 0x15469141c98382 0x3140e0882118ce) (w 0x7244f185331bf2 0x65a02ac10b08fa 0x3ac00a40ed81da 0x2eaa0cbc60d0902)))) (q (q (q (w 0x72636c81c1931e 0x267a0ebccb119a5 0x18436941ed8f32 0x3a7440d82010462) (w 0x7a40e78a4b1c0e 0x7e61ba839e83ef 0x81629d80bf04bd 0x2fc08981971355)) (q (w 0x3a1467d8014832f 0x31c016883e8423 0x85e1778962805b 0xcc2042c46b0109) (w 0x109c14d83331c02 0x1d463383d3084a 0x1d623e800b0006 0x16dc4b680c30029))) (q (q (w 0x75e23e81d68187 0x32cc020c04119a5 0xcd210cc61308fa 0xf40204027804e) (w 0xb4c12b81f4807b 0x10614b80f30b0e 0x280a079cda30921 0x292c1c5876f0d7e)) (q (w 0x87e0f484e31d2a 0x368c11ac4191111 0x21c431821f10a2 0x1fec05b8838846f) (w 0x385c73f850f019e 0x5346d188a11112 0x8dc17586111042 0x222426c81ae8483))))) (q (q (q (q (w 0x8dc12088510e5a 0x18544108448846f 0x1f02120c4a50922 0x5dc0ca804d0746) (w 0x3842091c123024a 0x2fc09180cf125a 0x2344676888909b2 0xbac120885103d2)) (q (w 0x228c1ee808710c6 0x104c22f4123846e 0x87c0798850832b 0x129404388630246) (w 0x48e1878dec81e7 0x9a46178ddd0b9d 0xd742ed8b62846f 0x17340e985a68483))) (q (q (w 0x92e18f85cd159a 0x29212bc54907c9 0x154c67040a58c2e 0x347212dca530b52) (w 0x9f42fc425f8b92 0x13ca137c5e71e9e 0x358c6ad41ef83de 0x1dba13cc6170aba)) (q (w 0x1064447427b9d76 0xa2e31d885684fb 0x17e2146c4610011 0x2214bc4670baa) (w 0x2c14004429d87e6 0x67c150c813043a 0x132415042a58992 0x11e46b388268543)))) (q (q (q (w 0x22165c8af0bfe 0x1674169c21d0ac6 0x3cc44942dd87e6 0xbb670d83fa85cf) (w 0x19d43048d8b1785 0x1f4a178c6170ce6 0x90a17dc1890046 0x138400442438696)) (q (w 0x345c22280088607 0x1c00680148643 0x15c417840078022 0x69c3f2400d86ee) (w 0x69e2b380088023 0x2142173c2e70fbd 0x119c00443299c46 0xcd61ac80088663))) (q (q (w 0x5c2148c291055d 0x1f4a0b8c56b0266 0x1fba0dcc8470372 0x1974423826d1642) (w 0x22fc181426d8c2e 0xabe2ae86171846 0x345c33986390011 0x2732181c55d0c2e)) (q (w 0x175c6904339862a 0x18c15d82ca867f 0xb2e07b8d7e8577 0x131a1a0c51f0011) (w 0xfa2023cabf008e 0x4da024c1ad0092 0xfac1f481750016 0x360c3fd4137835a))))))) (q (q (q (q (q (q (w 0x5d618a83131142 0x221a5c3151559 0x1143da435988ca 0x1ac538404590ae) (w 0x15bc771406b84fe 0x3e423280830032 0xfea1bdc007031e 0x151422c857d0362)) (q (w 0x1c2c34c831086fb 0x115c2ec8bea8623 0x1dbc46c438b8a96 0x1174551439f8eae) (w 0x1c2b88e748757 0x26a414d81d68763 0x73c69889fa8773 0xc540c483a48777))) (q (q (w 0x18240238f02874b 0x3e46918673095a 0xeea023c6130706 0xef618a864b0782) (w 0xef42428a4b06d5 0x18fc2808315074a 0x1ac418c43a589e2 0xec444843bf8e16)) (q (w 0x19ac45643d5911e 0x9fc4ba860f1ad2 0xf4c1dd8773060a 0xbbc07d88c10b42) (w 0x1a541e080b90192 0x132c6238d03135a 0xf5423e88230c96 0x1aa1f2c0070c26)))) (q (q (q (w 0x3ec4608759120a 0x32442b877313f6 0x26b40d585410782 0x208c32584cb1a06) (w 0x184c44787e508fa 0x1d410b40fb800e 0x6245f243e98186 0xf9407d8ebd0d52)) (q (w 0xfae2788389074a 0x1f6a061c0750185 0x1c2528df107d2 0xe241f280fb07d6) (w 0x281a07dc3a509e2 0x3af442686e703d2 0x3ec68d888f0222 0xe94278838907ca))) (q (q (w 0x1c26580c281f7 0x311c68183b88187 0xe96309847d0996 0xee614081e9139d) (w 0xe943ed81c30fed 0x3d441dd41c389e2 0xf9632583c10c92 0x1fdc4df83131495)) (q (w 0xe244b18ee707ca 0x3ec0e184d301fa 0x15c402340fb89e2 0x3ea0e1c2ef008f) (w 0x51c28a40fb8832 0xeea0a3cb2b0542 0x340c1e083d31b12 0xfa623e864b0996))))) (q (q (q (q (w 0x25c004816309c1 0xfa444481d9099e 0xfae07d84f1094a 0x76400484670375) (w 0xef444484cf012e 0xcc60ec83308377 0x11ba1dec0971dea 0x13c41f581bb8376)) (q (w 0x1021f5c41901f6 0x8fa005c6130016 0x194c363842f0c6e 0x174423382870782) (w 0x251404b80090776 0x1fdc1898389000e 0x58c2cb4041874a 0x25c0ec800908ce))) (q (q (w 0xe9444484cf094a 0x179c192829682c7 0x1b1c13786370442 0x174423382870ca6) (w 0x25141d880970012 0x212c198423f800e 0x133c14bc55d0b2e 0x13c420c81628663)) (q (w 0xeea0b1c3eb01f6 0x222432583c102ea 0x24233822887d7 0x134c114c09703b2) (w 0x13c40b1841907d6 0x285400440fb81f6 0x12720b1c4e1158e 0x30c10b4385870a)))) (q (q (q (w 0x3d5442643eb90be 0xfac7878d1d1092 0x1fda1f6c0fb09e2 0xfb627883ed074a) (w 0xa043c643ef8832 0x22243ed884d02fa 0x1644787841907f3 0x13c41f78139074a)) (q (w 0x2d4416143ef81f6 0x2414091806b0cc2 0xfd438c870f0d32 0x1f541eb862900c6) (w 0x33ec431885b10d2 0x192c1e08f0f0972 0xe944d680c91182 0x11f430984f11a06))) (q (q (w 0x1924423406b800e 0x265c42b43fd8782 0xeec3208ae687ff 0x334c1eb83ff13ba) (w 0xff41e9812101ee 0xf04064803d00d6 0x192c68183a5135a 0x150430984f108fa)) (q (w 0x3c3c179884c807b 0x3ec01e885f0fb6 0x1404434403d87de 0x106401e406b90c6) (w 0x32676a884c807b 0x2d0403f856f0011 0x18c0be8f1280ff 0x1fc20c8df10fee)))))) (q (q (q (q (q (w 0x8d427884a50996 0xf426580fb0b22 0x1ae035885e80ff 0x4bc0bb83ab0f79) (w 0x6ac1b582e313b2 0x15042528df100c6 0x48600384cb060e 0x132c090850104f9)) (q (w 0x132c03f806b046a 0xfb201ec0fb007a 0x3ec2c88f0f07f2 0x13c401e88230832) (w 0x3c3c1b5407f800e 0x1ac44487db05e6 0xf4411807f01f6 0x1fe20c800709e2))) (q (q (w 0x5dc1d383051771 0x21341718ac106da 0x37c403181cf05e6 0x3a3c20c800704e2) (w 0x208c07d84a50b22 0x1c03f84f1007a 0x7fe0f481fe8243 0xbcc1b582e3069d)) (q (w 0x1ac6f88889060e 0x1aa2138c419000e 0x9c20d1c1090346 0xf4411807f0242) (w 0x1c07d84f1094a 0x3a7438e8a4a807b 0x4864c387da80ff 0xe92138c31f16e9)))) (q (q (q (w 0x18fc20c83d507d2 0x18c4a1436d89e2 0x2f8441143ab93f6 0xf5600384f100d6) (w 0x1dca1f4c64910b1 0x17e4334860f04fe 0x1ccc20f83e9169e 0x184c32583c10b42)) (q (w 0x13c44118d031e1e 0xfa6003847d0996 0xc1a1f6ca451121 0xfa400383ed0cda) (w 0xf407d836d07aa 0x132c02a83a4860f 0x27740bb81a286db 0x1f7c171812f1416))) (q (q (w 0x124263412f800e 0x15c41bb84510c12 0xb140678191081a 0x214414081e900c6) (w 0x1fec3ef8613025e 0x11bc1b688890a1e 0xc1c43188a30762 0xf607d84f1007a)) (q (w 0x12622b891f0bed 0x230c36085c3037d 0x4be35486ad12e2 0x16420d1c0070cd9) (w 0xa1c2e8823f1cde 0x76400484670b3e 0x8a204bc4cf012e 0xf6278803d099e))))) (q (q (q (q (w 0x217c60c82e507c9 0x218c27887f10a06 0x6fe01e808701f6 0x1ac773807f108d) (w 0x134c27881bf1a36 0x6fe07d803d010e 0x292c114cf4510bd 0x8fc044834b0a1e)) (q (w 0xef404384f10fe2 0x13c407d803d037e 0x3ee4d988c6807b 0x6fe29985210011) (w 0xa1e187831f0d95 0x1d3400d8931013d 0x91c22c82ec8037 0xe4c4fb858b09d6))) (q (q (w 0x1c243ab8a071326 0x1abc35888d7120a 0x27e1ad81890d4e 0x32443a984590b15) (w 0xe4c5068b730e12 0x3fe1ad818901fe 0x1d5c2c282450b15 0x1abc35888dd0e12)) (q (w 0x27144b042458d52 0x1d5c13881230eb6 0x1ab435889710d82 0x4242a2854b0d52) (w 0x4ba091c0631876 0x1c2c1be412f839e 0x27ac46f879b08ae 0x91e18a86291412)))) (q (q (q (w 0x186c1bd8a210011 0xbb62b68d4e84e3 0xafe30d855f057d 0xdca110c0070441) (w 0x1c10d4307800e 0xcae003832a8437 0x2c4a1b6c0070875 0x1c4584373800e)) (q (w 0xec6003840486f7 0xbda1dec0070f09 0x1c47742f7800e 0xf9600386b287ab) (w 0x2b0213bc00704ed 0x1c67443e9800e 0xfbe003892687db 0x243a105c0070415))) (q (q (w 0x1c1b343f9800e 0xff60038e4486cf 0x2492199c0070665 0x1c76043ff800e) (w 0x101e0038e98880b 0x532096c0070259 0x1c5a7414d800e 0x103e00388228817)) (q (w 0xc9220bc00713b1 0x1c1a74325800e 0x107e003845a869f 0xd2210c0070865) (w 0x1c0514035800e 0xb3600382cc8147 0x432212c0071215 0x1c47e410d800e)))))))) (q (q (q (q (q (q (q (w 0x9560038254884f 0xe8213ac00704e9 0x1c2ab43a1800e 0x28600380a08857) (w 0x1d2108c0070421 0x1c0524075800e 0x1ee003807a814b 0x9b20b8c00702e1)) (q (w 0x38841014007800e 0x116445385a484db 0x25f4112875f0e9a 0xf1c0e987311262) (w 0x7ba0e9c2e919b6 0x7be1ad8a070716 0x7bc08480510035 0x1d3436286b11262))) (q (q (w 0x62419d858b0eae 0x7940a882028037 0x546355837c80a3 0x16120f7c9f30925) (w 0x40c3a680cf0e9e 0x2a41d841038d1e 0xc5431480fa8153 0xcee088884c81f7)) (q (w 0x134458088131501 0xb8c42b437d8332 0xf2c0ea43b190d2 0x20c685823283ab) (w 0xe7420780a102de 0x196400440a19272 0x1fc3c585311cbe 0x11f430987170fca)))) (q (q (q (w 0x52c0fb416f8996 0x1f9c5258629061e 0x5bc74e85bb0e2e 0x10640d5889082df) (w 0x7dc1e187da83ef 0x2db4156416f82de 0xc3418e8285019e 0x2ee43c68d370796)) (q (w 0x14c40be80090756 0x21241d2878b0fde 0x11f425282090c26 0x73c3e980630dde) (w 0x334a142c4cb1e1e 0x41418380cf0fda 0x1ed45f6812f072a 0x26d40bb8187060a))) (q (q (w 0x1bbc25282090246 0x10743f7862900c6 0x216414283b1039e 0x132c78786950fa6) (w 0x4be0b78613007a 0x1ab471086c1153d 0x4243c683cb044e 0x73c1d58bb91826)) (q (w 0xfa40bb822780c6 0x1064436827d050b 0x10741a787f6855b 0x213444882e3055a) (w 0xab610481cf0832 0xab4186c2e90fb5 0x12940b7812f039e 0x1cd4279412f807a))))) (q (q (q (q (w 0x1f7c17988a282df 0x132c78782a510a2 0x213417182be854b 0x7dc11a8419099e) (w 0x10643ed41f7854a 0x4bc15281f7055b 0x216c5378226825f 0x86404241f790ca)) (q (w 0x34e43db8cb30142 0x15dc3098177030e 0x21a409184cb08fa 0xf40d581f707d6) (w 0x1f54435886510b6 0x2862658489025e 0x32cc10c808504e1 0x61c5378d390f6e))) (q (q (w 0x132c23e861302ee 0x2842c840858572 0x149c04b40a1825e 0x2dfc3578a24812f) (w 0x48e204858d0dc2 0x1f540bb87f1074a 0x183c1808a228357 0x2c43b988c104fe)) (q (w 0x14a44748a150782 0xbbc04b846f0356 0x1a540e7847d0542 0x218c0ec85a10b22) (w 0x1f5403180a10dca 0x25e30984a5025e 0x28604b84cb0019 0x101467f8c27034d)))) (q (q (q (w 0x2961538633014a 0x182431c8137098d 0x3420683770426 0x68c01a85711d9a) (w 0x7a416280cf0c26 0x2132006c0630502 0x1e02380070546 0x1a058c4191099)) (q (w 0x1e052827d001a 0x1f6c006c1cf05d1 0x25c01e80a1000e 0xbb41648c64800f) (w 0x21411340a18d2a 0xbbc050827910c6 0x164423e84cb0d2a 0x1c3ea885b10ca))) (q (q (w 0x15040374007812e 0x1645bf80ff0d0e 0x236c08480cf01a2 0x22b4452835b013e) (w 0x1be140818903ce 0x21618a82450205 0x3db2037c18900de 0x6c5c2838b112e)) (q (w 0x22b4452835b013e 0xae43778189111e 0x30ec0a881088037 0x25e22b80630312) (w 0xed446f865f1295 0x91c31489c31412 0x25c534409f862a 0x21fc050c0630312)))))) (q (q (q (q (q (w 0x215a052c189013e 0x62404286ef00de 0x74c445406f8dde 0x6240de801a810b) (w 0x213419488568037 0x40e2a2896081ff 0x85c03a80f903ad 0x1c26583890c26)) (q (w 0xf4443f809680eb 0xf403785bf013e 0x132c23e81890c26 0x89a037c00700ea) (w 0x62403788831152 0x214050406f800e 0x18fc0c4803d0dde 0x28420c886c810b))) (q (q (w 0x1bc01e80850b7e 0x8240524085800e 0x1c25280850036 0x224200dc06f007a) (w 0x1bc00d80858832 0x10629380408037 0x102037c0c30ff5 0x335c0378041828e)) (q (w 0xe2426582170912 0xbbc564885080df 0x3ad46938b6c812f 0x2a7c3e285c3036e) (w 0x1afc34c875d039e 0x3ec3cd87950412 0x1bc23783151412 0x1be01e84a500c6)))) (q (q (q (w 0x1a020c4890081 0x6ea037c01b00de 0x200a04fc4890a52 0x11bc04f83a50246) (w 0xa8402081cf02ee 0x1c03788a300c6 0x14fc3fb40418036 0x2c140ce87bc80df)) (q (w 0x8fc1d7846304d6 0x106403781390626 0xe240318235099e 0x28dc5bb87bc80df) (w 0x1c2c2598235099e 0x11bc18a8a090f36 0x6c020808500de 0x26d200dc007007a))) (q (q (w 0x1d43f283150c52 0x1c00d81cf0fce 0x6c0e7830d007a 0x70c34a401b807a) (w 0x1a6479240418712 0x1be39a80d10d8a 0x3a2450880d11d19 0x223c39d83150502)) (q (w 0x62414081e71116 0x1cec03789de80eb 0x388c45283c719b6 0x1be0c4828103ce) (w 0x1bc03a82230069 0x1be2bb86ef01fe 0x10420c89110191 0x6c02380070036))))) (q (q (q (q (w 0x1d4023806e80eb 0xf4003801b0082 0x14b4216824280df 0x17c4001800f03be) (w 0x23ac0b285e90bbe 0xb244808b2d0c12 0x189415782ef0842 0x764198855d05e2)) (q (w 0x1040378235099e 0x6c00383890c26 0x1bc02082ac80df 0x1fa003c0070036) (w 0x72414f401b81c2 0xa0400d88690696 0x3bb40af80ec8037 0x6c423804185ca))) (q (q (w 0x24e41eb8d4b0172 0x334c0eb82191a6e 0x134c309847d16fe 0x217a00dc0e9010e) (w 0x36043801b001a 0x10a4363809304dd 0x31f408b849b0cb6 0x21c31280e10ba2)) (q (w 0x200200dcd4b0172 0x1be45688570772 0x4fc235806d09d1 0x1b63f787b50306) (w 0x245c03681c90ca9 0x1a3c54e87030d6e 0x6c02087b100de 0x6b40078d4b0172)))) (q (q (q (w 0x75c10c8d3707ae 0x184c23e8b7f19a6 0x23c074800d09a6 0x10676b80b0801f) (w 0x10444883c310b1 0x184c772800f001a 0x134c1be400d89a6 0x73c4da400f811e)) (q (w 0x6b400d846f0c52 0x8640ba8d3701ea 0x11f45bf8cd303ae 0x228c07484d30c26) (w 0x21c006800f10c6 0x3b9c1e188508037 0x3c00d888909a6 0x6e68a800d801a))) (q (q (w 0xbc41eb835303f1 0x134c0068571069a 0x3420c833a801b 0x1e01e80070036) (w 0x12c2006ce3f0e71 0x61c73b401b82da 0x46c15d403d88ba 0x237446687150eae)) (q (w 0x1a9c35686b112e2 0x131445740418d52 0x1aa43538971119a 0xc4444f8e1c80db) (w 0x12dc5f987570e96 0x152403681090fc6 0x32c06980d70312 0x16409a810880db))))))) (q (q (q (q (q (q (w 0x14141fd834910aa 0x18a42a4895d0092 0x30ea02cc3150312 0xefc3a0406f8a2e) (w 0x275c069806f0e6e 0x33b42a483df118a 0x624031814f07ba 0x233426284aa80eb)) (q (w 0x1fe35486a712e2 0xe5c695822b0d69 0x28243228241180a 0x1abc46e89050e12) (w 0x21631486a90d4e 0x18641c184b50641 0x2334496829e811f 0x41435486a712e2))) (q (q (w 0x282428986448127 0x25c45fe409f8c52 0xd7418a81090d52 0x1e4a050c3df1742) (w 0xc5405040a586ae 0x165435440a18c52 0x28c2061c105062a 0x33d2064c4b30d56)) (q (w 0x117403083dd1156 0x3864e8866081a3 0x2ef476681bf083d 0x152470f8d1881db) (w 0x3fe22e8ca081f7 0x30bc439410580c2 0x37c3508689039a 0x37e0f585ff08f6)))) (q (q (q (w 0x3a2c5c6880707f5 0x60c380874b0362 0x46e1bf89ca822f 0x24d2091c18b0209) (w 0x4be0c185090352 0xea209ac8f51a59 0x1cdc6fd413787ba 0x11cc59a88d10916)) (q (w 0x1594047413f87ba 0x8e4429806c811f 0x368c08841478dde 0x18c087872e8223) (w 0x73402b410f82fa 0x1f84043886480af 0x21ac04387e682a3 0x1f94043886882bf))) (q (q (w 0x1f6c043885e82db 0x21c0d2801082eb 0x1f72008c57708de 0x26444c41a3802e) (w 0x18ec7878c02834b 0x69e04381a509ba 0x6a628284590d71 0x32841a8809d1ed9)) (q (w 0x1c3c5ff409d80c6 0x20140ff80b48357 0x1c44a886113ce 0x213a05ac2b90dde) (w 0x1f4a0d6c8610a3a 0x27a0d8c0870a3a 0xcec3ed41b791ba 0x6f61a787f88377))))) (q (q (q (q (w 0x6f2024c54b0091 0x218440281a5021e 0x2d40d6410f800e 0x221c087889309aa) (w 0x62411340b5800e 0x1c05a889510e2 0x11b40ce82dc821f 0x165438184b30f7e)) (q (w 0x2d40d2831509aa 0x1c443810f1126 0x122400382f8816b 0x9b414f40b5816a) (w 0x1ab40e389710d82 0x2e6c49980570d52 0x43e031818504d6 0x3a8c69480650665))) (q (q (w 0x3bac14e40658c22 0x55e294819302ae 0x15043da807f1735 0x1fe2cf8597033a) (w 0xd5c35483111ef5 0x270c347879b06ba 0x28a0d6c3151412 0xa6c23380090ab2)) (q (w 0x13c424e8eeb00fe 0x32c06980d7035a 0x214c37780fd07ba 0x16203fc1570fde) (w 0x89a02cc3dd06a2 0x2d431d88530dde 0x300c20387ee8147 0x32e0be863b108e)))) (q (q (q (w 0x11542bf89590bf1 0x1cf446e871517fe 0x15fc32341578e72 0x1a6438a879b17fe) (w 0x359a0d6c29f0dbe 0xd8c36e8e1d0db2 0x6b4187831f050e 0x22bc34285ff035b)) (q (w 0x175c2ed815704ae 0x6d4423885317da 0xa2c314863b07ba 0x1c05181870196) (w 0x6f605a85490dde 0x300c26a89a71dfd 0x1c31d884710a2 0x39342ce41c3816a))) (q (q (w 0x21342a0845509aa 0x18c24788c50f22 0x71e31d885107ba 0x8741698aff0011) (w 0x34b20e4c4d507e6 0x24c44c788ff1432 0xf2435486a70dba 0x213407181091cee)) (q (w 0x34c06b8ec90392 0xf7403186ef038e 0x2d431d885110a6 0x71e0bb81c881c7) (w 0x211c42880e317ea 0x2d40e1828b0c76 0x16403a40e3837a 0x6240a3843110a6)))))) (q (q (q (q (q (w 0x3bfc42641478dde 0x6f64288ced08de 0x2b24301860500fd 0x18ec0de885109aa) (w 0x38c1c482ef028e 0x1c203fc0b501fa 0x1a4473b80a10a9e 0x1bbc03f884d021e)) (q (w 0xc5442983dd00c6 0xbbc0a3863b037a 0x38c05a80fd0712 0x1c40e380b080e3) (w 0x2d40a3863b10a2 0xd3c3f7407181c6 0x11ac535832a80ff 0x1ed43f78bdf00f2))) (q (q (w 0x28c0bb818702fa 0x184476684450012 0x18ec4238859172a 0x722051c071016a) (w 0x1bbc0e3825d1d92 0x18ec42380b110a2 0x2d405181c30516 0x89a051c06300e2)) (q (w 0x1bbc0c4863b10a6 0x2c2071c0a3016a 0x18ec42c8611012e 0x3f4051838901c6) (w 0x722038c071016a 0xe6c64040978326 0xb54167860b06ce 0x2314067876503c2)))) (q (q (q (w 0x185417183e902ee 0x2d41ee806300e2 0x1cdc317800c8147 0x33c03782d908f2) (w 0x18c0a788c51942 0x1d9a006c54907ba 0x2c542eb85af1d7a 0x61c3db806f84e6)) (q (w 0x784199837f001a 0x7dc3b281390a6a 0x18fc051885b10ca 0x18c24480710c2a) (w 0x3605a854907ba 0xf742a48b611189 0x28e031876503c2 0x5f420b81f30f59))) (q (q (w 0xb8c0518177030e 0x2342051c0b500e2 0x17fc16c89f103c2 0x176c0d640b184fe) (w 0x176404e80d701a6 0xf743148041036a 0xc940ab40e38a92 0x17fc05889f106f2)) (q (w 0xae400d80cf01c6 0x6d42ec809d0bae 0x15241ee86290082 0x176404e81870f6e) (w 0x21a431481b50082 0x34051885b10ca 0xf7403886150a92 0x21d4142400d816a))))) (q (q (q (q (w 0x1c42c982e3113a 0x21d444e82268037 0xc145b080928083 0x784020817718fe) (w 0x1c428e82e30eca 0x1060068063016a 0x71c432885b044d 0x36006804110c6)) (q (w 0x3dca020c06d00e9 0x1b61d983b7119e 0x1d62de840317f1 0x1b403a80590081) (w 0x1b5a020c1890a92 0x1c247b984750826 0x41c35686af0e2a 0x15341ee80630f22))) (q (q (w 0x2944ea40598a9e 0x18c1898c3500ae 0x276235800880db 0x2ec29a806f0665) (w 0x7240bd80fd0ff6 0x89c0bb876503c2 0x10403183dd00e2 0x1c0a037c0b5001a)) (q (w 0x35c18c806d036e 0x153c02c808501a6 0x28418a80410a9a 0x6545ff405980c6) (w 0x27c3ca87131ee6 0x1b61ee854d0a9e 0x22bc04f85ff135d 0x1eea04fc3150e6e)))) (q (q (q (w 0x54c3d3866f02ce 0x280438586bf0d32 0x28618a87410e72 0x176414f879d1839) (w 0x284457809f0bfe 0xc54020806301ae 0x61403680c302f6 0x11bc18a805902f6)) (q (w 0x104031848900de 0x1c42006c0b5001a 0x2d41d98f730fea 0x1042e9800c8083) (w 0x722006c0b507ba 0x106402f4059833a 0x36006800700e2 0x153c2ec83e301c1))) (q (q (w 0x1be0be822680db 0x21ac43480650fe1 0x1d94638809280cb 0x2d45ca82e300c6) (w 0x27e00680710572 0x286006806f00ca 0x5f403282e318fd 0x284182822702ee)) (q (w 0x882032c071001a 0xf0416c807d052a 0x29ac3b283bb03c2 0x240df846b00f2) (w 0x3bc1c18d23174a 0x27c43587b70fe2 0x185401e8093019e 0xf74031800d00e2))))))))) (q (q (q (q (q (q (q (q (w 0x9dc7b5407d816a 0xb44067829504ba 0xae41718b95059e 0x1bc03e40938c2a) (w 0x1be003807100be 0x34c4618f2d16d9 0x1b4c7058c110d7a 0xf40e7876503ca)) (q (w 0xc7c05a83dd00c6 0x174c032806f061e 0x11ba01ec0b507ba 0x34038801b0126) (w 0x2d4031876503c2 0x3c0c28c83848037 0xe0c0478d230c12 0x21ac03880fd1c5e))) (q (q (w 0x6c43184d5001a 0x10401e876503c2 0x2d4003806300be 0x187200dc41900e2) (w 0x1afc34c87c51c42 0x6242e98226807b 0x19605a83dd0036 0x16d406785410199)) (q (w 0x263c54a8f370b5e 0x1c6438786b1119a 0xecc4418f730706 0x2d40c483dd00ca) (w 0x19600d800d00e2 0x1be45180971005 0x3c0c3b78d510ce1 0x97402b80cf007a)))) (q (q (q (w 0x1d940f083dd0ba6 0x13ba01ec31500c6 0x9a42178e210b92 0xeec1d783c10796) (w 0x1fec2358079037e 0x5dc0c281c90f82 0x4f42378315007a 0xe0c0778d230012)) (q (w 0x174c3b281cf0c2a 0x1c4003805f00de 0x18c03283dd19ae 0x10405a800d0036) (w 0x1b4a006c0b519da 0x381c118835f06c2 0x292c0688e9d09c6 0x1c00681a302a2))) (q (q (w 0x277407f87aa8037 0x378414a82751ec6 0x1854273836f069e 0x68c2a4801b0fa6) (w 0x57c00687d5000e 0x6c7a2403d801a 0x340af803d010e 0x1a8200dc00d02ea)) (q (w 0x2f8c2ff847b03aa 0x23344c789f10962 0x1f842a487d7022e 0x1c0d18ee107ba) (w 0x7846f1403d801a 0x1061ee88d319c6 0x1d942f181e11629 0x100402681330012))))) (q (q (q (q (w 0x33c1ff811b02d6 0xdfc13980810082 0x14d40c78333041e 0x1f4c2bb803d0f96) (w 0x152409187ab1dc2 0xf600680070346 0x1b6427a890517f5 0x13bc30e83390b96)) (q (w 0x340d185490fae 0x73c3148315000e 0xb0c34787388083 0x1042ff828313e2) (w 0x340d187d70496 0x176c3148315000e 0x68c1ee81b50bb2 0x1f94020c007001a))) (q (q (w 0x6c3ed87e1007a 0x14d4022403d801a 0x37c4f8404590ae 0xd5c4668cd50302) (w 0x3d440c180fb022e 0xe243eb80450fde 0x1d40918ee107ba 0x1c00681a30a92)) (q (w 0x6c03a80411b46 0x1c00681a30a92 0x3b840dd403d807a 0x68c00d803d0083) (w 0x216201ec007001a 0x1c0d18111043e 0x6c01e800d0fce 0x2f7c1828a4a8037)))) (q (q (q (w 0x1c0d180d10f56 0x160a01ec00d0faa 0x263c3a88ceb17e2 0x11741fb870f0e2a) (w 0x1f2c4ee87ab0a12 0x5dc1ee834f0336 0x102c0b683ad008b 0x1f4c273836f025a)) (q (w 0x1c0d187d5007a 0x83201ec00d0c22 0x138c118876f03c6 0x73c5258e9d1d2a) (w 0x21c08888470502 0x340d18151007a 0xf600d865d000e 0x1c006821f0345))) (q (q (w 0x196751800880af 0x15c3e9813d01de 0x9ec126406f801a 0x68c3eb85430a8e) (w 0x73c32e8007001a 0x12c42ca873880e3 0x1c00681a307ba 0x1d7c20a842e80eb)) (q (w 0x187427786df0b92 0x7d203ec315039e 0x1f413f8da70156 0x1e45358075019e) (w 0x1f2c235818f037e 0x1c4091812f0f56 0x3bc69180090822 0x1c0d183dd0706)))))) (q (q (q (q (q (w 0x1f9418a80570fa6 0x19202bc00d00de 0x932032c13d0f16 0x319a037c5430a8e) (w 0x33c23880b900a6 0x4bc25888af0fde 0x245c3da888d00de 0x1c0c38887390ece)) (q (w 0xf743eb83150b2a 0x340d1821f09b2 0x19442b4053800e 0x1364088821f00a6) (w 0x1c00681a300ae 0x6e01e801b0cba 0xf400d821f0375 0x6e003800d0346))) (q (q (w 0x1eaa01ec2290fa9 0x165435e8f331e16 0xaac182800d039e 0xf479f84d50a4e) (w 0xb9c23780110042 0x1f52008c007001a 0xf60e48199033e 0x6640e44053801a)) (q (w 0x68c10f805280af 0x1eaa029c007001a 0x165435e8f3300b2 0x6c47ab8315039e) (w 0x440298057001a 0x1c006801b05ce 0x6ec10f81748023 0x4400680070346)))) (q (q (q (w 0xc1c13a40078832 0x361b9832d067a 0x58a008c56f0595 0xa3200dc4c90a4e) (w 0xcc36b405388ce 0x60c7458b8d190a 0x15e29883408067 0x25842a38a190b11)) (q (w 0x1d0c254888c80b3 0xfcc10a800880cb 0x1be26b8199043a 0x1c60198f270285) (w 0x137a03ac0071235 0x3a2c0384079800e 0x1d5c1cf8051171a 0x1ac44c786c10e12))) (q (q (w 0x14635386ad0d5e 0x432038c6cd1529 0x9ac09b407d800e 0x5fa040c45d00c2) (w 0x1d2c46f89050646 0x1241a881a910f2 0x5f41ee86290a92 0x2a40df408f8a12)) (q (w 0x1c23e89e3014e 0x228c0f688628127 0x17fc57b409f800e 0x2861ee81e91c22) (w 0x9845d08119113d 0x176c36b83fb10aa 0x1241a881a9118a 0x18c0c48549036a))))) (q (q (q (q (w 0xfd2024c62907ba 0x1aec02d8201003a 0x2f8c29c401d8e1e 0xb1c4c985ff0512) (w 0x263c482893f1382 0x1e6c3c787950d8a 0xcc6fe405b86b6 0x62c1b240a38306)) (q (w 0x9ac16b823a814b 0xec3ee406180c2 0x63c1d0403b800e 0x24c44c140a9800e) (w 0x52055c703129a 0x2dc0d08cbf1282 0xcbc14840b1800e 0x134c66140b5800e))) (q (q (w 0x30e67681a48173 0x33600384250f8d 0xac2068c0070565 0x1c3cc40df800e) (w 0x38e003842281c3 0xada077c0070569 0x1c06240fb800e 0x2ce00380b2818b)) (q (w 0x31a07fc0070551 0x1c14740c7800e 0x43e00382e0821b 0x20d2088c0070689) (w 0x1c4dd4117800e 0x46e00388368233 0x20e2099c0070491 0x1c4de4137800e)))) (q (q (q (w 0x50e003883a8273 0x20ba0a3c007107d 0x1c10d4153800e 0x59e003884482af) (w 0x21ea0b5c00710dd 0x1c1b6416d800e 0x5fe003888082fb 0x22ca0c0c00706f5)) (q (w 0x1c45b4185800e 0x62e00388c8830f 0x2352053c007014d 0x1c4724195800e) (w 0x68600383bc8333 0x16ca0d4c00711cd 0x1c00241ad800e 0x6c600382f6800b))) (q (q (w 0x23da0dbc00707a9 0x1c2e241bd800e 0x73600383e48387 0x1f420e7c0071225) (w 0x1c1cc41d3800e 0x75e003892083ab 0xd0a0efc00707dd 0x1c49441e3800e)) (q (w 0x79e003894883cb 0x82a0f9c0071d55 0x1c04841f7800e 0x7e6003893c8123) (w 0xfe20ffc0071301 0x1c6214201800e 0x82e003895e8413 0x18020a6c0070299))))))) (q (q (q (q (q (q (w 0x1c412420d800e 0x85600389668427 0x13fa10bc00712f1 0x1c2764219800e) (w 0x44e00381128437 0x39a08ac0070229 0x1c16d40e7800e 0x87e00389e2843b)) (q (w 0x110a057c007015d 0x1c16f4221800e 0x47e003811e844f 0xbaa114c0070599) (w 0x1c212422b800e 0x2de00380b68463 0xbfa05fc007017d 0x1c19b4235800e))) (q (q (w 0x30600380c08473 0x8a0aac00702a9 0x1c1294023800e 0x7b600381ec8477) (w 0x6ba0cbc007032d 0x1c10241af800e 0x1ee003807a840b 0x7a016c0070059)) (q (w 0x1c17d401f800e 0x6e600381b8847f 0x47a003c00702e1 0x7409a411f8c22) (w 0x18a403681c1027e 0x3741ee847303d2 0x1f2036c0a101b6 0x8dc1c8407d81c2)))) (q (q (q (w 0x10f43d4870b0d8a 0x176436b83fb04c2 0x13e41ad81e90bb6 0x56418141358a16) (w 0x3060608014827f 0x9a406a855102dd 0x18c1ad8c3f14ea 0x56603e884681ab)) (q (w 0x5be74185fd1739 0x1f520b8c21310bd 0x67c12a41c18426 0x67e2b280e106ee) (w 0x9ac02e8c0f1735 0x254232809c8487 0x2761a981ce812b 0x319a122c8e103e9))) (q (q (w 0x5b426680e9005e 0x52017c47d017e 0x52074c21503a6 0x1f52059c0b3018e) (w 0x2f7421e416d8386 0x1b5a0e9c9310e1a 0x3c9c2fd874d079a 0x2e1476c89fd0b0a)) (q (w 0x1bca10ac50306b6 0x1d5c3a683cd0d8a 0x2aa019c033190a 0x8540198dfd1e4e) (w 0x193c0f4838b0bb6 0xce28183c706b6 0x17fc23b881113b5 0x24ac24586f103a2))))) (q (q (q (q (w 0x35543d0893111ba 0x2ae31483c706b6 0x21420e8c483068d 0x2bc06042158442) (w 0x1a0414c875a815f 0x263c38a825a8183 0x73c05780de8443 0x27f446f8353060a)) (q (w 0x74a123c10d0c52 0x253c1ce41d3920a 0x3146334249881e 0x1f4a125c47d0996) (w 0x1f5408a87cb0df2 0x95611582538386 0x7a405d83650f55 0x1f543e98c6906b6))) (q (q (w 0xac34a822b0386 0x8cc29b802d004e 0x3140c5821f0496 0x952013c4cb08fa) (w 0xb4108402b844e 0x132c309810d005b 0xac01782530423 0xf4a015c4cb000a)) (q (w 0x192c68180ff0256 0xbe265847d1082 0x235c3a987010145 0x34dc06782c70dda) (w 0xd6c0f4802f00ae 0x4e43ea87e10f96 0x184c11381c30dde 0x189403a84cb08fa)))) (q (q (q (w 0x132c30980270056 0x9c0708694804f 0xf5c1ba82c6804f 0x7a426084bd019e) (w 0x2ac2e581028057 0x18a4644898d0de2 0x1f84090811500b6 0x5bc2ec85db078e)) (q (w 0x502017c35b03d2 0x2bc00a80730262 0x114c1f38015831e 0x1194053856f0106) (w 0x4440d681e51b86 0x2943d5816f0bae 0x16e0e1835b03d2 0x16c3e58f070065))) (q (q (w 0x4643ea87e1005e 0x8ac0e186ef0fa6 0x2e2039c027044e 0xba051c0b7031a) (w 0x70c3ed87d700b6 0x5240e88094805f 0x115419280770032 0xfc02580430f56)) (q (w 0x162c1bc83fd03ea 0x86409b8185165e 0x1c443a685410266 0x454532824701f2) (w 0x1f6c1e386130242 0xba427881e28033 0x50c08b81c503ba 0x8fc3e980190222)))))) (q (q (q (q (q (w 0x28c0e187db005e 0x28c0b6802700e6 0x2d4c0fa401980e6 0x3e410c8137030a) (w 0x1f843e580330fa6 0x70c78387d70fb6 0x1cc00c807502da 0x48200cc0270c26)) (q (w 0x299452984f104be 0x1eac59787111186 0x3843ed885d078e 0xbe0e18239010e) (w 0x1c4459782310f55 0x140c04383c714ca 0x21c07087db0f96 0x70c0138019005e))) (q (q (w 0x15043d489468033 0x7a4163802b0d8a 0x2c016402786b6 0x9c428810d044e) (w 0x11bc69b8629019e 0x132c10f818b037e 0x9e00c861308fa 0x3ba016c22b0145)) (q (w 0x12fc5ac80f7015e 0x17fc51f402f8c46 0xba019c6291372 0xf5c2a08033060a) (w 0x322411681c50156 0x4d403183c718aa 0x227443a862902de 0xb43ef80271112)))) (q (q (q (w 0x21440f4886306b6 0x2ba017c019044e 0x4446c381bd0022 0x1f7c05d84e48023) (w 0x3dc1c38144807f 0x63c2328083002a 0x29c07a8011007e 0x18c1e38c55038a)) (q (w 0x4440f281ad0012 0x89c428802f1142 0x9c44486130cba 0x64431802d0fbe) (w 0xe3435e8ab8802b 0xf1c06a803314ca 0x21d40b785d9026a 0x1f7c0138889113a))) (q (q (w 0x640f4835b005a 0xc940a280ae805f 0x2d400880fb007e 0x18c1e38c55038a) (w 0x4440f281ad0012 0x2224309802f1142 0x6401687df004e 0x1a9c1a981d28023)) (q (w 0x3e408481330d52 0x18c011889d10ea 0x228408884e4805f 0x8c03183c7005e) (w 0x1f7c00a801110a2 0x218c0138889005a 0x172c24640118032 0x285c54b816f1db2))))) (q (q (q (q (w 0x7a41ad86290636 0x174407f865a802b 0x34dc07a805718ee 0x11f4265878b16fe) (w 0xf6c5e440278c26 0x294c0e584fb0a1a 0xa4c62a8ae1045a 0x1fec44e8875078e)) (q (w 0xb63ef806303d2 0xb444480270d29 0x22840318a75019e 0x21d41ad81e9002a) (w 0x4415e87fb113a 0x6443180750fbe 0x13ec2868220804f 0x42457086a70d5a))) (q (q (w 0xf1c1498063005e 0x89c00582111112 0x1f7c15e802710a2 0x218c00887fb00ea) (w 0x2e00c889d10ea 0x4600580e1069d 0x2b840bc82310f81 0x109a013c0870fbe)) (q (w 0x143c450802d02ee 0xf1c3ef8063004e 0x4410a80870ff6 0x2c07086951112) (w 0x7a405e400b8032 0x5c0e187dc8023 0xe2005c00b1126 0xdfc0e6401786a6)))) (q (q (q (w 0x11c40678cba8033 0x9e251816b024a 0x9a418b804f064d 0x38aa016c1890a92) (w 0xbe506871b0612 0x2ba436582651891 0x141c02784f70612 0x152401781890a92)) (q (w 0x93a017c02d0312 0x5fc0ee403387e2 0x13c40f183fc8073 0xd4c70e874b0b0a) (w 0x8fc08686151bc2 0x1e477081390fa6 0xfe0058549022a 0x2c2a480d900e1))) (q (q (w 0x121c6f040438312 0x43430a822700c6 0x12e0c4854910ae 0x1f8c2ba889f005d) (w 0xf7c478802d00a2 0x1bbc42987ef00c6 0x17aa016c1890a92 0x6041bf82d103c2)) (q (w 0x4dc06f81c5019e 0x18540868189028e 0xc1408d402f844e 0xd4c31381dd1742) (w 0x12640e7860f03c6 0x83406380b3092e 0xb40868615005e 0x6242d0854903ce)))))))) (q (q (q (q (q (q (w 0x2c01f80430096 0xb40f98868805b 0xbe770800a805b 0x190c05881230f69) (w 0x1b5410d8026807f 0x8c08980eb032e 0x2fc002803f021a 0x5c6f0400589b2)) (q (w 0x143e9810d0c2a 0x2c2a4802f0272 0x122002c02d0c52 0x5e17a86ef10a6) (w 0x33c2388cbb0469 0x5fc09b89ab03ba 0x89c30a810d028e 0x1fcc3fe8048804f))) (q (q (w 0xbe314854906d2 0x3a6c3e187b90091 0xd4c168825104b2 0x2e8401480250192) (w 0x4dc18281dd019e 0x75c0e680df02fe 0x1854113802f018a 0x140c48017021a)) (q (w 0xb4314800b0a92 0x1cdc52883fa800b 0x234c500888d1d6a 0x7a43b6870f0eb2) (w 0xf742a48e951156 0x9c0bb8186802f 0x5c423810d032e 0x136405f81b50bb2)))) (q (q (q (w 0x219442d85490456 0x89c00c8de0804b 0x211c3f8810d0c2a 0x1f54031863b011e) (w 0xb4002885b004a 0x2132002c00b0a92 0x30c02f80410c76 0x301402c4019894a)) (q (w 0x1e9c38587690ea6 0x13d476f87a90f46 0x222c43687f7048e 0xf84019822719da) (w 0x6245fa836911c6 0x18a4005854905ea 0x946768040804b 0x66002800b0032))) (q (q (w 0x7cc42f806b1a99 0x2c2a480050032 0x18c400687aa800b 0xe9c1a98e1d0e96) (w 0x43c20380e70f96 0x5d407080870a92 0x5a00cc38919da 0x6408a81b50bb2)) (q (w 0x5e1c481510fae 0x6e40868615094d 0x3841c48549002e 0x14005863b002f) (w 0x87424c81948033 0x41400687b4804b 0x152425288570196 0x414066400d8712))))) (q (q (q (q (w 0x5f401281770a92 0x5c070800d1e1e 0x1400b84a5034e 0x1fa006c0190016) (w 0x18c07086ef011e 0x46c11e85f8804b 0x7541cd836708aa 0x6d46f08ca10bae)) (q (w 0x185408680e10a92 0x18c012817d02ee 0x1400c800d002e 0x7ac1e240058016) (w 0x2d2409d8f7318a2 0x263c38a86850e6e 0x42435386ad119a 0xb9c15e806307ba))) (q (q (w 0x227443a80f3094a 0x14450800b03ce 0x3c3c24c821c801b 0x218c31d885103fe) (w 0x228425282e7001a 0xb9a006c0050016 0x1400584a50c76 0x78472882d4802f)) (q (w 0x14005898f1692 0x3a1c45d4019821a 0x4cc16a835303c2 0x1854113810d019e) (w 0x212012c905131e 0x12c40838153060a 0x2334012890d0032 0x227443a84a505ce)))) (q (q (q (w 0xf7430a8023044e 0x18c62f80050016 0x218c00b88510046 0x3400584a505ce) (w 0x784598400d800a 0x434005898f1692 0x404086808c8033 0x5dc03180190d4e)) (q (w 0x5c428861502fa 0x1294173800d01c2 0x2222006c0050016 0x14005800d19da) (w 0x328a005c00f000b 0x28cc103400d816e 0x27741358ada801f 0x157c009819d0f56))) (q (q (w 0x133c10687d303d2 0x133c10687d306b6 0x2e00281a30016 0x2c01d80750381) (w 0x3c55c400b800a 0x18c0ce87bd04d6 0x157c267801303d2 0x5e0bb8a86801f)) (q (w 0x3c267801302c6 0x2c1ad855f0036 0x7cc002857708de 0x142bb846f0366) (w 0x58c00b884c8033 0x6c267820d0026 0x142bb846f0abe 0x11bc04c800b0032)))))) (q (q (q (q (w 0x17e200bc0050aee 0x1d9c13188c3194a 0x8cc1e08bab040e 0xf5c22581f70bda) (w 0x184c20d8d6d073a 0xe8c3d64019800a 0xd6c00783c70b32 0x7ea00dc063000a)) (q (w 0x6c72981710a1e 0x64c0ce80630032 0x84c2af801302ee 0x6600b800b000a) (w 0x13c4287840f1099 0x1b6c38188dd0c8e 0x211c5b287ef0f6a 0x4c1068193033a))) (q (q (w 0x642af8213099e 0x5c314863f000a 0x1854113809a8033 0x6404b82f88037) (w 0x52012c0050016 0x56002857702f6 0x1fe400a807d10c1 0x22544388017004a)) (q (w 0x14005801b109e 0xe4068400b8032 0x10dc21f808a802b 0x14441fd8deb0cc2) (w 0x237434f864709fa 0x1c043818707120a 0x18a402e826b0db6 0x34aa00bc6b50636)))) (q (q (q (w 0xe4c2a78705024e 0x2c5d08a171386 0x398200cc31b0c52 0x23cc4e08d550482) (w 0x23743d286290d02 0x22438586c51186 0x843b787670ed6 0x1f4c74a81e906b6)) (q (w 0x129426a82050fc2 0x6e37780050016 0x3552010c0211805 0x23cc4e086811cc2) (w 0x1b1446188dd0f4a 0x1dbc3b3876b0e16 0x222c74a81e90296 0x961ad86290016))) (w 0x9403685bd0021 0x118016 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,117653516230681),(2,1835135),(3,1148538312040022161),(4,14631420108),(5,1040470),(6,8302007711854417354902),(7,557138005263023235382584467481),(8,7821991513129432391735),(9,123709958054048),(10,101167016345732),(11,11602063187183130344920147387905229903100878462993),(12,314474551345612532778535198745),(13,959366784711401496),(14,226504093253637),(15,138000320405637),(16,1139534415145894070),(17,12281454625),(18,64077754475566205824933943),(21,74357129233564152390729783),(24,139649050722388),(26,17114521772),(27,122060220833990),(29,117653516058648),(30,123709352837144),(34,42373057341170529677883656873460817944),(35,17114521783),(41,15101280465),(42,77077286114673363074130016),(43,139103053717710),(47,117661972750420),(48,436899745752203281),(50,980547646942376222335353503767),(51,119860929085644),(52,140202094542912),(55,140202833780889),(58,1761433),(61,77078097730863163929501829),(62,1843393),(64,436896996973273105),(67,1581209),(68,16913277052),(72,140204712665112),(73,972895731307487364),(75,15101239453),(78,12282028095),(79,1008925072243294272),(80,5838921750),(84,1148532264726044808),(86,63145470000283397004500115044417675293),(87,10537312390),(89,14295408774),(96,68725986926624),(97,14362312789),(98,14295474325),(104,101167016476820),(112,1581241),(113,12953526455),(114,140202833797303),(116,959370087072415878),(118,77076880182706103070728340),(120,563003285440143392),(127,12685090965),(133,140202431152343),(134,1499315),(137,117110270623897),(138,16912449560),(141,12617965732),(142,117112150016204),(143,17114603673),(144,9298113859840010592280),(148,609122116668419378391244021783),(150,140204712665272),(151,37782510954693659789369373),(155,1107986675685048468),(156,12415582232),(158,140204712829133),(159,9408852905719221198999),(163,12282265748),(166,17114833079),(167,436896997912608776),(170,118758262907028),(171,12953559214),(172,123707272462390),(175,139646432968728),(176,77077249207642526774820997),(178,9408965499557860810886),(179,140200686051478),(180,886458768956150412174258790438),(184,1013428127886114880),(185,5172638442649035714316601402818702),(186,116553870213144),(204,17114833069),(207,17114603713),(208,17114833111),(209,14362001432),(210,14362312790),(212,106115490046116),(213,226504764604441),(215,17114529945),(216,140202632290487),(219,1148553159809409181),(220,100059853537304),(221,116553870131224),(225,6510264345),(227,15101239329),(228,15101239456),(230,959367887646474397),(231,12752183431),(235,117110270623901),(236,15101288663),(237,963886874127425561),(239,140199612096657),(243,16980287645),(246,17114529985),(247,414377900331532296),(250,11678310534),(252,106115287662616),(256,140204712902876),(260,684616420914888728),(261,1143996227424780312),(262,1769655),(265,15101255873),(267,140200686051463),(274,436899746691973152),(275,1515703),(276,17114341536),(277,1515673),(278,38487470686233),(279,421967749017640908080150591955120584540164),(283,122112945239820544887889958),(284,12953559197),(285,140202833780919),(289,35736678244369),(290,9298023808193126432902),(292,9298167941526365839516),(294,108203509840387686397476930),(302,311998672041809510431021252616),(307,3468379729264097099801),(325,1135007169977704473),(331,1148541614803321047),(336,123709488275616),(341,1139534415280119996),(371,123159664394264),(376,1148539965267435710),(382,68725987008597),(408,140202833838295),(410,1148548761293275340),(415,140202832945215),(424,4612122917624860950560),(428,119860794851473),(437,9298113876332685008950),(440,117656200593472),(487,23891451909),(492,8707709976289488240677),(496,563017027993051168),(502,9408839377876499710124),(517,140204242903217),(533,17114456236),(567,16912449632),(607,999917878962077846),(654,123709353894071),(716,37782068115730203068801032),(732,37782068115712061126942728),(750,1648386740299874350),(797,5838921753),(798,869295895434543239),(826,140203706269886),(835,1823994134176776196),(843,1769972931565568044),(849,22885023799),(850,315287711734964232),(855,3514649),(863,3547433),(864,3481897),(866,3547447),(868,7896071240446439505981),(872,27808430166941764950343688),(878,1787965337157812228),(887,1491011),(891,135798142197785),(901,3547457),(902,186925366075477),(911,14610298737421724516418),(918,5839167543),(937,3514721),(965,139102919524565),(999,1148541614467752086),(1003,548888),(1014,7342596869989313257617),(1035,1013431976379171014),(1111,188022797295698),(1121,3416421),(1131,3383607),(1134,3416445),(1141,140203706269907),(1146,14647106643980540108804),(1149,9335115471769868869780),(1164,27716861990),(1169,140202833780920),(1175,1148519072331612310),(1176,3416405),(1197,16576921686),(1200,262470492037476332793191841836),(1205,980563370873363775201135149088),(1218,3514709),(1223,3383655),(1226,140202833780893),(1237,972894631594598548),(1258,2398355985746635202568),(1262,10201726985),(1280,3514711),(1293,3514697),(1299,186923151433810),(1318,140202431127709),(1321,23891640405),(1327,5839167513),(1330,229254349103172),(1372,162730942447641),(1380,135255031455928),(1415,74356059178275094828277920),(1420,9408708773487305965734),(1458,9297978754048064987190),(1465,14647012062339038109700),(1468,24025874487),(1485,153935990169617),(1552,623989487689483388551901184148),(1556,932341890627543180),(1568,1148524020469530800),(1578,37387086626824),(1587,972894631594459268),(1595,8043753310768959438996),(1642,27716673574),(1645,22817767509),(1653,24025874519),(1654,712789),(1670,7563957791726800871560),(1673,140202632265903),(1765,119311306506264),(1771,140202833797304),(1773,1148538315932745878),(1784,119302783664152),(1803,6174728277),(1818,17114579119),(1819,1148519072331612183),(1855,5839167510),(1866,24025686071),(1882,2916357),(1895,47834460512281),(1897,1441187618577834016),(1919,139103322153144),(1923,702645111263600673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2756142 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x33c287800d0fdd 0x4e426d8e7f1c2e 0x22400887d30376 0x1294002801b0042) (w 0x12008c6ef0016 0x1cb40ba401b807a 0x2c00881b90036 0x17442b1811c8023)) (q (w 0x3fc2cb88fb093a 0x149c3c582ab00a6 0x5a00dc4d51dfe 0x1ed400c835d06ae) (w 0x72404b819d0fde 0x18ec42981c707c2 0x2c00d80890c52 0x5e00886ef000a))) (q (q (w 0x9200cc0210111 0x6400886ef1d9e 0x1400584a5002e 0x6452f884c8033) (w 0x5e008800b002e 0x14005863b02b1 0x2a008c0170022 0x89c564805f19da)) (q (w 0x442528615000a 0x91407440058016 0x89c08681cf05a2 0x15ac100400b8c2a) (w 0x66421580570012 0xd541c94011827a 0xf8c09740178616 0x1d4c05640198a8e)))) (q (q (q (w 0x1d9c3b6870b11ba 0x150c060824d0ede 0xf7409781830032 0x1ec63b4019800a) (w 0x42c4d58c671842 0x18440d18df108fa 0x64407640218fb6 0xd62012c239018a)) (q (w 0x63c0ef80a91a1a 0x582016ca4d004f 0x4dc1c08d130052 0x75c06281cd002a) (w 0x56113810d0c22 0x53400a83830015 0x82c26c81548053 0xbe00280310fce))) (q (q (w 0xbc019c63b0385 0xbe00288591146 0xc14059809d13a9 0x18c011811b028e) (w 0x8e00281130fce 0x55c05981f10c79 0x21ac07181a901a2 0xc4017810d0046)) (q (w 0x13640d74023800a 0xc0b28036805f 0xd40498571003e 0x440d18dcb0042) (w 0x8dc1014003818a 0x1afc00e8687009a 0x37406d802d0d8a 0x2843d5876f131e))))) (q (q (q (q (w 0xc0408e9507ba 0x1f843ef87d303d2 0x922001c7d7005e 0x640d1401f8ae2) (w 0xbc3ef87cb003e 0x8c00881150006 0xe2401180290fae 0x1d9c4618eb48007)) (q (w 0x35c38f824d0dba 0x53c060835101a6 0xcc42983dd04ba 0x18c0e181890516) (w 0x8600281e70dde 0x18ec44984cb00a9 0x8c001802110a2 0xcc00c87ee8043))) (q (q (w 0x6637781c30516 0x214400f863b1125 0x8c01080110032 0x8c1c480290006) (w 0x37c41bb80448007 0x1f5411481ed01c2 0x8c01787df0412 0x211a00cc0050006)) (q (w 0x11740d5401f8c76 0x99c3da83dd19aa 0x15040ae817303c2 0xe9c0ab85e11c6a) (w 0x940bb819b0816 0x7c11480e106ee 0x460e180110c22 0x27c265863b06e1)))) (q (q (q (w 0x8c00c801110a2 0x8a2001c0050006 0x24bc00581b102b6 0x54113810d0706) (w 0xe0118003029a 0x17fc0e5822f0581 0x19411b88af03fa 0x280400e88f50d0e)) (q (w 0x263c36286bf1436 0x36c06e876f0eda 0x37c40508e9507ba 0x222c44887db035e) (w 0x5d400281e910da 0x12940e1400b8066 0x2c42681bb00be 0x552001c0031112))) (q (q (w 0xc43f3820b09ae 0x2e00280031122 0xa5c1508525027d 0x68c6e587cf0023) (w 0x6608f87da802b 0x6743d589dd0d49 0x1bc3e983dd0392 0xc0058019002a)) (q (w 0xc408987e68017 0x6200ac0051122 0xc00580150476 0x56002815e8017) (w 0x5d200cc0e11245 0x2e001800b007a 0xdc3e483d70d49 0x226c150855f033a)))))) (q (q (q (q (q (w 0x1403188590c76 0x7426a820c803b 0x1400580031122 0x1f3c2648010803b) (w 0x8619f838e8023 0x1b044c7870716f2 0x1efc1358ab90d76 0x7243648177033a)) (q (w 0x213c0d281e9132a 0x33aa011c0110712 0x1abc4c787090042 0x1ed41358b9b0d4e) (w 0x26540e48b65033a 0x8c31d801b038e 0xbc41a9800e8037 0x21340ed84cf0aba))) (q (q (w 0xc00e800b0036 0xc11d801c801f 0x39402f401b801e 0xc00e800f0036) (w 0x1bdc0708ac8801f 0xc448886b10b2 0x6e002800f0016 0x441b88019003d)) (q (w 0x5c40ed4011800a 0xc00d8011109a 0x21aa005c00f0016 0x3c00188910a3a) (w 0x17a008c0050016 0x2c008823b02e2 0x2162001c003001e 0x2e00288a30066)))) (q (q (q (w 0x1f9a007c4890005 0x1425281c300ea 0x11c406786d08023 0x205c25f817709e2) (w 0x14c26780130b2e 0x157c001806303b2 0x21640f4822d07ae 0x1d41e387e7041a)) (q (w 0x1400888a3099e 0x5a451340118006 0x1c0c46b898f1262 0x6600181e90e02) (w 0x1de438685dd0d45 0x5c769869712c2 0x141e380f1044a 0xf6462a40178006))) (q (q (w 0x9c004804d0baa 0x63c0ef80771852 0x376c07b80ae8013 0x77c3f68009000e) (w 0x1e01a81b7031e 0xd411180171e0e 0x7a403087ab0032 0x4543e98121078e)) (q (w 0xc37787df0fc2 0x90c3e04009801e 0x7a42cc87fb000e 0x18c428846f078e) (w 0x1d430980090386 0x11c2b88003094a 0xaa003c0110342 0x2633a88eb06a6))))) (q (q (q (q (w 0x12940e180750fa9 0x1f2a003c00710c6 0xf3c163831b16e6 0x1b14769839312d6) (w 0x1c043c787590a5a 0x2de448c80670ede 0x2401585d70bbe 0xc278855d03d2)) (q (w 0x16640c987ee802f 0x5c09c83c700c6 0x89c377811f0c26 0x4c0bb81d91bae) (w 0x157417883530662 0x6840448003099e 0x336a009c011000e 0x2464395833109e2))) (q (q (w 0x157430980090bae 0x375c113884703d2 0x1c26780130022 0xbf417340078006) (w 0xc00380c30346 0x2431d80008013 0x385a008c003000e 0x834428884f06d6)) (q (w 0x18fc00480fd09ba 0xc00880070186 0x40d14009801e 0x200a000c003000e) (w 0x385c067850f001a 0x47c26d822b1cfe 0x1400480070186 0x1cb400140078006)))) (q (q (q (w 0x38da006c0010013 0x1f4c3f38e7f021a 0x400680070272 0x4a2003c0050006) (w 0x18541138e7f07ba 0xc42c83c7021a 0x297c003400d800a 0x1f9a000c0030002)) (q (w 0x2003c005001a 0x21c000400d8712 0x70c10988a28023 0x400280151136) (w 0x17bc19a4013801a 0x1d9a00bc46b08ca 0xc2eb8b7914ca 0x1d844c28cda8033))) (q (q (w 0x7ba00dc00314a6 0x17e422a801713ba 0x102c00c801b0b92 0x18441e3800900d2) (w 0x5404887df0242 0x3c00880030002 0xae40054017801a 0x644114400b802e)) (q (w 0x1fea00cc0010016 0x11bc1e380190b72 0x12940bb81c300c6 0x7b426e8229025a) (w 0xc00b800b01c2 0x2e00780010022 0x2c10980090075 0x4a004c001001a))))))) (q (q (q (w 0x2c0cf80090c76 0x56c1f640098002 0x2c640fa820f161e 0x18440868167042e) (w 0x400a81f90372 0x2005c00d0012 0x55c620401581c2 0x172422a85f90bc2)) (q (w 0xf1c1b5801b03de 0x102c096804710a2 0x256c1b880630026 0x2400580150002) (w 0x14006800f0006 0x13740f680068007 0x240088003094a 0x2001c00f0002))) (q (w 0x300fa 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h20 h28 h36 h44 h50 h51 h58 h59 h64 h79 h116 h120 h122 h124 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u115 := (R u51 Z2594 51)
  have u52 := (R u116 Z2647 116)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u49 := (R u57 (R u51 (R u50 Z2490 50) 51) 57)
  have good : Claims4 f s2756142 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3959,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R (R u20 Z1013 20) u28 28) u52 52),(R u101 Z1891 101),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59)⟩,⟨⟨(R u79 Z334 79),Z4100,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u57 Z1239 57),(R u121 Z2100 121),Z3321⟩,⟨(R (R Z587 u10 10) u44 44),(R u85 Z1488 85),Z2341,Z3614⟩,⟨Z792,Z1597,(R (R Z2456 u44 44) u64 64),Z3833⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4000,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1933 101),(R u124 Z3088 124)⟩,⟨⟨(R u65 Z434 65),Z4139,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z2168 u122 122),Z3424⟩,⟨Z613,Z1519,Z2362,Z3666⟩,⟨Z814,Z1644,(R (R Z2537 u114 114) u115 115),Z3882⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4045,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1111 85),(R u101 Z1985 101),Z3178⟩,⟨Z502,(R (R Z1363 u28 28) u59 59),Z2219,Z3512⟩,⟨Z702,Z1543,Z2382,Z3724⟩,⟨(R u85 (R u65 Z873 65) 85),Z1712,(R u101 (R u85 Z2736 85) 101),Z3909⟩⟩,⟨⟨⟨(R u36 (R u20 Z160 20) 36),Z4069,(R u36 (R u20 Z160 20) 36),(R u36 (R u20 Z160 20) 36)⟩,Z1180,(R u120 Z2045 120),(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z538 u15 15),Z1426,(R u37 Z2278 37),Z3569⟩,⟨(R u79 Z761 79),Z1571,Z2416,Z3782⟩,⟨Z936,(R u51 (R u36 Z1775 36) 51),(R u120 Z2841 120),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3985,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1050 21),(R u101 Z1896 101),(R u121 Z2940 121)⟩,⟨⟨(R Z349 u69 69),Z4115,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u57 Z1251 57),Z2117,Z3326⟩,⟨(R (R (R Z591 u10 10) u28 28) u44 44),Z1503,Z2345,Z3618⟩,⟨Z796,Z1606,(R (R Z2460 u44 44) u64 64),Z3861⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4013,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1079 21),(R u101 Z1938 101),(R u57 Z3106 57)⟩,⟨⟨Z486,Z4160,Z486,Z486⟩,Z1326,Z2188,Z3433⟩,⟨Z617,Z1527,Z2368,Z3694⟩,⟨Z818,(R Z1655 u128 128),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3886⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4051,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1131 21),(R u101 Z1995 101),(R Z3183 u58 58)⟩,⟨Z506,Z1373,Z2250,Z3519⟩,⟨Z710,Z1547,Z2388,Z3756⟩,⟨(R u20 Z895 20),(R u36 Z1727 36),Z2753,Z3917⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4077,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u20 Z1193 20),Z2052,Z3251⟩,⟨(R u79 Z545 79),(R u124 Z1433 124),(R u101 Z2310 101),Z3575⟩,⟨(R u79 Z768 79),(R u79 Z1582 79),(R u79 Z2421 79),Z3787⟩,⟨(R u51 (R u20 Z945 20) 51),(R (R Z1814 u100 100) u115 115),(R u120 (R u116 Z2886 116) 120),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3990,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1061 85),Z1905,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨Z400,Z4123,Z400,Z400⟩,(R u121 Z1268 121),(R (R Z2142 u10 10) u58 58),Z3333⟩,⟨Z598,Z1511,Z2349,Z3653⟩,⟨(R u79 Z806 79),(R (R Z1628 u28 28) u64 64),Z2472,Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4034,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),Z1958,(R u57 Z3118 57)⟩,⟨Z492,(R Z1337 u122 122),(R (R Z2195 u44 44) u59 59),Z3439⟩,⟨(R u79 Z647 79),Z1533,Z2372,Z3712⟩,⟨Z822,Z1659,(R (R (R u51 (R Z2616 u49 49) 51) u52 52) u59 59),Z3899⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4056,(R u36 Z150 36),(R u36 Z150 36)⟩,(R u85 Z1156 85),(R u101 Z2000 101),Z3204⟩,⟨Z515,Z1389,Z2256,Z3525⟩,⟨Z719,Z1552,(R Z2404 u15 15),Z3761⟩,⟨(R u50 (R u20 Z899 20) 50),Z1756,(R u120 Z2793 120),Z3923⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4083,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u120 Z1217 120),Z2064,(R Z3259 u128 128)⟩,⟨(R u79 Z551 79),(R u21 Z1449 21),Z2329,Z3598⟩,⟨(R u79 Z774 79),Z1586,(R u79 Z2427 79),Z3810⟩,⟨Z979,(R u36 Z1825 36),(R u120 (R u116 Z2892 116) 120),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3996,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1066 85),(R u37 Z1910 37),(R u121 Z3038 121)⟩,⟨⟨Z404,Z4131,Z404,Z404⟩,Z1282,Z2156,Z3339⟩,⟨Z604,Z1515,Z2356,Z3660⟩,⟨(R u79 Z810 79),Z1634,(R Z2484 u128 128),Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4039,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1107 85),(R u37 Z1969 37),(R u121 Z3143 121)⟩,⟨Z498,Z1341,Z2205,Z3458⟩,⟨Z671,Z1539,Z2376,Z3718⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),Z2700,Z3904⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4064,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u85 Z1167 85),(R u36 Z2022 36),(R Z3209 u122 122)⟩,⟨Z522,Z1393,(R u124 Z2265 124),Z3563⟩,⟨(R u79 Z756 79),Z1558,(R u79 Z2412 79),Z3775⟩,⟨(R Z930 u84 84),(R u36 Z1770 36),(R u51 Z2823 51),Z3927⟩⟩,⟨⟨⟨Z288,Z4092,Z288,Z288⟩,(R u120 Z1224 120),(R u57 Z2076 57),Z3263⟩,⟨(R u79 Z557 79),(R u21 Z1462 21),Z2335,Z3608⟩,⟨Z788,(R u79 Z1591 79),Z2437,Z3820⟩,⟨(R u20 Z992 20),(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R u120 Z2909 120) u128 128),Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3960,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R u20 Z1014 20) u28 28) u52 52),(R u101 Z1892 101),(R u121 Z2935 121)⟩,⟨⟨(R u79 Z335 79),Z4101,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u57 Z1242 57),(R u121 Z2102 121),Z3322⟩,⟨(R (R (R Z588 u10 10) u28 28) u44 44),Z1496,Z2342,Z3615⟩,⟨Z793,(R u79 Z1598 79),(R Z2457 u44 44),Z3835⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1076,(R u101 Z1934 101),(R u124 (R u116 Z3098 116) 124)⟩,⟨⟨(R u65 Z437 65),Z4140,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1313 u10 10) u58 58),(R Z2169 u122 122),Z3427⟩,⟨Z614,Z1520,Z2365,Z3668⟩,⟨Z815,Z1646,(R u50 Z2560 50),Z3883⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1128,(R u101 Z1986 101),(R (R Z3179 u58 58) u64 64)⟩,⟨Z503,(R (R Z1364 u28 28) u59 59),Z2220,Z3514⟩,⟨Z705,Z1544,Z2383,Z3742⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1723 36),(R u101 (R u85 Z2742 85) 101),Z3912⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),Z4070,(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,Z1182,Z2046,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u79 Z539 79),(R u124 Z1427 124),(R u37 Z2287 37),Z3570⟩,⟨(R u79 Z762 79),(R Z1574 u15 15),(R u79 Z2417 79),Z3783⟩,⟨(R u20 Z941 20),(R u51 Z1782 51),(R u120 Z2842 120),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3986,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1057 21),(R u101 Z1898 101),(R u121 Z2941 121)⟩,⟨⟨Z378,Z4118,Z378,Z378⟩,(R u57 Z1254 57),(R (R Z2138 u44 44) u58 58),Z3327⟩,⟨Z594,Z1504,Z2346,Z3619⟩,⟨Z797,Z1608,(R (R Z2461 u44 44) u64 64),Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4014,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1080 21),(R u101 Z1939 101),(R u57 Z3111 57)⟩,⟨⟨Z488,Z4161,Z488,Z488⟩,Z1328,(R (R Z2191 u44 44) u59 59),Z3434⟩,⟨Z625,Z1529,Z2369,Z3707⟩,⟨Z819,(R Z1656 u128 128),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3895⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4052,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1133 21),(R u101 Z1996 101),(R (R Z3184 u58 58) u64 64)⟩,⟨Z507,Z1378,(R u124 Z2252 124),Z3521⟩,⟨Z714,Z1549,Z2390,Z3758⟩,⟨(R u50 (R u20 Z896 20) 50),(R u50 (R u36 Z1728 36) 50),(R u50 Z2770 50),Z3918⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z4078,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,(R u20 Z1199 20),(R u120 Z2053 120),Z3253⟩,⟨Z546,(R u124 Z1436 124),(R u101 Z2311 101),Z3577⟩,⟨(R u79 Z771 79),Z1583,(R u79 Z2424 79),Z3789⟩,⟨(R u51 (R u20 Z946 20) 51),(R (R Z1815 u100 100) u115 115),(R u120 Z2888 120),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3991,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1062 85),(R u37 Z1906 37),(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z401,Z4124,Z401,Z401⟩,(R u121 Z1271 121),(R (R (R Z2143 u10 10) u44 44) u58 58),Z3335⟩,⟨Z600,Z1512,Z2351,Z3654⟩,⟨(R u79 Z807 79),(R (R Z1629 u28 28) u64 64),Z2474,Z3875⟩⟩,⟨⟨⟨Z88,Z4035,Z88,Z88⟩,(R u85 Z1103 85),(R u37 Z1959 37),(R u121 Z3132 121)⟩,⟨Z495,(R Z1338 u122 122),(R Z2196 u59 59),Z3447⟩,⟨(R u79 Z648 79),Z1536,Z2373,Z3713⟩,⟨Z823,(R u37 (R u1 Z1666 1) 37),(R (R u51 (R Z2617 u49 49) 51) u52 52),Z3901⟩⟩,⟨⟨⟨(R u36 (R u20 Z151 20) 36),Z4059,(R u36 (R u20 Z151 20) 36),(R u36 (R u20 Z151 20) 36)⟩,(R u85 Z1157 85),Z2009,(R (R Z3205 u122 122) u128 128)⟩,⟨Z516,Z1390,(R u124 Z2259 124),Z3545⟩,⟨Z720,Z1553,(R Z2408 u15 15),Z3762⟩,⟨(R u50 Z901 50),(R (R Z1761 u100 100) u114 114),(R u120 Z2794 120),Z3924⟩⟩,⟨⟨⟨Z284,Z4084,Z284,Z284⟩,(R u120 Z1218 120),(R u57 Z2067 57),(R Z3260 u128 128)⟩,⟨Z554,(R u21 Z1452 21),Z2330,Z3599⟩,⟨(R u79 Z775 79),(R u79 Z1587 79),(R u79 Z2428 79),Z3813⟩,⟨(R (R Z984 u84 84) u115 115),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u120 (R u116 Z2897 116) 120),Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3997,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1068 85),(R u37 Z1911 37),(R u121 Z3041 121)⟩,⟨⟨Z405,Z4132,Z405,Z405⟩,Z1288,(R Z2164 u122 122),Z3341⟩,⟨Z605,Z1516,Z2358,Z3661⟩,⟨(R u79 Z811 79),Z1635,(R Z2485 u128 128),Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1108 85),(R u37 Z1970 37),(R u121 Z3144 121)⟩,⟨Z499,Z1353,Z2214,Z3508⟩,⟨(R Z693 u10 10),Z1540,Z2377,Z3719⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2710 21) 37),Z3905⟩⟩,⟨⟨⟨(R u36 (R u20 Z157 20) 36),Z4065,(R u36 (R u20 Z157 20) 36),(R u36 (R u20 Z157 20) 36)⟩,(R u85 Z1168 85),(R u36 Z2024 36),(R (R Z3210 u122 122) u128 128)⟩,⟨Z528,Z1421,(R u124 Z2268 124),Z3564⟩,⟨(R u79 Z757 79),Z1560,Z2413,Z3776⟩,⟨(R (R Z931 u84 84) u114 114),(R u51 (R u36 Z1771 36) 51),(R u51 Z2824 51),Z3929⟩⟩,⟨⟨⟨Z290,Z4093,Z290,Z290⟩,(R u120 Z1228 120),(R u57 Z2080 57),Z3317⟩,⟨Z558,(R u85 Z1475 85),Z2336,Z3610⟩,⟨Z789,Z1592,Z2439,Z3823⟩,⟨(R u20 Z995 20),(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3983,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R u20 Z1015 20) u28 28) u52 52),(R u101 Z1894 101),(R u121 Z2937 121)⟩,⟨⟨(R u79 Z343 79),Z4102,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u57 Z1245 57),(R u121 Z2106 121),Z3323⟩,⟨(R (R (R Z589 u10 10) u28 28) u44 44),Z1500,Z2343,Z3616⟩,⟨Z794,(R u79 Z1599 79),(R (R Z2458 u44 44) u64 64),Z3840⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4007,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),(R u101 Z1936 101),(R (R u124 (R Z3101 u122 122) 124) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4158,(R u65 Z447 65),(R u65 Z447 65)⟩,(R (R (R Z1314 u10 10) u28 28) u58 58),Z2170,Z3428⟩,⟨Z615,Z1521,Z2366,Z3670⟩,⟨Z816,Z1653,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3884⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4049,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,(R u101 Z1987 101),(R (R Z3180 u58 58) u64 64)⟩,⟨Z504,(R (R Z1365 u28 28) u59 59),Z2221,Z3515⟩,⟨Z706,Z1545,Z2385,Z3746⟩,⟨Z883,(R u50 (R u36 Z1724 36) 50),(R u101 (R u85 Z2745 85) 101),Z3913⟩⟩,⟨⟨⟨Z172,Z4073,Z172,Z172⟩,(R u20 Z1187 20),(R u120 Z2047 120),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u79 Z543 79),(R u124 Z1430 124),(R u101 Z2304 101),Z3572⟩,⟨(R u79 Z763 79),(R Z1577 u15 15),(R u79 Z2418 79),Z3784⟩,⟨(R u51 (R u20 Z943 20) 51),(R u51 Z1785 51),Z2852,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3987,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),(R u121 Z2944 121)⟩,⟨⟨Z386,Z4119,Z386,Z386⟩,Z1256,(R (R (R Z2140 u10 10) u44 44) u58 58),Z3328⟩,⟨Z595,Z1506,Z2347,Z3620⟩,⟨(R u79 Z804 79),Z1620,Z2465,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4015,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1081 21),(R u101 Z1940 101),(R u57 Z3112 57)⟩,⟨⟨Z489,Z4167,Z489,Z489⟩,Z1331,(R (R Z2193 u44 44) u59 59),Z3436⟩,⟨(R (R Z644 u5 5) u15 15),Z1530,Z2370,Z3708⟩,⟨Z820,(R Z1657 u128 128),(R u51 Z2613 51),Z3896⟩⟩,⟨⟨⟨Z141,Z4054,Z141,Z141⟩,(R u21 Z1142 21),(R u101 Z1997 101),Z3193⟩,⟨Z510,Z1384,Z2253,Z3522⟩,⟨Z717,Z1550,Z2394,Z3759⟩,⟨(R u20 Z897 20),(R u50 Z1729 50),(R u50 Z2771 50),Z3920⟩⟩,⟨⟨⟨Z247,Z4081,Z247,Z247⟩,(R Z1206 u56 56),(R u120 Z2057 120),Z3257⟩,⟨Z548,(R u124 Z1439 124),(R u101 Z2317 101),Z3578⟩,⟨(R u79 Z772 79),Z1584,Z2425,Z3791⟩,⟨(R u51 Z954 51),(R u36 Z1819 36),(R u120 Z2889 120),Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3992,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1064 85),(R u37 Z1907 37),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z402,Z4127,Z402,Z402⟩,(R u121 Z1274 121),Z2144,Z3337⟩,⟨Z602,Z1513,Z2353,Z3656⟩,⟨(R u79 Z808 79),(R (R Z1631 u28 28) u64 64),Z2479,Z3876⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4036,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1104 85),(R u37 Z1960 37),(R u121 Z3137 121)⟩,⟨Z496,(R Z1339 u122 122),Z2197,Z3454⟩,⟨(R u79 Z660 79),Z1537,Z2374,Z3715⟩,⟨Z830,(R u37 (R u1 Z1672 1) 37),(R (R (R u51 (R Z2618 u49 49) 51) u52 52) u59 59),Z3902⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4060,(R u20 Z153 20),(R u20 Z153 20)⟩,(R u85 Z1159 85),Z2011,(R (R Z3206 u122 122) u128 128)⟩,⟨Z520,Z1391,(R u124 Z2261 124),Z3546⟩,⟨Z723,Z1554,Z2409,Z3763⟩,⟨(R u50 Z903 50),(R (R Z1762 u100 100) u114 114),(R u120 Z2795 120),Z3925⟩⟩,⟨⟨⟨Z285,Z4085,Z285,Z285⟩,Z1222,(R u57 Z2070 57),(R Z3261 u128 128)⟩,⟨(R u79 Z555 79),(R u21 Z1456 21),Z2332,Z3601⟩,⟨(R u79 Z776 79),Z1588,Z2429,Z3816⟩,⟨(R (R Z985 u84 84) u115 115),(R (R (R u36 Z1842 36) u44 44) u52 52),(R u120 (R u116 Z2898 116) 120),Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3998,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1069 85),(R u37 Z1913 37),(R u124 (R u116 Z3086 116) 124)⟩,⟨⟨(R u1 Z420 1),Z4135,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1310 u28 28) u58 58),(R Z2166 u122 122),Z3380⟩,⟨Z606,Z1517,Z2359,Z3663⟩,⟨(R u79 Z812 79),Z1637,(R Z2486 u128 128),Z3880⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4041,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),(R u37 Z1972 37),Z3155⟩,⟨Z500,Z1355,Z2217,Z3509⟩,⟨(R Z694 u10 10),Z1541,Z2379,Z3721⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2716 21) 37),Z3907⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4066,(R u20 Z158 20),(R u20 Z158 20)⟩,(R u85 Z1169 85),(R u36 Z2029 36),Z3211⟩,⟨Z532,Z1423,(R Z2271 u100 100),Z3566⟩,⟨(R u79 Z759 79),Z1562,Z2414,Z3778⟩,⟨(R (R Z932 u84 84) u114 114),(R u51 (R u36 Z1773 36) 51),(R Z2830 u56 56),Z3930⟩⟩,⟨⟨⟨Z293,Z4094,Z293,Z293⟩,(R Z1229 u84 84),(R u121 Z2093 121),Z3318⟩,⟨Z565,(R u85 Z1478 85),Z2339,Z3611⟩,⟨Z790,(R u79 Z1595 79),Z2444,Z3825⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R u101 Z1889 101),(R u57 Z2925 57),Z3955⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3984,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1046 21),(R u101 Z1895 101),(R u121 Z2938 121)⟩,⟨⟨(R u79 Z344 79),Z4114,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u57 Z1248 57),Z2112,Z3325⟩,⟨(R (R Z590 u28 28) u44 44),Z1501,Z2344,Z3617⟩,⟨Z795,Z1601,(R Z2459 u64 64),Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4008,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1078 21),(R u101 Z1937 101),Z3105⟩,⟨⟨Z455,Z4159,Z455,Z455⟩,Z1325,Z2181,Z3432⟩,⟨Z616,Z1525,Z2367,Z3689⟩,⟨Z817,(R Z1654 u128 128),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4050,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1130 21),(R u101 Z1988 101),(R (R Z3181 u58 58) u64 64)⟩,⟨Z505,(R (R Z1366 u28 28) u59 59),Z2222,Z3517⟩,⟨Z709,Z1546,Z2387,Z3752⟩,⟨(R u20 Z894 20),(R u50 (R u36 Z1726 36) 50),(R u101 (R u85 Z2746 85) 101),Z3916⟩⟩,⟨⟨⟨Z178,Z4074,Z178,Z178⟩,(R u20 Z1188 20),(R u120 Z2051 120),(R (R Z3236 u59 59) u64 64)⟩,⟨(R u79 Z544 79),Z1432,(R u101 Z2307 101),Z3574⟩,⟨(R u79 Z767 79),Z1580,Z2420,Z3786⟩,⟨(R u20 Z944 20),Z1809,(R Z2858 u115 115),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3988,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z388,Z4122,Z388,Z388⟩,(R u121 Z1265 121),(R (R (R Z2141 u10 10) u44 44) u58 58),Z3331⟩,⟨Z596,Z1507,Z2348,Z3652⟩,⟨(R u79 Z805 79),(R Z1627 u28 28),Z2468,Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4016,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),Z1957,(R u57 Z3117 57)⟩,⟨Z491,(R Z1336 u122 122),(R (R Z2194 u44 44) u59 59),Z3437⟩,⟨(R u79 Z645 79),Z1532,Z2371,Z3710⟩,⟨Z821,(R Z1658 u128 128),(R (R (R u51 (R Z2615 u49 49) 51) u52 52) u59 59),Z3898⟩⟩,⟨⟨⟨(R u20 Z149 20),Z4055,(R u20 Z149 20),(R u20 Z149 20)⟩,(R u21 Z1144 21),(R u101 Z1998 101),Z3194⟩,⟨Z512,Z1388,(R u124 Z2255 124),Z3524⟩,⟨Z718,Z1551,Z2399,Z3760⟩,⟨(R u50 (R u20 Z898 20) 50),(R u50 Z1732 50),(R Z2777 u56 56),Z3921⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4082,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1216,(R Z2059 u100 100),(R Z3258 u128 128)⟩,⟨(R u79 Z550 79),(R Z1441 u84 84),Z2325,Z3579⟩,⟨(R u79 Z773 79),(R u79 Z1585 79),(R u79 Z2426 79),Z3792⟩,⟨(R u51 Z956 51),(R u36 Z1822 36),(R u120 (R u116 Z2891 116) 120),Z3945⟩⟩⟩,⟨⟨⟨⟨Z35,Z3995,Z35,Z35⟩,(R u85 Z1065 85),(R u37 Z1908 37),(R u121 Z3037 121)⟩,⟨⟨Z403,Z4128,Z403,Z403⟩,(R u121 Z1277 121),Z2147,Z3338⟩,⟨Z603,Z1514,Z2354,Z3658⟩,⟨(R u79 Z809 79),(R (R Z1632 u28 28) u64 64),(R Z2482 u128 128),Z3877⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4037,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1106 85),(R u37 Z1961 37),(R u121 Z3138 121)⟩,⟨Z497,(R Z1340 u122 122),Z2203,Z3456⟩,⟨(R Z669 u69 69),Z1538,Z2375,Z3716⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1677 1) 37),(R (R (R u51 Z2619 51) u52 52) u59 59),Z3903⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4063,(R u20 Z155 20),(R u20 Z155 20)⟩,(R u85 Z1166 85),(R u36 Z2016 36),(R (R Z3207 u122 122) u128 128)⟩,⟨Z521,Z1392,Z2262,Z3557⟩,⟨(R u79 Z751 79),Z1557,Z2411,Z3764⟩,⟨Z926,Z1765,Z2806,Z3926⟩⟩,⟨⟨⟨Z287,Z4086,Z287,Z287⟩,(R u120 Z1223 120),(R u57 Z2074 57),(R Z3262 u128 128)⟩,⟨(R u79 Z556 79),(R u21 Z1458 21),Z2333,Z3602⟩,⟨Z777,(R u79 Z1589 79),Z2435,Z3817⟩,⟨(R u20 Z990 20),(R (R (R u36 Z1843 36) u44 44) u52 52),(R u120 (R u116 Z2904 116) 120),Z3950⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z3999,(R Z61 u10 10),(R Z61 u10 10)⟩,(R u85 Z1073 85),(R u101 Z1932 101),(R u124 (R u116 Z3087 116) 124)⟩,⟨⟨(R u1 Z421 1),Z4136,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R (R Z1311 u10 10) u28 28) u58 58),(R Z2167 u122 122),Z3395⟩,⟨Z612,Z1518,Z2361,Z3665⟩,⟨(R u79 Z813 79),Z1640,(R Z2487 u128 128),Z3881⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4044,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1110 85),(R u37 Z1974 37),Z3158⟩,⟨Z501,Z1358,Z2218,Z3510⟩,⟨(R Z697 u10 10),Z1542,Z2380,Z3722⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2720 21) 37),Z3908⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4068,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u85 Z1170 85),(R Z2035 u56 56),Z3231⟩,⟨(R Z533 u15 15),(R u124 Z1424 124),Z2276,Z3568⟩,⟨(R u79 Z760 79),Z1566,(R u79 Z2415 79),Z3780⟩,⟨(R (R Z933 u84 84) u114 114),(R u36 Z1774 36),(R u120 Z2840 120),Z3931⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4099,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1235,(R u121 Z2096 121),Z3319⟩,⟨Z570,(R u85 Z1487 85),Z2340,Z3613⟩,⟨Z791,(R u79 Z1596 79),Z2450,Z3830⟩,⟨(R (R u20 Z1012 20) u52 52),(R u101 Z1890 101),(R u57 Z2928 57),Z3956⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
