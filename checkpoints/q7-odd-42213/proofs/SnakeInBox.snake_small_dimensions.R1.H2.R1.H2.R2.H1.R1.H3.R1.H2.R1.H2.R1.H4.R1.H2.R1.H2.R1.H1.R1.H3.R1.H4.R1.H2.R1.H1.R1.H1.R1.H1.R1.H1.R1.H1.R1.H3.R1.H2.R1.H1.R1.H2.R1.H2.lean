import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2696166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138552827412566) (lf 57349) (lf 57349)) (lf 56628003266567) (lf 7449747535) (lf 62129856946225)) (node (lf 756688309946753158) (lf 7449600047) (lf 972894631594852500) (lf 141304224751857)) (node (lf 14295441557) (lf 101717107957927) (lf 123709890928845) (lf 3244337)) (node (lf 12684845197) (lf 6778560517) (lf 15906676933) (lf 3309935))) (node (node (lf 10000343173) (lf 26940786663461) (lf 8781650092566125265038) (lf 679987)) (node (lf 11745239183) (lf 11215841098488869093392) (lf 999917878962077846) (lf 3350935)) (node (lf 10256632912558071889926) (lf 136901614182553) (lf 6510338127) (lf 3309887)) (node (lf 999903581619536014) (lf 5839052807) (lf 1071983720075411622) (lf 125354526933016))) (node (node (lf 2582715319200744800263) (lf 483373) (lf 123709085573265) (lf 8389615707)) (node (lf 1204243) (lf 11289668611578937106450) (lf 1117015867454554264) (lf 3293463)) (node (lf 12282159239) (lf 12819325083) (lf 53332555735073) (lf 3293515)) (node (lf 1351717) (lf 43985163288584) (lf 68727060930661) (lf 126455917625396))) (node (node (lf 1140924421) (lf 12685025453) (lf 14698586323) (lf 68726725247036)) (node (lf 46732801122323) (lf 103916265447573) (lf 68725987057755) (lf 3309861)) (node (lf 119309428007049) (lf 139100905971885) (lf 9445746397716005126304) (lf 3342687)) (node (lf 99517145063557) (lf 6241755205) (lf 1080994217999302828) (lf 1884262)))) (node (node (node (node (lf 1106053) (lf 136354475212896) (lf 1106053) (lf 1106053)) (lf 10847144907794660253702) (lf 7449862223) (lf 62129789829168)) (node (lf 11611021453) (lf 11745419407) (lf 52232641470487) (lf 141304157634800)) (node (lf 12147925125) (lf 828762948696850582) (lf 15101305037) (lf 3162419)) (node (lf 990895282853200020) (lf 11953940565911115702276) (lf 1062975421309026468) (lf 3219847))) (node (node (lf 13221601413) (lf 26391030841380) (lf 62128917192783) (lf 2056371)) (node (lf 13892968591) (lf 132503030849681) (lf 119311441764505) (lf 3211535)) (node (lf 10268893331) (lf 1116994424494424216) (lf 123710025195735) (lf 3227973)) (node (lf 158336117121048) (lf 12027736550504854511622) (lf 16712081639) (lf 98967321215016))) (node (node (lf 13355786375) (lf 1532077) (lf 132505178579089) (lf 16980599003)) (node (lf 1812127763) (lf 12550856883) (lf 6241869851) (lf 3277083)) (node (lf 7896026202252887867526) (lf 9224227824150620029082) (lf 53332488618016) (lf 3162451)) (node (lf 29139809902597) (lf 647245) (lf 68727060930605) (lf 116560447045686))) (node (node (lf 22541666230281) (lf 12684992653) (lf 981902380739747986) (lf 1153060609606910172)) (node (lf 46732801122309) (lf 828761849185206420) (lf 68725987057741) (lf 3227943)) (node (lf 7969822186296669536392) (lf 4228341815) (lf 194620404039779) (lf 3309923)) (node (lf 125906229436549) (lf 14027432133) (lf 62129856897103) (lf 117661971955796)))) (node (node (node (node (lf 1089541) (lf 138553766936676) (lf 1089541) (lf 1089541)) (lf 100616656707719) (lf 14027448519) (lf 16175177937)) (node (lf 13758472325) (lf 16040452239) (lf 51682885648406) (lf 3187075)) (node (lf 1237015) (lf 101717107974297) (lf 16980353237) (lf 3178813)) (node (lf 14966841505) (lf 125908377182341) (lf 56631493189671) (lf 125353990062096))) (node (node (lf 1105927) (lf 12416524455) (lf 5436448785) (lf 137454121795762)) (node (lf 44533509529617) (lf 132503030800529) (lf 136904298930389) (lf 3195157)) (node (lf 12282175639) (lf 4094124059) (lf 15101321423) (lf 3211591)) (node (lf 1843361) (lf 127008023044231) (lf 16175112361) (lf 123156577386536))) (node (node (lf 13355901063) (lf 3288703013) (lf 5839167571) (lf 68727732019293)) (node (lf 10134659219) (lf 33538661834773) (lf 14967087323) (lf 3244321)) (node (lf 18143619768329) (lf 1423171021246464044) (lf 141302345490593) (lf 3195229)) (node (lf 55528894341157) (lf 1695949) (lf 13429788193594314162220) (lf 126456051843126))) (node (node (lf 79790579942186610048679940) (lf 1433647) (lf 46734814781461) (lf 1153060608667254972)) (node (lf 10268876947) (lf 34638307680295) (lf 12839492372788973043788) (lf 3162411)) (node (lf 155037179789339) (lf 12819292335) (lf 59930162520133) (lf 3244397)) (node (lf 30239724216359) (lf 15906480325) (lf 7449927759) (lf 131955623329876)))) (node (node (node (node (lf 1409392645) (lf 138554572243056) (lf 1409392645) (lf 1409392645)) (lf 127005338427527) (lf 14966972615) (lf 1007699)) (node (lf 1216014783430647814) (lf 62125695688745) (lf 119311441649815) (lf 3260675)) (node (lf 47830433718279) (lf 136901614297241) (lf 53332690034775) (lf 3326269)) (node (lf 14966841499) (lf 5839118407) (lf 56631426072614) (lf 98966247473176))) (node (node (lf 1543626759) (lf 12416589993) (lf 7583965201) (lf 141303956054201)) (node (lf 7674566190327676371080) (lf 3557187603) (lf 1117015867454570708) (lf 3162391)) (node (lf 118209782161559) (lf 3959840795) (lf 1843297) (lf 3162443)) (node (lf 10805780625) (lf 4765294601) (lf 136354878750888) (lf 1474612))) (node (node (lf 1140924423) (lf 7315234853) (lf 5839151123) (lf 68727664902204)) (node (lf 7748434236364146507923) (lf 32988906012692) (lf 16846119067) (lf 3178789)) (node (lf 17593863946248) (lf 12685107381) (lf 141302345441441) (lf 3342685)) (node (lf 10773348927599370608644) (lf 1679437) (lf 139104396091565) (lf 1736788))) (node (node (lf 84122371432581) (lf 4228243495) (lf 46734747664404) (lf 8188182622)) (node (lf 14295408787) (lf 34088551858214) (lf 15101305051) (lf 3309867)) (node (lf 12550627475) (lf 6778626117) (lf 59380406698052) (lf 3211631)) (node (lf 56628540153895) (lf 8707854109071898083468) (lf 131407143362735) (lf 125358687682646))))) (node (node (node (node (node (lf 155653) (lf 125359358771296) (lf 155653) (lf 155653)) (lf 56628540137479) (lf 6375989319) (lf 62129856716849)) (node (lf 756688309946753156) (lf 4058562945784431820814) (lf 990909030104334484) (lf 141304224751841)) (node (lf 99516071190661) (lf 105015777091751) (lf 139103322218709) (lf 3260721)) (node (lf 12684894357) (lf 55531042086981) (lf 15906676901) (lf 3342703))) (node (node (lf 11074084997) (lf 22542605918217) (lf 1712209) (lf 67076786634802)) (node (lf 13892722831) (lf 11216124826914795126800) (lf 999917328870719638) (lf 3178761)) (node (lf 10256777027746147745798) (lf 833265998702641304) (lf 6376087639) (lf 3326271)) (node (lf 1318945) (lf 6912794631) (lf 16175128805) (lf 126454038577176))) (node (node (lf 9597689991) (lf 483375) (lf 132505178595473) (lf 8389615675)) (node (lf 1543675923) (lf 12282405043) (lf 6376104027) (lf 3326231)) (node (lf 14429642887) (lf 16845889723) (lf 53332622934096) (lf 3342667)) (node (lf 29140078370853) (lf 4698177544) (lf 62129722662989) (lf 131953475846196))) (node (node (lf 22541666164741) (lf 12684992677) (lf 14295916691) (lf 139105067180253)) (node (lf 29138736029701) (lf 101716973625493) (lf 68725718605909) (lf 3326245)) (node (lf 6789122479188201341064) (lf 16980091061) (lf 9445746397715736690848) (lf 3162467)) (node (lf 125906229469349) (lf 7315497029) (lf 1135039063399170220) (lf 1966192)))) (node (node (node (node (lf 1204357) (lf 138553498501216) (lf 1204357) (lf 1204357)) (lf 10847144912193109417990) (lf 6375989263) (lf 62129789599792)) (node (lf 13758505101) (lf 16040452263) (lf 47834326425623) (lf 141304157569248)) (node (lf 14295408773) (lf 855785096552431766) (lf 16980386013) (lf 3227955)) (node (lf 990895282853200012) (lf 125908377247941) (lf 1892455) (lf 92368640737296))) (node (node (lf 11074183301) (lf 22542538801160) (lf 53331750412305) (lf 1859795)) (node (lf 927837190414786694) (lf 97318390276241) (lf 136904298930391) (lf 3244303)) (node (lf 100615582834835) (lf 1531963) (lf 15101321435) (lf 3293509)) (node (lf 158336117121040) (lf 127008023109831) (lf 16175128745) (lf 100066832859176))) (node (node (lf 11208351879) (lf 1532079) (lf 1080987069898670284) (lf 16980598971)) (node (lf 3422740499) (lf 12282388627) (lf 6376087635) (lf 3326235)) (node (lf 1253401) (lf 1548349) (lf 123710025212065) (lf 3277139)) (node (lf 55528894308389) (lf 745549) (lf 68726792429645) (lf 117659958689846))) (node (node (lf 1677860873) (lf 15906349229) (lf 1744981) (lf 1153060609606910140)) (node (lf 10182836929063844724740) (lf 846776247694688404) (lf 68725718556749) (lf 3260711)) (node (lf 7969822190145161576584) (lf 4228309039) (lf 15504023779) (lf 3342691)) (node (lf 810742502202318980) (lf 14832771277) (lf 62129856897071) (lf 123159530176596)))) (node (node (node (node (lf 1409359877) (lf 131956831289446) (lf 1409359877) (lf 1409359877)) (lf 127005875314855) (lf 14966989007) (lf 141303419347153)) (node (lf 13758734477) (lf 8781505959783715618958) (lf 47834259308566) (lf 3195139)) (node (lf 30238247673875) (lf 136901614297269) (lf 16980353229) (lf 3195197)) (node (lf 10403111055) (lf 116561924366468) (lf 61029808136231) (lf 126453501706256))) (node (node (lf 1543577607) (lf 101716705222821) (lf 62128917192781) (lf 2039929)) (node (lf 2951623176328392572936) (lf 1466419) (lf 123709622493337) (lf 3227925)) (node (lf 14429659287) (lf 8254890043) (lf 14967070935) (lf 3227975)) (node (lf 10805780625) (lf 117661570228358) (lf 16711983273) (lf 125355600674856))) (node (node (lf 13356032135) (lf 4094042157) (lf 6107603027) (lf 68727731888189)) (node (lf 10403094675) (lf 29140480991253) (lf 16846135515) (lf 3277089)) (node (lf 18143619751945) (lf 1423205656064114740) (lf 141302345474265) (lf 3244381)) (node (lf 55528894275589) (lf 1794253) (lf 13429788191944442740780) (lf 131953610063926))) (node (node (lf 84122371432583) (lf 3288719399) (lf 51132995510293) (lf 8255299679)) (node (lf 99516071190675) (lf 34638307680279) (lf 12839492374438441812044) (lf 3195179)) (node (lf 1269907) (lf 105015844192430) (lf 59930162520101) (lf 3309933)) (node (lf 25841275035655) (lf 13758931085) (lf 7449927727) (lf 136353669906516)))) (node (node (node (node (lf 2483200005) (lf 138555109113976) (lf 2483200005) (lf 2483200005)) (lf 127005875298439) (lf 16040714439) (lf 1007667)) (node (lf 9731956871) (lf 26941055115281) (lf 999917878962176198) (lf 3293443)) (node (lf 47832447000599) (lf 101716973658265) (lf 6510338139) (lf 3162431)) (node (lf 855771900466610318) (lf 6912860231) (lf 60480052314150) (lf 100065759117336))) (node (node (lf 2617434119) (lf 12416524425) (lf 62128917192721) (lf 140754200232120)) (node (lf 7674638256168252850316) (lf 3959873587) (lf 1008925627905638552) (lf 3211543)) (node (lf 12282159251) (lf 4501284810151336230938) (lf 53332690051153) (lf 3195211)) (node (lf 15100813465) (lf 5436399625) (lf 136355549855912) (lf 116560312827956))) (node (node (lf 22541666164743) (lf 7315365933) (lf 6107586579) (lf 68727664771132)) (node (lf 1220629) (lf 29140413874196) (lf 9224371956933029675162) (lf 3195173)) (node (lf 17593863929864) (lf 139100906021045) (lf 9445746397716005191888) (lf 3211615)) (node (lf 99517413531813) (lf 5436448837) (lf 139104127590605) (lf 1753174))) (node (node (lf 92918464454789) (lf 3154436111) (lf 50583239688212) (lf 8188182590)) (node (lf 117110136283283) (lf 34088551858198) (lf 139103053766869) (lf 3326251)) (node (lf 12550627475) (lf 5167947781) (lf 59380406698020) (lf 3244399)) (node (lf 56627600613383) (lf 1695823) (lf 131957436039342) (lf 126458199326806))))) (node (node (node (node (node (lf 155655) (lf 126458870415456) (lf 155655) (lf 155655)) (lf 10846928735012546469894) (lf 7449731143) (lf 62129722499121)) (node (lf 1207006484530044932) (lf 12819243183) (lf 990910679573102740) (lf 141304224686305)) (node (lf 117108257235077) (lf 855785096552530086) (lf 15101305045) (lf 3309873)) (node (lf 846764701211852940) (lf 46734412128261) (lf 15369543845) (lf 3252619))) (node (node (lf 13221568645) (lf 26940786663433) (lf 6510223439) (lf 2056419)) (node (lf 11745222791) (lf 97318524493969) (lf 123709622509781) (lf 3178765)) (node (lf 10256777044238889312262) (lf 1116994424628740264) (lf 6376054863) (lf 3350935)) (node (lf 53328528744465) (lf 56630687948871) (lf 16711999717) (lf 131951596797976))) (node (node (lf 10134560903) (lf 163831125229612) (lf 132506252353741) (lf 1007707)) (node (lf 3422724115) (lf 12550840499) (lf 6241869907) (lf 3162395)) (node (lf 14429905047) (lf 12550824091) (lf 53332622934048) (lf 3178833)) (node (lf 24741763391493) (lf 5369282568) (lf 62129722662957) (lf 136351522422836))) (node (node (lf 1677795333) (lf 11611185293) (lf 14698602707) (lf 139105067180221)) (node (lf 46730922074117) (lf 846777897163571364) (lf 53332555767885) (lf 3162407)) (node (lf 7969714099905612644488) (lf 16980091053) (lf 9445746396616225063072) (lf 3195235)) (node (lf 99517413499013) (lf 7315628109) (lf 1957999) (lf 2031736)))) (node (node (node (node (lf 1204359) (lf 126459138850916) (lf 1204359) (lf 1204359)) (lf 100617059377319) (lf 7449731087) (lf 62129655382064)) (node (lf 112711552868493) (lf 12819226767) (lf 52232641372183) (lf 141303889133792)) (node (lf 14295670933) (lf 855784546461073558) (lf 139103053717709) (lf 3277107)) (node (lf 990895282853150860) (lf 117111747289221) (lf 61029808365639) (lf 1179664))) (node (node (lf 13221666949) (lf 26391030841352) (lf 6510223437) (lf 1859763)) (node (lf 1187857) (lf 132503030833321) (lf 123709622509721) (lf 3326223)) (node (lf 118207768879251) (lf 4228358203) (lf 123710025162959) (lf 3342661)) (node (lf 1319065) (lf 118211393151111) (lf 16711999657) (lf 1376296))) (node (node (lf 13355835527) (lf 12483674284) (lf 1080978823360118928) (lf 138555311210682)) (node (lf 5570224147) (lf 12550824083) (lf 8255168603) (lf 3178785)) (node (lf 18143619768341) (lf 68723570860085) (lf 141302345490649) (lf 3342675)) (node (lf 55528088969221) (lf 745551) (lf 68726792429613) (lf 123157516910646))) (node (node (lf 2751602697) (lf 15906218125) (lf 51132995625029) (lf 1153060609606779068)) (node (lf 10182981044251920580612) (lf 846777897163456660) (lf 12839366271999406669900) (lf 3309863)) (node (lf 7969822190145161560200) (lf 1432179320012849198) (lf 15436906723) (lf 3178861)) (node (lf 1026915284316102788) (lf 15906513101) (lf 7584211023) (lf 125358553464916)))) (node (node (node (node (lf 2483101701) (lf 138553901154406) (lf 2483101701) (lf 2483101701)) (lf 100617059360903) (lf 16040730831) (lf 9445818464107209818288)) (node (lf 918828891648401540) (lf 1450033) (lf 51682885550102) (lf 3227907)) (node (lf 47830433718291) (lf 101717107875993) (lf 9298167940976811344076) (lf 3244349)) (node (lf 14966546583) (lf 125358017388676) (lf 60480052543558) (lf 138548129792016))) (node (node (lf 2617319431) (lf 101716168319113) (lf 7584096337) (lf 17249018073)) (node (lf 2951695242168969052172) (lf 3691421747) (lf 136903762026649) (lf 3277077)) (node (lf 100615582834823) (lf 4228341811) (lf 14967038159) (lf 3293511)) (node (lf 15100813465) (lf 126457663250566) (lf 16712081577) (lf 131952670539816))) (node (node (lf 7305658333200028598407) (lf 7315267629) (lf 5704933395) (lf 68726792364093)) (node (lf 12013707411) (lf 33538661720085) (lf 16846151899) (lf 3293473)) (node (lf 17593863946260) (lf 1423205656064114732) (lf 141302345474209) (lf 3277149)) (node (lf 10773132750418941878276) (lf 1794255) (lf 139104396091621) (lf 136351656640566))) (node (node (lf 92918464454791) (lf 4228259887) (lf 50583239802948) (lf 8255168575)) (node (lf 117108257235091) (lf 30239992635415) (lf 123709890978005) (lf 3244331)) (node (lf 1532059) (lf 1613893) (lf 55531981545509) (lf 3342701)) (node (lf 56628003282983) (lf 15906611405) (lf 13503521126143398363182) (lf 138552693194836)))) (node (node (node (lf 4630683653) (lf 1035923583082487942) (lf 13893165199) (lf 811091)) (node (lf 96216999387271) (lf 62125695672361) (lf 999917878962176150) (lf 3318163)) (node (lf 47832446984211) (lf 136901614280873) (lf 53332690001999) (lf 3211583)) (node (lf 999887088542466190) (lf 5302181895) (lf 16040911015) (lf 1245208))) (node (node (lf 4764917767) (lf 6789194545579406164104) (lf 101553901350691461298487312) (lf 2056315)) (node (lf 7674638256168252850312) (lf 3691405331) (lf 1117012018962530456) (lf 3227927)) (node (lf 14429642899) (lf 12819341499) (lf 53332690051105) (lf 3244363)) (node (lf 15100813457) (lf 5436383241) (lf 136355549839528) (lf 123157382692916))) (node (node (lf 1677795335) (lf 3984766962290204639244) (lf 12470404365078758055954) (lf 563017030879117372)) (node (lf 29138736029715) (lf 32988905898004) (lf 1810525) (lf 3227941)) (node (lf 119309428007063) (lf 16980091067) (lf 8302034753247350751392) (lf 3293535)) (node (lf 95119098552453) (lf 6241787981) (lf 139104127590573) (lf 1835104))) (node (node (lf 92919001325701) (lf 7449468967) (lf 990910679573217476) (lf 8188051518)) (node (lf 10268876933) (lf 30239925518358) (lf 14832853205) (lf 3178801)) (node (lf 14698373275) (lf 6778691653) (lf 55531914428452) (lf 3260783)) (node (lf 30239724199943) (lf 5436465223) (lf 1974385) (lf 131955757547606))))) (node (node (node (node (node (lf 141838207991812) (lf 131956428636256) (lf 141838207991812) (lf 141838207991812)) (lf 10847144912193109426215) (lf 5302181903) (lf 62129789829200)) (node (lf 9731940485) (lf 12819226791) (lf 1761367) (lf 141303956250849)) (node (lf 117110136316053) (lf 855785096552530070) (lf 139103322218701) (lf 3326257)) (node (lf 990879889287708812) (lf 55531042021381) (lf 130307497435301) (lf 3187075))) (node (node (lf 11074117765) (lf 26940786647049) (lf 7583965263) (lf 2056403)) (node (lf 13892706439) (lf 132503030849705) (lf 136903762043093) (lf 3260685)) (node (lf 10256777044238822162438) (lf 1116994424628641944) (lf 12913153249393756520526) (lf 3178821)) (node (lf 158331889188880) (lf 56630687883271) (lf 15504023721) (lf 138548666662936))) (node (node (lf 11208302727) (lf 1433773) (lf 123709085556881) (lf 1007675)) (node (lf 5570207763) (lf 12148170899) (lf 8255152219) (lf 3244315)) (node (lf 118209782145159) (lf 16845856923) (lf 53332622835744) (lf 3211601)) (node (lf 55528357437477) (lf 5369266184) (lf 68727060930637) (lf 1490998))) (node (node (lf 2751537157) (lf 15906218149) (lf 14430134419) (lf 141304224522429)) (node (lf 46732801155093) (lf 846777897163571348) (lf 68725987057749) (lf 3211559)) (node (lf 7969822190145161576596) (lf 1564735) (lf 6913040483) (lf 3228003)) (node (lf 125906229502117) (lf 6241755149) (lf 7584211047) (lf 2064508)))) (node (node (node (node (lf 9798992004) (lf 131956697071716) (lf 9798992004) (lf 9798992004)) (lf 127005338443943) (lf 4058707078566841466894) (lf 17248952557)) (node (lf 11610988677) (lf 16040583343) (lf 51682885648454) (lf 3162371)) (node (lf 117110136283269) (lf 101717107974313) (lf 14832804045) (lf 3309875)) (node (lf 14966595735) (lf 125907840311429) (lf 61029808365607) (lf 123154966773776))) (node (node (lf 13221798021) (lf 26391030824968) (lf 7583965261) (lf 1728691)) (node (lf 26940249612297) (lf 132503030833297) (lf 136903762043033) (lf 3178773)) (node (lf 10268893319) (lf 4094124083) (lf 15101321431) (lf 3162439)) (node (lf 1319057) (lf 127007486173319) (lf 16712081637) (lf 117659019165736))) (node (node (lf 11208417415) (lf 1417261) (lf 1728595) (lf 2072701)) (node (lf 3025491222364862709779) (lf 1482805) (lf 4501428942933745877018) (lf 3211553)) (node (lf 13745439023113) (lf 68723570810925) (lf 123710025179297) (lf 3178845)) (node (lf 29140078338053) (lf 181425459019852) (lf 13429734148748914294828) (lf 125356540198966))) (node (node (lf 2751668233) (lf 8707709976289488437388) (lf 51132995624981) (lf 1139548160517701820)) (node (lf 10182981059645083369476) (lf 1499191) (lf 12839492374438441861196) (lf 3326247)) (node (lf 155037179535378) (lf 12819325111) (lf 1876069) (lf 3195245)) (node (lf 1368103) (lf 14832738501) (lf 7584210991) (lf 126458065109076)))) (node (node (node (node (lf 4630585349) (lf 136355548954736) (lf 4630585349) (lf 4630585349)) (lf 127005875364007) (lf 14027448463) (lf 1007715)) (node (lf 1216014783430656015) (lf 26941189333009) (lf 119311441748119) (lf 3252619)) (node (lf 30238247673863) (lf 136901614297257) (lf 1826911) (lf 3309885)) (node (lf 12819062927) (lf 1630279) (lf 60480052543526) (lf 92369177608216))) (node (node (lf 4764803079) (lf 11342749833) (lf 6510223377) (lf 17249018041)) (node (lf 6493974569610265067656) (lf 3959857203) (lf 136904298930329) (lf 3326229)) (node (lf 118207768879239) (lf 4228341787) (lf 1008928926708973774) (lf 3342663)) (node (lf 15100813457) (lf 5436399685) (lf 131956832239784) (lf 100067638165556))) (node (node (lf 1122313) (lf 4094009381) (lf 6107619411) (lf 68727664902236)) (node (lf 12013723795) (lf 32988906012708) (lf 14967070875) (lf 3326241)) (node (lf 13745371906056) (lf 1423205656064065580) (lf 141302345441489) (lf 3293533)) (node (lf 10773348923201055662084) (lf 14631420108) (lf 139104396091597) (lf 138550679928886))) (node (node (lf 92919001325703) (lf 7449485359) (lf 50583239802900) (lf 7449862207)) (node (lf 12147925139) (lf 34638307581975) (lf 139103322218715) (lf 3260715)) (node (lf 1794203) (lf 5704884293) (lf 59930162274341) (lf 3162479)) (node (lf 30239321546759) (lf 15906480269) (lf 132507192058063) (lf 123159664394326)))) (node (node (node (lf 4630814725) (lf 1384489) (lf 16040845519) (lf 811059)) (node (lf 113809185431687) (lf 62125695639569) (lf 972895731106496662) (lf 3326211)) (node (lf 47832446984199) (lf 136901614280857) (lf 6510338135) (lf 3277119)) (node (lf 999903581619568790) (lf 6912925767) (lf 15503777959) (lf 123155503644696))) (node (node (lf 4765048839) (lf 385069) (lf 132506252353743) (lf 1024123)) (node (lf 7674638256168252833928) (lf 3959840787) (lf 1117015867454570648) (lf 3277079)) (node (lf 118209782145171) (lf 16845873339) (lf 53332689952801) (lf 3260747)) (node (lf 123705863905425) (lf 5369282628) (lf 1941613) (lf 125356405981236))) (node (node (lf 2751537159) (lf 11879686309) (lf 14430150867) (lf 563017030879117372)) (node (lf 46730922074131) (lf 103916265447589) (lf 53332555817045) (lf 3260709)) (node (lf 101715631349909) (lf 12685058221) (lf 9445746397716005191840) (lf 3318163)) (node (lf 125905692598437) (lf 7315529805) (lf 130307497500845) (lf 1867876))) (node (node (lf 92919001391241) (lf 4228243471) (lf 990910679573217428) (lf 7382745150)) (node (lf 12147957909) (lf 34088551759894) (lf 16980353243) (lf 3211569)) (node (lf 10403094669) (lf 5704818693) (lf 59380406452260) (lf 3285391)) (node (lf 56628540203047) (lf 6376005711) (lf 62129856946257) (lf 136353804124246))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x123a40ec39f091d 0x19ba40fc3a50a3a 0xd7c17648218a22 0xc1a0f2c10903ca) (w 0x78417648238586 0x18fc33e48258212 0x20a62288490904f 0x20ae32b861908e9)) (q (w 0x20b62e0837d0afd 0xb62417c6190cf9 0x20ce15a883181ce 0x55241ac39f0929) (w 0x7c417c483781ce 0x1bd40eb824506d6 0x1a5434886970db2 0x19ea41cc0070d1e))) (q (q (w 0xb41ca483b8bce 0x19a423e847f0baa 0xf5a41ec4610c92 0x124241fc5310a56) (w 0x3e400748418c42 0x19a4313847e9087 0x211e15a82fa908b 0xb9a424c45108ed)) (q (w 0x3a11ac2eb046a 0x2136094884b825e 0x1eb2375c77f0dd5 0x21463f2884f8642) (w 0x1f9c429c6830fb9 0x215e0da816a90ab 0x165242cc31b0f59 0x41c23f485b8ace)))) (q (q (q (w 0x217e3c4873a90bb 0x5ac430c1b50fb9 0x219630e857c90c7 0x1f94433c5b30fbd) (w 0xc543e348698f5a 0x21b63ce886b8f5a 0x19e2428c8510f39 0x4c16d486f8c7e)) (q (w 0x21ce297849c90e3 0x123c43ac6190cf1 0x21e642c879c90ef 0x5aa43dc63f0cf5) (w 0x1aec090487d835a 0x22060d6819a90ff 0xb6a441c6bb0245 0x540098885856a))) (q (q (w 0x9fc13d82f8910f 0x22260d6819c84f7 0x19ba445c3f70cdd 0x19c2446c4dd0b7e) (w 0x1a74360488f8baa 0x1b06314866a8d3b 0x1d0242cc8590f71 0x9141e786f90ebe)) (q (w 0x224e16382e69123 0x21da44ac0fb001d 0xc1a203c407081a 0x1a8437d487786ce) (w 0x117c23f46fb848a 0x2266108830a912f 0x19b244dc61f0af9 0x6b40b2489d86c6))))) (q (q (q (q (w 0x1af63c286bc913f 0x1eee07f81010f75 0x11fa450c5e70cfd 0x143c1eb48a38a22) (w 0x1a8436148a589fa 0x229e12f824c8d87 0x144c454c5d70ce1 0xb0c1b182e69157)) (q (w 0x19b2457c10d115b 0x16fc33848b18aa2 0x22d60dd81649167 0x19f245bc52f0941) (w 0x18bc18448b98c8a 0x22f630d867c9177 0x156a45fc0f1001d 0x13fc1eb48c18a0e))) (q (q (w 0x231631084789187 0x227237cc6f90489 0xfbc1eb48c78a16 0x4d4095800e9193) (w 0x225608788949197 0x233608280f5001d 0x1962467c0fd117d 0x4cc0d048d18c7e)) (q (w 0x1e64189879a91a7 0xc6418f87b691ab 0x3f40b647b791aa 0x106426b853691ab) (w 0x123a26bc1a10336 0x188416c48d78a3e 0xf3c42f877891b3 0x1e1434a48db8bea)))) (q (q (q (w 0x237e00386f511bb 0x932470c64d0c61 0x137424148e386c2 0x238e1ad88e291cb) (w 0xf3c00388dd0e79 0xd0e1a1864c91bb 0x15ea473c2b505ad 0xd2c32c48e98c2e)) (q (w 0x23b616182e891d7 0x136a477c4ff09b5 0x5dc47748f182ee 0x23ce30f82f891df) (w 0x93247ac2b505f1 0x230a47bc35d06ca 0x72c2be48c38a26 0x6741a0837291f3))) (q (q (w 0x1a8434f43418342 0x1a7e16380d886e7 0xf3c35287870e71 0x18742bc46a1810a) (w 0x93247ec47511f7 0xba4173836f04c6 0x3a47fc2c31046 0xb24318490181ee)) (q (w 0x224e07b88929207 0x8a2482c0f71159 0xb2412649078396 0x242e08488ac9213) (w 0x11e2486c63f0cad 0x1924318490f8c3a 0x244e0e5857e9223 0x123a48ac37d0fbd)))))) (q (q (q (q (q (w 0x10d42a4491788a2 0x246e03783c49233 0x247e1cb891d886a 0x11d2490c37d08f5) (w 0xc743dc492386fa 0x1a5c34a8006924b 0x1a5e46f82448d2b 0x237e16d862108ed)) (q (w 0x249e03781ef0455 0xf0a494c3130f71 0x1bc1e1492b86fa 0x24be0ba819e925b) (w 0x195a498c6fb0f05 0x2424183493387c6 0xb9249ac2171213 0xb1c00749378586))) (q (q (w 0x24ee17388251273 0x19ea107c20f0499 0x10d41e2493d86ce 0x25060738884927f) (w 0x24da4a1c91508f5 0xc4c476494583ce 0x252630d82d8928f 0x9124a5c435077d)) (q (w 0x185c2bc46f58dea 0x1cf639e83ce929b 0x253e1af83590499 0x254623a86190cb5) (w 0xbaa4a9c37d077d 0x255e44e89558c52 0xb9a4acc8c505b5 0x98c173495b8056)))) (q (q (q (w 0x257e07382da92bb 0x6324b0c08904dd 0xacc1754963810e 0x259e189893692cb) (w 0x1e2e037806b0f15 0x11d24b4c3131045 0x1a3c003496b89ca 0x1bc115468f8d22)) (q (w 0x25b622888d68d23 0x5624b7c1110929 0x25b43ed4971822e 0x25ce38e836c92db) (w 0x25d61e7873b0f12 0x19b24bbc51f0a89 0xad417e497991ee 0x143427d83d692f7))) (q (q (w 0x25fe21a854692fb 0x5624c0c02f001d 0x38c0ad498380de 0x261e0e5822a930b) (w 0x2ea4c4c1730311 0x1e1c362498b8112 0x263615780ba8d8b 0x261a4c7c4370a8d)) (q (w 0x147c3d7499180de 0x118c16586309327 0x25de2708976932b 0x265e07c817301b1) (w 0x1eb24ccc4630596 0x26763e3899b8426 0x1ee232ec63f0cb9 0x22c225499f863e))))) (q (q (q (q (w 0x228a4d0c0b7017a 0x5cc0cd49a388c6 0x269e02b83c4934b 0x17d24d4c5c10cad) (w 0x117c24e49319262 0xd1c1a286309357 0x17241a78658868b 0xf3c42f875a868f)) (q (w 0x26b62f7867890bf 0x8b24d7c131060d 0xdd424249b180de 0x26d6208855c9367) (w 0x26ba4dbc45f0901 0x187c2bd49af8632 0x16524ddc2db1373 0xf124dec4930c3a))) (q (q (w 0x28405e49bf8872 0x270e2f386789383 0x126a4e2c4b10c75 0x256c4b349c78a5a) (w 0x14a424d495b8586 0x119c24f49c988ca 0x219423c49cb827e 0x185c32b49cd86fa)) (q (w 0x11e24e8c579139f 0x179c2cd49d3922a 0xb140f682e493ab 0x14c18442498492) (w 0x9940c649d780a2 0x17c42f9889093b3 0x277630e859893b7 0x179c4efc1f90b35)))) (q (q (q (w 0x278e023816a93c3 0x27962b385e70b2d 0x40c0b6802305d1 0x27a62f3859493cf) (w 0x19aa4f5c5e70c11 0x14bc2b149ed8b7e 0x10fc296856293df 0x27ce284856493e3)) (q (w 0x27d629484f90abd 0x16824fbc5c10cb1 0x27ee2f289f9872e 0x59a4fec5c10afd) (w 0xbb2010c16b0042 0x10e41e349ff81fe 0xa4a501c06d1403 0x27b42bf4a058142))) (q (q (w 0xbb417381c10c52 0x281e10b830493db 0x124a504c63f0cb5 0x5d41a44a0b93ba) (w 0x283e25289aa941b 0x622508c3750af9 0x179c3f74a1382ea 0xe7c2494a158fe2)) (q (w 0x229e14288a6942f 0xf1a50cc1070901 0x117c50c4a1b86ea 0x287e1f68564943b) (w 0xf1a1b9c373000d 0x86c1844a2180da 0x289605081a09447 0xc12513c1e905d1))))))) (q (q (q (q (q (q (w 0xa1c184428b8516 0x934514c2c31046 0x159c2cb4a2b8c96 0x25764ae82e8945b) (w 0x7bc517c3670615 0x28ce0df878c9463 0x68251ac55502d9 0x28de1b8830b0512)) (q (w 0x166251cc0270319 0x28f61cf8a3b8ace 0x28fe2df863d0cdd 0xf0a47fca2911fd) (w 0xe7c2cd4a41873e 0x12c05b4a438bce 0x13c1824a45808e 0x2926281847e948f))) (q (q (w 0x292e3c6829f0fc5 0x19a2526c13102cd 0x18942c44a4f8b02 0x2042529c66914a3) (w 0x9940f64a5586fa 0x12a450e4a57804e 0x256e189895a943b 0x233a203c525080d)) (q (w 0x1a6c0034a598012 0x1a4e34980068d37 0x912003c699000d 0x1bcc12246998de2) (w 0x91637b82448de3 0xb02379c70b0581 0x1c3c16046f78e1a 0xb0638482c08e17)))) (q (q (q (w 0xf3a384c739079d 0x1cfc1e7470d8e76 0x1ce63a083ce8e1f 0x11721e7c743079d) (w 0x1d3422e473b8e96 0x11763a4845c8e7f 0x15a23a0c7670ad1 0x1d942b447438ed6)) (q (w 0x1d2e3b485688e93 0x1c6a2b4c7630ad1 0x1e1c35c471b8f0e 0x1b963c386e48d73) (w 0x1dda397c7870e5d 0x1e1c34c474d8f0e 0xb063c382c08d33 0x1172384c7870e11))) (q (q (w 0x1e1c2b4445d8f0e 0x1ac63c486b08ad3 0x1c4a36dc7890db5 0x1e243a847138f12) (w 0x1d8e3c4876e8ea3 0x1bc2349c7890d25 0x1e2438646f18f12 0x1d263c487488e1b)) (q (w 0x1b72359c7850d65 0x1e1437446dd8f0a 0x1ca63c287288dd3 0x1bca399c7850e65) (w 0x1e143a046f38f0a 0x1b7e3bf86de8e83 0x1a9a3b2c77f0ef9 0x1dfc38146a78efe))))) (q (q (q (q (w 0x1e3bf80068e07 0x1c3a122c77f0489 0x1d7c36a470f8efe 0x1cae3af872a8dab) (w 0x1d5a39ac75f0e69 0x1d7c3ae47578ebe 0x1a6e3af869a8ebb 0x1c8a39cc75f0e71)) (q (w 0x1c9435647238e4a 0x1b8e39286e28d5b 0x1bba365c7250d95 0x1c9435b46ef8e4a) (w 0x1c6639287188d6f 0x1c1a36bc7250dad 0x24d418547078e4a 0x1d7e1e9883c8e4b))) (q (q (w 0xb5a3b3c1cb1375 0x1a5a3b4c1cb1136 0x7243b5c2b9056e 0x7b23b7c2dd05b2) (w 0x1dde174895d0046 0x19b23bec9b905ad 0x189c3bfc5e104d6 0x211423f848507e2)) (q (w 0xb623c3c5030f0b 0xf8c4484789856a 0x20f62bd857d04aa 0x116449ac3a10d29) (w 0xba24dcc491092a 0x1dfc33449bb83c2 0x296e21f855a8eff 0x1dfa52ec463001d)))) (q (q (q (w 0x183252fc47d07e2 0x72c16b4a618872 0x29961ba848294c7 0x299e4fb861b14c5) (w 0x29a6142828d016d 0xb14535c02b05c9 0x295c0c642498492 0x15ea537c2ed14db)) (q (w 0x114c46e49cf939e 0x10d41e34a7188aa 0xbb40e0857c94e7 0x11ec23a80db0c3a) (w 0x29de13385e094eb 0x196a462c8c505b1 0x129c31d49499292 0x7d40fd869694f3))) (q (q (w 0xac13381ec94f7 0x19b431482e505ce 0x9241734a7d8ce2 0x15c05f4249858a) (w 0x87c0e08a57045e 0x29fe0898694858b 0x165a540c0890499 0x2a0e2b385e703f2)) (q (w 0xf3a542c51b1171 0x5ba543c4290866 0x18a433740c98192 0x2a2e2e186069513) (w 0x19fa546c627093d 0x89417f4a8f8c06 0x44c46e4a9182ae 0x2a5615d86969527)))))) (q (q (q (q (q (w 0x1924299846511dd 0x119c09e80d891df 0x3dc0b982c7152f 0x2a6e0bf8a449533) (w 0x49c54ec0070d7d 0x1ce43b985d2953f 0x2a8e53884749543 0x39406f811706e5)) (q (w 0x552552c15b02b2 0xdca553c11301be 0x2a9c552806300b6 0x2aa615e82fa954f) (w 0x137c23a4aab8226 0x137c28d8544955b 0x2ac61058228955f 0x188a559c4dd1165))) (q (q (w 0x188417d4ab58aea 0x2ae62b88622956f 0x1ad255dca7108f1 0x1d3c2784abd800e) (w 0x2b062618abf8e12 0xe52561c1af0f19 0xfc41758ac5805e 0x19b433884830c52)) (q (w 0x1a3422f8511021a 0x1662563c5fd0a72 0x1bc1174ac983f2 0x2b36086847e9597) (w 0x43c23f4acf8a22 0x27a62b389e895a3 0x8bc569c5770c19 0x2b560378435078e)))) (q (q (q (w 0xbe251fca3f0cf1 0xdf41e34ad78c36 0x7dc17e4ad980de 0x3940fb8a9495b7) (w 0x2aac54882ff05f6 0x2a56323836c9523 0x2b7604d8089016d 0x1f7a56fc4330a91)) (q (w 0x1f64570c43515b2 0x29fe08b8a7e95c7 0x3bc0ab4ae585fa 0x73457282f3057a) (w 0x2392573c6b30456 0x56c2a4837501b6 0x23960378435078e 0x1f6a574c5e70c0d))) (q (q (w 0x2b1e1b18ae3158e 0x2432571c1f70751 0x18fc4fb4aeb89ce 0x1f642e08aea95db) (w 0xd42575c7e70fbe 0x2bc634c8aef8e22 0x37c34a4af38666 0x2b1c5754af581ca)) (q (w 0x1984579865695d7 0x15fc11383c695e7 0x117c086848306ea 0xa41ca4af78b82) (w 0x6342418af987e6 0x150457b4afb821a 0xa742e08af309ba 0x23943f382cf0532))))) (q (q (q (q (w 0x2bac56387df08be 0x2b1e321865a91cb 0x23964728ad50fbd 0x295c175862f15f5) (w 0x23943ed4ad5831a 0x2bae2e0890c91cb 0x2a4437f83690de1 0x19ea548c2550546)) (q (w 0x19fa579c27504ee 0xc9a57bc27504ee 0x2bf617682eb0586 0x16c0ac803b0455) (w 0x17443b186fe95ff 0x9541ef87638546 0x2c0e1be88fc9603 0x14fc0d28af71602))) (q (q (w 0x1db42e84b0595b2 0x9541ef8b078e12 0x2c2422989229613 0x2c0c2a4854507fe) (w 0x2bea582c8e5160a 0x1f6422f851106c6 0x9545834b098346 0x9cc56b8af29617)) (q (w 0xfc1d44ad784ea 0x94441e822b0ace 0x1cc456b82a30482 0x100c28d870d0dfe) (w 0x2c3e2fa8678961b 0x94441e86170ace 0x1bfc3bc82a30482 0x1a6437e4b118e1a)))) (q (q (q (w 0x15fa58ac2a31627 0x2c243f34b17803a 0x1c243a24b05960a 0x2c261b482f88e8b) (w 0x2c2258cc2550ba1 0xdc45024b098576 0x56411282fc940b 0x2c7600e815a9637)) (q (w 0x2c341b983811259 0x5640618117079e 0x146c1ff806f02b6 0x25960e08964961b) (w 0x2bfc09386c3079d 0x1bf413882a2963f 0xd841ad8709049a 0x2c7c0e0825115fa))) (q (q (w 0x56c0ac80db0186 0x87c0a5806f085a 0x2c8628d83ff11ca 0x2394590842d1619) (w 0xcd437986f4961b 0x151421b8b0c8de7 0x19ea582cb050a92 0x2c143f34b0d8bea)) (q (w 0x2c8638383ce960b 0x2bcc12985cb0546 0x282428d85210cae 0x9cc17f4b238c7e) (w 0x9d417c4b2584ea 0x2ca60d28b22964f 0x152447284371645 0x173412986609647)))))))) (q (q (q (q (q (q (q (w 0x172c1c188fc9657 0x172c1ed89d0965b 0x2cbe395870493a3 0x2c8a55ecabd01dd) (w 0x2c8e58288e51652 0x209c57b832d1629 0x70457e4b299412 0x15140d28b289663)) (q (w 0x23945828b2b1646 0x2c8e01e8598960b 0x2ca603180e502b5 0x1652595c5670af5) (w 0x2cd62018b338812 0x2c8a58ec0631639 0x2c042bd4b238076 0x2c6c59282270c3e))) (q (q (w 0xf7c58c4b2582b2 0x2cde2b385789633 0x2c5a59cc20b0d21 0x238c1754b17839a) (w 0x36c16188e38fce 0x13940774b3b82b6 0xa8c37f86b10e1a 0x5640ad82710186)) (q (w 0x94411381cd1676 0x2c1a358c2cf0382 0x15ec1208b3b87ca 0xf942bf483d907a) (w 0x37c2784b3d87c2 0x1cf438786950eaa 0x2d061b6867a967f 0x2bcc15185f50482)))) (q (q (q (w 0x185c38f87070f02 0x15ec38783cf0e72 0x1ac459e8b0b1656 0x1ac629084c30a7a) (w 0xe405983e70d41 0x1a8606181cd153e 0x30c3508b3d163d 0x1a414d815902b6)) (q (w 0x14ec26185210d62 0x31c22e46a18a7a 0x1a3a063c46f098a 0x1014278804101be) (w 0x17d41e483cd081a 0x55c06386230ace 0x2a0452243c98e9a 0x2bf4084800f042a))) (q (q (w 0x1f9c3c683631532 0xcd41e48111061a 0x1d4433e867906ce 0x1bfc37e832b0c8e) (w 0x8840e682a3162a 0x52c0e08251044e 0x2bdc1618295043e 0xf3612a87628793)) (q (w 0xb0c206c1450619 0x185c33e8367124e 0xf2459e83cd0af6 0x2bdc47281a3034a) (w 0x188c2b385f48793 0x19f433c86f30802 0x191c061874d018e 0x2c540ac815b0dfa))))) (q (q (q (q (w 0xb3c12882270546 0x1bbc59c46b195ee 0x19e420085f50f06 0x2bfc595857b0c2e) (w 0x151c57b8b010d62 0x1bce1b18afc8d63 0x36c10f814b0fce 0x20f23a8c06902b6)) (q (w 0xd9c542867d0c2e 0x70411581ef061a 0x10ac0ac81110ea2 0xf242a386b100d2) (w 0x1f1c16186a115ee 0x1a4a1e4c8e5160a 0x1bfc350c1170226 0x89c0e682a302b2))) (q (q (w 0x2a4c58d46b184a2 0x15ec2bf861f163a 0x1d4657f8b3d1616 0x26405983e70109) (w 0x1a4c34786a90d4a 0x1ac40ac81170226 0x1d441288227039a 0x14f429d84c30a42)) (q (w 0x11cc54885788d4b 0xbfc17e8ae70c3e 0x1c04110822702ae 0x1bfc35082510546) (w 0x1a8612881cd0546 0x1e0439a83a90789 0x10141e246a98bea 0xbf411281f70d52)))) (q (q (q (w 0x54417b822a8d53 0x185c33e86790d52 0xf34595857b0c3e 0x6942a086a1167a) (w 0x10042fa43cd95ae 0x2c7434a86790ef6 0x15fc57f81130c2e 0x1ac45928b2b0af6)) (q (w 0x151c21b8ad71602 0xf2456b86a5079a 0xf2658288e5059e 0x15e21e6c6470cf9) (w 0x159c59146a187ca 0x1aa622f84828d4b 0x55a358c5bf0cd1 0x188c22e80c7019a))) (q (q (w 0xcd419686590ae6 0xa8c41386fd162a 0x138427381a50a7a 0x1d46128863f15e6) (w 0x2cc29d842b161d 0x1a9c38180850546 0x1a9435786b50e9a 0x30c55e80ef0072)) (q (w 0x7343a8815902b6 0x13a42738251044e 0x246a01cc63f15e6 0x14f433c8b11080a) (w 0x138427481a50a82 0x49a042c63f15e6 0x159c10586ed0d3a 0x30c55e8b1d0afa)))))) (q (q (q (q (q (w 0x2bcc115815902b6 0x15fa077caff0c7e 0x100433c442b8b9a 0x1962353c5210a8e) (w 0x2c323a6c5cd04a6 0x56407781f905ee 0x1de415180690456 0x1a9c384870d0dfa)) (q (w 0x139c1678039010a 0x1d3457984e109d2 0x43453240398c7e 0x15cc311408588be) (w 0x253432c40ef8ca2 0x1d4621283c48ae7 0x15fa3b1c0c31579 0x159c311483d8caa))) (q (q (w 0x291621b83c6924f 0x1d362e688e90e99 0x239458280390791 0xf2610b830c8073) (w 0x1f7a540c05b12e1 0x6c11540398072 0x2a4e21683ce9523 0x2af60e68063045d)) (q (w 0x1d8a573c22305f9 0x8b40ac815b0076 0x2bf40e0822e95ff 0x1f9c3ec8363021a) (w 0x1bc57f4b01843e 0x2bfe01c82cf157a 0x56c11780db1661 0x52c3f3836300de)))) (q (q (q (w 0x2bfc2738039043e 0x1bc04283c6960b 0x43424140858fb2 0x13740424b0b88be) (w 0x2bf2042cb050a82 0xd9c33e4a6d94da 0x150456c8084961b 0x7042bf4085960a)) (q (w 0x2c3e1a58a08960b 0x2c461ed83df11f9 0x8b423a803b14e1 0xf1c588842502b2) (w 0x1bc1be815b01ca 0x2bfe042803915fe 0x2c040868b0f14d9 0x1bc10f814b0fb2))) (q (q (w 0x1dec2fa4b018346 0x2145808afe961f 0xfc46e4b018072 0x114c22a8b11084a) (w 0x8b423a8ad90786 0x19f258dc37d00de 0x73458d4b1d8a42 0xe4580806f045e)) (q (w 0x191c33d4b01810a 0xdbc45382c4963f 0x110c1a581a115fa 0xf5c50485350146) (w 0x43427e850f0fce 0x229e0a2821f0a22 0x229c58dcb1b0fb1 0x1e343f181a30296))))) (q (q (q (q (w 0x932453cabd034a 0xb1412f8b258552 0x110c1a5824915fa 0x143c3f383d71412) (w 0x87c288810d09fa 0x2af445383271636 0x21401c821f0296 0x23943f181a31602)) (q (w 0xe657f81a50f1a 0x110c2fb83ab0841 0x1e52042c5350146 0x7bc18642498a22) (w 0xe43ef425f8222 0x1ce43b985ce8073 0x9ba210c25b058b 0x192c50645f78bb2))) (q (q (w 0xe601c87da914f 0x11d2472c36906a1 0xdbc1264abd88a6 0x2c06325866e95ff) (w 0xf5a58dc5670af9 0x113c23a4b318c92 0x2d0e2f286789673 0x2ea5a2c3970941)) (q (w 0xfbc1ca4b47810e 0x3ec5a4c47f0902 0x2a9c1e74b4b8016 0x2d3606d815a954f) (w 0x5625a7c3750785 0x117c253849d0222 0x2d4e432847496a3 0xc4c0a28b4d11fd)))) (q (q (q (w 0x2d5601c806f0f8e 0x232623f88c90901 0x2d5e290851b0e71 0x2d66290851b0e79) (w 0x1bc01c8b510fb1 0x2ab62298aac96b7 0x2a9a5aec36312ad 0x2a141e38425085a)) (q (w 0x3945408aa2954f 0xf1c0ad8425085a 0x29143c64b5f89ce 0x29fc0ac4b61810a) (w 0x2c6c0e681c70dea 0x22ac1eb8b610fc2 0x1f9c340836311de 0x2a9c1b4836b16be))) (q (q (w 0xe45ad89150fbe 0x1512553cb5500de 0x129c23f4b5589ba 0x2d344644b5b88be) (w 0x117c25385330a6a 0x2a9c03780390fb2 0x1a041b188aa9193 0x1f9c273854496bf)) (q (w 0x14cc29a83d716be 0x14d41eb4b618a2e 0x2d844644b638a66 0xb9a464c039154e) (w 0x17043064aa7929e 0x1f6448a8a7296c3 0xe40378b510fc6 0x23243f14b519192))))))) (q (q (q (q (q (q (w 0x23265a8851712fe 0x128a5a8c7310751 0x2e25b2c111072e 0x21c01280a30822) (w 0x2d8c1ca83d70936 0x12045ad83ef09fa 0x2d9e22f84a7021a 0x2da6037853f078d)) (q (w 0x113c24d83971259 0x1f9c273863908ea 0x36c4904b6b8d02 0x25425b6c14511fe) (w 0x139c5b7ca750696 0x1c64472867c96e3 0x11d42e68453079e 0x23964a888fd084a))) (q (q (w 0x145c5b1854307b2 0x2dc41898b6b0f8e 0x1a043f384e70c7e 0x29cc3f148fd859e) (w 0x1f6448a88fd16d7 0x1f7c3c6806f16ce 0x232401c81a50346 0x68c5b3878c91fb)) (q (w 0x2cb44724b67834a 0x139c31f8b690a86 0x150456c48e586fa 0x10b41d18aa296d3) (w 0x7345b48ad9125a 0xfec04287e11636 0x1f9c4778b5f07ae 0x6943c682cf11ca)))) (q (q (q (w 0x29f43f3408586fa 0x2db44a784dd09ce 0x87c18981451452 0x10d456c48e58fbe) (w 0x23943e380850fc6 0x23f45b387df0fb2 0x195a01cc0391192 0x29ac17340858c82)) (q (w 0x28b411086089193 0x119c00748e58af6 0x29ae045818c91fb 0x2d7e15480a10175) (w 0x2a9a5b3c371140d 0xe43ed4aa7821a 0x2da604d80b68073 0x23962b385e711c9))) (q (q (w 0x151a522c06b1489 0x2db621283bf0806 0x2dc61bc85cb0af1 0xe525b9c3970935) (w 0x2cd42a34b7587e2 0x2dde10182fc966b 0x1be437a869b14fe 0x10041fe859496f3)) (q (w 0x3a59acb3516f7 0x2f405f809b010e 0x1d403d800e96fb 0x2e06106830496ff) (w 0x2e0e1c380e508f5 0x2e1628084f507ad 0x263a5c3c4af0c75 0x444185498f834a))))) (q (q (q (q (w 0x2e2e07f82e69713 0x67c0ce828d0155 0x2e36341863a8157 0x19a22a5c54b1161) (w 0x12dc5c648b18d0a 0x2e462818484971f 0x2dba5c9c5d50cd1 0x1ddc0b64b6f86fa)) (q (w 0x12b40998872972b 0xc240238168972f 0x2e6e2df85789733 0x5b25cec1390939) (w 0x1a0431d4b9f80f2 0x4e445d849e9743 0x127420c83b49747 0x119c5d3c49f174b))) (q (q (w 0x17a41cd85949753 0x2eb609b816a9757 0x2ebe017858503d9 0x2ec60b3804502d9) (w 0x7b25d9c13302cd 0x20725dac2e912ba 0xc2c0f789dd93ba 0x2ede41a83670222)) (q (w 0x58a5dcc39f104e 0xa2a5ddc0fd00f2 0x504007428b851e 0x127a5dfc13b177b) (w 0x291c4b44bc188be 0x7bc1854a478586 0x2f1619b836c9787 0x2c1a5e3c5ed0cf1)))) (q (q (q (w 0x4641b94bc984b2 0xf3c4dc8bcb822a 0x101c2074bcd8e7a 0x103e2f68399080f) (w 0x11f25e7c6dd0e79 0xdf42be4bd186ea 0x225a5eac56717a7 0x1ac5004bd7894a)) (q (w 0x2f6e281867097b3 0x25124dfc06b137d 0x424513494586be 0x2f7e0a38bc097bb) (w 0x240247dc8fb08f1 0x6540c349018212 0x132c23b418f831e 0x46c24941958986))) (q (q (w 0x2f8e31f862297c3 0x2f9623e802d08fd 0x26025f3c07d11a9 0x120c17682e7058e) (w 0x2fa6259885c9303 0xbb25f5c1bd0ab9 0x209a5f6c31b03c6 0x14b44da4bef8a2e)) (q (w 0x2fc602b83c2936b 0x158a5f9c5870905 0x106424f4bf58882 0x129c24e4bf7893a) (w 0x2fee18f82e697f3 0x58a439c4ab10e5 0x29225fec1b300fe 0xfbc2404bff8962)))))) (q (q (q (q (q (w 0xad43114c0188fe 0x301628084849807 0x301e24d80510939 0x1282604c1011801) (w 0x301a605c143075a 0x128a606c45f094e 0x13c24f4c0f8286 0x304e0d8855e9823)) (q (w 0x305642285811721 0x305e2ea85d70729 0xbea60cc06b02b1 0xeb42514c1b8c36) (w 0x307e08088a2983b 0x19b2610c45f0952 0x189c6034c238c4e 0x287e50f8670984b))) (q (q (w 0x21ea613c50508fd 0x78c1744c298bce 0x30b60dd85649857 0x178a617c46308fd) (w 0x189c3344c3184da 0x30ce1f483ed08fa 0x136a2f1c26b0bc5 0x119460344db89f2)) (q (w 0x30de0808b5a986b 0x30e6224808b017d 0x11f261dc363111d 0x87c2dc4c3d8a22) (w 0x31061da849a987f 0x310e08384a9112d 0x2e62622c4650939 0x6ec0b34b99826a)))) (q (q (q (w 0x3126342888e988f 0x1ac2625c4b50c75 0xed2626c57909ba 0x140c23e4c4f80a6) (w 0x314e109830898a3 0x5a262ac10705d1 0x2e8a62bc025005a 0x82a5d1c0470092)) (q (w 0x9940f54c598dd2 0x317618782e698b7 0x317e18781e311d9 0x23f2630c84105f9) (w 0x23f6250849d0762 0xf3a631c0fd001d 0x2242632c3e50986 0x812633c36906d6))) (q (q (w 0x31a62ca859904fa 0x10bc32b83e1077d 0x4341744c6b8b8e 0x2c02636c2c30626) (w 0xdca580c24d11ee 0x2542637c0e101d2 0x3ec34f495189ce 0x210417d4c7188c6)) (q (w 0xcf41264c738236 0x19b4334826b18eb 0x6c1b98c6498ef 0xb5c32d82d90cb2) (w 0x1dae3b582d898f3 0x196a63dc12f113d 0x12e40b34c7d869e 0x4e425684a08973))))) (q (q (q (q (w 0x32062ef858898ff 0x1b7408f8adb03ad 0x320e37c86f50d36 0xd3c16b82590cc1) (w 0xbf401f84928cc3 0x114450b4c85823e 0x32262e0857a990f 0x28225dcc51f1771)) (q (w 0x43c4dd4c8b89ba 0x22be18788ae9377 0x15ea508ca110905 0x21d42484c8d8b7e) (w 0x323e034815a90eb 0xba2648c5031885 0xd2c3374c938c5e 0x325e1f183be992b))) (q (q (w 0x270a64cc70f0e75 0x19e264dc63f0a3e 0x196264ec63f0a3e 0x139c4244c9f8b9e) (w 0x4d403b81629943 0x32961a588b29947 0x329e1fb826d0bc1 0x150a56fc4e515bd)) (q (w 0xc645c74ca98a3e 0x32b631384829957 0x1fc657c2a51381 0x32ce20985649963) (w 0x13c265ac6450c45 0xdc40d04cb787ba 0x186446b409d813a 0x183265cc6a707fa)))) (q (q (q (w 0x283265dc3e507ba 0x27ec43a42c98592 0xc14088862d092a 0x2aca4fdc51f0616) (w 0x141c50f4a0d8696 0x117c2528a48943f 0x23860bb88e09567 0x2c62618c3f71861)) (q (w 0xc4c5234b198c0a 0x2fe622f8bf8948f 0x328a619c3eb1865 0x13ec3af4ca3862a) (w 0x2cb62758b2c8ebf 0x1d32006c00d1751 0x6bc5be474d84a2 0x103e292840e96fb))) (q (q (w 0x20604080090105 0x2c42041c4631695 0xf744e84b1187ba 0x103e213840e93a3) (w 0xf3a5a5c1cb1109 0x23e25d4c4df09ca 0x142c61d4cbd8ace 0x255c3138bf29877)) (q (w 0x14445f9c66d0ce2 0x2dd265fc10d06c6 0x19c43138483005e 0x4341b1889d12ae) (w 0x5143e3489d8a22 0x248c50689129983 0x329c0c64a0d8ed2 0x1a5a661c671194f))))))))) (q (q (q (q (q (q (q (q (w 0x9d419680c31646 0xbf411482db05ae 0x33160fc82b511ea 0x3314114825305ad) (w 0xad443881f9056a 0x33163a1862290e3 0xe7c08e82f306e6 0x123c24888270742)) (q (w 0x11d4228837d06fe 0x74c16d42f388a2 0x7ec02d822a998f 0x332e08d88289993) (w 0x333652b81b10319 0x245433885bf166d 0x223c2d487e10fbe 0x223c44e87d90d02))) (q (q (w 0x29d2667c3630d02 0xd8c2d787df122a 0x334e2b6863099a3 0x20d266ac51f1995) (w 0xe466bc51f0236 0x1f1c2d485af0fc2 0xc7c18987ad0f3a 0x1f743ec8cd1063a)) (q (w 0x333c26e850b0a22 0x33462288922999f 0xf1266cc3f10ce1 0x31bc5d44cdb8846) (w 0x124a66ec92308f2 0x337e1cf8459022a 0xbe2670c4bd0abd 0x165a671c32d065e)))) (q (q (q (w 0x23ce13b827511e6 0x300401785850729 0x339e1cf859499cb 0x113c5324ce98ace) (w 0x33b624783bf19d7 0x166a677c11b02ad 0xe842f384930076 0xf3c39c83730e96)) (q (w 0x11da678c61d081e 0xc6c5c54cf38c3a 0x4541d288dc9717 0x15e267ac829091e) (w 0x33de30e83790b86 0x47467cc2bd05f9 0x13ac499847499f7 0x1a3c35780ea99fb))) (q (q (w 0x12e618d84b899ff 0x2e7a680c25103b1 0x23a44fb4b9f8206 0x32ce659855e91d3) (w 0x46c08e811f19fd 0x3416285866e9a07 0x341e22285090ac1 0x342626284cb0a85)) (q (w 0x342e139827d0c15 0x31425e3c619178d 0x9545504d0d894a 0x1cea687c6070c16) (w 0xb0c62e473b8996 0x34463458c4a98bb 0x624146826918e9 0x9a60cf8889030e))))) (q (q (q (q (w 0xbec17c803b0245 0x11402484a0851b 0x191429186789113 0x344e0db819c98eb) (w 0x11e268acc1b0cf5 0x14944484385870a 0xadc4184d178a46 0x111c22083d69a33)) (q (w 0x1dfc2ee86689a37 0x151c1ee85449a3b 0x348621288909a3f 0x348e3d1807f0f25) (w 0x34963d284b50fe1 0x349e34d86ed0411 0x32de65b870f0ea9 0x192c184820d0499))) (q (q (w 0x1a6c3704d298c52 0x12ac5c64d2b83ae 0x34b621a860a971b 0x34be2128399077d) (w 0x34c617e861f0b2d 0x34ce0ff836b11e9 0x34d6233813f0939 0xb6a66cc3ef19b1)) (q (w 0x18a43344d378396 0x9b4135818c9a73 0x9b61888a2884d7 0x34ee09b888902c9) (w 0x13b269ec1391355 0x132469fc7090e9e 0xb6400d8d2a8993 0xffc3034d4185ae)))) (q (q (q (w 0x15fa6a1c5ed0cf2 0x35161be847905aa 0xe8410085f30b35 0xf3c39e8c6f0e82) (w 0xe6424742019122 0x31bc3a14d478a4a 0x21fa6a4c39f0742 0x74416b487f8d26)) (q (w 0x353618789369a97 0x1cf26a7c0c319fd 0x17d26a8c51d0a32 0xc445134d5384ee) (w 0xddc46e4d558206 0x356618789ba9aaf 0x27e26adc1cb1059 0x46c17d4d5d83de))) (q (q (w 0x147c4134d5f856a 0x358e0e5822e9ac3 0x1682607c3b1181d 0x4e418443b38766) (w 0x359e2c782f89acb 0xbce31f851f05e5 0x5b26b4c0f102cd 0x23d26b5c16b01a2)) (q (w 0x39c0ab4d6d83f2 0x303422f8c409adf 0x35c65a2859a9883 0x8b26b9c5c91121) (w 0xd3437c4d7583f2 0x35e60fc8a3c9aef 0x8b26bdc10502d9 0x1bc50d4d7d80d2)))))) (q (q (q (q (q (w 0xc341cb896e9aff 0x17043044d818b42 0xbf43108be09b07 0x361e22c86229b0b) (w 0x12426c4c0fd02c5 0x13c4f14d8b823a 0x278e09c816a809f 0x15826c6c87f0925)) (q (w 0x2adc5f04d8f8a0a 0x117c6864d918236 0x140c22f8be49a1b 0x365645d849c9b27) (w 0x365e37382570de1 0x179c41d861719cd 0xc54098830a9b33 0x367616183049b37))) (q (q (w 0x7526cfc111142d 0x96c2bd4da18036 0x20bc40e4da384ae 0x369e0fc89069b4b) (w 0x36a615b82b914f5 0x32f26d5c3730e6d 0x1a4c4414dad86fa 0x27761cf89dc9107)) (q (w 0x282e1d3811f1415 0x195a6d7c6dd0de9 0x20ba6d8c64109c6 0x21fa517c111145e) (w 0xd9c5c44db381c2 0x30460298c109713 0x11e26dac5eb1121 0x39c6dbc37d08a2)))) (q (q (q (w 0x36ee28f897e9b73 0xb726dec4e113b5 0x10d45744dbf8382 0xe7c4f44dc18b82) (w 0x290e0fc8a429b87 0x371640e861d19cd 0x23f26e3c4351951 0x37260da81330042)) (q (w 0x3222026c04d0769 0x11e2644c5670396 0x3745bc4dcb86fa 0x44c0aa4dcd81c6) (w 0x2dbe2738b6e9b9f 0x237239fc3730e7d 0xadc16b4dd181ba 0x375639983a89ba7))) (q (q (w 0x19e2584cb091629 0x1d8a6ebc5210be2 0xdf44624763803a 0x12942ae4dd981ce) (w 0x1d3434b4ddb8a5e 0x376e2828dda9bbb 0x377e1be84e31579 0xe7c22b8523091d)) (q (w 0x378e34c876c9bc3 0x10f26f2c2b9153d 0x4ec4cb47458e8a 0x55a4cbc4630596) (w 0x37a608a8de781be 0x37ae0e683870af9 0x28ee0fd83a71475 0x15226f6c525079d))))) (q (q (q (q (w 0x37be21683c707c2 0x10b41bc86a10a91 0x37ce53f81549be3 0x6aa6fac0e71189) (w 0x1b5c0d54df78daa 0xd3468c4df9879e 0x37f627586569bf7 0x1a426ffc5050905)) (q (w 0x17b4305469183f2 0xf1a701c3ff1c03 0x381e1ee8e0580de 0x8b2704c4350a85) (w 0x7dc34a4e0b84f2 0x191c4484e0d8dea 0x130c32b4e0f8c8a 0xd3432c4e118c82))) (q (q (w 0x38564488e138c86 0x2242411c30f1045 0x18fc4e14e1784a6 0x386e2e48c669c33) (w 0x181a0cbc197016d 0x387e3058e1d84aa 0x1d56387875509dd 0xde41df4e218a4a)) (q (w 0x38961f087549c47 0x3612713c4e50a91 0x38a608d8037006a 0x1b9a19bc33702e1) (w 0x171c69f4e2b8de2 0x38be1ee86069c5b 0x822718c5c70cae 0x114467e4e2b9c56)))) (q (q (q (w 0x38d61bf83729c67 0x342a71bc02502d9 0x94416b4e398872 0x1dde3bb81629c77) (w 0x165a25cc0ff0971 0x179c4e18e3d8c2e 0x1a6438883549c7f 0x390e0fc89dc9c83)) (q (w 0x1a526c4c07d1b11 0x80c5054e45823e 0x9e414085969c8f 0x2a7654e828c9c93) (w 0x8aa725c25b0c19 0x21c60e5856710e2 0x2192726c37d14e9 0x3a434a486586fa))) (q (q (w 0x16c08c81569c9f 0x394e01f822c9ca3 0x123c72ac03d1a9d 0x8ba72bc4511052) (w 0x124a72cc013039a 0xe9c2494e5b8806 0x2af272ecbcb06e6 0x1a144634abd8986)) (q (w 0xce619c84ce918f 0x1a861c186a108e9 0x2d76342850b16b9 0x2cca72fc4c70c45) (w 0x21ba599ccf5074a 0x14942478cf5880a 0x1a54599873c9cc3 0x100c67a4b3388a2))))))) (q (q (q (q (q (q (w 0x124c02d8e529cc7 0x19ea729cbcb06e6 0xf3c6a986a10c2e 0x1a843864e658f06) (w 0x17d419d87790c3e 0x1bec0b78b1f0c8e 0x196a732ce650d96 0x39a62718e678c82)) (q (w 0xe8458884c3167d 0x3942288ad91246 0x377c1e74b3f8806 0x173432c4e6b86e6) (w 0x39be1c184749cdb 0x2b6459f8b111cd5 0x2cfe06f80e50806 0x188c38583351179))) (q (q (w 0x4541678477098e 0x39c622885671052 0x131c2be89650c45 0x1c2a4b2c0db08e6) (w 0x32d419cc61b0672 0x1144167836312ca 0x190419c862292cb 0x39c44b287e709c6)) (q (w 0x37ac350869b1666 0x45416784510ace 0x382a19cc8290232 0xcd4385496595ee) (w 0x8bc139820a9ce3 0x18cc3794e738456 0x39cc0e080db0296 0x45407286930dce)))) (q (q (q (w 0x46419c8db7029e 0x14241eb43399052 0x33d473544f989f2 0x39419c87e7165a) (w 0x123c08a81191b6e 0x37e219cc4511052 0x55403484030a7a 0x2ccc08a8de90926)) (q (w 0x28ec19c8477032a 0x11442b386a11bd6 0x33d6034822e8a13 0x142406f85231665) (w 0x159c51d8deb0d42 0x1c22284c33908a2 0x16c0ab4b338806 0x21ea6f4cbcb06e6))) (q (q (w 0xfc1154e6b86ce 0x46402d84931ceb 0x1b9c0a78e729cef 0x39dc59f86930926) (w 0x39e606f80e508a2 0x188c19782c115dd 0x11d42bb85750cbe 0x2432160c4c3099a)) (q (w 0x196232fc4730aee 0x2c7c738832d01de 0x2bcc14f86f90bea 0x11d40e3863f0356) (w 0x1de411381590cbe 0x1ce436b8bcb1ca6 0x2cb407283cf0e1a 0x37c73c81c70582))))) (q (q (q (q (w 0x149422882cf1b6e 0x18cc37987e70a3e 0x39e40e080db0296 0xb0619c85091b6e) (w 0x71c13a86a11a2d 0xbfc30f82bb045a 0x7dc642805b1cee 0x11445f08db7167e)) (q (w 0xb06160811b1052 0x148c6338da31cd9 0xb0616087ac8673 0x14263278c750ea9) (w 0x188c0ec82410e15 0x1b9c37084c71ce6 0x1d0c0378399179a 0x46c5e586930d36))) (q (q (w 0xf842478119022a 0x19bc31e86788cbf 0x2bbe3428c3a8e17 0x22443b68643193d) (w 0x196259fc4e30e12 0xdfc32f4c3b8c86 0xb3c23b8479073e 0x327e4148451091e)) (q (w 0x17543f18e2f0a11 0x13745d4870b0b7e 0x38be1cf8e728a13 0x82a736c4511039) (w 0x34040ec822d047e 0x1b847368e719ce6 0xb3c34986e70d36 0xb0464f80e5029e)))) (q (q (q (w 0x20a408c81150236 0x123c1cf865e993f 0xf3c3778e728cbf 0x246c1ff83ce9cf3) (w 0x388273dc48d1796 0x188a710c53d0c9e 0xcb41978b1f0b1e 0xa7c14d8b3f1a2e)) (q (w 0x18fc1e786d70356 0x14f422887e70a4a 0x8bc1158e2104e6 0x39ec5948017003e) (w 0xb0423c819507c2 0xa6e64f845108ee 0x39cc37385250e19 0x5c00f811b0536))) (q (q (w 0x394423b83e11cf6 0x114423c8c9f032a 0x2cfe03781568537 0x11cc1e1429b8536) (w 0x252710c48d029e 0x5d4007824d013a 0x624013826502e6 0x6c41b1818d0de6)) (q (w 0x2763e387dd0fce 0x1bce14d8e21193d 0x1f9a710c5231cf5 0x24343ee809d0a16) (w 0x36c28b814b0c66 0xf8c28f811b0222 0x1bcc23a8e2107b2 0xa6c0728c9f08a2)))))) (q (q (q (q (q (w 0xdcc6808e76813b 0xf3a379c6e31ca6 0x39406f86f31c0e 0x124c20182cf0582) (w 0x327c2618451013a 0x39c2703c29b08e6 0x1a4c34d86e70dc2 0x394e1bb83ce9c43)) (q (w 0x327c24984030a46 0x39406f809d0de6 0x11d416782c10536 0x8b204ec4511c0e) (w 0x55a14dc22b1a02 0x114423c84930772 0x27604e87ac8583 0x1bce1e783a106e5))) (q (q (w 0xa5c284827d0459 0x1f7c3f381ab11ee 0x188c15b86f904e2 0x37a43ac84ef098e) (w 0x1d2c1cc815b0d9e 0xe7c73981c30d36 0x4541dc86930dce 0x46c1f0848f0232)) (q (w 0x20a423c84770cbe 0x138c5e6450988a2 0x123c6db83990a12 0x114423b847907c2) (w 0x197e1298e408a13 0x257c185861b1619 0x8ac0f787b90f8e 0x11e42848017003e)))) (q (q (q (w 0x20a408d811108a2 0x327e07387b88a13 0x52c04e83290a12 0x164c73945098c66) (w 0x21bc20288909a03 0x65473d82c09bd3 0x114423b847907c2 0x148c6f64e078a12)) (q (w 0x18fc71983ce9bdb 0x327a73bc5230a4a 0x1ee264fce07013a 0x16547394e07813a) (w 0x224437884090dce 0x39ee115822f04e6 0xb7415b82531a2d 0x8bc1398e0712be))) (q (q (w 0x11e41f0801f0456 0x327c072806308ee 0xf3a284c4510a12 0x390264fcbcb0732) (w 0x8bc15b825304e6 0x7c4af82dd0456 0x139427383b9193e 0x39c23b847909be)) (q (w 0x1144414848f0f72 0x27604e85090a3e 0x39c6e545098f5a 0x209c1408de8993f) (w 0x138c1a78de990de 0x101414089749c0f 0x39f615d86f892eb 0x1cf436c86e91ce1))))) (q (q (q (q (w 0xc444564e7f8e12 0xbd414d4e8181fe 0x1bbc7384e838c46 0x3a162b487430db2) (w 0x3a1431184c71cfd 0x3a0a065ce210196 0x39fe3a186e1098e 0x3a0e1bf839911b9)) (q (w 0x3a1e14e85d30c0d 0x11441bf83990195 0x39b41dc803d07c2 0x32e4148451091e) (w 0x3a0c1b9869b1cfd 0xe7c1dc845106fe 0x32c1f0803d023a 0x11e44148451091e))) (q (q (w 0x32e6db845108ee 0x39fe3f38e810f8d 0x3a061d281f51121 0x188a62ccc590de9) (w 0x28c44504e898666 0x39fc3ce4a319c7e 0x3a2e1b98ba89cff 0x3a3631e8b0d060d)) (q (w 0x19c44ab85bf1609 0x396430283c6960b 0x11cc72b8013162e 0x1a143f185090196) (w 0x11cc26e80db160a 0x18161b187dd0196 0x8bc17b8a8f078d 0x11cc009801b0456)))) (q (q (q (w 0x3a1c3054a8f9052 0x2a3c6a74b05880a 0x20a4228848f007a 0x2a3c57787e2951f) (w 0x142406586050fbe 0x4c54846058fba 0x4c00d822e951f 0x18143278e7e9523)) (q (w 0xbdc68046058a12 0x6c39c822b0dda 0x209c72b84050026 0x1f9c27584e310de) (w 0xf406585090c0a 0x18164148451091e 0x1f742b08423078d 0x3a1e3738e729a03))) (q (q (w 0x181a302c2cf0c09 0x3952747c3fd080a 0x20a423a848f003a 0xb3c065850908a2) (w 0x3a46d946058c0a 0x3956284879c9b67 0xb72748c6050f71 0xf3a749c1c304a6)) (q (w 0x19fc33e84050c8a 0x3a5e12a822e9d2b 0x1144247803d10fd 0x5f42344e999052) (w 0x93432583491206 0x16841818301042e 0x17741db86070bca 0xe5c2b585890b7e)))))))) (q (q (q (q (q (q (q (w 0xdc457f417d86ea 0x1774181c7250603 0x1f842b5817d0b12 0x1f7c62487e3073e) (w 0xd2c1ba84870f8e 0xb6c16c81c10396 0x11ac74c80c10572 0x1374414848f0222)) (q (w 0x5f6228847708f2 0x20e474183691171 0x47444281cb0386 0x20a4247803d056a) (w 0x114423b847907c2 0x11a40be87dc88d3 0x1ba44e18e7282fb 0x9cc62486f50fc6))) (q (q (w 0x186c15b834b04a6 0x8bc11587dd0fbe 0x5c44282db05ba 0x13740be81c9070e) (w 0x123c01e847708f2 0x32d20bec82908a2 0xdf41bb8e831a92 0x8ba392c0e108a2)) (q (w 0x35240e5857f1632 0xf7427784c70c46 0x15c3928475078e 0x36c228886102c6) (w 0xc9463787750eb2 0x181431982ef056a 0x1144247803d0222 0x36cc263ce911052)))) (q (q (q (w 0x142472a8e9102fa 0x20a4228848f007a 0xdf4710417d8c9e 0x96c2e84605803a) (w 0x22e60e5876705ba 0x11a644281c908d1 0x2832481c3b91c5d 0xda41e64a0d86fa)) (q (w 0xad40e1883895ff 0xd346f448398396 0xae416c87e709c6 0x123c0e481c31d32) (w 0x114423b847907c2 0xadc70387e69633 0x123c58c82db05ba 0x114423b847907c2))) (q (q (w 0x164c43783549633 0x1a6437487111ce6 0xadc1398e930dea 0xb6c16e822b045e) (w 0x123c01e81c9002e 0x312622884791052 0x123c01e8db31631 0x1e9a58cc82908a2)) (q (w 0x5f458c8469098e 0x1bd2263c5091d22 0x3526413834f06d6 0x131a6f4c09b00a9) (w 0x2bfc41c82d71a92 0x47423480e90d2a 0x5f47488b19056a 0x1144414848f007a))))) (q (q (q (q (w 0x39fc3dc417d8a12 0x1bac40f8e72898f 0x207e35d86bf0e1a 0x1bd474086e91ce5) (w 0x207c0904b198456 0x6c23a8aad09ca 0xf472b8013003a 0x20a40618451091e)) (q (w 0xa743c08d52903f 0x101432386fb0e72 0x139433f867d1d2a 0x2ab457b82f703f2) (w 0x6c548822b08ea 0x207c72b8013003a 0x123c41485090196 0x19f2065c17d08a2))) (q (q (w 0xd5240fc647065a 0x207c2738ba90e32 0x3a6415c82d90732 0x11dc24781c90386) (w 0x312474c4e0788a2 0x36cc70382db0572 0x20a4228848f007a 0xd5412982289893)) (q (w 0x13946e34e0785ee 0x3a540f884050bea 0x381c6b688f50cfe 0x2bfc41c82d71a92) (w 0x31bc34a87830e2a 0xad408e846901d2 0xf428480cb1892 0x5f44148451091e)))) (q (q (q (w 0x1d3c1cc87088197 0x1d2a0bec3e109de 0xe641cf84698e72 0x194c624c6230e2b) (w 0x188a6a4c3e102fa 0xa6437a4e078e96 0x138c39e4e21853a 0x142c3ee4e2f89d6)) (q (w 0x374e1a68dd29caf 0x90c19989270415 0xe7c1dc8604924f 0xf3c377820a8c0b) (w 0x2212105c399073e 0x26273fc0e90392 0x238c3dc409984fe 0xd2c6df8a5284ff))) (q (q (w 0x3a0a471c5d5111e 0x39d2529c3770742 0xcc1154dbf806e 0x36fe6df84930076) (w 0x39d61e78b3d1cdd 0x2cc2740c6850fb9 0x15845c98445087e 0x1f743ce81b50fbe)) (q (w 0x1f9c3f18e811cae 0x1dc2748c5170a3e 0xe1c15c88b90d2a 0x11dc23c82db167a) (w 0x149473a48b98396 0x36fc45c8c6f0a46 0x14242288e910396 0xf8c30648b98196)))))) (q (q (q (q (q (w 0x32ee65d87549ceb 0x316e2c4802718b5 0x32ee70184c31975 0x39d65438e75079d) (w 0x11e2748c3e31541 0x1144749c4771c4a 0x32c28f85230a4a 0xa643238d169d33)) (q (w 0x70c169822d0c46 0x124c6df805f0076 0x33c41e78a5318de 0x3a4292852308a2) (w 0x3a74dc37701c2 0x2df45a38e9d80e6 0xf5c3c684410146 0x32ec1ec8295053e))) (q (q (w 0x5cc74d84750eaa 0x6d4098826902ee 0x1f743e3879d1cae 0x148c28f851708a2) (w 0x142474c80db0a4a 0xa563f388b90196 0x319445cc2b906e5 0x11e43b382db070e)) (q (w 0x36325a3c1cb08ee 0xe1c15c8e998806 0x114423c82db168e 0x35442774b478396) (w 0xdf423a8b3d0986 0x38463786950eb2 0x72c6df8b4701d2 0x32c2848451052a)))) (q (q (q (w 0x124c08e868e852b 0xf84277817d0e9e 0x3a6e08e80ce82fb 0x11e40ca851f02f9) (w 0xad46428e7f08ee 0x19dc2cd417d88a2 0x394a74fc1f91ada 0x394e63785230a4a)) (q (w 0xbec0fc86751989 0x12341df4cc585fa 0x130c27783dd198a 0x31bc3ac8e5308ea) (w 0xad464280cb02fa 0x32c28f829508a2 0x2cf426184ee82fb 0x11d41c18dec9ca7))) (q (q (w 0x1d640e584511ca6 0x2ea47374ded98de 0x1a546f6851d1aa2 0x72c44280e118de) (w 0xad473f8c8502fa 0x5f60658451052a 0x114415c8e831b19 0x7d44ed859a852b)) (q (w 0x354639e88910e82 0x1d0c2cd82230789 0x188c2928d509b1b 0x70c1a686531a92) (w 0x139c14a82db05b2 0x11e40ca847709d6 0xa5c21e429588a2 0x7cc1e2822d0532))))) (q (q (q (q (w 0x22441d0805f0e8e 0xadc29282978e1a 0xf1221ecdbf0386 0x1d1e24983ff0066) (w 0xb641a68d49052e 0xa546df81c3087a 0x65423b84eb09ce 0x39ea14ac45108f2)) (q (w 0xadc1a782731632 0xb74115822f0c3e 0x40e4801705b6 0x11e40ca84eb052a) (w 0x124a14ac45108ee 0x1a4c373887f1206 0x3a422882d31b7e 0x3a64717429781c2))) (q (q (w 0x3a42288dbf0d2a 0xa5c23a843d81c2 0xa5e14a845105a6 0xa54481cc6f1ced) (w 0x36fc16a8a089633 0xa5422884731632 0x2c6628480cb02fa 0x48620181210925)) (q (w 0x31bc00383cf0d7e 0x37b607080e908a2 0x394e1d0805f0785 0x173c0fd83a713a9) (w 0x18fc31186590e82 0x114471787390ee6 0x37b429284eb0986 0x13ac21e81c305aa)))) (q (q (q (w 0xa5c58c84750986 0x5f40658509052a 0x10f4491429588a2 0xa540e58dbf168e) (w 0x5f4065850908a2 0x10241b98d8c852b 0x124c6a8811d07fe 0xd343298d490c46)) (q (w 0xb6427384eb0386 0x11dc23c8885032a 0x114415a8c851cfe 0x32140be80cb1206) (w 0xa5e14a8451056a 0x7c4483827511e9 0xd341a7869b0df2 0x72c44282d701c2))) (q (q (w 0xad473f8c85052e 0x5f6228817d052a 0x124c50b83b91ce1 0xa5e670879e852b) (w 0x381a21ec51f0195 0x1b82481c6730bce 0x100c3a349d58e56 0xa6c01d84928e8f)) (q (w 0x1b841d08b1980be 0x2d1e00087470e72 0x30c37086ed0529 0x21fc3028492852b) (w 0xa54302c01d08a2 0x741bb8b470e72 0x1a143e9429588a2 0x142426346e18f9a))))))) (q (q (q (q (q (q (w 0x19d43114ce182fa 0x2aa608e8aa89a93 0x38d46a4c2bd1a92 0x8aa6a8c4510e96) (w 0x33ec1b9801f002e 0x36340fc8d509b1b 0x2d1c39c83cf1aa3 0xf840ca852508a2)) (q (w 0x3636228847708f2 0xdca703c013078d 0xddc39c4e3583ee 0x11445298d490e96) (w 0x381a737c5250a46 0xf741df4e0787ba 0x149429187551ce3 0x87c32784750196))) (q (q (w 0xaec3114e7b88a2 0x1d547038cfe9d07 0x11d429285231ca6 0x193c6708d8d08a2) (w 0x87c04e80cb02fa 0x894111825c9c0f 0x1c6437d8353078e 0xda41f383e507ba)) (q (w 0x2aa43aa8cc503e2 0x363470380c519f6 0x11d4292852302fa 0x1234228864f19c2) (w 0x89610f80cb1cf6 0x747378d030925 0x33846c68451044a 0x87c065864f02fa)))) (q (q (q (w 0x282c5478cfe844b 0x363411281f919f6 0x338404e817d0196 0x3aa112c21f0c9e) (w 0x89212eccfb151e 0x89610f80cb0a3e 0x10f26c6c2bb1d11 0x9640ec443d843e)) (q (w 0x188c19786f683b3 0x76436c86df0ad2 0xa542668e111cd2 0x1400e8ce1013a) (w 0x32c0be87471b7e 0x3a120ecc451043e 0x31424986230772 0x27422886050186))) (q (q (w 0x133400e821f02fa 0x2740be80cb052a 0x21fa302c1d9043e 0x181472d86f78186) (w 0x27400e80cb03b2 0x2c620ecc451043e 0x1ad438486df0806 0x1400080eb0d5e)) (q (w 0x31438a8be28c0b 0x1ad637b8cff0926 0x1bb4386869d0241 0x4c00d8e730dce) (w 0x13ac30286b50006 0x33840ec84750986 0x32c04e817d08a2 0xe842494121843e))))) (q (q (q (q (w 0xdcc73b41d9823e 0xdcc3a08d488c0b 0x14945a383cf0e7a 0x32c0be84510a46) (w 0x1a7600e8121043e 0x1a7235ac129001d 0xa746a9469d86ee 0xbc45488d170cf6)) (q (w 0x35243118cff0576 0x1d040fb81f10f02 0x38bc35b825d0e72 0x114473b863f09d6) (w 0x32c261809d02fa 0x11d411287e7043e 0x149422881210d3a 0x3a0a090c21f0196))) (q (q (w 0x15c520425d8c86 0xc4409881b502c6 0xbc63e3879d0fba 0x148c29282950f72) (w 0x87c065817d013a 0xa5621e812101b6 0x181234ecd9f02c5 0x7e467d8a0b151e)) (q (w 0x48410f80cb052a 0x8aa090c2250fce 0x253c02b83711786 0x23b417381630382) (w 0x147c3ee81b501fe 0xb0c1888d551196 0x2743ce80cb0f8e 0x87c0be87b90fbe)))) (q (q (q (w 0x1b7e4d38162852b 0x149473b87391aa1 0x11e40ca84eb168e 0x11443f3829508ee) (w 0x89410f817d0196 0x50418541218242 0xa566688120844b 0x15c407580c50c45)) (q (w 0x18fc73b890d0d6e 0x32c2288475070e 0x48410f809d02fa 0xa8c55846ed9092) (w 0x9f413c887a8e2b 0x18fc57982290e8f 0x3bc739806d0e2a 0x18fc2b989f70b9a))) (q (q (w 0x8b41dd860c8e2b 0x89c30183c6934f 0x249c33d85f5134e 0x71c1a88243065a) (w 0x159c38a86550afe 0x30c06284930c46 0x1ce43c0863f000a 0x37ac2b38e72818b)) (q (w 0x3ac00080130036 0x1adc38c8707018a 0x11442928e770dde 0x48427580cb0986) (w 0x11cc10f809d02fa 0x194455c40c58dda 0x11440628dca844f 0xdf409040c58242)))))) (q (q (q (q (q (w 0x319c0e3842a8c07 0x2aa4249840306fa 0x3145968451023a 0x87c06584c30242) (w 0x11446df86048857 0x1bb4215821f0196 0x32a35bc121070e 0x1bb4215821f0c0a)) (q (w 0xce2302c121070e 0x124c30d82ff0806 0x181408f8c8503ee 0x2cb422886b70aea) (w 0x87c0658121018a 0x11446338e648c0b 0x1ade09080c5165a 0x1b54059c1a90165))) (q (q (w 0xa8a38ac6f9162a 0x1b1438186cd0166 0x1c5419d80c90d92 0xffc205849305ee) (w 0x2a3c0f886b70806 0x33fc00980191cb2 0x170432a861f0ace 0x15f46df86510b9a)) (q (w 0x139c04e817d0afe 0x10ac10f80cb0986 0x114430284790dda 0x1aba00cc121018a) (w 0x340c07584931666 0x181423c80190036 0x114437684c30856 0x87c04e817d0196)))) (q (q (q (w 0x6609080c5165a 0x1dda059c56f1229 0x4c40da847901b6 0x1f1c3ee82c30622) (w 0x147c05987b90f3a 0x32c0be809d08a2 0x276090856f043e 0xa5426180190ea9)) (q (w 0x87c0658525087a 0x1f8c1108cba8167 0x187c5ae8d0305fa 0x2cf435081c10036) (w 0x180c23c80db0166 0x10f43dc87e70fba 0x32c2288295013a 0x64090821f02fa))) (q (q (w 0x27607384768033 0x31bc059c2b51909 0x16602c83c4818b 0x31a2062c4510189) (w 0x186c16b40c99646 0xc441878e548197 0x5f62c882088243 0xa563cf80e70f79)) (q (w 0x102e3d280e70f85 0x10ae3df80e70f41 0x19bc044808b0bc1 0x11445f0443d831a) (w 0x124c08886de8bc3 0x18160e089fc8c07 0xc6c5f682ed0fbe 0x1a862d389148ca3))))) (q (q (q (q (w 0x64c47b82a5016d 0x64e0438187031a 0x226235bc0a1016d 0xab412646c5826a) (w 0xcdc74d46df854e 0x11e400f86951552 0x2cc15a80c505b6 0xb0219bc6cb08a2)) (q (w 0x5d412642c18236 0x23dc0c681890112 0x1c562d387e08ddb 0x1efe48a8777873e) (w 0x35320bec17d0c45 0xf8423c47c383c6 0x18a40f1843c9133 0x10f61b182e705da))) (q (q (w 0x4863dc81210f8d 0x12e2493c1a50f19 0x9ac33744b9835a 0x282e01e8db2934f) (w 0x4444144a41891e 0x2ae63df848e9563 0x9a258cc45108ea 0x111c1eb426982e6)) (q (w 0x2d1e2f5860a9667 0x9325aec2c318a5 0x822509c8f71426 0x33ec5548bc384f2) (w 0x31a61bf83c298a7 0xf3a65dc0190f59 0x2abc68f8bcb07fa 0x147c0a680e50a8e)))) (q (q (q (w 0x147c414879d19c3 0x1f9a681c45111ae 0x1e72456c7c7115a 0x147c6a3837f179a) (w 0x11dc26f847907c2 0x222a681c4511a06 0x10f40ed80950c52 0x2094176818d05ce)) (q (w 0x222e08e8a52887b 0x3a6a4cbcb1ced 0x2d9c09d894f104a 0xdcc3f0803116ba) (w 0x37c07282c31cba 0x11443ce87c71cee 0x7641b94d519976 0x1f7a6a9c0df01ca))) (q (q (w 0x187c17f83391856 0xdcc642803f0566 0x46c5f080df01ca 0x36c6a88e770f3a) (w 0x38cc2928cbb08a2 0x50451443398c7e 0x5d40b9824d001e 0xbb4412818903b6)) (q (w 0x1f8415f8e5c904b 0x2d9c11385cd1a2e 0xd2c4a7865904e2 0x317c3ef8387104a) (w 0xb0c26e863f08a2 0x8440a08308857f 0x209607b8109001e 0x6c43e382c3057e)))))))))) (q (q (q (q (w 0x39dc3ee879d0582 0x114419c847908ee 0x18fc7198d031976 0xce6068800e857f) (w 0xb0215fc2bf0f71 0x114443c8c2b9aa6 0x1e626a8ce770032 0x48473b8d511856)) (q (w 0x10f215fc451057e 0xb9c0d88629118e 0x1f743f383631cae 0xd8c62e479981b6) (w 0x30ae1088224918f 0x3c06880d3033d 0x23240ed83011856 0x6c41b182c31a9a))) (q (q (w 0x1f9c16087c7118e 0x32ec3cc87dd0f3a 0x1ee415f85171a06 0x25422080bc8f33) (w 0x5f204ac1db0466 0xbec17e867506d6 0xbac11a809482fb 0xf5c053817d0566)) (q (w 0x1a4c1e786e707b2 0x256007803106e6 0x2a417d83670341 0xbac1eb824d0566) (w 0x784048808f0292 0x5dc0b980950012 0x6c40c6818902ea 0x37c07283631cae)))) (q (w 0xb043ee87e701b6 0x121c43c811b0bc2 0x148c28b801908a2 0x4843dc82ef0a4a) (w 0x340c65d82bf0f32 0x123 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(6,1035946675980648595),(12,66526292647977),(16,7969822190145161576581),(28,8412530502476195242009),(38,126457663250575),(39,7969822193993922060423),(44,43985162870791),(64,92369178460297),(65,1026939476591943827),(66,68726725247067),(72,5608355186195257008180),(76,1216014784571498502),(78,414377900465627161),(85,67102983767830900373586054),(89,391858251249393671),(98,15089828512194930057237),(99,1751951388109856789),(100,88859848212345678522023959),(101,67623992074276),(119,37782953708079925550268453),(144,6825840290661906432052),(190,5963263656866654314376557530103814),(199,1004423673317326988),(201,5131994374424177701526197203173509),(202,52232909922324),(203,57732701861173651116753032),(236,47834259185671),(242,101167217877125),(256,136129397790455515307314723099993044254741),(261,222855504012169952133688647686),(263,1040433780048076967),(274,855785096552431751),(275,37782953708079925550424114),(290,220455974060076),(292,995412625301930000),(302,563003834994483255),(303,855784546460033047),(308,67103500276664414485250195),(309,1067474069577007252),(310,824258249356419222),(317,30239925592079),(319,6567824606745649446964),(325,1076461478293684399),(326,84023517582450822507331602),(330,8264952076524132671509),(331,42540326452410889806135926146932146200),(333,88255274414892394825711620),(354,33853944789827131569438764),(356,1126004373065261239),(376,448179028277095073374661951512),(377,4612122918174616887351),(384,12819292332),(385,1040432681274671254),(411,123627312175762159421546549),(412,83023128215684),(416,8191174119527472611470),(417,138555311210687),(418,124258908332187),(419,563017031214342189),(441,224851335888900),(450,382851053470777349),(473,71939609680763667063554182),(484,8523251546600273993878),(486,6308741179),(487,224306412503116),(515,4058707082415199346758),(517,8855247886883912065045),(518,968378385771675814),(519,7584014415),(528,33853944789827131569438781),(533,8412526029114077519893),(542,5132043907440586483128774136430740),(558,14351972260597132320786),(564,3763586205431351590988),(604,614085967227608361769584763030),(611,68173345226776),(612,3542193743102302847003),(619,67707742001203571661652110),(621,9224385468831423414426),(636,15101305038),(644,756671263690891289),(677,9335178524913900683425),(692,213861857525859),(697,563009333827764284),(753,1135039063399170237),(763,76473450268042321884119180),(769,455610297135174793464098979910),(770,743162665576996932),(808,465520164900329174361292283972),(814,68726725247036),(815,558479892791304238),(816,563000534513369133),(839,213856219611140),(840,463901000940683289),(841,216055242866692),(842,218254266122244),(843,2140029502323630850052),(844,213858904293420),(845,222652312633348),(846,455610297135174820403543203922),(847,7748447747163028619411),(848,127004935102533),(850,56631627014151),(851,67076719501344),(852,990910129817288852),(854,3350799),(856,1153060609606778989),(857,3252501),(858,84122774061188),(859,6494042131851214160008),(860,3186967),(862,3252503),(864,1153060608666992819),(865,3350807),(866,7010591510957722378375),(869,3350811),(874,3318049),(875,3350817),(877,3219749),(878,3252517),(879,132503634845865),(880,9482765964655509372982),(881,3350821),(882,3186983),(884,3252519),(885,3285287),(886,9335043388883304874129),(887,3350823),(888,216057927548972),(889,27204041026120539034501124),(890,217707194990636),(891,1992356458997481521156),(892,222105241501740),(893,224854020571180),(897,3285297),(899,3350833),(900,213861052039244),(901,9335115471767988977758),(902,216060075294796),(903,220458121805900),(905,3219773),(906,15369314406),(908,3350845),(909,3187007),(913,3350847),(914,215427259129071414683868766214),(916,3252549),(917,3318085),(919,3187015),(921,3252551),(922,3318087),(924,222657145061452),(925,14757823148216879308818),(926,217709342736460),(927,27204004159657834113449988),(928,218259904036963),(929,224307217989731),(930,33853465129440271045066768),(931,8388993063),(932,216060880781411),(933,222108194734179),(934,68726255132717),(936,53331616120840),(938,4575224926977527496780),(939,3318109),(942,3318111),(943,9445872508950864920789),(945,3099363781346339233798),(946,3285359),(947,486444288650321940),(948,454900949786730537),(949,18135842856281024290144260),(951,18135842856281025699545094),(955,125905423491143),(958,486444289120182308),(959,77380587633869427754893516),(962,633901773527669423100053332116),(963,633901773527669425848832401556),(964,32989040254996),(965,92368640614409),(987,1121498015665127448),(989,84122639433780),(991,761156171486257221),(993,1031427681043259561),(1038,56631157776466),(1039,6308732987),(1040,1139548160517644476),(1041,855784546662424726),(1042,6789226077374672871573),(1043,8389378110),(1044,51682885672982),(1045,563009333223923780),(1046,563012082606972964),(1047,6308913214),(1048,382838957232504857),(1049,382838957366747161),(1050,56631157776406),(1051,382835107532316694),(1052,143617669242663352779558404100),(1053,67077793439806),(1054,4612140933121606918180),(1055,15101321420),(1056,51682885394454),(1057,117107988676740),(1058,77380587570808037050065044),(1059,34088551882774),(1060,50583374045204),(1061,84122774159492),(1062,10268893316),(1063,136901614051368),(1064,101712878960664),(1065,141304224751712),(1066,141303955292256),(1067,8302007711854148894856),(1068,101715093651496),(1069,60480052568134),(1070,8117540287063797440665),(1071,192970331111500),(1072,10805780576),(1073,7969822186296669438048),(1074,55531042136100),(1075,16711491684),(1076,8053882920),(1077,101715093667880),(1078,101708449775640),(1079,8389509214),(1080,3800484172986658922534),(1081,1121520016703504534),(1082,60479448473622),(1083,828762948696719423),(1084,101716972601368),(1085,8389509182),(1086,972878684850667656),(1087,1992356458997280194564),(1088,855768601864618126),(1089,3172948079714691497988),(1090,30240126828564),(1091,30240126607365),(1092,999917878961578119),(1093,27204041057642987513110551),(1094,1139548157295566941),(1095,9445872508951536042172),(1096,3320765255823988736044),(1097,103366442524819),(1098,117110136283270),(1099,990910679707459732),(1100,418881500093194260),(1101,55529901023268),(1102,1153060608130326709),(1103,972861642219094152),(1104,62129319952446),(1105,1139529467276443796),(1106,14832804046),(1107,1139515171947372722),(1108,9445872508950931939516),(1109,1153060609002676412),(1110,828761847171612726),(1111,1139527815995498665),(1112,9335178533710866424028),(1113,1153060607593250925),(1114,8302007694811517321352),(1115,1013428677844189334),(1116,1842001388075270148),(1117,950360688727212182),(1118,6308741171),(1119,84122639843460),(1120,77380587521269540660576461),(1121,16980353230),(1122,382843355748802580),(1123,1139511323186765972),(1124,846777897163571333),(1125,100615582834820),(1126,117108257235078),(1127,10268876934),(1128,8389492796),(1129,8191322747111268884622),(1130,7969822190145161461893),(1131,53332153090118),(1132,45633759518740),(1133,33854018585810625662386222),(1134,3320765255821304053764),(1135,414377898519330836),(1136,9298176942126604370075),(1137,633901773564567414845756317716),(1138,508966138433806377),(1139,32989040255012),(1140,4612194984565687156772),(1141,103912238432364),(1142,828762948898160788),(1143,16980336855),(1144,1126021967399051474),(1145,463901001477644326),(1146,34088551882790),(1147,16980091054),(1148,454917442998018089),(1149,486444290798026772),(1150,8523395679932774531204),(1151,828762948898046100),(1152,12147925126),(1153,122105677245192745599516722),(1154,1139511873076895891),(1155,454892702644117542),(1156,7010591510958058078358),(1157,1139511873076895877),(1158,8389492828),(1159,54431530385428),(1160,1139534965237235890),(1161,486444289657053225),(1162,15301517381),(1163,51682885673030),(1164,62128917282848),(1165,43985163067417),(1166,508960088904769561),(1167,896278454763593753),(1168,55531511914516),(1169,55531511914578),(1170,136901614182452),(1171,79171347030041),(1172,136901614297140),(1173,55531042029576),(1174,38487470710809),(1175,999903583431557270),(1176,33854018585804027250196524),(1177,563017029805252677),(1178,1787976885586771972),(1179,846777897297813668),(1180,99517815898244),(1181,6936804533563372503174),(1182,12818792558),(1183,62128917102600),(1184,382836208453320729),(1185,125350500278292),(1186,1031425482020004013),(1187,1121496924677243028),(1188,563000534983155732),(1189,62128917102660),(1190,67627213692996),(1191,12685058222),(1192,563003285440069692),(1193,55531042111558),(1194,1130506872711053460),(1195,77380587498732848476881044),(1196,382843355278901268),(1197,1121499673590669445),(1198,828761849185280148),(1199,382835108740366361),(1200,8707709976289488437393),(1201,8117414157133011886213),(1202,423373002743554056),(1203,1121499673590669476),(1204,1121500773102297238),(1205,436895898602676292),(1206,117654254428230),(1207,83019436843078),(1208,247715573369208839),(1209,1765445692438265902),(1210,33551012250551835888664630),(1211,563003285842878496),(1212,1153060609606779054),(1213,30240126844950),(1214,139103053717710),(1215,62128917299232),(1216,544758000333941088814342766726),(1217,22542136057878),(1218,238708374114467845),(1219,454892702174330888),(1220,990895282853150867),(1221,7674638263316085088398),(1222,72845455256526777146785932),(1223,53332622385169),(1224,454892702174330905),(1225,963862685744357416),(1226,1126024165952250003),(1227,14295687315),(1228,117110270509203),(1229,127005875298344),(1230,127004800630824),(1231,136901614051380),(1232,594278926303732231058777817224),(1233,1139529467275935891),(1234,855771900198150286),(1235,76473782453557433801638036),(1236,563017031214735452),(1237,999917878962200726),(1238,67077793366063),(1239,1121500773102272665),(1240,26391030841369),(1241,990910679572709445),(1242,68010194893611054185111712),(1243,972895731307806868),(1244,1787980734951243780),(1245,7859141737249454235781),(1246,495452589698629654),(1247,62127104794641),(1248,7674638264415596716168),(1249,67077793439838),(1250,1153058408905744568),(1251,8302007728900404797638),(1252,1013430327178879174),(1253,972895730301067411),(1254,55531041751060),(1255,563009333827960868),(1256,68726255394893),(1257,125350030491668),(1258,2662693),(1259,896317493198864519),(1260,8117414164280978440340),(1261,4095641104608263618604),(1262,56631157776422),(1263,495452588557656105),(1264,508963387439767593),(1265,65289927187904618030112904),(1266,62129320009766),(1267,65288783476258500376731781),(1268,62129320009798),(1269,62129655570480),(1270,633901771609009859605614600260),(1271,9445746394417134698656),(1272,77380144799408473029337248),(1273,9445746394416664912032),(1274,9445746396066469306528),(1275,563017031214735420),(1276,1071983720075149383),(1277,69822476674255792359874647),(1278,563012082606833700),(1279,846777897163456665),(1280,62126970511368),(1281,62126970707985),(1282,8781474434586324025489),(1283,8523251547150365376687),(1284,8389361724),(1285,25692293347692855265779733),(1286,77380586962747861326274601),(1287,1013431976379195542),(1288,66498779337617297264885796),(1289,9335043388884110278804),(1290,1080990368634101844),(1291,56630687973398),(1292,7969952822025031950489),(1293,13221101576),(1294,968391031027835033),(1295,77380587521266241387331744),(1296,43985028849681),(1297,8523224525002509566087),(1298,8191210148874247389329),(1299,8449437547608159715461),(1300,828762948898250902),(1301,76473819184913246393303190),(1302,60480052568102),(1303,6789226069122697814039),(1304,6789226060327880024158),(1305,123705863905296),(1306,636369190424472543453699539080),(1307,8191183131675536392342),(1308,8117414159882596286597),(1309,463926292795170823),(1310,56631627538470),(1311,9335043396576530505822),(1312,1906761930002791852081350944415765),(1313,508963388580618281),(1314,53330877554705),(1315,1121500773102297223),(1316,9335065929974743187604),(1317,131951059410985),(1318,7969822202790015082644),(1319,9445872513899338367173),(1320,1130533264211607716),(1321,3320805793169309999122),(1322,1135032458745126981),(1323,125355601207437),(1324,10268876933),(1325,77380144799411771899838671),(1326,117112149426308),(1327,42540427933789595742189732397735125202),(1328,62129655119889),(1329,454896551270432809),(1330,990909030103941189),(1331,4612194980714644938793),(1332,7047444454062500708488),(1333,8117490733720645304465),(1334,5030602148861385268364493989281940),(1335,564567155771016743521914978452),(1336,3136320334185749331972),(1337,62128917086216),(1338,56826302738913760392159300),(1339,1080994217999302821),(1340,1153058408234655928),(1341,31131979875570177766735876),(1342,633901773084911518939671339176),(1343,1787959290313760772),(1344,247720521641435143),(1345,508963389520142377),(1346,6510305342),(1347,1837530776884428881),(1348,1139540462862303411),(1349,508967237811044429),(1350,1130522268155822230),(1351,22542538678277),(1352,26391030702085),(1353,1837521980321570894),(1354,1432212305697226798),(1355,968371786755506323),(1356,14429888659),(1357,53198897996225465208152199),(1358,212944427136656475319624056836),(1359,3173083187703512612868),(1360,37480722248671019093557292),(1361,27808430148951558582222852),(1362,15089819488501457166344),(1363,959367887847833774),(1364,47832917008403),(1365,34088551653395),(1366,53332421550148),(1367,53332421550112),(1368,83019436843093),(1369,1139534415213011092),(1370,4501460462632102674469),(1371,45633893752854),(1372,6235422883113262006341),(1373,25692551701197325070286852),(1374,52232909922372),(1375,4575211414528975290444),(1376,4575220423377497473100),(1377,1318928),(1378,125358017388709),(1379,68725651243067),(1380,463924642386993193),(1381,26391030824985),(1382,990910679573217461),(1383,1139529467276443829),(1384,8117540287063797440645),(1385,4169419068205819101221),(1386,564567156693371961605902041236),(1387,3691388975),(1388,454910296977645593),(1389,247725470047715335),(1390,6494033124651959386247),(1391,508960089911697440),(1392,8412224257701466939417),(1393,807167736395659412763515887655),(1394,14646962519995230396420),(1395,2029367050631890780169),(1396,62129655570512),(1397,68727060865116),(1398,68727060865084),(1399,1139543212245655733),(1400,274751466596843564),(1401,8187682863),(1402,1787975782988161030),(1403,6308634671),(1404,15302434957),(1405,68916889244808477129744544),(1406,74960337607122626161082516),(1407,6308716599),(1408,1139540462862188716),(1409,59380406648917),(1410,7383104139014794921884396546482217),(1411,37480832969667857997201452),(1412,33851952311759398404145168),(1413,990910129817288885),(1414,12818792542),(1415,14610325770565971460142),(1416,55531042119757),(1417,167679415926828),(1418,4132331908230449299472),(1419,486444287844851717),(1420,761160020246847573),(1421,56631627382820),(1422,67076719501374),(1423,7382483003),(1424,167681563672652),(1425,56631425687559),(1426,1085469776657350801),(1427,247725470584791078),(1428,382828510462550021),(1429,59380540940324),(1430,68726255427661),(1431,2662705),(1432,139105066926284),(1433,1013429776953229457),(1434,463924644199129120),(1435,59380540940356),(1436,116004651442244),(1437,37480832969669508069965868),(1438,55531578957860),(1439,22541666271252),(1440,11732678730510846312494),(1441,16040018014),(1442,999917878961684551),(1443,508963388110798895),(1444,8412688192243149996164),(1445,454893802491289620),(1446,81915763957768),(1447,13221019656),(1448,14462706768234515324934),(1449,454914145604108324),(1450,121502545199136),(1451,222657614962764),(1452,217709812637772),(1453,1121517267924459668),(1454,8523224525002711048342),(1455,8892267488468502978700),(1456,563012082606932016),(1457,14967038156),(1458,999917328869679127),(1459,1040432681274720431),(1460,6493974569610130817159),(1461,131947905449992),(1462,53331616104480),(1463,6789217039383924580437),(1464,68726255534157),(1465,999917878962176071),(1466,130307430326404),(1467,463901001544548359),(1468,2089231806845254059076751080964100),(1469,56631426162767),(1470,936845489315389576),(1471,92918531629193),(1472,7010591510958326538409),(1473,454914145603756037),(1474,123709890928846),(1475,1153058408234418329),(1476,828762947890700311),(1477,846776247694729369),(1478,1139547610023649464),(1479,1139547610023395481),(1480,9335065929974743072916),(1481,9445872513900143747292),(1482,4624924235346818366299457996398740),(1483,123709488251033),(1484,65288783485265699161669767),(1485,130298906689604),(1486,8191327264458147291289),(1487,65288783476248604302254213),(1488,1139547611097399480),(1489,65289927187904617560219783),(1490,69521204589670402033369222),(1491,8486475169637499846790),(1492,1837521980522930254),(1493,62129319985231),(1494,65289927187891973176492167),(1495,108313439436965),(1496,7969822190145161560199),(1497,7969961814928219381908),(1498,68915560935102388437680260),(1499,55617339674526364237086783),(1500,6789226046583313539159),(1501,6789122479188201316485),(1502,100615448576132),(1503,12282159236),(1504,972895731307823254),(1505,10847144917140509089798),(1506,1432179319744348187),(1507,62128715882575),(1508,37480832969667857997201445),(1509,1842020078028251140),(1510,28413077566733106960080900),(1511,161084493905996),(1512,990910679573217349),(1513,55531914567716),(1514,56631627522084),(1515,1013430876867567764),(1516,62126970576913),(1517,9445872506202488479932),(1518,1031425481885761669),(1519,7969961830873688367239),(1520,391858252256043033),(1521,68726054076466),(1522,990910679573217413),(1523,7969822195093433688197),(1524,8302025742199402438809),(1525,8302034753247350751377),(1526,8449455562006065258644),(1527,14966300734),(1528,9194487876),(1529,633901773121805020831254225044),(1530,77379554490087314904318097),(1531,972895731106570390),(1532,1121518367436087446),(1533,9187325324955051303060),(1534,6789163011584847675537),(1535,9335174021313602404500),(1536,972894631594926228),(1537,549493036112338997),(1538,8302007727800557535380),(1539,999917878962176135),(1540,972894631594926233),(1541,999917878962151559),(1542,1121518367436087431),(1543,1040453574143393927),(1544,972895731106242695),(1545,1153045214564942040),(1546,633901773121827542679561085076),(1547,1139543212782297220),(1548,17593863946257),(1549,67624126308374),(1550,8191322758109539254407),(1551,1139529467276443801),(1552,139102651064473),(1553,1153060607593439420),(1554,1130525566757953671),(1555,1013428677710069908),(1556,68727060881470),(1557,855785096552456327),(1558,9445746396616225063065),(1559,990910679572709523),(1560,138554573168781),(1561,9445872495206566863053),(1562,999919528296767623),(1563,1121517267924459673),(1564,8892253978219376681096),(1565,68726724984891),(1566,1139529467276443844),(1567,136354878750761),(1568,75264118773202451481403598),(1569,990910129817165977),(1570,999919528296767638),(1571,8302007711854148894868),(1572,302087596051928944325132083250),(1573,1153058408100200601),(1574,77380587633793002971570244),(1575,126457663250599),(1576,9335065929974743187652),(1577,88859811269309687924940806),(1578,7859141737249454194841),(1579,7969880750134456926341),(1580,30829748465705265861550086),(1581,71335072983970160288530573),(1583,1031424932129874068),(1584,423386197419933718),(1585,84122639941766),(1586,1837528577726980174),(1587,3320765255824324354092),(1588,46733941866501),(1589,563017031214538822),(1590,1121513417486016676),(1591,1842018980395655174),(1592,959366236768223379),(1593,423386197889835033),(1594,7382720599),(1595,9445872513898734149806),(1596,2535603286540910613948541442342918),(1597,972861642084778119),(1598,563017029805056045),(1599,8302034750497363517593),(1600,8449626711987856973988),(1601,16617114660564635238629881849370001412),(1602,391858251249369095),(1603,56630687997974),(1604,4612194981816908029993),(1605,14832083004),(1606,130298906689572),(1607,184665178586120209),(1608,9335065929424987136153),(1609,950360688592978068),(1610,1139548160517701693),(1611,59928753053766),(1612,27204004159657838140555282),(1613,563012082741289047),(1614,68726859505751),(1615,454910297111961625),(1616,563003285574426644),(1617,6752269527285920596103),(1618,1153060607592603709),(1619,72544293960510362747142292),(1620,53332488675408),(1621,1139547610023387289),(1622,1130524467044843668),(1623,7674633757517434462344),(1624,7674633757517434527889),(1625,9445746396616225054880),(1626,53882177339442),(1627,37480131907821365780660300),(1628,436896998047211552),(1629,92367097618517),(1630,463926291520200745),(1631,1153060608197435573),(1632,14429642806),(1633,633901773527669423098173849748),(1634,1010189298707611369461237751830),(1635,454892702778163205),(1636,463893304023654407),(1637,423386199433338905),(1638,68917073743762315646640276),(1639,139104932995253),(1640,55531511930965),(1641,1126026365982359730),(1642,436896998315450393),(1643,463924093772029977),(1644,1153060606586691772),(1645,14026326024),(1646,250093207523088300872695193606),(1647,56630687506451),(1648,29319661241968585615794197),(1649,33539064520742),(1650,7969952822025098928276),(1651,60480052543575),(1652,60480052568151),(1653,990909025942659141),(1654,66498779058364432614293574),(1655,391843405828882440),(1656,279804675676847006251380523012),(1657,54432000286740),(1658,216195324518277137),(1659,62129185644621),(1660,30239120080915),(1661,47832447107091),(1662,563017029335531597),(1663,1918569481602930360324),(1664,77379443800584879616851976),(1666,1139548160517742780),(1667,9445818456959444689056),(1668,53332421533776),(1669,62127776063527),(1670,1139534415213011140),(1671,307043285955912527111399260236),(1672,76171514195257415530119321),(1673,8302034716959037333646),(1674,60477300727830),(1675,3505273228957730586668),(1676,382838957635182617),(1677,123709689569425),(1678,77380587633869427217891501),(1679,53332622811168),(1680,29319771904421380357472300),(1681,8486263457566811160592),(1682,9187559531922454118424),(1683,30829305680793252013326340),(1684,76473819184913245789298838),(1685,30224768984008543076139012),(1686,62129789739056),(1687,53332153065540),(1688,495452587550883862),(1689,56628540252207),(1690,999917878961954963),(1691,454892702778335252),(1692,1153060608667254963),(1693,67103352950413652806238343),(1694,8191327264458348617881),(1695,3542193746401240399948),(1696,247606143699950350403966746630),(1697,67077793480783),(1698,3984951630218375176245),(1699,5839142991),(1700,37782437136191065027698692),(1701,454896551270432813),(1702,846777347407683748),(1703,1918569482702643314692),(1706,8449433044008532385925),(1707,27203967239140392348729348),(1708,7859137233649826865285),(1709,4612194980716322660393),(1710,1071983720074371111),(1711,391847256133115929),(1712,68725987008574),(1713,454892702644117512),(1714,7932928714643804045465),(1715,4095641109555126394930),(1716,7969822190145161576595),(1717,7969822190145161552008),(1718,463904850171043881),(1719,382835107062530056),(1720,67103352950408152362049574),(1721,309519165997544756920166334510),(1722,463901001410486280),(1723,14905532195049400811564),(1724,463926292795285545),(1725,65289853400915678338285701),(1726,216195324652494865),(1727,108307264380953),(1728,4827785482278566801817606686490711),(1729,563012083211083824),(1730,3210048751038498021398),(1731,549493036447842323),(1732,6789163015433339715717),(1733,423386199232012307),(1734,441397847553171511),(1735,9445746397715535364256),(1736,391851654649405465),(1737,9335065929974877429893),(1738,67103352950426848959185046),(1739,1328595429071634469),(1740,62129319895102),(1741,855784545857093785),(1742,855785096552554662),(1744,10773132750418941878293),(1745,55531914371117),(1746,56631157776446),(1747,3800484172986658979881),(1748,31131795439656287464644612),(1749,179771359150084),(1750,463926292661051433),(1751,161082346160172),(1752,68726725238869),(1754,279808000370424894123485380652),(1755,55531176370196),(1756,454911396824915993),(1757,62128917241888),(1758,309518561313305554164793163820),(1759,391858250309730311),(1760,563012082741321825),(1761,62129320009815),(1762,60480052510807),(1763,62128917282903),(1764,69823768117495883099472025),(1765,55531042127892),(1766,2089231806845364757556692634509333),(1767,247715573369307155),(1768,222852783928994738480156295172),(1769,68723436593188),(1770,14647174208971610841094),(1771,67077122302031),(1772,454910295635566617),(1773,1013428127954239648),(1774,309515537338333352333466976260),(1775,68726255476821),(1776,6912958551),(1777,200664764760108),(1778,25993897608793307228454916),(1779,382819713698390024),(1780,7305658333200229924999),(1781,454917444138770437),(1782,15786408082237463954542165518253727750),(1783,53331481591816),(1784,454917444944371744),(1785,14646962510098753290244),(1786,382843355748802585),(1787,222657547345936),(1788,3542180229004751282192),(1789,562996686625349657),(1790,563017030879060045),(1791,1013427028241186964),(1792,62127776325680),(1793,62128782958640),(1794,43985028849689),(1796,62128917299292),(1797,283753167957860360),(1798,143617668984422448746939432964),(1799,553985640220704812),(1800,68726725271643),(1801,68726724976693),(1802,309517654139239919536151314476),(1803,27203708975711765798461486),(1804,68727060881502),(1805,309519165997544756920166375479),(1806,508967236401504301),(1807,62129789599789),(1808,1783487578738401321),(1809,55530706542662),(1810,4575224926977527496773),(1811,436895898468458528),(1812,391843405828792327),(1813,30829748429675369062522886),(1814,309519165997571786765207502926),(1815,1783494178157273166),(1816,563017031214809165),(1817,563017029469773901),(1818,15089684372816524361732),(1819,65289263105105319632732293),(1820,62125561405457),(1821,270245118056210477),(1822,67627347927078),(1823,62129319952422),(1824,558479892791279660),(1825,463922444504588329),(1826,14647106637931078631428),(1827,56630687752199),(1828,56631426015279),(1829,508950742452011053),(1830,6936804533558808641621),(1831,14647097629632178044934),(1832,391835709247488007),(1834,756688308402839637),(1835,16980353120),(1838,123616465476733266517180420),(1839,441403896880578610),(1840,68725315878991),(1841,8389255239),(1843,68725651497020),(1845,12818817134),(1846,56631157776469),(1848,51132458647620),(1849,88859811120683203371794438),(1850,123314603001751481291939888),(1852,2069028632356399382493496514510854),(1854,1819484489450373164),(1855,382836208453361669),(1856,141304224686176),(1859,118478493701241618152095750),(1860,441397847553171506),(1861,29319882602901317951209476),(1862,9261094287950891630686),(1863,62129655373895),(1864,37480722248671019093499948),(1865,37480242588286357860892692),(1866,1837520330114523198),(1867,490917101146767368),(1870,689131017068421252),(1871,3800457159635366223913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696166,get4 s2696166 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696166 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89c311858d0e95 0x19e440f8c3b066a 0x25d433c40958c7e 0x2544458451091e) (w 0x123c33c84050e72 0x20a427584e308f2 0x114431f88271092 0xd9c0888822812b)) (q (w 0x36c45688271052 0x9320a4cccb0f8e 0x3c10680d30692 0xc046948c2b0616) (w 0xb0c6a688c903b6 0x20a40888363118e 0x1f1c0a480950fce 0x32ec3ce8ccb0242))) (q (q (w 0x972048c7b90122 0x245417840d38e96 0x2d743f080ff18be 0x4860a587c70262) (w 0x159c0a4c5ab0fc1 0x2454328857d0fc6 0xbb45f681c10fbe 0x345c34e80d28313)) (q (w 0x34042e085c900ae 0x6d428b86890fc6 0x1ce4327851f0fba 0x58a069c5250a46) (w 0x9a2113c077025e 0x16ac06942338252 0x1f434e87e10d42 0x9c41138233001e)))) (q (q (q (w 0x282432c894f09ba 0x18cc22881890696 0x38cc3ee81b50a2e 0x3fc28f81210c7e) (w 0x89c1b1893a81a7 0x1f9c28f87dd036a 0x216465d80ff01a6 0x34e3dc80910032)) (q (w 0x11ac41481110971 0x32ec0da8633090e 0x17d2090c0d30122 0x1e041e3878d0872) (w 0x15c03f839f0502 0x123c6a3886f0e72 0x38cc271847302c6 0x2544148b190222))) (q (q (w 0x34c228863f104e 0x32ec048801910b2 0x2ac40b140958242 0x1f9c1b1893b00ee) (w 0x48400c8859012a 0x24665d809101a6 0x36c2288ab908f1 0x1ee40698cbb0122)) (q (w 0x25613e82088123 0xdfc23c80130785 0x6d4285823281a7 0x6261bf8d568243) (w 0x8d606f80e506e5 0xf0a134c5ef0cf5 0xafe1d084930066 0x114431f84e31891))))) (q (q (q (q (w 0xbc63a18cb48583 0xf1c02b813102c5 0x36c6f681ad07ba 0x24422882bf08f2) (w 0xcd60a583150a46 0x11e41a4c0e70f39 0xa5a25cc09108a2 0x11ac07382950362)) (q (w 0xcd43e34295859e 0xa5e22884750972 0xcd606d81ad02c5 0xa5225cc25905ad) (w 0xa5607387a50d0a 0x1786342843f0ac1 0xf1c02b886b02c5 0x36c15f8ded07ba))) (q (q (w 0x4c40da847908ea 0x142472a87ab0f62 0x24400c8451052e 0x93214bc5230a3e) (w 0x274a284c301125e 0xd9c36246518b62 0x3c43f0800f1852 0x108c30185a714b2)) (q (w 0x274c34487bf0ac2 0x114432786510fc6 0x6d423984dd0c66 0x1a143f34603862a) (w 0x147c30187548ca3 0xa5c292852307c2 0x15c410046038a2e 0x188c719890d0403)))) (q (q (q (w 0x2124168834f069a 0x244228863f1412 0x6d4119800e8ae3 0x142c2d88a548d3b) (w 0x1a760da8ca30d3a 0x1a7440c8121001d 0x48603e81b51946 0x2c8c3c885a71a45)) (q (w 0xf140908cf10872 0x2ff452980570926 0x36c070833518de 0x52c04884511092) (w 0xddc1bf83150262 0x145c1bb83cf06fa 0x149414b86030ae2 0x48628f87dd0a46))) (q (q (w 0x147c29285231c49 0x294c15c82c0866b 0x4843e342c186fa 0xd3410086228243) (w 0x21244868c7d05a2 0x35243ce42019412 0x148c1bf82c10926 0xb46228863f1c66)) (q (w 0xb422b8c5ef0c11 0x80404882970242 0x38cc14b85250a46 0x80622880910c7e) (w 0xb461008335052d 0x124c2ae803319b5 0x121c2358a53097a 0x148c6f6863308a2)))))) (q (q (q (q (q (w 0x142c0d880e1052e 0x2743cf88490f4e 0x484168820108a2 0xcd604885170a3e) (w 0x181c2f385a70f45 0xe0c1ed83e30856 0x21242858295066a 0x145c1678633090e)) (q (w 0x1e9c28f879f052e 0x114404882d1013a 0x269a090c2010242 0xc341b8830111ee) (w 0x1eb2100c6250c5a 0x38ba090c0190242 0x11d407080e90d2a 0xf437b429588f2))) (q (q (w 0x123c0738a0a852f 0x244228882908f2 0x1c544e942d18242 0x11442478473073e) (w 0xdb2168c2d10242 0x20a219ac723056e 0x11dc04e81211482 0x27604882d108a2)) (q (w 0x38cc14a84e30581 0x4862288d470c7e 0x27600c809d0f59 0x352a14ac25703ad) (w 0x319431187431a8a 0x9e433a83690de2 0xbf417d86e70dde 0x1144246839f02fa)))) (q (q (q (w 0xf3a0bec525056a 0x4741b981891ce2 0x640be849301a6 0x24404e84510166) (w 0x15fa069c5250a46 0x1bd43a185c503a2 0xdac1b486230bea 0x1d5474a864518ea)) (q (w 0x19fa0bec783056a 0x38ea04ac8f5012a 0x26437a80b504a6 0x1c404a836b06d2) (w 0x5f41ee83e7078e 0x1b4435186e70352 0x1a5434786930d56 0x6423c80e9018a))) (q (q (w 0x4841cf8d47056a 0x47422880b3122e 0x6604e80911052 0xdf40c4837305e1) (w 0x351c1cf801906fe 0x245c22880b3056a 0x2740488829023a 0x137c19b873c8033)) (q (w 0x351c00c8ba909ca 0x2740488ccb08a2 0x14940c4401981a6 0x2cc23a80718a46) (w 0x114400c847701c2 0x245a04ac091013a 0x11d423b80950e4a 0x114405982b50032))))) (q (q (q (q (w 0x311a00cc09d0122 0xc045c040918262 0xb0c173895d129e 0x26609d800e812b) (w 0x2760dd84b702cd 0x2ce009801d14e5 0x11444148ce1091d 0x31612d8af0816b)) (q (w 0x643f240d38502 0xb0c41280948243 0x5f60d68ca2812b 0x1f1204ac0950f71) (w 0x6404a8317061e 0x6a629885e0812b 0x2b72160c3df077d 0x1a145c942d180ea))) (q (q (w 0xcde1b189fe85e3 0x6821c1c5dd0499 0x89c35a43dd850a 0x2f9c0da80ff013a) (w 0x4841f3c4b7036a 0x12f64a689a88857 0x201a301c4e719a1 0x196c27385b513ee)) (q (w 0x18fc07f82ed0696 0x1a8628b881c8d3b 0x58a179c4e705e5 0x89c0078129046e) (w 0x1a740f080ff035a 0x3a215c1210856 0xefa34ec07d00ee 0x10ac3f346a3873e)))) (q (q (q (w 0x1aae2d987ce8857 0xf9c17985b31005 0x10ac09080950d56 0xf9c2d9881087cf) (w 0x2f221f3c1210856 0xfb4616442b885a 0x15fa355c77f0cd2 0x2f543f046b58b8a)) (q (w 0x16b41f383370382 0x68c11346c58242 0x2e2c163800f1b76 0x2e3c40181e106c6) (w 0x1b1407f85b5101e 0x16cc1f38121066e 0x2f8c40c42278242 0x1f841cf856713d2))) (q (q (w 0x36da1f3c2e90566 0x11441f346c581b6 0x1f7c09085b50d8a 0x1f4a1f3c1210b5a) (w 0x15c2362c7d7105a 0x27f43f1457195e6 0x16b440a472586fa 0x1c943d3811b190e)) (q (w 0x89c09080950d8a 0x349a1f3c3e70382 0x1b1633d80650bde 0x4842da83e70fbd) (w 0x1c9608d8c8687cf 0x36c3ccc36313d9 0xdf4228868308f2 0x20742d687d08f7f))))))) (q (q (q (q (q (q (w 0x11443df87cd0a3e 0x1efe3df8120902b 0x1e8a412c51f1051 0x1a8a3d1c80519aa) (w 0xdf43cf87a5086a 0x16b43d1839f17c2 0x114440a87bf0b6a 0xf9c1138121012a)) (q (w 0x16b450b880c87cf 0x1f3c3d084510236 0x89c090809507ce 0x89e2f38ce6812b) (w 0x25609085b30129 0x165a168c2ab05a1 0x35ca1f3c5eb03fe 0x2543dc45eb8b8e))) (q (q (w 0x1a8e6268474812b 0x349a3d1c27d0cf5 0xd6417547bf9a16 0x25418e87e4902b) (w 0x142c60940958032 0x25604a87b8863b 0xf5a3ccc0ff0f31 0x15f2414c4f70a0e)) (q (w 0x2126311847905a6 0x17041be894d13ed 0x22b602e81569117 0x5ac04e80f10d39) (w 0x2f9c42681bb096e 0x231234ec4b70376 0x275c0074917803e 0x13ac2718890925f)))) (q (q (q (w 0x25362ba84789277 0x20724bacde30b9d 0x10ec2a449a78a3e 0xdc418649d7834a) (w 0x27fe222856493db 0xc22505c5b50241 0x170459b4a418256 0x21a43f08a53922a)) (q (w 0x643f185ad0b66 0x282e5058121043e 0x282c3d383210d39 0x16cc4e943218242) (w 0xc84073812108a2 0x5dc0c34321812a 0x1f7c27389228d3b 0x16cc19084510fba))) (q (q (w 0x1a5a190c7e70242 0x10ec30547a78406 0x282e21783ce8877 0x75a558c5fd0d19) (w 0x23dc6614ab99b5e 0x2c661a5818c95bb 0xcb45c0c2571c81 0xc8442981209717)) (q (w 0x20743f043218a3e 0x48422885ad17ab 0x10bc3aa43218642 0x212431e86a297cf) (w 0x1a8e228837d0ace 0x219a424c451134d 0x1f8404a83210d46 0x365c10440958b5a))))) (q (q (q (q (w 0x1a8e0e488388643 0xf1a41cce9f091d 0x13744914867885a 0x30ee2d48cc297fb) (w 0x30ec624c34b0ed1 0x15bc1be81ad17fa 0x1f8404a87ad08a2 0x16943ef4c3b81b6)) (q (w 0x313261dcc3b189b 0x30ec3f084511b96 0xe7c41c4c3b8fc2 0x11443ce87ad1876) (w 0x4445184839812a 0xe8466e4c3b8922 0xdf4228840f11ae 0x328e21b8a2098bb))) (q (q (w 0x20362d485af1019 0x16a43ef8c5d0fc5 0x1f7442487e10b4a 0x20e43ce87c71956) (w 0x159c0e5857a9073 0x1f7c48a87989093 0x11444d387e10b4a 0x1e6618f8b8f0fba)) (q (w 0x1ee25c7ca430f8d 0x1e6641c879d0f32 0x1f842d28c5d0fbd 0x1f8c429851f103a) (w 0x1e6434087b908a2 0x29bc0d185469073 0x334426e836301fe 0x169421a851f0fbe)))) (q (q (q (w 0xc7c42986810fc6 0x31744d387e098bb 0x2543ce84511072 0x323a3ccc79910a6) (w 0x1ba47104839834a 0x2cfa4d3ce73045e 0x36e43cc4c5d8236 0x32d64e187e0991f)) (q (w 0x11da65dc27111ed 0x32943b34cd189ba 0x1bc6b74cd585ba 0x2f546478c4c99bb) (w 0x6241e14bd588a2 0x2f542928523091a 0x1bc66e8119022a 0x2f5604a87990f5a))) (q (q (w 0x1e6405ac51f0169 0x33860d88cc2991f 0x395c4ab86710b06 0xd8c06d8ccf0fba) (w 0x2cfc6478bd50f72 0x25604a87ad0f32 0x24dc1338cd10ce1 0x23fc18080db06c6)) (q (w 0x46c3e3831312d2 0x1e6422880950222 0x255204acbd50f72 0x2094429426794ae) (w 0x24140074095812a 0x1f7c4f287e10436 0x7bc4b3895b03ce 0x25a4184830106c6)))))) (q (q (q (q (q (w 0x46c3e383130586 0x1f8c3cc80950222 0x2565ea87b9199e 0x1ee23ccc51f0921) (w 0xa544194825999e 0x25409049059282 0x4862ec824c812b 0x9324aac2a91381)) (q (w 0x13fc33742c98592 0xc040d049c18c92 0x2f56098816494af 0xb5a647c3190c75) (w 0xc645264ccf8696 0xe0e3258382949b 0x19bc2ee83010591 0x176c28986688593))) (q (q (w 0x33c635182d699a3 0x1dfa02dc05b02b1 0x12dc6164d0187da 0x19b41c18670985b) (w 0x3404334438391ee 0x340e10b89ec9a03 0xe0a691c05f127d 0x17a46da4d298a16)) (q (w 0x35160e182d68bd3 0xf2618083c91601 0x340a4b1c0fd12c5 0x17c1164d498c52) (w 0x29414883b29a97 0xb0c6ac42918152 0x34f62548d3c8767 0x364a6a6c2c31aa9)))) (q (q (q (w 0xc3c5ae4d51894a 0x354e0d88dda96bb 0x3722620c4a71881 0xa241484d558a5e) (w 0x23ce0ff88f28523 0x10f26abc6291d19 0x14629443d86c6 0x35661b48b1e98a7)) (q (w 0x224a105c3a10415 0x245ba4d7386c6 0x18bc24185871302 0x144417386290cde) (w 0x26061b1810d05da 0x22726c9c6831389 0x6bc168489d997e 0x32fe2568d5485a3))) (q (q (w 0xb22119c0f10465 0x6bc0c942c991ee 0xd8c2858a7c8327 0x1d56261875494fb) (w 0x3556217806711b9 0x48253ec31314f9 0x23dc33686710c96 0x365e29181888243)) (q (w 0x18226cfc6290619 0x28942844daf84b6 0x35541e14a258602 0xcc40b84d55877e) (w 0x36d60bb819e9b67 0x5926dcc1c905b5 0x33344ab4dc980f2 0x1582666c50b06c6))))) (q (q (q (q (w 0x11042b04ddb8362 0x6341338d049bc7 0x1a141b1850b194e 0xf741a04267999a) (w 0x13dc295855e87bb 0x33560e58cd4999b 0x12426f6c2b905b5 0x33341eb4e078232)) (q (w 0x68c2b28cb31866 0x189c5e84ccd8a06 0x268e07c89a29c4b 0x23e2719c06f02b5) (w 0xd2c30f88211c4a 0xb7416d85bf0c6a 0x72c288876719aa 0x1ee404a87d90fbe))) (q (q (w 0x121231ac7ad0b4a 0x18d43f24e258056 0x38ee28f8d568c6b 0xe0c10b837113f5) (w 0xca42888cd50fbe 0x18cc04a87d90f72 0x39560888b3e9ca7 0x18d43e38e530f59)) (q (w 0x23dc2ec866e9ca7 0x38ee71d868d0606 0x38ea72cccb90a8d 0xca429c8303048e) (w 0x18cc04a87d90a22 0xadc16d4e3b9caa 0x38ec31a4e55934e 0x38ee3e387ad1ca6)))) (q (q (q (w 0x1e72729c2170499 0x38cc3d64e3b9c76 0x1fb42df87669cb7 0x142c1b283830ce2) (w 0x1fb63f58303048e 0x18f43b7836704d1 0x34e4334834b060e 0x168c2ee87e317b6)) (q (w 0xc0c66a824f0fbe 0xca43f687dd0a06 0x72473947ed8c66 0x355c24683c29ccb) (w 0x17742c4866f06ea 0x7040e587df0ad6 0x9a2734c5030222 0x1dbc159861b10ee))) (q (q (w 0x3954734834b05b2 0x3a0418187e3049e 0x38ec3f687d90fba 0x54404a858b1ca2) (w 0x18cc19481111cb6 0x23da31ac7b90c6a 0x42c0c647ed96ce 0x18d459f4877810e)) (q (w 0x68231ac7c70f5a 0x162259fc5310146 0x183271dc5db0716 0x1e7272ac25904a2) (w 0x16b43f246358c6a 0xa141264e5b8c6a 0x39a62178606850b 0x63433780291959)))))))) (q (q (q (q (q (q (q (w 0x140c0d8810b194e 0x18bc52f8d389cdf 0x65c0c54a5f8c52 0x8e411d88f70112) (w 0xc341848d030602 0x153451241978426 0xd5273bc2d118a2 0x116412b80cf0662)) (q (w 0x1c4c34982d905b6 0x6ac0cb86cf0566 0x19402e806b0f1a 0x14e4327815502ae) (w 0x6c404a87d90a06 0x2dd473b800e9cf7 0xd2c7378d050cda 0xacc314862f05b2))) (q (q (w 0x140c2d385ab032e 0x133a73bc9990362 0x191463a8281178a 0xf3c38e8e9509e6) (w 0x1a4c246848b0eb2 0xde41c083c51796 0x1e340358a010872 0x39ec08a81191cee)) (q (w 0x1f7c2d587e30c9e 0x2543ec85390b4e 0x42c0c9878c899f 0x55c007805700d6) (w 0x133c08881410276 0x103c04a87d90a06 0x39a20c9c5ab0fc6 0x133e63a83cf0b86)))) (q (q (q (w 0x74c66383811135 0x115c67b873c83a7 0x103c279c4911372 0x16ac3f1851f1137) (w 0x1e325e2c5a70fbe 0x263c52f81a3032e 0x18cc28f868d12fe 0x1f742d587e30b4e)) (q (w 0x44404a87d90a22 0x169c3ef81d3178a 0x1ee40c984bf0fba 0x396c3198635090e) (w 0xadc16c41938f8e 0x64e0c9879c832f 0xd9c2d0862d0609 0x21d441783970bca))) (q (q (w 0x123a31ac491092a 0x20bc2f289f993f2 0x38a41904a5f8cfe 0x33bc3c4836b06d2) (w 0xad444282fb05fa 0x1b1467743218236 0x36441d082ff1552 0x1ee2362c11b1836)) (q (w 0x64c10f858b0642 0x306e22c8d26978b 0xad44428ae70641 0x31743d44ae78236) (w 0x162c5e28cef15ce 0x3e44c441938326 0x12441b58c1a9313 0x2b9e08d8c7318c2))))) (q (q (q (q (w 0x1e725e2cd930fb1 0x342c14141938326 0xdac13d8ad70bde 0x10d41aa87110d32) (w 0x125256bc51f103e 0x47c17e8c1b807e 0x39a62d683229cb7 0x11324bcc51112f1)) (q (w 0x11361f484111a36 0xf5c20ac4150b41 0xd941f4844d041e 0x376a226ccc30ac2) (w 0x11342414ddb9a02 0xd7431286270c92 0x140c2b08cc31a02 0x16ac2d3844d8362))) (q (q (w 0x39de28b819301b6 0x12fc3c2c5110f09 0x16ac2d384871cf7 0x64c06d8e771d07) (w 0x18f45a18d809cef 0x18f458686250c52 0xf241c68bbe961b 0x2d0e3148503107e)) (q (w 0x2f342f2845713f1 0xf5c20783d90cf2 0x120c5a187d30a62 0x189c31e86490cca) (w 0x27e61b285030c4a 0x18bc0cc830d0f8d 0xfdc241818f030e 0x27e4334877f07e2)))) (q (q (q (w 0x330c1b2835d041e 0x140c071844d0a9e 0x64c2d380db0f0e 0x64c06d8e830b56) (w 0x140c67041999cee 0x1da43f687aa841f 0x2b72107c20f0696 0x83c3e78b670362)) (q (w 0x189c314848306ea 0x34a21aec5031bb6 0x3814226c7ab16ce 0xdd40d885610846) (w 0x140c31386290906 0x191c65d86f48fdb 0x39cc16981c30c46 0x1a6c34a86e70e96))) (q (q (w 0x246c03783a10d26 0x162c317844f089a 0x11362b780dd01c6 0x19b422685810905) (w 0x108c06d87ed0cd2 0x140c28b81b10ac2 0x113628b80db06ba 0x19a23bec1cb0ef9)) (q (w 0x6a42b08b310c22 0x184628181b11a0e 0xca40c98517089a 0x85c0888634889b) (w 0xd943d588f70606 0x63c1e487ce93f3 0x120c1ba83f3041e 0x189c3148b310cca)))))) (q (q (q (q (q (w 0x1e1c2a78cc306ca 0x1f1a107c5310a06 0xfdc0c783c98606 0xd9410786690efe) (w 0x140c3c3854f1986 0x83e06d835d01b6 0x113c24881110791 0x36c70283750906)) (q (w 0x6c44fc85610846 0x19b46688d1d0a06 0xd7628180db0fda 0xf5a1e4c38b07ad) (w 0x120c1fbc62719a2 0x140c298852b0792 0x83e10780db06ba 0xd761eb89f91155))) (q (q (w 0x355c24183f3031d 0x1da22a7c6271662 0x153c24187cf06ea 0x22ac334834b0c4e) (w 0x14ac1ae83d70bae 0x36c30885030a62 0x4821aec5a30326 0xd74107454f842e)) (q (w 0x1f740c98329089a 0x83e04a87d90332 0x2c344fd837112f1 0xe0c73d435d8a3e) (w 0x14e4243835d042e 0xd763e380db0a22 0x444226c3650605 0x153c58686350cda)))) (q (q (q (w 0x244c3e7454f8a3e 0x21141ba85bf0baa 0x153c3d584bf090a 0xd7429c84870a22) (w 0x64c06d81990652 0x66604a87d9041e 0x108c2ab89b3078d 0xf141bc86f2841f)) (q (w 0x33ac1e1435d878e 0x34141ca8cac8a9f 0x39bc653818d0126 0x18460d888f71426) (w 0x25c10383a10081 0xf3c35686ef06e6 0x32bc3c8835d085e 0x1844020c21f04e2))) (q (q (w 0x83c0d8858b0476 0x25c21c835c812f 0x38c06d814d02a6 0x133a04bc50b01ba) (w 0xdcc1528a050bca 0x81e035805d0f1a 0x5641ae8bcb1415 0x1f7c3088097040e)) (q (w 0x38c06d85a70fc6 0x148c109850b01ba 0x101458740978a4a 0x199624a88751372) (w 0x18bc0d0854d1491 0x4441008d030522 0x18443ef837109e6 0x25c3f1840f0b4e))))) (q (q (q (q (w 0x84c28580e3090e 0x3a04bc0db0362 0x18bc1658483004a 0xdc45b380411856) (w 0x10e40d8858b0c22 0x81c088820f06ba 0x1f8c3ef8611146e 0x145c29185250b4e)) (q (w 0x84c28580dd01c6 0x10604b80db0362 0xc0c12385a70c21 0x25c02086350222) (w 0x1f1c109850b01b6 0x1060c981990d1a 0x29c10d814100a9 0xf240078081075e))) (q (q (w 0x2624241808f0112 0x284c3138649031a 0x3a02ac2c911ee 0xb2c0a084830722) (w 0x1545b38a370c5e 0x184202ac1b10b7a 0x121431783c916ce 0x1534298852b1146)) (q (w 0x1a3428580db00aa 0x6643e383290326 0x10604a87d90082 0x1b9c40181cb1ce5) (w 0xafc5b386930592 0xdd4313862f089e 0x12fc03784851146 0x1fac288858b090e)))) (q (q (q (w 0x16ac19487b1012a 0x1042fe86850dc2 0x64c06e80e301b6 0x16ac34640418332) (w 0xd9c74a40558a72 0x5345e583071a3e 0x113c46b84910222 0x121c25f88a30c5e)) (q (w 0x147c29c80e301b6 0x15419487d90f8e 0x64c04a81990082 0x120c2178d7e8083) (w 0x26e422784570e7a 0x1a4c74340558922 0x25e0a983c68103 0x26ca0ccc7270711))) (q (q (w 0x81e0378a73097e 0x16a107c62f1a05 0x1043dc405b8232 0xafe10b8b0c8083) (w 0x21d42488281105d 0xfc2a7435d8cca 0x349c2888e29190a 0x357c17e836b0fb2)) (q (w 0x13ce15a811b012a 0x1444324846111e1 0x8bc0a989828a9f 0x7dc35186951c42) (w 0x357c17e83690fc6 0xad408d80db09e6 0x13ce2c580dd01c6 0x19b445581a91661))))))) (q (q (q (q (q (q (w 0x14443ee8e810362 0x6a428f86648353 0x7dc35182d70696 0xda43ec85ab0f5a) (w 0x2546af82fd06d6 0x17f415a811b0b16 0x1ee407180dd09e6 0x320a020c0410326)) (q (w 0x2b9a0d4c1cb0386 0x13ce08d8c611836 0x1e1a356c5ad0081 0x1b8634184b10b4a) (w 0x1040c980db0fba 0x152379c0410b52 0x36c3d687e30a22 0x125443a840501c6))) (q (q (w 0x25fc3f140558a3e 0x64c02a814d0a3e 0x1042d486f30d5a 0x1f62020c0950fb2) (w 0x16a43704055812a 0x10602087b88327 0x111c04383950909 0x28465780b70aae)) (q (w 0x6f42888611054a 0x6a615a81a88aaf 0x184601480250171 0x10e402c46ad872a) (w 0x1b8622b849080b3 0x1043ce46f38a46 0xd7414b848e8eff 0x3b214bc52308ae)))) (q (q (q (w 0xb5a076c68f0d5e 0x362a357c0ed0036 0x6bc37647ab88b2 0x1bdc22c84908fdb) (w 0x30c07646f781da 0xdac0f888f49157 0x25e6080877e91e3 0x108c1e4841f0ab9)) (q (w 0x1241e385bd0b42 0x4d410d816500ae 0x26ce259848506ea 0x367a4dcc02517a9) (w 0x330c336838306e2 0x5dc20f85368707 0x135c44081a10b42 0xd9447b83010522))) (q (q (w 0x26ca100c2010706 0x21ac3f18a031466 0x12cc1778b99062a 0xe0e501878c8523) (w 0x21ac0df84d78fc6 0x3c0128c5702ca 0x18bc28182ef0522 0x292423084630c56)) (q (w 0x4c42598b9106ea 0xa463ee877f12f2 0x22d229bc09b0171 0x227a440c4b300fa) (w 0x118c440800f00ee 0x25e43bf84b31492 0x311a440c291064a 0x1dfc25988810202))))) (q (q (q (q (w 0x3d4082884a9103 0xf5c0f784149097 0x1f1c1f482b505fa 0x124c28b83970aba) (w 0x140c0da81110922 0x1184315844f1722 0xa4442584b31492 0xa463dc88810efe)) (q (w 0x1eac66282790df5 0x116408e8cfb1552 0x95c15a8b4b0d46 0x2b6a20ac8850f12) (w 0xad420a811f823e 0x122434d8902882b 0x207c17d8aa903ee 0x10541b48ce3163e))) (q (q (w 0xad44428b4b0392 0x19f424489029097 0xda43238b1f05f6 0xad408f86a30d36) (w 0xa4614887dc9103 0x32cc3af844507ad 0x1a1425985030aca 0xa444bcc1bb113f)) (q (w 0x352409042918efe 0x16fc3be49b38cda 0x27e65c986691006 0x1da44fdc0db14c9) (w 0x36fc46e4a1399aa 0x741bc82971a8e 0x1da416e86210572 0x1f7214bc1cb14c6)))) (q (q (q (w 0xe5462842918522 0x1aac61986271467 0x4140af85a50aca 0x64c6c985030d06) (w 0xa443ee84b50b52 0x57e04a87d90efe 0x298a0c9c2170401 0x118423e4201856a)) (q (w 0x7e417e429189f6 0x187424746ab856a 0x27ee4fd891294cb 0x284256dc42d1c45) (w 0x28f2508c44f0c3a 0x19b2182c30503de 0xc346cf82b3199e 0x200c424880495bb))) (q (q (w 0x27e2573c7bd0f62 0x244a4fcca130c4e 0x16fc2418b0d86ea 0x19b43388b0f8c4e) (w 0x335406d89f90696 0x187c64688b093f3 0x140c5098a630c4e 0x2c3c3364b318396)) (q (w 0x36c598834b17b6 0x11f2587c50319aa 0x36c4714b318c4e 0x60c4224b438906) (w 0x7341c0857c97ab 0x21142eb83d69837 0x14ac2a7475f8ebe 0x179467487e08a9f)))))) (q (q (q (q (q (w 0x192c36f86150b56 0xf5c2eb84451162 0x153e3ef85030a9e 0x18561808c2b001d) (w 0x2e4431789bb0729 0x12cc5f481070636 0x2f94519431b8a06 0x6c42f046df8a06)) (q (w 0x3612422c5030a62 0x22c60fc839f0236 0x17e410c83af0b41 0xebe25a8c8e8433) (w 0x1f1a4ddcb0f0f71 0x189c36f43af875e 0x28ce3138c508dbf 0x2dd65ed866d16ea))) (q (q (w 0x364c17789790645 0x10fc350855a9857 0x140c5ff875f089e 0x113c40e46a18962) (w 0x1bc5a686a08ebf 0x25e43d086a1999a 0x1e863d984b1101a 0x140c6808c330dbd)) (q (w 0x12c42818c148f67 0x19245278290901b 0x19b42c08a328523 0x31422c0c50317b6) (w 0x16021fbc3c907ee 0x368c58345818962 0x32f45318b2b06f2 0x21c24bcc5670396)))) (q (q (q (w 0xda437c487183f2 0x207417b882e9467 0x264c527c9dd106a 0x264e43887b1090e) (w 0x2d36076865f1521 0x147c478881f0f56 0x298c5ffc2b5023e 0x1dfc0a587ad1696)) (q (w 0xb3c04a864f0fc2 0x57c4024c15856a 0x264e1678993182a 0x188422b85f112f1) (w 0x147c60ac81d19d2 0x30ce3d685fd0c9e 0xa5c1a585111365 0x1f1c3bf814b0262))) (q (q (w 0xb3c3d685fd0fc2 0x22e44bc42979866 0xf8c1c08523079e 0x2b9c65e8a3b182a) (w 0x25f40af83fb100a 0x264c14b87b113f2 0x1f7c16785fd0c9e 0xe0644e87b8852f)) (q (w 0x22743de4297852e 0x1eac1b48cf08f7b 0x20d245cc2b5023e 0x1f1c3f089dd04be) (w 0x175469c85a31172 0x19f41b3888f0696 0x97e28f8b930c7a 0x97c4bcc3630f71))))) (q (q (q (q (w 0xf34351425f911e 0x1eac45c82d7023e 0x144412f43cd856a 0x2c9212fc2970f5a) (w 0x28c0d980bd04c2 0x1bc036879f0f1e 0xefc1e1842300ae 0x2d0c1ba83c9073e)) (q (w 0x97c3d885a3100a 0x2e4c324864b0c4e 0x144412f87bd052e 0x97c288888e84bf) (w 0x1df43ef425f852e 0x16fc3d687b90696 0xd2c50987de852f 0x19a431387ad0f72))) (q (q (w 0x21fa14bc363052e 0x21040a6801d1b7e 0x298c16e86210572 0x19a61e687690396) (w 0x335214bc511052d 0x16fc313838113f6 0x14443ef86710cda 0x3b214bc2970f5a)) (q (w 0x2a544e1477d8f56 0x18f4358478f9142 0x270c30c8c3a8d63 0x1f1c3bf83290fc2) (w 0x210631982cf079a 0x33b41cf81930fc1 0x121c2888101086a 0x1f1c47b81310fc6)))) (q (q (q (w 0xd2c28f83cd1082 0x1eb43f18dbb0346 0x20720c9c97904be 0x212a420c9c30c32) (w 0x212e28f83cd17fe 0xf3440f8bff0829 0x2cc433643cd8a3e 0x21fe0fc8e3e882b)) (q (w 0xafc3e3884b0701 0x192c4e1824d0fc2 0x19c433685dd0c7a 0x52c28f80950c9e) (w 0x18f465a42bf8a22 0x144444e866d0efe 0x1eb43f1851f057e 0x64e14b825f0326))) (q (q (w 0x27aa12fc1f91a61 0x1f7214bc9c30d62 0x179c12f41938326 0x25e456a87b884bf) (w 0x1e343b481b9057f 0x14443ef8437076e 0xf3473946b18202 0x1bc4377835303a2)) (q (w 0x17d43bc87830e26 0x235c01e881d0776 0x1ac428f881f0922 0x2a1463a88d70502) (w 0x151c65c8cb708ae 0x147c04a8d1f0a8a 0x1f7c3d6864f0bfa 0x144415f43538296))))))))) (q (q (q (q (q (q (q (q (w 0x1c8c3c142bf8202 0x31d414085f506da 0x2cf455f46b1950a 0x10b41dd8e788e27) (w 0x351c35887130a86 0x36fc40f88d7103a 0x72c1e686691422 0x4041a981a3057e)) (q (w 0x147c04a814b0a22 0x1f7c3d6864f0bfa 0x228c10786ec857f 0x1e3456180db0fc2) (w 0x263c719881d097e 0x144429c8633090e 0x124408d87c70222 0x32e455f84570f3a))) (q (q (w 0x25468f85450a8e 0x1eb432782bf0a3e 0x1ee40868a6c841f 0x20821a9c51112f2) (w 0x1f1c2df81411aae 0x21dc4388b2b001e 0xca41a587e11312 0xb3c0e586690082)) (q (w 0x68c0d2878d06a6 0xafc3ce8511041e 0x1eb431987df0a3e 0xafe0398162841f) (w 0x1a321a9cca71041 0x14e40c983cd8c66 0x14441a9420f841e 0x19a60318bca86a7)))) (q (q (q (w 0x1f82031c0631309 0x144456a46b18efe 0xd8c536471386c6 0x1e3a425c511021a) (w 0x1e3e71f88a104f2 0x2074451c5a30fc1 0x25465b84571173 0x151c2a28e59041e)) (q (w 0x17d24bec64f0a3e 0xf324c9c6790502 0xf3629c819312fa 0xf361e6851f1a3d) (w 0x7042c4856b0b75 0x183411783750b7e 0x25f614f806d1442 0x19c1cf848b0cc9))) (q (q (w 0x19e414083c719da 0x120c1ba882f0c32 0x1b340d34665889e 0x199421689b38e12) (w 0x120c1ba8d2f1946 0x1b42332c44f08ae 0x199445c49f98d2a 0x83c3f185110202)) (q (w 0x2ac43d6814b079a 0x147c29c81930c66 0x113c5e883c2879b 0x228c332c81d073e) (w 0x22e628887e30a3e 0x81c1cf810d0d61 0x1bc28888b9123a 0xf3425f87ad0f3a))))) (q (q (q (q (w 0x83c29c8633090e 0x18740648494840f 0x23fa064c81d073e 0x74456b420f8622) (w 0xf3615a88850f12 0x1bb2357c6af0f11 0x6b43c681011962 0x1514103843709ba)) (q (w 0x81a45cc5470846 0x1ee20a4ca4f0292 0x7bc51749fb9302 0x1f844ee881d106a) (w 0x87c43587c70b56 0x1ba46eb873c93bb 0x2074064861908ae 0x5244ee82068193))) (q (q (w 0x1f7c32783cc93bb 0x2ce05980ec879b 0xf3442c843d0f71 0x40467683a10166) (w 0x68c0a5821f012a 0x10d42a184dd0f56 0x81c4ee88b90fc6 0x36244cc800e879b)) (q (w 0x1f1c080817d0262 0x81c1e6821f10d6 0x2b5a0bec8b90346 0x2cc3c4888504ae) (w 0x193c15a8e5b0fc6 0x5243d5814b012a 0x25e45f687b88167 0x5f404a80b30f76)))) (q (q (q (w 0x10b467640b3840e 0x169c409839f0192 0x81c10f85110202 0x2ce4ee80b302fa) (w 0x1374080877719d9 0x5f405984350a86 0x47472240b3840e 0xefc00b83888293)) (q (w 0x147c059417d878a 0x38c06e83728167 0x1c3400e8866879b 0x82403286e719de) (w 0xfc1cf83991a4e 0x1abe15a86ae887b 0x10f23bbc0b30f39 0x1254248827908ae))) (q (q (w 0x87c6398c610f56 0x147c3bb811b040e 0x81c10f80c8887b 0x1ac2064cd1f087a) (w 0x124628f80c90166 0x1f4a064c51f0191 0x3243e882070b56 0x1a3444e40c9887a)) (q (w 0x14e431980c90bfa 0x4343f640c98922 0x22bc06446b18a22 0x1f1a064c2070922) (w 0x5443324491887a 0x28142f284bf10ea 0x19961588487041a 0x2df416886131601)))))) (q (q (q (q (q (w 0x42c07c800f16fe 0xac433286ed0242 0x18cc3c687e30a22 0x68c05982070a72) (w 0x12443bb80c9034a 0xec37582048193 0x38fc43a8af70e3e 0x14442f382970f1e)) (q (w 0x18cc06485fd0d1a 0x10f4103821f0a72 0x2cc3bf851f0fc2 0x2ce1038491115e) (w 0x1f82064c9bb0fbd 0x1a1444e42079162 0x2cc7408192852f 0x1f84458879c8327))) (q (q (w 0x10f61cf892c85a3 0x322248c861113d 0x3260c987ad0d0a 0xe7c0378b4f1685) (w 0x32417886270f72 0x2cc248879d0f5a 0xa5c0c986850a06 0x1f72064c7e10326)) (q (w 0x370c3ef41938166 0x3242dd42f18fc6 0x2f2c39640c98c66 0x184e0a0830c8923) (w 0x153a023c0470619 0x3240598e81108a 0x285a178c2f10326 0x9444f5454f956e)))) (q (q (q (w 0x4641d384948ccb 0x4641d389bc8dd7 0x26f417b859a874f 0x16c41cf87e30bce) (w 0x366a376c0c905e2 0x1f1c2f3859b03de 0xbc42d8839f0fc6 0xd9c376879d0192)) (q (w 0x16c46cc87e28ddb 0x1bb637680c905e2 0x1dde41a86771379 0x1e3e1cf811b1abe) (w 0x1a4c21780650789 0x9e410286e70e1a 0x339c2cd86170cf6 0x179c20783a718ea))) (q (q (w 0xe7c66f878f0fc6 0x3642102c5b1043e 0x18523bbc11b0eee 0x1f0c18780fb06c2) (w 0x1ee43e38c5f0766 0x1bb4102839f0eee 0x3263f080c905e2 0x8161a9862715f5)) (q (w 0x322178c29f19e9 0x1c4a059c0b302be 0x57e0598107035a 0xece3378a7705d5) (w 0xa5e05982970325 0x212a30ac3271301 0x2cc319889d0ab2 0x19ba0afc19302be))))) (q (q (q (q (w 0x18bc1b183b307e2 0x140c5248b910c4e 0x64c14b815f0166 0x184a0afc0b3021a) (w 0x6d45d842978436 0x20c5c8838d001e 0x64c25981070636 0x57c10f80b310f2)) (q (w 0x16ac0af431b8f3a 0x155c3c646138192 0x46c0ac805700d6 0x57c18d8613113a) (w 0xdca2abc1930166 0x19dc26786ef18a6 0x55c714806509e6 0x133e08d840f0d8a))) (q (q (w 0x22742ac83630409 0x184c0c980b30a06 0x13ce46387c6840b 0x29241b1862706a5) (w 0x13cc2ab82050346 0x184c0af80b30326 0x1f1c0a08b5c840b 0x1f7c3f1800f099e)) (q (w 0x81406d80fb021e 0x3242c5831b0c26 0x57e0af821f0166 0x816109830f1b39) (w 0xd8c13f85870cdd 0xe4400783d70432 0x18bc23184610716 0x41c5f48b910c4e)))) (q (q (q (w 0x140c2b5864f0966 0x18cc30a4219859e 0x57c0c980b30432 0x2fca13fc2ef0192) (w 0x2cc0af850306c6 0xe442c4431b8326 0x26245de8d02899f 0xbc43c681bd0d62)) (q (w 0xd8c17581c103d2 0x1eb43e387e30586 0x140c3ce831b0d0a 0x57c0c980b30432) (w 0x2cc086827f0192 0x64e0f484ce8167 0x3240af85a70165 0x32634087e48167))) (q (q (w 0x1f920afc8410fc5 0x35e43ef42198166 0x57c3f0427f8fc2 0x1f94429815f8a3e) (w 0x9fc3d6431b8192 0x9fc34083ae84ff 0x1eb213fc5b90b6e 0x2b7213fc27f05a2)) (q (w 0x1444090837112de 0x72c28f8a3d03de 0xb461cf87df0f8e 0xb443f1851f1081) (w 0x9fc3d680b30636 0x9fe3dc87e10fba 0x8643428b0f0f41 0xb462db827f0f5a))))))) (q (q (q (q (q (q (w 0x16dc61586a10f6d 0x1ea434184b11b26 0x9fc16887c50f82 0x2cc18d889d0166) (w 0x12d4080878484ff 0x2b12168c89d0efe 0x2fec3178a191802 0xc6e08384b505da)) (q (w 0x12143178baf18a9 0xc6c1b0866710ba 0xeca18dc4b5020e 0x189c317882107e2) (w 0xd8c31c8acf090a 0x1dfc288810d1302 0xc6e18f831a875f 0x4040d68c4906a5))) (q (q (w 0x307c242862706ea 0x12d43ef85110202 0x8643d6831b0f72 0xb4410c827f075e) (w 0x8642d4827f0432 0x68c133421984fe 0x9fe0de856084cf 0xc2a168c1cb17a5)) (q (w 0x125c45d431b989e 0xebe0878a2686a7 0xece22f84a50935 0x36541b385170cfd) (w 0x4440ab44978616 0x13ce22784a2899f 0x11da2abc45f0981 0x38c34a455991b2)))) (q (q (q (w 0x16e60f88e0c8b0f 0x184e34a8e2f01d9 0x18565bd83ff14c9 0x37407185b915c9) (w 0x7fc5164667856a 0x1ac61bf84788d43 0x304a362c06b02b5 0x2cc3ed44f789ee)) (q (w 0xf12389c7d90ddb 0x37923c2c15916ca 0xb640198065056a 0xc323c7c15502b6) (w 0x9cc117405380a6 0x1e860e5806f130e 0x8b23d4c37d166d 0x394c2d047b795e6))) (q (q (w 0x14b45fa47bb8ad6 0x13de29484f68f83 0x19fa18ec52f0639 0x1f1629087c38bda) (w 0x51c3e8c13f001d 0x19c634686708fa7 0x1bda409c34f1a89 0x13841e746f78efa)) (q (w 0xcc00b8a708efb 0x5540ad847b08ee 0xd401b85988067 0x2f5a2ccc6a502b2) (w 0x4fc06c46a5821a 0x1f2206cc4670596 0x1f6a410c7cb012a 0x212e38988458032))))) (q (q (q (q (w 0x174a42ec43912f9 0x2a2a2e9c6fb0eea 0x1a1c64744338866 0x2e8c0074867896e) (w 0x25405987ea90d7 0x1ebe01c87ae90eb 0xb46168861d1b95 0x39c244fc5050ab9)) (q (w 0x217c29348af87c2 0x121426e865c90bf 0xefa32ec3750aee 0x162245ccb7b0736) (w 0x3a454e48c78bb6 0x224246cc2b501c2 0x384727496f8806 0x80c1d1859a930f))) (q (q (w 0x38422a84769333 0x2ac20e819c9377 0x10740d040ab8942 0x284621b83c493bb) (w 0x145c5b94a1380ae 0x288620883b49433 0x179c6148b891379 0x29261a58c8a945f)) (q (w 0x36c0a98a1b0d51 0x293e58982a09437 0x20aa532c0e705a1 0x212415c3770b8e) (w 0x1414242408589c2 0xfdc0c18cb294db 0x15940c18b7487ef 0x29de28187870f66)))) (q (q (q (w 0x14a4545c4f50abd 0x1a9628286a4952b 0x1a6c22b85231c0d 0x38c07380dd09da) (w 0x129453b4a9d8eae 0x1374459857894ef 0x30c458c86589167 0x5145124ab18b7e)) (q (w 0x12b409988b6956f 0x20ae275882a916f 0x2b1606f80e50d35 0x150a56ac4a70901) (w 0x7440654ad789ce 0x2762065c347069e 0x98e135858904c6 0x15ca135c4b7191d))) (q (q (w 0xdf46e5857f05aa 0x115c708848e93b3 0x10d428c8542891f 0x29b62598a6c95bb) (w 0x124a572c529180d 0x13641eb4ae78c32 0x2c3e2b583ab0c62 0x64c57e85a30bc5)) (q (w 0x2bf62b58c5f03d2 0x2c4e63884630689 0xb9a58cc135001d 0x3743494b31820e) (w 0x12c440687869687 0x2d3e1cc87388f0f 0x2d9621684e90a91 0x38925b9cce50901)))))) (q (q (q (q (q (w 0x105c05b402f805e 0x14cc6224417817e 0x8c51a802e96eb 0x117c56a4105820a) (w 0x134420c83c8946b 0x106622f88fd093e 0x106e20d841f0941 0x2b5602e803b02b1)) (q (w 0x1e122c3c0dd0b0d 0x271a5bdc51700de 0x14044ff49c78756 0x25c602e897093ff) (w 0x38c5c4c34d0b71 0x2214473881301ba 0x8ca5c8c2b505fa 0xf6c1c44233835a))) (q (q (w 0x2f2e2138be69727 0x156a5e8c5291889 0x11fa5ebc43f0d0e 0x4045364be789fa) (w 0x118c07d847e94db 0x94c12882dc97db 0x12042aa8e3697e7 0x9452e4bf597ca)) (q (w 0x29b45d8816d08fe 0x40452ec1bb0a0a 0x35c5b98c5497f7 0x15540b38bb1001e) (w 0x15542424bff88fe 0x257462a8bb1175e 0x2ffc3178463001e 0x4146498bf48aab)))) (q (q (q (w 0x4b424f41058aaa 0x2ebe1c58c048aab 0x5925fac5051859 0x3c404e4bff81fa) (w 0x2d7e2248b5e980b 0x50c60ac13d001d 0xc8a615c8fd183f 0x29da619c133028a)) (q (w 0x246a53bc6831aa2 0x7bc5174c3b8846 0x13b432b4a2f8b36 0x5145074c458bd6) (w 0x13620e804c988f 0x17144f582511655 0x315e03283c698a3 0x35f262fc3b117bd))) (q (q (w 0xdac5784c61853e 0x17346334c7386d2 0x321621a86069907 0x2382645c29d0c19) (w 0x5d40c24345868a 0x127426a8630830b 0x18c2068c0d101aa 0x1204269841901ae)) (q (w 0x15ac22f80d108fe 0x514251400b8016 0x19402e869481a3 0xbec3738bc281ab) (w 0x117c24d40d785fa 0x104428a8419894e 0x5f21f5c3eb07aa 0x2c8c5bb45158e52))))) (q (q (q (q (w 0x25ae1bb896a91c3 0xefa4c9c9930cf9 0x14842128679080a 0x3236039853696ef) (w 0xefc1e380370751 0x2ade0d78ab6994f 0x32b629084250a85 0xcb432b80d310dd)) (q (w 0x34e31f88271412 0x127a551c0e51545 0x4fc1844caf8762 0x40445a4cb18596) (w 0x210e0858842916b 0xce6606833917f1 0x2d8a65acc0d1085 0x50c6574cb78716))) (q (q (w 0x5ee0bd8a969973 0xdb254bc2570afd 0x19f44378281103e 0x1c8639c87210c7e) (w 0x1a7265eca7f0e79 0x69460c469d89fa 0x33161c886a89833 0x129c5f2833916b5)) (q (w 0x1b40d3433988be 0x333e14785fa999b 0x334601483f30725 0x23ee1be85c111f5) (w 0x18525a1c0e31685 0x984142461587fa 0x544424261867a 0xfe2142c98501c6)))) (q (q (q (w 0x123c69f433d98b6 0xa3e147830c98b7 0x1f8a171c2e301b1 0x11944884cd58b46) (w 0xf5c1c788c69223 0x24b43ce438f83d2 0x19f455e873c918f 0x109c463879701aa)) (q (w 0x3041ba83c3077e 0x16240f383008f2f 0x176c1b3863d0f2e 0xc44186863107b2) (w 0x32c409f846707ae 0x15ac488838f001e 0x167c1cb85a70586 0x1e5e66a83ab0762))) (q (q (w 0x1a7c31881790c99 0x15ac09f846701ee 0xc0420641798586 0x7a408482eb06be) (w 0x167c1618179001e 0x5e63cb83d30762 0x232401685e30b11 0x32c449781e9144e)) (q (w 0x167c2d182c30ad6 0x1a7e1af8300881b 0xefc0de84350f61 0x1e7a3c5c78b00de) (w 0x108c21a878b0ab6 0x12640c383bf0786 0x1354344869f061a 0x18c417584d909a6)))))))) (q (q (q (q (q (q (q (w 0x11941ba8cd1005a 0x15ac0f483d70b12 0x169c2d285a30586 0x33541d5859f072e) (w 0x16220c3c79702f2 0xe4c2338b0f05c6 0xb0c2b58187001e 0x1e5c0bc840d0762)) (q (w 0xb8e48082ea830f 0x5e40c385830bc6 0x1e5c1d885a30586 0x61e658800e82f3) (w 0x1f621c9cd4d0622 0x167c1d8839302f2 0xc44520892e82f3 0x1f921c9c2c31a9a))) (q (q (w 0x14ac689440d8b4a 0x2114206449982ee 0x2620bcc1790fb2 0x79c180830d00a2) (w 0x2b9a04cc2c303d2 0x253c32c8d030222 0x162417585bf0696 0xb0c2b5810d0132)) (q (w 0x2cc40c83c306ea 0x1e94037839702f2 0x169c3da859f0726 0x1ff42d185a5102e) (w 0x37fc25f44d58b46 0x16161758b730b0a 0xe24000801f1ce5 0x1c3438486e70e4e)))) (q (q (q (w 0x16fc04c85888d3f 0x10bc213869f091e 0x1bc49683751236 0x1eb438987db0fce) (w 0xbbc26a879d0fca 0x16942b5858b0ade 0x167c1c983970b4e 0xf5a04cc17908d6)) (q (w 0x33140c984d307ea 0xe2c28784828727 0x3c09f8c71161e 0x117c44a86310726) (w 0x5e404c83b10756 0x193204cc2c30ad6 0x117c1c584830a1a 0x1444338417989b2))) (q (q (w 0x1eec32683650bba 0x12940bc83d7083e 0x2c4c4e584a309b2 0x16942d1813f18e2) (w 0xb0c22f86310132 0xfd42f141798ad6 0x7a40c982eb0cc6 0x107c6674393998a)) (q (w 0x86c25185a1061a 0x43c1c943b1828e 0x3c07d81788727 0x117c31883b10726) (w 0x2642d182c30ad6 0x79c1b082ea82f3 0x1eec10b828e8727 0x85e04c82c3049a))))) (q (q (q (q (w 0x136410b83930c99 0x3ec1618c711626 0x1eea147c56b132a 0xec619f824d0516) (w 0xbaa147c13b051d 0xfd616181e706be 0x19341e98afd1779 0xb0c318828f042e)) (q (w 0x16121e9c5a50ad6 0x5e42d283d3067e 0xfd42b582c30c62 0x1434241433f8622) (w 0x9342fc83c907ae 0x192432583930f76 0xb0c3188099067e 0xec4173433f8ad6))) (q (q (w 0x15ac318833f12ba 0x363a19fc0990586 0x121425f818f0362 0x178c618850f07da) (w 0x38ec1eb418f8d12 0xf2416f8589031e 0x7a45de418f88c2 0x17e4188818f05d6)) (q (w 0x1eec10b824d0516 0x168c2d282c30ad6 0xcfc14781790132 0x3c0f48814831f) (w 0xa2e14782c3052e 0x3202125c24b0bf5 0xc0414542df83ce 0x15ac1c582df031e)))) (q (q (q (w 0x92c0a082168517 0x43c007821b0b42 0xa3c04c85a30516 0x15ac1c582df07a2) (w 0x212c43d87e68497 0x16841b385e50fca 0x5e404c856b0436 0x5e616182970b4a)) (q (w 0x63a09ac1351445 0x2bf417585dd06b6 0x43c6a681e90326 0x15ac1258179001e) (w 0x5e614785a50586 0x3620c7c5e51cd5 0x3a06cc467068a 0xb0c6a68311026a))) (q (q (w 0x1684667830c826b 0xd641af82168327 0xb0c2b580d88497 0x16840c7830c81b3) (w 0x4d60798134831f 0x1f6400c81450fb5 0xcac4d3428b82f2 0x79c00782170062)) (q (w 0x162c17781c103d2 0x1f6c16180d905d6 0x1bc0bc87d90032 0xa2c2d387ad0496) (w 0xb0c0c740d999aa 0x63c10d8900831f 0x1f9c04c856b01b2 0x4d447f40d98516)))))) (q (q (q (q (q (w 0x3643ce8311026b 0x232c09a40d98516 0x1f9209acd4d0622 0xb8a06cc5a501b2) (w 0x63e00781e906c6 0xb7a125c28b0819 0x85c1eb836119b2 0x1304325854d0a5a)) (q (w 0x119c4e586310946 0x92c09a884b1222 0x169404c8179081a 0x85e2b582c301b2) (w 0xe3c007821b0325 0x1034125884b1222 0xb0c06c85a30132 0x19ba0c9c2170ad6))) (q (q (w 0xc02145c66b0aa6 0xc341b1828b0bba 0x128c31382c30b3a 0x212c0c9852d0942) (w 0x103404c80d90496 0x168410d818e8517 0x36404c828b031f 0xa2e10b856b0586)) (q (w 0xa2c260841b031d 0x92c09a884b0326 0x169404c8179081a 0x85c2b582c301b2) (w 0x1fcc04a87fe8133 0x31619680c481b3 0xb9a097c12f057d 0x4d617681e91272)))) (q (q (q (w 0x34820bcc62103b1 0x347c2a2854709c2 0xbec5e182fc831f 0x8d422984788327) (w 0x85e39887370e1a 0x38ba125caa308f5 0x2f4468d428b95ea 0x24341bd82c0851f)) (q (w 0x276c37c88af0d36 0x359c12e42978be6 0x148c14b84890576 0xe7c4138aa90a9e) (w 0x115c14b425d9c8e 0xda433b87ab103a 0x9761cf8e4704ba 0x22bc48683df192d))) (q (q (w 0xafe140886e852f 0x14bc62342c1904e 0x5ee166817a85bf 0x2cfa166c1b912c5) (w 0x1a0c40642e3836e 0xcfe34185808657 0x1e1a1a2c46515c9 0x119c2aa43598d06)) (q (w 0xd8e25988b486b7 0xfaa148c4fb0521 0x6bc512437b8826 0xec61be8b52871f) (w 0x1ac2016c02d1371 0x87c42e43d181d2 0xfae234862287a7 0xd3c468825911cd))))) (q (q (q (q (w 0x1d3c31f8c4487eb 0x139c32d440d8e12 0x1904261865a8837 0x12262168e2688d3) (w 0x1741b982351b9d 0x1f62247caa500ca 0x13563f284d3908a 0xbea26ccb270451)) (q (w 0x2f6a27dc32f065a 0x3e4617450d8d0a 0x1f0459985648a9b 0x2cc3f7454f93ea) (w 0x174c3034553812a 0x16060ca885e8aab 0x1616220852d0ab9 0x100620083ff10dd))) (q (q (w 0x166a2cec1470619 0xf0a2cdc2790502 0x36d22e9c3c51726 0xc7c31d45e3835a) (w 0x2a2a2fcc7b9063f 0x85c1d445fb8a56 0x18460518610842f 0x2fa226dc17709b5)) (q (w 0x369227ac46109ea 0x19361cf851f176e 0xb0c08180f3125d 0x4be0d9812e8cc7) (w 0x11dc22984550311 0xb0c184469f88f6 0x1e1e2888b0a8d63 0x11ec6e583e514e1)))) (q (q (q (w 0x1b0c146478b86fa 0x114c22a83cf18ce 0x19a40ad47978c42 0x368c468466982aa) (w 0x147c160479f8b9a 0xde44e883c68f63 0x1d461cc87508f6b 0x2c923ddc38d0909)) (q (w 0x27fc41f47fd855e 0x20360d889f28fff 0x2b2240acac50df1 0x16a468848198c3e) (w 0x211624783ce907f 0x196a42ec4250a8d 0x31631f890d018a 0x372244ac0891319))) (q (q (w 0xf7c32b48b581fa 0x3812463c4e90a86 0x8ba488c42d06ee 0x322a497c017003e) (w 0x258e63389398b92 0x13ca4c6c51b0bd5 0x13ce4a98dcb072e 0x2faa456c1171159)) (q (w 0x1f45ff49538a0a 0x32fc0998c2b064a 0x182c12a8a4e932b 0x277441449a78c0e) (w 0x7c426c49b98266 0x24ce1f0893289b3 0x264a3bbc39f0eed 0x129454a49d18c8a))))))) (q (q (q (q (q (w 0xaec1b4833a93bb 0x5e408f49f38c8e 0x230634288c082f3 0x5940b3807f0649) (w 0x289672d86f693eb 0x3a513c9331121 0x14043dd4a41995e 0x2a2e09b8cae949f)) (q (w 0x2a56161831118a9 0x2a8e5f68be5001d 0x23c467180691629 0x369c100822b04aa) (w 0x2a960fc81cb1092 0x8aa554ca7f16b1 0x45c3518885029e 0x23d435583690226))) (q (q (w 0x14ac26d4abd83f2 0x209c4638c6689b7 0xa0a564c63f07ea 0x9ec2f981ff11e6) (w 0xa1453f427b86d6 0x23ce1a68ac68507 0x2e02563c1cb1721 0xbf417d84fb04f2)) (q (w 0x1954586848495cb 0x9e43d34af589ba 0x1e9e15a884705fa 0x11da57ec2b91b0d) (w 0x39c46f4b0b9276 0x234412c82dc91bf 0x2d46504b0d869e 0x154e2a987fa816b)))) (q (q (q (w 0x36f2587c8750fed 0x1bc44b94b1389d2 0x2c9602881a092e7 0x3502593c0e31ba1) (w 0x1f72599c2d901ba 0x12c43ee4b3f8956 0x21dc4c4800e96a7 0x1d9c06d8af490ef)) (q (w 0x22423b3c1cb139e 0x2626207851f135a 0x1e72082c1070209 0xc643ce4af597f6) (w 0x2bd63e38af51723 0x1e43d689150705 0x2ec40b3812b001e 0x36dc06d81bb02da))) (q (q (w 0x2bd42d685a50fb2 0x21aa03cc79d0f8e 0x6ec010816b180a 0x1e43ce87db0272) (w 0x2e5203cc7c71722 0x1f7a435c1bb01fe 0x1e7203cc5a500f2 0x157203cc079096e)) (q (w 0x2bd62978145051e 0x16b43ef8a650f59 0x299a03cc0790b4a 0x12c43ef85c10ece) (w 0x1e62d280790fb2 0x1eb2178c2f10f19 0x2ed203cc5ad00f2 0x31b4282810d005e))))) (q (w 0x1d9e16183130962 0x2404511c1411445 0x1f7c41687d8972b 0x2e543b389470382) (w 0x1e43dc83130586 0x1e62d687c70b4a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(5,69823915677937673894011027),(6,1035946675980648595),(12,8120885333),(16,7969822190145161576581),(22,7969880749585170899077),(23,990910679572848773),(25,27808430148951556166459412),(28,8412530502476195242009),(32,9335092931777203462169),(35,7010587004608040738951),(38,15436669071),(39,7969822193993922060423),(41,7342659925882862485639),(42,16980279383),(44,62127104729095),(45,391835709717291015),(49,238713322386694149),(56,3505273233906270879750),(60,9187519003924726947894),(64,252556090025577527100190015492),(65,1026939476591943827),(66,68726725288027),(72,8302007711856162185364),(74,16979255381),(75,360325355799781397),(76,127008962437301),(78,9187491959788853706900),(85,549710667369788644338594611334),(89,139102516093015),(90,563003285574426649),(98,563000535184474158),(99,1751951388109856789),(100,141304224686200),(101,563012082606710829),(104,999917328870719671),(105,68725785722932),(106,218254735982601),(107,118478493705750165850341382),(108,1139547059529613432),(118,3099161102320341663748),(119,37782953708079925550268453),(130,636369190239991591919601123481),(143,391843407506776071),(144,1153060609002799278),(151,828746454008995975),(154,8449455563656137965702),(164,1787976884513071108),(175,131956831166551),(188,47832447131655),(189,118210050556051),(190,11953940565911384195142),(194,846779545021481100),(195,7932928714642998476932),(196,3320796782121629925382),(199,37782510954677715259981856),(201,88859811125191751070040070),(202,52232909922324),(203,32989308690452),(204,14315123807345938309124),(212,1764713253186938012756388855562244),(233,55528894136325),(236,47834259185671),(242,101167217877125),(256,454896551404675113),(258,1040435979809628329),(259,1035875746742345753),(261,27204041017110589860069415),(263,824258247879999636),(267,2069018730951779169848879839649798),(268,1139536064345866327),(274,855785096552431751),(275,62129319985239),(281,122060555886739),(282,1842018978516606982),(290,220455974060076),(292,995412625301930000),(293,27808430148951558582378502),(302,4612185974616713781292),(303,508963386433019926),(304,12819341489),(305,69219342092158518741434516),(307,76472970819332340091879457),(308,67077793103919),(309,1153058408905498777),(310,824258249356419222),(317,56628540227631),(319,9445746397716005126289),(321,14646962521644095184919),(322,247727118711201797),(325,37782363340203722644037638),(326,84023517582450822507331602),(327,8302007728900337221777),(328,9445872502353795154133),(330,10773348932546904498180),(331,8389238854),(333,88255274414892394825711620),(351,68725785485359),(352,8389378095),(354,33853944789827131569438764),(356,9335178527112722571438),(358,990895282383364229),(360,454910295165706260),(367,123709488275639),(369,1013423728363749521),(376,648580471500079129),(377,563003285574426679),(384,12819292332),(385,1040432681274671254),(386,57430765657770606170251351),(397,69520835582720337681768598),(398,1153060607929024727),(399,1153058408301502617),(400,30830818381368988665061396),(405,9335174023513430990996),(410,15089720408761308700718),(411,1139511872942538905),(412,1121518367771648213),(414,4787215711312213236697871265726632),(415,9335174023513430991036),(416,8191174119527472611470),(417,138555311210687),(418,1013430327178879111),(419,563017031214342189),(420,83568588398613),(425,8006855317920656318630),(428,9335174029560744943764),(429,972895730300821651),(430,4132530091355816509444),(433,1013427024415604872),(441,224851335888900),(445,76171514123198172359172303),(448,140754468642868),(449,79172421058601),(450,382851053470777349),(455,999899734134145169),(457,9335083925129450070164),(467,495452589698260999),(471,8449568153646822473861),(472,55531511914532),(473,1013431976379195590),(484,1031444175731146949),(486,1842001386330562566),(487,224306412503116),(488,46734747541509),(489,9150666050372171538449),(494,8191174121176740053134),(499,508963389318815791),(501,302088200883787143912926838834),(506,68723168157741),(507,42540427881791579993145869290943520917),(512,8389271631),(515,4058707082415199346758),(517,8855247886883912065045),(518,2535581003922877761965156278419502),(519,7584014415),(522,77380587498748243787415740),(523,7637744768020833730696),(524,1121518367436087494),(525,563017030140862524),(528,33853944789827131569438781),(533,307042983687550624507871477797),(537,508967237811183693),(541,508967237542346769),(542,463918594938707993),(550,9335092936727154057366),(558,14351972260597132320786),(564,68725852823612),(580,53332018831392),(583,1842018980529963033),(584,1463717709329129476),(587,65289927187904618432741486),(588,1013430322749120654),(604,490925348289396781),(606,4612194984565687418948),(611,68173345226776),(612,3542193743102302847003),(615,83014805782536),(617,14363033721),(618,16644751572),(619,131951059566633),(620,247725470450524196),(621,137454054760658),(633,67103315764159089451073556),(634,1013430326977274009),(635,9445872500154771898583),(636,15101305038),(637,33539064520726),(644,8191178623127905370262),(646,9335137998564702724284),(650,14647165200672978731078),(667,7674566190327542120583),(677,9335178524913900683425),(678,120960776315027),(679,77379554481080116186448017),(681,1139537163924217958),(682,2515298598550835377058386100469804),(683,9150593986187910340760),(684,414377898989232148),(692,213861857525859),(696,67077793480751),(697,563009333827764284),(704,29017724939481407440912404),(706,68010194893611054184792209),(707,1787958190802116614),(716,3800484196624749502471),(717,56629546967087),(718,7932955736241568268423),(732,17531453724441157293981700),(745,11953940565910712549380),(752,76473450434700800018735264),(753,999919526551429270),(756,34156250045217882449068076),(757,37783101318059662709833774),(763,76473450268042321884119180),(764,1153058408301273140),(765,9445746396066469290144),(769,563005485268787285),(770,743162665576996932),(776,7674777888098673107077),(777,309513120224451282288920018948),(778,56630687965263),(794,69822255308813957537128470),(806,828762943663120471),(808,141303419248764),(814,534854477731978009061391564837),(815,558479892791304238),(816,563000534513369133),(817,7342632904285299613845),(818,508966138433347621),(819,982941922646356913473246666773),(820,15089828488004130512916),(824,76473708756679523212951740),(839,213856219611140),(840,463901000940683289),(841,216055242866692),(842,218254266122244),(843,2140029502323630850052),(844,213858904293420),(845,222652312633348),(846,986405427121127564),(847,414377900196921350),(848,495452590638030895),(849,17531453764973553806098438),(850,123709488275637),(851,67076719501344),(852,990910129817288852),(853,463901001746030614),(854,68916446482411162749247630),(855,25389656068923175989297158),(856,828762948898177174),(857,3252501),(858,508962287793840164),(859,6494042131851214160008),(860,3186967),(862,3252503),(864,1153060608666992819),(865,3350807),(866,17593863929873),(869,3350811),(874,3318049),(875,3350817),(877,3219749),(878,3252517),(879,76473819383094722090934476),(880,51683154124822),(881,3350821),(882,3186983),(884,3252519),(885,463922444504342535),(886,139102583955577),(887,3350823),(888,216057927548972),(889,6107619350),(890,217707194990636),(891,28412966872728175315566596),(892,222105241501740),(893,224854020571180),(897,3285297),(899,3350833),(900,213861052039244),(901,9335115471767988977758),(902,216060075294796),(903,220458121805900),(905,139102583201876),(906,15369314406),(908,3350845),(909,3187007),(912,37782400256209871622873142),(913,3350847),(914,463918596079673369),(916,3252549),(917,3318085),(919,3187015),(921,3252551),(922,3318087),(924,222657145061452),(925,14757823148216879308818),(926,217709342736460),(927,27204004159657834113449988),(928,218259904036963),(929,224307217989731),(930,33853465129440271045066768),(931,8388993063),(932,216060880781411),(933,222108194734179),(934,68726255132717),(936,53332153065480),(938,4575224928077240451148),(939,3318109),(942,3318111),(943,116005389713495),(945,3099363781346339233798),(946,3285359),(948,454900949786730537),(949,18135842856281024290144260),(951,18135842856281025699545094),(955,56630687752217),(958,15053106167432971141196),(959,1139537711398584407),(962,67103316034363518663991304),(963,1139528917520515253),(964,32989040254996),(965,32946955209650384962371588),(967,3173110225794890932244),(971,212951379493263056944465543192),(972,53332153090070),(975,68726255534125),(976,454892702577008665),(977,67074370428967),(979,255033179546553311831286497284),(980,59380540940373),(981,51682885427219),(983,68916667739741308687400985),(984,68725987008559),(985,633901773527669425848832401617),(986,68726255362056),(987,549464995814227976),(989,8117540287063461625989),(990,9445872499604612448308),(991,279805279438555332391464910852),(992,77379554463065167384281233),(993,62128715849790),(994,62128917176382),(1000,968374535333134468),(1001,118209782145156),(1014,1139531663681945745),(1022,132503634845841),(1023,77380144799412321387192480),(1030,1153045214162190541),(1033,562979093835259945),(1034,25691813696313194063241222),(1036,463909248217538601),(1038,56631157776466),(1039,6308732987),(1040,1139528367697477686),(1041,855784546662424726),(1042,139104932995124),(1043,8389378110),(1044,139103322218702),(1045,68727060734029),(1047,6308913214),(1048,382838957232504857),(1049,382838957366747161),(1050,56631157776406),(1051,382835107532316694),(1052,436871705521192977),(1053,67077793439806),(1054,4612140933121606918180),(1055,76171514154725018883784857),(1056,62129319952471),(1057,14295408774),(1058,27203967239144243122667545),(1059,34088551882774),(1060,486445391383273513),(1061,16980295801),(1062,10268893316),(1063,136901614051368),(1064,101712878960664),(1065,141304224751712),(1066,141303955292256),(1067,8302007711854148894856),(1068,101715093651496),(1069,60480052568134),(1070,53332622827552),(1071,3542202753600629358668),(1072,10805780576),(1073,7969822186296669438048),(1074,55531042136100),(1075,1121528813467394201),(1076,8053882920),(1077,564568667961308929936789405849),(1078,101708449775640),(1079,8389509214),(1080,463926290647785513),(1081,1121520016703504534),(1082,1139533859148005463),(1083,8117526762517664243846),(1084,101716972601368),(1085,8389509182),(1086,972878684850667656),(1087,508963389050380329),(1088,2292159899516661791140634542882820),(1089,3172948079714691497988),(1090,30240126828564),(1091,30240126607365),(1092,999917878961578119),(1093,563012082606972988),(1094,1139548157295566941),(1095,9445872508951536042172),(1096,3320765255823988736044),(1097,103366442524819),(1098,8892267487368991350926),(1099,990910679707459732),(1100,418881500093194260),(1101,4169419075903608242180),(1102,140754468642997),(1103,8302034751048126169248),(1104,62129319952446),(1105,16175112294),(1106,14832804046),(1107,1139515171947372722),(1108,9445872508950931939516),(1109,3099161103420054618116),(1110,30238247649287),(1111,6241755206),(1112,463918594066292761),(1113,77380587354569826074599492),(1114,7969714099905612619909),(1115,123709488152729),(1116,56631426146372),(1117,950360688727212182),(1118,6308741171),(1119,84122639843460),(1120,76473450434700799750308045),(1121,16980353230),(1122,382843355748802580),(1123,563017030140936269),(1124,846777897163571333),(1125,100615582834820),(1126,117108257235078),(1127,10268876934),(1128,8389492796),(1129,8191322747111268884622),(1130,7969822190145161461893),(1131,53332153090118),(1132,212951378718396210410770571270),(1133,33854018585810625662386222),(1134,3320765255821304053764),(1135,414377898519330841),(1136,463924641380319239),(1137,633901773564567414845756317716),(1138,508966138433806377),(1139,32989040255012),(1140,4612194984565687156772),(1141,103912238432364),(1142,828762948898160788),(1143,16980336855),(1144,30240126918697),(1145,68725651234869),(1146,34088551882790),(1147,16980091054),(1148,454917442998018089),(1149,563012082606972948),(1150,8523395679932774531204),(1151,828762948898046100),(1152,12147925126),(1153,122105677245192745599516722),(1154,722987209224346665920328048644),(1155,454892702644117542),(1156,7010591510958058078358),(1157,1139511873076895877),(1158,8389492828),(1159,54431530385428),(1160,436895898266837017),(1161,486444289657053225),(1162,15301517381),(1163,3136216737647807332357),(1164,62128917282848),(1165,43985163067417),(1166,508960088904769561),(1167,896278454763593753),(1168,55531511914516),(1169,55531511914578),(1170,136901614182452),(1171,79171347030041),(1172,136901614297140),(1173,55531042029576),(1174,38487470710809),(1175,37936372719621),(1176,33854018585804027250196524),(1177,68727664648261),(1178,1787976885586771972),(1179,846777897297813668),(1180,563012081197359145),(1181,37782363340203724858834988),(1182,12818792558),(1183,62128917102600),(1184,382836208453320729),(1185,125350500278292),(1186,1031425482020004013),(1187,1121496924677243028),(1188,563000534983155732),(1189,62128917102660),(1190,3726688205987186515988),(1191,12685058222),(1192,563003285440069692),(1193,8302034751048126169233),(1194,8892267488468502978696),(1195,77380587498732848476881044),(1196,382843355278901268),(1197,1121499673590669445),(1198,828761849185280148),(1199,382835108740366361),(1200,8707709976289488437393),(1201,2535581002109120070639040177037353),(1202,423373002743554056),(1203,1121499673590669476),(1204,1121500773102297238),(1205,53332018872397),(1206,117654254428230),(1207,28715308972093318854197292),(1208,30238717452295),(1209,283758665985802284),(1210,33853944789819433645621292),(1211,563003285842878496),(1212,16980090932),(1213,30240126844950),(1214,614090803484090946724596883473),(1215,62128917299232),(1216,139102516609205),(1217,22542136057878),(1218,238708374114467845),(1219,1787975784867209222),(1220,302091525319110622449544675372),(1221,7674638263316085088398),(1222,309519165997576291463540981806),(1223,53332622385169),(1224,454892702174330905),(1225,13503566162689428013134),(1226,41210753663090956627257500137589833881),(1227,14295687315),(1228,60480052191239),(1229,127005875298344),(1230,127004800630824),(1231,136901614051380),(1232,594278926303732231058777817224),(1233,139102718173331),(1234,855771900198150286),(1235,34156213048129349400985616),(1236,563017031214735452),(1237,999917878962200726),(1238,67077793366063),(1239,1121500773102272665),(1240,26391030841369),(1241,3320765255822310834192),(1242,68010194893611054185111712),(1243,972895731307806868),(1244,5132006769845088456258192042885273),(1245,50583239565331),(1246,495452589698629654),(1247,62127104794641),(1248,139104060399804),(1249,67077793439838),(1250,1153058408905744568),(1251,8523409190731657134287),(1252,1013430327178879174),(1253,972895730301067411),(1254,55531041751060),(1255,563009333827960868),(1256,13503521121195059273806),(1257,125350030491668),(1258,2662693),(1259,508960090381033489),(1260,4612172462718186045493),(1261,4095641104608263618604),(1262,9445746396066402181280),(1263,495452588557656105),(1264,508963387439767593),(1265,65289927187904618030112904),(1266,62129320009766),(1267,65288783476258500376731781),(1268,62129320009798),(1269,62129655570480),(1270,824256600089084054),(1271,9445746394417134698656),(1272,77380144799408473029337248),(1273,32989308706842),(1274,5030572426815351890409900714655889),(1275,563017031214735420),(1276,158880638222340),(1277,139102516609076),(1278,563012082606833700),(1279,77380144799408472895103136),(1280,62126970511368),(1281,62126970707985),(1282,8781474434586324025489),(1283,8523251547150365376687),(1284,8389361724),(1285,1837530776414593102),(1286,77380586962747861326274601),(1287,1013431976379195542),(1288,53331011706888),(1289,75323056635921),(1290,1080990368634101844),(1291,56630687973398),(1292,972895731105652807),(1293,66498853138067003025858581),(1294,968391031027835033),(1295,77380587521266241387331744),(1296,126457864577158),(1297,1040432681274720391),(1298,232759024621528839717696741380),(1299,309521885379608566890307633196),(1300,828762948898250902),(1301,76473819184913246393303190),(1302,60480052568102),(1303,455617247425462296112953745478),(1304,6789226060327880024158),(1305,1819488887765319724),(1306,1121514519011033236),(1307,8191183131675536392342),(1308,8117414159882596286597),(1309,463926292795170823),(1310,56631627538470),(1311,9335043396576530505822),(1312,69823436044574056038678660),(1313,508963388580618281),(1314,53330877554705),(1315,1121500773102297223),(1316,14832607357),(1317,131951059410985),(1318,9187451426842921345172),(1319,8302007727800557142149),(1320,1130533264211607716),(1321,8412278309694296858709),(1322,1135032458745126981),(1323,8191178622027588354190),(1324,10268876933),(1325,77380144799411771899838671),(1326,8302007727799147896980),(1327,8523413666835372630078),(1328,62129655119889),(1329,454896551270432809),(1330,454910295165706265),(1331,4612194980714644938793),(1332,7047444454062500708488),(1333,8117490733720645304465),(1334,123709353918617),(1335,564567155771016743521914978452),(1336,3136320334185749331972),(1337,62128917086216),(1338,56826302738913760392159300),(1339,76473745650163272652611797),(1340,1153058408234655928),(1341,31131979875570177766735876),(1342,633901773859710819173389476008),(1343,1787959290313760772),(1344,247720521641435143),(1345,508963389520142377),(1346,6510305342),(1347,1837530776884428881),(1348,1139540462862303411),(1349,8523368657784918974599),(1350,1130522268155822230),(1351,22542538678277),(1352,26391030702085),(1353,1837521980321570894),(1354,959367338091905177),(1355,486444289657118765),(1356,14429888659),(1357,53198897996225465208152199),(1358,1002760449472315026431040233493),(1359,3173083187703512612868),(1360,37480722248671019093557292),(1361,8117540287063797440646),(1362,33853723433382603550695449),(1363,959367887847833774),(1364,29319956349332572229263364),(1365,34088551653395),(1366,53332421550148),(1367,53332421550112),(1368,623994324093756107126853312634),(1369,1139534415213011092),(1370,4501460462632102674469),(1371,999917327058567313),(1372,30225285519868054475153412),(1373,25692551701197325070286852),(1374,463901001746030617),(1375,4575211414528975290444),(1376,4575220423377497473100),(1377,1318928),(1378,1824004580007124998),(1379,37782658352987170354176022),(1380,37782510954695309593600053),(1381,26391030824985),(1382,990910679573217461),(1383,1139529467276443829),(1384,8117540287063797440645),(1385,4169419068205819101221),(1386,21442624430087),(1387,563003286044188752),(1388,454910296977645593),(1389,55531847393350),(1390,508960090381574231),(1391,508960089911697440),(1392,8412224257701466939417),(1393,807167736395659412763515887655),(1394,4575067280097163911190),(1395,67625804152854),(1396,62129655570512),(1397,68727060865116),(1398,68727060865084),(1399,1139543212245655733),(1400,274751466596843564),(1401,8187682863),(1402,68010194893611052574179473),(1403,6308634671),(1404,15302434957),(1405,68916889244808477129744544),(1406,549493036447866899),(1407,6308716599),(1408,1139540462862188716),(1409,59380406648917),(1410,7383104139014794921884396546482217),(1411,37480832969667857997201452),(1412,33851952311759398404145168),(1413,309510702520629220342969499668),(1414,68723033874452),(1415,1139533865389334624),(1416,55531042119757),(1417,37783027504065619404734508),(1418,4132331908230449299472),(1419,486444287844851717),(1420,824242854582960260),(1421,56631627382820),(1422,67076719501374),(1423,7382483003),(1424,167681563672652),(1425,56631425687559),(1426,8191250689517230866567),(1427,27203708975707365537128454),(1428,382828510462550021),(1429,59380540940324),(1430,68726255427661),(1431,2662705),(1432,7859159753297432559769),(1433,247606143699950350403966803974),(1434,463924644199129120),(1435,59380540940356),(1436,116004651442244),(1437,37480832969669508069965868),(1438,55531578957860),(1439,136903762042976),(1440,11732678730510846312494),(1441,1769943792292634630),(1442,999917878961684551),(1443,508963388110798895),(1444,8412688192243149996164),(1445,454893802491289620),(1446,20604737808119118684810542225729667078),(1447,1824007332947394631),(1448,14462706768234515324934),(1449,136903762026592),(1450,121502545199136),(1451,222657614962764),(1452,217709812637772),(1453,1121517267924459668),(1454,1040432131384615062),(1455,8892253977669620867212),(1456,563012082606932016),(1457,14967038156),(1458,68725986926624),(1459,1040432681274720431),(1460,6493974569610130817159),(1461,131947905449992),(1462,53331616104480),(1463,6789217039383924580437),(1464,68726255534157),(1465,972894631594598548),(1466,120411020517526),(1467,67076719501380),(1468,2089231806845254059076751080964100),(1469,64987510864683223969169433),(1470,936845489315389576),(1471,92918531629193),(1472,558479892791279653),(1473,454914145603756037),(1474,123709890928846),(1475,1153058408234418329),(1476,2535452245765937192140834678652932),(1477,558480992504234021),(1478,1139547610023649464),(1479,819717261501325353),(1480,136901614297112),(1481,11953940565911451246596),(1483,123709488251033),(1484,65288783485265699161669767),(1485,130298906689604),(1486,8191327264458147291289),(1487,65288783476248604302254213),(1488,1139547611097399480),(1489,65289927187904617560219783),(1490,69521204589670402033369222),(1491,8486475169637499846790),(1492,1837521980522930254),(1493,62129319985231),(1494,65289927187891973176492167),(1495,8449622214436684669076),(1496,7969822190145161560199),(1497,7969961814928219381908),(1498,68915560935102388437680260),(1500,6789226046583313539159),(1501,6789122479188201316485),(1503,12282159236),(1504,972895731307823254),(1506,1139547610023395412),(1507,62128715882575),(1508,37480832969667857997201445),(1509,4575301489820661661777),(1510,28413077566733106960080900),(1511,161084493905996),(1512,1013430327178879126),(1513,55531914567716),(1514,633901773380059439514133176481),(1515,75264524615086170844102863),(1516,62126970576913),(1518,1031425481885761669),(1519,7969961830873688367239),(1520,391858252256043033),(1521,68726054076466),(1522,990910679573217413),(1523,986407079945846932),(1524,8302025742199402438809),(1526,990910679572979859),(1527,14966300734),(1528,9194487876),(1529,29140346839060),(1530,9445854485755859697817),(1531,972895731106570390),(1532,1121518367436087446),(1534,121502813560914),(1536,972894631594926228),(1537,549493036112338997),(1539,999917878962176135),(1540,972894631594926233),(1541,999917878962151559),(1542,1121518367436087431),(1543,1040453574143393927),(1544,972895731106242695),(1545,1153045214564942040),(1546,118207634522244),(1547,1139543212782297220),(1548,53327991848977),(1549,55531914207237),(1550,8191322758109539254407),(1551,14429642884),(1552,139102651064473),(1553,1153060607593439420),(1554,1130525566757953671),(1555,1013428677710069908),(1556,68727060881470),(1557,1040453574210543748),(1558,9445854485756329459865),(1561,968375636791197847),(1562,999919528296767623),(1563,1121517267924459673),(1564,8892253978219376681096),(1565,114903663058969),(1566,1139529467276443844),(1567,136354878750761),(1568,9187514498681872752846),(1569,990910129817165977),(1572,851235859474063401),(1573,1153058408100200601),(1574,16711999588),(1575,126457663250599),(1576,62129320009773),(1577,10847144930335655264275),(1579,43985028718597),(1580,30829748465705265861550086),(1581,2535568624522595602140947095846982),(1582,391843406902665236),(1583,8523368657785120546951),(1584,508929300431577105),(1585,84122639941766),(1586,1837528577726980174),(1587,3320765255824324354092),(1588,46733941866501),(1589,563017031214538822),(1591,1842018980395655174),(1593,283760315320401964),(1594,7382720599),(1595,9445872513898734149806),(1596,2535603286540910613948541442342918),(1597,972861642084778119),(1598,563017029805056045),(1599,8302034750497363517593),(1601,309517956776577237111638843447),(1602,62129789829217),(1603,56630687997974),(1604,4612194981816908029993),(1606,7674566194725924208775),(1607,1153058408301519001),(1608,9335065929424987136153),(1609,950360688592978068),(1610,1139548160517701693),(1612,27204004159657838140555282),(1613,563012082741289047),(1614,68726859505751),(1615,454910297111961625),(1617,53330877685777),(1618,1153060607592603709),(1619,12027736550504988786756),(1620,53332488675408),(1621,1139547610023387289),(1622,6510313551),(1624,968375087236694163),(1625,9445746396616225054880),(1626,1121518367436087445),(1627,1031446924644491461),(1628,1040450275608510599),(1629,16980090927),(1630,27203708975708465048772612),(1631,1040455223410622617),(1632,14429642806),(1633,633901773527669423098173849748),(1635,454892702778163205),(1636,463893304023654407),(1637,423386199433338905),(1638,1297059234885861385),(1640,14228693133),(1641,1126026365982359730),(1642,15504023664),(1643,463924093772029977),(1644,1153060606586691772),(1645,14026326024),(1646,382835108136296470),(1647,56630687506451),(1649,33539064520742),(1651,60480052543575),(1654,66498779058364432614293574),(1657,54432000286740),(1659,62129185644621),(1660,30239120080915),(1662,563017029335531597),(1663,1918569481602930360324),(1664,77380587633869427754893521),(1665,1040432131183337622),(1666,1139548160517742780),(1667,9445818456959444689056),(1668,53332421533776),(1669,62127776063527),(1670,1139534415213011140),(1671,307043285955912527111399260236),(1674,60477300727830),(1675,3505273228957730586668),(1676,382838957635182617),(1677,123709689569425),(1679,53332622811168),(1681,508960088904769543),(1682,9187559531922454118424),(1683,30829305680793252013326340),(1685,30224768984008543076139012),(1686,62129789739056),(1689,56628540252207),(1690,999917878961954963),(1691,454892702778335252),(1692,1153060608667254963),(1693,67103352950413652806238343),(1694,999917329071923353),(1695,3542193746401240399948),(1697,67077793480783),(1699,5839142991),(1701,26391030841351),(1703,1918569482702643314692),(1704,1139534415213011077),(1705,123709488275664),(1706,279801652587444636142385905670),(1707,1130504673821900894),(1708,7382458423),(1709,4612194980716322660393),(1710,1071983720074371111),(1711,391847256133115929),(1712,68725987008574),(1713,454892702644117512),(1714,7932928714643804045465),(1716,7969822190145161576595),(1717,7969822190145161552008),(1718,463904850171043881),(1719,382835107062530056),(1720,67103352950408152362049574),(1721,139100570427539),(1722,463901001410486280),(1723,14905532195049400811564),(1724,463926292795285545),(1725,65289853400915678338285701),(1729,563012083211083824),(1734,441397847553171511),(1735,9445746397715535364256),(1737,1139547610023633080),(1738,67103352950426848959185046),(1739,28715198332165122271887366),(1744,10773132750418941878293),(1745,55531914371117),(1746,56631157776446),(1748,31131795439656287464644612),(1749,179771359150084),(1750,463926292661051433),(1751,508967235126427693),(1752,68726725238869),(1753,155037179813915),(1755,55531176370196),(1756,238718270792957957),(1759,391858250309730311),(1760,563012082741321825),(1761,62129320009815),(1762,60480052510807),(1763,62128917282903),(1765,55531042127892),(1766,2089231806845364757556692634509333),(1769,68723436593188),(1770,14647174208971610841094),(1771,67077122302031),(1772,454910295635566617),(1774,309515537338333352333466976260),(1775,68726255476821),(1776,6912958551),(1777,77379554490089513927573649),(1779,382819713698390024),(1780,7305658333200229924999),(1781,454917444138770437),(1782,29139474219027),(1783,53331481591816),(1784,454917444944371744),(1785,14646962510098753290244),(1786,382843355748802585),(1787,222657547345936),(1788,3542180229004751282192),(1789,562996686625349657),(1790,563017030879060045),(1792,62127776325680),(1793,62128782958640),(1794,43985028849689),(1796,62128917299292),(1797,283753167957860360),(1799,553985640220704812),(1800,68726725271643),(1801,68726724976693),(1802,309517654139239919536151314476),(1803,27203708975711765798461486),(1804,68727060881502),(1805,309519165997544756920166375479),(1806,508967236401504301),(1807,62129789599789),(1808,1783487578738401321),(1813,30829748429675369062522886),(1814,309519165997571786765207502926),(1815,1783494178157273166),(1816,563017031214809165),(1817,22542136057876),(1818,15089684372816524361732),(1820,62125561405457),(1822,67627347927078),(1823,62129319952422),(1824,558479892791279660),(1825,463922444504588329),(1827,56630687752199),(1828,56631426015279),(1829,508950742452011053),(1830,6936804533558808641621),(1832,391835709247488007),(1834,62127776047141),(1835,16980353120),(1837,423386197420032007),(1838,123616465476733266517180420),(1839,441403896880578610),(1840,68725315878991),(1841,8389255239),(1842,727939572700690847966047551493),(1843,68725651497020),(1844,9187518981938320146584),(1846,56631157776469),(1850,123314603001751481291939888),(1854,1819484489450373164),(1855,382836208453361669),(1860,441397847553171506),(1861,29319882602901317951209476),(1863,62129655373895),(1864,37480722248671019093499948),(1865,37480242588286357860892692),(1866,1837520330114523198),(1867,490917101146767368),(1870,689131017068421252)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696166 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f623b3ca650fb1 0x1d9c3dc482d81ce 0x1fe4255831c94cb 0x32ac3bf868314ca) (w 0x16b42d2879d0f5a 0x1e43f387c71956 0x1f1c2d685a514fa 0x299603c87e70d06)) (q (w 0x1f6a3b3c7670fbd 0x1f9c532821914ee 0x1e62d685a500f2 0x3a532cb3d1a7d) (w 0x253c4ad88931446 0x224e18982c316ce 0x290203cc0790fc5 0x1a2c53c495b8fa6))) (q (q (w 0x268c5f2895a9447 0x2906253845f0a22 0x262253ec0f91691 0x273c04284e90ca6) (w 0x299c2e0834d069e 0x1f6c0e580410fce 0x1ee418c87e30fbe 0x2e442d287c70626)) (q (w 0x194e2d687ad0f8e 0x1f1a4c4c51116b5 0x1d9c3d64b679722 0xc4c3dc85ad0b4a) (w 0x194c5208b670f8e 0x3e44ad4b958f8e 0x273a07ccb5b17ca 0x1f7c3f381cb0b82)))) (q (q (q (w 0x151c50c83c4939f 0x137407c4a1980de 0x1d9c253845f139e 0xc4c3dc87e30b4a) (w 0x1f1c5ca8b670ca6 0x127a07cc5ad0f5a 0x26bc185862f0b3e 0x1eb2189c139095e)) (q (w 0x167c65846538b5a 0x86c45d49af86b6 0x128210dc95b001e 0x4e42578d950b3e) (w 0x167c0c883128b3f 0x4e44d7821b0042 0x1e743e380f9095e 0xc4e52087d88437))) (q (q (w 0x1d9c2cfc0390f71 0x2b8418984871446 0x86c3f180790f8e 0x86e32985a501f2) (w 0x8bc139803f18b1 0x10d403783c51322 0x299c1a6834f0396 0x1f9a189c7e30b16)) (q (w 0x1f6c0a582cf0082 0xc4e10d8c4d0626 0x256e04a82190fb1 0x1f644d7c2190fb5) (w 0x273c41f879c939f 0x16b403c80f90436 0x3e618987d90b4a 0xc4e3f380950fb5))))) (q (q (q (q (w 0x86c07c87df1ab6 0x1ce207cc5a50fc6 0x1be427484e1081e 0x10d431f89ad0a86) (w 0x20fe1ba89fc8437 0x3e62d680f90f59 0x1f1c07c88930f71 0x224e2e088e881f3)) (q (w 0x1e607c80790fb9 0x1e207cc7670f39 0x2b5404040798b52 0x23a64528be48ecf) (w 0x26b64748a7d001d 0x3a724e7c10d11fd 0x1b8245ac165116a 0x170425e46e18a32))) (q (q (w 0x117c253847c897b 0x23a64748b489447 0x1eee1eb88a50f75 0x3a520c4e10a85) (w 0x268e4c489a30216 0x236253ec3471c29 0x1a4c5a848d98076 0xbec46c82f895ab)) (q (w 0x11bc4ec48d9856a 0x11be2e084bd11f6 0x157a4ecc137001d 0x6d445b852f1372) (w 0x2b844ad87da95c3 0x1f7425b88530b4a 0x111422384d690a7 0x1594659852b07ae)))) (q (q (q (w 0x6d448a8bfd0abe 0x114425b85a50fbe 0x32cc1f483d6888f 0x17ec2828a6d17ea) (w 0x12dc3d684470fb2 0x20fc5364447836a 0x267c08244d78396 0x3132082c4b70f72)) (q (w 0x1a1c3f187ad09ae 0x21340b34105820a 0x267c3c68b9f01fe 0x24546ad8a030f72) (w 0x4143ec85a50fbe 0x1f6c22386870fc6 0x4160da84b70f5a 0x1f643f18d5b1899))) (q (q (w 0x2e5c4cf845f0b52 0x214c3f38105197e 0x16b41b387ad0fba 0x169410c41058f3a) (w 0x140c3d985648433 0x14ae4ec88fc888f 0x135c3d68d5b0fb1 0x1e743ee85ad0f5a)) (q (w 0x17ee2d487e289af 0xbea26bcc4d09ae 0x27443581110566 0x1ee44cf85a501fe) (w 0x12dc082807909ae 0x2762d6879d0fba 0xf5c48a8c49143d 0x340422386490fb2)))))) (q (q (q (q (q (w 0x395c0dd8c2d1966 0x16942fc87df096e 0x2743f388550b52 0x1e743ee84b70f5a) (w 0x15c539409d8b5a 0x30cc0d68165020b 0x1f6c16880db0fc6 0x18ec18f8095122a)) (q (w 0x2743ef85ad0f5a 0x86461087da89af 0x16b42fc84d70fb2 0x2a2c00742198fce) (w 0x117c5ad8be501ea 0x127a26bc5ad135e 0x41443e449f8266 0x245409987e30c6e))) (q (q (w 0x1f6404a87db013a 0x4163f3821909ae 0xeac23a844f093d 0x1f6404a89150fb6) (w 0x41426e85111186 0x23a2082c5a50fce 0x1f64080845f17ee 0x16943ef81331ab6)) (q (w 0x1a2c18f87b90fc6 0x16b43d685390c9e 0x86a10cc09d020a 0xd3410c87db0a3e) (w 0x1f7c3dc8a67069e 0x14e434585a5063e 0x41432785ad0f5a 0x2e22082c09d0fc6)))) (q (q (q (w 0x86e16b8219869e 0xc7e295812d11f9 0xbce04a82f30fcd 0x12d43ed849f8fb2) (w 0x27403c8105095e 0x41628b8542813b 0x106204ec5a90139 0x1e7226bc3ab0a6a)) (q (w 0x11845f3409d813a 0x15cc32e88928a57 0x6cc64646498b82 0x3fe07f87b88cbb) (w 0x268a3d9cac10a8d 0x1e6241fc45f1972 0x1f743d680390236 0x2b4422785a50f33))) (q (q (w 0x3c2d6809d00f2 0x113c3cc485397da 0x1e42d285ad013a 0x1e640868b488f33) (w 0x1e662d288530012 0x4345a4862f1769 0xfa431b880c90a7 0x16940868485072a)) (q (w 0xfa63dc80090f32 0x104e20986371825 0x280c3c681b70c21 0xf5c20987ad0fc6) (w 0x11842428a4f06ea 0xfa40078ad1021e 0x1e642d685a917da 0xbc64943e98f72))))) (q (q (q (q (w 0x214c209cad1021e 0x1ee42d685a507d2 0x11863d787f687d3 0x11843ee8dc70fc5) (w 0xf5c26b8611813a 0x13f428785a90b4a 0x16b41f484dd0a0a 0xe43d643e98f72)) (q (w 0x121c3dc87dd0073 0x135e04e85ad0b4a 0x2543f386030fbd 0x135c23087dd0fb2) (w 0xfa43dc85ad013a 0x38bc49144618b4a 0xf0c1cc83a10d2a 0x31741be80e501be))) (q (q (w 0x2743ef845100de 0x169404a80790fce 0x153a26bc3e90fb2 0x2f643c644fd837a) (w 0x180e04e87e30a9f 0x13f63e084f909f9 0x13e4491844f138d 0x36c537479989ba)) (q (w 0x1e6444588fb0696 0x16b427e863710aa 0x16943ef87e30a72 0x24543ed8603037a) (w 0x1ee41f484d70fb2 0x16b43d684610b4a 0x118602a87da87d3 0x135e5ac87c30e79)))) (q (q (q (w 0x217a27ec64510bd 0x16a41f446038812 0x248a3cccb3f07d3 0xe642288db70516) (w 0x1eb403783c30742 0x1f6c04e89150b5a 0x1e642d287df0626 0x10c41e7428b8fb2)) (q (w 0x1f7425587da8f33 0x1f064a787b88f5f 0xa2a31cc6391139 0x2b2a145c3e916a6) (w 0x209c633829d038e 0x147c20784e909c2 0xa2c29c87b90c22 0x169404e8079090e))) (q (q (w 0x1eb43f185a50fbe 0x18e631c89808c23 0x18e43f385a90c21 0x14e40a584870976) (w 0x27414587b907d2 0x169401c43e98b5a 0xfa404e828b0f72 0x17b42f540398b5a)) (q (w 0x2ca411a8df28517 0x14842a143e99502 0xb3c02087da8977 0x16b604e814b0072) (w 0x18462d684a70fb1 0x139441b828309ad 0x135e073892109be 0x181a31cc0651309))))))) (q (q (q (q (q (q (w 0x1cf437a85ed0b8a 0x1f0c53f88368f87 0x135c1b4836b0c72 0x39c49084e509be) (w 0x2e046ec44d7886a 0xf1a31cc36906d6 0x10d431c82fb02a2 0xad407382db09ae)) (q (w 0x135e3ef89150fc6 0x193c2d286110b52 0x1f7403c809d0072 0x18ea2d6c5ad0956) (w 0x52c03c82ef1cd2 0x16b401c82cf013a 0x10441f87da8c23 0x2740a58039059e))) (q (q (w 0x1e2020c7d90b5a 0x16a4327803909ae 0x1062d2809d0082 0x184226bcb5915fd) (w 0x106020864f10aa 0xbf22d2c0e31a6d 0xf5a10dc2b50436 0x2d0c06b45018a02)) (q (w 0xad40ac815500ba 0x199c62e40d78236 0x46c17e81f10dea 0x1c240cc45a9856a) (w 0xd3406e85b88333 0x264440985a51a6e 0xad4626865314ce 0x1f9c01c8079013a)))) (q (q (q (w 0x12e432c40398082 0x204c2d44041869e 0x199c37a4079856a 0x27615a88130f12) (w 0x153201cc0390bf5 0x4f424e44b98a0a 0xf2423e45a588ce 0x17042e3817c8b53)) (q (w 0x16e62878a228b5b 0x59a2abc5570941 0x1ee22fdc1010952 0x38c0ab46119192) (w 0x80c40a463980ca 0x21e43dc41ff83fe 0x12ee20084ba8407 0x103231dcd3f15d5))) (q (q (w 0x3564718852506d6 0x18fc63a886f10f6 0x18744a6895e8ca7 0x182a32cc0e70c3e) (w 0x2882333c5ef15ee 0x2244c580b70092 0x10844864709809a 0x18fc27382970836)) (q (w 0x264a210c5210a36 0x109429d870d0ef2 0xe3434e83d68f87 0x6bc45280870d52) (w 0x1a763218afc871b 0x1ee2086c10d0f71 0x14b45eb46a58d4a 0x203622288c08fef))))) (q (q (q (q (w 0xf7240ac9690f71 0xb1c3dc48378136 0x20fe18c8b98858f 0x182a429c6210081) (w 0x2cca435c5ef15e6 0xd1c1a682b715da 0x9644f548798c7e 0x222e21a893890fb)) (q (w 0x224e499842f078d 0x1ee21afc35f0f71 0xb943dc41db83b6 0xba617487b885cb) (w 0x1ee20f2c1e50f71 0x41c3dc42e785ce 0xbae17587b8820f 0x1ee2176c2ed0f71))) (q (q (w 0x3dc3dc41098212 0x3ce07987b881ef 0x1ee207dc0fb0f71 0xb843dc41038206) (w 0x43e08787b885c3 0x1ee20f0c1e10f71 0xc443dc430f861e 0xb0e16187b88623)) (q (w 0x1ee20f1c1e30f71 0x7a43dc41e783ce 0xca6167832883d3 0xc92191c2cf0645) (w 0xb3c0f54325859e 0xd861b087b883d7 0x1ee244ec9370f71 0x242c3dc48a592ce)))) (q (q (q (w 0x23264a387b89183 0x1ee247eca1d0f71 0x23fc3dc490b92ba 0x24de51487b891ff) (w 0x1ee24a3c9e70f71 0x2a643dc494d959e 0x256e53a87b8929f 0x1ee24aecafb0f71)) (q (w 0x255c3dc40838106 0x259e55387b892af 0x1ee24b4ca470f71 0x25143dc49019202) (w 0x26065f487b8928b 0x1ee24c2cbdd0f71 0x23b43dc498b9922 0x26be62187b891db))) (q (q (w 0x1ee24eccaef0f71 0x2dbc3dc426d84da 0x208e41187b893cf 0x1ee24f5ca2b0f71) (w 0xb3c2054a0396ba 0xcde19b87b88817 0x1ee250ecd730f71 0xb3c3bf4205840a)) (q (w 0x287e59887b88eff 0x1ee219ec2cf0679 0x4d43dc43938726 0xebe1d787b8826b) (w 0x1ee204cc0990f71 0x1ac43dc44f589ea 0x1e1e3c387b88d63 0x1ee2514cc930f71)))))) (q (q (q (q (q (w 0x2a543dc46638cc6 0x291e55187b89457 0x1ee24cac2cf1329 0x83c3dc49cf939e) (w 0xb3e16789f4841f 0x1ee24face4d0f71 0x99c3dc44138826 0x1ee656687b884cf)) (q (w 0x5423c862112bd 0x112405f4017802e 0x1fcc01c87ee92bf 0x36c42b88a7c8fe7) (w 0x2cb431f85c11a86 0x19ec3018826949f 0x398c1e246038c7e 0x29fc0ab4a6f8802))) (q (q (w 0x48e35f812294eb 0x1afe074891705b9 0x245e2fe863307a5 0x2a061168d5d0789) (w 0x1a8a54ac1c305b9 0x38c6dc4a9986d2 0xcb45798e169547 0x23446a186091c22)) (q (w 0x18fc718886f10f6 0x1fcc04a87fa954f 0x129422f85a88fe7 0x29762598a5c8b53) (w 0x194a560c1b11a0d 0x206417c4653993a 0x2b36633887a9033 0xd3c114825511a1)))) (q (q (q (w 0x305c68642558386 0x1cf2286c50d1aa2 0x38c0a686951a3e 0x2b462438712959f) (w 0x202c40082df0fad 0xb7c38948018fea 0x20043ee87c70fb2 0x2b4656887e695c3)) (q (w 0x2543f34ae195c2 0x1e34171882895df 0x182c21184390ac2 0x5142844af78fc6) (w 0xc1a57dc4610a5e 0x8c63e3830d0462 0x34e4251841d1051 0x2bec2ec82310c5e))) (q (q (w 0x51429781a115ee 0xb62118c7c708c2 0x10761598629192a 0x26743f085811c7d) (w 0x1e74073841d061a 0xb8c414855d095a 0x109c1ef84390f1a 0x182430585bf0846)) (q (w 0x2bbc11886510fc6 0x208c10f87dd0a5e 0x11ac3f38461028a 0x8c63ee81b10f8e) (w 0x22dc25689b915e9 0x1b43ce878d036a 0x8c43d6822d00de 0x1f9c23087dd0a5e))))) (q (q (q (q (w 0xa0457087c708d6 0x9c41b5827504f2 0x1294615423186ce 0x354c02e8cda84eb) (w 0x25ec1b583691c56 0x35443f383f5108e 0x87c2c587c704ea 0xecc1cb8a0f0222)) (q (w 0x157213aca0f028a 0x5640d182799876 0x291c13a87ad00de 0x301c0888397170a) (w 0x271c2978a0f0766 0x16f213ac45f094a 0x176c34442e38072 0xdd468d833d0ac2))) (q (q (w 0x119427c847907ae 0x4440d184a3089e 0x39c66e878d02b6 0xb8c2b58099122e) (w 0x1f8c13a87d90a5e 0x1eb403780390fca 0x177c27c83f885c7 0x119426d408d811a)) (q (w 0x355c181808d07ae 0xca466e81110b02 0x10e404c878d01ce 0xdd41bb8423084e) (w 0x24ac1e1891b0fbe 0x1eb403782e3072e 0x1f640a58539090e 0x23601c87e304ea)))) (q (q (q (w 0x35bc06a875309dd 0x17fc49e42e38222 0x107417184f3061a 0x114c67b84dd0b7e) (w 0x15e43f3861908aa 0x196423789d308f6 0xb8e48a87df01ce 0x78411e82610c21)) (q (w 0xc3c09f87d316fe 0xb8c16182051406 0x169c48a8bd90f1a 0x14bc29c808d0426) (w 0x2363f182750fb2 0xb0c18789790c21 0x56406d8266840b 0x8143d6806f02ae))) (q (q (w 0x137413f42138132 0x1f8c3f3868915d6 0x85c01e8212847b 0x1eb456c892d1622) (w 0x1f7c2c58487040a 0x9d43ec8099122a 0x1f4c50185bc840b 0x1e34220823d040a)) (q (w 0x2643ef891517b2 0x1f8c13a87d90a5e 0x81604683fb0072 0x19f42f7829d1c1d) (w 0x7bc1b3867f1362 0xca445d83070b02 0x11e42d383e10f5a 0x18bc22789d308ee)))))))) (q (q (q (q (q (q (q (w 0xe40a584870946 0x1c54171421381ce 0x44466e87ad133a 0xfec1d582050426) (w 0x1f6429c858b011a 0x1f8c177852f04ea 0xe42978994811b 0x7e440c4205895a)) (q (w 0x85e0e583b08427 0xec211ec1c31d2d 0x1e5a130c37d107a 0x99e23b847b07c6) (w 0x63a13fc3e50b9d 0x21ac4c642e396ae 0x9f414088f4867b 0xfe614c860b0767))) (q (q (w 0x374c70981cb04fd 0x29c464f427f8482 0x11be14c8b46883b 0x1c82028c05100a5) (w 0x16c1e64053918e 0x207c720405b8cd2 0x13be01b837289b7 0x2a1227cc1e705d5)) (q (w 0xb1434c8b57057e 0x173c656876d0ee6 0x4e44e742bf8caa 0x145c3c245618622) (w 0x16fc57445cf931e 0x9340f388a48bbf 0x1826494893712f2 0x186c1a5883112f1)))) (q (q (q (w 0xafa334c6790e16 0x2434463832d04b6 0x18fc413841b09ce 0x224449d8e66857f) (w 0x63238ac8d10b92 0x2b5a390c0870212 0x1a3469c4753886a 0xe433888f71a06)) (q (w 0x20662568b9c8fa7 0x1ce039813702c5 0x329a411c0e711b1 0xd141da48298e62) (w 0x38f21a2c4ab1392 0x20c62f3886b1a16 0x20f61bb842d077d 0x54c34d8d7719fd))) (q (q (w 0x12241e384550026 0xb141bb842d19fa 0x24341d1825b0d3e 0x1484273841b0842) (w 0x25ea49bc63f0a36 0x9cc71e493d807a 0x3874701427395e6 0xf541a243ff87fe)) (q (w 0x4fc25143458072 0xddc5e743d588ce 0x11ec00f81d708a6 0x263607388df08ee) (w 0x13ec17f81fd15e1 0xec42341fd822e 0x3a46d5499591ea 0x29cc6538455006e))))) (q (q (q (q (w 0xddc4b5883d08f6 0x261c34f496b886a 0x11ec1ed8032933b 0x20a638688288067) (w 0x19ba4dcc4351795 0x271e31e86171736 0x2dda4e4c25b152d 0x15fc2be8b070c2e)) (q (w 0x185c3e18ca68afb 0x1c343d485790e62 0x1dc23e1c4e5160e 0x15e41ce85d1130e) (w 0x2ddc2128617077e 0x24aa2e8c4e50f86 0xefa3b8c3c707fa 0x11ea3e1ce630802))) (q (q (w 0x141c45449cf8caa 0x22a62988de28a0f 0xf5a266c4cd0a4d 0xfc4954a038a52) (w 0x336436f492b806a 0x105628184150cda 0x83a336c0950e25 0x28ac083802f1196)) (q (w 0x126c0ae84a2805f 0xdac3d188f482bb 0xe36085838c841f 0x126e10f863312f9) (w 0x145639e87450a29 0x10042f88525080d 0x51c10a89ec880f 0x1b7e14b8b56842b)))) (q (q (q (w 0xf1c1df801309dd 0x4c01b8cfe89df 0x1a3a009c3c7077e 0x64a3a2c113022e) (w 0x1d144bd8d6f006a 0xd648286d90dca 0x64e1b583f51465 0x1b963e480190f95)) (q (w 0x2a7a01ac2b50069 0x1a041c047a3807a 0x2236446857e92fb 0xba20f1c1e30f59) (w 0x1e5a4f6c0f3058e 0x285469644bb8976 0x18a417347978fe2 0x16ce2d987ac8c53))) (q (q (w 0x2ec40b68023001d 0x14942008cec941f 0x1de03b87ac9467 0x32523c12d1ad1) (w 0x362578039025a 0x3552096c10114b9 0x25ec2138b930916 0x1a3c10c83f90e4e)) (q (w 0x47c0e481cb0352 0xd3422b8459056a 0x224c5a783c28917 0x3b437c8067003a) (w 0xd34245888509b2 0x186422c84570d5e 0x122e15a8813023e 0x10bc31186410e71)))))) (q (q (q (q (q (w 0xf1c4fe87430732 0x2a3c00e81f90786 0x3844532464180ce 0x188c3a185c11352) (w 0x124c50b84030c7e 0x190434a81490f56 0x374c37a86f90df6 0x204c08f888509b2)) (q (w 0x1d045f14493856a 0x13660e582b50dea 0x2c7a320c5cb1225 0x102449846af865a) (w 0x27f611882689353 0x22aa532c5c715d1 0x14da455c9950036 0xe6451945378116))) (q (q (w 0x141e34285068733 0x20863e580b31041 0x1a7c06a8b2302ad 0x2eac22a83770e7a) (w 0x33cc23b847b032a 0x2946528866e9467 0x236646c89950d3d 0x1ea2109c3970425)) (q (w 0x14d46054a978f16 0x154e2a987f295af 0x2eea3f9c0391881 0x42c3dd4ad98372) (w 0x22a60db88a88f77 0x1a82331c3110cc5 0x6bc43b46a18be6 0x147628e885c90ef)))) (q (q (q (w 0xa2a139c27704e5 0x6e445a428b8bde 0xe961d2840690bb 0x2bba0d4c1c90351) (w 0x39400b40b5816a 0x101e2b38598802f 0x1eb22ccc64f1561 0xaac3d645b58b6a)) (q (w 0xab615687ac8557 0x1eb20eec1dd0f59 0x16c43d641db83b6 0x169e2d387ac8b63) (w 0x1eb22d5c5ab0f59 0xac43d64317862e 0xa9e15387ac8563 0x1eb2152c2a50f59))) (q (q (w 0x1fc3d642398472 0x1f603e87ac80ff 0x1eb203dc07b0f59 0x7843d6407580ea) (w 0xc5618a87ac83c3 0x1eb2187c30f0f59 0x8343d6423b8476 0x77e0ef87ac841b)) (q (w 0x1eb211bc2370f59 0x24943d642118422 0x87610f821c8f5b 0x7aa0f6c21f03d9) (w 0x87c19341eb843e 0x16f610f85bc864f 0x16da2ddc21f0b75 0x87c19445b7843e))))) (q (q (q (q (w 0xc8e10f83228653 0x194a10fc21f0649 0x17f41e943258032 0x126e2fe849a87a7) (w 0x194e1a7823d11a1 0xae400e8dbf01d9 0x298c3b482dd0c42 0x287a492c14b0396)) (q (w 0x248250fc2c30622 0x139c1d8895105aa 0x273c6ec495186fa 0x273e073837d0f52) (w 0x358c6e9803b1bb9 0x1bc0e589910f42 0x2d2c0a68ac69563 0x271634389c4958f))) (q (q (w 0x23766f08c1b11b9 0x61a336c4870cd9 0x35920c3c31500fa 0xe6c54b4ae1862a) (w 0x2bd63a28ae4952f 0x2ea24afc2b112bd 0x2bde2a485470a42 0x148429d886b1121)) (q (w 0x1f8257dc63f09d2 0xa9c1264b078072 0x12ac3fb42a7855a 0x2c4639685d28fef) (w 0x1cf4396842702f9 0x19402e80d506e6 0x2fc02180ba82fb 0x9e01381ea8087)))) (q (q (q (w 0x46c5f0859112f5 0x643ec4b318c3a 0x188c2b78740968f 0xfcc014844f072a) (w 0xd340c6847f0dea 0x2c640b543f38696 0x1dbc43c4b199ad6 0x61a6800101c6)) (q (w 0x121c3bf80b30aa5 0xd9c3168a5e8aa7 0x18d4088830b0612 0x1dc00746359336) (w 0x8440a3830a8eff 0x2f045fb831a94bf 0x2e8c45f431b88be 0x8409c816b02ce))) (q (q (w 0x2d4613a87e0969f 0xae46d4803b0101 0x72c69b81d302ae 0x37b2040c99100de) (w 0xf40ab4b5381ba 0x4e418d4b5d806e 0x118c41f800e8637 0x36c32444638c5e)) (q (w 0x2e945e046498f12 0x26de1c889b6907f 0xe2e5b1838b0b71 0x125c28b81ef1ae1) (w 0x68224bc5e71462 0x23f22dcc4a1009a 0x87c0814a318722 0x345a081c16502d6))))))) (q (q (q (q (q (q (w 0x35ec58c4b6787ca 0x28ac2318b729633 0xc8c2da4463820e 0x112429b4a2b9742) (w 0x48469c82148893 0x30f41ca83ef07e2 0x1a042d7845f0012 0xfbe22f883e872b)) (q (w 0x2e9c024c0491781 0x1221f8c03908be 0x266c0c34045808a 0xb1c0f182e88093) (w 0x233a041c8590106 0x61e0b3816b00ee 0x241a163c1e311d9 0x9f614c8d8304fa))) (q (q (w 0x20fe00f801d1109 0x6a2249c48b0925 0x23b64428789069a 0x3a0cbc34d032d) (w 0x1dc03e823713da 0x241e1f28974846f 0x3525b4c07516d1 0x39244b74b6f99be)) (q (w 0x276c33d885b10de 0x15ea4b7c63f0ace 0x1baa2bdc5cd03a2 0x22e45e446eb8a3e) (w 0x2dce2b387a91636 0x1aa25bfc37f1a55 0x2832287c3c90a1e 0x296a432c1cb10ca)))) (q (q (q (w 0xdd46fa4a0d8a5a 0x39c44788e30696 0x22e44e48b3a911f 0x37643d4847b08a6) (w 0x1f7c48a89d30ace 0x17f432780e7111e 0x27744ff83d68f53 0x2f32447c4a513e2)) (q (w 0x207431084571546 0x1dc03e800e9173 0x76e0ed889c91c7 0x3ce09580f311fd) (w 0xc3c10881470d61 0xc3c1b081da8257 0x38423984ee828f 0xd861298e4a83b7))) (q (q (w 0x5422989b9078d 0x20fc442847b08f2 0x2bd436c401581d2 0x131472f4479920a) (w 0x4445a28a10898b 0x263c60c806b0a2e 0x241618a89e2913b 0x2f4045809f07ad)) (q (w 0x28c1eb40438086 0x20cc15a8478813f 0x18450044799282 0x20fc4438a72931f) (w 0xa0e1418154910f 0x22140cb834f1571 0xfb422549dd8f12 0x22405f841704de))))) (q (q (q (q (w 0x236046879c87db 0x105e44384350f7d 0x4a60b6812911c5 0x6bc04482ab017d) (w 0x181c13b82a0817f 0xe242e08b610196 0x1ca43998705194e 0x32e21a873d0e72)) (q (w 0x5b63748c530d29 0x348a13bc1fb1a95 0x17a42aa444b8746 0x112c44388828aab) (w 0xa2410e444b8d56 0x6e60dc8a6a843b 0x106a2f4c9870ed5 0x1bd220dc34d0c86))) (q (q (w 0x190e4dd869511e6 0x33744d881130431 0x1dac53f8e208ed7 0x353c67c476b99ba) (w 0x28e417547bf99fe 0x130460348838212 0x17c11549e3801e 0xd7e1af84f893e3)) (q (w 0x4d2046c08d0f8d 0x245c2de41359202 0x17744b044f98c66 0x188a2dec97903ce) (w 0xa6a4b0c2bd08aa 0x2a3c3a2814f0db2 0x17047478a7c93ff 0x14645204a0184fa)))) (q (q (q (w 0x146621a8d0b0416 0x1a642b4869d0d1d 0xa640e483890e4e 0x14644c889b10456) (w 0xe7c21a893900de 0x3b447643a18742 0x872076c2b5023e 0x34fc32b404b8096)) (q (w 0x24bc4ac421d9d1e 0x62228cc1c901d2 0xad4409469d80be 0x196c12d86569423) (w 0x296e53a86f49473 0x3a535c1431839 0xc6a53ac07500f6 0x2da218dc4a9062a))) (q (q (w 0xe341eb800f0116 0x2c941da438d835e 0x265420b4b25809a 0xf0a59dcaab11ea) (w 0x1ecc2a44b4581aa 0x2b0c045895e8f67 0x29fc4bd495f8f1a 0x9041628e1296c3)) (q (w 0xe5c66084a2970b 0x1c240684b89923a 0x12a40838c008e13 0x23bc3f34b9588be) (w 0x1f8c2738918972f 0xb125cbcb970fb2 0x128a5ccc90d18fa 0xd4e1d6821106a6)))))) (q (q (q (q (q (w 0x238c1e2839707a9 0x13cc68743ad80ae 0x10d43f081330bce 0x13945d481db07ab) (w 0x130c28b83fb09ce 0x1f644bf84350a92 0x128c20f85a09737 0x266c57088bb0c5a)) (q (w 0x107e1d583150272 0x19cc60185a70f9d 0x128c6878741089e 0x76c5ac813309e6) (w 0x10d42738af709ca 0x168626185170b16 0x19dc377820911e9 0xdc64287370bde))) (q (q (w 0x22bc6f783e5194e 0x29f201bc43507c2 0x18fc1f5886b0b82 0x128c2278037157e) (w 0x16843e48133056a 0x25fc2a485170986 0x2e6c2c583ab083e 0x1e7421a83fb090e)) (q (w 0x372c1bf8294806f 0x76c65388850f12 0xdc3f143fb8a92 0x2d4a01bcb9707ae) (w 0xd8406a841d03ae 0x2d64371801700ba 0x2b7c57b815b0f1e 0x25fc290843501ce)))) (q (q (q (w 0x1e1402e8878883f 0x1fd431f834715f6 0x145c21a846511de 0x107c48c897f0986) (w 0x227415045a1890e 0x321470f8c650e0e 0x1e5c3f78a1504e6 0x25fc2908919086a)) (q (w 0x25ea339c487083e 0x1f1c06e805d082e 0x4440a2815502b2 0x19cc2c583ab0942) (w 0x25fc28b85a107ae 0x14e4319814b0982 0xa545a94417806e 0x2d6420e86dd01aa))) (q (q (w 0xa5602e80170a42 0x151c21283bd1575 0x5c02e8295077b 0x122400bc15b0f1e) (w 0x121c20b87f10816 0xf5201bc0370296 0xc446743d587b2 0x21b415c816306e6)) (q (w 0x11b468783fb1206 0x162c65384f306fe 0x4cc11988e307aa 0x137428b8487035a) (w 0x2d6439986dd16ae 0x10d42a481db09ce 0x14841ec851b079e 0x1f6401b879d12fe))))) (q (q (q (q (w 0xfee2c7896087ab 0x32a1eac3d50fc5 0x1ecc615889d0022 0x19cc20f85210b16) (w 0x25fc48c85170986 0xdc1ec8487086a 0x14e4319814b0982 0x102c00b40cb87aa)) (q (w 0xf540a580cb0fe2 0x5e01b83d9090e 0xde0b1835318c5 0xa344ca83fb0411) (w 0x90c3238ce31ab2 0x1e2412b835518ce 0x2412065c2b5110a 0x32c3e3886d006e))) (q (q (w 0x4cc477823307ae 0x148428b84870fce 0x1ba435e84e709ba 0x6b45ab871716b2) (w 0x77c4e687de806f 0xab4049826f0382 0x175c51b88f70a12 0x1f9c01b87c71982)) (q (w 0x32c43681ad0a2e 0x1af43748b570e2e 0x121c29084e716b2 0x76c06587c7075a) (w 0xf3c35e86e90e2e 0x2abc2438b5916ae 0x139c29085170912 0x4e40b140378a92)))) (q (q (q (w 0x3c40bd4093862a 0x2fc5be8955049a 0x6b43c6807f0562 0x10dc05fc42300ff) (w 0x5c3ce80370197 0x22145c08788806f 0x1e7405f854682f7 0x5c01b8547086e)) (q (w 0xde04f80bc802f 0x1e3a00bc0170fb1 0x56c2448487052a 0x19402e83bd01ce) (w 0x1f64073848902b6 0x6bc61c8036813f 0x5e04f8016806f 0x148431f89511731))) (q (q (w 0x110c1eb409f8a36 0xac461c8037017f 0x3c07e8092806f 0x297c18382cb11c6) (w 0xc400741df862a 0x36c07880fd0d3e 0x3c1cb89ca81e3 0x15c03a807b078a)) (q (w 0x95c1aa4233806e 0x1c640ed8789110a 0xdac1d9867e84df 0x274a156c17b052b) (w 0xd9c1b882c9105e 0x1f9c3e381df1aae 0x3a541df42cb8266 0x77c0ed847306ce))))))))) (q (q (q (q (q (q (q (q (w 0x21b409987c70596 0x14f42a084dd0346 0x77e27284e7002e 0x349c003812312f5) (w 0x11cc1df839b073a 0xa540bd80e101d2 0x77c57f826f1752 0x121c2a0853d09ce)) (q (w 0xeb404940e9802e 0x68c28b853f0f8e 0x10d403f87e28127 0x24c2a18423086e) (w 0x29ca03fccad01e2 0x269c63380af06ee 0xda41b58e1f0c16 0x146c46c86770fc6))) (q (q (w 0x24e65684870a7e 0x24c2a184350fc5 0x11c41f5409380fe 0x13bc4cc837706fa) (w 0x17da078c2b518de 0x23dc126808f03ba 0xf5c05380a9001e 0x5ec07883cf07b2)) (q (w 0x329a047c2a70fce 0x64c49b83770e6a 0xdac656809f12a2 0x5d40b9808e813f) (w 0x4cc2f1819f0342 0x19dc1b58369013e 0x146c46c83670cea 0x68c24385170a7e)))) (q (q (q (w 0x23e2fe8cad1376 0x24c04780cb0a85 0x1e7400b80e900fe 0x11ec41f869280ff) (w 0x265414688230d76 0x3462047c9bb056a 0x22f416c4093903e 0x1c8c448836d06c2)) (q (w 0x139426f80e71752 0x17b404fc6670126 0x29e0498667134e 0x14f405382330fc5) (w 0x6943c681a30a82 0x29e66087c716ea 0x156449082571319 0x39c0538cad11be))) (q (q (w 0x18cc0a584c1002e 0x11e2053c07f0a72 0x5441e3837f06fa 0xad42a084e715ca) (w 0x2dfa054c9411066 0x2a44dd847b1242 0x20cc4a088ad04ae 0x1fc0738017014e)) (q (w 0x139c57f82ac802f 0x5c3ec407f8a7a 0xda42f38b3a802f 0x14d455b40a79ab2) (w 0x176c2ee88ef07ae 0x18cc2dd80168153 0x10d419e87528197 0x32b43f180e98c7e))))) (q (q (q (q (w 0x48e273841b121a 0x32120bac6af1c81 0x2a43e9419f947e 0x77e29c84dd0f1a) (w 0x150c4b5851b1365 0x10d42c58cad0a92 0x10d424d81de8467 0x247401e899c83bf)) (q (w 0x25ac1198b5919ba 0x5140ef8cad0a86 0x10d424d858b090e 0x32e06587c7002e) (w 0x1f8c06581230fcd 0x185c5bb8ba88197 0xb4447c83b103b6 0x21943ef41df8396))) (q (q (w 0x32c29c86330d1a 0x29540ef4233802e 0x10d411981231022 0x15f20efc0cb002e) (w 0x15fc556876904b6 0x72c1be83b1167a 0x5c0ef880f12a2 0x2d7c1eb40cb8196)) (q (w 0x2adc0cd85350302 0x23dc1b283710142 0x60647781af028a 0x28c44a853514ad) (w 0x77e0d781450886 0x3344131802714a1 0x9e337818d0c4a 0x134186862f02b9)))) (q (q (q (w 0x4e41b881a10512 0xefc34e83c482bb 0x96e0c48b388467 0x33a131c65d119d) (w 0x32ec4484295824a 0xa9e0e081c314a2 0xb34528824f03d5 0xa9c16e834b06aa)) (q (w 0x93e0e1835483d7 0x7ac1ba8959118a 0x13745d4871903b6 0x7ae27284df09ce) (w 0x17c41cd86170b29 0x17540f542a79bae 0x17c0fd822a83d7 0x33c6d982d8855b))) (q (q (w 0xe8c1b981250572 0x328c1e2837f08da 0x1b0c36584df00da 0x29c414a412583b6) (w 0x146413b833106e6 0x90c15b82a305b2 0xa5638386c30482 0x1e3414a81eb0fcd)) (q (w 0x139429d81db024a 0x36b43ef84871752 0x76e273814b0bfa 0x17a2092c4370249) (w 0x207c15186bf04ee 0x98a0f5c2410486 0x23bc1eb80270116 0x6b42ea81df0302)))))) (q (q (q (q (q (w 0x69c2a384230fce 0x1f7c0ed81250f1a 0x13742738ba90dae 0x1f1c0a580cb090e) (w 0x9e00b82a71b5a 0xe5c1d1825b0945 0x94413982a2824b 0x1c144ce8277055a)) (q (w 0x8cc5ab8b59086e 0x145c28d8125107a 0xdb2092c9bb054e 0x2a140f583a30b36) (w 0x1c3438d8703133a 0x1b3c36686d30da2 0x151421b842d034e 0xa9c01381250a86))) (q (q (w 0x52c06585fd002e 0xb6a013c7c70272 0x1da2092c2d9049e 0xdf416885d11392) (w 0x1f7a0edc4df09ce 0x5c0ed81eb9146 0x9c06585fd090e 0x9c0f580ca8467)) (q (w 0x9e00b8233042e 0x1c645c089651d29 0xae45a9812505b2 0x24c5ae837f153e) (w 0x150429e891b1c0a 0x39c0378cdd1c66 0x49627384e50f3a 0x1274227834908ed)))) (q (q (q (w 0x2e020f5c517028a 0x1a7c01d86190f6e 0x237c04984770ab2 0x1e74073806f19ba) (w 0x32b410b81eb057e 0x1f1c01384c1024a 0x121c00b85390c66 0x2a82013c0cb0bfa)) (q (w 0x24fc696860d080a 0xd8467182230442 0xfe43c4888502f6 0x29c41f5403b886a) (w 0xda43538d6d132a 0xad40bd807f0c8e 0x139426f84e71cfe 0x2c145d4407f91e2))) (q (q (w 0x10d44a5826f0eea 0xda43f184e509ce 0x121c03f882308e6 0x17145bb8c668127) (w 0x23e448988230c2e 0x24c1be8b4b03b6 0x137c0138017090e 0x2694007409389ca)) (q (w 0x4cc3f68ad90142 0x6b43c6821f00e6 0xdcc0fb89f080e7 0x137c6338ba90386) (w 0x261c36840cb89ca 0x2db41e381a700be 0x11cc65180cb084a 0x1fc07380e11046))))) (q (q (q (q (w 0x24c2fe8e7f03b6 0x17e0138017090e 0x11ec0ca83770075 0xee21a8543042e) (w 0x19dc687844b12d5 0x26ec01d80e71046 0x150c28d8cad042e 0x23cc074403b886a)) (q (w 0xee656803b121a 0x5ec34f81f719c5 0x3c41e7407f8f12 0x150c28d86770cea) (w 0xec3f14093995a 0x86449e403b890e 0xfd415f84210c86 0x28c46940cb9412))) (q (q (w 0xf5c070c78d16c6 0x6b4039851309fe 0xddc04940738f3a 0x1f9a049cca3086e) (w 0x208c1b3809300e6 0x18cc03f80db01ce 0x32b44dd82ef090e 0x26ec73f80cb11e2)) (q (w 0xec2fe88f1042e 0x9e013801700be 0xee2f782991a59 0x17e16c8b8b05b5) (w 0xb14395838916ed 0x374c53187730392 0xadc709834d04fe 0x1384274863f0482)))) (q (q (q (w 0x9e01387d880e7 0x1fe29084290a8d 0xe3201bc1af006d 0x24e4cb82b103be) (w 0x32e1d48b430e61 0x3a074c3011211 0x2d3a078c12f15b2 0x49609c84af0632)) (q (w 0x4be25383951345 0x21c2088de9001d 0x29d453489a1017a 0x6bc0ce81a102e6) (w 0xfb205ec0a1054a 0x5cc53a800f0056 0x6bc3f6818b16d2 0x2241558365048e))) (q (q (w 0x14cc3848ab68057 0x61a044c1af08ca 0x12bc42781ad0266 0x313c31b8d948317) (w 0xe40a284a1136a 0x76e29784ab0abe 0x2884028821518ed 0x127425086270c5e)) (q (w 0xe429781450ab6 0x2eb20f5c6830956 0x3d4007855111c6 0xce45ad8be51896) (w 0x85e42784af08be 0x14343428183111d 0x17841eb42199566 0x1a1429781b11582))))))) (q (q (q (q (q (q (w 0x13dc50683d68443 0x28aa111c685101a 0x3e2097c7d9025e 0x16bc2da812f08d6) (w 0xe5c49685b48467 0x288c1ba8bdf0f3a 0x13745f2854d001e 0x694362424788be)) (q (w 0x1f7c69b895f049f 0x1f1c15a8cb716c6 0x91c02287dd0f3a 0x2f942a680db001e) (w 0x137422f8a2316b6 0x139c3f342478fb2 0x8cc123825b8fba 0x91e2d780f88467))) (q (q (w 0x8cc25382638b6a 0x9be12d87d88467 0x1374119833904c5 0x2f041cb83be8467) (w 0x1f741ba8435183e 0x2f9451187e304c7 0x8cc25384dd08be 0x24741cd8d0e852b)) (q (w 0x15bc21a85e70c9e 0xb2e01c87e10b66 0x2f60d082870179 0x2e60268a210171) (w 0x139426f82cb0fc5 0x83418542878fba 0xc5c660830101d2 0xa9435b42cb85de)))) (q (q (q (w 0xe6c1d18e8a85a3 0x15c53a83c50182 0x28415a80b7198e 0xb2c58087c7054a) (w 0x6943c6802b0116 0x145c5b1897f0346 0x15e42df80e709ba 0x1f843ee84350ace)) (q (w 0x153a045c7e30072 0x1f8c26e82cb0056 0x25c403f878a8183 0xad466385670af2) (w 0x6bc05e407f81ce 0x1ec05b40bd8142 0x28405e8c1f010e 0xac0d78b01054a))) (q (q (w 0x3043e3807f124e 0x15e42df84dd0116 0xe43f087dd0ace 0x24543ef80f90fc6) (w 0xae3ec879d050e 0x1ee4248ca50401 0xae11982950055 0x18fc19c85171385)) (q (w 0x1f8c3f0826f00ff 0x22e01c84dd0fce 0x22a050c34f1529 0x2c9a015c2330056) (w 0xe22045c39b0746 0xac3f240b7803e 0x2dc07182da8057 0x14b42d440bd8712))))) (q (q (q (q (w 0x179c65340c18a52 0xa1e1bf8c568467 0xda437a8a7f0d55 0x34cc6b68a111546) (w 0x215418e4295856a 0x1f9425585390fce 0x293c3ef42a58056 0xce43ec87e30b66)) (q (w 0x1f94152852f09ba 0x7ac19142a58056 0x1f820f5c7e7171a 0x76a03fc03900fe) (w 0xa543e3815b0346 0x39c01c87e100de 0x1e7426e807f0fb2 0x1f9415287e303d6))) (q (q (w 0x3e203fc4dd0056 0x16d428385d717aa 0xf5c22285650b5e 0x1a1c25587f7068a) (w 0x1114297855a83b7 0x1fdc343834507ae 0xac3f284ab00fe 0x62c3f2402b89ba)) (q (w 0x15c5b5407f8056 0x36c23984af02ca 0x4cc26e8c370fb2 0xad46b6836b00be) (w 0x2c1c0d681250f8e 0x1ec3ef42958c9e 0x32464785af0f8e 0x1fc61b826f052a)))) (q (q (q (w 0x2c1c25784dd0fba 0x1f9a03dc02b0fca 0x2e343ef87d914a6 0x213c2d982170fc6) (w 0x1fe26e8b070b6a 0x14bc45b89b51649 0x4943e38d6d06ce 0x1ec29c807f10c2)) (q (w 0x1f9401c84af160e 0x1bd2015c4dd0056 0x24a03dc34d069e 0x2c54116407f91de) (w 0x85e28783d68193 0x195c22983770589 0xf1214ac47708f6 0x1a8c4a042a5807e))) (q (q (w 0xd3466e88ad0226 0xc32165c0e71292 0x134068862f0096 0x140c06082228097) (w 0x179c696404d894a 0x12e02581a0863b 0x22da07ac0f511c5 0xa7c18e433d872e)) (q (w 0x23dc0c2824c853f 0x7741f6418585a2 0xb440c288f70556 0x20ac4484087810e) (w 0xd342f5418591e6 0x39c2d9894283bb 0x1e74168c7d90557 0xd263f2802b094e)))))) (q (q (q (q (q (w 0x188430c805f1075 0x193c583846f08ee 0x129c3ec80e7086a 0x375c28d81dc86a7) (w 0x18fc70c8ae91292 0xd4c583846f0fce 0x10d425387d901ce 0x51402543538f3a)) (q (w 0x7d4139822c8097 0x2cfc1a987e283eb 0x1a7c30e8b2286a7 0xd4c1a4436588ee) (w 0x1e421a4c7e50056 0x98c23e43539b82 0x14e44c485110216 0x1f943ec810b88be))) (q (q (w 0xac3f282ab0692 0x37043ef42638fc6 0x98c2d987e30fce 0x98e3ce87e5160e) (w 0x375a155cad7001d 0x55c23b83650c32 0x1bc01c87d90fc2 0x1f8c08587d901ce)) (q (w 0xd9648f8bc08217 0x150c28b8c0d1829 0x4440ab80db136e 0xdfe21a806f06ca) (w 0xd9603784cf06c9 0x114c0c2839b1239 0x11dc31082db0386 0x2c1c23787e701ce)))) (q (q (q (w 0x42e21a810b0fb2 0x2e412483530f25 0x242a185170832 0x2d6c5a480250052) (w 0x36c0d181a50902 0x117c1bf83651432 0x1f8c01c84350216 0x1f9401582630f3a)) (q (w 0x29dc3ee40098692 0xac3ce82d10b66 0x1f7a014c7e50012 0x1f8c3f385b315d6) (w 0xa601487e50056 0x16940078843136d 0x30205cc38b181a 0x2e2085c52d0a02))) (q (q (w 0xa42db87e50692 0x7aa05cc7e50072 0x1f743f2864f1cae 0x1f620c2c0090052) (w 0x11da0f5c7c70596 0x39c0a28873089e 0x6143f381eb0fb2 0xa4004802b0fba)) (q (w 0x263ce80b90fca 0x16e2014c7e50316 0x1e3409981b3020a 0x2e66b6829f06ce) (w 0x10d425783190f8e 0x2fda082c0390fc2 0x2e209bc00f026e 0x125a05cc7e1086a))))) (q (q (q (q (w 0x41405c87c70272 0x1f7401c84af0fc2 0x14bc0da85b88173 0x1f846b683670266) (w 0x1f1c0dd8124820b 0x2e401c84af020a 0xac3f280090052 0x2a1c53240098fc6)) (q (w 0x10ea014c51b16ae 0x2fe2015c78d1496 0x26dc51a8c1f196e 0xe2c65a40b9894e) (w 0x1ab451a40b98172 0xce465a837b0146 0x22082cb630fe6 0x1122092c7e50b6a))) (q (q (w 0x1e345d3810507e2 0xe40d181a51982 0x416253845f0a72 0x10dc47481df0f19) (w 0x4147198a1901b6 0x1f7c55287c7025e 0xe43f080090bfa 0x117c235879d024a)) (q (w 0x1f942d787e5094e 0x49400482470012 0x140c0ed41058fca 0x36c2828b5a825f) (w 0x18c41a1859c830b 0x26b469b8c110566 0x4bc0c28505141a 0x3e453c845f0646)))) (q (q (q (w 0x16bc343856d0fbe 0x4143d787dd068a 0x243f28039090e 0xabc1c74105824a) (w 0x2d8a092c5330112 0x12bc22f8bf91812 0x16bc3ef412f8266 0xe43f0818b1b5a)) (q (w 0x24082812f0fb2 0x179c51740098fca 0x14944e14105873e 0x6161e981aa825f) (w 0x38c3c4819706d9 0x1c7c1608827179a 0xb044b9418b8e1e 0x38ca0edc523104e))) (q (q (w 0x7ae21683cf079a 0x58a123c8db10dd 0x13742a1424991c6 0xd84720426388fe) (w 0x6b44cb8248853f 0x4c608083150262 0x6d404880f51631 0x622048c4b3062a)) (q (w 0x62622884751bc2 0xb446584b910b9 0x40453684b30376 0x1f846e18868805b) (w 0x1f72124c7e50072 0xb4601c82cb82be 0xc6600487e50fb6 0x6b4094c129030d)))))))) (q (q (q (q (q (q (q (w 0x4040d68a4c8647 0x10540c184468673 0xd6425886830b66 0xcfc14883f68307) (w 0x16dc25886830a16 0x1f9c01c83590306 0x1f6c57783190fb2 0x1e220c1c7e50012)) (q (w 0x146c2908a7d03ba 0x18fc699843514ca 0x1ca42d641dd9c32 0x146c5ac808b15d2) (w 0x77470c843514ca 0xa4600487da83bb 0x1dba1a1cb070fc9 0x18fc28d83470116))) (q (q (w 0xd161d1843508de 0x151c4bb805b1525 0x2412487da8693 0x145c0d882788493) (w 0xe7c25885051082 0xc6400487db160e 0x2c1a13cc7e50492 0x2e4409643539486)) (q (w 0x1f6c1a987c70f3a 0x1f94004824904f2 0x9263ec87e30632 0x1f9458387250f8d) (w 0x41213cc2490522 0xa445838279062e 0x213213cc7e50306 0x12dc0c3832301fa)))) (q (q (q (w 0xc6442881b10f3a 0x365a13cc2790fca 0x45431f8841025e 0x39c7288c87087a) (w 0x60c3f28291160e 0x2c1a097c2790492 0x4145834249971e 0x4bc3ed82491722)) (q (w 0x9e40c187e50012 0x1f942da81058fc6 0x14143ff855e825f 0x3a0c1c4b10362) (w 0x22c43e340118022 0x926148812f0686 0xd341a789731b49 0x1c440e427985b2))) (q (q (w 0x60e343818280e3 0xc5e08285af0fc9 0x14742a38de103d5 0x179442d41eb8a3e) (w 0x6943c682a9140a 0x7bc0fd812103d6 0xc5c3ef8a3d0a22 0x1f9412481050d02)) (q (w 0xd0c148812f073e 0x7ae31088d68243 0xd240a685f304f1 0x7ac28f8c9d0be2) (w 0x147c1cf82ef092a 0x4bc12481210fce 0x1f72090c3430522 0x1f9408281210306))))) (q (q (q (q (w 0x114472880708243 0x39c21e8c87022a 0xa4409783430fb2 0x40419140718242) (w 0x21443f2879d096a 0x2c1a090c7d900e2 0x1f6c28f87e51c86 0x1c43ce41eb8012)) (q (w 0x7ac19c87c68493 0x1f6412487e5096a 0x60c08241218242 0x1f6409087e50fba) (w 0x60e17987da8243 0xe7c090800912d9 0x243ed87e5160e 0x926292881c83d7))) (q (q (w 0x2bbc1248e2f0311 0x2c1c355811d0292 0x11440ec83d10fca 0x4bc00487db0242) (w 0x1e7413587c68013 0x7ac3ee86870012 0x2608287e500e2 0x1f7c038c5a70fc1)) (q (w 0x4861b58ab8820b 0x35434a82a505f9 0x2cec1b586f514fe 0x4be15a80a7086a) (w 0x374473801b0fc6 0x239c0e882b505b2 0x4163ce87dd020a 0x2cec44380a70241)))) (q (q (q (w 0xad416d82570fc6 0x10d41b0812e8243 0x4be3f180dd01c6 0xfc2e941218242) (w 0x48609087dc8293 0x1b9c121820919c5 0x44c388869306aa 0x62612b8ae50e8a)) (q (w 0x1ec0ecce2b16c1 0x62431f834d041e 0x22b416d8cc704ae 0x4840978189856a) (w 0x4be0ec86f48243 0x1ce2090c1210fb9 0x1be427484e11a86 0x18fc1a68aeb0b82))) (q (q (w 0x414090879c83b3 0x179c70f8b78820b 0x6c13d8435014e 0xad416c80dd11ce) (w 0x5bc53f86c68243 0xda419d851b108e 0x239c00d864715fe 0x7ae15a82d901ba)) (q (w 0xa7a090c1210fc5 0x9ec0ee8435014e 0x37bc5ac40a7856a 0x29c3f141dd94fe) (w 0x134a053c12108d6 0x240538121802e 0x2de412c8664814f 0x239c16c801b01ba)))))) (q (q (q (q (q (w 0x9ec0bd4209856a 0x90e2f38d59056a 0x19545ec8a330179 0x2a9c0d58e310b82) (w 0xa0c121863f1c32 0x1b5437a87290412 0x9ec2f38d590df2 0x9ec37a8587056a)) (q (w 0x179c6ac8999056a 0x9261298dae8487 0x9ec6ac82090486 0xad405388070bce) (w 0xa470c40a7820a 0x29e053879c8053 0x55c1e28b5d024d 0xae445e80d50a3e))) (q (q (w 0x41635e843505b2 0x694104c2a11ce9 0x37406a8def14e6 0x2a143e28739020a) (w 0x1bec34c89730dfa 0x1832082c6f50df2 0x2a7c2bb8c190542 0x1cc437f8435194e)) (q (w 0x154c3f3426b8d26 0x2cca148c00904f3 0x37416b801b04d6 0x342422e429f85b2) (w 0x75c36c85690c46 0xa846848b20854b 0x15dc2ba860d0c46 0xf1401e8c1906f2)))) (q (q (q (w 0xa9414f805d14e6 0xb5c16c801b01ba 0x41432382b71a32 0x148433c429f886a) (w 0x13a40c542a98bda 0x147c6e382911482 0x41432382a9053e 0x10cc1e7418b886a)) (q (w 0xb5c00d83731666 0x3a4214fc2d901ba 0xa7c02e8a730aee 0x148430d863f05ae) (w 0x199c4358c850a36 0x62e21a818b0bde 0xf3c0a988af1231 0xdb41d48a85078a))) (q (q (w 0x1a4c1b9871d0e62 0x144450d42f3886a 0x1f6c00b87e7062f 0xf40ac83198012) (w 0xa44179805d078a 0xb7430d80e3068e 0x17b472a8b5305ae 0x62c120823f1c3e)) (q (w 0x1cbc36c418b886a 0x19445781d70752 0x10d40ad89190f66 0x19400f8a72847f) (w 0x6941048ca680cb 0x1b7411f872f0e02 0x75c00286d90dc6 0x1f6c00b846b054a))))) (q (q (q (q (w 0x1942f685ef086a 0x1cda002c00905b6 0x18341d482a10e0e 0x1b143d985c315b6) (w 0x17b42f78435083e 0x29cc0668ab48413 0x2b4c653423f82ae 0x1cf438287330542)) (q (w 0x5440678cf70e72 0x9ac10481a5047e 0x1942f685ef086a 0x2d741e2420985b6) (w 0x824002423f80ba 0xcb41978331150a 0xd841488e410c8e 0x17bc21a823f0316))) (q (q (w 0x35845138ca6800b 0x1ec4b98733150a 0x17b4002863f069a 0x10d40c583610bde) (w 0x1b643978ca6800b 0x82655081d707c6 0x82421985771051 0x148430d82db00ca)) (q (w 0x3904333886b0a36 0x321421a83610522 0x21ac4b942098d5e 0x824135c63f10f6) (w 0x62c1b080050d5e 0x1c041504005886a 0xf9403580d50c1a 0x10d448c87b31bde)))) (q (q (q (w 0x10d41b082910632 0x62c00280dd01ce 0x2242104c5ed0bde 0x25cc06a8a851126) (w 0x82431f834d00f6 0x62c1b085ef0bda 0x1600280dd086a 0x2d5c39783e3194d)) (q (w 0x199c38887170a42 0xd841488e4106aa 0x3214357826b086a 0x10d40c58361000a) (w 0xf12002c0a70fc6 0xa7a0c5c3a300ba 0xadc4e18dd70a36 0x387c41881050c8e))) (q (q (w 0x41621a818b0bce 0x1abc72089731851 0x179c4188e1f020a 0x29c00287e3086a) (w 0x25fa002c79d0fba 0x29e037898303ba 0x25fa04ec1eb0139 0x2afa082c43516f6)) (q (w 0x37bc073851b0a42 0x1bc719897f1232 0x5142ab80d083bb 0x1cdc19a805e8413) (w 0x17b455f83a9150a 0x11ac50d819f047e 0x382446183e1004e 0x18cc10485170a6a))))))) (q (q (q (w 0x24741cb806f14e6 0x774177803b086a 0x6620cfc0090aa6 0x13844b98a010002) (w 0xec5398e09104e 0x1bc44984351272 0x648e8e630c7e 0x210c40f8517181d)) (q (w 0xc5c354878902f6 0x212c013845f0a22 0x1bc53983750fce 0x221c05384350076) (w 0x1ca405e41dd8012 0x2741a6807b0ed6 0x77431f8893158e 0x29cc15a8887014e))) (q (q (w 0x67a04ec03b00de 0x1f9c4258cc1089a 0x2743e386330652 0x1f6a053c0090fc2) (w 0x41d085170412 0x29c31f81231126 0x18cc3f0809d0f8e 0x24741cb806f14e6)) (w 0xc009000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,594278924311200112432562741273),(2,1080987066072211496),(3,220453289377796),(4,983093),(5,69823915677937673894011027),(6,136903627317395),(8,9798991877),(9,2951785325157102559250),(10,4575301483770797268997),(11,7933054781343073214504),(12,8120885333),(16,7969822190145161576581),(19,968390476238168117),(20,15054367190723140051041),(21,8855085735856715866153),(22,1013427026428895377),(23,8117540287061985271860),(25,27808430162463454560198676),(26,252569994295902161458660843524),(27,1085487366695616552),(28,2040039),(29,62128916914217),(32,563017027187785773),(33,65894131807253458274287751),(34,972895731307323527),(35,7010587004608040738951),(36,69823399006939383589814312),(37,69521425950588290358050857),(38,9335137994716412043477),(39,7969822193993922060423),(40,896320791733747847),(41,309521885637935053062493675574),(42,16980279383),(44,62127104729095),(45,15089828494601804316697),(47,4575076286196907098132),(49,238713322386694149),(50,508960086690045957),(56,15368765480),(57,309518863323381509590119522345),(58,79723788034088),(59,84121834545192),(60,37782141857665005685907481),(61,1783494176009527342),(62,84121834528808),(63,76473450389659853459169320),(64,30527369432344319551021076),(65,65289853261297492416692264),(66,68726725288027),(67,5132043908648479122925895566794792),(68,8486488680434570231953),(69,31133160611322576867893269),(70,8855477610603995136054),(71,27808467073957205939494936),(72,1013427026428895272),(73,72845824380588575295676456),(74,16979255381),(75,360325355799781397),(76,127008962437172),(79,18777313066954328964061752804573093913),(80,562979093499682836),(84,9335119980317231210641),(85,549710667369788644338594611334),(89,139102516093015),(90,53332153114649),(91,11953940565911115702309),(92,136904567349461),(94,802215371701812099755593318425),(95,1085487370991141009),(96,8449622218285445210325),(98,563000535184474158),(99,1751951388109856789),(100,277316099921608229407858753544),(101,252565762797351150817646911494),(104,999917328870719671),(105,68725785722932),(106,218254735982601),(107,30830818381368988665118745),(108,1139547059529613432),(112,64987400675171622221717520),(116,828762948428464278),(118,20770952211765379494974515999617990660),(119,37782953708079925550268453),(120,6789090952341408071825),(121,828762947018973236),(122,959350843269783592),(123,10000425012),(124,1026937273473998889),(125,117107988783156),(127,10268876852),(129,5030572426814613989120104733909033),(130,64987510945757363110674457),(131,117108257234996),(132,10000310324),(133,8449622218285310992597),(134,14295408692),(135,117107988668468),(143,391843407506776071),(144,954829647966019624),(146,72846267120461842346066065),(148,7969822190145161560104),(149,968374534258720808),(150,123709353820313),(151,16948833462204113462208488191410880516),(152,117110270533672),(154,1031427681109983284),(155,65289927305011402011459716),(163,1139511322648936488),(164,97926681115923514774315012),(174,569519521387196756616023376025),(175,131956831166551),(182,119989651124386389173518340),(186,558506831027486764),(188,47832447131655),(189,4575053769298483200020),(190,2292159900424426170606615120723977),(192,9335137987017414467729),(193,117654254428215),(194,87051809628700304034045985),(195,7969822190145161576488),(196,252570295641913349577896042516),(197,56630217744391),(199,37782510954677715259981856),(201,1819522973162725429),(202,52232909922324),(203,68723436593172),(204,30226466282644251840389124),(212,215419098289421144135301373970),(220,8117490733720175542417),(233,55528894136325),(236,309519165702428367590812663852),(237,4612095893826127183916),(239,1085485721589309585),(240,90718635196456),(241,125905154768936),(242,101166680678452),(243,125905692565556),(244,125905155432500),(245,3578938598716579684377),(246,1026915284114505769),(250,56628003282952),(254,18740600954530314533937159),(255,255041339906525182220868722709),(256,454896551404675113),(257,101708315557912),(258,69823768085951990318964789),(259,1035875746742345753),(261,27204041017110589860069415),(262,100617059360808),(263,67073900716079),(264,100616522227752),(265,896272954856759337),(266,968374537145409671),(267,8449590688689537269908),(268,1139543211977138389),(269,309501634506904309066553769988),(270,2535603291982183769008725134245959),(271,1116994424627699753),(272,9335137992517053268183),(273,76473450434700800018809047),(274,855785096552431751),(275,62129319985239),(280,558512880690389039),(281,98531623762699779104686148),(282,1842018978516606982),(283,828746453270036520),(284,12416589864),(285,12416262184),(286,490921499461754888),(287,43982142996487),(289,34155954865768262707544089),(290,220455974060076),(291,309518863507853457226652549166),(292,62129789444141),(293,27808430148951558582378502),(295,53327991832593),(298,562979093499682854),(301,138553498247253),(302,4612185974616713781292),(303,508963386433019926),(304,563005484463267876),(305,65289853518002667821711440),(307,2211010453760302005698900166639636),(308,67077793103919),(310,824254949345116212),(311,138553499222109),(313,6912614447),(314,1040455223410860057),(315,56628070391815),(316,5608368711288796930101),(317,56628540227631),(318,4612194980714175127593),(319,110016861775403971802210345),(321,14646962521644095184916),(322,247727118711201797),(323,46734613094405),(325,4612194986215491715130),(326,84023517582450822507331602),(327,8302007728900337221777),(330,2535603291679657148182740796276756),(331,8389238854),(333,88255274414892394825711620),(339,6913007695),(340,67077793390671),(341,972895730904744068),(342,56627600588807),(344,132503030603816),(351,4612190476567745118293),(352,8389378095),(353,12282388532),(354,33853944789827131569438764),(355,8449437548705657290792),(356,9335178527112722571438),(357,131956832206935),(358,990895282383364229),(359,5030572426814613989120105539313717),(360,136905305620567),(367,123709488275639),(368,103916265185332),(369,1002769214332031635590257934368),(370,846777896962129972),(371,846777896961998900),(372,828760198978109492),(373,846774597487591476),(374,846777896022474804),(376,648580471500079129),(384,12819292332),(385,1040432681274671254),(386,57430765657770606170251351),(391,101717106917416),(392,101717107744820),(393,14362312789),(394,101717107744808),(397,69521167687164059169529896),(398,62129319977008),(399,8523395679932774555780),(400,30830818381368988665061396),(402,4612231016112089391159),(403,1116994424628510761),(404,1116994422614433833),(405,9335174023513430990996),(411,1139511871801598004),(414,123709487784007),(415,9335174023513430991036),(416,8191174119527472611470),(418,170159960895238071926927928165717078515737),(419,563017031214342189),(425,1121458435461144617),(429,972895730300821651),(430,4132530091355816509444),(431,1031422182813761588),(432,62127776178221),(433,1013427024415604872),(448,140754468642868),(449,79172421058601),(450,382851053470777349),(457,9335083923479846879284),(460,8117526740525082402895),(466,68726389661775),(467,495452589698260999),(471,8449568153646620778548),(472,55531511914532),(484,1031444175731146949),(486,1842001386330562566),(487,224306412503116),(489,1117018609252900881),(494,8191174121176740053134),(499,508963389318815791),(500,123627312153226566145671193),(501,302088200883787143912926838834),(503,8486475169637701173382),(505,164643277076354404632065895226710651935256398306590764),(506,68723168157741),(511,508967237408383021),(512,8389271631),(515,463926289104052231),(518,2535581003922877761965156278419502),(519,7584014415),(521,8117540287062052216884),(525,563003285439995957),(533,307042983687550624507871477797),(542,463918594938707993),(560,16980295892),(561,75263602223817844864352308),(564,68725852823612),(567,508963388110790697),(580,53332018831392),(581,2535581001202573302387110565978136),(583,1842018980529963033),(584,1463717709329129476),(585,20771479584135307931550253823977357336),(588,1013430322749120654),(591,116554742816823),(604,123709555384467),(605,20771155055677826996105126393778896920),(606,563012082607030340),(610,53882311630898),(611,68173345226776),(612,3542193743102302847003),(614,12913274847133786882126),(617,14363033721),(618,16644751572),(619,1783478783853420599),(620,20771256442958580881072569323023048741),(621,558498034934464556),(634,1013430326977044532),(636,1080930438606037009),(637,33539064520726),(638,4538331439929351585868),(644,8191178623127905370262),(650,2271877492634384626566694634569744),(661,120411020501140),(667,7674768860557446545543),(677,9335178524913900683425),(682,20605326101997283227819880855571382316),(688,968391030155190324),(692,213861857525859),(696,67077793480751),(697,563009333827764284),(701,563005485335617581),(704,29017724939481407440912404),(706,68010194893611054184792209),(716,72544293924448577694703738),(717,56629546967087),(719,8412152194057900466201),(723,15504023592),(725,16175128616),(728,16175112232),(729,16711983144),(730,16712081448),(731,131956832239657),(732,69521425955105634350530710),(733,136355549855785),(734,9335083922380335226932),(743,532377689077271942102002049032),(745,11953940565910712549380),(751,130299712036944),(757,37783101318059662709833774),(764,1153058408301273140),(765,7933059319581545537686),(769,4612118413475410706494),(770,743162665576996932),(772,76473745600600584188248116),(776,846777896961876020),(777,309513120224451282288920018948),(778,56630687965263),(788,1130506872912248884),(794,8523224524996871905320),(796,29138736037893),(797,309519165702423879936184533068),(800,4612140924325513830441),(801,309512818251381413798393987076),(804,534854476883373738474619723829),(806,828762943663120471),(808,141303419248764),(809,562979093499682824),(812,454917993894682649),(815,558479892791304238),(816,563000534513369133),(817,896316941429547060),(820,76473265944680483678494745),(822,16979533911),(824,76473708756679523212951740),(839,213856219611140),(840,463901000940683289),(841,216055242866692),(842,218254266122244),(843,2140029502323630850052),(844,213858904293420),(845,222652312633348),(847,414377900196921350),(848,56631627276335),(850,123709488275508),(851,67076719501344),(852,990910129817288852),(855,7382474811),(856,828762947891413044),(857,3252501),(858,508962287793840164),(860,3186967),(862,3252503),(864,1153060608666992819),(874,3318049),(875,3350817),(877,3219749),(878,3252517),(879,1824026575072124998),(880,53332421566486),(882,963886880704634934),(884,3252519),(885,463924093771784199),(886,139102583955577),(888,216057927548972),(889,6107619350),(890,217707194990636),(891,28412966872728175315566596),(892,222105241501740),(893,224854020571180),(899,3350833),(901,9335115471767988977758),(902,216060075294796),(905,139102583201876),(906,309519165112046997085994041390),(912,8117414157132810461236),(916,3252549),(917,3318085),(919,3187015),(921,3252551),(924,222657145061452),(925,14757823148216879308818),(926,217709342736460),(927,27204004159657834113449988),(928,218259904036963),(929,224307217989731),(930,1751930493294796804),(931,8388993063),(932,216060880781411),(933,222108194734179),(934,68726255132717),(936,53332153065480),(937,563012082338611285),(938,4575224928077240451148),(939,3318109),(942,3318111),(943,116005389713495),(945,3099363781346339233798),(946,3285359),(947,16948752297899146146178560586592354308),(951,18135842856281025699545094),(952,454910296910757896),(955,56630687752217),(958,15053106167432971141196),(959,689131016531509288),(963,1139528917520515124),(964,32989040254996),(972,1837518131426869265),(975,68726255534125),(976,454892702577008665),(977,3173159765939943784452),(979,255033179546553311831286497284),(980,633901773564526818120230674457),(981,51682885427219),(982,136901613223976),(984,68725987008559),(985,37480279454750158468251680),(986,68726255362056),(988,990910679573217332),(989,981903480318443653),(990,9445872499604612448308),(991,16624648652234798334525444),(992,12685000756),(993,8389255236),(1000,968374535333134468),(1014,1139531663681945745),(1022,132503634845841),(1024,9297717512285738139702),(1033,562979093835259945),(1034,1121500773102043188),(1036,8302034750498168823961),(1038,56631157776466),(1039,6308732987),(1040,1139528365683712054),(1041,3173222820734921252885),(1042,139104932995124),(1043,8389378110),(1045,68727060734029),(1046,116551789518869),(1048,62129319837743),(1049,382838957366747161),(1050,56631157776406),(1051,67102098400679854515298439),(1052,436871705521192977),(1055,37936842579973),(1057,14295408774),(1058,27203967239144243122667545),(1059,34088551882774),(1061,16980295801),(1065,563017029201076269),(1067,8302007711854148894856),(1068,101715093651496),(1070,7969682573058819375249),(1071,3542202753600629358668),(1072,10805780576),(1073,7969822186296669438048),(1075,1121528813467394201),(1077,67077793251375),(1078,101708449775640),(1079,8389509214),(1080,463926290647785513),(1082,1139533859148005463),(1083,990909028627521670),(1084,37783101092859337825787910),(1085,8389509182),(1086,508963385963290661),(1087,508963389050380329),(1088,2292159899516661791140634542882820),(1089,8117414167029421744180),(1090,30240126828564),(1092,999917878961578119),(1093,563012082338209833),(1094,76473782309394411600511012),(1096,3320765255823988736044),(1097,563017031214538760),(1099,990910679707459732),(1100,418881500093194260),(1101,4169419075903608242180),(1103,8302034751048126169248),(1104,62129319952446),(1105,16175112294),(1106,1121499673590530100),(1107,1139515171947372722),(1108,1153045214430617745),(1109,207992666979528472166138044437),(1110,30238247649287),(1112,463918594066292761),(1113,77380587354569826074599492),(1114,65287897906426778783727761),(1115,123709488152729),(1116,255044061059634071796221026329),(1119,84122639843460),(1120,1139511873076502580),(1121,16980353230),(1123,563017030140936269),(1124,1121496923536261172),(1125,100615582834820),(1126,117108257235078),(1128,8389492796),(1130,7969822190145161461893),(1131,53332153090118),(1133,33854018585810625662386222),(1134,2089338282685950365831891876200454),(1136,463924641380319239),(1137,84122438541352),(1138,508966138433806377),(1139,32989040255012),(1141,103912238432364),(1142,309511305987302251089151295506),(1143,16980336855),(1144,30240126918697),(1145,68725651234869),(1149,563012082606972948),(1150,968391031027605556),(1151,828762946817654836),(1152,10000318516),(1155,33853944789828779494457388),(1157,828760199582089268),(1158,8389492828),(1159,54431530385428),(1160,436895898266837017),(1162,15301517381),(1163,1031390842704961553),(1164,62128917282848),(1165,43985163067417),(1166,508960088904769561),(1169,55531511914578),(1170,46245139234421806358503465),(1172,136901614297140),(1173,55531041775623),(1174,38487470710809),(1175,37936372719621),(1176,33854018585804027250196524),(1177,68727664648261),(1178,1787976885586771972),(1180,563012081197359145),(1181,37782363340203724858834988),(1183,62128917102600),(1184,382836208453320729),(1186,1031425482019938356),(1187,65288783462737805420044340),(1190,1139529467276443700),(1191,14429610036),(1193,8302034751048126169233),(1194,8892267488468502978696),(1195,77380587498732847335899188),(1197,56826302378620841930293300),(1198,68916889244808477129572404),(1201,2535581002109120070639040177037353),(1203,959367887646474292),(1204,1121500773101920308),(1207,37782732347149391365619756),(1208,30238717452295),(1209,283758665985802284),(1210,33853944789819433645621292),(1212,16980090932),(1213,30240126844950),(1214,1139547611097374772),(1215,62128917299232),(1216,8302025742199402209332),(1217,22542136057878),(1218,1031425481684066356),(1221,9335065929424986906676),(1223,62126970511365),(1224,454892702174330905),(1225,13503566162689428013134),(1227,14295687315),(1228,60480052191239),(1229,127005875298344),(1231,136901614051380),(1235,34156213048129349400985616),(1236,33854018585813373099032620),(1237,999917878962200726),(1239,990910129816936500),(1240,26391030841369),(1241,3320765255822310834192),(1242,68010194893611054185111712),(1244,558508482442772561),(1246,495452589698629654),(1247,62127104794641),(1248,139104060399804),(1249,67077793439838),(1250,1121528813467639992),(1251,9335043396577402855492),(1252,55529901105197),(1255,4612149944720048955417),(1256,13503521121195059273806),(1257,125350030491668),(1258,2662693),(1259,508960090381033489),(1260,1139543212245655604),(1261,4095641104608263618604),(1262,309515234996215998633901981700),(1263,495452588557656105),(1264,508963387439767593),(1265,5030592245946530158944267355177092),(1266,62129320009766),(1267,6788964824610383765556),(1268,62129320009798),(1269,76473819184913245789143092),(1270,828752501658509364),(1271,9445746394417134698656),(1273,32989308706842),(1274,6936804489577739493428),(1275,563017031214735420),(1276,158880638222340),(1277,139102516609076),(1278,4575342035962545569839),(1279,247604632505741808273891450901),(1281,1013432526134952140),(1283,8523251547150365376687),(1284,8389361724),(1285,1837530776414593102),(1287,65288783404191010264350866),(1288,562980193548214313),(1289,75323056635921),(1291,56630687973398),(1294,139100570148916),(1295,959370087005102132),(1298,232759024621528839717696741380),(1300,950360687451996212),(1302,60480052568102),(1304,8449577176787116400692),(1305,34155954861285006192615444),(1308,68727664771117),(1309,463926292795170823),(1314,53330877554705),(1315,7969961814928219381907),(1316,14832607357),(1319,563012082606972981),(1324,10268876933),(1325,143617668984422439949571260420),(1326,1013427026496004244),(1328,62129655119889),(1329,454896551270432809),(1330,563012082741149773),(1331,4612194980714644938793),(1333,999917328870793351),(1334,123709353918617),(1335,8389255176),(1336,3136320334185749331972),(1337,62128917086216),(1338,80274080735272),(1341,31131979875570177766735876),(1342,2535603291982183741980529763196974),(1343,1787959290313760772),(1344,71939609680689989180268552),(1345,508963389520142377),(1346,6510305342),(1348,1139540462862303411),(1349,8523368657784918974599),(1350,1130522268155822230),(1351,22542538678277),(1352,26391030702085),(1355,31133566480224592909615108),(1356,19042611039491840274481158),(1357,53198897996225465208152199),(1358,1002760449472315026431040233493),(1359,3173083187703512612868),(1360,37480722248671019093557292),(1361,238718270792998917),(1363,68727060938860),(1364,29319956349332572229263364),(1365,34088551653395),(1366,53332421550148),(1367,53332421550112),(1368,309515537153829871254816047108),(1369,1139534415213011092),(1374,463901001746030617),(1375,4575211414528975290444),(1377,1318928),(1378,1824004580007124998),(1380,37782510954695309593600053),(1381,26391030824985),(1382,37782990552020230328475692),(1383,16118796218247631296296920847959080966),(1384,68177841807444),(1386,30830781591473526803578884),(1387,118761685901447),(1390,508960090381574231),(1393,807167736395659412763515887655),(1395,67625804152854),(1397,68727060865116),(1398,68727060865084),(1399,8322211925),(1400,274751466596843564),(1401,8187682863),(1402,963154829515184409838279139332),(1404,15302434957),(1406,549493036447866899),(1407,6308716599),(1408,1139540462862188716),(1409,59380406648917),(1411,2039910),(1412,33851952311759398404145168),(1413,309510702520629220342969499668),(1414,68723033874452),(1415,1139533865389334624),(1416,15052993570293917220868),(1417,37783027504065619404734508),(1418,4132331908230449299472),(1419,486444287844851717),(1421,56631627382820),(1422,67076719501374),(1423,7382483003),(1425,56631425687559),(1428,382828510462550021),(1429,59380540940324),(1430,68726255427661),(1431,2662705),(1432,3800475183379724541977),(1434,463924644199129120),(1435,59380540940356),(1438,55531578957860),(1440,11732678730510846312494),(1441,1769943792292634630),(1442,1787967539536666642),(1443,14228070487),(1445,454893802491289620),(1446,20604737808119118684810542225729667078),(1448,1013428127953371161),(1449,29139474259987),(1450,121502545199136),(1451,222657614962764),(1452,217709812637772),(1457,14967038156),(1458,68725986926624),(1459,32946733884755247819505708),(1462,53331616104480),(1463,1787985682753593353),(1464,68726255534157),(1465,307042983466207710022134759492),(1466,120411020517526),(1467,67076719501380),(1468,2089231806845254059076751080964100),(1470,936845489315389576),(1473,454914145603756037),(1474,309518863434048459936100737077),(1475,1153058408234418329),(1476,549710364953654599419194318873),(1481,11953940565911451246596),(1482,968391031631585332),(1493,62129319985231),(1495,8449622214436684669076),(1497,7969961814928219381908),(1500,6789226046583313539159),(1503,12282159236),(1504,972895731307823254),(1506,1139547610023395412),(1507,62128715882575),(1510,28413077566733106960080900),(1512,1013430327178879126),(1513,55531914567716),(1516,62126970576913),(1519,7969961830873688367239),(1520,391858252256043033),(1527,14966300734),(1528,9194487876),(1529,29140346839060),(1531,972895731106570390),(1537,549493036112338997),(1543,1040453574143393927),(1548,53327991848977),(1551,14429642884),(1553,1153060607593439420),(1554,1130525566757953671),(1555,1013428677710069908),(1556,68727060881470),(1557,1040453574210543748),(1562,999919528296767623),(1567,136354878750761),(1576,62129320009773),(1581,2535568624522595602140947095846982),(1582,391843406902665236),(1583,8523368657785120546951),(1584,508929300431577105),(1587,3320765255824324354092),(1588,46733941866501),(1589,563017031214538822),(1593,283760315320401964),(1596,2535603286540910613948541442342918),(1597,972861642084778119),(1598,563017029805056045),(1599,8302034750497363517593),(1601,309517956776577237111638843447),(1602,62129789829217),(1604,4612194981816908029993),(1612,27204004159657838140555282),(1613,563012082741289047),(1614,68726859505751),(1617,53330877685777),(1619,12027736550504988786756),(1620,53332488675408),(1622,6510313551),(1624,968375087236694163),(1627,1031446924644491461),(1630,27203708975708465048772612),(1631,1040455223410622617),(1632,14429642806),(1633,633901773527669423098173849748),(1635,454892702778163205),(1636,463893304023654407),(1637,423386199433338905),(1638,1297059234885861385),(1641,1126026365982359730),(1642,15504023664),(1643,463924093772029977),(1647,56630687506451),(1651,60480052543575),(1662,563017029335531597),(1665,1040432131183337622),(1666,1139548160517742780),(1670,1139534415213011140),(1674,60477300727830),(1675,3505273228957730586668),(1677,123709689569425),(1682,9187559531922454118424),(1683,30829305680793252013326340),(1690,999917878961954963),(1693,67103352950413652806238343),(1694,999917329071923353),(1695,3542193746401240399948),(1697,67077793480783),(1699,5839142991),(1708,7382458423),(1711,391847256133115929),(1712,68725987008574),(1713,454892702644117512),(1722,463901001410486280),(1724,463926292795285545),(1734,441397847553171511),(1735,9445746397715535364256),(1737,1139547610023633080),(1744,10773132750418941878293),(1745,55531914371117),(1752,68726725238869),(1760,563012082741321825),(1761,62129320009815),(1762,60480052510807),(1766,2089231806845364757556692634509333),(1769,68723436593188),(1770,14647174208971610841094),(1771,67077122302031),(1775,68726255476821),(1776,6912958551),(1779,382819713698390024),(1781,454917444138770437),(1783,53331481591816),(1784,454917444944371744),(1786,382843355748802585),(1787,222657547345936),(1788,3542180229004751282192),(1789,562996686625349657),(1790,563017030879060045),(1792,62127776325680),(1794,43985028849689),(1796,62128917299292),(1797,283753167957860360),(1800,68726725271643),(1801,68726724976693),(1804,68727060881502),(1805,309519165997544756920166375479),(1807,62129789599789),(1808,1783487578738401321),(1814,309519165997571786765207502926),(1815,1783494178157273166),(1816,563017031214809165),(1817,22542136057876),(1818,15089684372816524361732),(1820,62125561405457),(1824,558479892791279660),(1825,463922444504588329),(1827,56630687752199),(1828,56631426015279),(1832,391835709247488007),(1834,62127776047141),(1835,16980353120),(1837,423386197420032007),(1838,123616465476733266517180420),(1840,68725315878991),(1841,8389255239),(1842,727939572700690847966047551493),(1846,56631157776469),(1854,1819484489450373164),(1855,382836208453361669),(1860,441397847553171506),(1865,37480242588286357860892692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696166 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151c278842513a1 0x1d643c18b590a8a 0x37bc07383cd14fe 0x1bc719898312e2) (w 0x32a04ec2b51546 0x43f1403d807a 0x27c3228abe8003 0xe6c21a89c31c12)) (q (w 0x32141f18abd123a 0x27e0378a730bce 0x2a8415b86af14c5 0xf8c04f851b1122) (w 0x29cc2f38c851c3e 0xe6c037843508de 0xcb41a2409f923a 0x30a470c8a6512e6))) (q (q (w 0x24e4237891d157a 0x14000809f086a 0xff401e40018fc6 0x1aa41ba892d1c0a) (w 0x36c07387eb0a22 0x21d40378e3302b2 0x2502002c009161e 0xad473f883315ea)) (q (w 0x600087dc813f 0x1cac34d81490455 0x23cc32d86f905aa 0xa647058268814f) (w 0x1bc436781aa8197 0x39c0a4c1970247 0x1bc31f80cb068e 0x34fc200891a833f)))) (q (q (q (w 0x37405384c30116 0x1bc0318e3301ce 0x14d453541dd8c7e 0x6000879c8413) (w 0x329c6e985c1016d 0x1ca439986f914fa 0x2d5c28d851f09ce 0x2d944bf854916b2)) (q (w 0x18e205bc63f086a 0x6aa001c003024e 0x31ac633412793f2 0x2b9c5d58457068e) (w 0x46c6af8b3117c2 0x138456e4269873e 0x37402e8ad484d7 0xa4631c815502b2))) (q (q (w 0xeec148803d02b5 0x2d44000403d884e 0xd40c488328523 0x1f8201ac7d901ce) (w 0x5401a408d811a 0xa44000808d0fb2 0x346c29b83d6802b 0x5600a87da806b)) (q (w 0x27c07c86cd0309 0x39c71985390c66 0x2d4404680090fb2 0x5600a87db0002) (w 0x24b408883971781 0x343406d837502ae 0x27e03784a51566 0xa141078879025d))))) (q (q (q (q (w 0x3e631f834712e2 0x1b5441f898f0355 0x65c45686f9025e 0x4be31f820f07ea) (w 0x64c01f80591bed 0x5344bd82fb1a4e 0x83c09780e301ba 0x1f6a02cc2b50c7e)) (q (w 0x3e4046412f96a2 0x190a07cc0150002 0x21ac11f8e631276 0xd1c21c89bf050e) (w 0x61607381970c7e 0x14e407c80590119 0x3e63ed80150002 0x1f642528505112d))) (q (q (w 0x62671980db01ce 0x2a620c9c19714b5 0x25ec17d821b03ee 0x2a8c0c980dd029a) (w 0x6140cf421b856a 0x86c0468000830b 0x1bc31f80cb068e 0x8ac16984c4833f)) (q (w 0x1d5c2e9803f09da 0x1be439487410d2a 0x29c06e806f0dea 0x3740378893068e) (w 0x40cf8188807f 0x38120c4c0f9002a 0x16241ba892d007a 0x374c70981c10b7e)))) (q (q (q (w 0x2ac43fc803f0ad6 0x38cc0ac80e701ba 0xf63fd806f00c6 0x21ba091c3470245) (w 0x398c2ff803118f2 0xe444968e05001e 0x1fe42b5858906ea 0x374c7098a670382)) (q (w 0x1664091834d056e 0x265c0a480db01ba 0x13e40c287e90346 0x32c01e821b0f96) (w 0x1fec037863f068e 0x6143f485050012 0x62431f80cb007a 0x429c80f900de))) (q (q (w 0x13f44504015802a 0x8c44fe8427085e 0x21f416e40319062 0x3044a9403d97e6) (w 0x2acc40887950a0a 0x108c21c803d01b6 0x179c70f8c510492 0x25cc33d40c1894a)) (q (w 0x5d416c861b056e 0x14e401885e70486 0x2acc40040318012 0x39c29c82430fb2) (w 0xf2018c03101b6 0xc412480c1105a 0x5400087db0bce 0xf6124803c8063)))))) (q (q (q (q (q (w 0x25cc41883bb0b35 0x30a40cb815b0486 0xf12060c63f068e 0x217c045840102fa) (w 0x170431f8e311c32 0x37407385e7154e 0xeec54f815881f3 0x25cc418859b0746)) (q (w 0x90c07c8469069a 0x30a406080e301ba 0x30631f83471c32 0x1b6c35c800303ad) (w 0x6ac16d86cf0d9a 0x166c21c861f0746 0x90c4b988311c92 0x170431f83471852))) (q (q (w 0x65c06085e7154e 0x10e41d181268007 0xd344b988310b36 0x38c06e80f908d2) (w 0xd1c06082430006 0xc46148e190c7e 0xe00a80010a72 0x1f6201ec5e70079)) (q (w 0x25ca060c7db1566 0x130c0534123832e 0x48c07180dd01f2 0x32c71881dd030a) (w 0x2af431f85e7068e 0x32240378c291c32 0x429c80030062 0x126401a4003802a)))) (q (q (q (w 0x9e400140158136 0x399434a40318012 0x1abc4b940358dd2 0x185c16c89fd0cf6) (w 0x179c113803d0c3e 0x429c80310eee 0x234201ec0090006 0x103c00c8a091c5a)) (q (w 0x17ac10e40f98012 0x1ac4df886b1126 0x52091c63f0872 0x29d445488770282) (w 0x1e343448505132e 0xd2c09187c71586 0x103c58681db01f2 0x193c00c85390c66))) (q (q (w 0x1f641908009032e 0x26c200ac0090032 0x1bd471081ab1c72 0x55c08a80350da2) (w 0x38cc0508c5d1ca2 0x65c29c801500de 0x2c342cd8972802b 0x9a41cf81971852)) (q (w 0xc000803d002a 0xf340a78b10802b 0x179c6e183a7137a 0xc00c8031073e) (w 0xc600a80e30012 0xf0a01ac05901ad 0xf60cc873d126a 0x1bcc0ed811910f1))))) (q (q (q (q (w 0xf202cc63f068e 0x35e00480191126 0x1cf437a85c70ae1 0xd1c02e80d510f2) (w 0x18ec06b40f98c7e 0xd402c80f91126 0x24207863f0032 0xadc3a584c4806b)) (q (w 0x29c06b803f153a 0x103c06e80e30032 0x1bc44980cb068e 0x29f201fc0090c7e) (w 0x1704558889b1c22 0x1bc0658893007e 0x18fc06e80e3006a 0xc40008539081e))) (q (q (w 0x35a000c003002a 0x370c6f0829702fa 0xe7c00c863f081e 0x12442e940358012) (w 0xc401a8000807f 0xc00a80e301ba 0xe0a7803e8003 0x86a000c0010fc5)) (q (w 0x26a443d401591e2 0x9fa018c973104e 0x1e41e688f30eea 0x31e201acc5d02f2) (w 0x8b416a82d303e6 0xb0457985251596 0xfe31f80dd00de 0x9fc1f28a9d0ee5)))) (q (q (q (w 0x1bc05380311c26 0x18fc06e80e3006a 0x345c1ae4059807e 0x72c55887b51ba6) (w 0x1bc01f865300b2 0x21ea01fc0dd01c6 0x2c344ed88910b36 0xe7c1d28de1052e)) (q (w 0x19844b74059832e 0x34fc01e862111e6 0xf3c0718b6f1cba 0x378414b80590e7a) (w 0xf666f839f074a 0x1362000c0010f39 0x284444281970916 0x1bcc1f5407991e2))) (q (q (w 0x7244408459023a 0xad446888e70b8e 0xb5424940a78c7e 0x35c53380a681af) (w 0x173a03cc40f00f2 0x117c053c1a5086e 0x35e03587dd0fb6 0x407cc5ab0fc1)) (q (w 0x11ec32c88b2822b 0x4663ec89150fbe 0x48e28588ef0441 0xf0a03fc07f0f19) (w 0x462093c1590f46 0x24540738df50696 0x13ec32f41198fb2 0x2d2c1008d63029a))))))) (q (q (q (q (q (q (w 0x1bc2fe809d0fbe 0x1a5a04ec7c711e2 0x38c0a684fb04a6 0x8046b181f716a6) (w 0x26440e58b4b0f42 0x27400288030f9a 0x1608a806f0002 0x264403780630ecd)) (q (w 0x2a22031c1cb16a6 0xc0c18481810bb2 0xca4660878d0a22 0x26440f78063034a) (w 0x42d186330fbe 0x2401382ef0012 0x42d180050fba 0x163ed87e1022a))) (q (q (w 0x1a1404f85a30231 0x43f080050fb6 0x2413c87e7022a 0x17d428d8acc800b) (w 0x18fc5b286a71326 0x1dec5a1828280c7 0xfd403189710ef2 0x3ba031c63f041e)) (q (w 0x1734468409d9932 0x54031409f869e 0xc200ac06f0ca6 0x194c0e587a11ba6) (w 0x543e3406380de 0x45400280010bfa 0x1d1c11640158fba 0x1ca077c63f15e6)))) (q (q (q (w 0x194c01888f30836 0x200a08cc06f01de 0x46440280630b46 0x1417781198bfa) (w 0x5608a80150002 0x2a8c3ec80e70325 0x37ec0184149856a 0x17f45a881490f92)) (q (w 0x43ed80ef0ca6 0x4540378015000a 0x15a40638622802b 0x65c479827f0eda) (w 0x18fc0318031056e 0x17f403780ef0ca6 0xbbc08a80050002 0x65c0184015802a))) (q (q (w 0xd408c4031961a 0xfc01840638bfa 0xd403780ef0032 0x45403185390012) (w 0x42fe8015000a 0x5603580a6800b 0xc60bd828309ad 0xf3c5ac84c50a89)) (q (w 0xc406e83cd0d2a 0x9ec1428b351be2 0xc615a856711c2 0x2aac542873f1b19) (w 0x5ec02f82d903a6 0x368c4734035856a 0x211c1b48b7903a2 0xd407180dd029a))))) (q (q (q (q (w 0x9ec2b3803111c2 0x16c43ef4031856a 0x5c2358031006b 0x1f6c00480050002) (w 0x5403f40318fba 0x1f9c3e3801708be 0xc400480010fb6 0x395c3d440318fba)) (q (w 0x8643ec403f8a72 0x1f6c32887e7007e 0xc600280010062 0x373201fc34d03d5) (w 0x116c4b7405f856a 0x27742b38b710c46 0x18fc02f86390f4e 0x18e15a827b07ea))) (q (q (w 0x10b42a089751219 0x54441f8cc7078e 0x17c141806314fe 0xfd415a827b0dea) (w 0x1634262403f807e 0x25d4708890d10de 0xf1c1cd84310e72 0x6ac41f8cc70786)) (q (w 0x1b541418a7f02a2 0x65c37c86f500c6 0x18e1fa82b504f6 0x27cc1f285f10991) (w 0xd3470988f31ab2 0x17e03180e700be 0x1a6c41383a30dbd 0x25a031c6f912e6)))) (q (q (q (w 0x1ae2168b651266 0x21bc2cd851b0115 0x18fc03585f310f6 0x138404e8b8480ff) (w 0xadc6e98e1311e6 0x1cf40cc8b44812f 0x27c63e84e10116 0x37407180e71bae)) (q (w 0x25c031863f00d6 0x38c0738dd700fe 0x18e31f806b01ba 0x9ec1fa803f00bd) (w 0x224049403f856a 0x5c127878d0562 0xfc3e387db0b16 0xd202fc0090bfa))) (q (q (w 0x1f6c16f87d9139e 0x1f742fe803f0f8e 0xb7c3ee403580be 0xd407380630fb2) (w 0x17f43ed803f0f8e 0xc601880050002 0x3541d184070ba5 0xd637a872b0d36)) (q (w 0x1a6c01fc3a30ba5 0xd437c405f8e56 0x1ae43a880a806b 0x2b4203fc0b30fcd) (w 0x166004801900b2 0x371441a85f1159d 0x378466f851f0dd6 0xf456880088113)))))) (q (q (q (q (q (w 0x2400c80590112 0x22641087d680b3 0xc2045c7130fcd 0x3902018c00500b2) (w 0xb7415b827317e6 0x1660e48aa31596 0x5d4720858d1d11 0x2d4c06682d90386)) (q (w 0x55c02c8a9f0572 0xe8c03781f5157a 0x8b42c9887a80b3 0x65c0508b1512e6) (w 0x1bc0fa8abd00b2 0x207c16c4093849e 0x9dc5918b150c3e 0x25c26d876e812f))) (q (q (w 0x70c5f98aca812f 0x65c4b98826813b 0x24c48d853f012e 0x2740ab8e33049e) (w 0x24e03781f5157a 0x1dbc16c861f1645 0x6ac058822c812f 0x1cb431186d70b1e)) (q (w 0x160442f8b930996 0xadc199881f1546 0x38cc0ba8e410be2 0x7d404b80930102) (w 0x1bc0ab809d157a 0x164496891b07b6 0xf2c4ba8e1080b3 0x19ec3ae85f10a4e)))) (q (q (q (w 0x18fc37c89730cfa 0x24c04b8059069a 0x55c55e81f50102 0x12a02cc09d00de) (w 0x17f402c40818a5e 0x16601880050002 0x101c05e8b2f0545 0x2a7c093843704ee)) (q (w 0xd46f782b70f66 0x2af403781f51306 0x29ec0644035854e 0x25e39d86228127) (w 0x8b42c985910cf2 0x2d0c00386ff0546 0x191c15b80e70746 0x38c06e81f50126))) (q (q (w 0xa8c13b400780de 0x1c9c396868f0e0e 0x14fc40f8a630ba6 0x24c15b80071236) (w 0x39c0318035034a 0x1bc0fa80dd01c6 0x264402f4007957a 0x39c0378a7b0df2)) (q (w 0x1f7201ac0dd01c6 0x39c06d88010182 0x1e55e85fd000e 0x1dcc347872b007d) (w 0x23cc531827f0eda 0xd415b8007069a 0x37407180e70bfa 0x2d02003c06f03ea))))) (q (q (q (q (w 0x1c7430d85d30b26 0xf345a182d70e5a 0x33241158b2b04a6 0x9040e1823d1596) (w 0x2af407180e7000e 0x402c806f03ea 0x1f62003c031000a 0x1ac0d186511b1e)) (q (w 0x147c1e7803d00b6 0x145c21180191bc2 0x185421e83db1172 0x1c004839f1236) (w 0x600080050062 0x163c482571109 0xbea000c0010f39 0xad41b48dd31156))) (q (q (w 0xc62b3857a800f 0xa5c1d2825d1599 0x207201acde1073e 0x18643098ce70812) (w 0x198402081cf0c2e 0x391c00288e7023a 0x235a002c34f056a 0x10201ec63f10a6)) (q (w 0xe7c15a800515ce 0xfe03988f2800b 0x1bc43a886cf1999 0x327401f818f1262) (w 0x2400c87b10a3e 0x1ec401f86f88083 0x224201fc0090032 0x14545c2806d03ea)))) (q (q (q (w 0x374c4b74059852e 0x1ce401f80590396 0x646f083a5052e 0x145201fc39f0012) (w 0xc4329803d00da 0x37841d28297007e 0xc61cf80090032 0x1df201fca6b001d)) (q (w 0x172c59b405989d2 0x1154067405b9266 0x299c13e81d880bf 0x3982031c63f068e) (w 0xd1a035c525178e 0x2aa039c8130c36 0x812049c173027a 0xc5465f409d8376))) (q (q (w 0x1f6c000809d0002 0x235204ec7dd0fc2 0xc540c388cb00fa 0x16ac3f1407d8002) (w 0x1f1c0488000813f 0x83c1f940918fba 0x18fc2828a6d0202 0x1f7c3f383f50c92)) (q (w 0x40da82b50966 0x2743ee80090166 0x643ec809f0122 0x2048c009013a) (w 0x2be40c6409f8202 0x2462d380908143 0x40b380f502d5 0x24604887e0814f)))))))) (q (q (q (q (q (q (q (w 0xc5409c804902d1 0x1262548c5f119a 0x2892055c4a91355 0xb5c00d80010296) (w 0x16200dc2b505b2 0x18465483c11cc6 0x52c0c781a7086e 0x1be436a86fb0002)) (q (w 0x147c57f83f50f62 0x1ec0b68061907e 0x11ac3f387b10036 0x147c15a8e5b0166) (w 0x6e2c580090122 0x24428f86350f8d 0x52c00d886d0b16 0x284c3c6401b8002))) (q (q (w 0x2f041678165072e 0x2a2c46681ad0266 0x43ed84a908be 0x6c2c580910c66) (w 0x1f1a03dc00905de 0x6c03d87db0092 0x11843f3401b8002 0x2400d84d28093)) (q (w 0x6c2c58091002e 0x4c4000401b8012 0x1f1c1fa825c80f7 0x2f600d8c9d0fc2) (w 0x52c3e380050069 0x1f9c05e80910002 0x1f6c03d80090166 0x1ee33687e6800b)))) (q (q (q (w 0x134c00440918012 0x145c1314005800a 0x238c03b84370126 0x4cc16781650f1a) (w 0x24319809f035a 0x1422f80010952 0x12a404f8c2680ef 0x1dc3ee845f0002)) (q (w 0x4840044077800a 0x177c337409380ee 0xed421187e3184a 0xd2c4da855d0446) (w 0x208c047878909ba 0x6d429785b906ce 0x1f9c25688b70266 0x52c3ec87c70fba))) (q (q (w 0x27403b801b0002 0x23e00284870126 0x209c41185f10b01 0x16e41b3829710f6) (w 0x22dc099852f072e 0x1f1c3ee84ad0376 0x27403b80010fb2 0x1404784870126)) (q (w 0x64469e40778036 0x5c25480a70636 0x4e418a80090036 0x5e002800100ee) (w 0x6b403e84ad0fb9 0x1400b800100ee 0x5e0998000800b 0x17ea00dc0270011))))) (q (q (q (q (w 0x400b801b035a 0x240028633043e 0x40463d40178fba 0x409c83ef008a) (w 0x265c3dd800e8037 0x6c00b404596ea 0x6c62f80448037 0x5c09c845f17ee)) (q (w 0x1f7400480270002 0x42548026802f 0x5e3ee8009002e 0x15741eb84450d11) (w 0x2431989b50abe 0x14bc00088b7095a 0x8444488be8037 0x12b4297885702ce))) (q (q (w 0x183c3f140218266 0x108c21c858913de 0xf140118025122a 0x15c007878d0786) (w 0xe5c0b28d3b10ba 0x218409984ad0a5e 0x8e31588b70a72 0x13740ae82c90035)) (q (w 0x3f44e984771856 0x189c227802301b6 0xb7c69a88190fb2 0x14bc5e88021043e) (w 0x14e431988610266 0x140008017095a 0x22c00440178012 0x221200dc46b002e)))) (q (q (q (w 0x1eac0d488e7169a 0x52c08f851f15fe 0x1447882b50002 0x8e00b87da8043) (w 0x147c3d5806101d9 0x40a588f10046 0x9600d800508d6 0x9e00289250001)) (q (w 0x2012c0250f8d 0x18cc10f809f14ba 0x943ee8009000a 0x52c0038196804b) (w 0x398c56440078002 0x2a3c17b86e1092a 0x1eac37a88ed0d2a 0x23c46b0851f000e))) (q (q (w 0x1415a811f1422 0xf1c3cc8b14808b 0x20fc0338a9114de 0x188c47680ed08ae) (w 0x1bd437d874115fa 0x18fc47882b5000e 0x52c0028a11006a 0x138410540078002)) (q (w 0x10401e825518fa 0x14000814b0062 0x147c46387b10c7e 0x231c4d980b68063) (w 0x1ec428f8c9b0552 0x1cc000814b0c7e 0xf4c01ac00504d6 0x9400b8048807b)))))) (q (q (q (q (q (w 0x2442587e68083 0x640034049802e 0x5c02486e50046 0x29ba003c009004a) (w 0x52c37b899300ce 0x6431f80050002 0xde432040618012 0x1bc43bc80611a2e)) (q (w 0x72c4388b4b1ba6 0x2844011811f000e 0xad400288f10092 0x2400b80250dca) (w 0x171c25d8c02800f 0x1bec48680290e86 0x139c20d8a4f0df2 0x23c40208a110c7e))) (q (q (w 0x1b94002814b0fd2 0x9400087dd000e 0x82014c009002e 0x1f740148019008a) (w 0x2400b80250dca 0xc942f380788043 0x14e401180190122 0x9437280070042)) (q (w 0x2400280010296 0x14ac1e44007802e 0x18bc02383628043 0x12e423f88cb001e) (w 0x29b408084b30722 0xc2012c5050002 0x8c00382ef0c7e 0x1e52014c7dd0036)))) (q (q (q (w 0x2cc002863307a6 0x18cc01e80090046 0xc600480050046 0xc405680350035) (w 0x6e01187dd0052 0x1f9c3ef80630009 0x1f74059801b0052 0x157200dc0090046)) (q (w 0x841b3843f17de 0x4040dd84b3004a 0x43f3850514da 0x8c059801b000e) (w 0xd2c05040258012 0x2400c87df004e 0x245c3c640238046 0x8c012802d0fc6))) (q (q (w 0x140808a6d0a0a 0x6c0dd8009000e 0x5c00484d30002 0x1f9c28889ae8003) (w 0x20c09b40058002 0x28c422f84a9020e 0xd6c00740078002 0x1f9a004ca8b0756)) (q (w 0x6e00280178dda 0x8e29c868d0701 0xb42012c6330002 0x1f6c3f288250656) (w 0x41c3f380050036 0x49410b401b8002 0x40a2809903be 0x56400e8002804f))))) (q (q (q (q (w 0x1bc21e8e33073e 0x7600d879c8007 0x1a94000868d0f79 0x431980250053) (w 0x2cc3ed87e70b62 0xc9c4fd402d8fce 0x417786330063 0x97c554887e806b)) (q (w 0x1444a7800e807b 0x117c1c88cb701a2 0x1e1c00082c30602 0x43401340418726) (w 0x5600a878d0002 0x6c01a845f0f8e 0x943f3802d003a 0x1343ee40258fce))) (q (q (w 0xa2013c7e7004a 0x943f380010c66 0xbbc0184025804e 0x5e0128016804f) (w 0x962d985b1102d 0x8a014c0010701 0x1f9c2d980250bfa 0x2022011c001002e)) (q (w 0x5c2d980230d4a 0x6c01340238002 0x6e00080230fce 0xb0c3f3810d0081) (w 0x400b801b0faa 0x6c253894c8037 0x6e00087e708be 0xcfa00bc0170fc9)))) (q (q (q (w 0x41958d9305c2 0x5c3d689fa8047 0x25f2012c0010fce 0xe40af40278002) (w 0x20541b78608805b 0xb0c49483af177e 0xb440288b10f9a 0x7401c8025004e)) (q (w 0x5c011801b0fb6 0x30d200bc0010fce 0x27b41eb800f09a2 0x1c25489af1462) (w 0x2e5400081e310b2 0x1e3ed879d0002 0x1c2d885a702bd 0x442c812c800f))) (q (q (w 0x1e00387dd0f3a 0x1f8400dc3670425 0x6cc61585b90942 0x328c099878d16c6) (w 0x23f45ca8a3106ea 0x400387db0952 0x2c00483c8803b 0x12a422f8a8b001e)) (q (w 0x260008a3111fa 0x2e0da801b0b71 0x42c3f081330942 0x1f74254800909ea) (w 0x4003801d0fb6 0x224444588da8013 0x31426e84e10732 0x390c1b4836b118e))))))) (q (q (q (q (q (q (w 0x18fc28f8d6110de 0x6e0008107002e 0x14c40da843f113d 0x41c5d784f507ae) (w 0x1e3200ec0010966 0x1f8c2b183d30882 0x6d4298801d0d12 0x12cc27a8baf07ae)) (q (w 0x41c004801b0fba 0x400380170c9e 0xe6446d40098f3a 0xbec0f88e7c8037) (w 0x16c43f1401d85fe 0x30643b1824e8047 0x269c012c001148a 0x30a42f3818b06d2))) (q (q (w 0x1c431f843510d6 0x8c3ee801708d6 0x1a943ed40238012 0x1ddc03840278002) (w 0x8e0048023004e 0x1de43b28749012d 0x29bc43d88270bea 0xbd40fc81f10c7e)) (q (w 0x56406189ff05ee 0x9e000806f1c66 0x35d40fa82511611 0xb603781f90d22) (w 0x9c0d280318fc2 0xd62b7846b002e 0x24cc14d89d50711 0xb40588e05003e)))) (q (q (q (w 0x1bc0fc86911aea 0x1fea00fc0010c7e 0xd43ee801f0d4a 0x15bc2358017004e) (w 0x9d43ee402d8002 0xb62d1802c806b 0x1f8a00fc01f004d 0x19401e4027805a)) (q (w 0x17f42dd402d8d22 0xf60048023004e 0x3140fe8dd516b1 0x1060008a0901a6) (w 0x14f402c8aff0df5 0x10d448e89390082 0x224c0658a6f020a 0x117c01a806f0c7e))) (q (q (w 0x1f6c2c58017004e 0x9e0048023007a 0xb141ef89331c09 0xd631f890d1472) (w 0xf64588cd50fc1 0x37e46b0843512c5 0x1bc1e981591126 0x18fc379803d00d6)) (q (w 0x24013811b0046 0x319c00e4009802e 0x253c15540238e72 0x23f451884a90042) (w 0x43ed879b020e 0x9e00085608043 0x243ed80210f3a 0xf600487c68043))))) (q (q (q (q (w 0x1f82017ca49005d 0x26400083110c9a 0xf43ee879d0002 0x12cc01740218042) (w 0x843ce8001143e 0xd2010c017007a 0x1bc53780d30a36 0x434163402f8002)) (q (w 0x1f72020c001061e 0x1f6c22f86a5002a 0x56010803d0002 0x38643ee85171711) (w 0x1f843f1845f0d4a 0x5c00a80010fb6 0x8401e80410132 0x2342004c0010012))) (q (q (w 0x120200aca09120e 0x246c1ba853f0ebe 0x1f84001839f087a 0x264235856f021a) (w 0x52c29c84bf0002 0xf40208009090e 0xa2418640178042 0x44418085090342)) (q (w 0x113c40e8a170a2e 0x14140d183750906 0x1f843ee8003087a 0x11ac2b7810d06be) (w 0x5c00082c30132 0x8401e80410012 0xa004c5b30007 0x1ee200bc7db0172)))) (q (q (q (w 0x390a010c0010a0a 0x2c1c00b80070a3e 0x2400b88b10006 0x1e00180390fc2) (w 0x12c434385f90f39 0x81c00080030fba 0xf600180390012 0x2c1c1cf89e10fc5)) (q (w 0x5c01e80090006 0x25a2003c7c7000e 0x265c4a2800f0602 0x1c49482c3075e) (w 0x4a001c0010006 0x2fc4aa400788aa 0x3fc0d987ed0372 0xcda004c00112f2))) (q (q (w 0x160c4ab40138002 0x44bc80ff0ce2 0x14d40f4803e802f 0x19ac46182eb0c4e) (w 0x25e44a786710d82 0x33f201ec00101fe 0xb141bb842d000e 0x243451c851b052a)) (q (w 0x1f6413782bf195a 0x1f9c31f85390ade 0x1e32003c0010006 0x8ac02b806d0012) (w 0x168c0e087e103f2 0x2a2407f89c105d6 0x42ea84dd12f2 0x6b465180e0807f)))))) (q (q (q (q (q (w 0x230c289836706ea 0x2a240fc82f90b12 0xbac3f082b30c5a 0x3fc4bc85d50b46) (w 0x19c3df40418002 0x7e4156822b0d3e 0x1040e088a30002 0x1f1c01f80030fb2)) (q (w 0x1f1c003803f195a 0x1e3ce85fd0b62 0x1f8443580c51851 0x1f9c13785a70c7e) (w 0xc3f184350a72 0x78c10183370002 0xaec146403f8002 0x319c00e86bd0186))) (q (q (w 0x2d6428d82671122 0x243449c8cad16ae 0x1f9c137882b0ea6 0x1f6401d84350a72) (w 0x1a3426e80168077 0xddc11940178a72 0x16fc386872f0c0e 0x69c01e86cf0d9a)) (q (w 0x1a343f187d90fb6 0x1524704851b0006 0xf4c01d8017195a 0x14e43f1803f086a) (w 0x1f6c00380030f8e 0xc5a340078f3a 0x278a003c7e5000e 0x176c08483d70a6a)))) (q (q (q (w 0x25e43388c2312ae 0x4001894f11de 0xee00187d8802f 0xf6001853904dd) (w 0x2ca43538cbd02a9 0xa4c54d819a807f 0x19a433e85e506ce 0x2b0c3fe803f0a7a)) (q (w 0x2c0441c80a50f1a 0x79c06d8c1f001e 0xb941738611129e 0x18f432587db064e) (w 0x17544bc866f1512 0x137426f84e5007a 0x1c01d80b50296 0x1f9a01ec0010b62))) (q (q (w 0xf42fe856f005e 0x230a01fc0070b62 0x18bc544800f14d6 0x36c17682e703d2) (w 0x152428b85210066 0xce000894f0a8a 0xcc0d285a30061 0x52c3ed832712f2)) (q (w 0x1c01d80b50bfa 0xfc2ea803d0b62 0x169a018c7c70002 0x18041258695125e) (w 0x21ec0fe873d0fc2 0x31cc5558a851852 0x18fc2e485c70552 0x1f9c3f18a09121a))))) (q (q (q (q (w 0xec000853904b6 0x5a019c0070062 0x5e00184610d1a 0x78c0a5853909ba) (w 0x21c007403d8002 0x29d42608ad71202 0x1e3456188c3129e 0x11843f189d7002e)) (q (w 0x78c001814b0a72 0x278a01ec03d0002 0x176c0f4894f16c6 0x1a3433880171846) (w 0x44bc800308c2 0x14e40a584dd002f 0x1065578844807f 0xec01989110079))) (q (q (w 0xa6a022c0070062 0x2d6436e873315c6 0x24fc656802d050e 0x11403784351c12) (w 0xfc3f180950ade 0xc401d8033007a 0x1e3e38001000e 0xb600385af0fc5)) (q (w 0x283a018c4af1765 0x419b80ff035a 0x267c2fe85390d16 0x2e1c0068001095e) (w 0x2462006c001133e 0xc006846104de 0x3601680070a72 0x68c4cf80ff0061)))) (q (q (q (w 0xec00681830002 0x363e3879d000e 0x2242019c5b3000d 0x137c2728c67163e) (w 0xd5c0b789f2807b 0x1a5438b86f90d8e 0x1a7c07280df158a 0xa7401e85430a36)) (q (w 0x11bc18e839b0746 0x42f38435123a 0x146c70d403d8076 0x375c70c8a650c0e) (w 0x19ec31f85e7086a 0x1f842f3803d0c7e 0xb400380330072 0xba2003c7c7001a))) (q (q (w 0x40f2400d8002 0xce00082e6805b 0xbb201ec00105d5 0x4086403f8002) (w 0x11e00080fa808b 0x3aa024c001021d 0x41a8404d8002 0x15e00081d480a3)) (q (w 0x7a202cc0010585 0x44bc40618002 0x196000820280c7 0x2052033c0011149) (w 0x43e0406b8002 0x1c600088c080db 0x23f2039c0011191 0x448540778002))))))))) (q (q (q (q (q (q (q (q (w 0x1f6000894680f3 0x256a041c001129d 0x44ae40878002 0x246000859e811f) (w 0x1842049c00112cd 0x44a240958002 0x2760008984812f 0x276204fc001135d)) (q (w 0x413640a18002 0x29e00089e6814b 0x131a056c00113d5 0x447f40b18002) (w 0x2d60008af08167 0x1a9205bc0011439 0x463940b98002 0x2fe00080d2817b))) (q (q (w 0x262063c0010725 0x435840998002 0x31600080c48193 0x198a065c0011451) (w 0x44fd40cd8002 0x346000898a819f 0x27d2069c00101ed 0x44c040dd8002)) (q (w 0x386000831081bf 0x267a071c0011251 0x407f40e78002 0x3b6000810681d7) (w 0x2402077c0010825 0x408440f58002 0x3ee000872081ef 0x1eb207ec00103f9)))) (q (q (q (w 0x40f140ff8002 0x41600088588203 0x782083c0010c51 0x418741098002) (w 0x43600084628217 0x8da087c0010bf1 0x416341158002 0x4760008a1e8233)) (q (w 0x51a079c00101e5 0x46d0411f8002 0x496000812a8243 0x16f2093c0010269) (w 0x41af412b8002 0x4d600088828263 0x2e5209bc00113fd 0x2843ee40018002))) (q (q (w 0x1f7209ec7e7000e 0x3ac45a4147800e 0x4cc297800a8293 0x2e256858b116e) (w 0x51c00585af09a9 0x1f8c3ce85b10006 0x280c18f400b9146 0x3ac25682cd0372)) (q (w 0x2c3f1414d8b0a 0x53e44c84768017 0x561b480bd0029 0x188415d81371615) (w 0x31a20a8c2f905fe 0x1bd41cd869b01aa 0x1f9a06ac93b0df2 0x15bc00f40a18142))))) (q (q (q (q (w 0x94400a8150803f 0x1a445378d7503ea 0x15bc00f81f900de 0x4f400585b1090e) (w 0x22c42d940159146 0x5400184d50fb6 0xe426a400b8016 0xc005801f8fc2)) (q (w 0x217c123400b802a 0x5606284eb09c6 0xd2005c00b0fc5 0x1f1a01ac3cb09d6) (w 0x53c42f400b8016 0x165c0ca84030c3a 0x4dc2f3887f13be 0x218a09bc1f904be))) (q (q (w 0x19425681150266 0x45600381470f3a 0xe1209ec3ff0aa9 0x1d6c3b08693046a) (w 0x1654201885f0a4e 0x45c30b86190c8a 0x345433d8aab1142 0x282c30341178bce)) (q (w 0x341474985bf046a 0x18643228bab00c6 0x179c4cc863d0c2e 0xddc5ec89a6829f) (w 0x2df43c64151885e 0x8e470f84230872 0x2b1401f86f90476 0x26e409e415b81b6)))) (q (q (q (w 0x56c0ca8a330b02 0x54424380630106 0x1f9c4cc814f1386 0x15bc3ec811706d6) (w 0x35640808147000e 0x45400580030bce 0x11a42764101890e 0x1a6405e80c50e9e)) (q (w 0x35640038aa70b92 0x179c31f8e3110de 0x45e0058c2906d6 0x5c408982bd00bd) (w 0x2b140ca8a3301aa 0x91436486f91332 0x21bc6ac8aa70b92 0x45c614836b0bce))) (q (q (w 0x17e08a800b0202 0x1b5c2478a610355 0x319c1e7871504a6 0xdac1b485ed0516) (w 0x169c02f87e081ab 0x179c19e89de80bf 0x2c0a3879d0fc2 0x4dc3f0410180be)) (q (w 0xc2b781010fb2 0x17c243800b000e 0x2ec0bf80328203 0x50c317819d07ba) (w 0x49c68d8c0f0136 0x53205dc52f11de 0x6fc25680631cae 0x45e2138e00822b)))))) (q (q (q (q (q (w 0x1f9c3ce81150f19 0x51c080805f122e 0x2b1208ac0070016 0x1b540d58e3312e2) (w 0xa7414c86f8824f 0x188c17a8158826f 0x1cf436886450356 0x714217869514e2)) (q (w 0x7dc0f886f91caa 0x4dc08b8acb1362 0x379a08bc12700de 0xc9c05d41138226) (w 0x2b0c3f380630f1a 0x4540a589170072 0x51c02f800b0202 0x2ee08080390fca))) (q (q (w 0x456093874b022d 0x38442ff86011501 0x21ec41386030bca 0xa3a08bc63f1126) (w 0x1a243c689ef0266 0x18cc3ce84ad036a 0x45209bc5fd0c9e 0x14208ac06f0226)) (q (w 0xda408a40518e2e 0xf4c09b806f022e 0x4042c5856b0076 0x121c003856f0c66) (w 0x2c05d814700be 0x40401c87e4800f 0xc26a4007800e 0x16cc05dc00700bf)))) (q (q (q (w 0x2ec1a987da8203 0x1e00580070202 0x2e0df84ad0299 0x3c0a188370085) (w 0x18c2858d1b01f6 0x14bc0418a7511de 0x1c3e34043836e 0x274069800e800f)) (q (w 0x1c085811900b2 0x16cc02f8007024a 0x854453824c80bf 0x2ee02c8083001e) (w 0x18603080f70079 0x38c03580970601 0x164030406b800e 0x2740074061800e))) (q (q (w 0x1ae03581410276 0x276001848709a9 0x294070809701d1 0x2743ed81450f3a) (w 0xc0405d4097800e 0xabc09540a580c6 0x31c06d88390f1a 0x1640318061014a)) (q (w 0x29604b805f000e 0x2943f3826f005d 0x25c001856f0fc6 0xbe3ee805f0fb6) (w 0x230c00786270411 0x2a400b80610cd6 0x25c0a5808300c6 0x14200bc68d000e))))) (q (q (q (q (w 0x28e4718832d16ae 0x18fc6148e191412 0xac00b87e704de 0x1f7401785fd0bce) (w 0x2643f087db0006 0x1f8a001c05f000e 0xd42c040178142 0x209c0988a6f01b6)) (q (w 0x2041b3830100de 0x25c02c856f0362 0xc00b853900be 0xec00380990fb6) (w 0x17f42dd805e8007 0x27400180070132 0x38c02c806a8007 0xda001c0070006))) (q (q (w 0x26c03a819d02ee 0x58a003c1af0286 0x3ac0d681090efe 0x41409980130106) (w 0x4cc5b180aa802f 0x1f643ed879d0002 0x2d9417186f88003 0xbe561808e8057)) (q (w 0x1f6403180250a22 0x1f6422f89710006 0x1a540038010806b 0x2a14413873d0a2e) (w 0x23a003c0831556 0xac26e85cd11d6 0x1c1b4836b018a 0x2d94012878d1586)))) (q (q (q (w 0x1a9c3ec845f12e2 0x1f7c01a87e70c7e 0x144404740118006 0x1a012c00300c6) (w 0x243450485cb01fa 0x209c58e853d1472 0x320c2b940078c7e 0x23c1ba834b0f86)) (q (w 0x137427484e10d52 0x1f9c003836b018a 0x694022878d004a 0x24422f80110346) (w 0x1f1c3ec87db0fc6 0x1f7400180010fbe 0x124084800c8003 0x11c09f80b2800f))) (q (q (w 0x42c0928007001e 0x2443ce400d80b2 0x1f6c013800d0023 0xc00087d90fba) (w 0x1f7c25e80048003 0x1dc1ba809f09ba 0xba002c0030f3a 0x27dc26e834b01ae)) (q (w 0x117c3ef863f15d6 0x3600187db0fb2 0x1400680290fcd 0x17f434687d90fb6) (w 0x25541a040018002 0x1622185350146 0x21c08381c11119 0x1f9c07580630026))))))) (q (q (q (q (q (q (w 0x377c5968602801b 0x2454053800c8027 0x1e743ef87dd00ca 0x271c4c9400d8006) (w 0x1ce45b980630f02 0x2db426e84e704de 0x11ac4bf84890a8a 0x9600187df0fba)) (q (w 0x2cb423a8a390975 0x11ac3f3826f0c7e 0x9e00187df0fba 0x3ac004868d1985) (w 0xf2004c00300c6 0x16fc0e0868d0d82 0x230c58183b1000a 0x18c477800909ba))) (q (q (w 0x3c40a48161004e 0x20c48a8ca30f1a 0x3ac00681ad0266 0x43ee87c70fbe) (w 0x274a002c0030f3a 0x54c02e8b7714e2 0x18c14383c7138e 0x137413784e50a82)) (q (w 0x24543ee87df08d6 0x2fc21540098006 0x2c0c1d88cad1c12 0x2ab401280090a86) (w 0xc3ef87dd122a 0x139429e80408013 0x24ac17e400d8a42 0x115436c87450d1e)))) (q (q (q (w 0x248c12c80570c42 0x345c18b030762 0x1f7400280910012 0xc00087df0f8e) (w 0x3c0168300800b 0x1640a28083060e 0x3a004c1250216 0x2c2006c0b700e2)) (q (w 0x38400187df014e 0x22012c2ef0f3a 0x43ee80250122 0x63ed8003000a) (w 0x209c437836b1261 0x31840898e34800b 0x1b5c1f481ab00d2 0x37aa012c3cf0e7a))) (q (q (w 0x271a013c387121e 0xc3ef402986fa 0xb62da80008057 0x1cc05981090fa1) (w 0xbe07f812501ea 0x1f7c3f08dc10fc5 0xb400180390fce 0x33c016c7dd0002)) (q (w 0x19ea01ac00101fe 0x179c48c84dd0052 0x1be45ab85468053 0x170c014836906d6) (w 0x159c21a85790b8a 0x137429e870a8053 0x15e42df802901ba 0x1f1c3f185670bce))))) (q (q (q (q (w 0x18c3f087d9122a 0x3fc2da8039005e 0xb43ed80350056 0xa63ee80030002) (w 0xa400080e70021 0x4e4059402d8006 0x3ac0d68030805f 0xb401480110002)) (q (w 0x63ed87dd0006 0x2008c065019d 0x463f3801100aa 0xda43cf8b130189) (w 0x147c413886f0d42 0x44014c5670002 0x332c04540118056 0x443ef87e50052))) (q (q (w 0xc000851f090e 0xb624f80008023 0x4600880f90fc5 0x42c10683710615) (w 0x84411240318126 0x47c180800d0216 0x121c044810b0fce 0x36408580ce801b)) (q (w 0x206c3ea8001090e 0x360008011001a 0x407c810b1771 0x4401ac7c70fc6) (w 0x33c3f3400d801a 0xc4c3ec800d01fe 0x43a008c001090e 0x16d43d28d250d16)))) (q (q (q (w 0x11ac008864f001a 0xdc66b87e0806f 0xb400680390002 0x3401a8010801b) (w 0x460e0803c801b 0x4016c07f0fc9 0xd60008aef0fb2 0x1e7407680290035)) (q (w 0x138426e863f118e 0x21bc4138281018a 0xd400087df0a3e 0x281c61f401b8006) (w 0x1f1c02c80e10126 0x1e7441383670036 0xd4000800d0a3e 0x73458d401b8006))) (q (q (w 0xe645e6837511b6 0xa0402284bf090a 0x21bc26e84e109d2 0x52c3ef80bf104e) (w 0x3428f84870036 0x135400180350002 0x3ba00dc001090e 0x1cc03c81ed16aa)) (q (w 0xa600180e300b2 0x43401481a300f9 0x3b46bc87c700b2 0x1f8428f80e7096a) (w 0xa600187df0072 0x38c18283710125 0x1e7445887c700b2 0x43ef87e10052)))))) (q (q (q (q (q (w 0xc00d8039001a 0x1f6473687e0801b 0x147c00d8039001a 0x10d41b0400d8002) (w 0x2bb404280528037 0x170431f851f1a86 0x234400d80bc8053 0xac2e0851f104e)) (q (w 0x6e00680350002 0x400d80290055 0x200dc035001a 0x17f400d80390596) (w 0x2efc0184001801a 0x43ee4007800e 0x159c66f88dc8003 0x272405a400d9476))) (q (q (w 0x1a00dc40d1266 0x266c669400780b2 0x119c09f8cb1015a 0x49408f8095001e) (w 0xa600180590216 0xc600081230fcd 0x14e4301836912dd 0x1e7c31f805b0002)) (q (w 0x2e43ec40358ace 0x1f6201dc001006f 0xd400a4041825e 0xdf46ef836b0f86) (w 0xac00085390026 0xa200ac0310076 0xa63f387c700c6 0x2600a80090f8d)))) (q (q (q (w 0x14bc1b3858b0095 0x149c0d880131326 0x1f0c386875b0ef2 0x1f1c00489151bbe) (w 0x18fc00a80010a72 0xec0158031165a 0x263f187db0006 0x4a200ac5cb1bf9)) (q (w 0x13540da84b301da 0xc63ce84870002 0x3e201ac0650012 0x243e3803b8eee) (w 0x1f62023c0350216 0x22016c019005a 0x1c3e3403b8076 0x6402387d90076))) (q (q (w 0xca003c0350012 0x1c3f24033808a 0xd6317808e800f 0xaa016c02d0011) (w 0x234201dc0091af2 0x2d40028a0916ce 0xa5c46d40058012 0x356417d8523091a)) (q (w 0x141b482bb15fe 0x4411440058012 0x9c40f88af300da 0x1e7406f862f000a) (w 0x428280450732 0x1601d80090c7e 0x18741dc8d4718b5 0x1e7c2bf8b3d045e))))) (q (q (q (q (w 0x17340e38a390e9a 0x6429c87c7000a 0x2401580070002 0x4b2002c02d0c7e) (w 0x4002879d01c2 0x16004848709aa 0x4d401e826503d9 0xe643da80228023)) (q (w 0x4282804500de 0x24015811b0de6 0x34fc30e8e608047 0x71c51c879f167a) (w 0x400c85390046 0xac08d86f30c7e 0x3401540238012 0x8c3e3400d8012))) (q (q (w 0x114008818c8047 0x44437940118006 0x1b45048d031a7e 0x14143f080110696) (w 0x6429c81b1001a 0x29bc3da80590002 0x8c015800900de 0x121c016800509aa)) (q (w 0x163f280070012 0x35e43e340078b6a 0x14004802b160e 0x10f4004400d800e) (w 0x1e743f0802b06fa 0x38c43389c50fb2 0x1401c8007001a 0x1ad2002c7e30002)))) (q (q (q (w 0x152c0274007838e 0x3340078c7f151a 0x3cc064806314b2 0x42568139005e) (w 0x5c3ce400981c2 0x243ce400d8fce 0x19ec20184cc8013 0x179c00085391142)) (q (w 0x2bc0ab400f800a 0xa8401b81ff02aa 0x55a00bc6f10dfe 0xedc1dd8b1b0242) (w 0x1f6c00680170c16 0x1a6436c89e90bce 0x14628856707ce 0x3c17b80010056))) (q (q (w 0xf9c6ac86f90eba 0x28b44f48c510ace 0x1f1c00285e70056 0x2f64021878c801f) (w 0x343f38041122a 0xc00080050fb6 0xbbc014400d801e 0x5e4f28004801f)) (q (w 0x363ed800f0019 0x140068a830f8d 0x2fc4081400f8056 0x22dc6158915072e) (w 0x1f640da852f0266 0x1e743f084ad01a2 0xc00086330fce 0x271c4fe86f88047)))))))) (q (q (q (q (q (w 0x14e40318e57024e 0x401580070fce 0x1d5457f4007800a 0x10bc0318007010e) (w 0x1bc70284f90ee2 0x1f9c0208327122a 0x8c0a586330bfa 0x14e40158005001e)) (q (w 0xc00087db001a 0xe42db40078f8e 0x342fe80070fca 0x1f9a003c003000a) (w 0x2f7c42140098012 0x1f6c3ec80c1094a 0x36c031803c801f 0x37ac5e98a970382))) (q (q (w 0x159c02c87e7001e 0xac00b81fb072e 0x179c2b385950002 0xac002800d000e) (w 0xbbc00285fd011a 0x1f6c00380090296 0x283c01f40078002 0x12b40dd80eb148e)) (q (w 0x2600080650f3a 0x5400480d50025 0x23441a580371b62 0x1f7c3e385c1154e) (w 0x1431f80010a72 0xe0a006c003000e 0x1f843ce89150016 0x405c87d9000a)))) (q (q (q (w 0x30c00e400b8006 0x2c5c0e3804d18ce 0x1ce435988fb04c2 0x1f6400a8db11c5e) (w 0x350c00087c70172 0x2bac576863f0b82 0x14003800d0056 0x940728026801f)) (q (w 0x1f1c02080151b62 0x350c47280010a72 0x14003863f0b82 0x36006802b001e) (w 0x4046814b0011 0xd2c17780050bfa 0x2600285c111a2 0x4046814b0015))) (q (q (w 0x2417780050bfa 0x2a9c26e834b0bce 0xac2e0890d11a2 0x1e0068005000e) (w 0x1f6a004c0350021 0x2e03d8007800e 0x1c31980650061 0x6429c801a801b)) (q (w 0x18fc2b88d430002 0x14003800b0b82 0x234408d86f309f6 0x1c00580050b82) (w 0x36015800d0f8e 0x643ec81b10011 0x2bb41a580070002 0x140058aeb09ba))))) (q (q (q (q (w 0x26006802b0006 0x135408580590065 0xac2e088d10696 0x1c3198487000a) (w 0x1e72006c0090016 0xbc2007c7d9023a 0x4401e81bd0382 0x1640028001008a)) (q (w 0x18cc243800f09aa 0x2bb41a580090032 0x340158aeb09ba 0x26002800b000e) (w 0x121406583750c09 0x1428280450042 0x364a005c0010962 0x1f9c3f287d901fe))) (q (q (w 0x24003800115de 0x2600487e4801b 0x1f7a007caed0009 0x2407f800d0016) (w 0x95c595400b8006 0x179c3508d59016a 0x1f7c00f85c1001e 0xc0028007090e)) (q (w 0x2e00587c7001a 0x2c3ef8a83160d 0x1f1c0018009000a 0x2bbc5e287e68017) (w 0x2407180070002 0x70459540018016 0x24576834b00ce 0x143ef85c10016)))) (w 0xe43f080030002 0x12 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h32 h36 h44 h52 h58 h59 h63 h64 h78 h96 h100 h116 h122 h123 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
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
  have u79 := (R (R (R Z3966 u15 15) u32 32) u96 96)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4131,(R u1 Z3 1),(R u1 Z3 1)⟩,Z955,(R u37 Z1961 37),Z2863⟩,⟨(R Z192 u100 100),(R u21 Z1144 21),(R Z2167 u122 122),Z3301⟩,⟨(R u78 Z498 78),Z1369,Z2366,Z3547⟩,⟨(R u78 Z705 78),(R u36 Z1728 36),(R u116 Z2579 116),Z3824⟩⟩,⟨⟨(R u65 Z63 65),Z990,Z2009,(R u57 Z2928 57)⟩,⟨(R u79 Z334 79),(R Z1203 u32 32),(R Z2221 u123 123),Z3328⟩,⟨(R Z533 u15 15),Z1440,(R u63 Z2390 63),Z3611⟩,⟨(R u79 Z775 79),(R u36 Z1774 36),(R Z2646 u123 123),Z3932⟩⟩,⟨⟨(R Z113 u131 131),(R u21 Z1046 21),Z2046,(R u57 Z3111 57)⟩,⟨Z406,(R Z1256 u17 17),(R Z2275 u100 100),Z3428⟩,⟨(R u79 Z555 79),(R u85 Z1487 85),Z2450,Z3668⟩,⟨Z883,(R (R (R u36 Z1840 36) u44 44) u164 164),Z2764,Z4043⟩⟩,⟨⟨(R u36 Z154 36),(R u85 Z1104 85),(R u121 Z2096 121),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z469,Z1326,Z2332,Z3495⟩,⟨Z611,Z1544,Z2485,Z3757⟩,⟨Z923,(R u37 Z1910 37),(R Z2802 u117 117),(R (R Z4072 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4138,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z959 u17 17),(R u37 Z1972 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z287 78),(R u85 Z1167 85),Z2183,(R (R Z3312 u96 96) u127 127)⟩,⟨(R u78 Z502 78),(R Z1391 u123 123),(R u78 Z2370 78),Z3553⟩,⟨(R u78 Z720 78),(R Z1737 u33 33),(R Z2592 u122 122),Z3868⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1011 u28 28) u52 52) u148 148),Z2019,(R u121 Z2941 121)⟩,⟨(R u79 Z346 79),Z1218,Z2253,Z3384⟩,⟨(R u79 Z539 79),(R Z1446 u96 96),Z2409,Z3635⟩,⟨(R (R (R Z800 u14 14) u15 15) u32 32),(R Z1791 u33 33),(R u116 Z2678 116),Z4017⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1062 85),Z2053,(R u121 Z3137 121)⟩,⟨(R u1 Z417 1),(R u121 Z1274 121),(R u37 Z2285 37),Z3446⟩,⟨Z562,Z1496,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3697⟩,⟨Z897,(R u37 Z1873 37),Z2768,Z4054⟩⟩,⟨⟨Z158,(R u85 Z1110 85),(R Z2112 u97 97),(R Z3205 u122 122)⟩,⟨Z479,(R Z1338 u122 122),Z2343,Z3501⟩,⟨Z615,(R u63 Z1566 63),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3773⟩,⟨Z929,(R u101 Z1932 101),Z2812,Z4114⟩⟩⟩,⟨⟨⟨⟨Z35,Z4146,Z35,Z35⟩,Z970,(R u101 Z1985 101),(R u116 Z2897 116)⟩,⟨(R u78 Z291 78),(R u85 Z1171 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3318⟩,⟨Z512,Z1423,(R u78 Z2374 78),Z3598⟩,⟨(R u79 Z760 79),Z1758,Z2610,Z3910⟩⟩,⟨⟨Z88,(R u116 Z1024 116),(R u36 Z2024 36),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z373,Z1227,Z2261,Z3413⟩,⟨(R u79 Z544 79),(R u21 Z1455 21),(R u79 Z2417 79),Z3644⟩,⟨(R u79 (R u78 Z807 78) 79),Z1811,(R u116 Z2686 116),Z4025⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1077 21),(R u57 Z2067 57),Z3166⟩,⟨(R u65 Z434 65),Z1294,(R u101 Z2304 101),Z3471⟩,⟨Z570,(R (R Z1521 u14 14) u32 32),Z2471,Z3743⟩,⟨Z901,(R u101 Z1889 101),(R Z2777 u53 53),Z4058⟩⟩,⟨⟨Z162,Z1129,Z2126,(R Z3210 u122 122)⟩,⟨(R u78 Z486 78),Z1352,(R Z2354 u14 14),Z3517⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u79 Z1596 79),Z2547,Z3813⟩,⟨Z941,(R u101 Z1937 101),(R u63 Z2823 63),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4163,(R u1 Z40 1),(R u1 Z40 1)⟩,Z981,(R u101 Z1995 101),(R u57 Z2924 57)⟩,⟨(R (R Z326 u5 5) u15 15),Z1189,Z2205,Z3323⟩,⟨Z521,Z1430,Z2383,Z3604⟩,⟨(R u79 Z766 79),(R u36 Z1770 36),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3923⟩⟩,⟨⟨(R u1 Z99 1),(R u116 Z1033 116),(R u36 Z2030 36),Z3097⟩,⟨Z401,(R u57 Z1245 57),(R Z2270 u100 100),Z3422⟩,⟨Z548,(R u21 Z1464 21),Z2435,Z3661⟩,⟨(R u78 Z814 78),(R u36 Z1822 36),(R u116 (R Z2697 u100 100) 116),(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u36 Z148 36),(R u21 Z1083 21),(R u57 Z2080 57),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z455,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u101 Z2322 101),Z3488⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u78 Z1532 78),Z2480,Z3749⟩,⟨(R Z908 u17 17),Z1905,Z2794,(R (R Z4068 u32 32) u96 96)⟩⟩,⟨⟨Z178,(R u21 Z1140 21),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z492 78),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u78 Z2359 78),Z3524⟩,⟨(R u78 Z650 78),(R u36 Z1724 36),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3820⟩,⟨Z945,Z1957,Z2851,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4133,(R u1 Z5 1),(R u1 Z5 1)⟩,Z956,(R u37 Z1969 37),Z2869⟩,⟨(R Z193 u100 100),(R Z1154 u151 151),(R Z2168 u122 122),Z3302⟩,⟨Z499,Z1372,Z2367,Z3548⟩,⟨(R u78 Z709 78),Z1729,(R u116 Z2580 116),Z3825⟩⟩,⟨⟨(R u65 Z64 65),Z992,Z2011,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u79 Z335 79),(R Z1206 u32 32),(R Z2222 u123 123),Z3351⟩,⟨(R Z534 u15 15),(R Z1441 u96 96),(R u63 Z2394 63),Z3612⟩,⟨Z777,(R u36 Z1775 36),(R u116 Z2674 116),Z3933⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1050 21),Z2047,(R u57 Z3112 57)⟩,⟨(R u1 Z408 1),(R u121 Z1265 121),(R u37 Z2278 37),Z3430⟩,⟨(R u79 Z556 79),(R u85 Z1488 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3670⟩,⟨Z894,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2765,Z4046⟩⟩,⟨⟨Z155,(R u85 Z1107 85),(R u121 Z2100 121),Z3192⟩,⟨Z473,Z1328,Z2335,Z3496⟩,⟨Z612,(R u78 Z1545 78),Z2486,Z3765⟩,⟨Z924,(R u37 Z1911 37),(R Z2803 u117 117),(R (R Z4075 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4139,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z962 u17 17),(R u37 Z1973 37),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z288 78),(R u85 Z1168 85),Z2185,(R (R Z3314 u96 96) u127 127)⟩,⟨(R u78 Z503 78),(R Z1392 u123 123),(R u78 Z2371 78),Z3557⟩,⟨(R u78 Z721 78),Z1755,Z2594,Z3900⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1013 u28 28) u52 52) u148 148),Z2020,(R u121 Z2942 121)⟩,⟨(R Z349 u69 69),Z1220,Z2255,Z3385⟩,⟨Z541,Z1447,(R u79 Z2412 79),Z3639⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z1808,(R u116 Z2680 116),Z4018⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1066 85),(R Z2058 u100 100),(R u121 Z3138 121)⟩,⟨(R u1 Z420 1),(R u121 Z1277 121),(R u37 Z2287 37),Z3449⟩,⟨Z565,Z1500,Z2465,Z3703⟩,⟨Z898,(R u37 Z1875 37),Z2770,Z4055⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1111 85),Z2117,(R Z3206 u122 122)⟩,⟨(R Z480 u14 14),(R Z1339 u122 122),Z2346,Z3503⟩,⟨Z616,(R u63 Z1571 63),(R u121 Z2516 121),Z3774⟩,⟨(R Z930 u81 81),(R u101 Z1933 101),Z2813,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4150,(R u1 Z37 1),(R u1 Z37 1)⟩,Z971,(R u101 Z1986 101),Z2899⟩,⟨(R u78 Z293 78),Z1180,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3319⟩,⟨Z515,Z1424,(R u78 Z2375 78),Z3599⟩,⟨(R u79 Z761 79),(R (R Z1760 u97 97) u100 100),Z2613,Z3911⟩⟩,⟨⟨(R u1 Z90 1),Z1026,Z2025,Z3052⟩,⟨(R Z375 u136 136),Z1235,Z2262,Z3415⟩,⟨(R u79 Z545 79),(R u21 Z1456 21),(R u79 Z2421 79),Z3645⟩,⟨(R u79 Z808 79),(R (R Z1813 u97 97) u100 100),(R u116 Z2688 116),Z4026⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1078 21),(R u57 Z2070 57),Z3168⟩,⟨(R u65 Z437 65),Z1296,(R u101 Z2310 101),Z3472⟩,⟨Z576,(R (R Z1523 u14 14) u32 32),Z2473,Z3745⟩,⟨Z903,(R u101 Z1891 101),(R Z2778 u53 53),Z4061⟩⟩,⟨⟨Z172,(R u21 Z1130 21),Z2135,(R u63 Z3225 63)⟩,⟨Z488,Z1353,(R Z2355 u14 14),Z3519⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R Z1601 u96 96) u127 127),Z2548,Z3816⟩,⟨Z942,(R u101 Z1938 101),(R u63 Z2824 63),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4165,(R u1 Z43 1),(R u1 Z43 1)⟩,Z982,(R u101 Z1996 101),(R u57 Z2925 57)⟩,⟨(R u79 Z331 79),Z1194,(R Z2217 u123 123),Z3325⟩,⟨Z522,Z1434,(R u63 Z2385 63),Z3606⟩,⟨(R u79 Z771 79),(R u36 Z1771 36),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3924⟩⟩,⟨⟨(R u1 Z102 1),(R u116 Z1035 116),Z2031,(R (R Z3101 u122 122) u123 123)⟩,⟨Z403,(R u57 Z1248 57),(R Z2271 u100 100),Z3424⟩,⟨(R u79 Z550 79),(R Z1470 u157 157),Z2437,Z3663⟩,⟨(R u78 Z816 78),(R u36 Z1825 36),(R u116 (R Z2698 u100 100) 116),Z4039⟩⟩,⟨⟨Z149,(R u21 Z1085 21),(R u57 Z2083 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z459,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2325,Z3489⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1533,Z2482,Z3752⟩,⟨Z920,(R u37 Z1906 37),Z2796,(R (R Z4069 u32 32) u96 96)⟩⟩,⟨⟨Z179,(R u21 Z1141 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z495,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2361,Z3525⟩,⟨(R u79 Z656 79),(R u36 Z1725 36),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3821⟩,⟨Z946,Z1958,(R (R Z2856 u117 117) u127 127),Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4134,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z957 u17 17),(R u37 Z1970 37),Z2875⟩,⟨(R (R Z272 u5 5) u14 14),(R u85 Z1157 85),(R Z2169 u122 122),Z3304⟩,⟨Z500,(R Z1389 u123 123),(R u78 Z2368 78),Z3550⟩,⟨(R u78 Z718 78),Z1730,(R u116 Z2583 116),Z3854⟩⟩,⟨⟨(R u65 Z65 65),Z995,(R u36 Z2016 36),(R u121 Z2939 121)⟩,⟨(R u79 Z343 79),Z1214,Z2250,Z3372⟩,⟨(R Z537 u15 15),(R Z1442 u96 96),(R u63 Z2399 63),Z3613⟩,⟨Z795,Z1782,(R u116 Z2675 116),Z3936⟩⟩,⟨⟨(R u65 Z116 65),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2051,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u1 Z414 1),(R u121 Z1268 121),(R u37 Z2281 37),Z3441⟩,⟨(R u79 Z557 79),(R u85 Z1490 85),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3689⟩,⟨Z895,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2766,Z4047⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1108 85),(R u121 Z2102 121),Z3193⟩,⟨Z474,(R Z1336 u122 122),Z2340,Z3498⟩,⟨Z613,(R u78 Z1546 78),Z2487,Z3767⟩,⟨Z926,(R u37 Z1913 37),Z2806,(R (R Z4076 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4141,(R u65 Z25 65),(R u65 Z25 65)⟩,Z967,(R u37 Z1974 37),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z289,(R u85 Z1169 85),Z2188,(R (R Z3315 u96 96) u127 127)⟩,⟨(R u78 Z504 78),(R Z1393 u123 123),Z2372,Z3559⟩,⟨(R u78 Z723 78),Z1756,Z2606,(R (R Z3903 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1014 u28 28) u52 52) u148 148),(R u36 Z2022 36),(R u121 Z2943 121)⟩,⟨Z353,Z1221,Z2256,Z3390⟩,⟨Z542,(R u21 Z1449 21),Z2413,Z3641⟩,⟨(R u79 (R u78 Z804 78) 79),Z1809,(R u116 Z2682 116),(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2060 u100 100),(R (R Z3155 u117 117) u127 127)⟩,⟨(R u1 Z421 1),(R u121 Z1280 121),(R u37 Z2290 37),Z3469⟩,⟨Z566,Z1507,Z2467,Z3706⟩,⟨Z899,(R u37 Z1879 37),Z2771,Z4056⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1112 85),Z2122,(R Z3207 u122 122)⟩,⟨(R Z481 u14 14),(R Z1340 u122 122),(R Z2351 u14 14),Z3505⟩,⟨Z617,(R (R Z1574 u15 15) u32 32),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3810⟩,⟨(R Z932 u81 81),(R u101 Z1934 101),(R u63 Z2814 63),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4152,(R u1 Z38 1),(R u1 Z38 1)⟩,Z979,(R u101 Z1987 101),Z2909⟩,⟨(R Z296 u69 69),Z1182,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3321⟩,⟨Z516,Z1428,Z2376,Z3601⟩,⟨(R u79 Z763 79),(R (R Z1761 u97 97) u100 100),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3916⟩⟩,⟨⟨(R u1 Z91 1),Z1029,(R u36 Z2028 36),(R u116 Z3095 116)⟩,⟨(R Z377 u136 136),(R u57 Z1239 57),Z2265,Z3417⟩,⟨Z546,(R u21 Z1458 21),(R u79 Z2426 79),Z3649⟩,⟨(R u79 Z810 79),(R (R Z1814 u97 97) u100 100),(R u116 Z2691 116),Z4030⟩⟩,⟨⟨Z139,(R u21 Z1080 21),(R u57 Z2074 57),Z3178⟩,⟨(R u65 Z440 65),Z1305,(R u101 Z2316 101),Z3473⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R (R Z1524 u14 14) u32 32),Z2477,Z3746⟩,⟨(R Z904 u17 17),(R u101 Z1895 101),Z2790,Z4062⟩⟩,⟨⟨Z173,(R u21 Z1131 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u63 Z3227 63)⟩,⟨Z489,Z1355,Z2356,Z3521⟩,⟨(R u79 (R u78 Z647 78) 79),Z1712,Z2551,Z3817⟩,⟨Z943,(R u101 Z1939 101),(R Z2829 u53 53),Z4122⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z985 u81 81),(R u101 Z1997 101),(R u57 Z2926 57)⟩,⟨Z332,Z1195,(R Z2219 u123 123),Z3326⟩,⟨Z528,Z1435,Z2387,Z3608⟩,⟨(R u79 Z772 79),(R u36 Z1772 36),(R u116 Z2627 116),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨(R u1 Z103 1),Z1036,Z2035,Z3105⟩,⟨Z404,(R u57 Z1251 57),(R Z2273 u100 100),Z3425⟩,⟨(R u79 Z551 79),(R u85 Z1475 85),Z2439,Z3665⟩,⟨(R u78 Z818 78),(R u36 Z1831 36),(R u116 (R Z2699 u100 100) 116),Z4041⟩⟩,⟨⟨(R u36 Z150 36),(R Z1102 u150 150),(R Z2086 u33 33),(R (R Z3182 u64 64) u190 190)⟩,⟨Z462,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2329,Z3491⟩,⟨Z601,(R u78 Z1536 78),Z2483,Z3755⟩,⟨Z921,(R u37 Z1907 37),Z2797,(R (R Z4070 u32 32) u96 96)⟩⟩,⟨⟨Z181,(R u21 Z1142 21),(R Z2164 u122 122),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z496 78),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u78 Z2362 78),Z3545⟩,⟨(R u79 Z660 79),(R u36 Z1726 36),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3822⟩,⟨Z953,(R u37 Z1959 37),Z2859,Z4129⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4137,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z958 u17 17),(R u37 Z1971 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R u78 Z284 78),(R u85 Z1166 85),Z2170,Z3307⟩,⟨Z501,(R Z1390 u123 123),Z2369,Z3551⟩,⟨(R u78 Z719 78),Z1732,Z2586,Z3866⟩⟩,⟨⟨(R u65 Z67 65),Z1001,(R u36 Z2017 36),(R u121 Z2940 121)⟩,⟨(R u79 Z344 79),Z1215,Z2252,Z3376⟩,⟨(R Z538 u15 15),(R Z1445 u96 96),(R Z2404 u15 15),Z3632⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z1785,(R u116 Z2677 116),Z3938⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1060 85),Z2052,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u1 Z415 1),(R u121 Z1271 121),(R u37 Z2284 37),Z3445⟩,⟨Z558,(R u85 Z1493 85),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3690⟩,⟨Z896,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2767,(R (R Z4050 u32 32) u96 96)⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1109 85),(R u121 Z2106 121),Z3200⟩,⟨Z475,(R Z1337 u122 122),Z2341,Z3500⟩,⟨Z614,Z1553,(R u57 Z2490 57),Z3769⟩,⟨Z927,(R u37 Z1914 37),(R u63 Z2811 63),(R (R Z4077 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4144,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z969,(R Z1983 u167 167),(R u116 Z2896 116)⟩,⟨(R u78 Z290 78),(R u85 Z1170 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3317⟩,⟨Z505,Z1422,(R u78 Z2373 78),Z3560⟩,⟨(R u79 Z757 79),Z1757,Z2607,Z3909⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1015 u28 28) u52 52) u148 148),(R u36 Z2023 36),(R u121 Z2944 121)⟩,⟨Z370,Z1224,Z2259,Z3412⟩,⟨(R u79 Z543 79),(R u21 Z1452 21),(R u79 Z2415 79),Z3642⟩,⟨(R u79 (R u78 Z805 78) 79),Z1810,(R u116 Z2684 116),Z4024⟩⟩,⟨⟨(R u65 Z128 65),Z1076,Z2064,Z3158⟩,⟨(R Z429 u137 137),Z1288,(R Z2299 u173 173),Z3470⟩,⟨Z567,Z1518,Z2468,Z3742⟩,⟨Z900,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2776 u53 53),Z4057⟩⟩,⟨⟨(R u36 Z161 36),Z1128,Z2124,(R Z3209 u122 122)⟩,⟨(R Z484 u14 14),Z1341,(R Z2353 u14 14),Z3506⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u79 Z1591 79),Z2541,Z3811⟩,⟨Z936,(R u101 Z1936 101),(R u63 Z2815 63),Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4162,(R u1 Z39 1),(R u1 Z39 1)⟩,Z980,(R u101 Z1988 101),(R u57 Z2923 57)⟩,⟨(R (R Z324 u5 5) u15 15),Z1188,Z2200,Z3322⟩,⟨Z520,Z1429,Z2382,Z3603⟩,⟨(R u79 Z764 79),Z1765,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3922⟩⟩,⟨⟨(R u1 Z92 1),(R u116 Z1031 116),(R u36 Z2029 36),(R u116 Z3096 116)⟩,⟨Z400,(R u57 Z1242 57),Z2268,Z3420⟩,⟨Z547,(R u21 Z1461 21),(R Z2429 u127 127),Z3651⟩,⟨(R u79 Z812 79),(R u36 Z1819 36),(R u116 (R Z2696 u100 100) 116),Z4034⟩⟩,⟨⟨Z141,(R u21 Z1081 21),(R u57 Z2076 57),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z446 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u101 Z2317 101),Z3475⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1526 u14 14) u32 32),Z2478,Z3747⟩,⟨(R Z906 u17 17),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2793,Z4063⟩⟩,⟨⟨Z175,(R u21 Z1133 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u63 Z3231 63)⟩,⟨(R u78 Z491 78),Z1358,Z2358,Z3522⟩,⟨(R u79 (R u78 Z648 78) 79),(R u36 Z1723 36),Z2560,Z3818⟩,⟨Z944,(R u101 Z1941 101),Z2838,Z4124⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z989,(R u101 Z1998 101),(R u57 Z2927 57)⟩,⟨Z333,Z1201,(R Z2220 u123 123),Z3327⟩,⟨Z532,Z1436,(R u63 Z2388 63),Z3610⟩,⟨(R u79 Z773 79),(R u36 Z1773 36),(R u116 Z2630 116),Z3931⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1044 21),Z2045,(R u63 (R u57 Z3106 57) 63)⟩,⟨Z405,(R u57 Z1254 57),(R Z2274 u100 100),Z3427⟩,⟨Z554,(R u85 Z1482 85),Z2444,Z3666⟩,⟨Z821,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2753,Z4042⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1103 85),(R u121 Z2093 121),(R (R Z3183 u58 58) u190 190)⟩,⟨Z463,Z1325,Z2330,Z3493⟩,⟨Z603,(R u78 Z1543 78),Z2484,Z3756⟩,⟨Z922,(R u37 Z1908 37),Z2798,(R (R Z4071 u32 32) u96 96)⟩⟩,⟨⟨Z184,(R u21 Z1143 21),(R Z2166 u122 122),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u78 Z497 78),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u78 Z2365 78),Z3546⟩,⟨(R u78 Z702 78),(R u36 Z1727 36),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3823⟩,⟨Z954,(R u37 Z1960 37),Z2862,Z4130⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
