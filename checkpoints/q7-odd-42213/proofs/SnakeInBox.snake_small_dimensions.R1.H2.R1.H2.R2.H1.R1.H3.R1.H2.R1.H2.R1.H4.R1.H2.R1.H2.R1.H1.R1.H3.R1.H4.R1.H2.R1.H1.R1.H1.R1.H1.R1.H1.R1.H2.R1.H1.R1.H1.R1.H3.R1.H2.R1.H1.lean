import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2691909 : Store4 := (node (node (node (node (node (lf 57349) (lf 797232803100295312) (lf 1108007568553951382) (lf 3342701)) (node (lf 113811198713999) (lf 12953559213) (lf 15504023779) (lf 123158724870216)) (node (lf 270233571573268492) (lf 56630687883271) (lf 7449747505) (lf 270233571573268492)) (node (lf 128104984289445) (lf 14027448519) (lf 3260675) (lf 128104984289445))) (node (node (lf 10000343173) (lf 33538661834789) (lf 53332555817045) (lf 136349106503696)) (node (lf 10403111059) (lf 1581121) (lf 1892455) (lf 136354743648356)) (node (lf 29139809902597) (lf 1035945575865442438) (lf 2023603) (lf 29139809902597)) (node (lf 4094042157) (lf 6510223433) (lf 3227941) (lf 4094042157))) (node (node (lf 10134560903) (lf 34088551858198) (lf 53332690034775) (lf 116559507521576)) (node (lf 14295408773) (lf 9445602264933595480224) (lf 128108608659657) (lf 14295408773)) (node (lf 1026915284316102788) (lf 1044949476249731208) (lf 17181909238) (lf 1026915284316102788)) (node (lf 4228259887) (lf 5704933395) (lf 3277119) (lf 4228259887))) (node (node (lf 110510650499207) (lf 16845889723) (lf 53332622934096) (lf 109963377180726)) (node (lf 963870385950048390) (lf 125908377215173) (lf 7315497005) (lf 963870385950048390)) (node (lf 100616656707719) (lf 15906513101) (lf 8255299679) (lf 100616656707719)) (node (lf 35737416622121) (lf 121510330671253) (lf 3260747) (lf 35737416622121)))) (node (node (node (lf 1106053) (lf 3959857203) (lf 6376104027) (lf 3219847)) (node (lf 6493974569610265067656) (lf 35738356244535) (lf 59380406698020) (lf 117661971955796)) (node (lf 6509830161) (lf 118211393167559) (lf 7382630448) (lf 6509830161)) (node (lf 1044928033423917192) (lf 16040714439) (lf 3350935) (lf 1044928033423917192))) (node (node (lf 11074117765) (lf 29140413874196) (lf 6510321749) (lf 1572928)) (node (lf 1220629) (lf 292768064666468384) (lf 60480052543558) (lf 1220629)) (node (lf 55528894341157) (lf 44535120437257) (lf 1859795) (lf 55528894341157)) (node (lf 7315365933) (lf 123709085573321) (lf 3211559) (lf 7315365933))) (node (node (lf 11208351879) (lf 1107989974220161190) (lf 6510338127) (lf 126455112319016)) (node (lf 1237015) (lf 46734412161093) (lf 128108608430249) (lf 1237015)) (node (lf 56628003282983) (lf 1695949) (lf 1007707) (lf 56628003282983)) (node (lf 7449468967) (lf 14698586323) (lf 3178821) (lf 7449468967))) (node (node (lf 9731907717) (lf 35738222026805) (lf 53332622835744) (lf 125356540198966)) (node (lf 10738647188) (lf 117111747289221) (lf 130307430383788) (lf 10738647188)) (node (lf 127005338427527) (lf 13758931085) (lf 8188182590) (lf 127005338427527)) (node (lf 3288703017) (lf 990909030104334484) (lf 3211601) (lf 3288703017)))) (node (node (node (lf 1089541) (lf 11289668611578937106450) (lf 4501428942933745877018) (lf 100065222246416)) (node (lf 7674638256168252833928) (lf 4362592303) (lf 130307766132901) (lf 136353669906516)) (node (lf 12953329809) (lf 118210990497927) (lf 1007667) (lf 12953329809)) (node (lf 483373) (lf 16040714383) (lf 3178765) (lf 483373))) (node (node (lf 13221798021) (lf 103366241173652) (lf 15101305051) (lf 1835104)) (node (lf 3556941829) (lf 106115691323553) (lf 128108608413863) (lf 3556941829)) (node (lf 99517413531813) (lf 43985364631560) (lf 16712130791) (lf 99517413531813)) (node (lf 12684992677) (lf 114912724066449) (lf 3326247) (lf 12684992677))) (node (node (lf 7305658333200028598407) (lf 9076653868811560468630) (lf 123710025195735) (lf 109963242962996)) (node (lf 1252047976952643590) (lf 55531042086981) (lf 136904835670185) (lf 1252047976952643590)) (node (lf 56628540203047) (lf 5436448837) (lf 17248919741) (lf 56628540203047)) (node (lf 11879702695) (lf 1744981) (lf 3162439) (lf 11879702695))) (node (node (lf 13490069641) (lf 4362575925) (lf 1153045214564942032) (lf 116561118134336)) (node (lf 12483518610) (lf 1026937276964839556) (lf 909391) (lf 12483518610)) (node (lf 1035927981531652230) (lf 6376005711) (lf 17249018049) (lf 1035927981531652230)) (node (lf 3288670225) (lf 47834326425623) (lf 3162467) (lf 3288670225)))) (node (node (node (lf 2483200005) (lf 12550856883) (lf 16846151899) (lf 117657408552976)) (node (lf 5570224147) (lf 106115691405495) (lf 1062977070778040484) (lf 125359358771296)) (node (lf 123158188531856) (lf 127007486173319) (lf 67076786634802) (lf 123158188531856)) (node (lf 1532079) (lf 6510223439) (lf 3326231) (lf 1532079))) (node (node (lf 4764803079) (lf 1499191) (lf 15101305037) (lf 98967321215016)) (node (lf 12147925139) (lf 141300197728417) (lf 9076843046387410583718) (lf 12147925139)) (node (lf 99517413499013) (lf 1044949476249747652) (lf 16577781943) (lf 99517413499013)) (node (lf 15906349229) (lf 1008921229322190992) (lf 3309867) (lf 15906349229))) (node (node (lf 40134926016521) (lf 4228341811) (lf 1843297) (lf 125356405981236)) (node (lf 14429642887) (lf 11953940561512800755716) (lf 1117020815994978472) (lf 14429642887)) (node (lf 10847144912193109417990) (lf 7315497029) (lf 140754267504828) (lf 10847144912193109417990)) (node (lf 16040452263) (lf 50583239802900) (lf 3342663) (lf 16040452263))) (node (node (lf 9887797121270329483268) (lf 12953559227) (lf 1153045214430625952) (lf 126456722931776)) (node (lf 4093911061) (lf 56630687899719) (lf 131407143362735) (lf 4093911061)) (node (lf 26391030841380) (lf 5302181903) (lf 3187075) (lf 26391030841380)) (node (lf 106114751783057) (lf 47834259308566) (lf 3342691) (lf 106114751783057))))) (node (node (node (node (lf 155653) (lf 864788446912544912) (lf 1108003719927611542) (lf 3285391)) (node (lf 113261375783055) (lf 12685058221) (lf 1876069) (lf 125357748158536)) (node (lf 414364152811913228) (lf 12027664488512367419398) (lf 7315529777) (lf 414364152811913228)) (node (lf 128104447385737) (lf 14966989007) (lf 3293443) (lf 128104447385737))) (node (node (lf 11074084997) (lf 33538661720085) (lf 6510321755) (lf 1376296)) (node (lf 12013723795) (lf 35738356162593) (lf 61029808365639) (lf 136354877866086)) (node (lf 55528894308389) (lf 1646665) (lf 2056419) (lf 55528894308389)) (node (lf 7315267629) (lf 5436416017) (lf 3309861) (lf 7315267629))) (node (node (lf 11208302727) (lf 30239925518358) (lf 6510338139) (lf 117659019165736)) (node (lf 14295670933) (lf 1153027620231053472) (lf 128108608659625) (lf 14295670933)) (node (lf 1026919682631049348) (lf 647245) (lf 16712122600) (lf 1026919682631049348)) (node (lf 7449485359) (lf 6107619411) (lf 3309887) (lf 7449485359))) (node (node (lf 11342520455) (lf 12550824091) (lf 436900847076114464) (lf 116560447045686)) (node (lf 10805764245) (lf 117111478853765) (lf 1639370194458083372) (lf 10805764245)) (node (lf 127005875314855) (lf 14027432077) (lf 8255168575) (lf 127005875314855)) (node (lf 3288719401) (lf 120960574963908) (lf 3293515) (lf 3288719401)))) (node (node (node (lf 1204357) (lf 3557187603) (lf 6241869907) (lf 1179664)) (node (lf 7674638247921714299016) (lf 4362592315) (lf 55531914428452) (lf 123159530176596)) (node (lf 6510092321) (lf 127007486189767) (lf 7248412720) (lf 6510092321)) (node (lf 1044931881915957384) (lf 13893165199) (lf 3178761) (lf 1044931881915957384))) (node (node (lf 13221601413) (lf 32988905898004) (lf 6510321741) (lf 1638472)) (node (lf 3556941843) (lf 35738289045536) (lf 60480052543526) (lf 3556941843)) (node (lf 55528894275589) (lf 43985364631620) (lf 1859763) (lf 55528894275589)) (node (lf 7315234829) (lf 114912858284177) (lf 3227943) (lf 7315234829))) (node (node (lf 11208417415) (lf 1107989974220161174) (lf 6376087639) (lf 136350717116456)) (node (lf 47832446984211) (lf 55530505183301) (lf 136904835899593) (lf 47832446984211)) (node (lf 30239321546759) (lf 1794253) (lf 1007675) (lf 30239321546759)) (node (lf 4228243471) (lf 14295916691) (lf 3227973) (lf 4228243471))) (node (node (lf 11342520453) (lf 4362575931) (lf 53332488618016) (lf 126456051843126)) (node (lf 10067542152) (lf 125908377182341) (lf 1957999) (lf 10067542152)) (node (lf 127005875298439) (lf 15906480269) (lf 8188051518) (lf 127005875298439)) (node (lf 4362477613) (lf 120960574849172) (lf 3277149) (lf 4362477613)))) (node (node (node (lf 1409359877) (lf 12282405043) (lf 14967087323) (lf 105562780467216)) (node (lf 1543675923) (lf 4228341815) (lf 128108474179749) (lf 123159664394326)) (node (lf 15100813457) (lf 127007083520135) (lf 811091) (lf 15100813457)) (node (lf 163831125229612) (lf 1712209) (lf 3211543) (lf 163831125229612))) (node (node (lf 1105927) (lf 99517749035156) (lf 14832853205) (lf 1867876)) (node (lf 5704425477) (lf 141300197744817) (lf 9076870068535266394310) (lf 5704425477)) (node (lf 99517145063557) (lf 43985364615176) (lf 16712130775) (lf 99517145063557)) (node (lf 11611185293) (lf 123709085556881) (lf 3162411) (lf 11611185293))) (node (node (lf 1122313) (lf 1531963) (lf 123710025162959) (lf 116560312827956)) (node (lf 12282159251) (lf 46734412128261) (lf 1117020816129425576) (lf 12282159251)) (node (lf 56628540137479) (lf 6241787981) (lf 17248788669) (lf 56628540137479)) (node (lf 12819243183) (lf 51132995625029) (lf 3211591) (lf 12819243183))) (node (node (lf 110512261177481) (lf 4362575917) (lf 1013431976714698912) (lf 117660629778496)) (node (lf 14631002258) (lf 1630279) (lf 909359) (lf 14631002258)) (node (lf 1384489) (lf 7449747535) (lf 17248821441) (lf 1384489)) (node (lf 4362477585) (lf 52232641372183) (lf 3195235) (lf 4362477585)))) (node (node (node (lf 4630683653) (lf 12282388627) (lf 14967070875) (lf 123154966773776)) (node (lf 10134659219) (lf 106115691372719) (lf 1044961022799544484) (lf 126458870415456)) (node (lf 1351717) (lf 127008023044231) (lf 2056439) (lf 1351717)) (node (lf 12483674284) (lf 53331750395977) (lf 3211553) (lf 12483674284))) (node (node (lf 2617434119) (lf 30239992635415) (lf 14832804045) (lf 100066832859176)) (node (lf 14295408787) (lf 869299194305052832) (lf 9076870068535266164902) (lf 14295408787)) (node (lf 125906229502117) (lf 936859236700815496) (lf 16577650871) (lf 125906229502117)) (node (lf 15906218125) (lf 1728595) (lf 3326251) (lf 15906218125))) (node (node (lf 9740205138888510980100) (lf 12819341499) (lf 53332690051105) (lf 126455917625396)) (node (lf 14429905047) (lf 11953940565911115702276) (lf 1941613) (lf 14429905047)) (node (lf 100617059377319) (lf 7315628109) (lf 140754267373756) (lf 100617059377319)) (node (lf 12819226767) (lf 46734747664404) (lf 3162443) (lf 12819226767))) (node (node (lf 112161729912964) (lf 12685107381) (lf 1859683) (lf 136352327729216)) (node (lf 6241394709) (lf 47833655336967) (lf 16040902862) (lf 6241394709)) (node (lf 22542538801160) (lf 7449862223) (lf 3195139) (lf 22542538801160)) (node (lf 106114751766697) (lf 51682885550102) (lf 3178861) (lf 106114751766697))))) (node (node (node (node (lf 155655) (lf 1466419) (lf 1108007568553853078) (lf 3252619)) (node (lf 44532435656713) (lf 864795044787683500) (lf 55531981545509) (lf 126457259802696)) (node (lf 1318945) (lf 12027736546106405347334) (lf 7382859856) (lf 1318945)) (node (lf 792726454291169416) (lf 16040730831) (lf 3318163) (lf 792726454291169416))) (node (node (lf 13221568645) (lf 32988906012708) (lf 6241869909) (lf 1474612)) (node (lf 12013756563) (lf 35738289143856) (lf 56631493189671) (lf 12013756563)) (node (lf 55528088969221) (lf 44535120453701) (lf 2056403) (lf 55528088969221)) (node (lf 4094009381) (lf 6510223377) (lf 3326245) (lf 4094009381))) (node (node (lf 13355786375) (lf 34088551759894) (lf 53332690001999) (lf 123156577386536)) (node (lf 117110136283269) (lf 1153027620096835744) (lf 136904835915977) (lf 117110136283269)) (node (lf 1368103) (lf 745551) (lf 17181909224) (lf 1368103)) (node (lf 4228243495) (lf 5839151123) (lf 3326271) (lf 4228243495))) (node (node (lf 13490004103) (lf 9224227824150620029082) (lf 53332622934048) (lf 117659958689846)) (node (lf 87970997764232) (lf 125907571875973) (lf 15906676941) (lf 87970997764232)) (node (lf 127004935774343) (lf 14832738501) (lf 7449862207) (lf 127004935774343)) (node (lf 4362477615) (lf 120960574963860) (lf 3342667) (lf 4362477615)))) (node (node (node (lf 1204359) (lf 3959873587) (lf 8255152219) (lf 92368640737296)) (node (lf 7674638256168252850316) (lf 35738356211759) (lf 59380406452260) (lf 125358553464916)) (node (lf 53330676293649) (lf 113812943986823) (lf 1007715) (lf 53330676293649)) (node (lf 1044931881915941000) (lf 16040845519) (lf 3293449) (lf 1044931881915941000))) (node (node (lf 11074183301) (lf 99517816152213) (lf 6241820749) (lf 1736788)) (node (lf 5704425491) (lf 35738154827808) (lf 56631426072614) (lf 5704425491)) (node (lf 10773348923201055662084) (lf 360328107062231048) (lf 1728691) (lf 10773348923201055662084)) (node (lf 11879686309) (lf 123709085573265) (lf 3260711) (lf 11879686309))) (node (node (lf 13355901063) (lf 1107986125593821334) (lf 6376054863) (lf 100067638165556)) (node (lf 47832446984199) (lf 55531042054213) (lf 136904835899561) (lf 47832446984199)) (node (lf 56628540153895) (lf 1794255) (lf 2056411) (lf 56628540153895)) (node (lf 7449600047) (lf 14698602707) (lf 3293509) (lf 7449600047))) (node (node (lf 13490004101) (lf 4094124085) (lf 123710025212065) (lf 136351656640566)) (node (lf 10738647176) (lf 954875284611965060) (lf 909415) (lf 10738647176)) (node (lf 819750800968704134) (lf 1695823) (lf 7382745150) (lf 819750800968704134)) (node (lf 35737416572945) (lf 1761367) (lf 3211615) (lf 35737416572945)))) (node (node (node (lf 2483101701) (lf 12550840499) (lf 14832853147) (lf 109960827043856)) (node (lf 1812127763) (lf 4228309039) (lf 130307497435301) (lf 125358687682646)) (node (lf 15101075617) (lf 127008023109831) (lf 811059) (lf 15101075617)) (node (lf 1433773) (lf 53331750412361) (lf 3277079) (lf 1433773))) (node (node (lf 1543577607) (lf 846776247694688404) (lf 123709890928845) (lf 1884262)) (node (lf 5704687637) (lf 141300197744801) (lf 9076870068535266394278) (lf 5704687637)) (node (lf 125906229469349) (lf 114912455614601) (lf 16712130743) (lf 125906229469349)) (node (lf 15906218149) (lf 123709085524113) (lf 3195179) (lf 15906218149))) (node (node (lf 40134925950983) (lf 4228358203) (lf 123160269373646) (lf 117659824472116)) (node (lf 14429642899) (lf 55531042021381) (lf 1049465172316979368) (lf 14429642899)) (node (lf 10846928735012546469894) (lf 7315529805) (lf 15906611389) (lf 10846928735012546469894)) (node (lf 16040468655) (lf 51132995510293) (lf 3227975) (lf 16040468655))) (node (node (lf 13490266249) (lf 4094074925) (lf 1153045214564941984) (lf 123158187999296)) (node (lf 14631256219) (lf 47834058006599) (lf 7449927759) (lf 14631256219)) (node (lf 26940786663461) (lf 6375989319) (lf 141303889002688) (lf 26940786663461)) (node (lf 106114751783081) (lf 51682885648454) (lf 3228003) (lf 106114751783081)))) (node (node (node (lf 4630814725) (lf 837769598330101906) (lf 9224371956933029675162) (lf 125353990062096)) (node (lf 10403094675) (lf 105565935583406) (lf 1062975421309026468) (lf 136354475212896)) (node (lf 29140078370853) (lf 963883583378350214) (lf 2023651) (lf 29140078370853)) (node (lf 1417261) (lf 5436448841) (lf 3178789) (lf 1417261))) (node (node (lf 4764917767) (lf 34638307581975) (lf 1008927827197329612) (lf 105564391079976)) (node (lf 117110136283283) (lf 1153027620231151792) (lf 9076870067985174806694) (lf 117110136283283)) (node (lf 125906229436549) (lf 1044945627757707400) (lf 2039929) (lf 125906229436549)) (node (lf 1433647) (lf 5839167571) (lf 3227955) (lf 1433647))) (node (node (lf 9731907719) (lf 12685107355) (lf 53332689952801) (lf 136351522422836)) (node (lf 118209782145171) (lf 117111747322053) (lf 7315693645) (lf 118209782145171)) (node (lf 96218610196615) (lf 14027432133) (lf 137454792966332) (lf 96218610196615)) (node (lf 16040583343) (lf 414377900465750036) (lf 3195211) (lf 16040583343))) (node (node (lf 96216999387271) (lf 106115557138605) (lf 6913040483) (lf 116561655005256)) (node (lf 6241624097) (lf 56629748359175) (lf 16040706222) (lf 6241624097)) (node (lf 26391030841352) (lf 7449731087) (lf 3227907) (lf 26391030841352)) (node (lf 106114751766673) (lf 1108007568553951430) (lf 3195245) (lf 106114751766673))))) (node (node (node (node (lf 141838207991812) (lf 3691421747) (lf 9076798001593970114710) (lf 3187075)) (node (lf 114910844690577) (lf 1564735) (lf 59380406698052) (lf 136352864600136)) (node (lf 4362346513) (lf 12027736550504854511622) (lf 7382859824) (lf 4362346513)) (node (lf 8560081976655523119240) (lf 14966972615) (lf 3326211) (lf 8560081976655523119240))) (node (node (lf 10000375941) (lf 32988906012692) (lf 53332555767885) (lf 1490998)) (node (lf 7748434236364146507923) (lf 35738289143840) (lf 61029808136231) (lf 7748434236364146507923)) (node (lf 29140078338053) (lf 40136939708425) (lf 2056371) (lf 29140078338053)) (node (lf 7315234853) (lf 101553310987325458780586000) (lf 3162407) (lf 7315234853))) (node (node (lf 10134610055) (lf 855784546461073558) (lf 6510338135) (lf 125355600674856)) (node (lf 954862087049461892) (lf 1613893) (lf 136904835915945) (lf 954862087049461892)) (node (lf 30239724216359) (lf 181425459019852) (lf 2056315) (lf 30239724216359)) (node (lf 3154436111) (lf 14430150867) (lf 3350935) (lf 3154436111))) (node (node (lf 110512261111943) (lf 1548349) (lf 436900847076114464) (lf 123157516910646)) (node (lf 87970997764232) (lf 125908377247941) (lf 15906676909) (lf 87970997764232)) (node (lf 127005875364007) (lf 15906480325) (lf 8188182622) (lf 127005875364007)) (node (lf 35737416605737) (lf 117112082825364) (lf 3178833) (lf 35737416605737)))) (node (node (node (lf 9798992004) (lf 3691405331) (lf 6376087635) (lf 98965710602256)) (node (lf 7674638256168252850312) (lf 4362592311) (lf 130307766132933) (lf 126458065109076)) (node (lf 1297089473536073744) (lf 127008023060679) (lf 1007699) (lf 1297089473536073744)) (node (lf 385069) (lf 14966972559) (lf 3326217) (lf 385069))) (node (node (lf 13221666949) (lf 103366241173668) (lf 12839366271999406669900) (lf 1753174)) (node (lf 46732801122323) (lf 141300197744829) (lf 60480052314150) (lf 46732801122323)) (node (lf 10773348927599370608644) (lf 40136872591368) (lf 1126035161941164210) (lf 10773348927599370608644)) (node (lf 15906250925) (lf 123709085556937) (lf 3309863) (lf 15906250925))) (node (node (lf 13356032135) (lf 1107989974220062870) (lf 12913153249393756520526) (lf 105565196386356)) (node (lf 1252030384766599174) (lf 46734143692805) (lf 128108474212521) (lf 1252030384766599174)) (node (lf 56627600613383) (lf 14631420108) (lf 2056379) (lf 56627600613383)) (node (lf 4058562945784431820814) (lf 14430134419) (lf 3342661) (lf 4058562945784431820814))) (node (node (lf 11342585993) (lf 35738221977645) (lf 141302345490593) (lf 109964048269376)) (node (lf 10738630792) (lf 1026932878649892996) (lf 7449927759) (lf 10738630792)) (node (lf 1035923583082487942) (lf 5436465223) (lf 17249018081) (lf 1035923583082487942)) (node (lf 4362477609) (lf 52232641470487) (lf 3318163) (lf 4362477609)))) (node (node (node (lf 4630585349) (lf 12148170899) (lf 14967070931) (lf 116557896908816)) (node (lf 3422740499) (lf 11732417495893935570990) (lf 1062977070778040516) (lf 126458199326806)) (node (lf 123708011454609) (lf 118211393151111) (lf 679987) (lf 123708011454609)) (node (lf 1532077) (lf 5436465225) (lf 3293463) (lf 1532077))) (node (node (lf 2617319431) (lf 103366241058964) (lf 15101305045) (lf 2031736)) (node (lf 46732801122309) (lf 106115557105825) (lf 8781695141208057757862) (lf 46732801122309)) (node (lf 125905424130181) (lf 128106595131529) (lf 16577781975) (lf 125905424130181)) (node (lf 12684992653) (lf 941365585509941392) (lf 3244331) (lf 12684992653))) (node (node (lf 40134925950981) (lf 4094124083) (lf 122610177982670) (lf 123157382692916)) (node (lf 12282159239) (lf 11953868503918762827780) (lf 1117020816129196200) (lf 12282159239)) (node (lf 10847144907794660253702) (lf 6241755205) (lf 140754267504860) (lf 10847144907794660253702)) (node (lf 12819226791) (lf 50583239802948) (lf 3293511) (lf 12819226791))) (node (node (lf 7379454313395251101828) (lf 106115557187765) (lf 1153045214564843680) (lf 125357211287616)) (node (lf 4093911067) (lf 56630151028807) (lf 7449927727) (lf 4093911067)) (node (lf 22542605918217) (lf 7449731143) (lf 3162371) (lf 22542605918217)) (node (lf 97318524493969) (lf 51682885648406) (lf 3309923) (lf 97318524493969)))) (node (node (node (lf 9463472261) (lf 1482805) (lf 1810525) (lf 126453501706256)) (node (lf 12013707411) (lf 105015844192430) (lf 1062977070777794724) (lf 126459138850916)) (node (lf 55528357437477) (lf 1035941177416278150) (lf 2023635) (lf 55528357437477)) (node (lf 3288703013) (lf 6510223437) (lf 3195173) (lf 3288703013))) (node (node (lf 4765048839) (lf 34088551858214) (lf 1826911) (lf 109962437656616)) (node (lf 12147925125) (lf 1153027620231151776) (lf 136904835916005) (lf 12147925125)) (node (lf 810742502202318980) (lf 1044949476249747592) (lf 140754200477928) (lf 810742502202318980)) (node (lf 3288719399) (lf 6107603027) (lf 3309875) (lf 3288719399))) (node (node (lf 92918464454791) (lf 12819325083) (lf 53332555735073) (lf 105565330604086)) (node (lf 118209782145159) (lf 125907840344261) (lf 7315693613) (lf 118209782145159)) (node (lf 127005338443943) (lf 14832771277) (lf 140753327849660) (lf 127005338443943)) (node (lf 1450033) (lf 50583239688212) (lf 3244363) (lf 1450033))) (node (node (lf 113809185431687) (lf 12953559221) (lf 194620404039779) (lf 117661166649416)) (node (lf 6241624085) (lf 56630687948871) (lf 7449976913) (lf 6241624085)) (node (lf 26391030824968) (lf 4058707078566841466894) (lf 3252619) (lf 26391030824968)) (node (lf 106114751733905) (lf 999917328870719638) (lf 3309933) (lf 106114751733905))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfd2352c2f907e9 0x93a353c2ff088a 0x92a123c2470a42 0xef41fb424f8426) (w 0x1aae287856a8d53 0x64c14a8147047d 0x15fc2ce85b7025a 0x1c2bb857d0af2)) (q (w 0x148429584b48d5b 0x1ac627685688d5f 0xd3c03d807f0115 0x27604e80f08117) (w 0xfda359c5110481 0x14941f246b58a2e 0x81c12046b78aae 0x1aee1de83d88d73))) (q (q (w 0xffe1ff851f0809 0xf9a202c4530612 0x16b235ec0c505c6 0x15bc33a45ad8c06) (w 0x146c2ab46bf8ae2 0x1b0e23e84a88d83 0x1512362c0c307c9 0x18242ee46c789a2)) (q (w 0x1b2e08a86308d93 0xef41fa46cd81da 0x1b4636686748d9f 0x1b44369c1150c51) (w 0xc4402846d181da 0x1b5e289848a8dab 0x12e236cc4cf092d 0xc3c20146db861e)))) (q (q (q (w 0x1b7e00982288dbb 0xfd4370c50f0acd 0x1b9616e83e28dc7 0xffa373c3bd07b5) (w 0xa3c2b546e98622 0x1bb629082308dd7 0x8a2377c1fb0335 0x5400986f1840e)) (q (w 0x72c0e3823e8de7 0x72e14782aa838f 0x194237ac5110acd 0x150a37bc67d0186) (w 0x16142cb46f98a6a 0x165e27685088b0b 0xd1c2dc85ef0bc5 0x14cc2a046fb8326))) (q (q (w 0x1bfe29a85408dfb 0xde61bc837d0dc5 0x92a1bec311001d 0x9fc2ad46e3850e) (w 0x64c2c485ba8e03 0x1c0e29985428b77 0x91a382c3c707c9 0x1454245470782c2)) (q (w 0x1c2e17983f48e13 0x15b2386c54f0335 0xd7419f470f89da 0x16242cc4711867a) (w 0x1c4e0d6819a8b33 0x193a38ac21b001d 0x19ca38bc657022a 0x100a38cc693022a))))) (q (q (q (q (w 0x11f4245471b8a5a 0x11be237855a8e3b 0x1ba238fc4db0abd 0x15242b546e988a2) (w 0x147c296824c8e43 0x1c96288856a8e47 0xf6a20ec54d0839 0x16e40c947278a2e)) (q (w 0x13240b2818a8b73 0xc4c38a824c8e53 0x15b238ac1630a72 0x4c40c6472b89d6) (w 0x7d40c5472d83f6 0x854070819b0096 0x3a051c72d0146 0x1cbe06c872d81aa))) (q (q (w 0x8aa398c53b0499 0xa3c15347338246 0x1cde10382268e6b 0x8fa39cc07101cd) (w 0x74415d473b851e 0x81c39d473d83ae 0x1d06170849a8e7f 0x89a3a1c44707e9)) (q (w 0x14c42a147458a2e 0x144437544b18962 0x1d26223873b0e8f 0x16dc3a5c6050af9) (w 0xa0c0cd474d800e 0x1d2c2ef474f84f6 0x5ea3a5c347000e 0x81c1124751803a)))) (q (q (q (w 0x1d5630285de8ea7 0x11aa3abc2130465 0x139424b47598852 0x1d7627284988eb7) (w 0xaaa3afc207047d 0x48c24547618216 0x161e2c485868ec7 0x16261eb8513090d)) (q (w 0x1d96223810b08c9 0x66a3b3c12302f1 0x153429747698432 0x1db605a83d88ed7) (w 0x48c246476f8852 0x19dc166866e8ee3 0x1dd61d284688ee7 0x1a3bbc2cd07ad))) (q (q (w 0xf622bec57f0afa 0x18ba2bfc2290a2e 0xb3432c4779888e 0xb34330477b8ca2) (w 0x1da4125477d8cd2 0x84c117476982ce 0x1e061d083308eff 0x1dfa3a6c74d0325)) (q (w 0x16dc0c947838276 0x177e2ef83468b6f 0xf7a3c2c3a108d5 0x7bc3b347878852) (w 0x1e2e21487848f13 0x8c23c6c02d0461 0x29410e478f8362 0x10fc2148460814b)))))) (q (q (q (q (q (w 0xe841d28614843b 0x1e4e27384988f23 0x1192399c2710e65 0x109c1eb47958852) (w 0x15e42bb80068f2f 0x15e621486ba8aef 0xfea3ccc42907b1 0x81c121479b8192)) (q (w 0x1e7e175849a8f3b 0xfaa3d0c43f0801 0x111c32147a385d6 0x1e2e085878a8f4b) (w 0x15e23b2c4290ec9 0x4140744579816a 0x1ea61e384008f4f 0x17b61a386c90bd9))) (q (q (w 0x159a364c07501dd 0xf1c1f347ab89e6 0x1ebe08282a68f5b 0x8a43d8c5150911) (w 0xfe428984a88f67 0x149c0d6822e8f6b 0x159a3dbc1af0ab2 0x65c14e47b989da)) (q (w 0x114c1fe47bb832a 0x84c3c6877e8f7b 0xf3422883fc8f1b 0x3741e784028f7f) (w 0x1b5c1ed47c18a76 0x1dcc1ed47c3859a 0x8540a0822e8f8b 0x13c12647c7832e)))) (q (q (q (w 0xe2427e47c9809a 0x13d427b86fa8f97 0x13de28984ac89eb 0x150a3e6c4810969) (w 0x75c0b747cf898a 0x1f4602180ec82df 0x93412587c902dd 0x12b20b7c0db0806)) (q (w 0x13b425447d388fa 0x1f5e27685068fab 0x11e23ecc50d0951 0x15623edc439075e) (w 0xbcc25e47dd89b6 0x3a23f0c4eb0fbf 0x150a3f1c0ed0042 0x1f9e29887e5897e))) (q (q (w 0x1643f4c3a30665 0x1fb60e882c28fd7 0x66a27bc4f707f1 0x8c11b47ef8532) (w 0x13b434747f18042 0x1fd617c83f88fe7 0x12e2389c1d30e25 0x85438947f7808a)) (q (w 0x1fe61628231046e 0x8ba3fdc0c307cd 0xf1c3fd47fd8a56 0x20061b084788fff) (w 0x1a1b5c36b00f5 0x16419945878b0e 0xa6c3f682489007 0x201e0b5824c900b))))) (q (q (q (q (w 0x8ca404c25b0539 0x75c126480b827a 0x165a406c213049e 0x11f425545978746) (w 0x204629c824e901f 0x2026127880d1011 0x8ca409c313067d 0x24070478f8f1e)) (q (w 0xa1c12348158016 0x20662b68817828a 0x8c240dc1d1048d 0x157a404c2131012) (w 0xbe4257481d836a 0xf9c1708140903f 0x7c430b48218466 0x10c02480889047))) (q (q (w 0x209621b83e48093 0x209e14082790335 0x206e14d881b0585 0xb641a387550b95) (w 0x155c291849c8eab 0x9fc3fc82be9053 0xa40d981408ff3 0x29613180a48367)) (q (w 0x1f3a033c0670e51 0xa0c3db42638a62 0x1da629c87688e53 0x1a1bcc44d06f1) (w 0x15ec00345838b06 0x1e2c080068af7 0x64a2c0c5b30325 0x16f410841938b6a)))) (q (q (q (w 0x8462df82108b67 0xd1a2dac5db068d 0x17841a345bd8bba 0x176e2f183468b7f) (w 0x11fa1a3c5e5068d 0x17e423f45dd8bea 0x178e2f9847e8bc3 0x11fa2f2c5f708fd)) (q (w 0x181c2d3447f8be2 0x174630385d08b4f 0x16d22c0c6070b01 0x181c23f45b58c0e) (w 0x167e304859e88ff 0x15ea2f8c6090bf9 0x18240c9457b8c12 0x16f630485bc8327))) (q (q (w 0x16822f1c6090bc5 0x18142d545a18c0a 0x172e30285ca8b57 0x16ca2eac6050ba9) (w 0x18142ee45b38c0a 0x1e30180068bbb 0x16322dfc6030b7d 0x17bc2e6458d8bde)) (q (w 0x175e2f785d68b9b 0x176a2c1c5ef0b05 0x171c2e245db8bde 0x16962e385a48b8b) (w 0x163a2d8c5c70b61 0x1da4123458f8b8e 0x5be29d816e8b8f 0x28a045c0090115))))))) (q (q (q (q (q (q (w 0x48c3d940a38426 0x35c069800e8bdf 0x48c38482248be7 0xf2c171800e8beb) (w 0x17de21b83e507d6 0x48410582090e99 0x8922fcc22b044e 0x14e425c45fd8f62)) (q (w 0x203a302c1630c07 0x156a303c4ed1032 0x1494304c4e90372 0x1adc1f283eb06ce) (w 0x74c1014709886e 0x1da613882ac8407 0x3a3d8c0b507b5 0x1ede05d87b38182))) (q (q (w 0xaaa3e7c4ed0cb5 0x4cc119481983e6 0x155a416c2131057 0xf2c007482f8c12) (w 0xd9c41748318d8a 0xe8c285483387c6 0x7e40fe87ee906b 0xb0a3f7c2c5057e)) (q (w 0x209c0fc88378536 0xb1c1f448398fde 0x37c024824c9077 0x13ac2b4483d8a76) (w 0x20fe2918547097a 0x21060e981db0111 0x854421c02d045d 0x74c0cd87c78f8e)))) (q (q (q (w 0x1fe416282bf0e52 0x211e1d08332908b 0x8dc424c11b0915 0xf7c1eb80a90a26) (w 0x21360da84e89097 0x1c32393c727044d 0x1c362af855b035e 0x213e0a4814f0e99)) (q (w 0x502422c27f1089 0x8bc118802d036a 0x21462af855b0a4e 0x8c2429c2a10ae9) (w 0x66a3e3c2150f8e 0x12aa0fec1fd03f2 0x215623e84ed029a 0xd1a42bc4430e41))) (q (q (w 0x100a42cc399073e 0x534407485b8a4a 0x217e0f782ac90bb 0x21862ed85ff09c5) (w 0x1192431c20f0481 0x108621088658886 0x219e242815902f1 0x156a434c05302fd)) (q (w 0x108c432486b8a9e 0x502436c85910cb 0xda403d486f835a 0x21c601882ee86d3) (w 0x12b2439c43f0ad5 0xc3419d4875829a 0x1b9621d86e490ef 0x1f5243cc0c507c9))))) (q (q (q (q (w 0x144411f47d588fa 0x21f60a5824290f7 0x11aa43fc54b052d 0xf92440c429073e) (w 0x70c2b448838152 0x70c2b648858382 0x21ec44248878382 0x123243dc1c1037e)) (q (w 0xc3c1fe48898036 0x161c2e7488b8a6e 0x8c2446c01b05ae 0x1454256488f8426) (w 0x7040df82449123 0x22560e0823e9127 0x223a44bc03d0959 0xec44b489984fe))) (q (q (w 0x226e1a882d6912f 0x1dfa444c1251111 0x152c2b5489d84fe 0x12ca450c28b113f) (w 0xdcc2b348a3861e 0x3a452c44908d2 0xf1c36e48a78062 0x22ae29d824e9153)) (q (w 0x1622456c43f07fd 0x22b2457c35106aa 0x22c606488ad85e6 0x16e2459c54b0ad1) (w 0x208245ac1e103ce 0x1af410b80bd0f1e 0xc4406f84029043 0xefc1eb48b78a76)))) (q (q (q (w 0x1d1e3a382409173 0x222a45dc14d02f5 0xbcc1ff488b878e 0x115245fc0c9117b) (w 0xc3c19f48c18692 0xf9c1b282ee9187 0x2c05e88c587ca 0x112422185da8017)) (q (w 0x112422185de918f 0x101c29484b89193 0x233618783fe9197 0x233e38882f10679) (w 0x5b23a3c28f0e8d 0x234625c84b303b2 0x234e19f87110771 0x235619f80250671))) (q (q (w 0x8c219cc2f10671 0x13b431a48439086 0x203c0ba850691af 0xf3c00748d98912) (w 0x11f427688d891b7 0x23761c284fc91b3 0x8fa46fc36705dd 0x54c12148e182a2)) (q (w 0xdcc1b784a882a7 0x239617e815491c7 0x239e0038595019d 0x234047801f00f5) (w 0x2360858794803f 0x1502474c3a908ed 0x19400748eb8ade 0x1b405f80ee91db)))))) (q (q (q (q (q (w 0x23c62b987f891df 0x23aa236c46d08dd 0x10dc1f5446f8a6a 0x31c006807691e7) (w 0x23d63f180e901da 0xb142af81af0401 0x201e29c880691ef 0xc7a47cc8170ad1)) (q (w 0x10042018453008a 0x1fde02187f691f7 0x23f6126804301d5 0x11a247fc0db0801) (w 0x15c42a049018742 0x36c39184029207 0x241e2658542920b 0x1004484c387063d))) (q (q (w 0x14cc1e784031217 0x17406c80ec921b 0xc42498140921f 0x3a402080ee9223) (w 0x15dc2e482d88083 0x24563c781409227 0xddc18249178466 0x13cc2a586fa9233)) (q (w 0xfd42b6856b06ee 0x12cc25884b49237 0x247e2408498923b 0x2472490c3c70805) (w 0x247629884bf0902 0x159a491c5710df9 0xde41bf492589e2 0xf8a1bcc4f105ea)))) (q (q (q (w 0x1e3c488437f878e 0x24a6166848a924f 0x20e2495c2e107c5 0x37c4904117822e) (w 0x24b616683de9073 0x103e204840f07b1 0xf92497c28f0481 0xc7a498c3e3005e)) (q (w 0x7bc0e549338902 0x8c410b88a6926b 0xfa61f488a7846e 0x1cd2373c0b50dcd) (w 0x8da39ac2710216 0x14dc4514937826a 0x24ee05a82269273 0x100a070c3ed01c1))) (q (q (w 0x6d409f493d8a6e 0x24fe03a80ea836b 0xf9a36ec5370db9 0x235419c494185c2) (w 0x250e06480ea8673 0x100a4a2c3ad08ed 0x10024a3c401070e 0x9c449d49498a66)) (q (w 0x252e10385189277 0xf9a4a6c43b0e09 0xaaa4a7c3e506ca 0x134200495183da) (w 0xc5c1ff495387fa 0x14cc1e38952862f 0x255e025840292ab 0x1c224acc5310a81))))) (q (q (q (q (w 0x974078495b8186 0x147c247853e81e3 0x1d2229fc6b711e6 0x9c411346b7829a) (w 0x2576189833c8e93 0x257e08a857308e9 0x258628d852512a5 0xcea400c8010abd)) (q (w 0xfaa4b1c3af05be 0x259e061896585c2 0x2e410b83cf014d 0x1ba41a7496981aa) (w 0x36418b46e9880a 0xc444b186e8862f 0x2502374c06501b2 0x120424d49418796))) (q (q (w 0x1076228841c92c7 0xa924b5c5730e01 0x14942ab496d851e 0x25be1ae836107c6) (w 0x24ba4b8c06d0675 0x131c2a1492f840e 0x25ce0f78508898f 0x1d824bac3cf0db9)) (q (w 0x42c3b44977851e 0xc2e185833e92f3 0xcea4bdc10b054d 0x3641ff80650706) (w 0x25fe01280ee92fb 0x23024c0c0c30e09 0xa1c12848c18696 0x26161e684009307)))) (q (q (q (w 0x6d624d81b5092d 0x2ec4a049878a52 0x262603280ec9283 0x35c47e498b81ae) (w 0x2636209845491fb 0x9324c7c43707c5 0x30c119499182c6 0x9401780ea9327)) (q (w 0x10c0228904932b 0x14ec3d449978a76 0x266606188988f53 0x1d5a4cdc07501d9) (w 0x2fc007499d826a 0xc6c46d499f8172 0x236e29b83ff0802 0x8ba4d0c1d509f9))) (q (q (w 0x1bba4d1c135042a 0x14e412446ef83ea 0xbc1f082f0934b 0xd6c204834687c3) (w 0x22a629b88a8934f 0x26a614982950df5 0x5524d5c031027d 0x26b625484ad0392)) (q (w 0x10724d7c4810c09 0xd3a20ec431079a 0x66a1d7c3a9075e 0x156c2ab81b904b6) (w 0xb401081849363 0x147c05d83e68043 0x82c00e88e69367 0xf54113822b040e)))))))) (q (q (q (q (q (q (q (w 0x26be26189ae936b 0x334121803f07f1 0x26e61b78304936f 0x202a4ddc1ef0555) (w 0x14d448149bd817e 0x20ae062882a937f 0xfda3e6c1670f99 0x265c07646e18dc2)) (q (w 0x270e2b786fc9383 0x8ca4e2c4371301 0x13a42ac49c78a5a 0x166442c49c98872) (w 0x228e24088a29397 0xbb24e6c1090ee9 0x10fc3dc49cf86ce 0x150c290899293a3))) (q (q (w 0x45406186c893a7 0x20861e5882093ab 0x3924ebc2771345 0xc4c25c49d980c6) (w 0x17141a3431382ca 0x276e13882248b8b 0x118238fc2670e3d 0x44416149dd888e)) (q (w 0x27861c1847893bf 0x22941b7850f0e85 0x1f3629c87cc914b 0x1b824f1c39308d1) (w 0x32429583fb0fc2 0x111c29c82470492 0x1f860d784e88493 0x25d24f2c06b01dd)))) (q (q (q (w 0x10e4400497581aa 0x279e1e388249003 0x27a607682b5048d 0x25221f0c36507c1) (w 0xd7c4b74949878e 0x20e629d883892df 0x2432482c53b1209 0x15cc08b490d801a)) (q (w 0x20fe28d883e822f 0x12ea1bcc44d06f1 0x2a25bc4b70a3a 0xd4c457400b8796) (w 0x22be22386a48977 0x233a1bcc39706f1 0x1bc21cbc33d005e 0x11f43b149eb8246))) (q (q (w 0x24c44b874c8ec7 0x8a411281c104aa 0x81c3af824302f2 0x68411241c1829a) (w 0x53410381c102f2 0x5340bd82070dbe 0x14620e0c12308fa 0x4ac11446df8bc2)) (q (w 0x1d361b3855e8257 0x14843fd89271325 0x249e06185410a3e 0x27b612a8257047d) (w 0x27be018849305dd 0x27c606187fb129e 0x19124f9c2f90951 0x2176333869b10ba))))) (q (q (q (q (w 0x360068009018d 0x27d6065820f0485 0x3a24fbc19f025d 0x264a4fcc0d50172) (w 0x8da48ac0c3122a 0x27ee061813304fe 0x8c24fec77908c9 0x27fe061821704fe)) (q (w 0xb1c033871d0d35 0x46c1f389f10dde 0x1a6429682150146 0x36449b8231046e) (w 0x3c061806301d6 0x19e13f89fb13fe 0x27f2051c10508cd 0x1b1420f8067020a))) (q (q (w 0x18c07580d90082 0x8c410b852d001e 0x19e13f80c313f6 0x11d24f8c1090c15) (w 0x72428449e193c2 0x143c49249fb837e 0x14240d1886093fb 0xec06849ff8a0a)) (q (w 0xffa500c241047e 0x1bea501c04b009e 0x122c244835909be 0x14dc18787be940b) (w 0x152422585668f7f 0x1ace3598568940f 0x1bea504c5d90609 0xd3a505c44b089a)))) (q (q (q (w 0x1192506c3b3075a 0x121a507c46906a6 0xfda165c6fb0596 0x16bc0ab4a118192) (w 0x13044514a138b06 0x2856357824c9147 0x12040b184c30969 0x1a540918642942f)) (q (w 0x16dc2d581549433 0x2876226856c9437 0x12aa50fc3a10a11 0x1002510c2430a2a) (w 0x288e1e7853b01ba 0x8a21b2c3650e99 0x149c2ab474d8246 0x289e08a8478944b))) (q (q (w 0x14ac29084c90969 0x1ea606d87a89453 0x6be0dc81af0581 0x13c42b383710a09) (w 0xf6c111848c8373 0xbd41fa4a2b859a 0x6641424a2d889a 0x4a41124199832a)) (q (w 0x59418d84b8850b 0xb243a54a2f8a6e 0x9401780ee9463 0x14e44c842ed85da) (w 0xb8c06083ea9323 0x148c29582649467 0x28d606480ec84cb 0x5fa51bc539142d)))))) (q (q (q (q (q (w 0x14b43fd4a398246 0x10411888a71477 0x17541824a3d8186 0x36c1264a3f8bbe) (w 0x81c0a6823e9483 0x29161de876c9487 0x291e076809b01dd 0x1d2a524c4ed143d)) (q (w 0x4243ac4a4b819a 0x293e084846a949b 0x12ba528c533120d 0x5340be48bd917a) (w 0x295635e891494a7 0x19a37ac6f5044d 0x161c50449d593aa 0x944179879a9413))) (q (q (w 0x295e29c84bd0f37 0x26ae24c89ab092d 0xc7252cc0cb07ed 0x12c0b64a5b81ae) (w 0x10f621e855c82db 0x3aa3e8c04b0fa1 0x3b252ec0d50176 0x84c48a4a5f81b6)) (q (w 0x109421685de922b 0x1c9411f4a618afa 0x29961e3898e94c7 0x299e21b83c71261) (w 0x912534c7230801 0x6a42444a6b87e6 0x73437d4a6d834a 0x29c635586a494df)))) (q (q (q (w 0x1cea539c14d0ecd 0x1762448c14d1122 0x33427b4a758b0e 0x10fc53144f78602) (w 0x29a629d8a6894ef 0xa3c4488a6b14c5 0x13c4ab4a6b829a 0xc7e027831e92af)) (q (w 0x240253cc0c30461 0x46c1154a7b888e 0x29fe17c87d494fb 0x2772540c1230449) (w 0x48c4ed49dd8742 0x137c26e86fa93b7 0x2a163f188da9507 0x207a543c05d01d9))) (q (q (w 0xb341ed481f829a 0x47c0f3817e9513 0x49416a848a9517 0x53c18087d2824b) (w 0x2a3614588b28fa7 0x2a3e1b789fd07e9 0x2a461b884f10a11 0x2a4e2db814b0af9)) (q (w 0x16da54ac1ef0549 0x68c2824a9789e6 0x64c2d441a38a12 0xdc41ba832a9533) (w 0x2a6654c81569537 0x2a76148828b0b71 0x17e23ecc7d90d61 0xa9a54fc22b023a))))) (q (q (q (q (w 0x7b43b44aa181f6 0x2a9628684aa9547 0x11a2553c4ed0f72 0x3ec39b486d90da) (w 0x2aae06080ea9553 0x2ab650080070b29 0xf7a521c28f1485 0xb344254aaf859e)) (q (w 0x1b5e16686d69563 0x2542559c26712f5 0x145c3b74951821a 0xddc2844ab59276) (w 0xaac07e82a4956f 0xe401f817c9573 0x10942de4abb860a 0xab41398a9c957b))) (q (q (w 0x12ec26f8a0a957f 0xa442b285090a0e 0x13cc43344bb8516 0x25c2a48a070a32) (w 0x17642bd85bd0b62 0x219e01e8abb0ba6 0x176455d89b9156d 0x1aa41fa803d0b0e)) (q (w 0x3e41524ab7877a 0x32c55b4ac18556 0x3342c34ab78d52 0x96412b82a49587) (w 0x2afc1554ac58422 0x5344fa874a957f 0x96612c8210958f 0x5ec0bf81bf02b1)))) (q (q (q (w 0x2b2e01f817a9593 0x2b3613f857310a1 0x2b3e09781910421 0x2b462ae85470acd) (w 0x4bc0be818f02b1 0x18c20c7cac913ee 0x2b4e13f82c50ae6 0x5ec2a584a70ad1)) (q (w 0x27dc45a82a315ab 0x158c15242a38b46 0x12940978519034a 0xa8c0be817f158a) (w 0xdd42c18a090b46 0x128c12b8518825f 0x2a742a588b3054e 0x15a212bc1e7116a))) (q (q (w 0x168c0c742a3851e 0x2b162bd85830b52 0x52c1a382c91411 0x112c1478a6b048a) (w 0x2b5e1de83f906ea 0x27de0bd89f702f9 0x2b6600b83271225 0x228456dc8b5157d)) (q (w 0x2b7e253856c95bb 0x1bea570c4a71591 0x16c45704ae385fe 0x2b860bd834713fe) (w 0x4a613781290455 0x16c1528a8b1539 0x22d456e810701fa 0x22841a385db0b1e))))))) (q (q (q (q (q (q (w 0x92c29c86349517 0xa1c14786270426 0x2a2c1bb82ff143a 0xf41ab80c90c52) (w 0xb5435483bd07ea 0xf642128625059a 0x3a545c3bd07b6 0x2b9e0b58ae58172)) (q (w 0x128430384ed10b9 0x9344218ae68c0f 0x223e109888f0a72 0x16e41a282931235) (w 0x160c504888703d2 0x223c33380cb156e 0x2b3413f86070d36 0xef41fa803d0192))) (q (q (w 0xb3416a84830d52 0x13b455b88668c0f 0xfd4354850906ee 0x7c416682d5077a) (w 0x11e41c983b50c1e 0x195c3bd87170ae6 0x2a2c15084830c0e 0xf6c1ec8357083e)) (q (w 0x128c28c4607877a 0xd142068a07060a 0x63c083805a8e2f 0x1c5c3aa82ff15ba) (w 0x169c2e885a50b1e 0x25c2e485cf0b9a 0xf41ab891305b2 0x16ac0c7458f87ea)))) (q (q (q (w 0x17462da85df0b3a 0x16c42c380cb031d 0xc9c17c83470b4a 0x8ec4fb486785ea) (w 0x16c40c74a8b8a32 0x167623f85e10b3a 0x25c19382f90a32 0xf437588e70b1e)) (q (w 0x32c2c74ab787ea 0xfd401e83571226 0xd5c55b840d10ce 0x1aa431483f5007a) (w 0x2b7c33c458f877a 0x91c12682870a72 0x12da433c1450426 0x19e4260872b8e56))) (q (q (w 0x219c32f823d029a 0x32432786770cde 0x5141de83f505e6 0x56438b8ae290cf) (w 0x64c2d485b70b66 0x29ac48c856c82b3 0x22d42eb8159051e 0x6fc43388a103ce)) (q (w 0x5c00e817f02f6 0xd5c2c78003059e 0x1aa41de83f5007a 0x146420685d082b3) (w 0x163e56280970b3a 0x17842d1840d1515 0x14642eb85e48b3b 0xd161a2840d060a))))) (q (q (q (q (w 0xbe40a687511225 0xbd43a545b395b2 0x5641ed45d1859e 0x56630383bd07b2) (w 0x14642d284a513ed 0xb6404b840d0b9e 0xf41ab89130eaa 0x2b840f883a68e2f)) (q (w 0x16d42f3875182fe 0x740bd84a7140e 0x1aa401e83570e2e 0xef41fa82ff05f2) (w 0x14642518a068bcf 0x2b643aa8097081a 0xbe417f85e7002e 0xef41fa803d06ae))) (q (q (w 0x16940c7440d8d52 0xb642e485cf0b4e 0x7a427185048947 0x175c18289b906ee) (w 0x2b242d485af0be2 0x128e251801d02fe 0x128c16782f50b1d 0x128e01e8357077a)) (q (w 0x9fc333888f0d35 0x14642a3862512d6 0xb6404b85c908fe 0x128c00b832715b2) (w 0xd5c20f80c9081a 0x1aa41de83f5007a 0x28fc1bb8a1c881b 0x5ec11e823b068a)))) (q (q (q (w 0x16cc56c8913003a 0xd161ab803d0196 0x17442c385830b39 0x16cc56c83bd059e) (w 0x11fe1ab803d0196 0xd12251c1e91235 0xef41fa840d08fe 0x15cc16243458d52)) (q (w 0xd140ac440d84fe 0x181c1de83d907b6 0xbfc0a486fa82b3 0xf642148158868b) (w 0x205c3874159877a 0x5ac25c447f954e 0xa6414d819a8b1f 0x29822d3c24b0b3b))) (q (q (w 0x640bf45b38166 0xddc2d945cf8026 0xf4049828f0ada 0x179e35483bd07ea) (w 0x173c45a8585019d 0x179c473803d0126 0x56404986291142 0x1aa41de83f5007a)) (q (w 0x17c6089860a8bcf 0x136c1b783770a09 0x8c4293855d0b66 0xfd420f80a904fe) (w 0x24c1fa803d077a 0x5641de86a90bce 0xf4473436f843e 0x22d456045e787ea)))))) (q (q (q (q (q (w 0xd1a303c8a1051e 0x181c31447178592 0x6c04985830bce 0xfd401e836f07ae) (w 0x87c0ac86a9077a 0x199c08a88f086df 0x45420646079132 0x1a6a433c631102f)) (q (w 0x53425e80e5022a 0x5e40ea81d100a6 0x6b40fe820102fe 0x14ac10a886703be) (w 0x8dc118811b0a42 0x564054827f0c0e 0xbcc35480c9043e 0x6b61b783bd07ea))) (q (q (w 0x27dc2e8823d0e41 0x160c2d182cd0592 0x1aa41de83f5007a 0x474137822a86df) (w 0x6b60d6862490cf 0x15ac1bb8549068d 0xef42f3488f8ada 0x281c3aa45e78d52)) (q (w 0x246617c82ff09da 0x179c105893b0c51 0x17441498720943b 0x48c08e89130d5a) (w 0xf410380cb0de2 0xf6c1ab86a907ea 0x2874390c3bd07b2 0x16ac3dc8ac8943b)))) (q (q (q (w 0x8240d081bf0b6e 0x8ac0bf817b0a22 0x5c37885ab8452 0xf41ed8a1d0242) (w 0x2d435483bd07ea 0xb345624a1d835a 0xc9c1b74a618036 0x1c821b7c3bd07ea)) (q (w 0x16da390c6f10242 0x1eac2b585dd04aa 0x24642ad85470a32 0x89c091811d04ce) (w 0xfd42f3820b0452 0xf6c1ab841f0ae6 0x16aa2f3c3bd07b2 0xf42f38121002e))) (q (q (w 0xef41ed86a907ea 0x13cc2b645ab8e42 0x1c86149889e8bcf 0x1ab6103811d0d59) (w 0x6b450e80b50b55 0x16ae09186ac835b 0x239a0d6c1ad0c61 0xfd401e80930166)) (q (w 0x26e2356c6a9077a 0xdbc1a8891310aa 0x10a42ec83d708c2 0xef41fa803d0b0e) (w 0xdbe35686a90126 0x223c2a581e90b75 0x221c11e84270ad6 0x642e7817b07ae))))) (q (q (q (q (w 0x1ab41b780130036 0xef41fa86a902b2 0x9542b54019835a 0x1dbc00c41598a96) (w 0x146200cc1ad077a 0x78c2db41ad8bca 0xd6c271436f83d2 0xbe41938a6086b7)) (q (w 0x2dc09086f08bb3 0x1c5e38b83d6910f 0x174248cc2091169 0x2b2a2e8c2c905f6) (w 0xd40bd4a1d8072 0x287650e83f90076 0x9c449d89190549 0x219c1ab85db153a))) (q (q (w 0x2a441ec83db081e 0xd64285491983de 0x246242cc859068e 0x246600c83bd016a) (w 0x18c2530c0550661 0x18a4223843f12be 0x47413a822a9517 0xf6420f8a8a956f)) (q (w 0x2d400c8919077a 0x5342b186de9233 0xfe236fc2430482 0x1541974a8b819e) (w 0x5342574ac585f6 0x1fd4193818e9597 0x161c04b832787f2 0x2b545644add85b2)))) (q (q (q (w 0x164c54585db0b5e 0x5c10882590b7a 0x172456e8003003a 0x16d41a385a30b5e) (w 0xf6c1ab840f0bb6 0x2b22108c3bd07b2 0x165400e80170b5a 0x12a404b80cf11ce)) (q (w 0x8441ba837b07f2 0x8461de83db0a2a 0x298212cc5a3159d 0x176c16c837506e2) (w 0x450e82590b9a 0x103c1ab8211000a 0x8461de83d907b6 0x199c33a889d0cad))) (q (q (w 0x16b6223801884b3 0x84648c82110031 0x7b60f68107157d 0x22d42538a9d1165) (w 0x5fc0bd83f903ce 0x7400b80cf1592 0x6b245ac5af0006 0x5fa0d6c56109da)) (q (w 0x141c1948861034e 0x176c0f781ad12e6 0x16f42c988b50eaa 0x103c108844d0bb6) (w 0xf641ed83570032 0x17342d148b5877a 0xec19889f705b2 0xdd41b883f9006a))))))))) (q (q (q (q (q (q (q (q (w 0xec1fc42d98002 0x168c17d805513ee 0x416c85db0eaa 0x95403c810085b3) (w 0x14342b482970322 0x12a40878149012a 0xe8c0c789f707f2 0x6b44ff8329064a)) (q (w 0x16bc2d185870eaa 0x16442cd85db0b86 0xb641a385bd0b6a 0xf6c20783d906ae) (w 0x1d441fc4079877a 0x741678017019e 0x17a42c980790006 0xf641ab82d90b7a))) (q (q (w 0x22d41de83db081e 0x103c1ec835705b2 0x6448c821107b6 0x111c00c844d077a) (w 0x16bc19340798032 0xfe2080c0930b46 0x6c1de88e70bb2 0xb2416c85db0202)) (q (w 0x125a080c3bd0036 0x95c0bf410f8a46 0xfe402d8305025e 0x239c2c585d303da) (w 0x28742bb857b0b06 0x2a411980ad0236 0x4041de8213089a 0x189c225844d0036)))) (q (q (q (w 0x4be05685b28203 0xef4119811b143a 0xef41eb82130152 0x2b14097418f8c4e) (w 0x1134080818e8323 0x181c31441018c4a 0x404054818f8c4a 0x111c03c89190032)) (q (w 0x158c28c40798032 0x7b606588628203 0xfe2080c20f0202 0x5c0bd83050476) (w 0x14642c3801d059e 0x11341de85e50202 0x7400b817a8423 0x5fa11dc9f50b0e))) (q (q (w 0x282c00e801703d2 0x844080854b0b0e 0x8ec0a3814d0bca 0x176c2de83470ba6) (w 0x103c22683bd05b2 0xef41ec83db06ae 0x6c2e88a088423 0xb66009833284af)) (q (w 0x52c192c03913ed 0x52c19283f8864f 0xc962cf857b019a 0x2b5c122814b0b0d) (w 0x2a82194c28f03da 0x16841b7440f81fe 0x26dc1938abb041a 0x95c2e883278ba6))))) (q (q (q (q (w 0x95e00d83bd064a 0xdbc2ed84e10a0d 0xa4c2f285dd0b6e 0x7b408081470aca) (w 0x112c1de825713ea 0x16ca080c211089a 0x8441fc8093019a 0xf5c00c844d1232)) (q (w 0x95e1de817300f2 0x178c2a5820d0a31 0x7a42e985d70b72 0x42e783051126) (w 0xc941938a088003 0xf5c22681910002 0x84412b83f3077a 0x5cc00c891900f2))) (q (q (w 0x1e448c8211015a 0xdba000c1730032 0x141428581ad041a 0x6461a3835106b2) (w 0x3342c1857d0b0e 0x6c08083f90126 0x1e410883bd0002 0x64226844b1232)) (q (w 0xef40c8400182e6 0x15f411d844d0896 0x5344fa84f70b06 0x2464108801b0002) (w 0x4060b980790032 0x13dc080812f07ad 0x8442268001029a 0x1e448c8019077a)))) (q (q (q (w 0x5cc2d6400182e6 0x40604988e680f3 0x142a0c8c30507f1 0xa342dc421183de) (w 0xc962258a3e84af 0x246400c8447031d 0xef41ec80a902e6 0x32c5638190831f)) (q (w 0xdd41924191800a 0x32c4fa83f9029a 0x282a002c3bd000a 0x834122811f052a) (w 0x3344db814b143a 0x112c22685df0afa 0xf5c16a82d1000a 0x641de818f0eee))) (q (q (w 0x21ba002c00102e6 0x2b3412c8ad3005a 0x195a08fc6cb0c0e 0x47c312418f92be) (w 0x6448c84470c52 0x107c000848302e6 0x4bc1ed411f800a 0x81408d822e84b3)) (q (w 0x15f2192c9b7143a 0xf6c16a82cd0322 0x177c2ea8325025e 0x1420483bd085a) (w 0x642268001023e 0x24640c7827f02e6 0x1e4002841f087e 0x1631481730032)))))) (q (q (q (q (q (w 0x46c50e80ad0af9 0xb5431382130466 0xf5c168844d0bbe 0xef41ec80a90896) (w 0x18940b980190002 0x2ae203cc1731232 0x400c81ef0976 0x1e6002807902e6)) (q (w 0xb541688a4b0651 0x64226844b0002 0x5cc002828f03da 0x103c1ed400180f2) (w 0xa3c000801987ae 0x61de800500f2 0x2722002c207136d 0x1bbc38689d70a9e))) (q (q (w 0x9fc20681f50e52 0xafc14c86ee80f3 0x1bbc41b411f858a 0x63e08f8279104e) (w 0x55a0c8c4c312c5 0x9bc2dc42d5894a 0x35c383432584d2 0xb5616a8518864f)) (q (w 0x20a194c1350efd 0xcec02883a903b6 0x40605b810086eb 0x1aec05487a708c9) (w 0x1aa2206c6a90192 0x174412c44978192 0x96621283bd05ea 0xbd634d89af0d31)))) (q (q (q (w 0x209a25dc3b90675 0x264208fc11f1036 0x79415544f78426 0x14ac302428d851a) (w 0x1da22bbc4c91322 0x4311458b83e6 0x1e62b980788b23 0x90c2b1829505a9)) (q (w 0x161c38b42d58482 0x111c318459b825e 0x111c36580788b3f 0x166a2d0c5910b3e) (w 0x18a2059c0b3015a 0x10322cdc6250b42 0x10362cd86cb0852 0x166c206849701d1))) (q (q (w 0x18c51a86a8892f 0x18c0c245a1801e 0x16b637785a382ba 0x125c05c80bf0b41) (w 0x18a42cd8591081a 0x9641eb440d8c4a 0x15ec2eb82d3060a 0x55c2d485af0b7a)) (q (w 0x91425381c9007e 0x9661de83f90d66 0xb3c1ed8013065d 0x125e1678a308027) (w 0x2ce24b80b307b5 0xc141ed839d05b1 0x16f42bd85d705a6 0x7240ab85a90b5e))))) (q (q (q (q (w 0x298c2a48377094e 0xa3c37580cb0ada 0xef41fa803d0002 0x412c42d38d52) (w 0xa3c0f6844d0896 0xb66279856884b3 0xbec1fc8035065d 0x34c27b8634806b)) (q (w 0xc060198301001e 0xfe4064893f0c55 0x189c180c82d0602 0xef41ea812f006a) (w 0x18ca01ac591089a 0x4be1668627133a 0xef401a83d70b22 0xd1c1688632865f))) (q (q (w 0xef44ce83010b0e 0x6c056832f0c4e 0x112c1de803507ae 0x3a01ac591089a) (w 0x17cc49f40ad81ae 0x189c180c82d0c56 0xef401a83db025e 0x74c0c240358b22)) (q (w 0x18c19381610e9e 0x18cc00781350652 0x622197c0bf0172 0x552253c1650986) (w 0x143425786b10522 0x19ac17c89ad09da 0x4d40198063094e 0xb34197877d001e)))) (q (q (q (w 0x2fc05c80010646 0xcbe1de80a907b6 0x1f5c3ea827309c5 0x7cc31a82f30552) (w 0x17c414384f706ea 0x58406b81050226 0x3c03a898b064e 0x189c193c6310c56)) (q (w 0x176c2d785ff065e 0x1aec1ed82c706ae 0xd405480b9017e 0x112c223840d077a) (w 0x2ca01ac591089a 0x103414781ed077a 0x24fc34140b3819a 0x41440c85f086eb))) (q (q (w 0x18c4315807501da 0xa3c12c80c90166 0x111c225844d006a 0x1ab401ac591081a) (w 0x2cc09783da8167 0x16a2097c591077a 0xd5c516832f157a 0xef405483db0d76)) (q (w 0x4be2c8840d025e 0xdd44ce893f0cc1 0xc0449f877c84b3 0xf6c06482590906) (w 0xd435483bd0166 0x16d2059c12f0b22 0xc9c2fd863505fe 0x324212862709ee))))))) (q (q (q (q (q (q (w 0xb1c35483bd07ea 0x1aec1ed876506ae 0x2cc05480b9017e 0xef401a8591025e) (w 0x103401a82d3081a 0x1f2c50b40358c4a 0xd2059c539135e 0x1594283412f8dce)) (q (w 0x4b40d3819f054a 0xd400082710456 0xd5c1a385a507aa 0xb34167844d0896) (w 0xbcc4d78634825b 0x47c06483f90fea 0x18cc31486cb0ae6 0x111c1de82cd025a))) (q (q (w 0x282c44282a4825b 0x743aa8129153a 0x24ec11585110412 0x4b44af862904e2) (w 0x107c1ea83570bb6 0x1134225843f006a 0x291401a4129825e 0x4a6313859f0252)) (q (w 0x188a096c4f30a0d 0x47a094c0010252 0x9c44da411f822a 0x9661de83f5007a) (w 0x3243148573023d 0x4a401a86a904b2 0x964354411f825e 0x15da12cc0350252)))) (q (q (q (w 0x10a417a42cf8e2a 0x47c09782cd05f2 0x4a41de83f505e6 0x1a042bb869a825f) (w 0xbcc097847f0ede 0xef435480c907ea 0x189c08f8129006a 0xf6a08fc035148a)) (q (w 0xf401a82590202 0x4a435483bd07ea 0x206c41388f68203 0x18f408a81170ae6) (w 0x1aa4064863b0202 0x107c0948001023e 0x4061de80350eda 0xef4080876f0c89))) (q (q (w 0x406000811f006a 0x14642f08a2b0509 0x158c1498193134e 0x9042d485b1038a) (w 0xfcc17c82d50486 0x47e2268207077a 0x125c1a383530655 0xfe400980cb0b0e)) (q (w 0xef40028001023e 0x113422580350202 0x146425283048027 0x9042d785630bae) (w 0x11341f982d50486 0xd5c00e874a823f 0x32c05a83db0452 0x1134009811f07f2))))) (q (q (q (q (w 0x1410380010896 0x60808035077a 0x15f42db8295111d 0x56400e81a50b0e) (w 0xf541ab89b50452 0x1b3c35480cb0f62 0xef400282070002 0xef43b68101006a)) (q (w 0x1f2c25a4001806a 0x91c0ee87ca800b 0x58c2bb89911452 0x1e3c2d388088027) (w 0x1e4c0cd40358426 0x7443a789a30ffa 0x29ea080c189031a 0xa3c387411f8216))) (q (q (w 0xd8422b84708253 0x20bc2ab83490696 0x64e53f862a825f 0x12d212cc10b08d5) (w 0x402142c56909d6 0x14c42634101826a 0x126401789ce85a7 0x4c40cd402f8936)) (q (w 0xb561188237042a 0x284a17ac4470251 0x20544ca430193f6 0x24dc3fe802e860b) (w 0x10c421c834e864f 0xd4e0f2812c865f 0xcf41a083810641 0xd5e27584b68643)))) (q (q (q (w 0x3a1bac51d0935 0x7440b843bd8f92 0x746266854282e3 0xf560768a470159) (w 0xd5a1fcc4cd0a89 0x111c387435785e6 0x15cc223869c881b 0x2014413444b8cf6)) (q (w 0x95e14482568933 0x155a144c39f1235 0x43e27282df021e 0x1c32252c1210b55) (w 0x14c447544a783a6 0xfdc064847e898f 0x8ac38f85ee89ef 0x4fe0d8813e8ac7))) (q (q (w 0x12e20d8c1d50f99 0x6f454f4005800a 0xc9e09a832683ab 0x28522bbc2df0eb5) (w 0x43402d45918a72 0x4360a2835680b7 0x1e221abc6b70cad 0x1294112459b828e)) (q (w 0x13b448e866a8b3f 0x51c39f45a189d6 0x20ba2d2c583064a 0x1e022d3c55706c2) (w 0x29f424d45ab80aa 0x1540be45b3858e 0xae015836880ab 0x26f21b4c5371145)))))) (q (q (q (q (q (w 0x14dc46545c38426 0x17461b88a8e8b9b 0xd9c2a2848f0c11 0x10dc2ab851f07c6) (w 0xd9e2b785410a36 0x4ba2a0c03915b1 0xb122ecc54d0862 0xcfa2f1c5590fc2)) (q (w 0x13b450445e580ca 0x6a428345ff89e2 0x3bc1f0833a8c0b 0xcdc17283d48c0f) (w 0x15642918793093a 0xa642ce871309ce 0x201214cc2c5057e 0x1f1a28ec51d0a56))) (q (q (w 0x2d4326427b84f6 0x193605a865a8c13 0x1ac2354c1151089 0x7942dd46ad954a) (w 0x1d3c16a41e583d6 0x298c086856c85ab 0x1aee2238743021b 0x13ac12882870ad9)) (q (w 0x32425c84b70a56 0x14e43a183f705e6 0x21ac0cd46cf888e 0x148c2ad46e78e9e) (w 0x2ce0ee80b28e0f 0x158a38ac0c9125d 0x179c2dc45638246 0x102c1fa4717953a)))) (q (q (q (w 0x102e2eb85db1372 0x155a38fc54d105d 0xb4479474b8a9a 0x13041708741036a) (w 0x10ec1a747418902 0xb41f547518866 0xb040fc870c8eb7 0x99c0ea88268583)) (q (w 0x1c36452846883ab 0x1b823b2c20504a1 0x17fe22383fb0bfe 0xf0c355837714dd) (w 0x283c1fb83fb0dc2 0x1d921bbc4471142 0x209c113859d02ce 0x1d9629c82670502))) (q (q (w 0x1db626d84ff15a1 0xb623bbca1d11cd 0xb9c24e4793850e 0x129c16247a789ca) (w 0x7ac54e44a7857e 0x12dc357879a8f63 0x1aac2b3828709d6 0x14e422386cf0a1e)) (q (w 0x12241ac8a0a896f 0x88439282d90916 0x28da110c5110a2a 0x82411040b38166) (w 0x1572110c22b0452 0x9cc2dc448b91be 0x1ec415646cf84d6 0x9d42dc4725854e))))) (q (q (q (q (w 0x99c245479b84da 0x1ec610482268917 0xa1c25e852b1349 0x1b8435582f309d6) (w 0x1f1e29c83f707f6 0x1aac27587df07e9 0x67c15647cb8ada 0x19da3e6c26f0456)) (q (w 0x9c439b47df8e9a 0x111c35586ba8fc3 0x90c01f83fa8d77 0x28341db403f819a) (w 0xa12402c35d0702 0xa1628d85230a8e 0xd3a2fec1230bf9 0x58c25b42e785ce))) (q (q (w 0x9cc1358716896f 0x5d40ab47178e4a 0x9c4560822510f6 0xa3c103857b0b52) (w 0x138454b48158e7e 0xdbc1ce850b0a12 0x132425b436f8bbe 0x13861e28a58896f)) (q (w 0x24c2d2810b0551 0xa3c49785cf019a 0x51c3af42a983de 0x7bc4bc4819852a) (w 0x8140568990905b 0xb1c4c740ad844e 0x8144c18220906f 0x218e0f786228443)))) (q (q (q (w 0x5ac1288287054a 0x89c102800f01ae 0x2b4435c2710a72 0x2a405d80c104e2) (w 0xb9c1c68472815b 0xccc26c84bd0726 0x39c02987f7008a 0xc8c29c80d702d6)) (q (w 0x3a447c3eb058e 0xa9c08280ef00d6 0x58c4d288fd050e 0x7cc30648938a72) (w 0x414089876903de 0x223c4bf800e9147 0x224c1e483eb1146 0x14b429483cb04e2))) (q (q (w 0x2b4318843707ca 0x3c519862a911f 0x218c56048b581ae 0x21ac0b58251050e) (w 0xf2c2968539001e 0x9445180e690c7 0x10dc45a889310c6 0x20941e5852d11e6)) (q (w 0xe44028402584e2 0x223c05680248723 0x122c11340258c62 0x263c10285270166) (w 0x58c391824d048e 0x30405484370a72 0x136418c82e6815b 0x2ce2a68285107e)))))))) (q (q (q (q (q (q (q (w 0x14bc2ae848111bd 0x14e412882870166 0x6c404440b382d6 0x66c3fb861300fa) (w 0x123c31e87eb0056 0x15742b988df09ce 0x149c29582190ab6 0xc8c21b85390166)) (q (w 0x1e4c128402b858e 0x18f41028511153e 0xac1338765044e 0xae0b580330a72) (w 0x263a059c765094d 0xe4425e402b8056 0x1c8c01541b18632 0x5ac19180ad0152))) (q (q (w 0xae05d80c1001e 0x18f439188370fd5 0xac08981150c26 0x3c0b58323015a) (w 0x2ca015c0bb0182 0x4c05640b38ae6 0x48c110874c8027 0x18f43a08ab70cee)) (q (w 0x10dc29c80b30cde 0x1d0410287de815b 0x454337863d049a 0x3c0b58013015a) (w 0x2ec06080a90a72 0x9406085f30056 0xae29c88fc8027 0x23cc0158995001d)))) (q (q (q (w 0xae41283cb0a5a 0x2b621f895f0c51 0xac06480b387ee 0x10dc00988250776) (w 0x4e3128631004a 0x189a012c7bb0405 0x162c2f8402b8fc2 0x2a40154203820a)) (q (w 0x2c405588148443 0xac00786270066 0x23cc1e589950942 0xae0098221104a) (w 0x1382044c07d0111 0x129428481ed0aca 0x19bc13681f10746 0x129a128c6130c7a))) (q (q (w 0x99c12882858ae6 0xa12128c6f10e6e 0x94431d865f03aa 0x3b402e806300ca) (w 0x4c00786d30066 0x2ec054802b086e 0x1b4c07441d58182 0xae312802b03aa)) (q (w 0x88441283cb01c1 0xd741c2834e81c3 0x10fc101847283ab 0x12c25e81d507ee) (w 0x14a41e480e1009a 0x2094479851f0776 0x32421b80130442 0xa1431440138056))))) (q (q (q (q (w 0x2b435a822704ce 0x32421b80a901c6 0x20941dd80b28097 0x32421b80130096) (w 0x16ea009c6250056 0x7b427086df038a 0x12941e280cb13ea 0x1cdc0d2820713d6)) (q (w 0x33443e402b8de2 0xae103802b0097 0x52c1f785830359 0x22cc0ac824103da) (w 0x484015829313da 0xae10386f113d6 0x158a009c0130c61 0x2a441d404d8152))) (q (q (w 0x3862b185f50167 0x56605580b10b05 0x1da20d6c2ef131d 0xd9c31841d583de) (w 0x431680138026 0x946000862c8443 0x12c0acc1590f35 0xb140eb88268723)) (q (w 0x148452a43ef8586 0x249c2a2448b8a3e 0x4ae058812a8b17 0x1b4e115820b1119) (w 0x1b7e21983c907c5 0x220a3a0c39308c5 0x1ad41fb82270776 0x2ce05987708ecb)))) (q (q (q (w 0xa7a3c9c131045d 0x1fe20cbc195032e 0x9c432f47df8186 0x1fae1d2861c8fc3) (w 0x8dc293884d0ab1 0x20641c886f08ff3 0xc44c94391840e 0x30c109891511e6)) (q (w 0x14b441582ee902b 0x10dc36280c311e6 0x10dc49881ac9057 0x17644b7834e835b) (w 0x20de21b811508f2 0x226007805d0111 0x10dc41dc11513c1 0x5a418c84bc907f))) (q (q (w 0x20ec41b431989f2 0x16430d4837886e 0x25bc29281ac90c7 0x2092435c4370b4e) (w 0x11a229fc4370a7e 0x6f4367487d8f22 0x2236215846a9107 0x784155488f8736)) (q (w 0x21942ed8ada9127 0x283c451c469114a 0x39c1e588ec916b 0xe4454048cb87ca) (w 0x28cc46548e7840e 0x224e14888929197 0x12c27082930b3d 0x227c252459f840e)))))) (q (q (q (q (q (w 0x13842cf82250096 0x4441ea404b840e 0x1a0c30e8a3300e2 0x24043ba86770cd2) (w 0x111c13385fd0096 0x99c2fe8632894b 0x167e26d86230c4a 0x12d425981690639)) (q (w 0x19240b4c6e509b2 0x18f41a787b9104e 0x13fc252431d87da 0x1942252c44708d2) (w 0x12941a789010dca 0x111c2b384eb063a 0x148c29285470a9a 0x14f42cf85570a36))) (q (q (w 0x19a424c8676913f 0x386133804b01c2 0xd3c3e78169104d 0x227c08280e10c9e) (w 0x111c2b384eb063a 0x148c29285470a9a 0x167c2ab8a250a36 0x18a20b4c53d07da)) (q (w 0x5a60b4831d84fe 0x7f40408111003d 0x11a430683930933 0x12ca2cfc3490eea) (w 0x7c1c083ab09b2 0x1834259c1fd0102 0x19242cf81050212 0x18f43dc8281104e)))) (q (q (q (w 0x183a2cfc4470692 0xe9414088270932 0x1294234864f0726 0x111c2b384eb0b3e) (w 0x146c29185470a9e 0x126629e8349105e 0x209c08484b30c1d 0x38432787cf0502)) (q (w 0x13ac2cf8499020a 0x146c29e84470ace 0x151c29385250a46 0xc741a4882f0a9e) (w 0x20400f40e182d2 0xe4c306801f83fa 0x119423081050212 0x9e414088270f4a))) (q (q (w 0x107c1f6863d0ea2 0x2c43bb40818876 0x145c103820b0d6a 0x5a60918a810456) (w 0x209a24cc6770c9e 0x7e1408279003e 0x12961c983a50c1e 0x12940b4801f0fd5)) (q (w 0x4141c98499069e 0x99c223846508c2 0x10cc21d8081063a 0xb0200fc0e1083e) (w 0x2cc2b140818222 0x287405585868167 0x22241a88513068e 0x48c2f787710912))))) (q (q (q (q (w 0x11942358441088a 0x3862fe85ef01f2 0x111c3ba80810c39 0x1dd4040860e82d3) (w 0x157c26d81690166 0x111c2b582870a4a 0xf8a059c55b0a8e 0x4140d784e906ca)) (q (w 0x111c2b582870166 0x156c2a385250abe 0x2ce00f862310a2 0xa220b4c105057d) (w 0x151c2ac84e9033a 0x111c2b588570d56 0x6bc1438168835f 0x10ec223846508c2))) (q (q (w 0x18a400f80b3083e 0xeec385833a803f 0x176a059c6e500e2 0xab43928501140e) (w 0x111c2348a0f114a 0x5a600f82670216 0x102c1e1803d0e85 0x6741bb8a9d0df6)) (q (w 0x18ec52b81670336 0x1bac14384eb0c92 0x153c2b585670f72 0x1c1c1a985270a8e) (w 0x107c3b688a50ab6 0x11942348a0f1202 0xfb43d2810b1142 0x1c5c43285da833b)))) (q (q (q (w 0x22d40ce41af941e 0x5a408584471142 0xf41fa401f803e 0x70c28b86b50bf2) (w 0x14142858227156e 0xcea0b4c45f01f6 0x1c41a0419d80e2 0xb064c5800e8513)) (q (w 0x182c4a08a330222 0x1ee218ec6270c56 0xc721a9c70f10fe 0x2404232841f0096) (w 0x189413384470eea 0x277a1b2c27f0c46 0x59c124437783f2 0xdde2ce83768493))) (q (q (w 0x2492205c9f10c4e 0x2adc11388610a22 0x10ac07d81690846 0xa042054169888e) (w 0x99c223804b104e 0xd9413f86230c4a 0xc341a74365803e 0x1b7c19d800f0817)) (q (w 0x1c44a080b31466 0x111633780b385c2 0x117e3dc850f09ed 0x2842222c4450c25) (w 0xd9431444898776 0x1ee428786a486cb 0x129651d8a788933 0x12c01582230721))))))) (q (q (q (q (q (q (w 0x20430a402b888e 0xa1c2ad85251256 0x107c2ad85470ad6 0x7c48084650eea) (w 0x269200fc365088e 0x1fbc4f8404b82d6 0x188c0158627020a 0x4143ef86248103)) (q (w 0xc641a740818102 0xe460a68aa68447 0x18a400f83650101 0x2060a68a20803f) (w 0x18fc20f83930165 0x2ce480846508d2 0x6ba1b2c145154d 0x42c22384690732))) (q (q (w 0x161a00fc631003e 0x5e405580b1029e 0xd1c430811d156e 0x1f5c503850906aa) (w 0x281c502411d89da 0x526276847d0292 0x12ce06187f914f1 0x1b82040c4ed0101)) (q (w 0x13b43ea84f707e2 0xabc124882687e3 0xabe51983d48493 0xab415381eb04ad) (w 0x7c29e857484af 0x22321eac2a108b2 0x2c444d44f7873e 0x151e09185f50456)))) (q (q (q (w 0x157e1f284891195 0x167e312827f1479 0x183c53c852d0d89 0x17f62cf81110572) (w 0x99c07f876d0bdd 0x177c2e585fd0a8e 0x19a207fc41f0002 0x157c01580bb0582)) (q (w 0x187451981110b3e 0xe641d280ff0d06 0x188c22c801f1202 0x1194211841f141e) (w 0x7c29e857508d2 0x3ec11540ff88b2 0x1b4c2fa42c181fa 0x272a2a3c1231502))) (q (q (w 0x82c35a80cf0822 0x1d344f585110a2e 0xdc2a380f901ee 0xe84281876702fe) (w 0xb0423080e1073e 0x30c31240378246 0x154c51e862481c3 0x401b86290bfa)) (q (w 0x4143118459003e 0xde31980ff0212 0xda07bc05d01c9 0x13845614037888e) (w 0x3e435a803e81f3 0x118207cc4e10b0e 0x1b0a07fc39f0856 0x228a160c4ef05fe))))) (q (q (q (q (w 0x111c0858a0f1142 0xab201bc0370c46 0xd4a0f3c27303ce 0x716553870f038a) (w 0xdc3ba80b30c19 0x712059c3ed0f4a 0xe642df85c10722 0xbfe232842308d2)) (q (w 0xaec0fe8253052d 0x143c35587ab050e 0xfdc01e8a3e852f 0x92414b435387ea) (w 0x1a14088802b0cc2 0xe9448086150ca2 0x3dc1f4402b88d2 0xac088827f0186))) (q (q (w 0xfec064892b0c2a 0xeec2b385011576 0x174c17f83530a1e 0x11142df85bd0b82) (w 0xe4c48083a50732 0x1194234841f0846 0xcac02b82da8057 0xaa07bc3a10f02)) (q (w 0x7c01b80b3088e 0x111c507402b88b2 0x7a44d4402b8056 0x211c00e817f1592) (w 0xf14355858700ae 0x176c2d783470932 0x5fc11e84a28167 0x15c423801d0476)))) (q (q (q (w 0x2cc1fb834701f2 0x3f40b441e986f2 0x5a407080e482d3 0xc16d884700a6) (w 0xfdc06481e9019e 0x165407b82fb0166 0x108c2da85bf0b92 0x1184082800101fe)) (q (w 0x135a059c3790742 0x46c24e849f0902 0x142c0bf82c709b6 0xc8c0f880591006) (w 0xdc24180b281ef 0x2ce22386230056 0x5a61d883ab069d 0x2a4312879b044d))) (q (q (w 0xf9c3fd85db039a 0xf0c4fe86ab0ace 0x3fc28b850f0776 0x17140e241e985c2) (w 0x13b41c886a7140e 0x261c2608634838b 0xb84519892b12ce 0xe4c0ce860a8477)) (q (w 0x71411d841f08c2 0xb840f483f505e6 0x2cc31180ff0c56 0x111c0158109006e) (w 0x110421184648057 0x1f340f085f8806f 0xaa059c2710ed2 0x3f4554402b87aa)))))) (q (q (q (q (q (w 0x24041d08461033b 0x3b406485fe838b 0x18ac31980730256 0x4b20f4c10513e2) (w 0x49c3cd886110f6 0x2c409586f10e6e 0x219443685db01f2 0x49e507870d040e)) (q (w 0x81c01f84e103d1 0x189401581c5024e 0x4b6015845900ce 0xb1416181db104d) (w 0x7fc0378111011e 0x12dc1f8861e83d3 0x1dd430886150c3a 0x3b4023800e8477))) (q (q (w 0x11e3308a33148e 0x121a124c2af0d05 0x4ac2b382d709fe 0xd4c28b850f0a26) (w 0x11a443285b50b92 0x11c12483f1141e 0x7fc0378111011e 0xe4c20f89010476)) (q (w 0x11e386846908ca 0x16541fa803d019d 0x16fc28b820b0d6a 0x3f407d8423044e) (w 0xf64ee837901fe 0x18cc25b83f10c69 0x11c01e86270c56 0x1894096802b0002)))) (q (q (q (w 0x11e015845900ce 0x298c2b681c90d9d 0x176c314828f054e 0x283c386804710ca) (w 0x262c52387b281f7 0x19bc32f80750d92 0xb54441825681ff 0x18941cc80c30bb6)) (q (w 0x95c14686ce825b 0xdc096420b8bb6 0x4b650784690056 0x17cc16783f10cf1) (w 0x19dc337865f1466 0xf9424480ea8477 0x17cc075424980ea 0x1d44a1876484af))) (q (q (w 0x2a437a428d8c56 0x9c43b48501051a 0x384124862a851b 0x3ec480823b051a) (w 0xac2348465083e 0x42c31440fb808e 0x11e07d80470477 0x3ee13880b10e6d)) (q (w 0x116403381c50c49 0x240408586290056 0xa3603386248493 0x267214bc02b08b2) (w 0xa5c32f864f0186 0xac480810b007a 0xd0201ec249008e 0x49c3284249899e))))) (q (q (q (q (w 0x107c222845900ce 0x11c234839308ca 0x922093c02b007a 0x49a124c2e100ea) (w 0x11a41c98249074a 0x3e2093c02b008e 0x49c096886d01f6 0x3ee0ce862481f3)) (q (w 0x49e1c982490c55 0x19c07d812d88c2 0xac22c80f90476 0x11a2033c03d008e) (w 0xac023803d024e 0x3ee18e80fe81f3 0x42407d841f0259 0x19c07c810b020a))) (q (q (w 0xae0158047007a 0x15da01ec3ab0615 0x111c01540478a52 0x19e26781008057) (w 0x5600a80170919 0xe041a780470dc9 0x1d412486df067a 0xac318401785c2)) (q (w 0x3e61f68836808f 0x1a9416383bb131d 0x11d41c9843f0656 0xbe421b811508f2) (w 0xd3c26d874a81f7 0x11e41c9896f0a0a 0x10dc27681151076 0x10dc056849881ff)))) (q (q (q (w 0x11c31a80ff0cde 0x32428688f881ff 0x197c3da89f3095e 0x19bc27682f91596) (w 0x3fc2b9863d0cf2 0x1f5432340ff808e 0x42653f86328203 0xb040a484ed1519)) (q (w 0x1a0c0f787670246 0x3fc084863f0ca2 0x29fc40a86688213 0x3fc17c810114d6) (w 0xd12080c109008e 0x1f542558a07151a 0x13b446c84df09ba 0x18fc341810988fa))) (w 0x80c0ff0202 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,712789),(2,9076843046387410387110),(3,220453289377796),(5,1026937826452086931),(6,116560313360519),(9,1040448623991324759),(10,59380405968901),(11,1044961021927170217),(12,382851052867166270),(15,9445741889165085057111),(16,792726454291046533),(18,105565935509648),(21,117106109325399),(23,70126147164364328548991125),(26,1107986125795016852),(27,53332421566496),(30,8560329695528098078856),(31,423386197420032007),(32,10738630791),(35,123159597490263),(36,6494006103054195196039),(37,1040435979809603719),(38,9445723839577706635305),(42,328789163828887559),(45,653661659850430338636724617220),(51,1031434827734524040),(60,1013416031178530976),(64,56628540153878),(68,53199193144125696490176644),(69,539804728798110070748749037703),(70,53332622876737),(78,12483518613),(81,725132872629583952),(82,100067639189659),(86,123709822853184),(89,2398315442904628363270),(112,14295408692),(120,12684845202),(123,74961850181541490569060369),(124,9445759910163684794455),(125,77379554449542266894344265),(127,69521093841628870386311232),(128,569521334702206748009396232279),(132,463926292795367465),(134,8560329633396966277175),(135,9445777926761687392457),(139,123708011634833),(142,31133529595747495250886697),(143,53332153016385),(146,454917444138770437),(148,56631157596215),(149,55528894382085),(151,9445858991005559914710),(159,851279296895164548),(169,463901001544548359),(172,274748717414916102),(180,119860794826897),(182,819750800968704151),(183,8486470663287281696936),(184,1035927981732978822),(199,1153027619761234080),(200,1040457421158686884),(201,109958075818071),(203,12819284141),(204,105565801316527),(206,51130982113313),(209,7382630445),(214,8412728724639796789448),(215,436900846136467488),(216,609136323133350497794323972231),(217,125355601207437),(218,70126147164355531113824388),(220,8188166223),(224,463926290647785513),(226,436900845800841269),(227,30239925592079),(229,35737819283488),(232,136905708314793),(234,35737685008416),(242,224854490431537),(243,35737148137504),(244,1153035866769531025),(246,47832917008403),(254,106115355779217),(257,123705863184437),(261,3320765255824458571808),(264,59378997141545),(270,122602056753232),(272,127005673390167),(273,74357461319995124302078087),(285,12885696545),(291,104465886920854),(295,1107989974220185750),(296,1736791),(299,100615247167620),(300,53332488618049),(305,16711999689),(306,1022421581635739802),(317,125356876406952),(322,1013430875390967968),(324,1044949476249731217),(326,1008923427472744500),(332,77379701969451666747351200),(337,67077591801911),(340,29319661151887798854557717),(357,2190750330704319398414422263578668),(361,16711999657),(364,8187789359),(371,1031444175731146949),(374,954875284611965088),(378,463924093772111927),(384,30830560059390264262836228),(386,117660966109317),(393,74357498236005667703169159),(395,122060220784775),(396,9076838540037728886919),(399,1035941177416278183),(400,70126184003803232857030790),(402,1819489987679658030),(403,70126147101307335890870441),(404,1031427681043259561),(407,15101305038),(412,70126110207823587592184006),(418,2089311044680134223620899460161575),(419,224306412503116),(427,554651543062154149557237612585),(429,1639370194458222636),(434,11208024158),(435,16711950549),(436,1071983720276877513),(437,130303671771268),(439,14610226673230281130025),(442,1112516666678870180),(443,9445602261084432334993),(444,5839118409),(446,968384434159108228),(447,120960709206212),(456,56631157514281),(459,70126110207819738898407560),(471,123709689569481),(478,9076694401208206639236),(496,125359158239381),(503,1153027619291455648),(508,140754200338601),(511,122060220711062),(514,1013428127551529110),(517,981896882443313287),(518,56631359103038),(519,51131653275669),(526,123709756727450),(528,53332421550112),(542,75566571598043291854667964),(549,9482743412571371135040),(559,100612226924631),(566,1126023616867565729),(567,16711950519),(575,100615381114974),(581,9113718510239037694120),(587,27203967239142594794635270),(588,56631157776457),(594,117111143235765),(595,1153042463839453344),(600,136904701436071),(601,9445759903566011007157),(605,554659404806737431020709216392),(611,16711999713),(634,4095641104608263618604),(635,6510190624),(654,9445755388969857966240),(671,9445854487955688300692),(672,3689691127350883926025),(675,250089278182088114108220383238),(689,9445723813186206244884),(699,1044961022799618249),(700,53332153114677),(701,216055242866692),(702,218254266122244),(703,414377898519330836),(704,213858904293420),(705,222652312633348),(706,3318039),(708,486444291267928132),(709,1153058408100176040),(710,3318025),(711,74357498236005667501957255),(712,8781695141205171814550),(715,56629748170769),(716,3350807),(717,3726535067105235427369),(718,106115691372716),(720,1121522213511356470),(721,792729753027379335),(722,160950643255229120261298110468),(723,1153058958862942417),(725,436889300727308295),(726,7121280978201188008071),(728,3350823),(729,70126147164285704071454740),(731,217707194990636),(732,222105241501740),(733,224854020571180),(734,216060075294796),(735,220458121805900),(737,125906363785349),(739,1040435979809554582),(742,70126220933327874010955926),(743,26391030702085),(744,5839134799),(746,3252551),(747,3318087),(748,1153046864033702102),(749,222657145061452),(750,218259904036963),(752,224307217989731),(753,77380476854306000137060512),(754,1044949476249747591),(755,6308741167),(758,192970331111500),(760,15100813328),(761,12282159236),(762,454900949786730537),(763,1013427027636813958),(769,8560329705973257527462),(770,60477233561645),(771,68916926115773679280586888),(772,819754093932625941),(806,1035926877187514389),(852,9445759910162342518952),(853,6308913214),(854,60480052248614),(855,1071984270166614182),(856,8188125246),(857,60477300727830),(859,3800466176181140906025),(860,34088551882774),(861,8560329635047307460663),(862,959382182841196677),(863,141303955062848),(864,140754066178268),(866,120960574963893),(867,140754200109225),(869,12953329760),(870,106112939524192),(871,222105711386670),(872,82472499675200),(874,64987179143083960426365063),(875,454910297179234340),(876,8707894651363880632489),(877,74357498236005668642955430),(878,1040449725517078678),(879,14698586308),(880,60479448473622),(881,1107986125593690175),(882,117112082899145),(883,1153042463034032300),(884,1031448024156020871),(886,135802303979668),(887,106115355779241),(888,30240126828564),(889,30240126607365),(891,900801844728102964),(892,16712007863),(893,3320765255823988736044),(894,17181909207),(895,17181909175),(896,1153058958325850293),(897,16712007895),(898,120960709206164),(900,1153046864033652884),(902,436900846740561952),(903,6912983102),(904,1044947826982305928),(905,105015844151461),(906,83017490423861),(908,963858837386477632),(909,1108003719122149526),(910,56631627382820),(911,1153046863698157772),(912,6308716599),(913,116010759012502),(915,382843355748802580),(916,140749636509869),(917,8560329690577946525758),(918,118207634522244),(919,14429642884),(920,968374537145335958),(921,454899300049428500),(922,53330676473909),(923,32989040254996),(924,905311496099233937),(925,35737819299878),(926,869298093920936096),(927,35737819324454),(928,941305654743367712),(930,45633759518740),(931,51681409032214),(932,35737685082132),(934,454892702778335252),(935,12685058222),(936,14832804046),(937,32989040255012),(938,30226466255621554296102916),(939,100617461989524),(940,53332018855968),(941,990909029164556421),(942,1044961022799618212),(943,34088551882790),(944,53330676531248),(945,463926291520200745),(949,1108009767845642418),(951,53332018872373),(953,8412616123095850721344),(956,14362091615),(957,8412616116498780954676),(958,8412616117598292582454),(959,103366375415972),(961,1031427681043259565),(962,53332488560672),(963,53332018757652),(964,454899300049428518),(965,53332018798657),(966,103366375415941),(967,99517749108884),(968,109960827248721),(969,846776247694762153),(970,53332622876704),(971,436895898602676292),(972,53332018872340),(974,30240126844950),(975,8560320698775009263749),(976,1108003719927218271),(977,1031445275242299525),(978,963862685744357416),(979,1031448573777649828),(980,122060220833975),(982,118211795779732),(983,88515048620092),(984,32989308690452),(985,117107988775046),(986,495452589698629654),(987,14295408774),(988,8188125278),(989,12886466733),(990,9076811512392852299974),(991,1040455223679312073),(992,118210789040275),(993,454910296507842580),(994,68916151280401209981665300),(995,8523220012051395698710),(996,1107994922022486151),(997,74357461319966529617059902),(1000,11208491143),(1001,463926292795170823),(1002,6913040454),(1003,7248601136),(1004,60480052314174),(1005,1153045213423935648),(1006,140754267111533),(1008,864791188107345973),(1009,10738647173),(1010,136905708331237),(1011,16711999717),(1012,40136737955848),(1014,9445602264932722991264),(1016,103366240837765),(1017,126458065182804),(1018,463918595878494230),(1019,9076843046387410083975),(1021,117112082825397),(1022,124807187701924),(1023,118211795779765),(1024,1153045213423829152),(1026,8302016732800453501125),(1027,1040432131183132807),(1028,9076662876011016405140),(1029,1031423832416747653),(1030,1107986125795221654),(1031,60480052568102),(1032,1040435979809628310),(1033,8560329696077853819015),(1034,8412728724637984661672),(1035,123708011618480),(1036,30240126918697),(1037,9445602261084432236694),(1038,1153042463503786149),(1039,4058747614811375722537),(1040,959377233696587923),(1041,954842291477291049),(1042,123709354033300),(1043,12953559214),(1044,9445795941160196800676),(1045,68917073712245916495683753),(1046,53330676457513),(1048,990909028157669508),(1049,77380476894851592735072466),(1050,59378527240209),(1051,9445759910163752067265),(1052,968391031162069127),(1053,1153045214430617793),(1054,532369531816794499237045960839),(1055,1153045213960855745),(1056,7047444454062500708488),(1057,103366241173637),(1058,9445759892569351061664),(1059,53331213451272),(1060,90716488089668),(1061,6936790978778857381956),(1062,130307430383781),(1063,31131979875570177766735876),(1064,9445759907413227905192),(1065,141303889002561),(1066,56631627276329),(1067,6510305342),(1068,15052980062794107363376),(1069,1130538760830238870),(1070,69521499588933697965695072),(1071,35738154770464),(1072,4021840617514677665836),(1073,8264789916149677891593),(1074,6510305312),(1075,292763115857453076),(1076,75319768064036),(1077,9445759910163684925640),(1079,1026918033095172228),(1080,1026932878649893029),(1081,14966276158),(1082,463924642386993193),(1083,7674777890300112208007),(1084,990909030104211589),(1085,3691388975),(1086,900799096821628960),(1088,53332018831392),(1090,8187682863),(1091,382836208453361669),(1093,1040453574143418569),(1095,53331481927712),(1096,463909248888660009),(1097,35737282355232),(1098,247725470584791078),(1099,56631425687559),(1100,106115154485396),(1102,106115154485412),(1107,887312492832915590),(1108,1040449725718405270),(1109,968378385771700374),(1110,118207567093831),(1111,463924093772251209),(1112,118203875909655),(1113,7382483003),(1115,968389382095954055),(1116,50583642480708),(1117,463901000940683272),(1118,8191322725117680476198),(1119,122060219670551),(1120,15034212557),(1121,8560329699926614810760),(1122,8412674679794329354372),(1123,222657614962764),(1124,217709812637772),(1126,1040453574143320214),(1127,70126110207819738898301060),(1128,609136625549358428175966994566),(1129,70125962606845551457730696),(1130,1044949476249747589),(1131,1884271),(1132,59380540940329),(1133,1040453574142902404),(1134,16040730798),(1135,1067478469435760772),(1136,463904850171019311),(1137,56631426162767),(1138,727939875633203098366972854311),(1139,3726634146297037529124),(1140,9445746397715132653728),(1142,110510717608068),(1143,110513066606725),(1144,1013416031178457236),(1145,123709353918612),(1146,64080447947945132722143376),(1149,609136020865038158979241525385),(1150,1107986125593673863),(1151,1108007568553951415),(1152,53332622778400),(1153,16712122561),(1154,118210789040294),(1155,136905708314825),(1156,1035950523265114246),(1157,609136020496080754009288392838),(1158,9187514494832574906515),(1159,118208238592135),(1160,1049447026616762533),(1161,30225949719762040749342724),(1163,8412530547011919970436),(1167,1062977070912282788),(1168,1108003720128938134),(1169,16711868609),(1172,454917444139032612),(1173,1031445275242807497),(1174,454914145604149268),(1175,35737819324438),(1176,120960574963845),(1177,8449631216137508806790),(1178,35737819226144),(1180,8781695141208057897161),(1182,1040449725517054102),(1183,110512261218452),(1184,125908377215123),(1186,9445746397715132317841),(1187,1108003719927685270),(1188,1121518367436087446),(1189,549493036112338997),(1190,118211795853460),(1191,117112082899092),(1192,436884902143926289),(1193,1108007568553951367),(1194,1121518367436087431),(1195,1108003719927357575),(1196,17181909223),(1197,1153046864033652917),(1198,8560329692229227577479),(1199,123709958095041),(1200,138003609215111),(1202,1031445275242733716),(1203,1031445275242733749),(1204,118209647952019),(1205,1126023616666280117),(1206,35738154885168),(1207,140751784255693),(1208,936859236700815493),(1209,60478508769321),(1210,127008023060627),(1211,53330676473904),(1213,53330676531260),(1214,7933032307332180639879),(1216,120960709206197),(1218,1108007568822427798),(1220,110511657238663),(1221,110513200824455),(1222,123160269398222),(1223,123709354033348),(1225,117110136520868),(1226,13221675141),(1227,118209782030471),(1228,117110941868213),(1229,110512261300374),(1231,12147925126),(1232,16040706225),(1235,1837528577726980174),(1236,3320765255824324354092),(1237,71335183677961894102401192),(1240,1153058958325833902),(1241,135803981824147),(1245,35738288988192),(1247,16711688375),(1248,968374535937245319),(1249,16711950551),(1250,123709488275637),(1251,116010624778388),(1254,6510329873),(1256,14966276199),(1257,1121523864859746468),(1258,959377234502000809),(1259,1031430430090764457),(1260,761196308023378055),(1261,454899300049502249),(1264,1153045214430617760),(1265,114905475432480),(1266,92919471177861),(1267,123709488275604),(1268,9482495749231247278216),(1271,1049450876786745509),(1272,9664471073),(1273,495452590436966473),(1276,118209648001171),(1277,5369094183),(1278,6308913231),(1279,4058734105662231003212),(1280,10256777048639016419346),(1281,122060220457095),(1283,7382720599),(1289,30829305680793252013326340),(1292,8412679160296561352741),(1293,17531416839961858464342022),(1295,60479649685552),(1297,122060220588179),(1299,1153045214430625985),(1303,8560329705974398263431),(1305,120960574890117),(1306,10738532375),(1308,454892702644117512),(1312,1108003718115508390),(1313,463906499438485545),(1315,10738622600),(1316,56631358988336),(1318,53332018855953),(1319,53332488618001),(1320,136904567349449),(1321,463901001410486280),(1325,7896134315035445354647),(1326,118211795378312),(1327,118209782218888),(1330,123709488275652),(1331,123709488275589),(1332,999917327058518166),(1333,463918594737496105),(1334,55531914371117),(1336,463922444504735806),(1337,3800484172986658979881),(1338,179771359150084),(1339,122599707697190),(1340,117110606307506),(1343,56631627538505),(1344,454896551270432809),(1345,4021845121114304888878),(1346,1040453574142984342),(1347,87970997739655),(1348,454910297112125460),(1350,7382507579),(1352,6375989296),(1353,143617668984422448746939432964),(1354,35738289143849),(1356,30829748429675369062522886),(1357,52232104517700),(1358,222105711403052),(1359,2213848004916915896326),(1361,292763115588943889),(1362,67627347927078),(1363,6912983078),(1365,117108055801989),(1366,25994192765705135744663556),(1367,414377899861377029),(1368,6936790978778857381961),(1369,103910358917182),(1370,53332018733109),(1371,29140078370836),(1376,35738289045525),(1381,495452588557656105),(1394,99515802632324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2691909,get4 s2691909 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2691909 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5c28483550b79 0x286c0aa81eb0b52 0x1ac41458291051e 0x12bc503850d0076) (w 0xde427689f30f6a 0x44c239412785f2 0x24c04a8102825b 0x6a40d580cf085e)) (q (w 0x16fc43085990bd6 0x25cc1aa814f068e 0x1f5c3da84af140e 0x29ac0f7837909da) (w 0xac00082f9024e 0x2140bf40958906 0x6a40d383a7055a 0x17442de88610bd2))) (q (q (w 0x281c3eb897306aa 0x25431f84ed03de 0x3fc01581010906 0x1c24026865a810b) (w 0x13634f843712b6 0x18d204ac2710be9 0x9542a34085810a 0x26641a286571166)) (q (w 0x203c50384df09ba 0x13b446c87d510ba 0x1f4c19180010cea 0x214c311802b010a) (w 0x7c29e802b0d32 0x238c28687b8819f 0x13b408e8509089a 0x14141c9808a81ff)))) (q (q (q (w 0x157426d84e509ce 0x78c30d8a9f04ce 0x13b407f81df03e2 0x149403280330906) (w 0x24ac00786570152 0xac519896712ca 0x22e17086df1282 0xeac19d838b011d)) (q (w 0x7c430d80710222 0x129432b80ff03be 0x154c429802b0cea 0x120c170808b0ea2) (w 0x188c042853d019e 0x15cc41b401f803e 0xfb441b86768117 0x3e44ad864e819f))) (q (q (w 0x1c2405480cf0ac6 0x151c32740cf886e 0xd1440a88b304aa 0x21544078a070cbe) (w 0x137c26e87d30faa 0x15cc33b84ed11b2 0x33e1918001019e 0x3fa07cc1090c45)) (q (w 0x102c2f2410183de 0x40e1e483af05ba 0x30c362883111e6 0x3e451981010cb2) (w 0x7c21b8623019e 0x33e29e84d3010a 0x13943d3813f0ab9 0xebc19d830d069e))))) (q (q (q (q (w 0x28cc4b3800f00ca 0x14a429282e10dbe 0x3e621b892b0796 0x7e042801f019e) (w 0x1a6c32485730099 0x17da026c02b003e 0x33e41288f30206 0x2a439980c30cb5)) (q (w 0x1a7c0268679019e 0x1924042853d09a6 0x3e4015801f0d36 0xac042801f0d36) (w 0xfb40458628803f 0xfcc359404d808e 0xa3c27687d50e1e 0xfcc2544085809a))) (q (q (w 0x214319408b8a1a 0x1894101898a810b 0x95c05d80c3001e 0x189c0c980751466) (w 0x7c0428633086e 0x5a042c047009a 0x8f42574017899e 0x18ac17c84ed0f6a)) (q (w 0x33e00f8085002e 0x117a07cc57301f5 0x10dc07c865f015a 0x7c04280170c56) (w 0x18aa056c047019e 0x13b42b4850d13e6 0x2b400f8085002e 0x1ac4045870e815b)))) (q (q (q (w 0x22e147892f09da 0x286c1c981eb0a11 0x12bc21f803b08e6 0xa2c27684990f6a) (w 0x18ac0b982f90522 0xeec51a87f4819f 0xcac02982c7131e 0x10fc23983930662)) (q (w 0x18ac21b82f914e2 0x10dc0458203019e 0x21402380ad002e 0x271c362408b803e) (w 0x49c32886f7026a 0x5cc0008017015a 0x21402384370116 0x88400fc635003e))) (q (q (w 0xa44152402b8056 0x147c2648312810b 0x25ac314408b8a52 0xac21b86c50a4a) (w 0x1ebc23940ad808e 0x8d4402838704ce 0xba401888d1069e 0x14b428f80c30012)) (q (w 0x136436283c90a52 0xfd2067c28f0a7a 0x414239843f021a 0xd74133828f054e) (w 0x33c46f82ef0aba 0x30c4798815003e 0x10dc36283bb0a4a 0x136405680470056)))))) (q (q (q (q (q (w 0xac40a86270a7a 0x213411a40ad808e 0x88c3a740cf8aba 0x2b416e80cf0bee) (w 0x149429685290792 0x30c36288f30a3e 0x11c0158437003e 0x1d3c40e86e6815b)) (q (w 0x10413387ae819f 0x14b4174800f0462 0x1b14415800b11e6 0x2b40158047086e) (w 0xac061804d051e 0x3c47e8626809b 0x23cc28f852d05d2 0x10dc362882b0016))) (q (q (w 0x134056802b008e 0x17da026c02b0186 0x13406188250116 0x11c00f802b015a) (w 0x157424a8234809b 0x3c18c874e8117 0xf2417582e70116 0x147c292852d0796)) (q (w 0x120406186c511e6 0x13400f802b086e 0x1514343401f808e 0x1a8c22584988057) (w 0x126433740478d0e 0x15c4026c4470cf2 0x1262023c0470d7e 0x1a74351808b888e)))) (q (q (q (w 0x7c023802b0a8a 0x19243d284988057 0x1a62056c3ed0c8a 0x3e60a686b70f12) (w 0x1cdc0bf80570b49 0xaa40f780cd0196 0x1a6c34f8123125e 0xd5c32d405781f2)) (q (w 0x194202bc0ad00ae 0x15c342863f1486 0x145c11240578056 0x19740918271115e) (w 0x1a1c350864b0d46 0x1982056c01f0d3a 0x32e333866b0116 0xac02b80ad0df2))) (q (q (w 0xd2422b402b89aa 0x4bc2388525035a 0x15e21b886b0bb2 0x15c2b78a7f0d41) (w 0x15e015801f07da 0x7c02b83670d45 0xd9c34340578056 0xae015801f00ae)) (q (w 0x9fc259843b10a1 0x15c08f867a80af 0x15e00f869d003e 0x15c056c58b0055) (w 0x214c02340578056 0xf92023c01f00ae 0x150c28f86ed0aa6 0x135402380cd8186))))) (q (q (q (q (w 0x332023c02b00ae 0xa2c37d405789aa 0x7c0568686819b 0x11c3438057008e) (w 0x256c023c02b003e 0x29fc351402b8056 0xac2b786870d42 0x18da015c01f008e)) (q (w 0x25640154047803e 0x253c4384057808e 0x8dc118852d0ff6 0x24444c940ad8186) (w 0x154c36283eb0a5a 0x4c06180ad0506 0x15c01585310a86 0x4e315811f008e))) (q (q (w 0x15e29889030c51 0x4e009802b008e 0x24a2015c0db0db9 0xc7c12340ad8246) (w 0x3ee0368aaa81f3 0x15b2080c3c707f9 0x91c5348287087e 0x4261e788fa8207)) (q (w 0x2a4a086c74507b1 0x75c3f6411d828e 0x156c05080f0823f 0xd2c1a683b68143) (w 0x3c449585a681e3 0x3c61e484310a9a 0x27407541278d22 0xffc19a855b04ba)))) (q (q (q (w 0x11c42a6841d0142 0x99c156409d8862 0x4142a681f30ab6 0x1c62050c43108ea) (w 0x10c423a8459013a 0x1862050c0010142 0x11c41da80a1013a 0xeda04ec0010862)) (q (w 0xd3423884750226 0x274050c34b0862 0x19c40f982ac813b 0x11d44af8617020a) (w 0x28404e83b501e2 0x10c42ad826708e2 0x41c551409d8a9a 0x3c6228809c8143))) (q (q (w 0x432a412f8ae6 0x4bc31741498ca6 0x49c1bb8826825f 0xa0408a86ff08f2) (w 0x15cc09780010ab6 0x1a3a093c54d0862 0x400f822108be 0x4bc093809d087e)) (q (w 0x1534218870108b2 0x167415f409d8ae6 0x49e44e827f0276 0x4be229830907f9) (w 0x18ba0aac45311d1 0xa64413881b01b6 0x64e00081150ae6 0x147434784c11355))))))) (q (q (q (q (q (q (w 0xa042aa882701fe 0x45c14c86891046 0xd3c320865302aa 0x4542b987db013a) (w 0x49c0c98483086e 0x181a07fc1150ae6 0x64e23b838710d2 0x18641d48a1903e2)) (q (w 0x69e321834f0caa 0x6ae08a8155069d 0x69e3ed8001034d 0x208c1d481230325) (w 0x69c1a786410d1a 0x1f6c0d58149022e 0x3fc4228437013a 0x15cc0c781150ae6))) (q (q (w 0x27841a740ff822a 0x2742b987db01fe 0x36c22b40ff822a 0xedc40088271036) (w 0x15cc23a89e108f2 0x45c07f8115013a 0xb3407b8694813b 0x19fc1d180590fd2)) (q (w 0x11bc00086430c32 0x15cc0c7811701fe 0x49c3544149822a 0x49e08a8573031e) (w 0x185c11085970d1d 0x433e86411046 0x64c0a486888327 0x15cc0c78117024e)))) (q (q (q (w 0x45407f809d086e 0x36c47a414988b2 0x63c08b81270292 0x45407f809d086e) (w 0x1dc077409d8ae6 0x47c0b64077818e 0xff429484bc81ff 0xeec1ec41178a6e)) (q (w 0x145c113877a824f 0x178c13383d907be 0x49c1fe851b06ea 0x14a41fe412789ae) (w 0x198a0a4c49b06ea 0x208c329868f14e6 0x49c0b6c68d0c82 0x135c054802d0292))) (q (q (w 0x2d40408638831f 0x5b409386090c9a 0x63c07780230292 0xe1407f811709ae) (w 0xd3c22984770702 0x32406c80d500ee 0x15cc4e182ed11ea 0x10e420f8115013a)) (q (w 0x7c428440778862 0x46c0bf408189da 0x208c51c868d1052 0x194c1b0835d00b2) (w 0x19f41a786410c2e 0x11d422889e1144e 0x1cda07fc573022a 0x49e1338117816a))))) (q (q (q (q (w 0x27840938801076d 0x15cc08a8a270ae6 0x3dc334412781fe 0x18ec30886090ac6) (w 0x1bf404e81270cc2 0x3fc2b98a270726 0xecc07bc0770c4a 0x11444f08a27069e)) (q (w 0x49e2b9811508ea 0x49a0a4c3b3069d 0xeb4197412787a2 0x1de09383d100ee) (w 0x1dc23b8453065d 0x1de08a8573024e 0xcbc229894501ed 0x3de08a8573086e))) (q (q (w 0x52407f896f076d 0x289c23a89e108a2 0x4542b9807701ee 0xd3c229894480ef) (w 0x129c0e984310402 0x9fc39482bf1002 0x15cc08a8077102e 0xecc010807a80ef)) (q (w 0x209c0f483ef1082 0xb1416180ef0502 0x4542b981ff00de 0x289c218834e81ef) (w 0x15cc03b80f7076e 0x198c3be832c81ff 0x1dec19641278cc2 0x49c39b86510ca6)))) (q (q (q (w 0x27429184b50986 0xb14133811f00f2 0x15cc0fa82c303ba 0xbcc2ab8393022a) (w 0x14c360840311f6 0x31c06a8a47079e 0x10e4513896f06c2 0x15cc03c80a901fe)) (q (w 0x1cb207fc11500ee 0x45407f80e90082 0x3fc01089e481ff 0x4542b981f5023e) (w 0x209c400402180ee 0x841a781150ae6 0x20d2010c57301e2 0x1ae433086110fba))) (q (q (w 0x3fe14383ff0192 0x3fc32888350c1d 0xafc07b8079013a 0x136c03b82c503be) (w 0x45423b83810ab2 0x9842b9802108a6 0x209c16282bf0dde 0x1e608a857300ee)) (q (w 0xb40fa811f0309 0x3c03c806b13ca 0xe041ff80d901aa 0x1dc010845308ee) (w 0xd3a010c573022a 0x840aa80f10fb6 0x216a010c573022a 0x105c22a40778a36)))))) (q (q (q (q (q (w 0x15b203cc3ff0806 0x3a078c44909e2 0x20a07bc0df01ba 0x3740534083871e) (w 0xff2053c3cf0436 0x198a07fc5210a5a 0x49e332811f8002 0x138a0a4c0010ce5)) (q (w 0x16420aac5bb0c02 0x6540b385c703ba 0x9fc3c9859c82db 0x2a220c7c8ab0426) (w 0x113a056c0ad0a26 0xa3c35941938bda 0x1ea44848402834f 0x6ae1e3853b01b6))) (q (q (w 0x6b613880b50e4d 0x81c05780b71559 0x78e1e083d883af 0xa4c45940af815e) (w 0x80625f801283d3 0xf9a101c0c107cd 0x8dc110c94f13de 0x8d636b83d68447)) (q (w 0x1d6a124c14d0f39 0xc543de42558062 0x120430142578a6e 0xa0e228898484bb) (w 0xf92101c2e30405 0x3a05ec3cb017a 0x100a016c02d013e 0xe0c1dc409f81aa)))) (q (q (q (w 0xa5e1af83408517 0xa662b6845b0555 0x472154c31b1071 0xe84282420d841a) (w 0xc6c3978402855b 0x23fa157c537001e 0x14cc08042bf8a76 0xb0e27687d88583)) (q (w 0x12e20a9c89702a5 0xc3c24084c103b2 0x76627d84fd0a6e 0x23b2162c0650675) (w 0xb243cb42cf80da 0xccc01c830685ab 0xe5423042d78656 0x6dc03d42db8892))) (q (q (w 0xba618d893c836f 0x14ec10d80dd0499 0xbb629b840081bb 0x25544a4809b001d) (w 0xbee46082ee85f3 0xf1c49882f90e09 0xbfe147895085f3 0x1c32183c1dd09f9)) (q (w 0xc6c2c7430b888e 0xf343b543138a72 0xc7621d855c8633 0x1e0a183c3070979) (w 0x201a196c59d04fe 0xcb4025433181ae 0xcb4408404b8426 0x3c13f88428667))))) (q (q (q (q (w 0x226402583330136 0x34c404404b8426 0x3a025c04b0a72 0x84c2e1809b8662) (w 0xcca025c04b0667 0x190a025c04b0172 0x1c4a199c6410002 0x15bc29f43358432)) (q (w 0x27e1e7809e868b 0x8d21a4c0d71381 0x42c0d74235859a 0x5260a48670835f) (w 0x126a1a9c89502f1 0x3a1abc4c105ca 0x130436d435d81b2 0x8da1bac5370902))) (q (q (w 0x7c3474377817e 0x41415543798002 0x1d4c0ac86f08717 0x2fc05c83bc82b3) (w 0xf0424b438f8426 0xe661ef83d9077e 0x1cc21d3c0d91311 0xd8c03d43a98426)) (q (w 0x12f4294840280f7 0xe561ca846886c7 0x9120ddc1bb06d5 0xa3c0a68891117e) (w 0x9d41b989a886d7 0xd4439b86ab0ace 0x1dbc1ef850f077e 0xd462148461016a)))) (q (q (q (w 0x7e4420807b011d 0xe041a7407b832a 0x1b6419e8361011f 0x51c1a941f9899e) (w 0xd4e4eb8624828f 0x16a1b9c27f0c49 0x8440a580150742 0x48c155817902fe)) (q (w 0x81c54083250b1a 0x562cd828f03de 0x287c27888571505 0xc942c6826900b6) (w 0x166c14782071502 0x7bc0bc814b02fe 0xc500405b8246 0x2a04192858500b6))) (q (q (w 0x542cd828f040e 0xe14781ef0556 0xe6200ac10b1269 0x27f44d4405b85b6) (w 0xba400742118d56 0xeb605d800e864b 0xec61e3882514ce 0x8321dac0d905d1)) (q (w 0x84c4c9420d841e 0xee65728916841f 0x1d8a1dec9e30675 0xa5447043c3858e) (w 0x73e43d81ce878b 0x25d418782c5001d 0x27e41d3800e858b 0xdc423543d191de)))))))) (q (q (q (q (q (q (q (w 0xf5645387ac86e3 0x86c4ba83cf02dd 0xe9c4cd87e3001e 0x954007416f81b6) (w 0x4e41bb40bd817a 0xde61bc86968273 0x23121f4c4e90879 0x1eb21d6c3c7075a)) (q (w 0xba41d689950182 0xeb61e382630fce 0x84c05f80b90135 0xfbe23786268137) (w 0xc921f8c2630025 0x36c1d6432581ee 0x12c406e43ad8c4e 0x1c8a1f9c531013e))) (q (q (w 0x5ae192800f02d6 0x1eec460825b07d1 0x1bf412582b5053a 0x1dc1ff852d079a) (w 0x14c40b384b10806 0x59e1f9816b0fc6 0x104c27481990ab9 0xa7446084550f76)) (q (w 0x86418a86fd056a 0x24141238a690a4e 0x1f8c0b383a9049a 0x14c41d683f302d6) (w 0x36c3f383ef0c4e 0x9fc3c641678c4e 0x4009862c8333 0x4c317425b8cfe)))) (q (q (q (w 0x1f9c16981670c5a 0xad62bc869484ff 0x9fc15a80b50159 0x1f9c169816704b6) (w 0x96e2988902815b 0xcca056c2630159 0x1f9c056864307e2 0x2f2056c16705a6)) (q (w 0x83c53c86ff0aa6 0x245a05ec2130662 0x944317427f8136 0x2b431280bd056b) (w 0x9fa056c62702ce 0xfc434540bd8426 0x20220b3c6930002 0x2f40cc80db0136))) (q (q (w 0x19d204dc53102ce 0x1a041668923012a 0x1a64000869304c6 0x25604d86250c8a) (w 0x98c1d680130d25 0xb4c31380950d16 0x25605683ef0fce 0x75a04dc20713b5)) (q (w 0x1cfc11480ad8076 0x2f6103828f125e 0x81c12080ad047d 0x3240a285cc815b) (w 0x9120b3c92f0e7e 0x18a20ccc241041a 0x75e12d8095051e 0x1a2c2a184c50401))))) (q (q (q (q (w 0x210a100c5310002 0x24bc1208625040a 0x1892106c0c90e5e 0xe2c54242419086) (w 0x29b4165427f83de 0x152427984f11506 0x1c842b5856d0a1a 0x1a0434c827f087e)) (q (w 0x99c10684c5097e 0x8043498543012a 0xa9432286750a62 0xb4c322867503de) (w 0x11e20ebc1d704b6 0x3a100c43710d6 0xd7446d420d921e 0x75e26381d684b7))) (q (q (w 0x24c413fc0bb055d 0x239a157c3c70e0a 0xf5431242cb8246 0x96c06a88da864b) (w 0xcc6425862484b7 0x185a199c7f71025 0x1f9431942ff85fe 0xb34320438b8a62)) (q (w 0x25dc04a43ad8c7e 0xf3602b81ef03ae 0xb4c1e6878b0c81 0x2521eac05703ae) (w 0xb4c31f81ef0396 0xf540eb80570216 0x32421f87468397 0xd3c18a89470582)))) (q (q (q (w 0xf1c157894d0866 0x25402b85310396 0x26e04d8624855f 0xf3432083ad0f0d) (w 0xabc054838b05a6 0x30413f42c183ae 0x9fe15782c1078e 0x4c061809b0c85)) (q (w 0x25402b81cb0906 0x26e1c582d304fe 0x150c111852d14f1 0xc152862504ce) (w 0x4c32181ef051e 0x14c413f809b0396 0x254169805703ae 0xe131838b0906))) (q (q (w 0x21e40628255138d 0x62423d88488027 0x1202bc165145e 0x12840a28a99037a) (w 0x26e16489a8812b 0x30e33e80010cfd 0x132c1f3851f0a85 0xb8c19041bd85c2)) (q (w 0x10cc1a5871e8397 0x88e173837e83af 0x189212ac30912f9 0x85c31242638d8a) (w 0x13cc4428508842f 0x400f862c84ff 0xb062618326855f 0x1892169c0d91151)))))) (q (q (q (q (q (w 0x8bc31241318262 0x8ce1198624845f 0x1892127c24f0c49 0x9dc31242318462) (w 0x9f613e862484ef 0x31a11bc2370c49 0x2e431240c7843e 0x2fe05f86248173)) (q (w 0x1892062c0c50c49 0x84c31241338266 0x8b611686248427 0x189210ac2150c49) (w 0x4ec3124135826a 0x4f609e86248277 0x18920a1c21f0285 0x1d5c31243098efe))) (q (q (w 0x29610f80a48643 0x1892193c7f10c49 0x1ca4312434b8ffe 0xeb63c786248717) (w 0x18921e6c74f0c49 0x203431243d59012 0xfbe405862487d3 0x18921f8c7fd0c49)) (q (w 0x2c31243f39156 0xfd641086248017 0x18921fbc6bd0c49 0x229c31243fb92ce) (w 0x10064b4862487fb 0x1892205c9c50c49 0x26043124411933e 0x105e4e986248827)))) (q (q (q (w 0x1892006c21f0019 0x170c312442393aa 0xd601a8624885f 0x1892194c3290c49) (w 0x1bb4312443191e2 0x6d610f81b48867 0x189213dc27b0c49 0x19c31244398916)) (q (w 0x33e067862480cf 0x4fa0c7c18f0c49 0xcb4312413f843e 0x12e0258624843f) (w 0x1892196c3a90c49 0xddc31243a9938e 0xe3e1c7862486ef 0x1892107c20f0c49))) (q (q (w 0x4e431243d187a2 0xee61dc86248273 0x189221ecab10c49 0xb0431240138026) (w 0x1a44001868e8583 0x6d424083568883 0x6460c884810982 0x3420dac37b0325)) (q (w 0x18ba003c0070b2a 0x105407a40d18002 0xdee2238aa686af 0xb1618789710589) (w 0x15608e80550b05 0x14a4060813f0939 0x1e8a08ec3e307d6 0x8433c413f8182))))) (q (q (q (q (w 0x8fc28a887487d7 0x189c04e8628882b 0x27614882950c62 0x29944a3828305cd) (w 0x7641b442e7878e 0x112e2908232888b 0xf041218153000d 0x53420a40078a2e)) (q (w 0x113606c80e6882b 0x11aa227c1ef1491 0xa3c3564457820a 0x2aca232c14d09da) (w 0x79c0664469851e 0x336085897b1126 0x1d7a003c513000d 0x8c20e6c1c9039a))) (q (q (w 0x11c317446f842e 0xb3c1a084cb078e 0x7e2023c2e11282 0xb3c1e4852905c2) (w 0x23a0fcc0471282 0x23e294833d0aee 0x1d441b0811d0639 0x4761e48525069e)) (q (w 0x188218ec0810c31 0xd0632586a30102 0x7c1bc831d0c85 0xeac1e38341063b) (w 0x23c26584c1023a 0x11c1c982cf05c2 0x23e0fc89410792 0x18ba08ec3930681)))) (q (q (q (w 0x130408e8361803e 0xd3c1d58381067a 0xfec070835f037a 0xb3c02381f9011e) (w 0x250417083c9078e 0x23e1c9831c808f 0x1d4208ec3a5149d 0x23c0dec33b061a)) (q (w 0x7e61d58876811f 0x23e032808f0ea2 0x1d42167c4c112b9 0xb3c00b808f04aa) (w 0x80c4a0800f00ca 0x23e17080471256 0x11c49583810ea1 0x1d441d58340863b))) (q (q (w 0xe4c18e833d0996 0x3c0478065059e 0x11c49582031282 0x1940de801705c2) (w 0x80c1708941001e 0xd3a00bc0471256 0x1840fc40478792 0x111c27686e080c3)) (q (w 0x6f613487b0811f 0x7ac28381a90549 0x7ae1dd83da8353 0x1d4a0fcc2910bcd) (w 0x174226419f833e 0xb241cd832a84d3 0x22140df8aa48523 0x1d7c01d86b8837f))))))) (q (q (q (q (q (q (w 0xe405b8a748077 0xf7c42382d70782 0xe8416482d50522 0x2de43d86ce8073) (w 0x4b2148c11b0e39 0x75c1a7412d8766 0x1f6c21b80171076 0x8415a8573022a)) (q (w 0xaf60cb82bc854b 0x18ba167c573107d 0x8415a42d5855e 0xc62167c2cf05c3) (w 0xa12052c41d014a 0xa16167832f022a 0x7f441280bb0111 0x25bc1db81b7008e))) (q (q (w 0xb841008479027e 0xcbc1428279104e 0xa942b982cf022a 0x226070862c808f) (w 0x85c09fc3730461 0x8060998236836f 0x18da02ac0550b71 0xa9615a828586ce)) (q (w 0xa92167c03b1425 0x81411742a585aa 0xb8627686ac85ab 0x6218cc3290c45) (w 0x6614782a30a1e 0x186218ec4290cc5 0x2482194c6170002 0xfdc007872f0622)))) (q (q (q (w 0x108c00b843907ea 0xdcc1fe432b878e 0xf1c07088c50012 0xcae317832b0696) (w 0x3c13b83570801 0x3841a5841307fa 0x24841b9843284ef 0x38406c80eb008a)) (q (w 0x9dc175832a8683 0x9de317834b0682 0x10c20c6c18d0c45 0xcae05f8631022a) (w 0x3c0dbc0b9036d 0x95425d432b8656 0xc44004806705e2 0x46c117406780ca))) (q (q (w 0x188c174817f0a5a 0xba606c805300c6 0x6c60d889a10979 0xd5e1f8831b0a6e) (w 0x8540be81fd10c5 0x1a041ab822f028a 0x6c20bec62303be 0x21bc0bc8481028a)) (q (w 0x24311817d0236 0x5f60ef831b0a6e 0xb34117818100ad 0xb043778699042a) (w 0xaec0ef82e902fa 0x36434583a70d02 0x854117405786e6 0x46c30d81fd02fb))))) (q (q (q (q (w 0x534529817900b2 0x109427a417983be 0x10f428484df09ba 0x186c34c83a3106a) (w 0x1bbc0ff825306a6 0xaec0ef81790c46 0x199c02b869b06e6 0xe9c34080d907e6)) (q (w 0xb3414840578d16 0xd4c10a8699045e 0x5e40cb819a82f3 0x5e611c83a70d02) (w 0xf6c0bd842d0a81 0x2a408d83991512 0x81428b8231045e 0xbdc122823f012e))) (q (q (w 0x5e4311814d082a 0xa1c1d386810066 0x14c0f8817e812f 0x36413480e50c36) (w 0x14403f830682f3 0x5140f8861b00ba 0x14dc06c817f02f6 0x1f0c34c84810636)) (q (w 0x1a0408d81790152 0x12425c407f874e 0x33c0dd84910566 0xeec1ec841f0aba) (w 0x98402c852f0c36 0x120409d819b00fe 0x2a411687c30d32 0x14dc004811b02f2)))) (q (q (q (w 0x1261d386810636 0x14dc06c871b045d 0x25c34d80490636 0x612024c68b00ae) (w 0x1660b283f10362 0x16403fc11b0f85 0xb0407286990152 0xc6c024862300c6)) (q (w 0x36404b869b0a6e 0x1a2c1d3868100ae 0x14dc18d83628093 0x22ec311405981b2) (w 0x188a029c05300c6 0x105434c8097826a 0x14405482f30f86 0x14608d805301ca))) (q (q (w 0x188c0a682d5047d 0x16434d80510b46 0x1cf40ee81db03a6 0x15c14380d90092) (w 0x12634583a70d02 0x394054807f0611 0xcb410f80430d32 0x1a0406c80490cce)) (q (w 0x1b2c02b868b074e 0xdcc31782770656 0x8ca021c62f0042 0x4e2024c0b9042e) (w 0x10a4198405184fa 0xdcc319862b059a 0x293430a40538086 0x11410e840680af)))))) (q (q (q (q (q (w 0x4f400780d901ca 0x8dc219852d042e 0x1163c88373027e 0x15c02cc42900b5) (w 0x2e400780330f22 0x15e02180a9017e 0x15c02281050eb1 0x18bc02180530f22)) (q (w 0x83409e8376808b 0x18bc08881b706e6 0x20f41dc4053808a 0x84c18482410366) (w 0xa7c03e807a80af 0x16e088800900ba 0xddc01488410335 0x16c007832700a2))) (q (q (w 0x9ec0fe82bb00ae 0x6dc1b9862f00a6 0xc92014c0450222 0xdcc31680e10682) (w 0xe9430540458c5e 0x414088842908d6 0x10c022802907a2 0x1e4423540298c5e)) (q (w 0x3c06c89d8808b 0x1460db83730402 0x19f2029c4290c59 0xa3402940578852) (w 0xd7449f407b88b2 0x23041ff407d8402 0x38c007837d00ce 0xf4403e8111017e)))) (q (q (q (w 0x19e0db8373051a 0x1ec08281110089 0x11203ec45900ce 0x8d4316404593e2) (w 0x8bc08d862b0c66 0xaec02d8353042a 0xa341b9804503fe 0x6dc05f800f08b2)) (q (w 0x16e3f98a1e808b 0x3c06c818f0089 0x19c03e8051017e 0xa403d8459036e) (w 0x11ba014c0430c5e 0x36c1f440438172 0x1460888a86808b 0xa2033c1f50b45))) (q (q (w 0x240c31b407b855e 0x188a03dc07b0866 0xdcc03d407d83a2 0xa601480010112) (w 0x19aa031c0630c45 0x354486407b8116 0x248c317407f8006 0x22c31540898002)) (q (w 0x33c40f8680819f 0xd9c311862f09da 0x33e00186351246 0xbba071c8330aad) (w 0x7ec15e4135860a 0x16b209cc55509d2 0xa0413c88270286 0x3043db81390ab2))))) (q (q (q (q (w 0x38c21d813507ce 0x1bfc491802907f2 0x240c28f851b0ae2 0x4d406780ca826b) (w 0xd9c491862f0006 0x202065c5710dfe 0x18419d86110726 0x26cc0078065061a)) (q (w 0xa2040c0030cd6 0x19ac04086690786 0x188c10186ff0006 0x75c372834f0d8e) (w 0x240c28f80cb002e 0x27c43a040818ae2 0xc3403087790676 0x80c4d9800f00ca))) (q (q (w 0x107c0eb86e5069e 0x146c28f801701c6 0x15c406589231206 0x3ac064824280c3) (w 0x151403083e1066e 0x146c28f801701c6 0x53401482071206 0x32c36386230102)) (q (w 0x215434c40618ae2 0x188c00b836700c2 0x2042b880cb0d8e 0x184165869e80c3) (w 0x5c36386230102 0x18bc00180290196 0x22431685711246 0x19a400b866080c3)))) (q (q (q (w 0x91c14d89b08103 0x263420c862713d2 0x254c4ab894708aa 0x3c06c80ed022a) (w 0x14443dc408994ba 0x188c067c74d0197 0xa40ca814300ce 0x22429d862680cf)) (q (w 0x155c15c855c8113 0x4e60c48622826b 0x62431184ed1595 0x4d446f848f092a) (w 0x280c1ff82f30c6a 0x36407683b512c2 0x119a044c3e30112 0x10fc43e41358f22))) (q (q (w 0x364076810500a2 0x364366413b8112 0x4140288134827b 0x107c09e843f01da) (w 0x4d609e813b01b2 0x4d418b87510111 0x20c1b286d48113 0x14431a863300ce)) (q (w 0xffc21f80170152 0x3640758a5d06fa 0x3c028c3b50112 0x25d4007406794ba) (w 0x2260a381588107 0x55204ec09d05b1 0x41c305413586aa 0x41c034860a8277))))))))) (q (q (q (q (q (q (q (q (w 0x10407780d3001e 0x4ea020c10501d2 0x104406b80ed00ba 0x49a020c1050082) (w 0xe6202ec665003e 0x23f206bc0ad0076 0xc31b41078a6a 0x4f60e181be8277)) (q (w 0x188a09fc0f702d5 0x4c4311414383f6 0x51e0ff86228263 0x188a0b5c4cd0c45) (w 0x130c311417989a2 0x5fe267862282f7 0x188a0c0c4c90c45 0x1bc311418983ee))) (q (q (w 0x1ce039862280df 0x188a03ac0750c45 0x17c311406b80d6 0x4ce099862280bf) (w 0x188a0adc15b0c45 0x57c311415d82ba 0x5960b2862282bf 0x188a0b1c1630c45)) (q (w 0x60c3114137826e 0x5860b086228307 0x188a0c2c1850c45 0x61c311418b8316) (w 0x5060b98140830f 0xcf20b9c17309a5 0x2164423418f80ea 0x1ac06e800e832b)))) (q (q (q (w 0x6c629d8a40832f 0x19e20d9c27f0df5 0x91a0dbc00300c2 0x72a0ddc15b03a6) (w 0x14ac3e541bf8012 0x324123824d050e 0x70e29c81630f8e 0x3e20e5c06300a1)) (q (w 0x14ec1e38921128e 0x74603780ec81f3 0xe1419988d5001d 0xda4260848103b2) (w 0x1c0a0e9c30f0a6e 0x36c07c41d982d6 0xf2c083800e81f3 0x4cc10741078a5a))) (q (q (w 0x3a4037811883b7 0x1ac55541dd81d6 0x7d6485892083e3 0x5ec24081370f3d) (w 0x7de0bc8542826f 0x22f20fdc2eb0f59 0x11fc081843f028a 0x265c028410389da)) (q (w 0x72a028c3c70012 0x1c8a0e5c009078e 0xae06d802b02c6 0xb0a0fec2050e91) (w 0x74a0ffc70f115a 0xbac1a5420192ea 0x53453b836a841b 0x87605f83ee842b))))) (q (q (q (q (w 0x105a10fc387063d 0x4cc11b422d812e 0x41c110422f817e 0x41e37c80e1041e) (w 0x7d2110c2f30fa9 0x58c0cb41f5878e 0x85c04b8232846b 0x10bc083400b8016)) (q (w 0x5ae0b5822c842f 0x5c60c681710271 0x91c12683350315 0x8fe0bc86f8845b) (w 0x6e00e801b0de1 0x1ac0c18049001d 0x5ec12e401d80c6 0x8b409c418382c6))) (q (q (w 0x2d4214857e845b 0xd0c18142458246 0x213c48985d3095a 0xf7c0f1857b0a26) (w 0x9b42bf81210ede 0x48605a810d04ea 0x3c3e0821f1445 0x65e031806b032e)) (q (w 0xf1c03a820300cd 0x80e023867080cf 0x87e031806b001d 0x34e06980b907a9) (w 0x17e0b0805f0309 0x37e0b080df0659 0x211a0f2c1e5068d 0xda126c01b0de6)))) (q (q (q (w 0x13c0b840378216 0x1cc0c6404f8272 0x8d41164073828e 0x1204189816301b6) (w 0xb94041425382f6 0x5941878181031e 0xe84180416586ea 0xdc4105425d849a)) (q (w 0x2364408429011a 0xdc27b830b0415 0xbf42d540378216 0xbe1f8802e8417) (w 0x222130c5cf155d 0xa432f4089840e 0x93e06d824e84d3 0x3ec2018a5d06f9))) (q (q (w 0x9de1e380db00ea 0x1bc52e87b301dd 0x189a13cc10513e2 0x17742b082531296) (w 0xf4c16689ff0c66 0x109c46485d505ae 0x14dc25083ed0c5a 0x239213dc4490742)) (q (w 0x16c43ea880f03d2 0x10ac4d388610df6 0x1fcc09e82ad0346 0x1124214805b0d1e) (w 0x16e1d0890108d6 0x11ac480840904f5 0x11ac204805b0742 0x16e31583a11202)))))) (q (q (q (q (q (w 0x15ea072c0db01c9 0x2b42c983df0036 0x2bc103803b1402 0x178424282d6827b) (w 0x16c428c82290bae 0x55c04c80930b5e 0x152c0f484ed04ba 0x235a049c9fb040e)) (q (w 0xb2431989ff04a6 0x14ec05a83df125a 0x117431384430892 0x266315805b08b6) (w 0x31c355821b0dc5 0x244054802707b2 0x14ec06d806f01ca 0x4144f8823b028e))) (q (q (w 0x189c21484610726 0x674013c05b0132 0x9d404d405b80b6 0x45c06b83df077e) (w 0x11241f680b50ede 0xd44013805b0c56 0x6ca013c62d004e 0x143c1df826d0592)) (q (w 0x1dbc08683df05b6 0xe8405a8429156e 0x144c0a784aa80b7 0x1a143b7812109da) (w 0xfb4241805b00ae 0x2d402c4057804e 0x91434f40598416 0x164122868280b7)))) (q (q (q (w 0x15e013805700b6 0xefc01c826d0365 0x1dbc16d810d0a1e 0xe8421480b5156e) (w 0x15c25083ed004e 0x7dc17d40398c56 0xbe41bf893103b2 0x18dc2998053078e)) (q (w 0x14e4168459083e 0x15e147871503fd 0x40a02cc9c30c61 0x290c02dc66701b6) (w 0x14e02980588123 0x18da02cc11303a1 0x114c111405380a6 0x184314409988a2))) (q (q (w 0x14e31b80530137 0xa540e389fb039d 0x1014141834e81af 0x1bec16483de81cb) (w 0x11241368275016a 0x2ec10f41138886 0x30606081fa829f 0x43e16f8297021d)) (q (w 0x1e44ca83830589 0x14dc06d813f119a 0x43a09fc975061e 0xb40c2410f82fe) (w 0x87c012831b01d6 0x2ac0588aac804b 0x10d41a7402d840e 0x18d204cc4530132))))) (q (q (q (q (w 0x28c07641578006 0x14cc11081008147 0x10fc11d84628203 0x40603086770202) (w 0x28e4a4843f0145 0x4040cec0570c4d 0x55c1d080a301b6 0x1fc10f81d900a6)) (q (w 0x2d43c340a38c6e 0xc347869f059a 0x674314410183b2 0x297a080c0610202) (w 0x1fc10f810108ae 0x28c31b80530742 0x19d402b805a80ff 0x184001807f0d36))) (q (q (w 0x18ac31b89c30c6e 0x3c06c894680af 0xe8412c809a80b7 0x1a6c048867480ff) (w 0x270c001806100fe 0x18ac029863700ae 0x19a44df867680a7 0x1fe29981f680af)) (q (w 0x189c0b7810503a9 0x26c03f81571486 0x3aa029c63700a6 0x5ec25a400d801a) (w 0x18d203fc48102c6 0x18bc31880030116 0x246315863700a6 0x6da051c0530c5d)))) (q (q (q (w 0x1c3a080c6370e6a 0x404047837b047a 0x23e0518627088e 0x32e09180cb0449) (w 0x9b413a884f101d 0x33c05580b10196 0x241c02b84ed088e 0x8fc29a8239036e)) (q (w 0x75411f40578c6e 0x8ea02bc63700ae 0x18dc0478057137e 0x19c202bc0a30122) (w 0x15c318406180c2 0x15c02982a480af 0x136026867480a7 0x35a02bc033001d))) (q (q (w 0x2a62047c207039a 0x68430240918076 0x1fe29c807e8147 0x19ca055c35905ad) (w 0x3dc17340b1808e 0x1a22065c53b14ce 0x176a067c68b004e 0x223c43288c7072a)) (q (w 0x1cdc0d286f081af 0x35e08580d681ef 0x406137819f12d9 0x9c406b8a9d054d) (w 0xb3c3af41578216 0x8241368226833b 0x2c60588692833f 0x24614780910e7d))))))) (q (q (q (q (q (q (w 0x247a0d0c3af1185 0x10fc39541a582f6 0xa3c39f8167028a 0x6ce01c867c82cf) (w 0x11140e983cf025d 0x22c4565412f8a6e 0x62a0e3c3910492 0xe2433f80751342)) (q (w 0x58c03f818304a6 0x114404c418b8a72 0x7a204cc13704b6 0x51404a84b509d6) (w 0xa3c080873f0076 0x81c0168748812b 0x197a09bc28f0076 0x6040d041cd8042))) (q (q (w 0x8d452f41a180ea 0x4dc33241cf8692 0x2414012824683a3 0x36c06e80590362) (w 0x1efc0d0402582c6 0xa84012862681bb 0x68609b862f0c6a 0x960128115039d)) (q (w 0x6c61e383b50761 0x2740ce8a9b1351 0x109428783c10422 0xf7c07b87c5085a) (w 0x19dc103812b016a 0x6c410187730cde 0x8401281cd01ba 0x6841f5862f0342)))) (q (q (q (w 0x143c04e412b8c5e 0x4ae0958630813b 0x13e41918a5b02d9 0x1fc0c1818b000a) (w 0x12040bd853902c6 0x2c4095869703a2 0x2d42d981ac800b 0x5ec33182a10fc2)) (q (w 0x25404c8481004a 0x1fe240853702f6 0xd3c16381eb04ad 0x1bc408d875d0936) (w 0x5ec05280b50902 0x940e684810a6e 0x1403f80990406 0x1631886350256))) (q (q (w 0x14a012c01f00a5 0x3b203fc005055e 0x20a04ac0e9029e 0xc3c169818f05c6) (w 0x8d407540998302 0xed43db862701b6 0x172052c62f078e 0x1fc1f684470386)) (q (w 0x29602980a50942 0x1fa058c3c705d9 0x29605284a10e6a 0x1be03781470319) (w 0x1aec08d829502b1 0x111c103803f00de 0x18a201fc4a100fe 0x94317406f814a))))) (q (q (q (q (w 0xf9420f8784814b 0x72c3db82790c56 0x1fc052812b878e 0x18ba037c06f0942) (w 0x96012806f0132 0x7b412681f90339 0x1be147807f088e 0x24c213808f0df5)) (q (w 0x33c09e83a101e2 0x1cec01d885700de 0x30c1478101125e 0x1fc22c82070292) (w 0xa62037c0250942 0x61c04881df0392 0x2b409e811b037a 0x1aec0a28689017a))) (q (q (w 0x52414781010e76 0x1fc03780750302 0x1be10380250942 0x60418781670c51) (w 0x128403f806f004e 0x10a4089406f804a 0xe840478351022e 0x116406182af019e)) (q (w 0x14c01284a100fe 0xfc4e68328811f 0x128403f8181088e 0xfe012808f00de) (w 0x47408d80730651 0x81c05a84290452 0x1bc250807f0302 0x9401f8689011e)))) (q (q (q (w 0xd340798264807f 0x2374469819b1272 0x57c1588143056e 0xc40888139031a) (w 0xce40c788cf01de 0x25d41878711072e 0x9c0b280750302 0x1fc22c806f007e)) (q (w 0x49a018c0250942 0x1fc22380310386 0xfe31780250942 0xb1c18e80b507bd) (w 0xac1878663031e 0xc401f80270302 0x96250807f004a 0x18a2015c0a50569))) (q (q (w 0x189c01583ed026e 0xfe1f681368063 0x15f2033c0670055 0xf7c2db81530036) (w 0x3dc13680af0a26 0x45c214876f016a 0x81c1e280670c5a 0x9a033c0250c6a)) (q (w 0xc401580670256 0x1be010863080cf 0x189c01880670056 0x94081868e8063) (w 0xc429d827701b6 0xeec3cc40678056 0x19c3ca843f057e 0x3ac0548a5f020a)))))) (q (q (q (q (q (w 0xac01880db00ea 0xa1c0fe824a80cf 0x1b441388073854e 0x3ac08280a900ce) (w 0x36c29d807514be 0x17a03fc02b0062 0xbbc08c81890926 0x86446083e3053a)) (q (w 0x5843e4898d045a 0x24840f88947032e 0x2540d580f90f52 0x9422c8027078e) (w 0xac01880db0a76 0x94084821e80bf 0xac01880db0a76 0x4140548072811f))) (q (q (w 0x36c29d8a5f01d6 0x18c2039c02b0062 0x1ca048c07f00be 0x24404786d104e2) (w 0x17c015803101b6 0x72c0d5405f80fe 0xac0128067004e 0x12012c05f0062)) (q (w 0x36c1f680250206 0x19c2002c02b0062 0x19c2012c66305fe 0x38a013c6630e6a) (w 0xdf419e807707c2 0x5c07d8a5d02e6 0x14c29e80eb078e 0x6c3aa402b800a)))) (q (q (q (w 0xf7c224865f073e 0x1e5455a842108d6 0xac01382450852 0x3b408283230aea) (w 0x14c29e80eb0152 0x26541de401b800a 0x3b408280eb018e 0x10fc18789751152)) (q (w 0x189a00dc01b119a 0xe0c4c64027925e 0x222c1718a330676 0x9c314402b861e) (w 0x3a200dc01b0192 0x9e06a80bb0232 0x145c28981530241 0x10a412286790cbe))) (q (q (w 0x9405a8ab50f32 0xc8c00283ed004e 0x194007897500e2 0x6e318801b00da) (w 0x55a012c0b30009 0xfc330810b03ce 0x6e00d8629000a 0xfb433381370ce9)) (q (w 0x29c1be401b8036 0x11544c6841b1466 0x248445b87b70f52 0x14ec06d83c7128e) (w 0xf940548024804f 0xcc1e3898d0216 0x36c1e3894703ea 0x9601387a90a76))))) (q (q (q (q (w 0x1edc013c98d07c9 0x1ea401282a90063 0x14ec06d83c7128e 0x18b200dc6290036) (w 0x18c4314801b156a 0x140f080848037 0xfe09b8626804b 0xf3c22989330a5d)) (q (w 0x14ec3e08a230436 0x19e050800480bf 0x29c02f854f01e9 0x39c39c8069001e) (w 0x1ccc54f86330066 0x144f3862d016a 0x9c406d853b0506 0x4b44e886348067))) (q (q (w 0x39416f8191065e 0x6e437d405f880a 0x434164842506b6 0x18b402f862b0e4e) (w 0x144408d80cb0bf6 0x1d2411586330b02 0x2a439981bd10ce 0x19c2f8860b0066)) (q (w 0x14ec06d8271004a 0x6c1f68005007e 0x1b4041401b8c52 0x19400b800c804b) (w 0xe44334400d81b2 0xb1c31a80050ec6 0x10fc0068173067a 0x364032831107fe)))) (q (q (q (w 0x3602980050a7a 0x18b444380070edd 0x5c3138005029a 0x704319400787da) (w 0x1edc3d64033800a 0x1d8c16382450cc6 0x1400380330cd2 0x13b40e38004800f)) (q (w 0x3400386348067 0xda417840078c62 0x1e4460838d04aa 0x2406c82d311b6) (w 0x18b2004c30f0a6e 0x141008633048a 0x25d4007802b0c62 0x840038009004a))) (q (q (w 0x40c31a40078036 0x5ba006c00701b6 0x32012c01b022a 0x1e0038025027e) (w 0x652006c0330c69 0x67c0bb81750b76 0x215c016815901ee 0x2064078875f0076)) (q (w 0x343134025800a 0x251c01380b0801b 0xf1c1da87b70a6e 0x48c0444027801a) (w 0x3c0a580c10c66 0x9c06480d50f3a 0x341e383b5000a 0x1bc00d402788b2)))))))) (q (q (q (q (q (q (q (w 0x2ac0aa4027804e 0xab40d185d51506 0x1124221856506de 0xe8401281c50526) (w 0x6cc00684a107da 0x1c01380051032 0x16313801b00de 0x1ea402889470061)) (q (w 0x3606d853b078e 0x116400680390c59 0x18c400280070036 0x294002c01b0042) (w 0x18ac00b8632800f 0x1c00282b4801b 0x1e1478214800b 0x219406b86cf0199))) (q (q (w 0x34235839b1126 0x1d441b6841f0216 0x16a006c0050826 0x38404b800b0896) (w 0x1410683c7002e 0xc5404f800e8017 0x11aa00dc537076a 0x3433783a10476)) (q (w 0x140148413083e 0x199c232869a801b 0xa4241800d0cea 0x6c005840b002e) (w 0xf1c10684130ea2 0x36c01a400b800a 0x14070800b0a76 0x1a1a006c3610017)))) (q (q (q (w 0x140b5401b80fa 0x5ec0af86ae8043 0xa3c2b686a309d6 0x141e684470116) (w 0x1a7421b8262804b 0x6c010866d004a 0xea411982370896 0x5c07080970642)) (q (w 0x4ec351401b800a 0x5c343808b0043 0x9e35b8634804b 0xae0028017042d) (w 0x9c015807b0101 0x6c24180250006 0xd1431b401b8c5e 0x14070801b0c62))) (q (q (w 0x6dc04586308037 0x6c33d866f068a 0x5c005800d0c5e 0x2e00280e10052) (w 0xa3c0d380c903fd 0x1ac0b8400d89da 0x42c0464017801e 0xffc043828a8037)) (q (w 0x13c0c680d9067e 0x1d41e8810f002e 0x25c024816502fe 0x5f40cd4025800a) (w 0x4e41c5815d079a 0x9e0028063031a 0x8bc09c815f0799 0x9c007801700d6))))) (q (q (q (q (w 0x792013c0050092 0xa9c221842b04d6 0x15b4078846b143e 0x1fcc1d0828f0216) (w 0x6a015c67d0cc6 0x27fa00dc28f10ae 0x42c432888f0742 0x19ac33082db09da)) (q (w 0x120c015801b063a 0x94013817b0016 0xa842ba862f012e 0x1d8200dc00508b2) (w 0x5400d402583de 0xa4314401b8c4e 0x15c1cc402d800a 0x1405480bf0172))) (q (q (w 0x6e00d802c8063 0xaa019c15d0271 0x4013817b02fe 0xae00280970016) (w 0x15d40158015023d 0x2c150801b08b2 0xfb401481488057 0x6c01cc0050016)) (q (w 0xbc11b401b8056 0x294417a862e8057 0x1a2422781d8805f 0x14f400584410116) (w 0x2c220802f0cfa 0x6c00580610a7a 0x14005802a805f 0x40ec862e8057)))) (q (q (q (w 0x6c017828f1376 0x81410e402f8216 0x32406c8243001e 0x26c00d403b800a) (w 0x2944093402f805e 0xfe017801b0016 0x19841d085a10a11 0x6c0ec81ef007e)) (q (w 0x13e002802f04d2 0x1984027808b0c5d 0xc017866b007e 0x14119401b8036) (w 0xfe0028230805f 0x2e2027c005046d 0x1405f4051800a 0x15e00280c480a7))) (q (q (w 0x98a02dc0050425 0x14184405f800a 0x196002832080c3 0xf32033c0050759) (w 0x141204069800a 0x1b6002840080d7 0xd2037c005085d 0x142194035800a)) (q (w 0x1ce00283d480e3 0x12a03cc00501c1 0x14196404b800a 0x1f6002838e80f7) (w 0x102a03fc005041d 0x140094081800a 0x20e00280968027 0x10a014c0050051)))))) (q (q (q (q (q (w 0x140994043800a 0x1060028040810b 0x41a043c0050261 0x140224089800a) (w 0x1260028048808b 0xc6200ec0050039 0x14117408d800a 0x24600280d2811f)) (q (w 0x76a049c00501bd 0x1410e4095800a 0x16002824e812f 0x1240bf86e9002d) (w 0x18c01940998106 0x124015801700d2 0x3f415540178106 0xaa019c28f12da))) (q (q (w 0x6940bd80270aa2 0x10242b540278106 0x11c314402b8a92 0xeec3d086aa8137) (w 0x28600d8630813f 0x296005800d0d1d 0x294013c12f004d 0x296050800b0406)) (q (w 0x19ba04cc0990141 0xd6c1eb40a7801a 0xe7416485fb0a0a 0xbdc0a886fb0b02) (w 0xb0c170850f0a92 0x7a414781a90d62 0x120c053809b09da 0x29404c80a1008e)))) (q (q (q (w 0x99c018804e814f 0x162018c96d0066 0x61430f81450076 0x20c02481df03e6) (w 0xf6454889fc8077 0xec0198ac10062 0x1a1400b828f003a 0x20c04c80a70cf2)) (q (w 0x9c05280a1008e 0x25c00740178142 0xbcc1ff80ff01b2 0x15a421f850d0952) (w 0x18d200ec4ed0e1e 0x28404d8017000e 0xf6404e8054800f 0x18aa013c26103c6))) (q (q (w 0x9a018c0a1025e 0x2b04019826b04e6 0x6c005862d152a 0xc400b81ef051e) (w 0x26c0504007800e 0x2c3164007800e 0x1e313800701a2 0x20c0378049001d)) (q (w 0x6ec0c24017800e 0x1bc00b85f300c6 0x1a4003815b0106 0xaaa00bc007011a) (w 0x14ec0208005050e 0x6e00b81ef000e 0x14243eb80a30269 0x120c42f8893151a))))) (q (q (q (q (w 0x5c00381ef0082 0x12c005868f09da 0x6c317400b800e 0x5c000800a802f) (w 0x19e4143801c8017 0x12c01480050122 0x18bc003853b0016 0x1c0058038800f)) (q (w 0x25ec05b82aa800f 0x2e147810b01ae 0x5e02b8085005d 0xa8a005c00b0c55) (w 0x2a2428786ab036a 0xa3c216802b081e 0x2400686348037 0x23c021800f0016))) (q (q (w 0x189c147802508d2 0x66a004c6290c62 0x1b4027825f010e 0x1a4047800f00a2) (w 0x14ec0498005008a 0x1cc03e83fe8017 0x1eec0a0401d8a76 0xa9c133806b00c2)) (q (w 0x16c00282870016 0x2400380410a76 0x1622002c62f0c52 0x12004c2d109ba) (w 0x36c01a40058052 0x962f981dc8017 0x147c038855300bd 0x9e0fb81790a8a)))) (q (q (q (w 0x4a015c01f0cf5 0x19c01f81410aa6 0x1c37f805b00ca 0xbe02e866c8027) (w 0xf414482dd069d 0x1a8c0c0811902d2 0x1a1c03a80ef05ea 0x15d40eb80790056)) (q (w 0x24040038005003e 0x1401584470216 0xae002802b002a 0x401580370ce1) (w 0x1e4012402b800a 0xac017805b002e 0x1a1a00bc00507da 0x12840458173037e))) (q (q (w 0x8c010800707da 0x1fc00f80670282 0x5c003805b00f2 0x141f6802b005e) (w 0x10418581ae802f 0xac01780170ce2 0x1422383ed0002 0x19dc094869e8003)) (q (w 0x9a00bc0070006 0xc342801f80f2 0x5442a86788043 0x5e2238016802b) (w 0x8e147840d0009 0x8c08589010041 0x132010c005088e 0xc0028021003e))))))) (q (q (q (q (w 0x5400b40218002 0x840008003000a 0x5e04a8088802b 0x19aa00fc01f0cc2) (w 0x7c191808b002e 0x4c31340038006 0x1400a800300f2 0xbd433840038002)) (q (w 0x429e80d10882 0x4e001800507da 0x111c009845f0cc5 0x429e80d10882) (w 0xa4001800507da 0x143443940018c62 0xe008812504b6 0x14c23687d1001d))) (q (q (w 0x7403d807700d2 0x114005809100fa 0xf72002c53b01b6 0x66416380c9013e) (w 0xcc5608273058a 0x7bc54a8003075e 0xa3c00080dd0f7e 0x64c35540038a6e)) (q (w 0x2445c83d709e2 0x18ac166801b0032 0x18b400686350006 0x18bc3138081051e) (w 0x1c00084590c66 0x18bc00280008007 0xe01680030542 0x60008285055e)))) (w 0x82510005 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  intro h12 h14 h15 h28 h44 h52 h58 h59 h62 h63 h64 h76 h79 h92 h108 h120 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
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
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u56 := (R (R (R Z3977 u15 15) u79 79) u120 120)
  have u126 := (R (R (R Z3979 u15 15) u62 62) u79 79)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2691909 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1231 u120 120),(R Z2219 u108 108),Z3817⟩,⟨Z336,(R u126 Z1541 126),(R u121 Z2516 121),Z4105⟩,⟨(R (R u14 Z692 14) u142 142),Z1785,(R u56 Z2869 56),(R (R u14 Z692 14) u142 142)⟩,⟨Z1028,(R u101 Z1985 101),Z3323,Z1028⟩⟩,⟨⟨(R u65 Z63 65),Z1293,Z2330,Z3915⟩,⟨(R u65 Z443 65),Z1606,Z2594,Z4145⟩,⟨Z897,(R Z1817 u97 97),(R u121 Z2938 121),Z897⟩,⟨(R u21 Z1078 21),(R u56 Z2028 56),Z3491,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2383,Z4023⟩,⟨(R u76 Z500 76),Z1656,Z2676,(R u76 Z500 76)⟩,⟨(R Z932 u81 81),(R Z1870 u108 108),(R (R (R Z3101 u92 92) u108 108) u122 122),(R Z932 u81 81)⟩,⟨(R u21 Z1131 21),(R u57 Z2074 57),Z3610,(R u21 Z1131 21)⟩⟩,⟨⟨Z174,(R u85 Z1488 85),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4053⟩,⟨(R Z564 u79 79),Z1752,(R u56 Z2769 56),(R Z564 u79 79)⟩,⟨Z970,(R u101 Z1934 101),(R u63 Z3225 63),Z970⟩,⟨Z1187,Z2161,Z3666,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1242 57),(R u37 Z2278 37),Z3868⟩,⟨Z400,Z1554,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4114⟩,⟨(R u14 Z792 14),Z1796,(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),(R u14 Z792 14)⟩,⟨(R Z1039 u92 92),(R u101 Z1996 101),Z3328,(R Z1039 u92 92)⟩⟩,⟨⟨(R u65 Z67 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u14 Z2342 14),(R (R Z3966 u15 15) u79 79)⟩,⟨Z459,(R (R Z1630 u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z459⟩,⟨Z901,Z1831,(R u121 Z2942 121),Z901⟩,⟨(R u21 Z1085 21),Z2042,Z3500,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1389 u92 92),(R u63 Z2390 63),Z4027⟩,⟨Z512,Z1723,Z2683,Z512⟩,⟨Z943,(R u101 Z1889 101),(R u63 (R u57 Z3117 57) 63),Z943⟩,⟨(R u21 Z1142 21),(R u121 Z2096 121),Z3632,(R u21 Z1142 21)⟩⟩,⟨⟨(R u76 Z178 76),Z1501,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4057⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z1756,(R (R Z2802 u117 117) u120 120),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z981,(R u101 Z1938 101),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191),Z981⟩,⟨(R u56 Z1195 56),(R Z2168 u122 122),Z3690,(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨Z35,(R Z1256 u17 17),(R Z2299 u173 173),Z3902⟩,⟨Z405,(R u63 Z1562 63),Z2580,Z4121⟩,⟨(R u76 Z820 76),Z1800,(R u57 Z2925 57),(R u76 Z820 76)⟩,⟨(R u21 Z1046 21),(R u101 Z2000 101),Z3372,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1337 u92 92) u122 122),(R u126 Z2358 126),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u14 Z476 14),Z1640,Z2630,(R u14 Z476 14)⟩,⟨Z920,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u121 Z3027 121),Z920⟩,⟨(R u85 Z1107 85),Z2050,Z3506,(R u85 Z1107 85)⟩⟩,⟨⟨Z139,Z1393,Z2409,Z4038⟩,⟨(R (R Z534 u12 12) u15 15),Z1729,Z2693,(R (R Z534 u12 12) u15 15)⟩,⟨Z954,(R u37 Z1906 37),(R u126 Z3199 126),Z954⟩,⟨(R u85 Z1156 85),Z2117,Z3642,(R u85 Z1156 85)⟩⟩,⟨⟨(R u76 Z185 76),(R u14 Z1512 14),(R Z2482 u108 108),Z4068⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R Z1763 u97 97),(R u63 (R u56 Z2814 56) 63),(R (R (R Z665 u69 69) u78 78) u79 79)⟩,⟨(R Z988 u81 81),(R u37 Z1960 37),(R u126 Z3303 126),(R Z988 u81 81)⟩,⟨(R u56 Z1201 56),Z2185,Z3765,(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 Z1274 121),(R u101 Z2316 101),Z3908⟩,⟨(R u1 Z421 1),Z1580,(R Z2589 u122 122),Z4133⟩,⟨(R (R Z827 u78 78) u79 79),Z1810,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R Z827 u78 78) u79 79)⟩,⟨(R u85 Z1066 85),(R u56 Z2019 56),Z3430,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1341,(R u126 Z2369 126),Z4017⟩,⟨(R u76 Z488 76),Z1648,Z2644,(R u76 Z488 76)⟩,⟨Z926,(R Z1865 u108 108),(R u121 Z3040 121),Z926⟩,⟨(R u85 Z1111 85),(R Z2061 u120 120),Z3524,(R u85 Z1111 85)⟩⟩,⟨⟨Z160,(R u21 Z1458 21),Z2435,Z4042⟩,⟨(R u76 Z547 76),(R Z1735 u33 33),(R Z2699 u120 120),(R u76 Z547 76)⟩,⟨(R Z962 u17 17),(R u37 Z1911 37),(R u126 (R Z3206 u122 122) 126),(R Z962 u17 17)⟩,⟨(R u85 Z1168 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3651,(R u85 Z1168 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u126 Z1530 126),(R Z2487 u108 108),Z4072⟩,⟨(R u14 Z683 14),Z1773,Z2851,(R u14 Z683 14)⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u37 Z1971 37),Z3318,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1216,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3774,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R Z1232 u120 120),(R Z2220 u108 108),Z3823⟩,⟨(R (R Z350 u69 69) u79 79),(R u126 Z1544 126),Z2541,Z4106⟩,⟨(R (R u14 Z696 14) u142 142),(R Z1787 u33 33),(R u56 Z2875 56),(R (R u14 Z696 14) u142 142)⟩,⟨Z1031,(R u101 Z1986 101),Z3325,Z1031⟩⟩,⟨⟨(R u65 Z64 65),Z1305,(R u14 Z2333 14),(R (R Z3963 u15 15) u79 79)⟩,⟨(R u65 Z446 65),Z1614,Z2606,Z4151⟩,⟨Z898,Z1818,(R u121 Z2939 121),Z898⟩,⟨(R u21 Z1080 21),(R u56 Z2030 56),Z3495,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R u63 Z2385 63),Z4024⟩,⟨(R u76 Z501 76),(R Z1657 u92 92),Z2677,(R u76 Z501 76)⟩,⟨(R Z934 u81 81),(R u37 Z1873 37),(R (R (R Z3102 u92 92) u108 108) u122 122),(R Z934 u81 81)⟩,⟨(R u21 Z1133 21),(R u57 Z2076 57),Z3611,(R u21 Z1133 21)⟩⟩,⟨⟨(R u76 Z175 76),(R u85 Z1490 85),(R (R Z2457 u44 44) u176 176),Z4054⟩,⟨(R u76 Z592 76),Z1753,(R (R Z2778 u53 53) u62 62),(R u76 Z592 76)⟩,⟨Z971,(R u101 Z1935 101),(R u63 Z3227 63),Z971⟩,⟨(R u56 Z1189 56),(R (R Z2164 u108 108) u122 122),Z3668,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u57 Z1245 57),(R u37 Z2281 37),(R (R Z3897 u15 15) u79 79)⟩,⟨Z402,(R u63 Z1557 63),(R (R (R Z2565 u52 52) u58 58) u178 178),Z4115⟩,⟨(R u14 Z793 14),Z1797,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),(R u14 Z793 14)⟩,⟨(R Z1040 u92 92),(R u101 Z1997 101),Z3351,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u14 Z2344 14),(R (R Z3969 u15 15) u79 79)⟩,⟨(R u14 Z465 14),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),(R u14 Z465 14)⟩,⟨Z903,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u121 Z2943 121),Z903⟩,⟨(R u21 Z1086 21),Z2044,Z3501,(R u21 Z1086 21)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1390 u92 92),(R u63 Z2394 63),Z4031⟩,⟨Z528,Z1724,Z2687,Z528⟩,⟨Z944,(R u101 Z1891 101),(R u63 (R u57 Z3118 57) 63),Z944⟩,⟨(R u21 Z1143 21),(R u121 Z2100 121),Z3635,(R u21 Z1143 21)⟩⟩,⟨⟨(R u76 Z181 76),(R u14 Z1503 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4058⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1758,Z2806,(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z982,(R u101 Z1941 101),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191),Z982⟩,⟨(R u56 Z1197 56),(R (R Z2169 u108 108) u122 122),Z3746,(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u121 Z1265 121),(R u101 Z2304 101),Z3903⟩,⟨(R u1 Z408 1),(R u63 Z1566 63),Z2583,Z4124⟩,⟨(R u76 Z821 76),Z1801,(R u57 Z2926 57),(R u76 Z821 76)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2011,Z3424,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨Z88,(R (R Z1338 u92 92) u122 122),(R u126 Z2361 126),(R (R Z3973 u15 15) u79 79)⟩,⟨(R u14 Z477 14),Z1641,Z2641,(R u14 Z477 14)⟩,⟨Z923,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u121 Z3028 121),Z923⟩,⟨(R u85 Z1108 85),Z2052,Z3517,(R u85 Z1108 85)⟩⟩,⟨⟨Z141,Z1447,Z2413,Z4039⟩,⟨(R u76 Z541 76),Z1730,(R Z2695 u120 120),(R u76 Z541 76)⟩,⟨Z956,(R u37 Z1907 37),(R u126 Z3200 126),Z956⟩,⟨(R u85 Z1157 85),Z2122,Z3644,(R u85 Z1157 85)⟩⟩,⟨⟨Z186,(R u14 Z1514 14),(R Z2483 u108 108),Z4069⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1765,(R u63 (R u56 Z2815 56) 63),(R (R (R Z666 u69 69) u78 78) u79 79)⟩,⟨Z989,(R u37 Z1961 37),(R u126 Z3306 126),Z989⟩,⟨(R u56 Z1202 56),Z2188,Z3767,(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1277 121),(R u101 Z2317 101),Z3909⟩,⟨(R u65 Z434 65),Z1584,(R Z2591 u122 122),Z4134⟩,⟨Z883,Z1811,(R u121 Z2935 121),Z883⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2022,Z3470,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u1 Z102 1),Z1355,(R u126 Z2372 126),Z4018⟩,⟨(R u76 Z489 76),(R Z1653 u92 92),Z2645,(R u76 Z489 76)⟩,⟨Z927,(R Z1866 u108 108),(R u121 Z3041 121),Z927⟩,⟨(R u85 Z1112 85),Z2064,Z3525,(R u85 Z1112 85)⟩⟩,⟨⟨(R Z163 u12 12),(R u85 Z1475 85),Z2439,Z4043⟩,⟨(R u76 Z548 76),(R Z1737 u33 33),Z2753,(R u76 Z548 76)⟩,⟨Z967,(R u37 Z1913 37),(R u126 (R Z3207 u122 122) 126),Z967⟩,⟨(R u85 Z1169 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3661,(R u85 Z1169 85)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u126 Z1533 126),Z2488,Z4076⟩,⟨(R u14 Z684 14),Z1774,(R (R (R Z2853 u117 117) u120 120) u127 127),(R u14 Z684 14)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1972 37),Z3319,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1219,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3810,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1235,(R Z2221 u108 108),Z3854⟩,⟨Z371,(R Z1547 u78 78),Z2551,Z4107⟩,⟨Z777,(R Z1788 u33 33),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z777⟩,⟨(R Z1036 u92 92),(R u101 Z1987 101),Z3326,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z65 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u14 Z2336 14),(R (R Z3964 u15 15) u79 79)⟩,⟨(R u65 Z449 65),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2610,(R u65 Z449 65)⟩,⟨Z899,Z1819,(R u121 Z2940 121),Z899⟩,⟨(R u21 Z1081 21),(R u56 Z2031 56),Z3496,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2387,Z4025⟩,⟨Z505,(R Z1658 u92 92),Z2681,Z505⟩,⟨Z936,(R u37 Z1879 37),(R (R (R Z3104 u92 92) u108 108) u122 122),Z936⟩,⟨(R u21 Z1140 21),(R u57 Z2080 57),Z3612,(R u21 Z1140 21)⟩⟩,⟨⟨(R u76 Z176 76),Z1496,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4055⟩,⟨(R (R u76 Z612 76) u92 92),Z1754,(R u126 Z2796 126),(R (R u76 Z612 76) u92 92)⟩,⟨Z972,(R u101 Z1936 101),(R u63 Z3231 63),Z972⟩,⟨(R u56 Z1191 56),(R (R Z2166 u108 108) u122 122),Z3670,(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u57 Z1248 57),(R u37 Z2284 37),Z3900⟩,⟨Z403,Z1558,(R (R (R Z2567 u52 52) u58 58) u178 178),Z4116⟩,⟨Z797,Z1798,(R u57 Z2923 57),Z797⟩,⟨(R Z1041 u92 92),(R u101 Z1998 101),Z3357,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z69 65),Z1322,(R u14 Z2347 14),(R (R Z3970 u15 15) u79 79)⟩,⟨(R u14 Z466 14),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),(R u14 Z466 14)⟩,⟨(R Z906 u17 17),(R (R Z1840 u44 44) u164 164),(R u121 Z2944 121),(R Z906 u17 17)⟩,⟨(R u85 Z1103 85),Z2046,Z3503,(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1391 u92 92),(R u63 Z2399 63),Z4034⟩,⟨Z532,Z1726,Z2688,Z532⟩,⟨Z945,(R u101 Z1895 101),(R u126 (R u121 Z3137 121) 126),Z945⟩,⟨(R u21 Z1144 21),(R u121 Z2102 121),Z3639,(R u21 Z1144 21)⟩⟩,⟨⟨(R u76 Z182 76),(R u14 Z1506 14),Z2465,Z4062⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R Z1760 u97 97),(R u63 (R u56 Z2811 56) 63),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨(R Z983 u81 81),Z1958,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R Z983 u81 81)⟩,⟨Z1199,Z2170,Z3752,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 Z1268 121),(R u101 Z2311 101),Z3906⟩,⟨(R u1 Z417 1),(R u63 Z1571 63),Z2586,Z4125⟩,⟨(R u76 Z822 76),Z1808,(R u57 Z2927 57),(R u76 Z822 76)⟩,⟨(R u85 Z1060 85),Z2016,Z3427,(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1339 u122 122),Z2366,(R (R Z3974 u15 15) u79 79)⟩,⟨(R u14 Z478 14),Z1642,Z2642,(R u14 Z478 14)⟩,⟨Z924,Z1851,(R u121 Z3029 121),Z924⟩,⟨(R u85 Z1109 85),Z2055,Z3519,(R u85 Z1109 85)⟩⟩,⟨⟨Z151,(R u21 Z1449 21),(R (R Z2432 u79 79) u127 127),Z4040⟩,⟨(R u76 Z542 76),Z1732,(R Z2696 u120 120),(R u76 Z542 76)⟩,⟨(R Z957 u17 17),(R u37 Z1908 37),(R u126 Z3204 126),(R Z957 u17 17)⟩,⟨(R u85 Z1159 85),Z2135,Z3645,(R u85 Z1159 85)⟩⟩,⟨⟨(R u76 Z187 76),(R u14 Z1517 14),(R Z2484 u108 108),Z4070⟩,⟨(R (R (R Z668 u69 69) u78 78) u79 79),Z1770,(R u63 Z2823 63),(R (R (R Z668 u69 69) u78 78) u79 79)⟩,⟨Z990,(R u37 Z1969 37),(R (R Z3315 u120 120) u127 127),Z990⟩,⟨Z1213,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3769,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1282 u81 81),Z2325,Z3910⟩,⟨(R u65 Z437 65),(R (R Z1603 u79 79) u127 127),(R Z2592 u122 122),Z4138⟩,⟨Z894,(R Z1813 u97 97),(R u121 Z2936 121),Z894⟩,⟨Z1076,(R u56 Z2023 56),Z3488,Z1076⟩⟩,⟨⟨(R u1 Z103 1),Z1358,(R Z2377 u78 78),Z4019⟩,⟨Z495,(R Z1654 u92 92),Z2646,Z495⟩,⟨Z929,(R Z1868 u108 108),Z3052,Z929⟩,⟨Z1129,(R u57 Z2067 57),Z3557,Z1129⟩⟩,⟨⟨(R u76 Z172 76),(R u85 Z1481 85),Z2444,Z4047⟩,⟨Z554,Z1749,(R u56 Z2765 56),Z554⟩,⟨Z968,(R u101 Z1932 101),(R u126 (R Z3209 u122 122) 126),Z968⟩,⟨(R u85 Z1170 85),(R (R Z2142 u58 58) u170 170),Z3663,(R u85 Z1170 85)⟩⟩,⟨⟨Z332,Z1537,(R u57 Z2490 57),Z4103⟩,⟨(R u14 Z687 14),Z1775,(R (R (R Z2856 u117 117) u120 120) u127 127),(R u14 Z687 14)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1974 37),Z3321,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1222,(R Z2217 u108 108),Z3811,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z1239 57),Z2222,Z3866⟩,⟨Z399,Z1553,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4111⟩,⟨(R u14 Z791 14),(R Z1791 u33 33),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),(R u14 Z791 14)⟩,⟨Z1038,(R u101 Z1995 101),Z3327,Z1038⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2340,(R (R Z3965 u15 15) u79 79)⟩,⟨Z455,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2613,Z455⟩,⟨Z900,Z1822,(R u121 Z2941 121),Z900⟩,⟨(R u21 Z1083 21),Z2033,Z3498,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1388 u92 92),(R u63 Z2388 63),Z4026⟩,⟨(R Z510 u78 78),Z1712,Z2682,(R Z510 u78 78)⟩,⟨Z941,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3105,Z941⟩,⟨(R u21 Z1141 21),(R u121 Z2093 121),Z3613,(R u21 Z1141 21)⟩⟩,⟨⟨Z177,Z1500,(R (R Z2459 u64 64) u176 176),Z4056⟩,⟨(R (R u76 Z613 76) u108 108),Z1755,(R u126 Z2797 126),(R (R u76 Z613 76) u108 108)⟩,⟨Z980,(R u101 Z1937 101),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191),Z980⟩,⟨Z1193,(R (R Z2167 u108 108) u122 122),Z3689,Z1193⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u57 Z1251 57),(R u37 Z2287 37),Z3901⟩,⟨Z404,(R u63 Z1560 63),Z2579,Z4117⟩,⟨(R (R Z802 u12 12) u15 15),Z1799,(R u57 Z2924 57),(R (R Z802 u12 12) u15 15)⟩,⟨(R u21 Z1044 21),(R u101 Z1999 101),Z3359,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1336 u92 92) u122 122),(R Z2350 u62 62),(R (R Z3971 u15 15) u79 79)⟩,⟨Z469,Z1636,(R (R (R Z2619 u52 52) u59 59) u179 179),Z469⟩,⟨(R Z908 u17 17),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R u121 Z2945 121) u122 122),(R Z908 u17 17)⟩,⟨(R u85 Z1106 85),Z2048,Z3505,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1392 u92 92),(R Z2404 u15 15),Z4035⟩,⟨(R (R Z533 u12 12) u15 15),Z1727,Z2689,(R (R Z533 u12 12) u15 15)⟩,⟨Z946,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u126 (R u121 Z3138 121) 126),Z946⟩,⟨(R Z1154 u151 151),(R u121 Z2106 121),Z3641,(R Z1154 u151 151)⟩⟩,⟨⟨(R u76 Z184 76),Z1511,Z2471,Z4067⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z1761 u97 97),(R u56 Z2812 56),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨(R Z985 u81 81),(R u37 Z1959 37),(R u126 Z3302 126),(R Z985 u81 81)⟩,⟨(R u56 Z1200 56),Z2183,Z3756,(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1271 121),(R u101 Z2313 101),Z3907⟩,⟨(R u1 Z420 1),(R Z1574 u15 15),(R Z2588 u122 122),Z4126⟩,⟨Z823,Z1809,(R u57 Z2928 57),Z823⟩,⟨(R u85 Z1062 85),(R u56 Z2017 56),Z3428,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1340 u92 92) u122 122),(R u126 Z2367 126),(R (R Z3978 u15 15) u79 79)⟩,⟨Z479,Z1646,Z2643,Z479⟩,⟨Z925,Z1860,(R u121 Z3039 121),Z925⟩,⟨(R u85 Z1110 85),(R Z2060 u120 120),Z3521,(R u85 Z1110 85)⟩⟩,⟨⟨Z157,(R u21 Z1452 21),(R (R Z2434 u79 79) u127 127),Z4041⟩,⟨(R u76 Z546 76),(R Z1734 u33 33),(R Z2698 u120 120),(R u76 Z546 76)⟩,⟨(R Z959 u17 17),(R u37 Z1910 37),(R u126 (R Z3205 u122 122) 126),(R Z959 u17 17)⟩,⟨(R u85 Z1166 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3649,(R u85 Z1166 85)⟩⟩,⟨⟨Z190,Z1527,(R Z2486 u108 108),Z4071⟩,⟨(R u14 Z674 14),Z1771,(R u63 Z2824 63),(R u14 Z674 14)⟩,⟨Z992,(R u37 Z1970 37),Z3317,Z992⟩,⟨Z1214,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3773,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1288,Z2329,Z3911⟩,⟨(R u65 Z440 65),(R (R Z1605 u79 79) u127 127),(R Z2593 u122 122),Z4141⟩,⟨Z896,(R Z1814 u97 97),(R u121 Z2937 121),Z896⟩,⟨(R u21 Z1077 21),(R u56 Z2025 56),Z3489,(R u21 Z1077 21)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2382,Z4022⟩,⟨(R u76 Z499 76),(R Z1655 u92 92),Z2675,(R u76 Z499 76)⟩,⟨(R Z930 u81 81),(R Z1869 u108 108),(R (R Z3099 u108 108) u122 122),(R Z930 u81 81)⟩,⟨(R u21 Z1130 21),(R u57 Z2070 57),Z3560,(R u21 Z1130 21)⟩⟩,⟨⟨Z173,(R u85 Z1487 85),Z2450,Z4050⟩,⟨Z558,Z1750,(R u56 Z2766 56),Z558⟩,⟨Z969,(R u101 Z1933 101),(R u126 (R Z3210 u122 122) 126),Z969⟩,⟨Z1182,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3665,Z1182⟩⟩,⟨⟨Z333,(R u126 Z1539 126),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4104⟩,⟨(R u14 Z690 14),Z1782,(R u56 Z2862 56),(R u14 Z690 14)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R Z1983 u167 167),Z3322,(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1225,(R Z2218 u108 108),Z3816,Z1225⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
