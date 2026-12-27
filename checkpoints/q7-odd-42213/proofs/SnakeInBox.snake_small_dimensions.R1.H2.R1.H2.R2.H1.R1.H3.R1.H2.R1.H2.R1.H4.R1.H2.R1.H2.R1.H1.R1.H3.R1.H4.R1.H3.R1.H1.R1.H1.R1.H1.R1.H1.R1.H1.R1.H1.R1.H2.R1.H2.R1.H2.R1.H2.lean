import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (lf 57349) (lf 7449600047) (lf 14832853147) (lf 3359007)) (node (lf 113261375774854) (lf 12685107379) (lf 140202699612375) (lf 3490135)) (node (lf 47830836371463) (lf 5839052807) (lf 16040911023) (lf 16644243480)) (node (lf 123705863905425) (lf 14027448465) (lf 139104127525053) (lf 16912449603))) (node (node (lf 78582687194285503361908741) (lf 1466419) (lf 68725987057693) (lf 3375413)) (node (lf 46730922074131) (lf 1564735) (lf 9445746397716005191840) (lf 3457381)) (node (lf 1261021641035644936) (lf 1679555) (lf 1007667) (lf 1335326)) (node (lf 125906229502117) (lf 8043744303020015894674) (lf 9445881521099734106302) (lf 15436906596))) (node (node (lf 10134560903) (lf 1387137825643986964) (lf 139103322218701) (lf 3408193)) (node (lf 83418980840616371454885892) (lf 140200551833775) (lf 16040911047) (lf 3219847)) (node (lf 7969822186296669536392) (lf 15906513101) (lf 16712130791) (lf 1597603)) (node (lf 162730942447652) (lf 1540282755446358086) (lf 3195139) (lf 17047683198))) (node (node (lf 139273) (lf 105015777091735) (lf 69825498701903) (lf 3162443)) (node (lf 6641530511650192507012) (lf 1859779) (lf 68726792429613) (lf 116557896908816)) (node (lf 1279072873654468628) (lf 7449731087) (lf 8523833435) (lf 116560447045686)) (node (lf 3288703013) (lf 136904298930391) (lf 3178773) (lf 3288703013)))) (node (node (node (lf 1204357) (lf 11745419407) (lf 1810525) (lf 3309863)) (node (lf 7674638256168252850316) (lf 103916399665309) (lf 1843297) (lf 3178845)) (node (lf 84023517546408279781031942) (lf 127007486173319) (lf 140203773452495) (lf 10940022812)) (node (lf 811043) (lf 15101206673) (lf 1139548160517701820) (lf 14227955796))) (node (node (lf 13221568645) (lf 3959873587) (lf 68725718491165) (lf 3506485)) (node (lf 15944596496389) (lf 4228309039) (lf 1859683) (lf 3244397)) (node (lf 153933305774088) (lf 1794243) (lf 2056439) (lf 14227767326)) (node (lf 1026919682161262724) (lf 1531274456545771540) (lf 141304359002361) (lf 138553766936676))) (node (node (lf 11208417415) (lf 103916265447573) (lf 121510330736797) (lf 3522881)) (node (lf 117108525670547) (lf 21475344432) (lf 2040037) (lf 3441021)) (node (lf 32437673631771) (lf 13758931085) (lf 17114783959) (lf 15302156388)) (node (lf 385069) (lf 122610110882003) (lf 3293443) (lf 385069))) (node (node (lf 83572078723204) (lf 9076626847213796245654) (lf 52232909938719) (lf 3293515)) (node (lf 30238247673875) (lf 6778691653) (lf 15906676941) (lf 85772107743256)) (node (lf 6936696433977169445004) (lf 16040714439) (lf 16980598971) (lf 12214689846)) (node (lf 12685025453) (lf 123709622493337) (lf 3277079) (lf 12685025453)))) (node (node (node (lf 1335431) (lf 1450033) (lf 68725718605909) (lf 3506473)) (node (lf 82814444134824463330082835) (lf 139100905971885) (lf 193520556818524) (lf 3375457)) (node (lf 118207768879239) (lf 5436399625) (lf 2105583) (lf 13087506460)) (node (lf 1859747) (lf 5704933395) (lf 1720444884832075838) (lf 139652204838996))) (node (node (lf 13221666949) (lf 12148170899) (lf 139103322218715) (lf 3424567)) (node (lf 46730922074117) (lf 8523341871) (lf 1603340847750594596) (lf 3244399)) (node (lf 101715631349909) (lf 6241787981) (lf 2056419) (lf 1884190)) (node (lf 10846928735012479320070) (lf 119311307530389) (lf 141304358969569) (lf 2031846))) (node (node (lf 1122313) (lf 846776247694688404) (lf 9298154428528259072156) (lf 3293511)) (node (lf 117108525703317) (lf 2621488) (lf 876643) (lf 3359103)) (node (lf 10404369013426501156891) (lf 8707854109071898083468) (lf 16577650871) (lf 2031651)) (node (lf 1433773) (lf 8191327264458147414166) (lf 3416479) (lf 1433773))) (node (node (lf 95118293082253) (lf 136901614297269) (lf 69825364353055) (lf 3391829)) (node (lf 47830836387863) (lf 55531042021381) (lf 15906480301) (lf 100065759117336)) (node (lf 52231030431771) (lf 1712209) (lf 2072701) (lf 14227767363)) (node (lf 15906349229) (lf 1117012018962530456) (lf 3424537) (lf 15906349229)))) (node (node (node (lf 873787397950718084) (lf 401425) (lf 68725987057749) (lf 3244331)) (node (lf 7748434236364146507923) (lf 1135011022429913260) (lf 123710025212065) (lf 3514795)) (node (lf 819738705199775878) (lf 180325276221448) (lf 1941681) (lf 15436316700)) (node (lf 3557072901) (lf 14698586323) (lf 141304358756543) (lf 125359358771296))) (node (node (lf 2617434119) (lf 6863008549520194945170) (lf 139103053766813) (lf 3391803)) (node (lf 46732801187861) (lf 69823216705567) (lf 15369543845) (lf 3482023)) (node (lf 119309428007049) (lf 7315497029) (lf 1859763) (lf 16912449566)) (node (lf 819750800901554310) (lf 972894631594852500) (lf 17249050849) (lf 2031851))) (node (node (lf 1677795333) (lf 1396149973036711974) (lf 53332690034719) (lf 3424585)) (node (lf 99516339626117) (lf 811075) (lf 1925347) (lf 3506559)) (node (lf 102265051635858) (lf 7449747535) (lf 2056315) (lf 125356405981236)) (node (lf 1925295) (lf 9076798001593970114710) (lf 3547567) (lf 1925295))) (node (node (lf 918828892453707908) (lf 136351858475160) (lf 140202833862875) (lf 3539285)) (node (lf 30238650327059) (lf 1026932878448541828) (lf 69826438094895) (lf 123155503644696)) (node (lf 10551960982613777367054) (lf 6510223377) (lf 1711436586065690716) (lf 1884227)) (node (lf 3288719399) (lf 6376087579) (lf 3293467) (lf 3288719399))))) (node (node (node (node (lf 155653) (lf 11879702695) (lf 14967070931) (lf 3440927)) (node (lf 6493974569610265067656) (lf 12685107355) (lf 140202699579599) (lf 3539287)) (node (lf 47832447049751) (lf 12027664488512300269574) (lf 17114718415) (lf 138548666662936)) (node (lf 88521156264080) (lf 15101206733) (lf 1153060609606910172) (lf 123159530176596))) (node (node (lf 9463472261) (lf 3691421747) (lf 68725718556749) (lf 3391797)) (node (lf 29139004465171) (lf 4228341815) (lf 9445746397716005126304) (lf 3506533)) (node (lf 153933305790484) (lf 1794253) (lf 811091) (lf 12214255646)) (node (lf 125906229436549) (lf 1744981) (lf 9445881521099733975230) (lf 15301697636))) (node (node (lf 11208302727) (lf 1387137825643986964) (lf 123709890863261) (lf 3440961)) (node (lf 86321931657363) (lf 105015844192430) (lf 9076870067985174806694) (lf 3375485)) (node (lf 7969822190145161576584) (lf 14027432077) (lf 16712130775) (lf 14228414548)) (node (lf 162730271342600) (lf 1540282755446358038) (lf 3227907) (lf 139654889193596))) (node (node (lf 204809) (lf 7010591510958326464662) (lf 53332689936415) (lf 3195211)) (node (lf 7822122132367603810436) (lf 1613893) (lf 13429720636300764741676) (lf 15436218384)) (node (lf 88521223397525) (lf 14027448519) (lf 8523833403) (lf 123157516910646)) (node (lf 7315267629) (lf 123709622509721) (lf 3277077) (lf 7315267629)))) (node (node (node (lf 1335429) (lf 16040452263) (lf 53332555817045) (lf 3408169)) (node (lf 7674638256168252850312) (lf 139100906021045) (lf 53332690051153) (lf 3277149)) (node (lf 100615582834835) (lf 127008023044231) (lf 140203773452463) (lf 98966515908636)) (node (lf 1351843) (lf 1728595) (lf 1153060608667254972) (lf 15772319828))) (node (node (lf 11074117765) (lf 3691405331) (lf 105180088500219139439820828) (lf 3522869)) (node (lf 29139004497941) (lf 4228309023) (lf 8634112179769926238370) (lf 3309933)) (node (lf 119307280507029) (lf 1053962173398220994) (lf 2023651) (lf 14362001438)) (node (lf 1368103) (lf 1531270608053633044) (lf 17249067261) (lf 139653278580836))) (node (node (lf 13355901063) (lf 846777897163571364) (lf 139103053717661) (lf 3547567)) (node (lf 117110136283283) (lf 21475344432) (lf 16644882660) (lf 3473789)) (node (lf 50029859676187) (lf 15906611405) (lf 17114783927) (lf 1884195)) (node (lf 483373) (lf 119311441748119) (lf 3318163) (lf 483373))) (node (node (lf 83572548509830) (lf 9076653869361651826838) (lf 69825364451359) (lf 3342667)) (node (lf 47830433718291) (lf 5704818693) (lf 15906676909) (lf 10200793112)) (node (lf 8117288054694580748428) (lf 16040845519) (lf 17114816731) (lf 16644489270)) (node (lf 12684992677) (lf 136903762026649) (lf 3293463) (lf 12684992677)))) (node (node (node (lf 1597575) (lf 401455) (lf 51133398294557) (lf 3522857)) (node (lf 10134659219) (lf 139100905971869) (lf 1585320401457348688) (lf 3408225)) (node (lf 118209782161559) (lf 180325276237892) (lf 1958065) (lf 116558702215196)) (node (lf 1351717) (lf 6107619411) (lf 1720444884831944766) (lf 15436791894))) (node (node (lf 13221798021) (lf 12550856883) (lf 123709890977949) (lf 3506487)) (node (lf 46732801155093) (lf 8523341855) (lf 1603336999258325028) (lf 3285391)) (node (lf 119307280490633) (lf 7315529805) (lf 2056403) (lf 876574)) (node (lf 100617059360903) (lf 121510330671253) (lf 17249067233) (lf 16913318012))) (node (node (lf 1677795335) (lf 846777897163456660) (lf 1826911) (lf 3342663)) (node (lf 99516071190661) (lf 565315) (lf 1007723) (lf 3383707)) (node (lf 10404369013426366930962) (lf 1695823) (lf 16712130745) (lf 2031779)) (node (lf 1532077) (lf 9076798002144061571222) (lf 3449251) (lf 1532077))) (node (node (lf 112710479126669) (lf 136901614297241) (lf 105784551419033653416149022) (lf 3424597)) (node (lf 30238247673863) (lf 125908377247941) (lf 139104127590573) (lf 13087473688)) (node (lf 52231030431767) (lf 6510223439) (lf 1711436586065690716) (lf 15033983072)) (node (lf 15906218125) (lf 1117015867454570648) (lf 3473689) (lf 15906218125)))) (node (node (node (lf 1089541) (lf 11879702673) (lf 53332555767837) (lf 3260715)) (node (lf 1220629) (lf 1135011022429913244) (lf 123710025113761) (lf 3539297)) (node (lf 963853893275631750) (lf 647245) (lf 1153052362329948336) (lf 16644276252)) (node (lf 6778429477) (lf 14295916691) (lf 140204578693311) (lf 15436873824))) (node (node (lf 4764917767) (lf 1482805) (lf 123709890928845) (lf 3277119)) (node (lf 46732801122309) (lf 69823216672799) (lf 130307497435301) (lf 3252619)) (node (lf 6789122479188201341064) (lf 7315628109) (lf 1728691) (lf 17046683678)) (node (lf 1035923583015338118) (lf 990909030104334484) (lf 17249018081) (lf 16912449643))) (node (node (lf 1677795333) (lf 1396149973036711958) (lf 53332690001999) (lf 3457353)) (node (lf 117108525670533) (lf 1614019) (lf 2056427) (lf 3539327)) (node (lf 119859250946194) (lf 6375989319) (lf 8523849851) (lf 15436513332)) (node (lf 1532067) (lf 123709622509781) (lf 3383707) (lf 1532067))) (node (node (lf 1171471) (lf 136351858458776) (lf 123710025162959) (lf 3359063)) (node (lf 47830836371475) (lf 1026937276495052932) (lf 1648378493627121710) (lf 125354526933016)) (node (lf 88521223381137) (lf 12396644407632502292496) (lf 208915598770268) (lf 1884355)) (node (lf 4228259887) (lf 104576584825608357357961242) (lf 3326235) (lf 4228259887))))) (node (node (node (node (lf 9518817198302440767492) (lf 12819243183) (lf 16846151899) (lf 3211559)) (node (lf 7674566190327676371080) (lf 16845873339) (lf 1008928926708973774) (lf 3359067)) (node (lf 47832446984199) (lf 127008023109831) (lf 17114718383) (lf 139648178307096)) (node (lf 303139) (lf 123709085556881) (lf 1153060609606910140) (lf 125358553464916))) (node (node (lf 10000343173) (lf 3959857203) (lf 51132995575837) (lf 3424565)) (node (lf 46731190509587) (lf 4228341791) (lf 9445746397715736690848) (lf 3539301)) (node (lf 1261021641035644936) (lf 1695939) (lf 811059) (lf 548894)) (node (lf 810742502000967812) (lf 51132995510293) (lf 9445881521099197104318) (lf 15772450916))) (node (node (lf 13355786375) (lf 169328347742228) (lf 139103322218653) (lf 3473729)) (node (lf 99516071190675) (lf 1144019321196298414) (lf 1892581) (lf 3391869)) (node (lf 7969822190145161560200) (lf 14832738501) (lf 16712130743) (lf 15033720928)) (node (lf 162730942447624) (lf 1540278906820018198) (lf 3252619) (lf 162730942447624))) (node (node (lf 84122371432583) (lf 9076653869361651925158) (lf 69825498701855) (lf 3244363)) (node (lf 1237015) (lf 5704884293) (lf 13429788191944845393964) (lf 16644177936)) (node (lf 103914654638229) (lf 14966989007) (lf 17114833147) (lf 125356540198966)) (node (lf 7315234853) (lf 136903762043033) (lf 3293461) (lf 7315234853)))) (node (node (node (lf 1597573) (lf 12819226767) (lf 68725987057755) (lf 3424553)) (node (lf 7674638256168252833928) (lf 139100906021021) (lf 1585320401457348688) (lf 3211615)) (node (lf 118207768879251) (lf 963883583311200390) (lf 9372022478413690945710) (lf 100066027552796)) (node (lf 1368227) (lf 5839167571) (lf 2089087) (lf 16644735060))) (node (node (lf 13221601413) (lf 12282405043) (lf 105181121517887267174711324) (lf 3359031)) (node (lf 46731190542357) (lf 8523341879) (lf 1876069) (lf 3342701)) (node (lf 101715631349911) (lf 1679437) (lf 2023635) (lf 15033171998)) (node (lf 3691372583) (lf 12544200348022960848916) (lf 141304359002337) (lf 1884267))) (node (node (lf 13356032135) (lf 846777897163571348) (lf 139103053652125) (lf 3211591)) (node (lf 86321931657349) (lf 2621502) (lf 893035) (lf 3506557)) (node (lf 10404224882845128286226) (lf 14832738445) (lf 16577781975) (lf 1884323)) (node (lf 876603) (lf 122610110881943) (lf 3326211) (lf 876603))) (node (node (lf 83572548509828) (lf 9076653868811560468630) (lf 52232641437727) (lf 3178833)) (node (lf 17044108140551) (lf 6778560517) (lf 16980484301) (lf 10939990040)) (node (lf 8117414155484147122316) (lf 14966972559) (lf 17114816699) (lf 138550679928886)) (node (lf 11611185293) (lf 136904298930329) (lf 3375385) (lf 11611185293)))) (node (node (node (lf 1335443) (lf 3288719377) (lf 68725718605853) (lf 3162411)) (node (lf 10403094675) (lf 139100905906333) (lf 193520556818512) (lf 3440993)) (node (lf 118209782145171) (lf 180324605132808) (lf 2105581) (lf 123155772080156)) (node (lf 3557138469) (lf 5839151123) (lf 1720444884026638398) (lf 16644751446))) (node (node (lf 4764803079) (lf 12282388627) (lf 139103053766869) (lf 3522871)) (node (lf 29139004465157) (lf 34638576148511) (lf 1603340847750348836) (lf 3309935)) (node (lf 119309428007061) (lf 5436448781) (lf 2056371) (lf 1925150)) (node (lf 127005875364007) (lf 990910679573217476) (lf 17249050873) (lf 17047535742))) (node (node (lf 1677795335) (lf 1499191) (lf 53332690034775) (lf 3375433)) (node (lf 117108257235077) (lf 581699) (lf 1941739) (lf 3408255)) (node (lf 10404369013426501148690) (lf 5436465223) (lf 17249018041) (lf 100067638165556)) (node (lf 1433763) (lf 9076770979996205891734) (lf 3457285) (lf 1433763))) (node (node (lf 112710479093893) (lf 136901614280857) (lf 105785658223678075989245982) (lf 3473749)) (node (lf 47830433718279) (lf 125908377182341) (lf 9298226494919463764140) (lf 116558433779736)) (node (lf 10551960982613777399830) (lf 5436465169) (lf 208915598884972) (lf 15301640259)) (node (lf 8707709976289488437388) (lf 1794139) (lf 3490073) (lf 8707709976289488437388)))) (node (node (node (lf 2483200005) (lf 11879686289) (lf 68725987057741) (lf 3309867)) (node (lf 15944596496403) (lf 1135011022429847708) (lf 9445746397716005191888) (lf 3391845)) (node (lf 963870385950048390) (lf 12175328519692063703106) (lf 1007715) (lf 138548935098396)) (node (lf 6778298373) (lf 14698602707) (lf 140203773386943) (lf 16644833376))) (node (node (lf 4765048839) (lf 169328347856932) (lf 139103322218709) (lf 3350935)) (node (lf 83417800140907063963435012) (lf 96114251522628260181950494) (lf 1062975421309026468) (lf 3449251)) (node (lf 7969714099905612644488) (lf 14027432133) (lf 1126035161941164210) (lf 12080930868)) (node (lf 3288653861) (lf 990910679573102740) (lf 3162371) (lf 17046683755))) (node (node (lf 73733) (lf 1396146124410372118) (lf 69825498701911) (lf 3490121)) (node (lf 117110136348821) (lf 1630403) (lf 1941613) (lf 9663922192)) (node (lf 1286173) (lf 7449731143) (lf 8389615707) (lf 16644472884)) (node (lf 1053944579064430754) (lf 136903762043093) (lf 3326221) (lf 1053944579064430754))) (node (node (lf 96216999387271) (lf 11585104751532957909018) (lf 140202833862871) (lf 3408215)) (node (lf 47832446984211) (lf 1630279) (lf 17114718439) (lf 15436283928)) (node (lf 123705863938201) (lf 15101206735) (lf 139105067180221) (lf 2031683)) (node (lf 4228243495) (lf 14967087323) (lf 3490077) (lf 4228243495))))) (node (node (node (node (lf 1106053) (lf 12819226791) (lf 9224371956933029675162) (lf 3227943)) (node (lf 7674638247921714299016) (lf 12819325107) (lf 1144037465621479630) (lf 3391835)) (node (lf 84022336846697872777953286) (lf 118211393151111) (lf 16040714415) (lf 10469228572)) (node (lf 319523) (lf 14027432081) (lf 1153060609606779068) (lf 15436775508))) (node (node (lf 11074084997) (lf 3557187603) (lf 68725718556701) (lf 3473717)) (node (lf 46732801122323) (lf 8523341883) (lf 9445746396616225063072) (lf 3178861)) (node (lf 153933305790472) (lf 1794255) (lf 679987) (lf 1597470)) (node (lf 1026915284114751620) (lf 1531274456545771588) (lf 9445881518900173848766) (lf 16644866148))) (node (node (lf 11208351879) (lf 101716973740181) (lf 139103053717709) (lf 3506497)) (node (lf 117108257235091) (lf 139650796044462) (lf 2040039) (lf 3416479)) (node (lf 1269787) (lf 15906480325) (lf 17114783975) (lf 15301640227)) (node (lf 162730942431240) (lf 1540282755446259734) (lf 3260675) (lf 162730942431240))) (node (node (lf 84122371432581) (lf 9076653869361651925142) (lf 69825364451415) (lf 3260747)) (node (lf 17044108140563) (lf 6778626117) (lf 16980484325) (lf 139647641436176)) (node (lf 121508719763613) (lf 14966972615) (lf 16980599003) (lf 15436529718)) (node (lf 11879686309) (lf 136904298930389) (lf 3211543) (lf 11879686309)))) (node (node (node (lf 1204359) (lf 16040583343) (lf 53332555816989) (lf 3457321)) (node (lf 1543675923) (lf 103915996946589) (lf 1585320401457348688) (lf 3318163)) (node (lf 100615582834823) (lf 1035941177349128326) (lf 1958125) (lf 10469531676)) (node (lf 1466531) (lf 6107603027) (lf 1720444884832075870) (lf 138552693194836))) (node (node (lf 11074183301) (lf 12550840499) (lf 123709890978005) (lf 3408183)) (node (lf 29138736029701) (lf 4228243487) (lf 1603340847750594628) (lf 3211631)) (node (lf 119307817394327) (lf 5436448837) (lf 2023603) (lf 15301640222)) (node (lf 3691307015) (lf 1531274456545656852) (lf 17249067257) (lf 1925350))) (node (node (lf 7305658333200028598407) (lf 828761849185206420) (lf 9298167940976811278492) (lf 3227975)) (node (lf 99516339658901) (lf 21475344432) (lf 909419) (lf 3539325)) (node (lf 10404368998033204142098) (lf 15906480269) (lf 16577781943) (lf 1925283)) (node (lf 10994736881380318609442) (lf 9076798002144061571270) (lf 3350935) (lf 10994736881380318609442))) (node (node (lf 9887797121271134814221) (lf 101717107974297) (lf 69825364418591) (lf 3375445)) (node (lf 30238650343447) (lf 55531042086981) (lf 16980484269) (lf 98966247473176)) (node (lf 8117414157133615890572) (lf 8781650092566125265038) (lf 9372081034554964132026) (lf 139650191573046)) (node (lf 15906218149) (lf 1008925627905638552) (lf 3408153) (lf 15906218149)))) (node (node (node (lf 1597587) (lf 401453) (lf 53332555767885) (lf 3195179)) (node (lf 10403111059) (lf 851282596235411612) (lf 193520556802128) (lf 3490145)) (node (lf 118209782145159) (lf 180325276237832) (lf 1941713) (lf 125354795368476)) (node (lf 6778363941) (lf 14430150867) (lf 14093884496544365527102) (lf 139652339056726))) (node (node (lf 1543626759) (lf 12550824083) (lf 121510733455517) (lf 3359035)) (node (lf 46731190509573) (lf 69823216705591) (lf 15906676933) (lf 3342703)) (node (lf 119309428072601) (lf 6241755205) (lf 1859795) (lf 2031646)) (node (lf 127005875298439) (lf 990910679573217428) (lf 141304224751841) (lf 2031723))) (node (node (lf 73735) (lf 34638307581975) (lf 69825498701915) (lf 3408201)) (node (lf 117110136316053) (lf 680003) (lf 1958123) (lf 3441023)) (node (lf 102814874558611) (lf 6376005711) (lf 1153058410315055288) (lf 123157382692916)) (node (lf 1532079) (lf 9076798002144061472918) (lf 3514795) (lf 1532079))) (node (node (lf 112711552966797) (lf 101717040857240) (lf 123710025195735) (lf 3490133)) (node (lf 47832447000599) (lf 954875284410613892) (lf 1957999) (lf 117657945423896)) (node (lf 10551960982613777399822) (lf 6510223437) (lf 208915598884956) (lf 15302418532)) (node (lf 1433647) (lf 6376104027) (lf 3522841) (lf 1433647)))) (node (node (node (lf 4630683653) (lf 97318457409680) (lf 53332555702301) (lf 3326251)) (node (lf 29138736029715) (lf 1135011022027194524) (lf 8302034753247350751392) (lf 3424613)) (node (lf 1253401) (lf 1695949) (lf 1007699) (lf 139648446742556)) (node (lf 99517413499013) (lf 14430134419) (lf 9445881521099734106334) (lf 139653010145376))) (node (node (lf 9597689991) (lf 169328347856916) (lf 123709890928797) (lf 3375425)) (node (lf 83418980732527781374738436) (lf 140200551866551) (lf 15504007335) (lf 3187075)) (node (lf 7969822190145161576596) (lf 14832771277) (lf 17114800375) (lf 12215148598)) (node (lf 3288637449) (lf 1761367) (lf 3187075) (lf 16913465468))) (node (node (lf 1677860873) (lf 1396149973036613654) (lf 53332690001951) (lf 3539273)) (node (lf 117110136283269) (lf 1728707) (lf 68726792429645) (lf 100065222246416)) (node (lf 51129237069845) (lf 7449862223) (lf 8389615675) (lf 13087719478)) (node (lf 1417261) (lf 119311441764505) (lf 3358995) (lf 1417261))) (node (node (lf 95667176464518) (lf 12819341499) (lf 140202833862863) (lf 3424599)) (node (lf 30238650327047) (lf 5839118407) (lf 16040911055) (lf 15771828248)) (node (lf 123705863938193) (lf 123709085573265) (lf 141304224522429) (lf 2031811)) (node (lf 7449468967) (lf 16846135515) (lf 3522845) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9aa3e2c2ab0599 0x1a52131c2630a5e 0x1f1e2f8826b8d7a 0x8b413347c98922) (w 0x1f362ad85928f97 0xe9a3e7c38d0785 0x164a3e8c5730a3e 0x1b1c34e47d38a3e)) (q (w 0x176c33d83c68fab 0x8fa3ebc1270bda 0xf3a3ecc2230166 0x19ea3edc5490906) (w 0x1f7e32a87dd8da6 0x17b4316c6d30c59 0x1f8e36386c48fc3 0x3dc09147e58d26))) (q (q (w 0x14b4299859e8fcf 0x139c01882f88fd3 0x159c2c183b5076e 0x2540ac47eb8732) (w 0xa0c0ad409582c6 0x17b20acc16b02de 0x1fb61e181638fba 0x1fbe2c9852104b5)) (q (w 0x174c2eb86d70c66 0xf0a3f8c67f0d02 0x14cc1db47f38a4e 0x96a3fbc5830feb) (w 0x160a3fcc1030446 0x8d416247fb8aca 0xe341d44235846e 0xb162a483d2846f)))) (q (q (q (w 0x1b0c3fec6d30da1 0x11bc3f883c28d87 0xf5a3ffc38d0206 0x8fa1e8c3d10a5a) (w 0x16a43fd43d78156 0x200e29485829003 0x1902402c0d7076d 0x1b0433148078d8e)) (q (w 0x20262b285868cc7 0x1b44405c6d30d21 0x203e35e8624901b 0x12ca408c62d0c41) (w 0x1b1c33848138a46 0x19ea40bc693102b 0x1a6434b480b9016 0x188a40cc6470d2f))) (q (q (w 0x2076164881b900e 0x19ca40fc6930925 0x147c2c748218d7a 0x20962b285849047) (w 0x18fa413c2ad0b25 0x16b440448298da6 0x41e2f381069013 0x9122f3c62d0c7d)) (q (w 0x203e1648643101e 0x20ae3ae80d70f19 0x17f22e5c5cb0bd5 0x1a3c33445eb8bae) (w 0x17f60e7831d0c3a 0x155a416c5430aad 0x8c4126482f8a8a 0x173c30f48318196))))) (q (q (q (q (w 0xe5c1db461f839e 0x20d62a582669067 0x161a41bc5250965 0x112c1db48398526) (w 0x20f60f381dc9077 0x6241fc6c70c45 0x162a3bfc7530efe 0x210e226884189da)) (q (w 0x19dc422c6990c51 0x1a8435c8674908f 0x212e25983ab1093 0x374426c2930499) (w 0x214615f81dc909f 0xb3c368c8290da1 0x214e40d82d09053 0x215612185270759))) (q (q (w 0x1cb242bc6990ced 0x15842c9485982fa 0x14b429d826890b7 0x217e220849c90bb) (w 0xeaa430c54b04d1 0x18740e748638a4e 0x219629f85568c3b 0xf0a433c4451071)) (q (w 0x1c9c00c48698fa6 0x8b442647218e42 0x21362f382cc8e4f 0x1bc2435c6bd0d91) (w 0x1d52436c6ef04e2 0x1d56436827304ea 0xb32436c2ad04b1 0x213412c486f8c7e)))) (q (q (q (w 0x201c3624871855a 0x190a439c2cd100f 0x8fa43ac60d0d7a 0x24c00c48778a4e) (w 0xed41db83d30062 0xffe1cb83ff080a 0x13ec18e86630d5d 0x19fa43cc2b10d5f)) (q (w 0x21f636b887b8d7a 0x196243fc2b3059d 0x220634a86598d7a 0x221624a8883862e) (w 0x18c2443c5650b3d 0x170a318c6d70d7a 0x1430c88898d76 0x223614881dc9117))) (q (q (w 0x2232447c6bd0c19 0x2224332488d8516 0x15da444c31d000a 0x224621085d10d8a) (w 0x125c3f2c7e50aed 0x2256111823c9127 0xf0244bc22d049d 0x88c12c489988ba)) (q (w 0xa3414a81dc84b3 0x226e1048080851b 0x164a44ec19b0965 0x119424a889f901a) (w 0x173c2e648a18566 0x173e29184ae8b9b 0x1744338869d074e 0x14f2451c6570d3b)))))) (q (q (q (q (q (w 0x1a6434048a58466 0x229e34884908d03 0x1c9a454c19b0381 0x176c45348ab81b2) (w 0x148c1d545db8cf6 0x22b62b3853c914f 0x1244457c8190599 0x22ce43985769163)) (q (w 0x8fc40dc81b0599 0x124245bc223116b 0xa1c29e47e58fca 0x15b62b681dc850f) (w 0x197245cc8070ae9 0x1846308865d8d32 0x4a42fbc5d90bed 0x22f607281269177))) (q (q (w 0x1c2a45fc2e9074d 0x2084364470b815a 0x15dc28f83a89043 0x174c2eb86c90cee) (w 0x122ebc6250c52 0xea22e1c5c50b86 0x1b2429385d30ce6 0x17162eb8577047e)) (q (w 0x4a22e9c7c90251 0x176c44c462580c6 0x18c18a45db88ba 0x171605985c48ce7) (w 0xb3a3e4c61f0d6d 0x8b412548c18422 0x9ae135860c9187 0x18d2306c5d90c25)))) (q (q (q (w 0x176431546138bb2 0x18ae44581ce8bb3 0x125a31ac271112d 0x175c11f488b9102) (w 0x171405985210baf 0x73a44bc4190b8b 0x147425746198c32 0x1996332831c918b)) (q (w 0xa26147828903b9 0x15da463c8070af5 0x19c436283a70a3e 0x16d43e146718ba2) (w 0x14d412848c98b5e 0x17ba465c2931072 0x182a466c6230d8e 0xbc12648cf8faa))) (q (q (w 0x234e0f5824c91a3 0x196a46ac0b30481 0x2cc385465b8d72 0x235e04080868e17) (w 0xb3a46cc2711185 0x1f1c24b48db8c86 0x9c43e548dd8252 0x2386077825e91bf)) (q (w 0x21b4471c5210b25 0x23963f0812690db 0x20542f748e784be 0x16fc2de800491d3) (w 0x16fe2f681268b7b 0x17cc475c6b90c1d 0x23be20d849091db 0x2352478c0e5078d))))) (q (q (q (q (w 0x136c2b648d58bb2 0xea447481228adb 0x23d617183a691e7 0x17c247bc0f3024d) (w 0x23e632185f18d7a 0x168247dc2ab04bd 0xa9c3e448fd8aca 0x163c2c9820109f6)) (q (w 0x23fe46682408f93 0x49a480c5270789 0x240e03182d111f2 0x24162ad82ad1165) (w 0x70a483c0af0251 0x1c404449098336 0x243629085769217 0x188c362890f847e))) (q (q (w 0x211411f45d18ba2 0x1252311c1230bea 0x1a6a362c3c71016 0x2116248809b1176) (w 0x22ee3668629121d 0x243e34c86a30969 0x175a0abc157058d 0x206c11e45d78172)) (q (w 0x244615985929037 0x1a32489c39707a5 0x11d4331c31d0cc6 0xa0e141829888eb) (w 0xa72346c21905a1 0x74c14f491583d6 0x156c413429b8536 0xc5248bc45d053f)))) (q (q (q (w 0x18c17481c50c22 0x246617183bc8c23 0xba42bd8821074d 0x1ae42f981269237) (w 0xee2307c1c50c1e 0x109c2eb491d872e 0x244623789108baf 0x15da48fc5250961)) (q (w 0x2e421382371042 0x3bc47288e0846f 0x46a472c2ad11c3 0x20b2490c0150022) (w 0x109c1d4482d87c2 0x5240a585fc9247 0x24961f385568297 0x249e0e881d3058d))) (q (q (w 0x46e00480070235 0x1a7a494c50b03b9 0x11ec1e7486b90d6 0x8b446888d89257) (w 0xe7423b83ce91a3 0x8bc0d3824a925b 0x134134492f83a6 0x1f7c18a49318096)) (q (w 0x2e421388548fbf 0x1a7e35e869e90ab 0x1292499c4dd0b09 0x11ec252493586fa) (w 0xbf4261493786fa 0x19de48786769273 0x15e625a886b0af1 0x215633a862710a9))))))) (q (q (q (q (q (q (w 0x4fa350c6b90d41 0x2452435c143004a 0x243e127824d04fe 0x26c2c385350499) (w 0x24561d383ab0812 0x64c29a89330969 0x992499c253049a 0xf6c489493b836a)) (q (w 0x24fe2738584927b 0xee241ec2051079 0x1734002494181ae 0x250e23e83d08b9b) (w 0xb1a4a2c0610631 0xb04428494784fe 0xa760eb829c90a3 0x5d20d1c1a3049d))) (q (q (w 0x180c1d583a702be 0x19fc36986bd0cde 0xe3417483c30cf6 0x168410582648c07) (w 0x19ee2a585650582 0x8b43e5820704d1 0x1af636885948cff 0x14a42b4867f03b9)) (q (w 0x24ee2a7893a9293 0x251e3e5867f128d 0xb12469c8d3049d 0x1c08e42c588fa) (w 0x192c324411d8012 0x252e10182628c93 0x2324a6c8510f95 0x21f41e1494f8712)))) (q (q (q (w 0x156c43ec46f1222 0x8b44a3824c92a3 0x25362a5894c92a7 0x22324aac55b0aed) (w 0x9924abc22d0cf6 0x10f41db49598092 0x257601483b892b7 0x244233bc677074d)) (q (w 0x14142b6495f8ab6 0x12f24b0c5a70b46 0x25962c189638a62 0x16962d285290b4d) (w 0x169e39881030ecd 0x259e01581ed034d 0x259a023c0471135 0x63c11c489b8316))) (q (q (w 0x15be26d856e8473 0xc3a286c4d70a19 0xb84255430f85ba 0xc3616e830c85c3) (w 0xbda1d0c2df0741 0xb6c17c42f785b6 0xbee16d82fa85f3 0x6ea0dcc18d0371)) (q (w 0x135427a41bb831a 0x69e0c581a68957 0x6a20d2c18b0349 0x151446f41a98316) (w 0x20f60c5883c89eb 0x138a272c4cd09c9 0x61c0d844e3899a 0xc0e16a83028363))))) (q (q (q (q (w 0x234227dc4cf09f5 0x76c49748d184e2 0x1fae19487ea91bf 0x121ffc32907fd) (w 0x170400245c98b92 0x162e380048b83 0x242010c5d50041 0x18540e740918bbe)) (q (w 0x175630b81ce8b8f 0x9f20e7c61b039d 0x18e413e45df8c6e 0x1856330831c84fb) (w 0xc7230bc6670639 0x19ac18e461b8cd2 0x18de34283fa863b 0x18021fdc68707f5))) (q (q (w 0x1b4c04846018da6 0x177e36985de8123 0x9f231bc6d30c6d 0x1b1c1fd427d8d8e) (w 0x8635c802087f7 0x17fa2fac6990be9 0x1afc2e345ff8c96 0x185635f86148b8f)) (q (w 0x17522e0c6c10b81 0x1aec30345d58d82 0x18e635d864e8c0f 0x73a002c6b30009) (w 0x1acc30b41cf8d66 0x179634785e48c2f 0x19422fcc68f0bf1 0x1a3c2e4464b8d1e)))) (q (q (q (w 0x186e347861a8b93 0x17722fdc63d0bf5 0xc9400c45dd8c7a 0xb7e16f8018864b) (w 0x6216dc2db0031 0xc8400c42dd85ba 0xca619480188643 0x6231ec7770031)) (q (w 0x1dec00c464f8ebe 0x198637980188ca3 0x62333c7730031 0x5c19540198e22) (w 0x19a63a0832a802f 0xcaa006c00d0655 0x1d3c33440138026 0xb860c882e08657))) (q (q (w 0x193a31ec7490c79 0x1d34328464f8e7e 0x198637686608ca3 0x62333c7450ccd) (w 0xc8c3f540198e12 0xffe29483fe8cd3 0x19ae009800d05bd 0x1a161cd87e90a06)) (q (w 0xaac3fc85e70591 0x1a1e0cd84b48bcf 0x66c347c8370479 0x1a1423f866a8d33) (w 0xe6c1cc84d509da 0x135621e83b70fee 0x93c4698027034d 0x20fc3ea86988cd7)))))) (q (q (q (q (q (w 0x4c00b877e8d0b 0xb6a34cc7b9001a 0x1dfa359c10f0216 0x96a35cc10f0216) (w 0x96a35dc2ab0206 0x1b0636d86bf8c26 0x17f2363c8511069 0x12cc26681e30672)) (q (w 0x83c16146d38962 0x1bb62b288870b46 0xf1c1ca83010b85 0xaac3b746f38786) (w 0x88c35d47118566 0x1d3e1be849c8e83 0x3bc39b475f88fe 0x214c11e477384b6))) (q (q (w 0x1dee20484908eef 0x20a3f5c2e30775 0x92a041c205041a 0x237c1178835805e) (w 0xe441c78888906f 0x214e47483ae8723 0x23a605688df8252 0x222c18c492f8836)) (q (w 0x2054431823e9117 0xf742ab4863907e 0x15942d149678a86 0x8bc41b824c92d3) (w 0x25b607485c292d7 0x4a242dc45710b5 0x1164248496f8152 0x49c12b81c492e3)))) (q (q (q (w 0x61c0c281c092e7 0x18342fb89728383 0x42400285e892e7 0x28407985cc8bd3) (w 0x25d609481270162 0x25de07480a10245 0x25e602c80530b99 0x12424bdc97712ea)) (q (w 0x115c42d880d901a 0x3a412d497d8816 0x6b430f85cd0452 0x7140ce8197035e) (w 0x8ac12d497f838e 0x25e44bf498181d2 0x102c1d349799302 0x260e22b849092ff))) (q (q (w 0x15244b449858816 0x26262058970930f 0x262e05080e70245 0xdac4c6c4810d31) (w 0x263e2a488fd130e 0x264604d819304a1 0x161a4c9c2ab0e6d 0xacc39b49958ad2)) (q (w 0x26662328736932f 0x17c40948991038d 0x142f1499b911e 0x7406080f3000b) (w 0x4a409381c71302 0x18342fb861312e6 0x25ce20789828bc7 0xbe24c1c34900f1))))) (q (q (q (q (w 0x274091499d8066 0x1924168499f81d2 0x268e4bc831c9343 0x2696309860d12f1) (w 0x112c4d3c0dd076d 0x263c1a585869353 0x1a624c7c565104a 0x20942c3834b086a)) (q (w 0x2742e4434b8aca 0x18c17483189357 0x26be0d7825c935b 0x8215cc2b90b25) (w 0x67402c80b105e2 0x14c07681269363 0x25b6079896c9367 0x230a4dac063024d))) (q (q (w 0x3bc12d49b78326 0x1fbe3fe87ee9373 0x26ee34d86910c26 0x133426985750f75) (w 0xd2401682f88f77 0x26f606e816f0776 0x15da4dfc4d30ae5 0xb4c1d349c18abe)) (q (w 0x3b444449c385ae 0x271604d81289113 0x94c128822d04f1 0x49c01c81c2938f) (w 0x272630685f700a6 0x272e30a86a709c9 0x273626681e30666 0x272a4e7c38f117d)))) (q (q (q (w 0x12d24e5c1e3099a 0x185433649d1803e 0x274e0f184e48cdb 0x4a24eac5ab110d) (w 0xb4c33949d7803e 0x134425842d385aa 0x276e2d5898693b3 0x70a444c88908e9)) (q (w 0x13344df49dd833a 0x61c0c281c2937f 0x137c177869c93bf 0xcbc462857293c3) (w 0x1406048c589be 0x278e0c989c6800b 0x279602c80b10251 0x17324ebc05913ad))) (q (q (w 0x6740948127011e 0x6744e849e7837e 0x27a61b9866493a3 0x10b24f3c9b313cd) (w 0x170c34580a1013a 0x161a4f5c6650c2e 0x272a4f6c2510a6a 0x133c2c749cb8676)) (q (w 0x158c2c944d389a6 0xcec25749ef854e 0x27ce1cb83ba93e3 0x18644fac2a50599) (w 0x27de2f489b30b86 0x163a4fcc4dd0b05 0x27ee230849506b2 0xb324ecc4cd13b1)))))))) (q (q (q (q (q (q (q (w 0xdcc18b49fd854e 0x27fe0478004862f 0x422500c03305b5 0x18242ea85cb054a) (w 0x70c0d882cd0c0a 0xe4ec800300b2 0x4a2084c2570599 0x17dc02989c91322)) (q (w 0x23de02988f68b97 0x3400b80130c79 0x78e0f1857a8c7b 0x26460ce8059038d) (w 0x27262b285ab0b0d 0x49c094803913fd 0x48a0e0c1c1038a 0x23b40e349d98bea))) (q (q (w 0x26c4f148ed8252 0xeea4f1c129038e 0x2802501c39701ba 0x26440e04a018316) (w 0x281622983d08383 0x47c2fb860d13c5 0x281e0c984b493c7 0x282619783330d39)) (q (w 0xb3a505c6b109f5 0x13442574a0d855e 0x158c2c844d1899a 0x2846077825c941f) (w 0x284e1dc8345089d 0x209250ac503110d 0x28661488a1789de 0x9b250dc96b03b9)))) (q (q (q (w 0x1f4250ec0e50356 0x138a3e8c32f0666 0x13ea50fc61b0d56 0x262c3154a218d6e) (w 0x17dc4fa89e51366 0x18ae10b82130c92 0x27043e883570bf9 0x1b3c24b84911312)) (q (w 0x84c31586790d36 0x1a6a315c419042e 0x262e24887d19342 0x1f1c09349b38832) (w 0xb3415088fc9447 0x289e282888c944b 0x28a64e485ab110e 0x28ae10982170c39))) (q (q (w 0xa516c5ab1431 0x84c10b80050326 0x47c4f185cb138e 0x1f5430686490476) (w 0x49c094808f0cae 0xc3a001c65f0bee 0x11d40d981b506a6 0xb34160817304da)) (q (w 0x3941ec80030512 0x197c32485f7024e 0x1544229848b0632 0x10742108419045a) (w 0x235a002c063081a 0x1b940ad800f00d2 0x74c0f3831f0646 0xbe41b8837903a2))))) (q (q (q (q (w 0xcc18c816d034e 0x47c4e380031136 0x8b43d3877d0ea2 0x18c50182e30ed6) (w 0x1024210871b01ba 0xe20c878d0f2a 0x1a624a88810631 0x49c4f38a1d0385)) (q (w 0x27d432185f1111e 0x1d4410b85fd0e6e 0xc7416081f70aa2 0x7020d9c77d0f6e) (w 0xb4432185f1111e 0x6cc1b980688383 0x1d443a987c1000a 0x8b43be87b90f6e))) (q (q (w 0xb8c206841d0ed6 0x3741cb80631406 0x1e5420484210e36 0x27f2002c4190f1a) (w 0xc642fe865f0c92 0x103420e848b08c2 0x79e3fe85928367 0xa9c4fe88818c7e)) (q (w 0x6cc03483730bfa 0x70410b80050ab6 0x18c001828903ee 0x1e3438d8a0305c6) (w 0x1064210841d081a 0x1d443a9823b0812 0x1e9c3be87b90f6e 0x23c06040038f2a)))) (q (q (q (w 0x222c093812913ae 0x8ec0ae8063135a 0x1a5432c869b0bee 0x1f8c4e08a2b0bca) (w 0x1d443db84970d26 0xaf423185fc800b 0x15dc16684df0aba 0x27040e7863b0af6)) (q (w 0x1a6c34986490fc6 0x1df43db8751092e 0x27d2060c2170426 0x17f423a89c1100e) (w 0x6cc22c87368367 0x1edc3a885e586ee 0xd5c10b82130efa 0x1f4424b48d78182))) (q (q (w 0x279e31d82bc93c7 0x2222060c0c113c5 0x4a44c8855d011e 0x17c44478577024e) (w 0xddc32086430fc6 0xd5c46b82d100c6 0x1df43db87510182 0x18c45e40c18f4e)) (q (w 0x14f417084bf04da 0xaf4315878d072e 0x1f9416685590542 0x8b42a8877d0f72) (w 0x1a6c2fb86490ed6 0x270410981cf0c76 0x1edc24886930fc6 0x3043ca82170ea2)))))) (q (q (q (q (q (w 0x124434d864905a2 0x201c4fe40c18182 0x21d40e242bd9382 0x26643f244bf859e) (w 0xc060863b8ab6 0x67408481c28007 0x23dc093812913fe 0x197c32485f70c1a)) (q (w 0x280c17180630632 0x1084245878d0e36 0x1d4411d84090832 0x2a40b040c18efa) (w 0x15742fc85c902aa 0x267c4e085771456 0x17fc3f187c511ee 0x1a6c34986490bee))) (q (q (w 0x125c002871b0213 0x163be87b70ea2 0x95c30c89dd0b85 0x23dc09382a301d2) (w 0x19242fb860d059a 0x17920aac5770d9e 0x84c10b800506ae 0x3043be87b70ea2)) (q (w 0x17963d387950006 0x6cc23a81ad1421 0x15ec290855d09c2 0x1f543f188c50aee) (w 0xb4431f86410c5a 0x1d443e8849706ae 0x1e54060877d0f6e 0x6b415484be8183)))) (q (q (q (w 0x1e9c2f280c08367 0x3a40a740c18006 0x177c2f8812701de 0x8a4166863f0c86) (w 0x7020a7c55f0546 0xc742fd814f1456 0x18c03483730c36 0x1c6c06e89f305c6)) (q (w 0x108420e840d0f1a 0x1d4411d84090832 0xfea0e0c77d0f6e 0x5340ce89d71026) (w 0x3bc074855d0b86 0x18c1b981270c36 0x42430c88c50bf2 0x84c10b80051456))) (q (q (w 0x1f543be87b70ea2 0x270434d85f711ee 0x70424886930fc6 0x3040e084910fa2) (w 0x1600187950f4e 0x197c0a78a2b1349 0x186c18e83190bf6 0x108415684610916)) (q (w 0x306031840d083a 0x178c30d89fd1455 0x1a436d83730c92 0xb8c03180c1104e) (w 0x1e3438d80dd13e6 0x1064210841d081a 0x1edc3a8823b0812 0x82060c55b0efa))))) (q (q (q (q (w 0xcd40ce805913a2 0x23dc24b85c3065e 0x17dc34f86971302 0x1b2436586cd0c26) (w 0x17f426f85730d9e 0x8610982170c32 0x15cc4bc84df0639 0x190c31687e3111e)) (q (w 0x84167863f0c82 0xab42ad846108ae 0x20344134021857a 0x142ad80c10042) (w 0x1df43db87510006 0x1f02001c7950f4e 0x21442d140059332 0x862b285ab1432))) (q (q (w 0x125a060c6490599 0x8400241099106 0x1efc3dc875308a6 0x1e543b585510006) (w 0x23f4513898e800b 0x1d4c2d58a1910a2 0x5362a887bf0f72 0x158c0a7c8810599)) (q (w 0xaf62fe82a70383 0x183413681ab0385 0xc540d3865f124e 0x94417181930066) (w 0x1c6c14980dd1406 0xcc41b982bd081e 0x1d441ec82fd110a 0x15443df877d0f6e)))) (q (q (q (w 0x10240a687c1045a 0xcbe1cb82170426 0xacc19ac6430599 0x49c39b83fb8be2) (w 0x27144f9447581ca 0x1a434d82e30bee 0xc7c4ce44df892a 0x374501848704a2)) (q (w 0xfd4207871b0526 0x137c1988373057a 0x1edc3a88489065e 0x102411687bf0efa) (w 0x1f04109821708ea 0x27aa197c063029a 0x17dc2e5812913ca 0xfd436d859287eb))) (q (q (w 0xdcc2fe82a70ac6 0xba438d80690526 0x1e3420b841b0816 0x1d441098217065e) (w 0x1e9c3df877d0f6e 0x5343e0822d00c6 0x71401c89ea865f 0x223c09381291322)) (q (w 0x18c16886430be2 0x266c15988da87eb 0x103c38d82930e6e 0x1df43db875107ea) (w 0xdcc03187a70f7e 0x268434d84950662 0x5343e0822d065e 0xbb401d89f6865f))))))) (q (q (q (q (q (q (w 0x23c324888b0212 0x1a6c2fb81270252 0x17f2084c0630922 0x51c31b43f593de) (w 0xacc44d87d302da 0xa4c225873704a2 0x1ec20a3c5610ffa 0x17a42e5888d036a)) (q (w 0x1d4c15082b304da 0x15443be87b90ea2 0x3943b5822d0f2a 0x17dc0938129011e) (w 0x192405482cd00c6 0x11d603185f70252 0x1e322b9c38f074d 0x11d438d8147139e))) (q (q (w 0x4241b9837707ea 0x4a410982170136 0x17dc4d088150ffa 0x124434d86930d22) (w 0x140a687c1065e 0x1edc3a8876b045a 0xc3df87950efa 0x286a002c0630f4e)) (q (w 0xcfc2c14109911a 0x81434c84ed0a36 0x221c2d084810906 0x16ac50c81090a0a) (w 0x1ee43a985490aca 0x17c419a41098f7e 0x137c174878c828f 0x84c15e414d80d2)))) (q (q (q (w 0x8843b942bd842e 0x1c6c36d884f0c26 0x102c207885b0f1a 0x1df43db8751057a) (w 0x4243e082ad0f7e 0x18b444789a2865f 0x18fc321885b066b 0xcbc4d082cf0db6)) (q (w 0x10240a6833106e6 0x1e9c3be87b70ea2 0x1f044cc82ad00c6 0x47c12a82790212) (w 0x1f0415689991162 0x1412a82790212 0xe0018795023e 0x1652002c8f90251))) (q (q (w 0x1af416741098ffa 0x113421c8698829b 0x11360a38122865f 0x1ec223ac62d0fdd) (w 0x196c18c44df8986 0x18ac4d945cb8be6 0xa1446845df88ca 0x4541ff82dd0ade)) (q (w 0xf4c1e7853d022e 0xe5c1ee85b50b5e 0x9c4116854312ce 0xa3c1608960822b) (w 0xa144b543ff8512 0xb8429e84050ade 0xe5c2da85af098e 0xbe2202c54312ce))))) (q (q (q (q (w 0x178e1db83b9068a 0x25522f2c0090196 0x179408c45e990e6 0xf741e983cf0096) (w 0x1f322ffc543072e 0x1f844c04637901a 0x199418e85c312f6 0x131c17081148d3f)) (q (w 0x1af61168271080a 0x99428281170375 0x1b2611685a50f96 0x7540ed82c704c9) (w 0x136408a41d5831a 0x11943c841158d7a 0x150c0ea81150e52 0x4a235ec271045a))) (q (q (w 0x234c04d86cd828e 0x131c36482a110a2 0x16bc4b3878b0e86 0x9c411685430d7a) (w 0x18d404d88de8d7b 0x70c4d681930916 0x49c2f988eb0cb6 0x1f2c13280e50356)) (q (w 0x122e1748271045a 0x106416686710c81 0x1ce423287c28ee7 0x16d42d787730fa3) (w 0x209414987088fc3 0x221c26b850f0042 0x69c46147098f66 0x1c7a3f7c8ab0526)))) (q (q (q (w 0x1f443f7870708ca 0x131c3b98709124e 0x24bc24582a10fc2 0x9c42a186bd05d2) (w 0x51e0a381268917 0x20dc16346bd81ca 0x13d433f8953128e 0xacc3e8c6bd058f)) (q (w 0x45439487e18f22 0x8b42a185af03aa 0x26dc0e141d584e2 0x17cc07188eb07fe) (w 0x6ec094800f000e 0x234c134809b0356 0xa8416088510d7a 0x8b42a1811f0d92))) (q (q (w 0x9c44b387430f16 0x259c39487e1098e 0x38e138854303aa 0x102c20c83f51191) (w 0xb4c2488213042e 0x1a5426889df038a 0x1f543fe88eb0cb6 0x17bc2f685f30be2)) (q (w 0x99407281ab024e 0xdcc138822d0f96 0x756174806906ee 0x9c446188d1034d) (w 0xffc35e894687ff 0x7541508743924e 0x1dca0eac2710b5e 0x24bc36487090542)))))) (q (q (q (q (q (w 0x15f41fa87c28e13 0x124428d840b0832 0x85c1b8837306ee 0x7144d682d30a7a) (w 0xffc17084d113be 0x1ff4475865b0d2a 0x7dc10582030faa 0x17cc2f881d103b2)) (q (w 0x49c0dd85ef0bda 0x39408b83cb0356 0x8b415087cb04ca 0x9c42a1855705d2) (w 0x1af43e541d9898e 0x1a72101c2710a86 0x1d0c101420b89ba 0x754263870903b2))) (q (q (w 0x150c24580e305d2 0x177c3d540e384e2 0x1e8c2da85af0f52 0xb3a245c7750e8e) (w 0x18ac04d8005800a 0x214415087a911a6 0x1d2411686c90042 0x1dd43a387a30f4a)) (q (w 0x17b42ac81e68043 0x3941e581270a7a 0x1eac23282b3058e 0x155c26382e10042) (w 0x1cbc08a87850916 0x150c07187490f4a 0x1612010c271045a 0x38e0ee888d09de)))) (q (q (q (w 0xf4c1e7804b0231 0x79e2638766822b 0x8600180630042 0xf2e0cb84e10af1) (w 0x11942bcc55b0fc9 0x136c26c853c8afb 0x8b42a18397080a 0x16bc2ab440584e2)) (q (w 0xacc3e58791079a 0x177e13885430542 0xb8427a859b0a79 0x155c26383c9079a) (w 0x9c411685430b5e 0x251c49383fe8b37 0x1ca42ef87d08c57 0x1e2c2cd82710a86))) (q (q (w 0xf2429e4405880a 0x166c2ab84db09b2 0x9c411685430b5e 0x80c1e6862a8793) (w 0x150c0ea855703b2 0xf24202827108a6 0x155c1e682c683ab 0x150c0ea872f0916)) (q (w 0x7561e4840504e2 0xed41dc84091089 0x80e21087e483b3 0xd14163c00d05f1) (w 0x79a1e4c3b70772 0x18c001802103aa 0x47c12a85fe8043 0xf36263878683ab))))) (q (q (q (q (w 0xb32202c4211165 0x115c30d448b9172 0x84c0d944db88c2 0x118422b86648367) (w 0x1ff45078a2a8b37 0x19cc32f8655134a 0x1ad431c84fb0606 0xab426d859b063a)) (q (w 0xf32230c45708c2 0x756010800303aa 0x187418e855d0795 0x28405885c90b9a) (w 0x222c46f837306ee 0x1eca1e5c2e90832 0x232439d84c7130e 0xa8c15682a10796))) (q (q (w 0x25fa2cdc2a90556 0xddc30d838f871e 0x7144d68a2b06e6 0x17cc40a88eb0cb6) (w 0x166a0e2c2e90bde 0x166e15181c511ee 0x16bc4c386cb0f75 0xa8426887bd0d42)) (q (w 0x131c3a545df855a 0x18ae26387788bff 0xba42ef85ff0b36 0xf2c2af81548b37) (w 0x1cc20aac1b30832 0x239c07781b3898e 0x177e43a82c88abf 0x232a2afc59b0abd)))) (q (q (q (w 0x102420c87810b6a 0x70c4e1809b0326 0x17dc30688150252 0xb4c387865f0cae) (w 0xc0a2cdc2e9125e 0x233c25946558ca6 0x6160c2818913be 0x17545158197038d)) (q (w 0xdcc181864d0c96 0x23ac32d89ad062a 0xa8c12b81270be6 0x6bc0d682e9030a) (w 0xf2c0e581548313 0x17ba12bc2e9030a 0x49c20488250416 0x1c640778a290526))) (q (q (w 0x6cc3d987af0e9a 0x24bc2a185af098e 0x1a41b982bc8417 0xba40c2841708c2) (w 0xddc058869e857b 0x25f444588df06e6 0x190c1b983348797 0x118416780690c7e)) (q (w 0x25f41e58417057a 0x1ed215ec2e9030a 0x82c15e8335898e 0x6240d781ad04ae) (w 0x12ca105c2e90abe 0x19243ea82cf037a 0xb64169865f0cae 0xba42af81890416))))))))) (q (q (q (q (q (q (q (q (w 0x82c26387ac8417 0x1e8426380028417 0x18c0ea80030416 0xf740ec41d58042) (w 0x156444841d9872e 0x272429e85ef0e72 0xecc17081290e0e 0x924263809b01ba)) (q (w 0x259c39a83c9048e 0x150c2d784810906 0x114c0ec83dd072e 0xaf6394873b0417) (w 0x21b2169c2ad0556 0xeda16cc62d0ffa 0x21ba1d9c39707ba 0x239c07782bd05b2))) (q (q (w 0xaf6001845305a6 0x51a16cc2ab0e5d 0xcd4105814781de 0x1012105c3cd05a6) (w 0x1b6c2ca43cb8ab6 0x1ac409385f709f6 0xc0c1ea863901ca 0x30432f446185fa)) (q (w 0x1a41b984610ce6 0xe5c1ee81d905c6 0xf3422980030a86 0xb4c0d681af0416) (w 0x840318003057a 0x1f5426841d983aa 0x19cc51586570417 0x172432983030c22)))) (q (q (q (w 0x23dc4bb89e512ea 0x71215ec2e9030a 0x61415e85ef0416 0x228c33941c585d2) (w 0xc7418189d30816 0x82e17486530d5a 0x173403789b10be5 0x55410585dd12ea)) (q (w 0x239c25f80e901e6 0x7140e581cd0546 0xddc1748185125e 0x166c034837906e6) (w 0x2382037c45305d2 0x206424840e98556 0x1a7c105840b059e 0xddc1b9825712ea))) (q (q (w 0x61c4f282e900d2 0x3ce0c481af035a 0x6f420589cb0969 0x190c34a82cf0922) (w 0x3cc2f785f10faa 0x1a41b9872504ae 0x114c39982e90312 0x51a079c1af035a)) (q (w 0x1be03780f30556 0x1bc16c81470e5d 0xa4c421406f8006 0x1bc0ec40f38b6a) (w 0x86031802103aa 0x482037c5a91049 0x106424841218be2 0x5562108490828f))))) (q (q (q (q (w 0x61609487c70929 0x10120c3c4190ed9 0x96a0c4c55b055a 0x14840e2c63f0c5a) (w 0x231c16841cd859a 0x76640382d083ab 0x17b4105c2ad08e9 0xaf62f888da84af)) (q (w 0xea2169c4d905c1 0xb8624882d9902e 0xb7a230c8350499 0x111c3fd4475873e) (w 0x255c1ff44d989da 0x131c3c943ff84e2 0xe00180210abf 0xffc2c281ef11b1))) (q (q (w 0x9c42d4856512ae 0x226c29d82508043 0xc4c1ad849487ff 0x854506435b86e6) (w 0x16164c982cc842b 0xe9a2cdc34705f1 0x12522eac6a310ae 0x12041e745dd88c6)) (q (w 0x18e607788fa8c23 0x13041b4c369061d 0x150c1f285568983 0x22c01180788c97) (w 0xab416640238112 0x22e2db855680f3 0x23f2326c5b110c9 0x16e42c1465f8a96)))) (q (q (q (w 0x14f234fc4e70d3b 0x151404546ad8742 0x10f41de46b587da 0x1b2627385828d7b) (w 0x167a1d6c8570759 0xfb432644c18982 0x9a402181408d97 0x1c3e28f83c28e13)) (q (w 0x1cce248880b0785 0xf4a257c4dd095d 0x19c0a247358226 0x1d0e2da85568e73) (w 0x1d1e089885d07a9 0xc3a3a5c45f0e65 0xf543b6c3d306ce 0x1cca1cfc543073e))) (q (q (w 0x12e40d347738812 0x1040a247818066 0x147c399478b827e 0x234c0d347bd8fca) (w 0x19de17486768f87 0x4ea3e3c7dd0785 0xf523e8c0cd00ce 0x256427a47e1872e)) (q (w 0x161a27ac22d0a8a 0x1fbe2b285a912ae 0x2284348851f0f8d 0xdc428d47c7892a) (w 0x12602481ba900f 0x1732405c89f0921 0xc7437980eb01ea 0x234c3c0480d8cca)))))) (q (q (q (q (q (w 0x205e1ed88328f03 0x1f8240cc43d0b15 0xe4c3994835822e 0xb4241bc40d08aa) (w 0x88c11f41e383c6 0x213e4ec8628908b 0xc61da8031076d 0x2412429c8530245)) (q (w 0x8c4500485d884e 0x48a432c253049a 0x21941dd486d8156 0x21d615582ce90e7) (w 0x1fc2441c5bb0939 0x179a444c45d055a 0x117447745e78432 0x22461f488049117))) (q (q (w 0x16e444fc3890945 0x228e21385e89143 0x22ae2a384fd0b3d 0x169203ac07502b1) (w 0x8fa459c50308fe 0x15341ea48b98172 0x231628484c2917b 0x1622463c4bb0775)) (q (w 0x1afc34148c98896 0x1afe26487748d07 0x12923bac5b710cd 0x58c091437f86fe) (w 0xf4c1b383d4919f 0x150c1ee83d291a3 0x233e46783c491af 0x23661ea8367090d)))) (q (q (q (w 0x256a46dc60b038d 0xd141dc48e187ce 0x284c1db48e7876e 0x189c35084b291df) (w 0x23ee18287da91ef 0xb32497c48311ad 0x88c15581c5838a 0x256610c82ce928f)) (q (w 0x16424bac63f0f89 0x10ec1de4977855a 0xf3c02583d292f3 0xc1e18383d08097) (w 0x150c1cb83dd0095 0x25fe155884c92f7 0x96a4c0c17d0941 0x1af24c3c223055a))) (q (q (w 0xbe24c7c7f7096e 0x16924c8c4e709da 0x14cc02549938a06 0x11f424e49998a52) (w 0x2676102851a9337 0x101a183c111060d 0x160a203c4790ad6 0xcf41a083b50a66)) (q (w 0x18ae315877c867b 0x160a4cfc39d0095 0x196432149a18a2e 0x269606883b29347) (w 0x26c62b28293127d 0xf3a4d9c45f0921 0xf7c41949b7861e 0xa84136483381ae))))) (q (q (q (q (w 0x27161ce83d29387 0x4fa384c10f0e11 0x16ac2c149cb82fa 0x155a4e7c56509ce) (w 0x13418749d18b52 0x274e10c81c6809b 0x93a4ebc43d0769 0x1143a349d981ae)) (q (w 0x2302021c5510086 0xcc0d347478542 0x244e2a889129183 0x6c24eec47f1429) (w 0xc2c23a49df8c0e 0x11d62a683d107a6 0xc724f1c54f04c9 0x22924f2c33b07ee))) (q (q (w 0x37412749eb8a9e 0x17324f7c22d04e2 0x19c24f9c0a70176 0x5c33049f78832) (w 0x198637f800d0026 0x96a32fc8510cbd 0x1f7431680f70fe6 0x7c413f81dc8dff)) (q (w 0x18424ffc5870b06 0xf42308c549073a 0x26ba501c11307c6 0x26be30e85c9020a) (w 0xa660e881d70531 0x2836156845d10d1 0x283e31986810f9d 0x1b6a508c7f90206)))) (q (q (q (w 0xacc4af8a138182 0x17c10c800492bf 0x28562328490800b 0x280a2ffc5ff0ea1) (w 0x1ff43e9475188fa 0x12c626e84b09433 0x4a2411c8230785 0x13b44124a1b80be)) (q (w 0x289e29d824e943b 0x28a627e854711f9 0x992325c2750c95 0x9cc35a42338466) (w 0x28be22285868d6b 0x129a48cc09b1231 0xacc1664a3186ca 0x28d6198842c9467))) (q (q (w 0x27ec1aa851f1131 0x23ac313823c946f 0x28ee277858a9473 0x28f60c083890949) (w 0x256e1cb83db12b5 0x235a27ac27109e9 0x16ac51448d7872e 0x274629f89d09453)) (q (w 0x24ba3afc5b30ebd 0xcfc19e492f872e 0x20d62a88834867b 0x27924d8c5ab1361) (w 0x10d433449e5899a 0x278621189e08cd3 0x13521cfc00f073d 0x9c43f744d58b66))))))) (q (q (q (q (q (q (w 0x1f1e22e87c68fdf 0x1ae035800700d9 0x2822036c39b0bc9 0x105c18e45e58662) (w 0x2a44d5440b8816 0x14cc46349ab8bfe 0x112c2c3858b13da 0xeea463c0dd0526)) (q (w 0x162c29981ef1182 0x374149883913da 0x16cc44f4a098896 0x5b4004815a913f) (w 0x20e251fc89b034e 0x14f2520c5670872 0xd1c2c54a4385a6 0x20be138882e948b))) (q (q (w 0x14bc4a0878113b1 0x9d406b85570a5a 0x27cc205478187d6 0x291e2ff88bf0756) (w 0x1f3a47bc8f70481 0x248a0b1c12302c6 0x148429385771042 0xcc25c82f89247)) (q (w 0x18f63d2863c8973 0x29262b2854b0a79 0x292e27782910b15 0x293621884410c79) (w 0x14140f889ff12c1 0x13b431e8479110e 0x277452688090b06 0x18f62b287490f4a)))) (q (q (q (w 0x1d2623e83e31479 0x2f23d2c0eb0785 0x2f62ff85bd0bc2 0x276239cc0d30e71) (w 0x1e5a3e1c0d70f86 0x1cea3cbc46508be 0x1cae3cb872b08ba 0x151c26184d71251)) (q (w 0x1cee51884a089af 0x2f23cbc5a9110d 0x2f607b80fd020a 0xf662a4847d07b1) (w 0x20261c184430945 0xf42494c3db13ad 0x163a518c041008a 0x49a233c56108ce))) (q (q (w 0xcc42484a4d81e2 0x17fc3e44a4f892a 0x52e2ff814a8f93 0x16f2369c5ff0da5) (w 0x17fc2e045bd8bfe 0xe462ff83908b83 0x170a2e6c5ff0b99 0x17fc2e445c38bfe)) (q (w 0x18762ff861c8b93 0x186230fc5ff0c3d 0x17fc2e346198bfe 0x73e2ff81ce8b8f) (w 0xfd2379c5ff0de5 0x17fc2fe43f58bfe 0x28ae2ff8a2a8bfb 0x20324b6c5ff12d9))))) (q (q (q (q (w 0x17fc4f9480d8bfe 0x17fe2ff89ae93e7 0x1d0a4d7c3730bf9 0xf7c3ca4a518a86) (w 0xfac37b4a538e02 0x1d9a37bca5307ba 0x3343bf45418a82 0x238c45a4a538186)) (q (w 0x1a2a52ac2b308ca 0x1a2e51a86178c2e 0x5d40bb80370b99 0x295e05a815f0146) (w 0xde0ba803702ed 0x28d405389f302a6 0x18542fd868914ae 0x12545278359063a))) (q (q (w 0x18fc30084cf0922 0x121a0a9c6470d2e 0x170c358417587fa 0x22641ae830109f6) (w 0xb343158152890f 0x216c2c9856314aa 0x119415985950f9a 0x5b20a9c2b31426)) (q (w 0x24017802b02b6 0x17ee29f879682db 0x58a358c3e10115 0x173418e4a3581ee) (w 0x23c01d835514ab 0x1f3c246801f05de 0x1a5c1d483a70782 0x1b5c36c881510f6)))) (q (q (q (w 0x7e22e838d0daa 0xb3416882a31455 0xdcc17f8312811f 0xd161a28a44891b) (w 0x1b5e05980ab0e25 0x8de11b85210bad 0x4f233fc26f0cfd 0x244a09ec1111462)) (q (w 0x1a2421546d98226 0xc3c1e8442b8c2a 0x170408343d188ea 0x58e0788162820f) (w 0x11d60e881d7052d 0x68e069826f0345 0x24e230ac5450e85 0x3dc12d46898356))) (q (q (w 0x66c0e347438446 0x25ec1cb89b690f7 0x12413349138a86 0x17d4436404984ca) (w 0x88c51c81c684cf 0x151c2d0486d8336 0x9b417e88f09273 0x1f0a136c54f0986)) (q (w 0x1ee2478c22d04de 0xe5c49447b9898e 0x10f41cb80309253 0x28e605981629463) (w 0x8f24f2c9f313c9 0x1ee43d74a458332 0x23ac32282d08f5f 0x18c0e347b9838e)))))) (q (q (q (q (q (w 0x2136426874294af 0x91252cc0d70499 0x2cc4314a5b8326 0x5b60b681a694bb) (w 0x1fc4360c7f30d81 0x297e15680f7053e 0x8f2410c821117d 0xba41d54a618336)) (q (w 0x2996112823c94c7 0x218e05982e910c5 0x15ce17484110ae5 0x28aa2e3c5c70d4d) (w 0x28ac16846a78b92 0x65c10b81c694cf 0xdee336837a94d3 0x19b60ce82f10965))) (q (q (w 0xddc18c8337092d 0x18640d785c2866f 0x3ac07a85cc94d7 0x105e20b849694db) (w 0x29be15882a70c39 0x1fcc35d4a7189b6 0x170a539c45f0206 0x6f412c4a75820a)) (q (w 0xba440941bd8596 0x170a409c8bf04b3 0x16e44334a778176 0xbbc4f883a694f3) (w 0x16e422288ca85df 0x3d402981269197 0x27c6270857480a7 0x70c0e381f90361)))) (q (q (q (w 0x7f60fe82ca94f7 0xc7253ec19b0489 0x28ac1644a7f85fe 0x2a0e114861c9503) (w 0x2a16067826f0e4d 0xbae17582ff14a9 0x25224efc9df0c31 0x137450349498f5e)) (q (w 0x2952503c58b13da 0x295605b8413084a 0xae2543c60514f5 0x158418e42b98ac6) (w 0x2a262ca859306ba 0x2a2e21184110cc9 0x2a3615282af0c31 0x296e2738a5b12c9))) (q (q (w 0xbae172830105d5 0x24e204cc1570131 0x15c18a415789fa 0x29452a49398602) (w 0x7763d781dc94ab 0xa22146c7af0519 0x1ebc41e42898f5e 0x21463d78850907b)) (q (w 0x255a446c7af1119 0x1ebc4a649578f5e 0x1b1e3d786c6929b 0x4a006c7af0019) (w 0x1ebc00b40138f5e 0x38e3d780e2802f 0xb1a1e4c7af0791 0x1ebc01042c78f5e))))) (q (q (q (q (w 0x1fbe3d787ee8043 0x197a4ffc7af13fd 0x4c328465f8f5e 0x22fa3d7c00d002e) (w 0x62c1274a8f902a 0x8bc3764a91831e 0x148411e4a938a5e 0x14144464a958aee)) (q (w 0xf1618083c4952f 0x4c00680170e41 0x1ba405c86ee9533 0x2cc37d46ef8e16) (w 0xf123acc7590e17 0x21643834a9b820a 0x2a76146858a90b3 0x24860c6892104d1))) (q (q (w 0x48a54fc2c113fd 0x4041e24aa181e2 0x23f41b58484878b 0x13bc3fd4aa392d2) (w 0x5c0098018954b 0x218439f4019801a 0xb4239fc18f031a 0xd5418e41e183c2)) (q (w 0x12544c28a4f14da 0x218616a845d0162 0x17324c2c54f0cfd 0x1c62553c0a10162) (w 0x128a393c7b30e4e 0x7bc0ee4aa986fa 0x1cf431a87529557 0x2b4380418b8316)))) (q (q (q (w 0x117c39b473d8e36 0x1f3c43083c0955b 0x21861c686810d2e 0x1cda4a8c0f112a1) (w 0x106c16c4aaf88de 0x28ba16cc38d1116 0x10cc34c4a2f8b6e 0x2ace3a587369563)) (q (w 0x2a2255ac389094d 0x173440a87d505de 0x164c05b86930a3a 0x25f422e801f0bb6) (w 0xe3415682d91116 0x22243e7401f8836 0x20e438d42ef88ba 0x1cda2c9c4090836))) (q (q (w 0xe34559497d8206 0x23d24bec97d0832 0x20842bb48f5902a 0x7e082801e9043) (w 0x416067828904a5 0x212649988491229 0x7a2eac5d50965 0x1e6a00fc733014a)) (q (w 0x7a48ac71905b2 0x7e22e838d0836 0x24ce15687ff0e59 0x1ffe15687ff0e6d) (w 0xaf40934a898ed6 0x2a6c18087de857b 0x172e2e581268fbf 0x22fa54dc0f10e6d)))))))) (q (q (q (q (q (q (q (w 0x22ac3d84ab390ae 0x2ac255cc453156f 0x11fc34c4ab18886 0x2ae43e74abb88f2) (w 0xe3445f866f0fba 0x2af63f9823e917f 0x1a4c39b845f028d 0x24c416e4abf93ee)) (q (w 0x117c1558a109263 0x171e2e384e29423 0x245a560c5c31519 0x129a361c9550d86) (w 0x16e43ce4ac38706 0x1ffe3ff87c0958b 0x283e22f8a0f0d75 0x2b1e31786bb0e6d))) (q (q (w 0x1f3a507c103141d 0x149412146838d06 0x110434c42439096 0x211c12147cf8862) (w 0x54c39b42438756 0x58a564c7c1108f 0x1ad43cd416388de 0xa342c34acb8ece)) (q (w 0x9ae13581c6959b 0x1e824a2c3791289 0x1ab2567c4c70992 0x25a2356c015031e) (w 0xdae2b285a106d6 0x2b3c3ad82e91091 0x20fc53e4849898e 0x66c174824294fb)))) (q (q (q (w 0x11bc15d868295a3 0x2b56466812495a7 0x2b4a56bc3fd0d31 0x6dc3bf4ad38206) (w 0x2b4e1118ad28eff 0x91256cc19b0f4d 0x102452d48cd919a 0x2b6e0b1873694b7)) (q (w 0x1cda56ec4ef03b9 0x58c3974adf9542 0x13e627c814c82c7 0x58e3ac81630df5) (w 0xa3414a85050cbd 0x1bee0a98730852b 0x1d663b38ad30e61 0x168a570c6d111c5))) (q (q (w 0x197c428850315ae 0x20942c384ef09da 0x152c2d585650ea6 0x13bc287865e95af) (w 0xe345688ace95c7 0x1bc3a68ae295cb 0xe82573c5b5098e 0x540c7853d0806)) (q (w 0x16d42878ae30f2e 0x1ab23cbc5650a8a 0x160c38c82950872 0x1ed42b28ae70f2e) (w 0xb4c2a28ae50172 0xe8c1df85b5098e 0x19de0cd86768d5b 0x1d6c26386fb0d59))))) (q (q (q (q (w 0x284439746ad898e 0xe3456887978eca 0x291c11187689423 0x215c2468939047a) (w 0x1a9435186570bb2 0x66c17484b50d0a 0x8f2352c62b071a 0x102c2ec85d50a4a)) (q (w 0x24e452385cd0cf2 0x1a142668657091a 0xe340cd82e90d4a 0x1e5c05380bb0c56) (w 0x131c3ad45d59422 0x175635685d50d4b 0x131c356cacb0df9 0xe3456880b30f2f))) (q (q (w 0x58c3d54a1184aa 0x28443cc863d0d6a 0x1c620b1c5b50a8a 0x131c3cd4a11888a) (w 0x160c2878a249597 0x28443da85650a7e 0x2e42da8acb098e 0x175417486850c82)) (q (w 0x1d62508c38d15a2 0x17540b18a11098e 0x16d429f863c8eb3 0x1eac569872e8c7b) (w 0x1d643b287990c7a 0x132435285d502c6 0x123449c8a4682c7 0xba41c6865d10ae)))) (q (q (q (w 0xba4351868e891b 0x1edc3be848d0c52 0x6d4261448d8336 0x128c34c81dd06ce) (w 0x143c29885670ad2 0x162c2c384ef0a2e 0x11142dc87531086 0xbfc27d45d58a9e)) (q (w 0x158c22985970782 0x85c51588a114de 0x6c403088a90dca 0x172435b860914f6) (w 0x19f436a893913e6 0x7dc3e0860b0cae 0x1edc14682950d0a 0xba40cd87530efa))) (q (q (w 0x11142dc80a70176 0x1c6c246879d02fa 0x2b4405987010172 0x5f42ea8255071a) (w 0x2e438d848d0f3a 0xe3456880b30e02 0xba43428ac6891b 0x1ec4246876b0446)) (q (w 0x13ee26287b0891b 0x1d7424685978f4e 0x211c3ae416382c6 0x9cc2ab448d8f82) (w 0x142c32f45d58a8a 0x18f602f88ec8a17 0x612170c38d05c1 0x5f425346b780c6)))))) (q (q (q (q (q (w 0xfe40a846d587da 0xfe60ca823c82a3 0x260a3accae11169 0x150c358402d805a) (w 0x1b661ef86d88d63 0x28c20d1c22d0345 0x16b44ee48a187b6 0x1d262d9874891db)) (q (w 0x244a1c8c2d70721 0x18ac083491387ba 0x24860c78920820f 0x2b8a14ac5ab0529) (w 0x109c49145158a2a 0xbae16a82ea9247 0x1f224c1c22d1525 0x1c2cd47c989a6))) (q (q (w 0x14ec1dd84bb10e6 0x112c12685350b12 0x12ee14980dd04a6 0xd1c25b803105f1) (w 0x160c1f3852d076a 0x16dc4928529087a 0x21ce4638a088a53 0x231e4ff840911e5)) (q (w 0x62c39f812b1241 0x13cc037412b84aa 0x4ac010895710a2 0x16a44e8867b0092) (w 0x8b42a282710476 0x131c0b183bf0f6a 0x25a410788c68093 0x1d3451a84530bf6)))) (q (q (q (w 0x16a42b2853f071a 0x1cc2095c76701ee 0x19bc30987dd14e6 0xe343d08a630cf2) (w 0x9d4365879b0992 0x1ed43b3812b0dfa 0x1260b184c70092 0x17bc40a8a63159d)) (q (w 0x1852095c38d0252 0x18c095418b84e2 0xfbc54289148257 0x131c1d183bf0c2a) (w 0x8ec3aa84c70ece 0x4ac3cb44f38256 0x1bf2279c4f30912 0x33c4244615898e))) (q (q (w 0x16d411d838d0526 0x131c48a86cb84ea 0xf0a3cbc12b0c2a 0x28f437148498b4e) (w 0x8644248453118f 0x19bc32487dd0596 0x9541c68a630cf2 0x1bf41f68acf055a)) (q (w 0x13cc3cb84c70b6e 0x1260b180490256 0x161c2c5856915b9 0x2b6c3e0412b851a) (w 0x1c6a146c0490e02 0x1f040b18a8505b2 0x1dac3ce828d0092 0x189438042cb8092))))) (q (q (q (q (w 0x1184062877e85b3 0x153c446895304d2 0xf0c07287b1130a 0x2abc137822d0ea6) (w 0x19bc2fb87dd05b2 0x58c1c68a630cf2 0x9a6024876b0f82 0x24fc12581a11291)) (q (w 0x20f44a541a1845a 0x12f41be85070a36 0x110421882f70d32 0x19fc4a4852b0d92) (w 0x684446828b0522 0xa3413781a30d72 0x16e413487a709ce 0x1dac0b187530746))) (q (q (w 0x1ffa0d0c2cb0092 0x197a0d0c1a10092 0x16ac3a98ad7152e 0x298c3d34269945a) (w 0x19f43d88815098a 0xe3439b81030786 0x58c0d082690ed6 0x16ac2b28ab90092)) (q (w 0x2aaa024c0490342 0x255c125882512d6 0x283a0d0c26f0cf6 0x682146c7370442) (w 0x1d6416641a1845a 0xb2e05e82ee8523 0x2c431580bd0ecd 0xe9450340bd815a)))) (q (q (q (w 0x218439986a30812 0x1dbc3b4876508ba 0x1c7a16cc09b071a 0x2c4315870d0596) (w 0x17c15e42cb815a 0x1e7c4998762857b 0xb6417787b485ef 0x16d426484c7017a)) (q (w 0x185411d82cb0526 0xefc1d183ef0316 0x58c1f7818b05ee 0x2f602483a3077e) (w 0x1c9a0c5c6850c15 0xf0c3ee86911116 0xe342b884c70f6a 0x1cac2a2895301ca))) (q (q (w 0xb2e139809b077e 0x11bc15986030f31 0x1c54333872d0346 0x42c08782cb0f3e) (w 0x58c542895301ca 0x9cc2a280490136 0x7c3d0410b817a 0x1d9c36587ad0e32)) (q (w 0xcd426484c70c56 0x2f40b1810b05ee 0x265c166401f8092 0x12438088610c8e) (w 0x2a0205ec45d0f6e 0x41c2e482b30572 0x1ccc32487fd0076 0x106c34d86910bb6))))))) (q (q (q (q (q (q (w 0x1c6c05b80a51116 0x1241c68255150a 0x47c22e877d0f6e 0x1f0405e81631512) (w 0x79a00fc01f0f3a 0xe8c1df83ef105e 0x140c54c403b8b52 0x2962d4853f110e)) (q (w 0xe8205bc45308be 0x14f40d380bd8012 0x2dc341822104a2 0x29040798aa30542) (w 0x15941d183bf0526 0x169c51685a90a7e 0x41e26382d304aa 0x42e37e80ad0e31))) (q (q (w 0x26c01d84c7020e 0x7c0b180490992 0x41e145896a8077 0x14f40d384030179) (w 0x169c3418221049e 0x1bb42d084530542 0x1d9c16980e30a0a 0xe8c1df8a2d098e)) (q (w 0x2a440d0853f0aca 0x9d408385a90136 0x58c024803b0992 0xa34230403b803e) (w 0x9a40d3876b04f2 0x1cf414989c7145a 0x7c024809b02c6 0x12439e89b10076)))) (q (q (q (w 0x2f601d801f02c6 0x106c4a680e50e95 0x8b439b871b11a6 0x26c1c6826f150a) (w 0x38e3a981630092 0x164c39b8103117d 0x1dac3d385650b56 0x7c05e80e302c6)) (q (w 0x7e01d84fb0076 0x7c01dcacb0f39 0x2f608d81a6803f 0x27b42b481ef147d) (w 0xa4c071ca410b16 0x41e2db84450eea 0x234c0a0811d034d 0x22c297866b049e))) (q (q (w 0x22e13a83ed0d6a 0x42a087c0570fbd 0xefc083808b098e 0x58c00f80490136) (w 0x2e438c408b8992 0x11140718838820f 0x12404d85b90526 0x2952071c163003e)) (q (w 0xaac45f860308da 0xba408787370206 0x1e9c3be87b7071a 0x6843b585650e36) (w 0x38c39e875302c6 0x1ec2085c08b0092 0x1dac13789530a9e 0xacc30180e50206))))) (q (q (q (q (w 0x1e9c04d873708de 0x38c39e871b02c6 0x22c08587c10092 0x21f200fc01f0b72) (w 0x13ec00f404981e2 0x26540ee401f8116 0x1aec396408b911a 0x42e4cb829081c7)) (q (w 0x43e55080f10fd9 0x66c08ec8cd0251 0x27ec43c416380c6 0x293c26987d30b1e) (w 0xb5c28f869b0db6 0x29f42f78ade8343 0x68e263875d0f4e 0x68e0d184c70e01))) (q (q (w 0x902146c7ed0245 0x90611380eb109e 0xa361ca80eb0519 0x20ea0d1c4c50345) (w 0xef215cc0c90736 0x66453d42cb805e 0x2444237870e85b3 0xf0c1c981a085df)) (q (w 0x73c4f342f788ba 0x10d42238698839f 0xe9610281dc8743 0x17b21f7c2b30521) (w 0x11bc550810f1432 0x111c00c410f8566 0x14e44f14019886a 0xbf427b82a10986)))) (q (q (q (w 0xf0c1e388230fa6 0x11b62a787dd0ffa 0x38a0f0c1e10489 0x112c56640e38c5a) (w 0x1f743fe82ee89e7 0x4c00b82da89ef 0xbd617a82f30656 0x3c4526846d0bd9)) (q (w 0xb7c1dd446d8e6e 0x4c00682c7002e 0x18c23642c78656 0x4ae3a9812b036a) (w 0x2abc38d843d0ed6 0x1e740d180ab04f6 0x4aa236c01f0f1a 0x9ec3b5871b0896))) (q (q (w 0x11b422e81a30156 0xf02095c01f0f1a 0x282a16bc2d505ae 0xf1c41186f306ba) (w 0x15418087d686bb 0x4ae562812a88db 0x119c42d82b1090d 0x119e1b9880d0726)) (q (w 0x1cdc07887ed1499 0xfcc1db80630716 0x1c6c2258489077e 0x121e22e80ab0136) (w 0x1e32233c45d08cd 0x68c00f812b090e 0x121e2e08a868257 0x1d72236c0f508d9)))))) (q (q (q (q (q (w 0x8043e9412b8256 0x8061ae88230786 0x18cc34082ef0e6d 0x3dc4c386130db6) (w 0x17fa095c12b0eba 0x131c09542ef832a 0xcdc23384948257 0x1174269865d0d2e)) (q (w 0x119e0cd8a7a86bb 0x261c444863110d1 0x802269c45d055a 0x16fc100c7dd0ffa) (w 0xb341538a2a8a57 0x88c177458f85a2 0x142c27942ef8c56 0x142e2b2844b154a))) (q (q (w 0x25d22c9c2951085 0x1dac39b85a78dfe 0x22ac28582a108a6 0x1c6c2b285ab1452) (w 0x2ac09587530f82 0x131c00f878d0346 0xf0a095c4c70eba 0x178405f41a38726)) (q (w 0x1bca05fc62b0b7a 0x27a2080c5c30202 0xe4e527849512e6 0x4ae263812b0e01) (w 0xcac16f82db13ad 0xe0c009800d002e 0x10f4253873b0cd2 0x1e9a16dc5b907d2)))) (q (q (q (w 0x156434f83c394c2 0x1ff441f891111c6 0x11bc166863f0c82 0x10f43e087370566) (w 0x66c48f8a608a17 0x1a1404d87ea8b7b 0x246412245bf94fa 0x187c51045db8d0a)) (q (w 0x1d74285879c8bc3 0x17fe17c89d68a17 0x7c3c684c70a15 0x180e40e8a608a17) (w 0x2982285c4c70a15 0xd9428d461f8446 0x7a41d08503110e 0x159442889ff09de))) (q (q (w 0x18c656b854b0ea6 0x18bc41f84c50785 0x18c21e1c2230ff2 0x123a317c76b0582) (w 0x16062048581100e 0x64426183670619 0x188a0c6c011031a 0xc3611180f70156)) (q (w 0x17b441f87dd1579 0x18ca318c1230bde 0x99e081874304ce 0xb4c14b82811491) (w 0x10d41cc89cf154a 0xa841e187368c67 0xf0e514862f1452 0x18be31687dd14e5))))) (q (q (q (q (w 0x4dc09c802d0105 0x19761cc86690776 0x8c29b81371009 0x8e1b3836509ae) (w 0x1d4c011865d0d31 0x22ac51684d910e6 0x83410382050aca 0x21a011c0d71452)) (q (w 0x166c01484d78a2e 0x145e06b83bb005a 0x2764335802b09ad 0x8c28b853b0f86) (w 0x1314516887301ae 0x1fec514820d040a 0x8c4da87008047 0xb242c082190dca))) (q (q (w 0x14143d88a29040a 0x117c3a9828b111a 0x17b431f82ab0206 0x9a43b5862f0d22) (w 0x81c16140238e6e 0x81629c822f0986 0xde43728519010d 0x94444d81a7004e)) (q (w 0x1f9c380420786e2 0x814103809b1056 0x28a4455836d06ce 0x102424787b10a8e) (w 0x20944e4893f0a06 0x17b434880230696 0x1cdc22f801f0c5e 0x9a43b58a2d0aca)))) (q (q (q (w 0xe6429e40238eba 0x63e0c781910656 0x4c37682df050d 0x63c2428017001a) (w 0x29820c8caa30aca 0x1cc4567862f0c42 0x1d6c3b382058446 0x81e1f584c70baa)) (q (w 0x24064859b0775 0x14f41408239052e 0x10d41cc8aa50ff6 0x131c26482d30322) (w 0x32626c853f0aca 0x64651486331545 0x2ac078845f0c61 0x3400986610e42))) (q (q (w 0x27fc21a8019002e 0x32414a84750322 0x63c1038489077e 0x3262b2853f09b2) (w 0xb4c14b82810a79 0x10d41cc89cf154a 0x6462b28a291546 0x214405282670c9d)) (q (w 0x3400986610542 0x645518485002e 0x161c277844b086a 0xefc0c780c900de) (w 0x136429f85650912 0x7a428d4017840e 0x131c102401989de 0x63432840a583ce)))))))))) (q (q (w 0xa5400a800b0022 0x9fc00c8297014a 0xd9429f836b077e 0x2e00b85030bf6) (w 0x14142c384f30321 0x159455188fd086a 0x561b280188023 0x29638c830d0df9)) (q (w 0x1502064c0ab0c61 0x2ac08e418d8a8a 0x6465148730831f 0x88426383991485) (w 0xa8437f825b016e 0x17b4316862f0322 0x14fc2b28063024e 0x5bc0f709b2))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1026920227353051161),(2,34086538346513),(5,42540468506039162478717616935530061877),(6,119860593524869),(8,42540468506038256190293883724127174818),(9,119860593524871),(10,77380587579816884968071341),(11,42540468506039162478794178129195360309),(12,9445872507300859060397),(15,16979255381),(16,77078356174455570743861410),(17,633902378470284644467358752820),(22,108313439338637),(24,990910679573217413),(27,10551960982613777399815),(29,1835104),(33,65289927187904617560219783),(35,13825794191),(36,4686022481711024300057),(37,9076798002144061571207),(38,126457663250599),(41,153937466564615),(52,436900846270709768),(53,10201727113),(54,1026939476591943827),(55,1148557009912430780),(58,544759511306622050728527675525),(60,21475876919),(65,7047444454062500708488),(69,77380587498728999716487330),(71,222122824515639),(72,124824616366432827151122451),(74,102265387180181),(76,5152252031876799858599500044206227),(82,8486204919016986173493),(91,42540468506039163032227979907469598745),(94,8412679162500887019671),(95,25388475337673277540712452),(96,3547198),(100,3468379728163981434902),(113,15238019463983017680946),(116,247718872306884616),(121,1139547608681193629),(128,983027757818548724375283187716),(130,55617266207344130883035289),(131,1035913681906868245),(132,1860056472475123774),(133,1116962532884914196),(135,572004983512440852),(138,609133602681357536392912240786),(141,117657945956485),(142,238710573137821704),(144,1896029188494884872),(149,1139537711398584407),(158,67103352950413652806238343),(163,1585335794821480533),(165,2150128559605231334346751075393563),(166,572017632124321840),(167,69827176415294),(168,10404391531424638009371),(169,69825498357791),(170,1585335794821480477),(171,1153061709118496958),(172,66498963579883003948712076),(177,55528894177300),(182,564567156877839405092045103261),(186,1144037465621504206),(194,3579091732646768836616),(195,9297978721614351212598),(196,572025878662799389),(197,163284255277109),(198,16712130614),(199,238710573406298120),(208,15938558890170351566931),(209,1540282755714834454),(210,98967590576260),(211,125355869642884),(212,125356406513796),(216,1324087980348203014),(217,2039838),(220,100067236438150),(221,126455515504774),(222,11807312357147149770789),(224,69825297104955),(226,34088551858198),(230,67624126308374),(231,311992928758686608703401328670),(234,68726725247024),(236,3121200),(238,102266259734690),(240,1441321209106374676),(241,1711543788650594349),(243,16711598134),(254,175925082054695),(256,124826276771591382672523268),(257,563017030140936221),(259,77380439893250661482766423),(261,1860056471401062422),(266,175925014814737),(281,9076653871010986516646),(282,1144019320726470803),(283,562997787881807901),(288,3209972179398599802899),(289,30528513261094473681895444),(299,1265581320588156950),(300,1603336998386032676),(305,855785096552431766),(308,1148557009844887733),(309,194067023822856),(310,56829324605287432133439569433671221335),(318,15385134030717125541914),(321,1135011022027194523),(324,851279847053607069),(326,423386195406520339),(328,572008833883742228),(330,9408978992213727133853),(332,138551150149807),(333,138551150149788),(334,1135011021691650204),(335,1720444885033271351),(348,1139529467276009619),(350,279249566853939217),(354,9408852906269715611798),(355,68916889267328125742186644),(357,8117540287062857785477),(361,15436906723),(363,188022797295683),(364,89471357580221417617670149),(365,1139534415078359193),(366,896305396087570564),(367,950348591616016516),(368,3579091739247999885332),(373,32039855025580842439712786),(375,51509734987502575441508606129532452868),(378,1031444175731146949),(379,15939527180583111942166),(380,125358017388676),(381,125358554259588),(385,1468220762757849094),(387,8191327264457945718919),(391,126457663250566),(395,1477234009393643528),(398,15053020595190753755202),(400,923326993851793540),(402,932334193106534532),(404,986377388634980484),(405,119860593524899),(407,1139547059999326365),(410,17047691390),(411,1585447395251560456),(414,9445872495206566863053),(418,1153060606586691772),(429,1585447395251576900),(430,583988019210027683574592911094730413113348),(436,131407076188294),(437,9445881522749001294014),(445,262472305868950137102397882384),(447,77379554490087314904318097),(455,1531277205727518788),(456,32039670540121858879045636),(457,980554901272097694702830632989),(463,9187514495383337353363),(464,1139547059999383758),(466,860289795288826018),(470,15827720793143261036564),(473,1121517267924459668),(481,633902378470284654370748031029),(482,1540278906819698695),(484,68916815471344631917691028),(485,572025878662856733),(486,16711843924),(488,549710667369995814319500083332),(491,1387137825643929625),(492,9408852905719624155286),(503,572008833279582228),(506,63473212927221098099327446318045315116),(508,169328347856941),(509,18858631199),(511,8412665660499171639437),(514,563017030140674077),(515,9408852908469007302810),(517,123314344747336099095494722),(523,1585320400853270605),(533,2150173130585465956269840052797468),(550,34086538362900),(560,846777897163571333),(563,89471357791891152879812614),(566,51682885181447),(570,103915929854108),(579,732880452525379263565022674948),(581,68727664902206),(582,139654621200481),(597,1135037413527748780),(599,1603411766250586180),(600,1603411766250586148),(604,13691822245),(605,1139527816062607517),(607,34088081997832),(608,77380661420849020725158022),(616,195720251220036),(617,4685909891718528278550),(618,77078356066362584630313108),(620,1153061709319676109),(621,122408425186410819356295234),(623,9150693076925322674342),(625,1639370194458083372),(626,1639378441399271468),(634,1121500773102297223),(635,1860056470931103766),(636,4685896376522069377071),(637,2031845),(645,9372085527155850346583),(646,1144045712428351662),(650,1148557009106690210),(660,1139547610023633080),(661,314465182945278253756223389700),(687,16711860310),(694,1148555905367113890),(695,1144052860663316666),(697,1531292599561445461),(700,572025878663118940),(702,572025878663102495),(706,21476868151),(711,222122824687722),(713,77380661434337277001351325),(715,2031716),(717,130307430326404),(722,1153061708313116862),(723,3468379733113528639513),(734,1603450799383158837),(735,15385575466503869603893),(736,1769950938648330244),(737,1787965337157812228),(738,563000536660877337),(739,32947139744644019507281964),(740,1823994134176776196),(741,360325355262885896),(742,1842008532686258180),(743,1603340847750471748),(744,1878069770264682516),(745,3579091739243838603272),(746,1153058408301519001),(747,562996686222671901),(748,3547445),(749,1032535088169657762768803504164),(750,1585320400517718047),(751,19931840560),(752,4095654608808867905580),(753,8412688192243149996164),(754,1878056575655616589),(755,391843407708020753),(756,69827377725502),(757,3514653),(760,3449113),(762,3514649),(763,3547417),(764,3318043),(766,262470492037476332793191841836),(767,626466576952128180762808254596),(768,3383583),(769,454897650782060592),(771,3252519),(774,3547433),(775,216193674512613384),(776,1148538315999994054),(777,3547447),(778,16711352344),(779,12876304794493026664514),(780,1783483730447679532),(781,14942340130748496445506),(782,1819512527466643500),(783,169331569123381),(785,238718269719232532),(786,18790686740),(789,67),(790,3383607),(791,1860039978256883743),(792,3468379728163712974868),(794,1121496924677243028),(795,4686035998008270356542),(796,1396146123605008409),(797,1116962534965649500),(798,216192575000969233),(804,3547457),(805,1153058408234393753),(806,1148554809278398648),(810,1837515932202229766),(812,3449161),(813,3481929),(815,77380661434355418943291554),(817,12950091770787864870978),(818,14610298737421724516418),(820,1153060607526371541),(822,1603336999258464261),(824,1878069770264944708),(825,180324605132825),(827,3984951634066867372085),(831,9076622342514455814294),(834,229254952943669),(835,1603340847750348853),(836,9076870067985173766183),(837,20605184100368234344513846969725632540),(838,2621457),(839,13135468944696331903012),(843,3514721),(844,136354073264332),(846,1139548160517742812),(848,3481957),(850,16711581748),(851,32038969451241120420904964),(854,9335174024054528458776),(855,33551602609416438540681262),(856,1139547610023649464),(857,7268841412844082880644),(859,436900846270357524),(860,1116993323170717828),(861,1396163716932059167),(862,9335065929974743072916),(863,16710926403),(864,115767265224433358701256726),(865,4686035998008136097847),(866,3579091736498750930966),(867,77075810226508334890238102),(870,34086538346504),(872,3137857),(873,59152694578462176571797440854736879652),(874,77380439947315850935247001),(875,954848886466486293),(876,999917329071923353),(887,810733705034899477),(889,119998505593084561080893444),(891,119311306506264),(893,126452360814645),(900,609131788111892360949530787975),(901,8412399899736201928725),(904,139650191056927),(921,3579091739247999860758),(922,74357129233564152391721113),(924,65288783476248604302254213),(925,9445746396616225054880),(926,1116978479696093205),(927,1148519070989205558),(928,1396163716932083743),(929,11437373172956055117849),(931,21476401329),(932,1148541614467260561),(935,9445746397716005191887),(936,9408852905718818726041),(938,1121498015665127448),(943,1148541614803321039),(950,609136020532996765652402487430),(953,8153897781426362400790),(955,29140413972516),(957,193528878342238),(960,1153058408100176025),(965,7969822190145161560199),(978,12617996332616565071891),(983,126458468614348),(988,3221520392),(989,25503432811),(990,4612122919274464075798),(994,21475287071),(995,4685909891720205819926),(996,14093884496543291654188),(997,9076653869361651949718),(998,1720444885033271358),(999,1139547060267884750),(1000,55616491367525793297211525),(1002,3416421),(1003,3468379737509561810952),(1004,1387155418165714969),(1005,9408812373322977894598),(1006,3383639),(1008,9076770979996407218326),(1009,3416445),(1010,563017030140936284),(1011,1261055728110739476),(1012,1153061708313116883),(1015,77078356174451172697350306),(1016,12655038443398636167190),(1017,1540282755446104086),(1018,1130524467246309524),(1019,77380587570808037050065044),(1020,11437373172956055117855),(1022,3383679),(1024,1148557009912430812),(1025,1153060609405583580),(1028,9445746397714998100125),(1029,4686022487209388245054),(1031,279252317176627220),(1032,2548021),(1033,13135613059886018633764),(1034,3416405),(1035,1013430876867567764),(1036,9445872506202488479932),(1037,34088417640484),(1039,1873550777609060432),(1040,4612235513113439019090),(1043,1720444884831944759),(1044,25703202864),(1045,1116976830227316788),(1046,1153058408905760952),(1047,1153058408301519029),(1048,959370087072440467),(1049,990910129817165977),(1050,7969961830873688367239),(1051,563003285842878486),(1054,105015844151461),(1055,3416373),(1056,1153060607593390268),(1057,1153060606586618013),(1058,169328482099220),(1059,136347965464629),(1061,30528992889958886600376340),(1062,391847256133115929),(1064,1148522920622260386),(1065,3394583752915957235732),(1066,128150748948012475185659933),(1067,3514709),(1068,725163659088871452),(1069,1720444883154198590),(1070,572025877857493021),(1071,77380587521269540660576461),(1073,1878056575655387161),(1074,7268863942938726662278),(1075,9445872513899069612189),(1076,115465033918152339079282710),(1077,7969822190145161576581),(1078,454893802491346952),(1079,3375166),(1080,69822679760934),(1081,1153060607123431581),(1082,175925551824927),(1083,169330361147412),(1085,1333121018596032520),(1087,175930383663135),(1088,1445725307562344510),(1089,9187491980684071469264),(1090,436900846270726152),(1091,9445881522749001547998),(1092,12655038445049581330454),(1094,1139514621721690274),(1095,3449129),(1096,8302025742199402438809),(1097,563017030140919888),(1098,169328482099236),(1099,563003285439946777),(1100,12618144956902162448454),(1102,1603336999258325045),(1103,9408852909568585629841),(1104,1139534415213011077),(1105,572025877857550365),(1106,9224480046622017282231),(1107,1531278304836354068),(1108,1333121018596032550),(1109,1153061709118496990),(1110,9335160511064878760114),(1111,2891838),(1112,53332622934078),(1113,1153061707440578750),(1114,34088417640468),(1115,34088551882772),(1116,1387155418031472669),(1117,1927609366165757972),(1118,8523368657784919343254),(1120,125357547421861),(1121,846777897297813668),(1122,77078097838972647616594086),(1123,77379738971042150020751376),(1124,9335178530960543547549),(1125,9335065910730000933012),(1127,3210102802479491235860),(1128,9076770979996205965462),(1129,828761849185280148),(1130,15975263202941212065817),(1131,1121518367436087446),(1132,5152341173534926822957440892027030),(1133,228701640097800),(1134,3579082725447514095624),(1135,3394583752915957219336),(1136,9335174021313602404500),(1138,4685720713594532995080),(1139,972894631594926228),(1140,3394583752916225695752),(1141,3481897),(1142,1148557009711014095),(1143,623989487689483388551901184148),(1144,8412674664949647351940),(1146,1878109352683544658),(1147,30528992813381748808515604),(1148,2629913),(1149,9408879927867479834831),(1150,9445881522749001547966),(1151,1265540635704983572),(1152,1540278906014556182),(1153,3221430294),(1154,69827377725495),(1155,1261037034399662085),(1156,1333121018595950600),(1157,62870636653085369849487502),(1158,208915598639155),(1159,76169374120719644240347284),(1161,9187514498681872752846),(1163,14093884498192760496183),(1165,4612172462718655832146),(1166,972895731307806868),(1169,562996686088282132),(1170,9445854497301537136824),(1171,17047216301),(1172,1139534415213011140),(1173,74357239914028594649227462),(1174,9076811514592278274246),(1175,9408960992110882447510),(1176,609126650177158998776142250116),(1178,9445746397715736682656),(1179,9445746394417134690464),(1180,180325745983495),(1181,8523251547150365376687),(1182,9076811516241478590614),(1184,7969952822025031950489),(1185,9408852906269715513494),(1186,180326417072145),(1187,30240126787606),(1190,77075810226509984157679766),(1191,8301827554674377588872),(1192,4686035992509906411545),(1193,76775866172376166591283348),(1194,208915733127260),(1195,633902378470018916152197423266),(1196,21475344401),(1197,1139534415213011092),(1198,7969952822021810364549),(1199,69827377684511),(1200,77380661402821425928437922),(1201,1130533264211607716),(1202,77380587570812985120686244),(1203,1153058408234655928),(1206,14647012062339038109700),(1207,1261023840260128773),(1208,1585320401323122719),(1209,1585336894333083677),(1211,1720444884832075831),(1212,8302007727800557535380),(1213,1121518367436087431),(1214,9150148063845512028215),(1215,20871307295),(1216,77379554490089514531528857),(1217,9445881522747390468275),(1218,8523220020303169265814),(1220,1585320401255964703),(1221,53332622934064),(1222,9408956492909435797708),(1223,633901773121827542679561085076),(1224,139104127328388),(1225,1153061707239252158),(1227,16644038719),(1228,1130525566757953671),(1229,77380661308244735987212496),(1230,9445804952206936891567),(1231,9076798003793396162695),(1232,1153060609606779089),(1233,2695489),(1234,9187469458837173674137),(1235,8117540287063797440669),(1236,9335025395928627847325),(1237,14942159953224739758086),(1238,1477236208819634201),(1239,2150175605558518084890695901233196),(1241,1585320401323089951),(1242,18790686742),(1243,609136020754362200886062203014),(1244,11437260579116744433689),(1245,13023973324872827199510),(1246,564567156693471044646867304605),(1247,208915598762076),(1248,208915598639163),(1249,9076622340864584368191),(1250,9076798003793396162710),(1251,9150431836806692667540),(1252,140204712886460),(1253,68010047175511386971357332),(1254,37480722203630075017445425),(1255,140204712960220),(1257,162730136969224),(1258,1148557009711120606),(1259,9335065929974743187652),(1260,7859141737249454194841),(1261,1148557008100319422),(1263,32038674285319895036256262),(1264,1878069770868924493),(1266,2211017883516157902312198535028742),(1269,9224412492627606724791),(1271,9187437916045448609949),(1272,1711436586065633325),(1273,15089819494550180372486),(1274,21475319839),(1275,1878069770600489028),(1276,1153060609606778989),(1278,21475876923),(1279,77380587633858430155210914),(1280,108312969494662),(1281,8302034750497363517593),(1282,972895730300797023),(1286,115465033918153988346667030),(1289,3137598),(1290,1585336894333091871),(1291,1153061709319471277),(1293,153933305774097),(1294,1153061709319610556),(1295,269902968788186869195566759980),(1297,194065480204296),(1299,950360688592978068),(1300,140204712976574),(1301,222108462825521),(1303,9335178538108174434461),(1305,21475876895),(1307,945892588104301574292467490895),(1308,3468379745757778141209),(1309,1153060607593250989),(1310,9445746397715736240273),(1312,1153060607526084765),(1314,169328347856901),(1317,1153060607593193645),(1318,1261055726500126728),(1319,193520556818509),(1320,1139547609419669688),(1321,1116979029519540358),(1323,162730942431257),(1324,7859159753297432559769),(1325,762648444787333518975123759124),(1326,1878047778421514265),(1327,4686035996358532849689),(1328,169331569106994),(1329,1531279404348096532),(1330,169328750534692),(1331,222122824515642),(1332,162734499274760),(1333,2150098843603716468584701136879620),(1334,15089828501747556081668),(1335,1819524075560099884),(1336,314468810091802611547632033836),(1338,119989097627488584571437060),(1339,119989023840511190087385094),(1340,1139548159779184797),(1343,123314344715807602564980802),(1344,1819630178432172090),(1345,14905446623357811671084),(1349,119688268305299409180672066),(1350,1783483730783207455),(1351,1878056576125411410),(1352,101167217795220),(1354,14020912673430140526628),(1357,136345280520215),(1358,77380587570808034231074973),(1359,633902378470293655521213210786),(1362,1153061709319733421),(1363,15089819494548301324294),(1364,9445746397716005118112),(1366,136345952182359),(1368,1117016417478754461),(1369,1932099771653857362),(1370,9445746396616224669841),(1371,1153061709118636254),(1373,1148554259522642124),(1375,9150148063845512028228),(1376,262463237929012188374643032068),(1377,9445746396616225038496),(1380,139654620520501),(1381,16711942240),(1383,2039908),(1386,1391626030229389320),(1388,136354743099429)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a720c8c4c70e99 0x298429985250962 0x66c3ea843d0b7e 0x83629983b4840b) (w 0x1d142a588510021 0x8f407186208023 0x2a9400887630446 0x463ab819b077e)) (q (w 0x152c32f8015110d 0x11e445540158a06 0x81641f820481c7 0x1cdc37282b312b1) (w 0x2932117c2db0302 0xcc4ec423980c6 0x137a133c26f11e2 0xa06081825f0356))) (q (q (w 0xd9c14082670ed5 0xdf4283862d093a 0xacc11786990c7e 0x14dc1cc84ed0f82) (w 0x1af439b852d0a76 0xfa444887f709aa 0x292c3a9808b01ae 0xbb4259422f887a)) (q (w 0x13b41634267833a 0x17fa140c6690fee 0x382143c43d0062 0xfac2ea428b8126) (w 0x1d143f78010852f 0xb0e47f87e68023 0x275a163c19b031d 0x161c2cd82ed8a66)))) (q (q (q (w 0x92612480df1032 0x1d6c39885e70dc5 0x95413b82db0302 0x1cc2186c4c70a52) (w 0x18c10285ef149a 0xdb4043434b898e 0xb424e81830052 0xdf439d85190b36)) (q (w 0x10f414087f70d7a 0x92621e8248805b 0x1e041248a4b0059 0xf9c21e898e805b) (w 0x161c25b82ec8493 0xb7a140c43d1032 0xf9c14042df8656 0x22e525808a8503))) (q (q (w 0x23a176c61b1455 0x293c1b9840f0c36 0x125a195c4950922 0xb3a1b2c377083e) (w 0xaa615483678426 0x71a1b6c06113a5 0x17425a8319139a 0xb9c49c85c9033a)) (q (w 0x1b0443443bb8c36 0x121615d81030fe2 0x7721b3c2b106cd 0x8342c3448f8436) (w 0x16f429989f8841b 0x402258c7d50b7e 0x5ba080c6f301f6 0x10b21ffc9bd07fe))))) (q (q (q (q (w 0x1644b7442d8c2e 0x12d602c89068967 0x1ff43ee8a370929 0x135610b82d0896f) (w 0x173226bc0fd14e9 0x259226fc0af013e 0x40c10544f385c6 0xe543d2450788de)) (q (w 0x76c0eb808a8a2f 0x14662da87b083b7 0x132c3cd85b5040d 0x14e620488b0840f) (w 0x2c4e4844b0149 0x29610387b10f36 0x1ed437e80f709a5 0x146410380a50f36))) (q (q (w 0x114c45840a58eb6 0x272415088870812 0x5c005836b0a06 0x42005c7b10a7e) (w 0x18c16387150896 0x1e643ce87630df2 0x2e05282070016 0x119c305883f0961)) (q (w 0x112c07a85c90c12 0x27c05787190a56 0x58c22e8063031e 0x1e843da86fd0336) (w 0x81c005879b0ef2 0x2e3ad8519014a 0x81410c806111b5 0x463d386e50336)))) (q (q (q (w 0x1e84186834b0d59 0x1d6c00584890f62 0x5e11d80228017 0x17b444487fd1419) (w 0x3dc05b81270f6a 0x8e3d887810dfa 0x2a44a980e50a55 0xdcc1fa40a58136)) (q (w 0x29a41b38973016f 0x1ff447586470d36 0x17cc2fa85f706ee 0x29409481850bda) (w 0x9c401087b508ba 0x1de4011818d0ece 0x1e6c3d0874d0f5a 0x1bf403188730e32))) (q (q (w 0x16d400587b10f02 0xa9c2fe40218f62 0xf9c01685288047 0x10f400588730f62) (w 0x2e01085b90042 0x86030826b0929 0x1d7400583c30919 0x29615688ae805b)) (q (w 0x22641fa831114d1 0xdcc3ee87fd111e 0x18fc32186490342 0xcac4b98495149e) (w 0x117404581f7014a 0x23c42d83ba814b 0x1f543fe865901fa 0x1a544dd86490c1a)))))) (q (q (q (q (q (w 0xd4c34d86930d22 0x29420483a10922 0x1edc3be8571055a 0x1174439871b0ea6) (w 0xacc100886e811f 0x6c4a9873701ca 0x1df406b88f104de 0x2a429540a58f82)) (q (w 0xbda054c0f1021e 0x49c2f685f70fba 0x18c054873681eb 0x1dac2a780a50e02) (w 0x5c3e0845d011e 0x21cc38d87a70efa 0x5e3ce800b005a 0x8610c83790041))) (q (q (w 0xb63e4856107e9 0x1cdc03180f101e9 0xef2047c17b0e02 0x64c17189c7026e) (w 0xde4030802100d2 0xa4c1ff808f0dca 0x117422580dd0976 0x1ff41b3802c8043)) (q (w 0xb9c17f802d8c92 0x1a4442869b0d22 0x1a42047c45d092a 0x1cda016c69b005a) (w 0xb3431f87dd0202 0xe4c4b9861b14de 0x23c1b98377005a 0x1e9c22e819d032e)))) (q (q (q (w 0x2da054c77d0f6e 0xd9424a89730426 0x223c34b81c714d2 0x18fc32186470ffa) (w 0x186c53782cc816f 0xdcc1bb802d12e6 0xb626a845d011e 0x1edc3be80a9016e)) (q (w 0x1f02047c45d0f4e 0x153c05240a9932e 0x1a5c26b8392814b 0xb3431f86470402) (w 0x17405480a50ed6 0x11743db877d011e 0x6741ae408f8f82 0x191c05b87dd0ffa))) (q (q (w 0xb4031845d0c7e 0x1c0403180f501d6 0x2c010871b011e 0x1f043d387b70efa) (w 0xde404186e48043 0x211c010875c805b 0x1e7400b85ab0f82 0x18fa00bc00b098e)) (q (w 0x131c00540218a0e 0x8bc008875c8107 0x1f02008c2db0302 0x1f14519876b04d2) (w 0x1cdc11c85f50c8e 0x2c008812b0e02 0x1212005c0170106 0x6ac4e1401188de))))) (q (q (q (q (w 0x5c2dc800a811f 0x5e0bf84a28017 0xba447b85271095 0x131c3db40a58336) (w 0x145403740a98f5a 0x394092406f92ae 0x3d617484d0816f 0xea207ec2b30915)) (q (w 0x118c249410f90ee 0x4de0d68a6a824b 0x19945458415017d 0x97205fc62b0b86) (w 0x27c057813712da 0x10c44d041858446 0x63e218849d0ace 0xc7407380ed0b99))) (q (q (w 0x24240fc81c68343 0x173a0fcc19b00c6 0x1f542c583ab09ba 0x14dc2614201902a) (w 0xc3a102c54d079e 0xdfa103c3630026 0x11dc0c7422f88f6 0x466003811884d7)) (q (w 0x1ee2173c0631445 0x14ec47342f7842e 0xcae06e8816861b 0xd2e22f84211161) (w 0x86403085df038d 0xfb42dd85d486bb 0x2942918a6286c7 0xdfe0cd881a86f3)))) (q (q (q (w 0x11ca0c8c1910ea5 0x29c53b43938cc6 0xde605983788777 0x129a1e1c47d1279) (w 0x12821ffc34502ca 0xcaa20ac477085e 0xf841e7432b887e 0x88c0e244678a86)) (q (w 0x28405885c888df 0x11ce1ee83b88143 0x1932242c3db0769 0x11dc025448d87ce) (w 0x12ee2d6818e8963 0xee647384b90771 0x1f8c54a425384a6 0x12e634d86930bb2))) (q (q (w 0x20fc3f1890d14c1 0x1f5412c83a689a3 0x131c3e04259902a 0x107424b44d38f6a) (w 0x88c16144d786ee 0xb2e01982ca8587 0x141e22d83730d89 0xe5c019802f08e5)) (q (w 0x112421b800c805f 0x1534182892a886f 0x11ce21d8ac28893 0x1456049809702d1) (w 0x56a28cc0ab0489 0xa0c0b7415b8802 0xb8c52d428382d6 0x220a1d4c3ab0752))))))) (q (q (q (q (q (q (w 0x2ac45a43ab86fa 0xd7c2c844018446 0xe43fe80bf053e 0x10a431f801d0146) (w 0xb3440d88b5038a 0x156c1118871120a 0x1eca00ec2ad0802 0xab445b4401898e)) (q (w 0xc7c193844e8a53 0x14ae22e8578889f 0x25e2173c2e70929 0x110c03a454185e6) (w 0xacc2f440758646 0x7360e6848a8647 0x3822b0c1811569 0xc2c41a40e1800e))) (q (q (w 0xb8620c82e08acf 0x15ca09bc229026d 0x20a43e64579902a 0x18444cf830e8b03) (w 0x16c02a85c28b0f 0xe5c1ef83ce80ab 0x16f62a8873480b7 0x1d722dfc7e90fb5)) (q (w 0xe5c1e745cd8d4a 0x27522e7c54307ba 0x177e28184830a92 0xc4c18c80350605) (w 0x2c41c883a6806b 0xc2e18588bc8bcf 0x82e15d820b10dd 0x17f206ac0d512b9)))) (q (q (q (w 0x24c16e445988b2 0x24e2e7897b11ae 0x1362007c00f01c1 0x83c44340e18b56) (w 0x83e2b285a313fe 0xf7401880930765 0x5fc24f4093872e 0x13661b985dc85bb)) (q (w 0x25622e7c5ab041d 0x1bdc1db45dd855a 0x2406680748bf7 0x117425b407582fa) (w 0x9fc0f483a4819b 0x39c0768ac084ff 0x39c07685c2874b 0x17fe1ce88ac896f))) (q (q (w 0x8b446986c712a5 0x175c05c89228c13 0x1e3400f87948baf 0x153c18488c48c1b) (w 0xccc2fe41b7836e 0xb44166857b03f6 0x170a0f1c1e31382 0x5a184c4b300a6)) (q (w 0x5fc44f40178712 0xf0e2a483c28667 0x124424a840d135d 0x179c1d7454f949e) (w 0x10bc21d8698875f 0x12ee23c84ba8bcf 0xa02124c5b70491 0x16ac50b42818b6e))))) (q (q (q (q (w 0x12c61ce84b08c23 0x1ba00ac5ab0029 0x120c2df406f8b52 0x133e26785e08b7f) (w 0x962283c2ff0a0d 0x2a44304425985d2 0x182616b86f28bc3 0xaf230bc2190c79)) (q (w 0x27c12042bd8432 0x40616b81008483 0x78a16bc3310d15 0x15ac07141e3937e) (w 0x21444b040e38b66 0x8ce42882328663 0xdba198c54b0661 0x74414e436f86fa))) (q (q (w 0x15741fb8576853b 0x105e1bb84168c43 0x1dc319c4f106a1 0x193621989808c7b) (w 0x12e2a4847d0095 0x25da327c5b91031 0xfba328c2ad1426 0x1ed439888e10136)) (q (w 0x1ebc22984bb0806 0xf9c222873b0942 0x1ec42db88730eb6 0x100e3c9801f0f0e) (w 0x126c0c7837d0f5d 0xf9c2db833d0806 0x1e4c00f87870f62 0xa041a282f88807)))) (q (q (q (w 0x129c06d8165041a 0xf9c22285b70806 0x1e4c00f87870f62 0x8341248082841b) (w 0x1e4c00f87870f62 0x1ebc19e83fe8107 0x24a404983b308f6 0x16dc13584450e9a)) (q (w 0x119a106c08307c2 0x1ebc23d849d040e 0x28bc2c5853309da 0x9ac2228165040f) (w 0x9262db808307c2 0x129c39d83830f5d 0x16dc13584450492 0xe7a124c08307c2))) (q (q (w 0x126c0ac816b012e 0xc3c233409787c2 0x160c29980971332 0x9ac22283410686) (w 0x25e18f83e10b6e 0x2cc39883ef0f69 0x127437e845308fa 0x16dc1f084450daa)) (q (w 0x1e1c149875b0106 0x11ec1d54159841a 0x56404b87af02d7 0xf842db826b088a) (w 0x9ac10382490106 0x20c22285b707c2 0xacc4408a328107 0x56623d874e812f)))))) (q (q (q (q (q (w 0x155a041c0830f61 0x836352820784ea 0x926250833f0949 0x169a140c38d14c5) (w 0x148c1d642f98556 0x19e429288d4867b 0x2cc0cd8379014a 0x184c32481bc8683)) (q (w 0x17dc34d80cc837b 0x10043df43438bda 0xde610c84be868b 0xeb61cc842f1121) (w 0x289a1ffc4c71225 0x35606b80d5004e 0x8b406980c51261 0x100e0778730818b))) (q (q (w 0xdea15dc2bb1371 0x1952233c4110846 0x18c2e944bb954e 0x85c27081d4897f) (w 0x7cc1a784aa83ab 0xc5e17f831683e7 0x7121a7c45d14bd 0x240412d44ab8452)) (q (w 0x123a2d3c62d0fba 0x1194405448f843a 0x13062aa84c08ba7 0x27c22aac2b30ba5) (w 0x3320ecc21703b2 0x33631f86470d2e 0x174e4f08693082d 0xc14309c47b1405)))) (q (q (q (w 0x7742b689ea8cab 0x12561b984948adb 0x2aa232ec47f1269 0xf6c20a447f88fe) (w 0x8a415b827c882b 0x117c17342298ac6 0xade20d878e84fb 0x17822b1c5b910bd)) (q (w 0x772296c52d04de 0x6f444a4285850a 0x120c4c641bd8bb2 0xc2e088830a8cbf) (w 0x276209bc22b026d 0xb82115c22d04de 0x219448e42e188ba 0x198e23e83308cc3))) (q (q (w 0x199e20c84210e25 0x1242216ca4f0859 0xf8413544b98972 0x2cc30b466b8b6e) (w 0x19be29085748c2f 0xc2207ec55b01f9 0xc142df45178a2e 0xe1425345098a12)) (q (w 0x17bc20482008b7f 0x9da100c12911be 0x19bc11f42778476 0x66c41f85da847f) (w 0x19be21388e88bb7 0x24e43398aa714fd 0xb06160893a8ce7 0xb4410b82130a9d))))) (q (q (q (q (w 0x18a233dc45f13ea 0x1064409467d9566 0x18a442b86270d42 0x295c29286d28d03) (w 0x2984206831703f2 0x134432c888f14ca 0x1904321883f0faa 0xeca18bc0630336)) (q (w 0xd0438b46838896 0x1a561a087a88d17 0x9f2001c0030b99 0x148c121427d81e2) (w 0x96440f40a5814a 0x56e0ad81688487 0x1a84314833d1139 0x66c05c8855048a))) (q (q (w 0xcdc26d4169884e 0xbdc2c783670a9e 0x66c052433780c6 0x118c0e740a585d2) (w 0xb3419b85fd0a9e 0x299420e840d03f2 0x23ac32d86470d36 0x17d42fb883f09a2)) (q (w 0x18c17b85ef0be6 0xcde41f8a64839f 0xa19ec4370061 0x1b443e64437912e) (w 0x11540d144db859a 0xcf619e85e28347 0x1b0a151c2a30955 0x3940e244558832)))) (q (q (q (w 0x260048118838b 0x18ac12d813704bd 0x84c30184e28233 0x186c35786ab0392) (w 0x16441fb833b06be 0x25543dd8575053e 0x156c0de86cf0db6 0x17320dec2230c56)) (q (w 0x96432b41c98cc2 0xab40de429f928a 0x16a410741bd8ae2 0x3600682de87ef) (w 0xb7216fc17f0b7d 0x3bc09342dd870a 0x12ae3168118870b 0x152006c0130019))) (q (q (w 0x11ba271c127013e 0x154093446f855a 0x2440b881508a47 0x6641778609072a) (w 0x18740c285f90586 0x1d0c3ee862b0c32 0x3dc316825d035a 0x88c1eb83f90446)) (q (w 0x12940be84508123 0x546193831f093a 0xb7a0b8c5431259 0x1e042e641858886) (w 0xb0e23085cc84bb 0x17320f1c62103c5 0x3742e642df8656 0x81e2d8820681bb)))))))) (q (q (q (q (q (q (q (w 0x1682177c3830ac5 0x241a18fc505133a 0x116c24a405580aa 0x33e06785cc8657) (w 0xe5619384810b0d 0x1c22118c2310b99 0x10343f243d784e6 0x148445a44518aba)) (q (w 0x2ac0f0445b880a 0xa3e14785cc83c3 0x17320cfc19f0b99 0x92c2e6427584ea) (w 0x93e12785cc8497 0x1732230c7cb0b99 0x9c42e6424d849a 0x35e06b85cc84e3))) (q (q (w 0x1732128c2510b99 0x32c2e640d981b2 0x34e06985cc8197 0x173206fc0df0b99) (w 0x8b42e6426f84de 0x91e12385cc845b 0x69213dc23b04f5 0x8ec0d441a58476)) (q (w 0xa6e11d829a8353 0x1732149c2930b99 0xa242e644959186 0x157631a85cc8513) (w 0x17322b1c9410b99 0x243c2e6457591a6 0x164644685cc8b0f 0x17322d4c9530b99)))) (q (q (q (w 0x25342e645bf92ae 0x180e4d485cc8bf3 0x1732079c0f30b99 0x219c2e6406d80da) (w 0x13d627a85cc8c13 0x1732310c8910b99 0x8ec14c46358c96 0x192e41985cc8533)) (q (w 0x1732330c9ef0b99 0x1ce42e6469f9482 0x1a9643985cc8d47 0x11d233fc67f0b99) (w 0x29e42e644758476 0x1ab646585cc8d57 0x1bba357c9830b99 0x26142e646b58476))) (q (q (w 0x41608285cc8d7b 0x142a134c2690b99 0x76c2e6450b8476 0x22e04585cc83b7) (w 0x1732037c06f0b99 0x8ec09546c1905e 0xa2e11d828a8257 0xa0a361ca590b99)) (q (w 0x94c2e642838476 0x1b1641885cc84a7 0x3a2f0c5e10b99 0xeb42e6400f8476) (w 0x31606285cc8477 0x173206ac0d50b99 0x14b42e6422b8456 0x14b64d385cc875b))))) (q (q (q (q (w 0x1e32103c2070b99 0xf8c1ca45cd879a 0x1b2e08189468d93 0x1b462e6801f0f25) (w 0x10ce23c84330665 0x145a230c26f08c1 0x18fc32187dd0be2 0x186c332858f0a2f)) (q (w 0x103e20f840f08ba 0x14c2e189ab0519 0x12cc1538a6f0c32 0xd0c16684d506ce) (w 0x103e22e840f019a 0x1a6c4b98a4f07e9 0x17b42fb83430ffa 0xa321a1c36709aa))) (q (q (w 0x273c005409d813a 0x124420483bf0c1a 0x1a6c3e081550f7e 0x145c18485f70686) (w 0x2e04e877d0f6e 0x8fa146c51f0405 0x1f0211fc83f0fc6 0x12042cf410b8216)) (q (w 0x24a21a1c5490ad6 0x107e32788a11322 0x18d200fc01f0689 0x44c1d644b38b76) (w 0x14bc12745178b7a 0x56e0ad816e8a5f 0x43e41f8815021d 0x193e49b87cf094d)))) (q (q (q (w 0x832060c2ad0181 0x5a2297c2750a5e 0x157c3ca416985d2 0x1bb61cd85e28da7) (w 0xb341b384d50045 0x8362d7820c8047 0x1bbe14980cf0499 0x32379c4210ba1)) (q (w 0x2a7a006c39b0732 0x1ba1ccc5650b32 0x11c4215406f84e2 0x16cc459442b88d6) (w 0xa3c0cf825088d7 0x1be615984da833f 0x286a1fbc53f07ed 0xf8c2de46ff8166))) (q (q (w 0x194088813a8e13 0x5c4258830e8277 0xc4a0b8c54307c2 0xea2172c2e506ee) (w 0xc3e05c88b90a4e 0x5c211bc237003d 0x7a0b8c4c7064e 0xd5c0f1432788aa)) (q (w 0x1474257858883c7 0xa4c2c543578ab2 0x110442043a98b72 0x1a6426387ae88ab) (w 0xb6e16d860c895f 0x1bd2258c4770d31 0x1e8a28ec6d70d6a 0x4439b40f581ea)))))) (q (q (q (q (q (w 0xef435983ac8b13 0x8ac06b86210596 0xad615a87f88597 0x162e25a85c90b1d) (w 0x1162012c0251239 0xde222cc54f09b2 0x61c3b0437980c2 0x1efc20c85cc830f)) (q (w 0xadc38e454f898e 0xf8c11742b78cce 0x2bc02c811c845f 0xf601e831480b3) (w 0x19fa310c53b0499 0xba414f46678226 0x11431083d4853f 0x932088c1110282))) (q (q (w 0x66c14f424d8a6a 0x131c086839e8c43 0x13ac28d410d87ca 0x44c13785f8873f) (w 0xd7e1af84ce8bf3 0x56a246c2710919 0x74c14780710a2a 0x1dc1c1863282b7)) (q (w 0x111427783a880ef 0xea62dc8454851f 0x12ba22ac5b31335 0x64419283210652) (w 0xc960bd87d08643 0x7a194c5b308fd 0x15241ca42e185c2 0xb7622182dc872b)))) (q (q (q (w 0x7a103c3ed040d 0x9bc0624147828e 0x11fe2d98662818b 0xf5a267c5490d91) (w 0x13342e343d78a8a 0xb5616a84ba8a2b 0x130225dc4cd143d 0x106423344c18aa6)) (q (w 0x26611a809888cf 0x8d612a873f0d8d 0x14d42ba82850499 0xa162068970849b) (w 0x1b0a266c0570d4d 0x8322a9c22d04de 0x16ec492420d8a7e 0x18ce0bf894e8b8f))) (q (q (w 0x36629a80d9033d 0x22a20cfc2e90d09 0x70a266c909099a 0x195c3058057007a) (w 0x102c33e823c807b 0xddc1aa82250722 0x21ec18c83151456 0x17244f9819b05d2)) (q (w 0x15e05280a70176 0x1a1c181831b09c9 0x8f431386810d42 0x66c17481cb044a) (w 0x14442808a9c8387 0xcbc25484dd0986 0x1a843df889d0d0e 0xba43a986270d02))))) (q (q (q (q (w 0x7f40d841cb8336 0x1ec42a681cb0c3e 0x2e438d86d306a6 0xbf42e086050c82) (w 0x13340d585c91456 0x1aa44f986530386 0xba40cd803d0776 0x29405380bb0c16)) (q (w 0xc4401a862b0f6e 0x15c05289f30ca6 0x195c174819b007a 0xd631587b70c16) (w 0x19d42ec86a10d1d 0xe4420583a70cf2 0xd418982e506e6 0x18ac32b803d13e6))) (q (q (w 0x2ec0cd82e90f6e 0x15ea01ac19f014a 0x11ec25840578832 0x6c62d58592833f) (w 0x92449b8171095d 0x5aa0e1c3e10b76 0x11ec368416b87c2 0x1004220843d0f5e)) (q (w 0x12120e5c3fd098e 0x2a6c3eb41fd872e 0xfc04442e588a6 0xac0d2403f811a) (w 0x13a425e835103da 0x17416c40898706 0x630381010002 0x4fc02180c30641)))) (q (q (q (w 0x10e43581130286 0x13413185990aad 0x44c2de827307aa 0xc82026c53f098e) (w 0x17629d839b07ae 0xee2046c76d0fc1 0x17606b822b00ba 0x30e49888350641)) (q (w 0xbe06f802f0ab9 0x25ea09fc27714a1 0xe5c2a1811711b2 0xc8208bc5b50cd2) (w 0x36e34182b901b6 0x1f82046c3970119 0xa40124045808a 0xa60208044804b))) (q (q (w 0x1e62020c26f0b51 0x152c11940458992 0x164419f831e8287 0x15942768a1d0b06) (w 0x110421884ae834b 0x8ce062851683db 0xc1c102820900fd 0xc141b783e3147a)) (q (w 0x87c28d407f88f6 0xcc200cc50d0032 0xdf40a8421f9476 0x11f402589b682a3) (w 0x14dc04442638a92 0xbd42a083b501ae 0xf6c28442b987d2 0xbd61f4856085b3))))))) (q (q (q (q (q (q (w 0xc0e3c786950e05 0xdf4281839f0995 0xc4e3f483d88623 0x128a048c2b50121) (w 0x12ba15ac42f08f2 0x13c428d431986fa 0xbcc044431b8706 0x12ba044c5310876)) (q (w 0x24dc25742f388e6 0x24dc20a82f2863f 0xda41e742f387b6 0x168c2d285331332) (w 0xa6c0fa432f8a92 0x4961b9812483eb 0x7b214dc2ef095d 0x12ba107c20f11da))) (q (q (w 0x924257433f89da 0xf8c267815102fa 0x83a0a8c47d0b66 0x83e2a4847d0b66) (w 0xc3a10ac2150c39 0x10e410f4249902a 0x6c414a84af0902 0x1d420d8c5ab0bbe)) (q (w 0x64423e85490466 0x8ce2b28608843f 0x12ba187c481095d 0xd0c25743518706) (w 0xd0e2ef85ab034a 0x1cc21a9c3c51581 0x112425743698556 0xc4a1c8c5330ad6)))) (q (q (q (w 0x16b41194313860a 0x87e1f1821e8467 0x186a1cdc4d708b1 0xe7e4c4841709b2) (w 0xc3a1d3c11308c1 0x16ac4ed85df034a 0xce428a430f8a92 0x23b40c7829a8673)) (q (w 0x63e23e85490b66 0x11ac2d1856b095d 0xa6e23e85490b66 0x15c4fb89c10671) (w 0x116202bc7e30832 0xc442574339854a 0x16cc0bf84331012 0x4440e443b5843a))) (q (q (w 0xf7c32580d70afe 0x72621a84ae8223 0x152407085df0b9e 0xf7c06b88e68773) (w 0xddc01143bb872e 0x38432f402388ae 0xf160c885490b9e 0xc2c19043cf9592)) (q (w 0xcfa063c397018e 0x177c40083f70902 0x3c046430b8322 0x3442fd400f8516) (w 0x113219fc7010517 0x15425b43d589c6 0x136433283d501ce 0x190c32385f10d2e))))) (q (q (q (q (w 0x12d41d24055859a 0xdcc23185f705ce 0xabc19c85fd0d36 0x1b1a152c055054a) (w 0x240c3bb80e50442 0xa940ef8217032a 0x1edc02a82ab0ed6 0x64408f827b0efa)) (q (w 0x8860ca82f683bf 0xcfc56481df0e6d 0x1e3438d8397077e 0x66c35f82a483bf) (w 0x2a4031811d032a 0x66c25d823e84f7 0x4741b985ef032a 0x1c9403186b70252))) (q (q (w 0xecc229809b04f6 0xa920cac1910126 0x1dc439480630442 0x10340ef81950f12) (w 0x102420c8421083a 0x1c6406886fc832b 0x6542e684c70766 0x108420e840d03be)) (q (w 0x162a0cac4090832 0x1e9a0efc6490bee 0xf3c3df4221898a 0x8fe0ca84090f1a) (w 0x88401ac3bf0069 0x10a11fc7b1047e 0x1ed2021c3e504e6 0x1024185827b8df6)))) (q (q (q (w 0x131c0ca87b3098e 0x44c0214195847e 0xf7408b80da8087 0xecc018800e81b7) (w 0x150c263839707ba 0xc6041879a801f 0x1324041c3ef0e5d 0x11f43d5423f88a6)) (q (w 0x11611f80450992 0x23ac0bf836d0dc5 0x1e6c31385bb05e6 0x26c022819b048a) (w 0x64426380930766 0x23ac322887e808b 0x115402f81c70f22 0x61439486e10432))) (q (q (w 0x66c0b884af0706 0xf840b585bb0f0a 0x1143c186f50992 0x17e0b88350808b) (w 0x71e0b585bb0daa 0x11602289a50f06 0x112041c4530105 0xc211fc1950812)) (q (w 0x2b2a17bc195098e 0x1c2c0414339832a 0x1bac30b86dc8107 0x156c041819b012e) (w 0x66c30b408388a6 0x20c3d586e70e0a 0xe0c0c28455093a 0x5ac2dd8171095e)))))) (q (q (q (q (q (w 0x10041f084090992 0x71c19c823f05ee 0x1732041c3390812 0x123c18d41c7801e) (w 0x642b481dd0a1a 0xe0c1d4869d08ea 0x131c0b584af09da 0x64433585b70616)) (q (w 0x2b2c2048401047f 0x109c264868a85ef 0x12741d5805e8617 0x17e1f085b108fa) (w 0xbdc213830b0dd1 0x20c0ca8409038e 0x1ca414b8722838f 0x114c0a782ad0566))) (q (q (w 0x5c42578383093a 0x156c1f2816b0b76 0x1ed4565823f0802 0xbde565805f098e) (w 0x129c229809710b1 0xe0c213855b093a 0x5c411f84af0802 0xf94204816b0b76)) (q (w 0x17c26387b51596 0x71c17b84091596 0x20e0ca84090106 0x107c2dc816505e5) (w 0xcec215409792b6 0x1cdc15980fd029e 0x1efc2ad877d0f6e 0x1e743c6815d012e)))) (q (q (q (w 0x22aa0aec083032a 0x16cc13183830722 0x11f40b2c75f08aa 0xe5c204815d0f82) (w 0x20c3ce878d07b6 0x13cc52e415d832a 0x4a408e85ef0326 0x18c1a087a709ce)) (q (w 0x71e2dc87010166 0x5740ca879d0812 0x218c25d42f78106 0x190441f824503ca) (w 0x42c07e8a3308e2 0x1c04059877d0e6e 0x57421184110b1a 0x3f604182f70f7e))) (q (q (w 0xa8423f80770535 0x2974164876b05c6 0x17bc41f82190fb2 0x1b9437f85f50c8e) (w 0x1c040c8847d0666 0x10240ae80fd0f82 0x1de04181950f3a 0x47c1df83970515)) (q (w 0x12841c1819e81fb 0x1f020aec5b90c9e 0x1cdc229847d0df2 0x5f40ae87bf03cb) (w 0x6f43b5424587c6 0x1f0434c839d0e12 0x127c2d9837d0706 0x5743df82450942))))) (q (q (q (q (w 0x2792122c3e302fa 0x122c0a7803908e2 0x88c294887108de 0xacc1ce87090ed6) (w 0xe0c3e086990ab6 0x128424f85b306fa 0x1e340ae87bf03ca 0x5f41f1877d01fa)) (q (w 0x6543ce80770e6e 0x42a01cc0830812 0x1c04055845308fa 0x20fc12440778e36) (w 0x1efc2f787a70b72 0x1e3421386250682 0x2ac0ca879d07b6 0x20c01c871b0e02))) (q (q (w 0x9ac0ac84ae81fb 0x482085c5b905de 0x28cc1e9864301ca 0x743b587370aa2) (w 0x1dc38080ab0f6e 0x1e341cb81950f3a 0x20c01c871b084e 0x4840b287c08243)) (q (w 0x109c3c6839700c6 0x1c6c07e810b0f7e 0x1e7401c80770e02 0x3f62048083032a) (w 0x228415c80c70995 0x11dc23d878d12b6 0x31e1f1810b033e 0x64407819b0441)))) (q (q (q (w 0x31c05c86e50432 0x13b41d482b308ea 0x67c0c0849b0e6e 0x42c0ae85b908f6) (w 0x662c683e30e36 0x1e7407e80390812 0x2fa063c1950106 0x5dc01b859506c2)) (q (w 0x57c31f86010ffa 0xa4416680a3016a 0x1edc22987370566 0x1efc21480fd023e) (w 0x20c01c871b018e 0x1b6400e876a806f 0x1e3407e87b7006e 0x1c6c06387bf084e))) (q (q (w 0xe5200ec0830072 0x1d7c1c184af01c6 0x743e0803788aa 0x20c3ce80fd07c6) (w 0x1e1a00ec409032a 0xf1201cc7b30832 0x29c2041c5df0742 0x784166849106ca)) (q (w 0x17dc41f86470d36 0xee205fc5ef0bea 0x1a6c3df849108a6 0x742f785f70de6) (w 0x112c1e240c78322 0x12440f1849681fb 0x17dc3f186470d36 0x148a090c5ef0bea))))))))) (q (q (q (q (q (q (q (q (w 0xa1402a866502e6 0x48424884d7024a 0x31c05f87c080ab 0x1edc00e80630252) (w 0x1c04055879d0efa 0x8c3e040c78e36 0x1efc24b80fd06e6 0x17dc09086470d36)) (q (w 0x18c25f81290bea 0x1c043be87b7003a 0x2852092c0c70f3a 0x192401141599446) (w 0x224c3f286cf06e6 0x77a0aec55b12aa 0x28540ac869b01da 0x17244fa8a6682bf))) (q (q (w 0x26d434d80ed0c92 0x1efc090816580aa 0x1cdc0af87c101fa 0x1df43db801d00c6) (w 0x31c09280af013e 0x17ba063c79d0e02 0x2cc07ec625021e 0x31c3c6801d021f)) (q (w 0x120c4c940c78e02 0x2ac56a8844824b 0x5ce0c881dc82bf 0x21420bbc1910511) (w 0x6442c841958322 0x7760c885be833f 0x4120efc19107a1 0x64414a41058322)))) (q (q (q (w 0x560c8801483c3 0x1ba045c1910115 0x6442e7406f8322 0x7960c8827e83c7) (w 0x24a124c1910661 0x6442b640938322 0xa160c8848e84ff 0x11fa062c1910189)) (q (w 0x6441cc42898322 0x9360c8824c8517 0x17e2148c1910595 0x6440d242958322) (w 0x6c60c881b0834b 0x30a107c191041d 0x6440a140c38322 0xb2e0c883428287))) (q (q (w 0x1e320c8c191061d 0xc8c39b42e38b8a 0x1f0217bc01d05df 0xf6c21f803705de) (w 0x1efc17180c7003a 0x3f607e878c85c7 0xf6c21e80770215 0x8741884077818e)) (q (w 0xb643b581950306 0x10ec2f3815f0536 0xf0c01b82f301ca 0x1efc17b87c10b66) (w 0x2ac07e83db00ee 0x18c063801d0e36 0x71c3c640778e02 0x1dc0638445012e))))) (q (q (q (q (w 0x1c0400e807705c6 0x20fc320858480ef 0x3f605287a6818f 0x63c21e80190f81) (w 0x52a0afc07707c6 0x58424984d506e6 0x17ac34b8641055e 0x52e45d86f308b6)) (q (w 0x13143d380c70c3d 0x2b243ce40c78f62 0x131405c80fc82c3 0x1c6c0b080830f1a) (w 0x740ae40b98f62 0x1efc3ce87b70efa 0x23c26640fd8172 0x2d416689f5061a))) (q (q (w 0x1904305809b0146 0x1e9c19684d10296 0x131439b84530cbe 0x1df400e83df0db2) (w 0x1ec42a6871b0f6e 0x1dc063876b0226 0x1f043ce80b90f7e 0x175c3c6408f81fa)) (q (w 0x1c6c05c87bf011e 0x1f0419187be811f 0x741e1815f0e6e 0x28e03b8113011e) (w 0x1f3c03fc4ff00fd 0x16e40c787c10032 0x1ec403b808f07c6 0x1e340b482208033)))) (q (q (q (w 0x6f43b580a3016b 0x643df87b10e36 0x1e9c436876a8033 0x131438480610432) (w 0x11f43a487e90dca 0x643e084fd0b66 0x6603b808f0f62 0x23e07f80f90b85)) (q (w 0xcf201ac0350f39 0x54c3e080a391f6 0x3441ef8397098a 0x1e743d8801900ee) (w 0xd411040b98e6e 0xd63d880b90f1a 0xdbc10282090371 0x13fc182847b060e))) (q (q (w 0xf8c1228ab10caa 0x1ec400c8077006a 0x8e47c80228033 0xf94089892f0099) (w 0xd043c34035872e 0xd043c1404d8f42 0x17d405b40778f32 0x1e1205bc62911ae)) (q (w 0x98449740b982c6 0x3462d78967024a 0x1de43da815d0f65 0x12fc011812881f3) (w 0x18c46e837300c6 0x1c1c39280be8047 0x39403189b502b2 0x45c05480db011a)))))) (q (q (q (q (q (w 0x742a184c7027e 0x23600c83dd0912 0x131c00e80a901f1 0x131c3da808d0032) (w 0x2cc2e6408d8032 0x7431587ad0046 0x8e0468019098e 0x8c3c883410f55)) (q (w 0x8e00c84c9011a 0x1e8401882c70e31 0x2fe00c84c7011b 0x1b3c3248a330e61) (w 0x2fc20080db92aa 0x64263801d00c6 0x2fe01180190992 0xe8c00c843f0089))) (q (q (w 0x2ac05b8518808b 0x114007871f0932 0x18c2dd82f30336 0x132405f879f0f56) (w 0x132007c0230032 0x6400784c9098e 0x8e46883c8801f 0x64263800f0df9)) (q (w 0x12fc0b18798801f 0x98c1e484530136 0xe5413b80d107fe 0xe5c1ee89670992) (w 0x214a022c5af098e 0x1e1c05982e90806 0x152026c7a10ece 0x1744091869301ce)))) (q (q (q (w 0x27c0b240558242 0x1ca402a8121015e 0x13202ac7710f1e 0x3c2648045098e) (w 0x2e2026c019003a 0x1340d8851d021e 0x6400784c9008a 0x1e2402a404d803a)) (q (w 0x13240268303086e 0x640078045077e 0xd340fa404d803a 0x1c00981a90886) (w 0x130428785030a26 0xb144a185330fd2 0x63c13b828904c2 0x17c23e832f0aae))) (q (q (w 0x132403b83e102e2 0x131c00e8045009a 0x6400785af0a86 0x9ea003c0190c2a) (w 0x4c4011400f898e 0x16ec17985c7025a 0xf942a181710992 0x4e263879b072e)) (q (w 0x66c0e5835d118d 0xc43d0823f055a 0x15c4263879b0ece 0xf9426485b50baa) (w 0x60411781ec8047 0x131c06d40458ac2 0x1ed400780230802 0xaac1bf400f898e))))) (q (q (q (q (w 0x1d9c39887a10446 0x3c26480350047 0x10c0114035898e 0x294371810702f6) (w 0x131c3c387a10c42 0x1c62011c4c9006a 0x63c0a8840102d2 0x4c3cd87870f42)) (q (w 0x8c1f284c70992 0x7400c8007001e 0x3e4af8736800f 0x141c18e84df0c61) (w 0x18b4048401388da 0xc041fc89de8033 0xf1c3f9890903f2 0x20fc3ee88eb14ca))) (q (q (w 0x18c2f785ed0be6 0x137c25f401d8336 0x8e1bb82d7063a 0x1ec201ac1e11391) (w 0x1c3ca87bf0256 0xddc10b82a48087 0x117c13e890308a2 0x1e74021873701e2)) (q (w 0x1c3ca87b70efa 0xb1c2cb404d8e02 0x165a02ac70100c6 0x1c04031811d0336) (w 0x2242b5869880ef 0xa843d3846b0b46 0x1b9410c82c910f6 0x2cc3c6843f0666)))) (q (q (q (w 0x152c02a871b00ee 0x23ac32380190ed6 0x17cc2fa85b3107e 0x8e43e085ef0bda) (w 0x114c031873712be 0x1c0400387950f6e 0x88200cc043009a 0x8e417c87b1003a)) (q (w 0x1e543db873701e2 0x6600c8701000e 0xe82007c00f0f7d 0x15940f1859f0a06) (w 0x1f741a9401d8b56 0x1a4407d82170332 0xd2c3de898b0972 0x117c210828d02aa))) (q (q (w 0xb4c45281728087 0x3428289cf154a 0x28a41b588fd0742 0x3842d585650a96) (w 0xa8429c828a809b 0x10c3df804d003a 0x1dac2a582370f1a 0x1df439b845f0d96)) (q (w 0x1c3ca8ac90f6e 0x156063876a8087 0x40201ac44b0069 0x8f41fc8a8d0332) (w 0x19242ec87dd059a 0x40203bc69b0d22 0x19943ee883f148a 0x135c195863f0c82))))))) (q (q (q (q (q (q (w 0x117c22880770cf6 0x1f74447800080ef 0xcac31f86430cca 0x622f84510cf6) (w 0x84c10b82ff0bf9 0x19243ee82d10782 0x1074000869b0d22 0x148429382250fca)) (q (w 0x1cdc22f845100ee 0x1edc3be80350f7e 0x1c6c00387951592 0x602a82550086) (w 0x7ec10b819b00ad 0x22c44c584b90d26 0x2ab400f8419028e 0x1c3ca80010f1a))) (q (q (w 0x10e4be801e8003 0xa2c30880150741 0x152c00e804d032a 0x131433b87a6802b) (w 0xe3427f851b09ba 0x7618880070f2a 0x1c4485803f0101 0x5bc141829903d2)) (q (w 0x1ec4285800e809b 0x400387950f82 0x21ec2ed860a801f 0x2aec23c82b880af) (w 0xedc04a84a080e3 0x74c34c800d080e 0x1c424e82490706 0x15400c80570f4e)))) (q (q (q (w 0x1d7c10c80610b66 0x36000879d001e 0x183202bc43d0c19 0x2aec51e4015802a) (w 0x6042d983e908e6 0x1e741f4800c80e3 0xd72006c0190002 0x11ac15084c515b2)) (q (w 0x3c000879d0f62 0x1e342f3800c80ef 0x1dc26287a702d2 0x1efc38d80010f3a) (w 0x1c02a800f002a 0x1c405a400d8f62 0x1efc3d8800d0dca 0x1c38d800f002a))) (q (q (w 0x154000879d0032 0x21ec174818a801b 0x1a6407187b0802b 0x1c619485b31012) (w 0xfa43c680150b2d 0x1c455d8383094e 0x3c2d980610432 0x43ce800d02fa)) (q (w 0x11c0a140718032 0xfc042821d050a 0x13452981350266 0x10cc2b0869900e6) (w 0xca403886e50712 0x1c00c817d05b6 0x154006800f0b66 0x258a00cc0010f3a))))) (q (q (q (q (w 0x19040c984eb11ea 0x54164835d0f4e 0xe3420480610432 0x1c3ca843f0f1a) (w 0x152c2cf846b0542 0x110c55d82490a06 0x2ac402a800f0b66 0x43ce800d0032)) (q (w 0x1b9410e801c802b 0x2aec1be8249002a 0x10fc2218ab10f1a 0x3c2d980190812) (w 0x43ce8055001a 0x3614b83cc8003 0x1cc2007c19900b1 0x1f740d1401592be))) (q (q (w 0x7621684908033 0x1cc201fc1b30001 0x26cc398404781e2 0x15610982d0809b) (w 0x166003855f0001 0x426383691099 0x4263876700b2 0x17b400c802280c3)) (q (w 0x32428389b505ce 0xe8c2b8804708da 0x1643bc87ad08ba 0x163a00cc001098e) (w 0x3ac18e85c9019a 0x1034007801314da 0x643d980f9083a 0x1de42c6845d08da)))) (q (q (q (w 0x16400084c70f5a 0x23400a87b28027 0x131c03180130992 0x2009c00100b2) (w 0xe1c25740158992 0x4c1e680008033 0xe34024803e8027 0x164009801f0ab6)) (q (w 0x131c00a87a08027 0xcdc51540238002 0x121c16885c90c16 0x73c007831700a6) (w 0x90438c80350f66 0x1e1c011819b058e 0x131c3bc87ad0f6a 0x18412a80590002))) (q (q (w 0x8e2007c0630026 0x10fc39885db0bde 0xf9c3d082c70e32 0x131c3c3879b0992) (w 0x3c031800100b2 0x297417588ce801f 0x188c2f78469044e 0x1cc407882391472)) (q (w 0xe3400084c70f5a 0x3e00780590166 0x4e00084c70df5 0x4e00983350001) (w 0x1d9c11183691035 0x1bf4567819b001a 0x16bc006c4c7001e 0xc82009c0010026)))))) (q (q (q (q (q (w 0x20443a040358dda 0x131c3d087310c3e 0xfe00386d30002 0x3e00786150001) (w 0x4c01d85bb0019 0x1a4c026400d8002 0x1e84009c2e913ee 0x420c84c7002a)) (q (w 0x1c369800d003e 0x8c256803e800f 0x5140288486802b 0x1a1401e817d0c16) (w 0x26c05380bb020e 0x2b3c05282e90336 0x18ac263876704e6 0x3c1f68015001a))) (q (q (w 0x6003803b0002 0x722003c3830631 0xc438c400d888e 0x6841c9400f8f66) (w 0x11cc15a84ae802b 0xe24011c5b30cba 0x102018c3e90302 0x150c088403d8226)) (q (w 0xfe000863504ea 0x10600082931191 0x11e00085b504b9 0x942008c0110e61) (w 0x37414986030a76 0x1fd402040498002 0x132427d40418896 0x406e8040809b)))) (q (q (q (w 0x14612b89b48083 0x14e2d3868904bd 0x27d419582ed059d 0x20dc31f8691149e) (w 0x18ac01d862f08be 0x2a0a02cc2ab0206 0x18612f825b035a 0xf2038c97f0c71)) (q (w 0xf6000855101ae 0x1ce48b80c10db5 0x1b3203bc57d0e45 0xc82040c09b00c6) (w 0x33c0bd878b0d46 0x7c2af40858002 0x236000824a8113 0x942048c001049d))) (q (q (w 0x406e40958002 0x29600080ca813f 0x37a053c00101a5 0x411840ab8002) (w 0x2ce000822c815f 0xa4a05ac001048d 0x441540b78002 0x2ee00084948173)) (q (w 0x5da05fc0010ea9 0x42ae40c18002 0x3260008562818f 0x161a065c0010ae9) (w 0x40cf40d18002 0x36e00081dc81a7 0x3ca06ec0010c05 0x403640df8002))))) (q (q (q (q (w 0xe000800280db 0xb0a070c00109e9 0x431a40e78002 0x3ce000864a81d7) (w 0x1a7a07cc0010cc1 0x435240fb8002 0x3fe00086aa81fb 0x16a2080c0010d59)) (q (w 0x435741078002 0x44600086bc821f 0x9a2082c0010209 0x40ed41178002) (w 0x22e000808a823b 0xb7a037c00100dd 0x436041218002 0x4a60008252824b))) (q (q (w 0x1782095c0010d89 0x4062412d8002 0x35600080d4818b 0xeb2098c0010455) (w 0x429641338002 0x4fe000823a826b 0x9c20a1c00104dd 0x410341478002)) (q (w 0x54600082748297 0x35a067c001019d 0x429740d78002 0x55600086ee82a7) (w 0x9320acc0010965 0x40ad415d8002 0x57e000828e82b7 0xa420b0c0010919)))) (q (q (q (w 0x414a41638002 0x176000805c82cb 0x199a0b4c0010419 0x40d2416f8002) (w 0x5de000855282e7 0x362017c001005d 0x40c840d98002 0x62e00082ca8303)) (q (w 0x87a0c7c0010775 0x411941918002 0x600083a68333 0x1161f185b90089) (w 0x52a0cdc1510d61 0x23c08c414b8a7e 0x5260a48228811f 0x1832057c0af0641))) (q (q (w 0x18920cfc3450112 0x228c38d41a187f6 0x21c1c080188347 0x21e14e81ba8033) (w 0x14e20d2c63b0689 0x16c229858d0e22 0x3cc00683050a9a 0x10240d287b10e6e)) (q (w 0x1e74369870101e6 0x1194105400d8f1a 0x343b5873701de 0x39c190400d8f3a) (w 0x2ac190405b8256 0xc38040a5814a 0x1634006878d007a 0x363ce8795009a)))))))) (q (q (q (q (q (q (q (w 0x2ae1a2854f0c6d 0x1a5c413877b06ad 0x190432387fd0faa 0x2ac05b80790c7e) (w 0x1dac15687a70f62 0x2a3a03cc04d08ca 0x28542aa86930a3e 0xe8c03c871b0836)) (q (w 0x1e602687a705d2 0x2ae2ee89a31289 0x1e7400680790e6d 0x2ec49381a680f3) (w 0x5bc09680d3014e 0x1342a881430002 0x4ec04c8320814f 0x33c0bd83250266))) (q (q (w 0x5bc00081130286 0x29c1a240998aa2 0x1b9420c829e814f 0x41404c83450326) (w 0x50c3d380b302aa 0x1342a8870102de 0x44c2c680a68133 0xa8404c871b0796)) (q (w 0x16342a887010002 0x3403c879d0006 0x41a006c795009a 0x298a03cc09b01ca) (w 0x229c336409985aa 0x113c1ff40a785e2 0x27c2f140938126 0x416026839707ba)))) (q (q (q (w 0xd1437481890de1 0x1340a8812b8006 0x340a880088267 0x1bc448283448277) (w 0x4a40b381450006 0xbc01288d10276 0x4d4082833d0812 0xe5c2a1809f01ba)) (q (w 0x96026800d07ba 0x5d206ec1470265 0x30a082c0f3089e 0xf742a180b3005e) (w 0x24c06e81050256 0x341ee806d0b1a 0xc37e402f809a 0xfc061c4c70127))) (q (q (w 0x34012802f009a 0xbe0898106804b 0x13401fc0c30019 0x2aa061c00d02a2) (w 0x1e843c386e305d2 0xf940868085098e 0x106403b4085809a 0x16d41a28085079a)) (q (w 0x150c067802f01d6 0x30c01f800d0b1a 0x1c1a01fc04d004a 0x156c15684050afa) (w 0x314502863680ef 0x44c000802f0542 0xd142c6857d0e46 0xadc1f2854300ee))))) (q (q (q (q (w 0x1de07585b5068a 0xfc03b804d0125 0x9400684c70186 0xc7455386cc804b) (w 0x1e6a01fc4230822 0x1b4c00684c7004a 0x15c40c3852a801b 0xb8403c8732804b)) (q (w 0x11742c6838d0832 0xef427788c080ef 0x13422580410092 0x1262c4800c8083) (w 0x5041c580e50ee5 0x1f1a03cc3bd0192 0x1cdc072812f005a 0x1e43d881111276))) (q (q (w 0x69c019802b004e 0x5dc09880cb01a6 0x1243b580b30286 0x11741a287010172) (w 0x9e026800d003e 0x7c00e83090cc9 0x103c4c5401d949e 0x1862015c45d042e)) (q (w 0x72016c2b1054e 0x1ff42f8869710b6 0x18fc3218647019a 0x2740e0861906ce) (w 0xac016802b08ba 0x1edc3be845d0016 0x27c1f980408017 0xefc3df800b0e36)))) (q (q (q (w 0x1e34013800d023e 0x53a005c00d003e 0x344cb855b08ba 0x32c0d3400b8016) (w 0xd1402386fc803b 0x142013c00b098e 0xae006845d01ee 0xb608380cb0179)) (q (w 0x47c1df858d018e 0x1340a385450166 0xa842ac814e8083 0x2941d880e10a7a) (w 0x2cc2a28041024a 0xb4c22e85b50ece 0xac200804d098e 0x9e005800d004e))) (q (q (w 0x1e2015c0730019 0xf5c02e8a0101aa 0x1b43b380b30262 0x13426383eb01ae) (w 0x117401580bf0dfa 0x9c00584c7001a 0x1061a787668057 0x156c22e82030e31)) (q (w 0x27c01680f8808f 0x2cc2a28147008e 0x1634015811f0082 0x2c263800d077e) (w 0x1732013c04d004e 0x1732015c3bf0112 0x942a2814700ee 0x1da012c00d069e)))))) (q (q (q (q (q (w 0xc9c0c68767017e 0x340158025079a 0x2e013800b098e 0x2e005879d1596) (w 0x1343d084c70f4d 0x31430981ec801b 0x50c0b7802f0116 0x154400585b90b1a)) (q (w 0x9e0b68100804b 0x210c2dc826b063d 0x16e41f180b702fa 0xb604786188057) (w 0x42c0f6807f0f61 0xbe0ac85b907c6 0x190431681490059 0xb240cb819d0c7e))) (q (q (w 0x7b404581f706ba 0x1c6c10c802f08f6 0x11401587b70dca 0xab400585b902b2) (w 0x66c01287370ed6 0x18ac006800b068a 0x241420480f2804b 0x39400d81de8057)) (q (w 0x127c030808f06fa 0x186c332862d027a 0x108c31f845308e2 0xb340a784090822) (w 0x156c1f181d9120a 0x33c3db82ad001a 0x1e3442e871b02fa 0x1cdc00581590056)))) (q (q (q (w 0x94005862b02b2 0x68c06789ca8037 0x44c0a189970f1a 0xf8c2c6876b007a) (w 0x9400d81590016 0x5ac257401b8016 0x960b8844501be 0x6c015c6150e01)) (q (w 0x1b408a401b8da6 0x232016c04d072e 0x14d413c80e7034e 0x2dc0af80ff004a) (w 0x62017c04d04aa 0x200c014807d0436 0x166c1a480a50306 0x10f4179828701a6))) (q (q (w 0x107c450892912b6 0x1342dc826b072e 0x131c007401987b6 0x3e00584890e36) (w 0x3d408c82170591 0x1f543168647014e 0x17bc2f685f5102a 0x173400780ad0246)) (q (w 0xab401780ef0032 0x134005811f068a 0xa60d98736801f 0xb241aa821906f5) (w 0x104c2128315135a 0x17d446f865b0c8e 0x189403182e90be6 0x47c3db871b0e7a))))) (q (q (q (q (w 0x340078028805f 0x26c013400f8036 0x47417480630402 0x57c01280fb0f1a) (w 0x16e404b8445016e 0xacc0174025809a 0x12243be87370f1a 0x1d9a013c00d0016)) (q (w 0x9c26383e1024a 0x16e400680250032 0x3c005811f068a 0x17ba007c6d30036) (w 0xd7a00cc3850ce2 0x1c4328814f035a 0x1cdc07781d90546 0xab42ad801b001a))) (q (q (w 0x9e5348136804b 0x262012c025001d 0xaec18a852706aa 0x17cc40a862d0cb6) (w 0x172c0d785ef0bda 0x3bc03188e5024e 0x27841d7402985d2 0xa4398402f902a)) (q (w 0x131c00d800d0b9a 0x84415685808053 0x15bc0eb850d0a36 0x7f41a380b50a7a) (w 0x126c24c84af0792 0xbcc016845308f6 0x47c2c68029072e 0x95400785710036)))) (q (q (q (w 0xf842dd882d0a86 0x131c169800b02e2 0x237a012c04d004a 0xdd44d6402985d2) (w 0x2a9c32c831d007b 0xaf4002864301da 0x108c00b86e512b2 0x5e3be84090822)) (q (w 0x3b432c803d005d 0x256415e86410c86 0xf41fa402f85d2 0x190c0ff87fd0cb2) (w 0xde44ac814d0c7e 0xf6159800d0432 0xf405884710029 0x2c24482bd000a))) (q (q (w 0x26b2002c2b30036 0x1ff432c859506b2 0x18644fe863f0c86 0x18c07684b7007e) (w 0xf6159855b03b2 0x17b423383590211 0x3417481270b96 0x2a2c10984f8807f)) (q (w 0x3401f84b7007a 0x172a01ec2b300c6 0xf42388467002a 0x108c00281a10162) (w 0x1df400584890822 0x764174801b00c6 0xacc2f4800d0ab6 0x3c00581210f1a))))))) (q (q (q (q (q (w 0x1ec200ac7370152 0xf6c1db80a50ace 0x1024213878d072e 0xa201ec00b0646) (w 0x47c3c6873d084e 0xf438d40298e36 0x3c3b58737002a 0xb7436f4015804a)) (q (w 0x136c00284af08a6 0x1024208842302d6 0xacc31581710152 0x34391855b03b2) (w 0x4940908761001e 0x2c00a83e10b76 0x1c8c15985e9004a 0x16ec0128125001e))) (q (q (w 0x16005801507c2 0x109c229802d0ec1 0x143868323029e 0x16ec09287230566) (w 0x2c00a854307c2 0x3c2ad801b023e 0x1daa002c6d3004a 0x58c15989590042)) (q (w 0xbd41f487370dca 0x2c2dc80570c1a 0x257c002400d877e 0x1c0400683450e6e) (w 0x17b411c400d800a 0x3e39b80f109ee 0x56026801d0121 0x36006800f0009)))) (q (q (q (w 0x143b384c70021 0x1cc2007c00d098e 0xd8c263861512a2 0x171c1e6801f071a) (w 0x342a2800b028e 0x16a002c005001e 0x131c0708265010e 0x2e2a281470166)) (q (w 0x1436980830f81 0x12bc08785fe801b 0x16ac2ef81730b3a 0x3e2a4818b0302) (w 0x46155862f10dd 0x13840e6401b8e6e 0x862d580fc803b 0x27c00a811b0259))) (q (q (w 0x960a380b30a7e 0x5201ec00509a5 0x4e40338065015e 0xfe1f58168802b) (w 0xe5c05140418f62 0x10402c86d30dee 0xfc3db876b0e6e 0x1340108345013e)) (q (w 0x14840e240218056 0x23bc32f8405138a 0x1bdc1cb818f068a 0x151c00886d3001a) (w 0x1cdc38d82ab0f62 0x35c01f879d0ed6 0x3601e802b0042 0x1c6a010c5ab01b5))))) (q (q (q (w 0x1ec421082c10182 0xd14369845f0f7a 0x843ce816501ca 0xfc0f5812d0e6e) (w 0x35c098814302ee 0x34015854b0166 0x6c3b5400d807a 0x1cc200dc04d0006)) (q (w 0x1d9c02680030022 0x3401d801b098e 0x27d402a839a8023 0x23ac323869b14d2) (w 0x29342f985f50bee 0x1e9c3be87370f7e 0x13400180630f6e 0xa8404080d08037))) (q (q (w 0x6c0a380250016 0xc1df80b3023e 0x1bc08b400b809a 0x6c005803a8037) (w 0x173401e800d0022 0x240a984ca8017 0x12bc48e82d90066 0x10ec21780a5006a)) (w 0xe5c1e180370096 0x1342d986d30dee 0x13 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1108003718585311385),(1,125350835830809),(2,127),(3,15101280465),(4,9408852904618232561688),(5,1835092),(7,140204712935639),(9,69517846768776499786604629),(10,977365241712222345),(11,23386791795990083978903981108431046646340274872345),(12,309512818251448972739734609928),(14,4612140916078304141334),(15,8322211925),(17,9408852906269581377696),(19,6003855716497035109319800986337284),(20,74961222938224529806401544),(21,1245208),(22,74357129233564152593039512),(23,2535563674273558832630689511448593),(24,1148541614333042833),(27,1148541614803321047),(28,1135033564162433117),(30,254),(33,1116946039740997687),(38,229),(41,68627683438511852894578252223651176470),(47,1148554809278431447),(52,436900846270709768),(53,10201727113),(58,1013422626637553797),(68,136903559970901),(71,8052884167513039563336315427872772),(74,103366039732372),(80,14942245541958624911366),(82,14295408774),(84,107),(89,1499315),(93,103366442541220),(101,101167016550548),(103,10537345173),(107,14295441557),(108,138000320405637),(113,140203236532443),(116,247718872306884616),(117,140754200223897),(139,140204713115831),(140,93695662009130803884376068),(144,123709488275613),(159,123709756711065),(161,12416639129),(165,140204444491929),(171,1153061709118496958),(173,6383294111765681569937),(174,138001058742420),(176,1148554809278374071),(177,8302025743848871223449),(194,9445746394416463192209),(197,1148557009711120599),(200,1148541614467506329),(202,140200551833772),(204,140204712927389),(207,117661972267093),(219,9408879933364500881543),(225,1121520017173307552),(234,68726255484973),(242,12819341489),(243,16711598134),(249,138554371768461),(263,140204712927447),(266,122113314174698170049880081),(282,9408668240540568223894),(284,153937466613785),(289,30528956037008634526957604),(292,1153061707239055532),(300,1878056576125411364),(307,195719848542213),(310,56829324605287432133439569433671221335),(319,77077544414123640489361580),(320,1531279404482338836),(322,12483698833),(324,1148541614467506348),(333,1148541614467678398),(340,21475287087),(361,15436906723),(364,77380661335269082463379663),(370,9150589411110294855688),(377,1153045214095122592),(380,423386197419876377),(381,125358554259588),(392,633902378285736145541423038637),(393,5192928279894472848735160969584790),(397,9445804946159421489325),(407,77380661330763833635692734),(418,2064508),(429,1585447395251576900),(430,4161044497),(455,1531277205727518788),(461,7139717697535322519705594347487263),(463,122416726221243987983351839),(474,631424381922875753087339045009),(512,16913473660),(565,140202833731774),(597,124825501864207505133060100),(599,14631420108),(679,1135034113918247005),(697,1531292599561445461),(700,1878069770868973653),(722,1153061708313116862),(741,360325355262885896),(742,1736788),(745,563005485268770893),(754,1878056575655616589),(755,1117016417478811854),(762,3514649),(766,262470492037476332793191841836),(768,3383583),(774,139104865665236),(775,216193674512613384),(789,67),(790,3383607),(793,8301827553025110147208),(798,8117504253867792375965),(806,77379554490088964775714969),(812,3449161),(813,3481929),(818,14610298737421724516418),(823,4612068861781056102408),(824,1878069770264944708),(825,54500497985455042210354899036651331605),(838,2621457),(843,3514721),(860,1116993323170717828),(861,1396163716932059167),(873,1753174),(931,21476401329),(932,1148541614467260561),(1002,3416421),(1006,3383639),(1009,3416445),(1034,3416405),(1040,4612235513113439019090),(1054,105015844151461),(1082,175925551824927),(1103,9408852909568585629841),(1109,1153061709118496990),(1135,3394583752915957219336),(1141,3481897),(1165,4612172462718655832146),(1180,180325745983495),(1196,21475344401),(1274,21475319839),(1318,1261055726500126728),(1332,162734499274760),(1344,1819630178432172090),(1368,1117016417478754461),(1371,1153061709118636254),(1373,1148554259522642124),(1375,9150148063845512028228),(1383,2039908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (w 0x363c6814b0de9 0x18fc0cb819d0955 0x40c15582c906ba 0x1dac37287370432) (w 0x52c01887b70f4e 0x34004802b009a 0x8a004c00b007a 0x1c0b182490932)) (q (w 0x4fc1f481430196 0x1c042d980b301ae 0x2401e800d02c2 0xa8402940098016) (w 0x151c45585a50a62 0x1524016400d89fa 0x47c36983db08fa 0x114c316800c8023))) (q (q (w 0x1cdc09382f90bda 0x3607b80630f62 0x1aec2928267004d 0x17cc3ea862d11d6) (w 0x3a452685ef0bda 0x3426387310f42 0x13405485b300c6 0x8631680528037)) (q (w 0x4400d81e70ed5 0xf400485cd0c56 0x84418d40118016 0x87416c83108037) (w 0xdc17981830bce 0x16cc090828907b6 0x5843d8402382c2 0x183c00d827e804b)))) (q (q (q (w 0x14cc13681ab036a 0x55c25784530a62 0x2cc2d9846b0b4a 0x25200dc0e309fa) (w 0x7bc0f881b7014a 0x84418d851b095e 0x16cc45585310592 0x38c00384fd0166)) (q (w 0x98402780a4804f 0x1ac05d80950356 0xa1441e81e50c1e 0xc6c17e807b0422) (w 0x114c55d82e502f2 0xa8415f8195004e 0x18043ee86470036 0x3c452685ed0bea))) (q (q (w 0x1e5401284fd0e6e 0x18c08f81610046 0x2c01e85b30012 0x262e680110166) (w 0x2e02680030f39 0x1f02008c3a30011 0x23c332401b800a 0x17f42bc86928047)) (q (w 0x7544fa82a90736 0x1a2012c0090832 0x118c1b98243037e 0x174c1748875004a) (w 0xd6c01140258012 0x196434b838f033a 0x191c316881504b2 0x9431f86410c86))))) (q (q (q (q (w 0x1efc2a781d50ba6 0xaac3d884fd0316 0x1e9c174877d0f6e 0x44004801b0a92) (w 0x1e543b58737009a 0x1e743b580430f3a 0x27d454040238012 0x19c43208693073e)) (q (w 0x1edc08b87bf0832 0x1e743d382e90efa 0x1c0400082a10e6e 0x242a587950016) (w 0x600d8023009a 0xba40008abf003d 0x134004879d0f4e 0x61455d84a48003))) (q (q (w 0x1c252400b82fe 0x7e1f1817d0c9a 0x1edc15580170031 0x2403187a705d2) (w 0x7c3808737009a 0x16cc23e8199068a 0x6600d876b0002 0x2ada00fc20f0f7d)) (q (w 0x19043f185770ab2 0x1c0403180288047 0x8c34686e50e92 0x1e9c00c871b084e) (w 0x400f85b308fa 0x13400480110036 0x1edc00b802e8033 0x8e02680090f4e)))) (q (q (q (w 0x36417d84430c79 0x152414d85a30706 0x13400885b308fa 0x2ac427e8312804b) (w 0x5fc44f83b502b6 0x8c46f86e50136 0x1cdc01282a1002e 0xa2438080630052)) (q (w 0x16cc00f80190322 0x11f43d382e90f6e 0x44004801b0002 0x12a41334017809a) (w 0x18b401087d50232 0x18ca00cc63f0c82 0x2c28d81f3002a 0x256416786e50422))) (q (q (w 0x1e9c3db801d0032 0x33c2d9860d033e 0x38c00384fd0a8e 0x1e5415581030f62) (w 0x24008804d0ed6 0x1cdc000801b002e 0x540068700802b 0x5c3ca80010b66)) (q (w 0x2ada006c01b0ed6 0x50c12481d102ba 0x18f411a4015819e 0x1d422182fb0d72) (w 0x50c00a8abb0706 0x13400885b30166 0x1b940508214802b 0xa04534893913ea)))))) (q (q (q (q (w 0x23ac32d86470016 0x17cc2fa8371102a 0x3c411c85cb0bde 0x5438083f100c6) (w 0x1df43db85b30e6e 0x243ca87a705d2 0x4006804d0022 0x1682005c0170036)) (q (w 0x16cc003851b0e8e 0x19042a380e309fa 0x19c42ac84dd0f62 0x1c6c21388211236) (w 0x1e540cf838d0016 0x6c3d382e9002e 0x13400880090002 0xa042b986728003))) (q (q (w 0x17cc2f288150cb6 0x1e6a003c5cb0bde 0x3ac26386fd0006 0x402683bf0b5e) (w 0xbc3984003807a 0x19bc38c817f0dc6 0x2a437e82e900c6 0x52c5678009098e)) (q (w 0xa8402f81c30812 0x16c423e84c7065e 0xb4c007840107c2 0x401e8003098e) (w 0xe40094003809a 0x131c3cd86d30f42 0x400180890ae2 0x2e02680110012)))) (q (w 0x8e2006c0030da5 0x18c39880f1000e 0x1ed40a586fd05d2 0x343bc80a90f42) (w 0x40018089098e 0x1402680090016 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h20 h28 h30 h32 h36 h44 h51 h52 h56 h58 h59 h64 h79 h116 h120 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1144 21),(R u101 Z2311 101),Z3460⟩,⟨(R (R Z352 u69 69) u79 79),(R u85 Z1478 85),Z2420,Z3722⟩,⟨Z530,(R u36 Z1774 36),(R u120 Z2839 120),(R Z3937 u60 60)⟩,⟨Z821,(R u120 Z2047 120),Z3204,Z4099⟩⟩,⟨⟨Z61,Z1235,Z2345,Z3563⟩,⟨Z463,Z1553,Z2484,Z3780⟩,⟨(R (R Z586 u16 16) u28 28),(R u101 Z1890 101),(R u57 Z2925 57),(R Z3962 u79 79)⟩,⟨Z927,Z2112,Z3259,(R Z4141 u51 51)⟩⟩,⟨⟨(R u65 Z116 65),(R (R Z1312 u28 28) u58 58),Z2369,Z3615⟩,⟨Z484,Z1597,(R u116 Z2626 116),Z3868⟩,⟨Z615,(R u101 Z1934 101),(R u121 Z3027 121),Z3992⟩,⟨(R (R (R u20 Z1011 20) u28 28) u52 52),(R (R Z2191 u44 44) u59 59),Z3319,(R Z4166 u60 60)⟩⟩,⟨⟨(R u36 (R u20 Z160 20) 36),Z1373,Z2390,Z3661⟩,⟨Z506,(R u101 (R u65 Z1704 65) 101),Z2771,Z3907⟩,⟨(R (R Z694 u16 16) u30 30),(R u37 Z1974 37),(R u57 Z3117 57),Z4054⟩,⟨(R u21 Z1077 21),Z2255,Z3412,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1167 85),Z2329,Z3505⟩,⟨Z403,Z1532,Z2435,Z3742⟩,⟨Z538,Z1810,Z2849,Z3942⟩,⟨(R u21 (R u1 Z849 1) 21),(R u120 Z2057 120),(R Z3209 u122 122),Z4118⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1248 57),Z2349,Z3569⟩,⟨Z470,(R u32 Z1558 32),Z2488,Z3813⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u101 Z1898 101),(R u121 Z2935 121),(R Z3970 u79 79)⟩,⟨(R Z933 u84 84),(R (R Z2140 u44 44) u58 58),Z3291,Z4146⟩⟩,⟨⟨(R u65 Z128 65),Z1326,Z2373,Z3619⟩,⟨Z492,(R u32 (R (R (R Z1627 u16 16) u28 28) u30 30) 32),(R u120 (R u116 Z2684 116) 120),Z3876⟩,⟨Z621,(R u101 Z1938 101),(R u121 Z3037 121),Z4002⟩,⟨(R u21 Z1044 21),Z2197,Z3325,(R u21 Z1044 21)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z1391,Z2395,Z3668⟩,⟨Z515,(R u36 Z1726 36),(R u120 Z2791 120),Z3918⟩,⟨Z718,(R u101 Z1996 101),(R u121 Z3138 121),Z4059⟩,⟨(R u85 Z1104 85),Z2262,Z3427,(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1182,Z2335,Z3514⟩,⟨Z429,Z1544,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3758⟩,⟨Z547,(R u36 Z1825 36),(R u120 (R u116 Z2890 116) 120),Z3948⟩,⟨(R u85 (R u65 Z875 65) 85),(R u57 Z2074 57),(R (R Z3233 u59 59) u64 64),Z4123⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1271 121),Z2358,Z3575⟩,⟨Z474,(R u32 Z1562 32),(R (R Z2563 u52 52) u58 58),Z3821⟩,⟨Z603,(R u37 Z1907 37),(R u121 Z2939 121),(R (R Z3974 u51 51) u79 79)⟩,⟨(R Z962 u51 51),Z2147,Z3296,(R (R Z4151 u51 51) u60 60)⟩⟩,⟨⟨Z141,(R Z1339 u122 122),Z2380,Z3649⟩,⟨Z498,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R u37 (R u21 Z2719 21) 37),Z3880⟩,⟨(R Z642 u5 5),Z1957,(R u121 Z3041 121),(R Z4011 u60 60)⟩,⟨(R u85 Z1060 85),Z2218,Z3331,(R u85 Z1060 85)⟩⟩,⟨⟨Z287,Z1424,Z2402,Z3708⟩,⟨Z519,Z1732,(R u120 Z2795 120),Z3924⟩,⟨Z740,Z2011,Z3158,Z4081⟩,⟨(R u85 Z1111 85),(R Z2273 u100 100),Z3434,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 (R u20 Z1199 20) 32),Z2341,Z3521⟩,⟨Z455,(R Z1548 u96 96),Z2465,Z3763⟩,⟨(R Z559 u79 79),(R (R (R u36 Z1844 36) u44 44) u52 52),(R u120 (R u116 Z2898 116) 120),(R Z3954 u51 51)⟩,⟨(R u20 Z897 20),(R u121 Z2096 121),Z3247,Z4133⟩⟩,⟨⟨(R u1 Z102 1),Z1282,Z2365,Z3591⟩,⟨Z478,Z1569,(R u116 Z2583 116),Z3830⟩,⟨Z611,(R u37 Z1911 37),(R u121 Z2943 121),(R Z3979 u79 79)⟩,⟨(R Z983 u84 84),(R Z2167 u122 122),(R u120 Z3304 120),(R Z4157 u60 60)⟩⟩,⟨⟨(R u20 Z155 20),(R (R Z1363 u28 28) u59 59),Z2386,Z3654⟩,⟨Z502,(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2745 85) 101),Z3885⟩,⟨(R (R Z665 u69 69) u79 79),(R u37 Z1961 37),Z3105,Z4042⟩,⟨(R u85 Z1068 85),Z2222,Z3339,(R u85 Z1068 85)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z1445 u84 84) u96 96),Z2411,Z3715⟩,⟨Z524,(R Z1761 u100 100),Z2826,Z3931⟩,⟨(R Z749 u16 16),(R u36 Z2029 36),(R (R Z3183 u30 30) u58 58),(R Z4089 u51 51)⟩,⟨(R u21 Z1130 21),(R u37 Z2291 37),Z3447,(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1156 85),(R u101 Z2313 101),Z3463⟩,⟨Z400,(R u85 Z1481 85),Z2425,Z3724⟩,⟨Z531,(R Z1791 u51 51),(R u120 Z2840 120),Z3938⟩,⟨(R (R Z824 u79 79) u96 96),(R u120 Z2051 120),(R Z3205 u122 122),Z4115⟩⟩,⟨⟨(R u65 Z62 65),(R u57 Z1239 57),Z2346,Z3564⟩,⟨Z465,(R u32 Z1554 32),Z2485,Z3782⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u101 Z1891 101),(R u57 Z2926 57),(R Z3965 u79 79)⟩,⟨Z929,Z2117,Z3260,Z4142⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1313 u30 30) u58 58),Z2370,Z3616⟩,⟨Z486,(R (R Z1600 u79 79) u96 96),Z2646,Z3873⟩,⟨Z616,(R u101 Z1935 101),(R u121 Z3028 121),Z3996⟩,⟨(R (R (R u20 Z1013 20) u28 28) u52 52),(R (R Z2193 u44 44) u59 59),Z3321,Z4167⟩⟩,⟨⟨(R u36 (R u20 Z161 20) 36),Z1388,Z2391,Z3663⟩,⟨Z507,Z1712,(R Z2776 u56 56),(R Z3911 u51 51)⟩,⟨Z698,(R u101 Z1985 101),(R u57 Z3118 57),Z4056⟩,⟨(R u21 Z1080 21),Z2256,Z3417,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u85 Z1168 85),Z2330,Z3509⟩,⟨Z404,Z1533,Z2437,Z3746⟩,⟨Z541,Z1811,Z2850,Z3944⟩,⟨(R u85 (R u65 Z862 65) 85),Z2064,(R Z3210 u122 122),Z4119⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1251 57),Z2351,Z3570⟩,⟨Z471,(R u32 Z1559 32),Z2537,Z3816⟩,⟨Z595,(R u101 (R Z1904 u69 69) 101),(R u121 Z2936 121),(R Z3971 u79 79)⟩,⟨Z936,(R (R Z2141 u44 44) u58 58),(R u120 Z3292 120),Z4147⟩⟩,⟨⟨(R u65 Z129 65),(R Z1336 u122 122),Z2374,Z3620⟩,⟨Z495,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R u116 (R (R Z2697 u84 84) u100 100) 116),Z3877⟩,⟨Z622,(R u101 Z1939 101),(R u121 Z3038 121),(R Z4003 u51 51)⟩,⟨(R u21 Z1046 21),Z2200,Z3326,(R u21 Z1046 21)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z1392,Z2398,Z3670⟩,⟨Z516,(R u36 Z1727 36),(R u120 Z2792 120),(R Z3919 u79 79)⟩,⟨Z719,(R u101 Z1998 101),(R u121 Z3143 121),(R Z4062 u60 60)⟩,⟨(R u85 Z1107 85),Z2265,Z3428,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 (R u20 Z1187 20) 32),Z2336,Z3515⟩,⟨(R u65 Z434 65),Z1545,(R (R Z2459 u16 16) u64 64),Z3759⟩,⟨Z548,(R (R (R u36 Z1839 36) u44 44) u52 52),(R u120 (R u116 Z2892 116) 120),Z3950⟩,⟨Z883,(R u57 Z2076 57),(R (R Z3234 u59 59) u64 64),(R Z4126 u51 51)⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1274 121),Z2359,Z3578⟩,⟨Z475,(R u32 Z1563 32),(R (R Z2565 u52 52) u58 58),Z3823⟩,⟨Z606,(R u37 Z1908 37),(R u121 Z2940 121),(R Z3975 u79 79)⟩,⟨Z979,Z2161,(R u120 Z3298 120),(R Z4152 u51 51)⟩⟩,⟨⟨(R u20 Z149 20),(R Z1340 u122 122),Z2382,Z3651⟩,⟨Z499,(R u37 (R u1 Z1666 1) 37),(R u37 (R u21 Z2720 21) 37),Z3881⟩,⟨(R Z643 u5 5),Z1958,(R u116 Z3087 116),(R Z4012 u60 60)⟩,⟨(R u85 Z1062 85),Z2219,Z3333,(R u85 Z1062 85)⟩⟩,⟨⟨Z288,Z1430,Z2404,Z3710⟩,⟨Z520,Z1755,Z2797,Z3927⟩,⟨Z743,(R u36 Z2016 36),(R (R Z3179 u58 58) u64 64),Z4086⟩,⟨(R u85 Z1112 85),(R Z2274 u100 100),Z3436,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨Z35,(R u120 Z1218 120),Z2342,Z3522⟩,⟨Z459,(R Z1549 u96 96),Z2470,Z3764⟩,⟨(R Z560 u79 79),(R u37 Z1873 37),(R u120 Z2909 120),(R Z3958 u60 60)⟩,⟨(R u20 Z898 20),(R u121 Z2100 121),Z3253,(R Z4134 u51 51)⟩⟩,⟨⟨(R u1 Z103 1),Z1288,Z2366,Z3610⟩,⟨Z479,Z1572,Z2586,Z3854⟩,⟨Z612,(R u37 Z1913 37),(R u121 Z2944 121),(R Z3980 u79 79)⟩,⟨(R Z985 u84 84),(R Z2168 u122 122),(R u120 Z3307 120),Z4158⟩⟩,⟨⟨(R u36 Z156 36),(R (R Z1364 u28 28) u59 59),Z2387,Z3656⟩,⟨Z503,(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2746 85) 101),Z3886⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 Z1969 37),(R u57 Z3106 57),(R Z4043 u51 51)⟩,⟨(R u85 Z1069 85),Z2250,Z3341,(R u85 Z1069 85)⟩⟩,⟨⟨Z300,(R (R Z1446 u84 84) u96 96),Z2413,Z3716⟩,⟨Z525,(R Z1762 u100 100),(R (R Z2829 u51 51) u56 56),Z3932⟩,⟨Z814,(R Z2035 u56 56),(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4090 u51 51)⟩,⟨(R u21 Z1131 21),Z2299,Z3449,(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1157 85),(R u101 Z2316 101),Z3500⟩,⟨Z401,(R u85 Z1482 85),(R Z2430 u79 79),Z3733⟩,⟨Z532,Z1808,(R u120 Z2841 120),Z3939⟩,⟨(R u21 (R u1 Z836 1) 21),Z2052,(R Z3206 u122 122),Z4116⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1242 57),Z2347,Z3566⟩,⟨Z466,(R u32 Z1556 32),Z2486,Z3783⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1894 101),(R u57 Z2927 57),(R Z3967 u79 79)⟩,⟨(R Z930 u84 84),Z2135,Z3261,Z4143⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2371,Z3617⟩,⟨Z488,(R Z1601 u96 96),(R u120 (R u116 Z2674 116) 120),Z3874⟩,⟨Z617,(R u101 Z1936 101),(R u121 Z3029 121),Z4000⟩,⟨(R (R (R u20 Z1014 20) u28 28) u52 52),(R (R Z2194 u44 44) u59 59),Z3322,(R (R (R u20 Z1014 20) u28 28) u52 52)⟩⟩,⟨⟨Z172,Z1389,Z2392,Z3665⟩,⟨Z512,(R u36 Z1723 36),(R Z2777 u56 56),(R Z3915 u60 60)⟩,⟨Z709,(R u101 Z1986 101),(R u121 Z3132 121),Z4057⟩,⟨(R u21 Z1083 21),Z2259,Z3418,(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u85 Z1169 85),Z2332,Z3510⟩,⟨Z405,Z1536,(R (R Z2456 u44 44) u64 64),Z3752⟩,⟨Z542,(R Z1813 u100 100),Z2858,Z3945⟩,⟨(R u85 (R u65 Z868 65) 85),(R u57 Z2067 57),Z3211,(R Z4121 u60 60)⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1265 121),Z2354,Z3572⟩,⟨Z472,(R u32 Z1560 32),Z2541,Z3817⟩,⟨Z597,Z1905,(R u121 Z2937 121),(R Z3972 u79 79)⟩,⟨(R u20 Z941 20),(R Z2142 u58 58),Z3293,(R Z4148 u51 51)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1337 u122 122),Z2375,Z3644⟩,⟨Z496,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),(R u37 (R u21 Z2710 21) 37),Z3878⟩,⟨(R Z639 u5 5),(R u101 Z1940 101),(R u121 Z3039 121),(R Z4004 u51 51)⟩,⟨(R u21 Z1057 21),Z2203,Z3327,(R u21 Z1057 21)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z1393,Z2400,Z3689⟩,⟨Z517,(R u36 Z1728 36),(R u120 Z2793 120),Z3921⟩,⟨Z722,(R u101 Z1999 101),(R u121 Z3144 121),Z4063⟩,⟨(R u85 Z1108 85),Z2268,Z3432,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1190 32),Z2339,Z3517⟩,⟨(R u65 Z437 65),Z1546,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3760⟩,⟨Z554,(R (R (R u36 Z1842 36) u44 44) u52 52),(R u120 (R u116 Z2896 116) 120),Z3952⟩,⟨(R u20 Z894 20),(R u57 Z2080 57),(R (R Z3236 u59 59) u64 64),(R Z4130 u60 60)⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1277 121),Z2361,Z3579⟩,⟨Z476,Z1565,(R (R Z2567 u52 52) u58 58),Z3824⟩,⟨Z607,(R u37 Z1909 37),(R u121 Z2941 121),(R Z3976 u79 79)⟩,⟨Z980,(R Z2164 u122 122),(R u120 Z3301 120),(R Z4153 u51 51)⟩⟩,⟨⟨(R u36 Z150 36),Z1341,Z2383,Z3652⟩,⟨Z500,(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2736 85) 101),Z3882⟩,⟨(R Z644 u5 5),(R u37 Z1959 37),(R u116 Z3096 116),Z4034⟩,⟨(R u85 Z1065 85),Z2220,Z3334,(R u85 Z1065 85)⟩⟩,⟨⟨Z291,Z1436,Z2408,Z3712⟩,⟨Z521,Z1758,Z2804,Z3929⟩,⟨(R Z747 u16 16),(R u36 Z2018 36),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4087⟩,⟨Z1128,Z2276,Z3437,Z1128⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u120 Z1224 120),Z2343,Z3524⟩,⟨Z460,(R Z1550 u96 96),Z2482,Z3776⟩,⟨(R Z564 u79 79),(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57),Z3959⟩,⟨(R u20 Z899 20),(R u121 Z2102 121),Z3257,(R Z4138 u60 60)⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2367,Z3613⟩,⟨Z480,Z1579,(R Z2592 u122 122),Z3861⟩,⟨Z613,(R u101 Z1932 101),(R (R u121 Z2945 121) u122 122),Z3984⟩,⟨(R u20 Z990 20),(R Z2169 u122 122),Z3317,Z4160⟩⟩,⟨⟨(R u36 (R u20 Z157 20) 36),(R (R Z1365 u28 28) u59 59),Z2388,Z3658⟩,⟨Z504,(R u101 (R u65 Z1698 65) 101),Z2753,(R Z3897 u79 79)⟩,⟨Z671,(R u37 Z1970 37),(R u57 Z3111 57),(R Z4047 u60 60)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2252,Z3380,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z332,(R Z1470 u30 30),Z2414,Z3718⟩,⟨Z528,Z1765,(R u120 Z2837 120),(R Z3933 u51 51)⟩,⟨Z816,(R u120 Z2045 120),Z3193,(R Z4097 u60 60)⟩,⟨(R u21 Z1140 21),(R u101 Z2304 101),Z3456,(R u21 Z1140 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1166 85),Z2325,Z3501⟩,⟨Z402,(R u85 Z1484 85),(R Z2432 u79 79),Z3735⟩,⟨Z533,Z1809,(R u120 Z2842 120),(R Z3940 u79 79)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u120 Z2053 120),(R Z3207 u122 122),(R Z4117 u51 51)⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1245 57),Z2348,Z3568⟩,⟨Z469,(R u32 Z1557 32),Z2487,Z3810⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u101 Z1895 101),(R u57 Z2928 57),(R Z3968 u79 79)⟩,⟨(R Z932 u84 84),(R (R Z2138 u44 44) u58 58),Z3262,(R Z4145 u60 60)⟩⟩,⟨⟨(R u65 Z126 65),Z1317,Z2372,Z3618⟩,⟨Z489,(R (R Z1603 u79 79) u96 96),(R u120 (R u116 Z2678 116) 120),Z3875⟩,⟨Z618,(R u101 Z1937 101),(R u121 Z3036 121),Z4001⟩,⟨(R (R (R u20 Z1015 20) u28 28) u52 52),(R (R Z2195 u44 44) u59 59),Z3323,(R (R (R u20 Z1015 20) u28 28) u52 52)⟩⟩,⟨⟨Z178,Z1390,Z2394,Z3666⟩,⟨Z513,(R u36 Z1724 36),(R u120 Z2790 120),Z3917⟩,⟨Z713,(R u101 Z1995 101),(R u121 Z3137 121),(R Z4058 u51 51)⟩,⟨(R u85 Z1103 85),Z2261,Z3424,(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1170 85),Z2333,Z3512⟩,⟨(R u1 Z408 1),Z1543,(R (R Z2457 u16 16) u44 44),Z3756⟩,⟨Z546,(R Z1814 u100 100),(R u120 (R u116 Z2886 116) 120),Z3947⟩,⟨(R u85 (R u65 Z873 65) 85),(R u57 Z2070 57),(R (R Z3232 u59 59) u64 64),Z4122⟩⟩,⟨⟨(R u65 Z69 65),(R u121 Z1268 121),Z2356,Z3574⟩,⟨Z473,(R u32 Z1561 32),(R (R Z2562 u52 52) u58 58),Z3820⟩,⟨Z598,(R u37 Z1906 37),(R u121 Z2938 121),(R Z3973 u79 79)⟩,⟨(R u20 Z944 20),(R (R Z2143 u44 44) u58 58),(R u120 Z3295 120),(R Z4149 u51 51)⟩⟩,⟨⟨Z139,(R Z1338 u122 122),Z2379,Z3645⟩,⟨Z497,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u37 (R u21 Z2716 21) 37),Z3879⟩,⟨(R Z640 u5 5),(R u101 Z1941 101),(R u121 Z3040 121),Z4008⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2217,Z3328,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R Z271 u5 5),Z1423,Z2401,Z3707⟩,⟨Z518,Z1729,(R u120 Z2794 120),Z3923⟩,⟨Z723,Z2009,Z3155,Z4064⟩,⟨(R u85 Z1109 85),(R Z2271 u100 100),Z3433,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 (R u20 Z1193 20) 32),Z2340,Z3519⟩,⟨(R u65 Z443 65),(R Z1547 u96 96),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3762⟩,⟨Z558,(R (R (R u36 Z1843 36) u44 44) u52 52),(R u120 (R u116 Z2897 116) 120),Z3953⟩,⟨(R u20 Z896 20),(R u121 Z2093 121),(R Z3237 u59 59),Z4132⟩⟩,⟨⟨(R u1 Z99 1),(R u121 Z1280 121),Z2362,Z3589⟩,⟨Z477,Z1566,(R u116 Z2579 116),Z3825⟩,⟨Z610,(R u37 Z1910 37),(R u121 Z2942 121),(R (R Z3978 u60 60) u79 79)⟩,⟨Z982,(R Z2166 u122 122),Z3302,(R Z4156 u60 60)⟩⟩,⟨⟨(R u36 (R u20 Z151 20) 36),Z1358,Z2385,Z3653⟩,⟨Z501,(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2742 85) 101),Z3883⟩,⟨Z650,(R u37 Z1960 37),(R Z3101 u122 122),Z4041⟩,⟨(R u85 Z1066 85),Z2221,Z3337,(R u85 Z1066 85)⟩⟩,⟨⟨Z293,(R (R Z1441 u84 84) u96 96),Z2409,Z3713⟩,⟨Z522,(R Z1760 u100 100),Z2806,Z3930⟩,⟨(R Z748 u16 16),(R u36 Z2022 36),(R (R (R Z3181 u30 30) u58 58) u64 64),Z4088⟩,⟨Z1129,(R u37 Z2278 37),Z3439,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1229 u84 84) u96 96),Z2344,Z3525⟩,⟨Z462,(R Z1552 u96 96),Z2483,Z3778⟩,⟨Z565,(R u101 Z1889 101),(R u57 Z2924 57),Z3960⟩,⟨Z926,(R u121 Z2106 121),Z3258,Z4140⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2368,Z3614⟩,⟨Z481,Z1592,(R u116 Z2624 116),Z3866⟩,⟨Z614,(R u101 Z1933 101),(R u121 Z3026 121),Z3986⟩,⟨(R u20 Z1001 20),Z2170,Z3318,(R Z4165 u60 60)⟩⟩,⟨⟨(R u20 Z158 20),(R (R Z1366 u28 28) u59 59),Z2389,Z3660⟩,⟨Z505,(R u101 (R u65 Z1703 65) 101),Z2770,Z3902⟩,⟨Z678,(R u37 Z1972 37),(R u57 Z3112 57),Z4052⟩,⟨Z1076,Z2253,Z3401,Z1076⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R u85 Z1475 85),Z2416,Z3719⟩,⟨Z529,(R u36 Z1770 36),(R u120 Z2838 120),Z3935⟩,⟨Z818,Z2046,Z3200,(R Z4098 u60 60)⟩,⟨(R u21 Z1142 21),(R u101 Z2310 101),Z3458,(R u21 Z1142 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
