import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2507515 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040583343) (lf 14698569883) (lf 3211591)) (node (lf 112161729912964) (lf 68723570860085) (lf 1062977070778040516) (lf 589859)) (node (lf 33537319477275) (lf 56630151028807) (lf 16040730801) (lf 876611)) (node (lf 127005875298439) (lf 16040714383) (lf 69827176415294) (lf 127005875298439))) (node (node (lf 1597587) (lf 1466419) (lf 53332690034775) (lf 3178861)) (node (lf 3422724115) (lf 1564735) (lf 9076870068535266394278) (lf 17046986878)) (node (lf 53328528777233) (lf 43985364615176) (lf 679987) (lf 123159664394326)) (node (lf 128104447402121) (lf 1008921229322190992) (lf 3162371) (lf 128104447402121))) (node (node (lf 13221666949) (lf 29140413874196) (lf 140202699612375) (lf 13087408144)) (node (lf 1482901) (lf 140200551833775) (lf 1958123) (lf 13087703092)) (node (lf 55528894341157) (lf 1679437) (lf 17114783927) (lf 138553766936676)) (node (lf 1532079) (lf 120960373522580) (lf 3277079) (lf 1532079))) (node (node (lf 13356032135) (lf 855784546461073558) (lf 141302345474257) (lf 15301640220)) (node (lf 118209782145171) (lf 811075) (lf 1957999) (lf 125356540198966)) (node (lf 56628003282983) (lf 5436465223) (lf 2072701) (lf 56628003282983)) (node (lf 12684992677) (lf 9076770979996205891734) (lf 3244331) (lf 12684992677)))) (node (node (node (lf 155655) (lf 26941055115281) (lf 68725718605853) (lf 3244363)) (node (lf 113811198713999) (lf 68723570810909) (lf 1062977070777794724) (lf 15033172003)) (node (lf 51131384569877) (lf 56630687883271) (lf 15638077617) (lf 16912449603)) (node (lf 1384489) (lf 53331750395977) (lf 9445881521099733975230) (lf 1384489))) (node (node (lf 4630585349) (lf 3959873587) (lf 69825498701903) (lf 3244399)) (node (lf 10403094675) (lf 12819325111) (lf 9076870067985174806694) (lf 13087604776)) (node (lf 319523) (lf 745551) (lf 2023635) (lf 15772336214)) (node (lf 792726454291169416) (lf 6107586579) (lf 3252619) (lf 792726454291169416))) (node (node (lf 2617319431) (lf 103366241173652) (lf 14967038159) (lf 138548129792016)) (node (lf 47832446984199) (lf 17248542897) (lf 68726792429645) (lf 125356405981236)) (node (lf 125905692598437) (lf 6241755205) (lf 2039929) (lf 138553901154406)) (node (lf 1053944579064430754) (lf 52232641470487) (lf 3211553) (lf 1053944579064430754))) (node (node (lf 40133315338245) (lf 1107989974220062870) (lf 1153045214430691536) (lf 16912449564)) (node (lf 118209782145159) (lf 1859779) (lf 13503584176538449985582) (lf 138550679928886)) (node (lf 56628540203047) (lf 7449731143) (lf 68727664771132) (lf 56628540203047)) (node (lf 3288719399) (lf 16711885015) (lf 3178801) (lf 3288719399)))) (node (node (node (lf 1106053) (lf 1450159) (lf 68725718491165) (lf 3293521)) (node (lf 927837190414786694) (lf 12685107381) (lf 61029808136231) (lf 15435874339)) (node (lf 14966546575) (lf 118211393151111) (lf 1153052362329948336) (lf 14362001480)) (node (lf 22542538801160) (lf 12396644407632502292496) (lf 17249067261) (lf 22542538801160))) (node (node (lf 4630814725) (lf 12148170899) (lf 140202833862875) (lf 3187075)) (node (lf 29139004465171) (lf 1564855) (lf 15638241449) (lf 125355600674856)) (node (lf 1368227) (lf 1794253) (lf 2056371) (lf 126458870415456)) (node (lf 1044931881915941000) (lf 1728659) (lf 3350935) (lf 1044931881915941000))) (node (node (lf 4765048839) (lf 1499191) (lf 1843297) (lf 11274616860)) (node (lf 12282159251) (lf 17181425852) (lf 16980484325) (lf 136351522422836)) (node (lf 125906229502117) (lf 14027432133) (lf 8389615675) (lf 17046683755)) (node (lf 4094009381) (lf 47834259308566) (lf 3227941) (lf 4094009381))) (node (node (lf 9740205138888510980100) (lf 4501284810151336230938) (lf 15504023779) (lf 12080021539)) (node (lf 14496743572) (lf 55530236715013) (lf 17114718415) (lf 14362001475)) (node (lf 88859811120685952352403462) (lf 4058707078566841466894) (lf 1153060609606779068) (lf 88859811120685952352403462)) (node (lf 7449468967) (lf 6376104027) (lf 3211583) (lf 7449468967)))) (node (node (node (lf 1204359) (lf 1450157) (lf 16980386013) (lf 3318163)) (node (lf 936845489248256140) (lf 16980091061) (lf 60480052314150) (lf 1925283)) (node (lf 122058542629014) (lf 44535120437257) (lf 1007699) (lf 876616)) (node (lf 92919941079177) (lf 15101206733) (lf 17249050849) (lf 92919941079177))) (node (node (lf 13221568645) (lf 33538661834773) (lf 15101321431) (lf 92368640737296)) (node (lf 1220755) (lf 2089151) (lf 909419) (lf 138549740404776)) (node (lf 29140078370853) (lf 1925327) (lf 1126035161941164210) (lf 139653010145376)) (node (lf 10994736881380318609442) (lf 14832672917) (lf 3178773) (lf 10994736881380318609442))) (node (node (lf 11208351879) (lf 34088551858214) (lf 53332622934048) (lf 1597468)) (node (lf 1761431) (lf 1597507) (lf 16980484269) (lf 13087719478)) (node (lf 8412490009117514285188) (lf 13758931085) (lf 16980599003) (lf 8412490009117514285188)) (node (lf 11879686309) (lf 135804653068487) (lf 3309863) (lf 11879686309))) (node (node (lf 11342520453) (lf 12819325083) (lf 59380406698052) (lf 548899)) (node (lf 12550627475) (lf 15369543813) (lf 16040960233) (lf 15301640259)) (node (lf 100616656707719) (lf 14966972615) (lf 69827243532351) (lf 100616656707719)) (node (lf 16040468655) (lf 14967087323) (lf 3178821) (lf 16040468655))))) (node (node (node (node (lf 155653) (lf 16040452239) (lf 1810525) (lf 3227975)) (node (lf 9731956871) (lf 68723570860061) (lf 1062977070778040484) (lf 1335368)) (node (lf 51129237069845) (lf 56630687899719) (lf 17248919785) (lf 1925187)) (node (lf 6715398561535624495238) (lf 8781650092566125265038) (lf 69826371108926) (lf 6715398561535624495238))) (node (node (lf 873787397950718084) (lf 3691421747) (lf 69825498701915) (lf 3309933)) (node (lf 5570207763) (lf 69823216705591) (lf 8781695141208057757862) (lf 98967321215016)) (node (lf 158331889221648) (lf 647245) (lf 67076786634802) (lf 125358687682646)) (node (lf 97318121808009) (lf 1728595) (lf 3187075) (lf 97318121808009))) (node (node (lf 13221798021) (lf 32988905898004) (lf 14967070935) (lf 125353990062096)) (node (lf 12147925125) (lf 17114325175) (lf 1925347) (lf 12080185396)) (node (lf 55528894275589) (lf 5436448837) (lf 16577781975) (lf 139653278580836)) (node (lf 1925295) (lf 120960776175764) (lf 3326231) (lf 1925295))) (node (node (lf 1122313) (lf 1107989974220161190) (lf 1153045214564942040) (lf 15435874332)) (node (lf 12282159239) (lf 1614019) (lf 69826438291535) (lf 126456051843126)) (node (lf 30239321546759) (lf 6376005711) (lf 68727732019293) (lf 30239321546759)) (node (lf 15906218149) (lf 9076798002144061472918) (lf 3260715) (lf 15906218149)))) (node (node (node (lf 548871) (lf 1369121227842879504) (lf 68725987057741) (lf 3293515)) (node (lf 11745222791) (lf 68723570745373) (lf 1892455) (lf 15033720928)) (node (lf 3394471143134332141580) (lf 98531217785703672605851654) (lf 1153052362330144976) (lf 16913031292)) (node (lf 22542605918217) (lf 53331750395921) (lf 9445881521099197104318) (lf 22542605918217))) (node (node (lf 2483134469) (lf 3691405331) (lf 69825364451415) (lf 3285391)) (node (lf 10403111059) (lf 1564859) (lf 15638257893) (lf 11274879016)) (node (lf 417827) (lf 12175328519692063703106) (lf 2023603) (lf 138552827412566)) (node (lf 1044931881915957412) (lf 12470404365078690807826) (lf 3260675) (lf 1044931881915957412))) (node (node (lf 4764803079) (lf 99517749035156) (lf 17114587351) (lf 139647641436176)) (node (lf 1252030384766599174) (lf 17248526513) (lf 68726792429613) (lf 126455917625396)) (node (lf 99517145063557) (lf 7315497029) (lf 2056315) (lf 139653412798566)) (node (lf 1417261) (lf 52232641372183) (lf 3293473) (lf 1417261))) (node (node (lf 40134925950981) (lf 9076653868811560468630) (lf 1859683) (lf 17046683676)) (node (lf 14563860617) (lf 1613893) (lf 17114718439) (lf 139650191573046)) (node (lf 56628540137479) (lf 5302181903) (lf 68726725247036) (lf 56628540137479)) (node (lf 4228259887) (lf 1777879) (lf 3178813) (lf 4228259887)))) (node (node (node (lf 1204357) (lf 11879702673) (lf 15101305051) (lf 3227987)) (node (lf 97316511015049) (lf 16980091067) (lf 60480052543558) (lf 15436374118)) (node (lf 14966841495) (lf 127008023044231) (lf 1153052362061512880) (lf 15033172040)) (node (lf 26391030841352) (lf 15101206735) (lf 17249067261) (lf 26391030841352))) (node (node (lf 9463472261) (lf 12550856883) (lf 15101321435) (lf 3219847)) (node (lf 29139004465157) (lf 17114325175) (lf 1117020816129425576) (lf 126455112319016)) (node (lf 1466531) (lf 1925325) (lf 1859795) (lf 15033262176)) (node (lf 368675) (lf 14698602707) (lf 3178761) (lf 368675))) (node (node (lf 10134560903) (lf 34638307680295) (lf 53332690051153) (lf 12080021532)) (node (lf 14429642899) (lf 140750240579760) (lf 15906676941) (lf 138550545711156)) (node (lf 125905692565637) (lf 14832771277) (lf 8523833435) (lf 17047576702)) (node (lf 7315234853) (lf 51682885550102) (lf 3309861) (lf 7315234853))) (node (node (lf 9731907719) (lf 12819341499) (lf 1876069) (lf 12080930868)) (node (lf 14496743560) (lf 11953832472922519257092) (lf 17114718383) (lf 14362894422)) (node (lf 100617059377319) (lf 14027448519) (lf 1139548160517701820) (lf 100617059377319)) (node (lf 7449600047) (lf 6376087635) (lf 3244351) (lf 7449600047)))) (node (node (node (lf 1335431) (lf 11879653521) (lf 16980353229) (lf 3228003)) (node (lf 936845489248256136) (lf 16980091053) (lf 131407277777063) (lf 16912449571)) (node (lf 122058542629006) (lf 43985364631620) (lf 1007667) (lf 1925192)) (node (lf 128104447402149) (lf 123709085556881) (lf 2105597) (lf 128104447402149))) (node (node (lf 11074117765) (lf 33538661720085) (lf 140202833862863) (lf 98965710602256)) (node (lf 12147925139) (lf 12819325111) (lf 876643) (lf 139649252048936)) (node (lf 29139809902597) (lf 1794243) (lf 16712130775) (lf 126459138850916)) (node (lf 1433773) (lf 120960776290500) (lf 3227925) (lf 1433773))) (node (node (lf 13355835527) (lf 34088551858198) (lf 436900847076114464) (lf 589852)) (node (lf 12282159239) (lf 565315) (lf 15906480301) (lf 12214403126)) (node (lf 8412526040113556504708) (lf 15906611405) (lf 16980598971) (lf 8412526040113556504708)) (node (lf 12685025453) (lf 9076798002144061571270) (lf 3326247) (lf 12685025453))) (node (node (lf 11342585993) (lf 9224227824150620029082) (lf 59380406698020) (lf 1597475)) (node (lf 14698111123) (lf 1026932878448541828) (lf 16040960209) (lf 15302418532)) (node (lf 127005875314855) (lf 16040714439) (lf 69826438225983) (lf 127005875314855)) (node (lf 12819226791) (lf 16846135515) (lf 3227973) (lf 12819226791))))) (node (node (node (node (lf 286725) (lf 8781505959783715618958) (lf 68725987057755) (lf 3162443)) (node (lf 11745239183) (lf 33538661785629) (lf 1044961022799544484) (lf 14362001443)) (node (lf 33537319477269) (lf 47833655336967) (lf 15906513073) (lf 1597547)) (node (lf 8486285992611741450374) (lf 1712209) (lf 9445881521099734106334) (lf 8486285992611741450374))) (node (node (lf 1409359877) (lf 3959857203) (lf 53332690001999) (lf 3342701)) (node (lf 1812127763) (lf 69823216672815) (lf 9076843046387410583718) (lf 100066832859176)) (node (lf 1335331) (lf 630851) (lf 2056439) (lf 126458199326806)) (node (lf 128104447385737) (lf 6107619411) (lf 3195139) (lf 128104447385737))) (node (node (lf 1105927) (lf 103915996995749) (lf 17114587355) (lf 126453501706256)) (node (lf 1237015) (lf 17114325167) (lf 2056427) (lf 117659824472116)) (node (lf 88255274378863047984037892) (lf 6241787981) (lf 16577781943) (lf 15435915366)) (node (lf 1532067) (lf 1761367) (lf 3326235) (lf 1532067))) (node (node (lf 22541129293831) (lf 1107989974220161174) (lf 1153045214564942032) (lf 876572)) (node (lf 14429642887) (lf 1630403) (lf 69826438291503) (lf 12214689846)) (node (lf 56628540153895) (lf 7449747535) (lf 68727664902236) (lf 56628540153895)) (node (lf 12684992653) (lf 9076798001593970114710) (lf 3309867) (lf 12684992653)))) (node (node (node (lf 286739) (lf 11879702697) (lf 53332555702301) (lf 3342667)) (node (lf 13892706439) (lf 11658617006051033448476) (lf 61029808365607) (lf 15301640227)) (node (lf 3394471141484863324172) (lf 98531217821735768159698950) (lf 1153052362330144944) (lf 17046683715)) (node (lf 26391030841380) (lf 53331750363153) (lf 9445881518900173848766) (lf 26391030841380))) (node (node (lf 2483200005) (lf 12282405043) (lf 69825364418639) (lf 3342703)) (node (lf 7748434236364146507923) (lf 17114325179) (lf 128108608659625) (lf 117659019165736)) (node (lf 811043) (lf 1695949) (lf 2056419) (lf 139652339056726)) (node (lf 1044928033423917192) (lf 1761491) (lf 3293443) (lf 1044928033423917192))) (node (node (lf 2617434119) (lf 846776247694688404) (lf 17114587343) (lf 286748)) (node (lf 1252047976952643590) (lf 12752224432) (lf 13429720636300764741676) (lf 12080472116)) (node (lf 125906229469349) (lf 7315628109) (lf 8523849851) (lf 16912449643)) (node (lf 4094042157) (lf 51682885648454) (lf 3178789) (lf 4094042157))) (node (node (lf 40134926016521) (lf 1531963) (lf 6913040483) (lf 11274616867)) (node (lf 10067542152) (lf 55530505183301) (lf 16040911055) (lf 589891)) (node (lf 88858040197222780681601030) (lf 7449862223) (lf 1153060609606910172) (lf 88858040197222780681601030)) (node (lf 7449485359) (lf 15101272279) (lf 3244349) (lf 7449485359)))) (node (node (node (lf 1335429) (lf 11879686313) (lf 16980353243) (lf 3277139)) (node (lf 792713258540826760) (lf 139100906021045) (lf 60480052543526) (lf 1925155)) (node (lf 104463940632718) (lf 963883583311200390) (lf 1153051262549885104) (lf 15301640264)) (node (lf 26391030824968) (lf 123709085573265) (lf 2105599) (lf 26391030824968))) (node (node (lf 10000343173) (lf 12282388627) (lf 123710025162959) (lf 9663905808)) (node (lf 1243008891726479364) (lf 1564847) (lf 1925227) (lf 11275165736)) (node (lf 1859747) (lf 1695939) (lf 1859763) (lf 15772418144)) (node (lf 483373) (lf 14430134419) (lf 3326217) (lf 483373))) (node (node (lf 11208302727) (lf 34638307680279) (lf 53332689952801) (lf 12214255644)) (node (lf 1237127) (lf 17181425840) (lf 15906676909) (lf 139650057355316)) (node (lf 125906229436549) (lf 14832738501) (lf 8523833403) (lf 139654889193596)) (node (lf 7315365933) (lf 122610110881991) (lf 3211559) (lf 7315365933))) (node (node (lf 11342520455) (lf 12685107379) (lf 59930162520101) (lf 12214255651)) (node (lf 14496727176) (lf 11953940561512599404548) (lf 16040714415) (lf 15033172035)) (node (lf 96218610196615) (lf 14966989007) (lf 1153060608667254972) (lf 96218610196615)) (node (lf 11879702695) (lf 6376087579) (lf 3277119) (lf 11879702695)))) (node (node (node (lf 1597575) (lf 1450153) (lf 1135030266232520908) (lf 3309923)) (node (lf 1543675923) (lf 139100905971885) (lf 131407143297191) (lf 16912769148)) (node (lf 122058542596238) (lf 40136872591368) (lf 811091) (lf 16912449608)) (node (lf 97318121824393) (lf 14027432081) (lf 17249050849) (lf 97318121824393))) (node (node (lf 13221601413) (lf 32988906012708) (lf 15101321423) (lf 100065222246416)) (node (lf 12147925125) (lf 140200551866551) (lf 1007723) (lf 100067638165556)) (node (lf 55528894308389) (lf 1925339) (lf 17114783975) (lf 15301697636)) (node (lf 1532077) (lf 120960776290452) (lf 3277077) (lf 1532077))) (node (node (lf 11208417415) (lf 30239925518358) (lf 53332622835744) (lf 14362001436)) (node (lf 14429642887) (lf 581699) (lf 139104127590605) (lf 117659958689846)) (node (lf 1368103) (lf 14832738445) (lf 17114816731) (lf 1368103)) (node (lf 11879686285) (lf 8191327264458147414166) (lf 3162411) (lf 11879686285))) (node (node (lf 756683911430455428) (lf 1548349) (lf 55531914428452) (lf 1335363)) (node (lf 119859250946194) (lf 1630279) (lf 17248936169) (lf 15435874371)) (node (lf 127004935774343) (lf 13893165199) (lf 69827176546398) (lf 127004935774343)) (node (lf 11745419407) (lf 14832853147) (lf 3293509) (lf 11745419407))))) (node (node (node (node (lf 548869) (lf 1450033) (lf 53332555816989) (lf 3195211)) (node (lf 13892722831) (lf 68723570810925) (lf 1062975421309026468) (lf 14362632278)) (node (lf 51129505521685) (lf 56630687948871) (lf 17248886993) (lf 1925315)) (node (lf 8486322024707295297670) (lf 53331750412361) (lf 9445881521099734106302) (lf 8486322024707295297670))) (node (node (lf 2483101701) (lf 3557187603) (lf 69825498701911) (lf 3211631)) (node (lf 10134659219) (lf 1432213954964701230) (lf 9076870068535266164902) (lf 11274838056)) (node (lf 303139) (lf 647235) (lf 2023651) (lf 14362173526)) (node (lf 128104984289417) (lf 5839151123) (lf 3227907) (lf 128104984289417))) (node (node (lf 1543577607) (lf 103366241173668) (lf 140202699579599) (lf 15771762704)) (node (lf 47832446984211) (lf 12819341489) (lf 1941613) (lf 123157382692916)) (node (lf 99517413531813) (lf 7315529805) (lf 16577650871) (lf 15772467302)) (node (lf 1925307) (lf 52232641470535) (lf 3178785) (lf 1925307))) (node (node (lf 40134925950983) (lf 1107986125593821334) (lf 1153045214564909264) (lf 1925148)) (node (lf 14429905047) (lf 1728707) (lf 13503516619794991923246) (lf 15772074038)) (node (lf 56627600613383) (lf 6375989319) (lf 68727664902204) (lf 56627600613383)) (node (lf 1433647) (lf 15101272279) (lf 3326251) (lf 1433647)))) (node (node (node (lf 9518817198302440767492) (lf 11879702673) (lf 68725987057693) (lf 3178833)) (node (lf 13892968591) (lf 11658900734477227884572) (lf 56631493189671) (lf 15302156388)) (node (lf 3394471143134332092428) (lf 127008023109831) (lf 1071986469257216176) (lf 17047249022)) (node (lf 216195324652584968) (lf 12396576851988690042896) (lf 9408965512754617893054) (lf 216195324652584968))) (node (node (lf 4630683653) (lf 12550840499) (lf 123710025195735) (lf 3252619)) (node (lf 1220629) (lf 12819292335) (lf 15638257833) (lf 123156577386536)) (node (lf 1351843) (lf 1679555) (lf 2056403) (lf 125359358771296)) (node (lf 1044931881915957384) (lf 1794259) (lf 3326211) (lf 1044931881915957384))) (node (node (lf 4764917767) (lf 103366241058964) (lf 9371954918371161194702) (lf 1335324)) (node (lf 1237139) (lf 140750240579760) (lf 13429788191944845393964) (lf 15772057652)) (node (lf 99517413499013) (lf 7315496973) (lf 8389615707) (lf 16913358972)) (node (lf 7315267629) (lf 51682885648406) (lf 3195173) (lf 7315267629))) (node (node (lf 9740061023700435124228) (lf 4228358203) (lf 106993846205060452603936802) (lf 11275624488)) (node (lf 118757323341960) (lf 42336097181701) (lf 16040911023) (lf 1597512)) (node (lf 88859811084653856798556166) (lf 7449731087) (lf 1153060609606910140) (lf 88859811084653856798556166)) (node (lf 4228243495) (lf 1843417) (lf 3277117) (lf 4228243495)))) (node (node (node (lf 1597573) (lf 11879686289) (lf 15101305037) (lf 3293523)) (node (lf 936828446616682632) (lf 12685058221) (lf 56631426072614) (lf 1335403)) (node (lf 122056126677134) (lf 1035941177349128326) (lf 1007715) (lf 15435874376)) (node (lf 97318121824421) (lf 14027448465) (lf 17249067233) (lf 97318121824421))) (node (node (lf 11074084997) (lf 1482805) (lf 140202833862871) (lf 10939924496)) (node (lf 12147925139) (lf 17114325167) (lf 893035) (lf 15771959336)) (node (lf 1351717) (lf 1794255) (lf 1728691) (lf 138553498501216)) (node (lf 483363) (lf 14564352149) (lf 3326221) (lf 483363))) (node (node (lf 13355786375) (lf 34638307581975) (lf 53332622934096) (lf 548892)) (node (lf 1499287) (lf 17181409456) (lf 16980484301) (lf 12214362166)) (node (lf 6641602578041397330052) (lf 15906480325) (lf 17114833147) (lf 6641602578041397330052)) (node (lf 7315234829) (lf 135804250415303) (lf 3227943) (lf 7315234829))) (node (node (lf 9731907717) (lf 12685107355) (lf 59930162274341) (lf 12215148598)) (node (lf 1270064576834265106) (lf 15369609413) (lf 140203773452463) (lf 15033983072)) (node (lf 127005338443943) (lf 14027448463) (lf 2089087) (lf 127005338443943)) (node (lf 12819243183) (lf 4501428942933745877018) (lf 3350935) (lf 12819243183)))) (node (node (node (lf 1335443) (lf 1450129) (lf 1826911) (lf 3342691)) (node (lf 1812111379) (lf 1135011022429913260) (lf 9076870068535266394310) (lf 17046683683)) (node (lf 999903581216882830) (lf 43985364631560) (lf 811059) (lf 17046683720)) (node (lf 128104984289447) (lf 15101206673) (lf 2105569) (lf 128104984289447))) (node (node (lf 11074183301) (lf 32988906012692) (lf 17114603743) (lf 9664225296)) (node (lf 1220741) (lf 12819292335) (lf 1941739) (lf 12080144436)) (node (lf 55528088969221) (lf 1053962173398220994) (lf 17114783959) (lf 15772450916)) (node (lf 1925293) (lf 118761350267028) (lf 3211543) (lf 1925293))) (node (node (lf 13355901063) (lf 34088551759894) (lf 53332488618016) (lf 15033171996)) (node (lf 14429905047) (lf 680003) (lf 9298226494919463764140) (lf 123157516910646)) (node (lf 30239724216359) (lf 1695823) (lf 17114816699) (lf 30239724216359)) (node (lf 15906250925) (lf 9076798002144061571222) (lf 3195179) (lf 15906250925))) (node (node (lf 9887797121270329483268) (lf 33539064504349) (lf 59380406452260) (lf 1597603)) (node (lf 18143888236565) (lf 47834058006599) (lf 17248936145) (lf 15436636262)) (node (lf 127005875364007) (lf 16040845519) (lf 69827176546366) (lf 127005875364007)) (node (lf 16040452263) (lf 16846151899) (lf 3342661) (lf 16040452263))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf323abc3030799 0x9a23acc307084a 0x992130c2610a56 0x15342c04269845a) (w 0x1d7615b81c88eb7 0x14642c042ad855a 0x14fc22383da8ebf 0x1d8e18183d28ec3)) (q (w 0x6e4152815f04b1 0x16a42e685e1028a 0x3c2d085a70b46 0x14ac29a84a08b9b) (w 0x134402082fa8ecb 0x15642b683bb077a 0x10cc19f4767875e 0x14841e74769887a))) (q (q (w 0x1db6111825a8ed7 0xf7a3b7c5570ad9 0x8a3b8c0d90a7e 0xf8a3b9c0cf01aa) (w 0x3f21eec3dd0a52 0x15b21f1c2350466 0xad40e447758a4a 0x11b424947778556)) (q (w 0x155c2c985708ef3 0x1df606083bc8ef7 0x1aba3bfc6330c0d 0xa643bd478187de) (w 0x1e161f787128f07 0x9923c3c2c304c1 0x9923c4c5410586 0x14642be478b8a8e)))) (q (q (q (w 0x15ba3c7c3cd0f1b 0x16fc06547918aae 0x1e5606086528f27 0x3323cbc52b0491) (w 0x8540e447998b7e 0x1e7611182408f37 0x15d222dc41f08b5 0x30436a479f89a2)) (q (w 0x179430c860a8f43 0x7223d1c1b90656 0xa4c14d84c109e6 0x2ec11882488f4b) (w 0xdac1b7878e8f4f 0xdbe10e82ce86d7 0xb523c7c2a104c9 0x16c42f347a98572))) (q (q (w 0xeb41de45e78372 0x1eb628f847c8f57 0x8543d7c55b0391 0x112c3b847b1841a) (w 0x170e2d885c28ee3 0x7223d9c1d90391 0x131c2ba47b5857a 0x1ee621c83dc8f6f)) (q (w 0x99a3ddc5530b01 0x6e23dec5290a6e 0xd5419f45e58bca 0x119c234837907f2) (w 0x1f0610e82d48f7f 0x1dca3e1c75f079d 0x1dce06c86870de6 0x4cc33b854704cd))))) (q (q (q (q (w 0xa242b447c58262 0x88c11f47c7881e 0x1f2e20185688f93 0xf7a3e6c2f9077d) (w 0x15342b447cf875a 0x1f4e09e823c8fa3 0x15a23eac2890479 0x109c1e647d78a36)) (q (w 0xcac3bf86268fb3 0x9623edc4e70eff 0x155c2c247dd8446 0x178431785a68fbf) (w 0xa740e447e1801e 0x1f9609e818c8fc7 0x1f8a3f3c4030781 0x57412e4295852a))) (q (q (w 0x1fa6111823c8fc7 0x11f23f5c27d0acd 0x16c42d747ed827a 0x16c611880ac8b5f) (w 0x92415d81e10391 0x1fbe11682690496 0xcfa3f8c2330391 0x144c286837309b6)) (q (w 0x77c28544db85ca 0x137e28584df0a26 0x9723f9c55f0391 0x169c00747f58446) (w 0x7d416745a78b52 0x179c31645a983f6 0x5fc3f882648fef 0x8b412347f18262)))) (q (q (q (w 0x1f863f081b88ff3 0x12123fdc4c70ac9 0x17840dc47fd85d6 0x1826304832a8bc3) (w 0x9223ffc2910391 0x146c2c0480183c2 0x168c2d0800e9007 0x168e15882cc8b43)) (q (w 0x1fca402c0c507a5 0x155c2c347f3898a 0xf44290825c900f 0x202e17c84849013) (w 0x8fa406c41d0781 0x109c22b480f8512 0x201617e88049023 0x1162409c54d0f8d))) (q (q (w 0x31408e4815884e 0x206605783c0902f 0x206e35684270d75 0x20761d882350a71) (w 0xf4240fc40f0ca5 0x18c0764821818a 0xf32412c0c51047 0x33c07e48278a32)) (q (w 0x1ffa414c11d0236 0xbac1e147ff852e 0x20b61d683be9057 0x904417c51f08f5) (w 0xf4428e84929063 0xb4410787fe9067 0x764123483585aa 0x20de0ef856f0a62)))))) (q (q (q (q (q (w 0xf8241cc0850135 0x20ee2a380e1076a 0x1ffa41ec3ad07c1 0x121a41fc2990e9e) (w 0x11b424a484185d6 0x8bc0ac82469087 0x13943d14845837a 0x147424b484789c6)) (q (w 0x212e0b284989093 0x3ca426c3fd01f9 0xdc125484f80aa 0xb52428c0bd01ea) (w 0x30412548538422 0x215e2a6857c90ab 0x1da636086cf0ed1 0xb4416b82190eed))) (q (q (w 0x216e1c9846690b3 0x1f1242ec43908cd 0x10d423347c581be 0x36c0c2485f8726) (w 0x98c132813103ea 0x218e17e84a890c3 0x126c131486589c2 0x3c224dc2b30b0e)) (q (w 0xefa433c0f3006a 0x2fc07a88698072 0x21b601c83c290d7 0xb52437c0c10491) (w 0xa5c3ff877703ea 0xb5c10b877690e3 0x214102487385a2 0x1ffc4388777041e)))) (q (q (q (w 0x722102c873052e 0xb5c15482af0432 0x5fc131487185a2 0x21de42483d090eb) (w 0x98a43cc4190ae9 0x93a43dc5410566 0x3ca01ac035006e 0xfbc078487d87de)) (q (w 0x2206268856e90ff 0x8bc3d9c1f70f65 0x220e16b8249049e 0x20e2442c0c1077d) (w 0x14d412548398596 0x22261d68884910f 0x12822d7c5af001d 0x10bc1ee488b8a7a))) (q (q (w 0xb541008510911b 0x15342b2488f8422 0x224e03683209123 0x1ffa44ac2110ffd) (w 0x225e16b82d5055e 0x1ed244cc0850239 0x55412547b58582 0x22760ff82629137)) (q (w 0x15042ab82c10b0e 0x9a40fd8266913f 0x200412548a1845a 0x228e15082609003) (w 0xc0c452c46d092d 0x1fbe45087ee914f 0x22a6159854104d1 0xb52455c7f30b0d))))) (q (q (q (q (w 0x9443e248ad8eee 0x4bc09988548f8b 0x22c620c83bc915f 0x22ce14d82930391) (w 0x22d60dd81c1053d 0x7e645981f9100d 0x127a45bc5310b0d 0x14a443548b988e2)) (q (w 0x22ee158826090d7 0x15fa45ec0d701e1 0x35c3c448bf8a9a 0x225443848c1845a) (w 0x86416b4895912e 0x14b42434897852e 0x12fc2b748c38ada 0xb4412488830a62))) (q (q (w 0x14942c648838532 0xb9418b458b8b16 0xc561728314862f 0x60a17dc2e305f5) (w 0x4c40c341838262 0x6160988184830f 0x55a0acc12f02b1 0x4bc0ad4157825e)) (q (w 0x16361f5888882b7 0x133a3d9c12f0f65 0x12dc26644cf896e 0x5b6094816c899b) (w 0x5ba0b8c12902e1 0xb7c1d5416f8252 0xbd616d82f48757 0xc2a186c2dd0619)))) (q (q (q (w 0x12e4274430b85ba 0xbce16d82f289d3 0x11ba273c4b909cd 0x49c0a2446f8976) (w 0x20de14e8836828b 0x1fc23dfc2e30f7d 0x6fc26d47f18a8a 0x21160e2884489b7)) (q (w 0xdaa3b3c33b0ecd 0xb2c0fc436b885a 0x126e2a0849a83f3 0x1732423c4b9108d) (w 0x16b400745cd824e 0x16962d2800e8b5b 0x6e2007c5ab001d 0x177c0dc45ab8bba))) (q (q (w 0x6e62f181b88bbb 0xcaa2efc6050655 0x182c19545e38c0e 0xcae306832a8c0b) (w 0xeaa303c6170755 0x18541d5460b8c26 0x183630d846e8757 0x11ba309c61f08dd)) (q (w 0x18c42d5446f8c3a 0x177e31885de8b57 0x16922e7c6330b9d 0x18cc2ee45a58c66) (w 0x178e31985e28bbb 0x17422ddc62f0b75 0x18bc2eb45d18c5e 0x17ee31785fa8baf))))))) (q (q (q (q (q (q (w 0x182a301c62f0c05 0x18bc306460b8c5e 0x3e315800e8c1b 0x172a0dcc62b0371) (w 0x18642fe45cb8c32 0x184630c86108bfb 0x18122d6c6190b59 0x186430346058c32)) (q (w 0x17162fb85c48c0f 0x16d22edc5f70bb5 0x17dc2db45b58bee 0x17de38380228b6f) (w 0x8a19ac3350045 0xb8c01142e785ce 0x185633d802285c7 0x8a30bc7050045))) (q (q (w 0xb9401142d985b2 0xba6174802285cb 0x8a197c32f0045 0x1aa4011433b8676) (w 0x186e37d80228c33 0x8a30ec6ef0045 0x1c3c011461f8e16 0x18be37980228c57)) (q (w 0x8a318c6d90045 0x1bdc01146338dfe 0x1aa636080228cf7 0x8a320c6410045) (w 0x8419f40238cb2 0x196633f833e8043 0xcfa00bc017067d 0x1a6432c401d803a)))) (q (q (q (w 0x17de34c85f6867f 0x185a30ac1250c29 0x19f416c46178d2e 0xba609a82e885b3) (w 0x11ba309c12d0c25 0x4b4306446f825a 0x186633786188c1b 0x187230dc68f0c35)) (q (w 0x1a7430f461d8d06 0x18ae350862a8c3f 0x18c2317c6870c5d 0x1a4c31946318cee) (w 0x1966345867a8c67 0x190233dc6730d51 0x193c01146378c6e 0x19063f882608047))) (q (q (w 0x7e233fc3310ecd 0x4f441841f9858e 0x15ac26384868d53 0xf0c1df84030a66) (w 0x1b0609e847e8a67 0x1b6609e87ad0479 0x92c400803702b1 0x1bce417823c8ddf)) (q (w 0x1bde0bd85450949 0x1bee0a682310495 0x1bfe05c80bf0c31 0x1c1636183030d95) (w 0xf4c1d383050b4d 0x52c1254707879e 0x1df41d882e28e17 0x34430c470f8786))))) (q (q (q (q (w 0xadc16a476781b6 0xb520fcc8b303f2 0xbac1e042b7855e 0x7e60fc82d08f5b) (w 0x8bc3f8c03f048d 0x7dc0e4882f908a 0x220c16b82d1106e 0x15c40ef87ae9063)) (q (w 0x59c3f041df8aea 0x155c2c447af82c2 0x20c614c8830908b 0x20be117882f0491) (w 0x85e10b820f0391 0x1eea444c2a10599 0x154c1fb47bb8846 0x23160b288428aa7))) (q (q (w 0x231e09481270319 0x992464c22b04b5 0x108c22c48cb8562 0x233e29f8844919b) (w 0x234615882b90dd5 0x233a469c52104b5 0x233e2c9844b0572 0x562203c4071199)) (q (w 0xd6404048cd83b2 0x23560b2849686b3 0x18aa46bc16304b9 0x23663a98017003a) (w 0xb4a46dc5931089 0x2bc3f348dd8572 0x12f42b3874c8fcf 0x17ac14648df896e)))) (q (q (q (w 0xa9c0dc85f4851b 0x8a429145eb84de 0x238622483dc8beb 0xa0c471c5510ad1) (w 0x239e207865c91cb 0x23a60f581ed0afd 0x133a475c5930f21 0x23b625b85df0c42)) (q (w 0x2372477c1370321 0x16ac2f448f18b2a 0x177c307420b8416 0xbcc2d785fe8bd3) (w 0x922479c2db005e 0x12ec23d48f5845a 0x23e6273857e91ef 0x64247dc1eb04b1))) (q (q (w 0x15aa47ec129024e 0x11d429148ff839a 0x2406027849688eb 0x210e0f681e91085) (w 0x124a481c46d08f5 0xa6447a490586da 0x24060268900920f 0xbca484c02f08f9)) (q (w 0xe1c30442f38686 0x1fe614c87f89217 0x24361a4834d08fd 0x15f2487c59b0e11) (w 0x1d52488c4bd0972 0x162a489c59b0b2a 0x11b4480491589d6 0x23de25b88f6922f)))))) (q (q (q (q (q (w 0xc7a2b1c56308e9 0x10c1714919870e 0x247626c81589237 0x186a48fc02d0321) (w 0x248600b8021003a 0x9a247fc1cf11fd 0x1a7441f49238a8e 0xa842c0483f8532)) (q (w 0x246e097891a924b 0x139a31ec21f0c79 0x87c32549278c52 0xefc1aa841c9253) (w 0xa7426c87909257 0x24b62ca866a853b 0xe5c276830f0705 0x13321c1c449010e))) (q (q (w 0x139a497c6050c46 0x5fc25049318c5a 0x74317493389de 0x24d63948021002e) (w 0xb3a49bc2af059d 0xeb41f249398562 0x84415688aa9277 0x11f2455c5950432)) (q (w 0xd1c2b2493d88da 0x250610f82d2927f 0xef41df835505f5 0x1072009c0130176) (w 0x1f4438f4943866e 0x251e2ad856e928b 0x72414a84d90add 0x2526175831c852b)))) (q (q (q (w 0x103c22c494b877e 0x10a42118604929b 0x25461c3845c929f 0x23663a9802111b1) (w 0x254e1d683e90779 0x81441a82010ffd 0xe2c22f420590e6 0x86410881c88717)) (q (w 0x4cc0978246906b 0xa7614e82ac90e7 0x60a4aac4031121 0x255e252849f03fe) (w 0x6323f8c7f10491 0xed4173495982ca 0x135c20d876e92b7 0x84c042809892bb))) (q (q (w 0x21d615f88748427 0x91a4afc3b90499 0x14ac2b787f1123a 0x103c328491d8a4a) (w 0x5a43fb84e892c3 0x241618089048fef 0x258e17684c908f1 0xc6a4b2c35705f5)) (q (w 0x5ac12e49678602 0xd941b0849292d3 0xb6c170847892d7 0x25be31384e892db) (w 0xb7416d831b0dd9 0x110622083da92e3 0x13324b9c5190ad1 0x2024bac5ab0c42))))) (q (q (q (q (w 0xce04c809b0066 0xf32040c0b901e1 0x13442b64977883e 0xacc2a081f892f3) (w 0x22cc41a82b683f3 0x221215bc8710526 0x214401c88858a6e 0x14f427588aa90a3)) (q (w 0x25ee06f83de9157 0x1840ff849d0309 0x25f62c98806893b 0x3d215bc59b056d) (w 0x1ef41f0497f80ee 0xde418b47bd81be 0x3ca4c0c3e107be 0xb424c1c07301aa))) (q (q (w 0x3d24c2c897055a 0x1ea24c3c0f100a6 0x20040ac49898b2a 0x15140c2498b8496) (w 0x21243ab498d83fa 0x314130815d131f 0xc0c3ad87630542 0x264e13e87d09323)) (q (w 0x22724cac4710905 0x22dc43d42018402 0x6120bfc17f09ee 0xdac1b8489d80ba) (w 0xdc610b82cc86d7 0x99a074c0e91079 0x4ac12c483d81c6 0x153438448b78252)))) (q (q (q (w 0x265e2cb859d0e1a 0x11c429c499988c6 0x26761f483de9337 0x1061dd80410779) (w 0x93c12482311235 0xb624d0c3c1133f 0x88c29140a98152 0x162a4d1c2e105be)) (q (w 0x80c08e49a589e6 0x2a605f80a8934f 0x1bf24d4c7d90e19 0x26ae27084eb0926) (w 0x148c2a6870d0b0a 0x26b617082df05ba 0x1be23bec3ef0ef9 0xb6c26384d108f2))) (q (q (w 0x153429149af85c2 0xb7c16e88209363 0x14f427585849043 0xb7c16e87d88b0b) (w 0xeb41f587709367 0x26d61f580ee8ee3 0x26de16f82dd07a1 0xb744dcc0630639)) (q (w 0xc7437649bb85b6 0x13c421d858a937b 0x8400b82d8937f 0xb744dc80ec9383) (w 0x18c4de49c385b6 0x26f616d82dd01da 0x20844de40ab8156 0x36443348218152)))))))) (q (q (q (q (q (q (q (w 0xb6441086f107d6 0xc72054c0a90156 0xf82055c2db05ba 0xb6c3f648218a86) (w 0x26ac2c549bd85c2 0x107c38682b90b2a 0x1bd437883cd0fb2 0xb7c16e83ef07d6)) (q (w 0x8743d449ab85c2 0xb8416e88d4938b 0x266621b8998938f 0xf0c1a883751381) (w 0x1c0c1f7846908c6 0x272e21f858a9393 0x13c6278844d0b15 0xb8416f854b0a45))) (q (q (w 0xf7c1bc83e0939b 0x267629d899c939f 0xefa4e8c07b01d9 0xef24e9c3bd06aa) (w 0x271c353492b9256 0xc441ee49d58dfa 0xdd400e431181ca 0x27661c2831a93af)) (q (w 0x8fc09b80af0a65 0x9e43ae4533847a 0x25c08e809b03ba 0xe34031863f0106) (w 0xb744b8831d070a 0x1bb416d87030cfa 0x26dc1e680c5083e 0x6ba04dc2df05ba)))) (q (q (q (w 0x26c4d441dd80ea 0x2a404dc2df05ba 0x26a62b0890e8ebb 0x276e1f580c101e1) (w 0x1afa4eec7770599 0x1c242a689a313b6 0x1c3437880dd1352 0x2a43ae86f10ee2)) (q (w 0x9dc426475d8dae 0x1c244d7856f0ada 0x1afc4d1854b0a9a 0x1c3406e801913b6) (w 0x14bc2b842778ee2 0x1b5c13b80a8909b 0xff41de42778eba 0x26c37844018802))) (q (q (w 0x118a04dc0a904ee 0xb7c16e89ab12ee 0x118c1ab89d684ef 0x118a3aec56d08d2) (w 0x26dc37849778b3a 0x26be06280dd1353 0x88c11f82890cad 0x26ec4d7887c93af)) (q (w 0x276e111880e90fb 0x26c37a887d0dd9 0x167c234409b8152 0x12ac25889d48153) (w 0x8c41da80ac90fb 0x27021dac0d3016e 0x7ec16a49c1803a 0x13444a349d58356))))) (q (q (q (q (w 0x270638189c0928f 0x3ba4efc43d08cd 0x26ec07a49e180c6 0x278e06086ed07de) (w 0x9de13b89990de1 0x22c41d7875d1391 0x9f411f80af0786 0x1c342a687090ae2)) (q (w 0x152c111870304ee 0x268c1f789971346 0x9de36b89e30d7e 0x26dc06289e10155) (w 0x1d763b886f10dda 0x153411f870d015e 0x9dc20c87090512 0x88c1f786571346))) (q (q (w 0x9de4f186bf0dae 0x195e17082df1361 0x1f222f6c5bb0bd9 0x4dc2444997815e) (w 0x1afc057879d10fa 0xfac36b858d077e 0x13d42864489875a 0x243c44088b30422)) (q (w 0x1c0c33e8223139a 0x266636b84d10ac2 0xed419a89af1385 0x26c33e89990d7e) (w 0xed443e86d6876b 0x1bb424482f90772 0x106c20a89c109a2 0x271c1c186fc876b)))) (q (q (q (w 0x18fc31285b500de 0x25c40e9838d099e 0x1c23c80ab08fa 0xc9417082db0016) (w 0x1bb436b82770dea 0x27041da86f90ac2 0x162a003c41b082a 0x26c15c811f0702)) (q (w 0x1c3420f80c50b26 0xb743ec83cd136e 0x1bc413b86f505be 0x106c20a89c1000e) (w 0x37406982d8800f 0x124c0a087f68017 0x148c23e8551114a 0xb7c19382dd0cae))) (q (q (w 0xb8416d87010cf2 0x26b2037c6d70446 0x152c111841f0b2a 0x1c3403786fd0a7a) (w 0x1be36b89a30a9a 0x2ae1e687710de1 0x1c3416f82dd00de 0x1c2436b89a30a9a)) (q (w 0xb74055406f800e 0x2fc3e640ab85be 0xeb429f83df0016 0xae408c411f87d6) (w 0x26dc192c0c505b7 0x2ac20f811f0de2 0x268c2a6870d0136 0x1be400387090dae)))))) (q (q (q (q (q (w 0x2c4e1400780de 0x163406082f90dda 0x1be06c80ee8017 0x2c037803905f5) (w 0x2e1d6858d13a6 0xb741e686f107d6 0x2a01cc0c105be 0xc94386400b8182)) (q (w 0x2c37887d9136e 0x1bd404d82df05ba 0x2e01c841f04ee 0x1bc44db80c51385) (w 0x30400583eb0dda 0x1e00386bf0017 0xcdc1fc831707b5 0x275a01cc9d3083a))) (q (q (w 0x1b5c00586bf015e 0x1d74386406f8e12 0x2c35f82230cae 0x1be03787090dae) (w 0x2ae062841f05b5 0xfac37889b7079a 0xb7432b870d00de 0x1afc111809b05be)) (q (w 0x1be38486d70016 0x26dc1e680ab0e19 0x26c16f82dd0fb2 0x25b204dc2770dea) (w 0x2bc3d540ab898e 0x26c378827d0f92 0x15cc36b80071356 0x1bc11189cd000e)))) (q (q (q (w 0x1eaa055c0ab0dae 0x1afc08fc0c107d6 0x1bc400386f90156 0x243c2b6409b8136) (w 0x2c35f8223139a 0x13442b080070dae 0xf7a003c06f0136 0x37c3e7400b8766)) (q (w 0x57424b406f8a8e 0x31406f89a88137 0x13442c8856c8157 0x10641dd42778aae) (w 0xb7e0bd826685b7 0x151c02a80570f79 0x1bb44dd80f2864b 0x2ae00380ab1356))) (q (q (w 0xc9e0a680b70495 0xf741ef831312b5 0x8bc12343818a86 0x8343cd4383829a) (w 0xee62a28262876b 0xc52244c53d093d 0x133e25084a30a86 0x15ce1a683f10655)) (q (w 0x16d615182a50f45 0x78431fc04302ad 0x7c40b646578902 0x16c20b6c493092e) (w 0x3f22d8c3b10176 0x1dac12d427984f2 0xb42d785728cf3 0x8f42b4823f0ace))))) (q (q (q (q (w 0x1b5e06b82608ae7 0xece29f83b30881 0xefa13cc279022d 0x179c49844418172) (w 0x15f415282a306ca 0xa1c2b446ed8b02 0x158c0e989748de3 0x158e2b48567069a)) (q (w 0x174406488d70289 0x1bf62f285e10b5a 0xa1c11e81d30ad5 0x97402883d08e03) (w 0xd8418547098192 0x1d7611886148617 0x18523b5c7d50c99 0x1e6e03a80790df6))) (q (q (w 0x1f423dec0df07c1 0x92413e83c10806 0x30c38547cd8182 0x1c2e2a0883c8187) (w 0x8b4385805d0f11 0x1f3e2a288748e17 0x18523eac22d10a9 0x1a223fbc0b7017a)) (q (w 0x1f44201840f0efa 0x14a4483869b0c9a 0x92413e85410d3e 0x107c1e7464d845a) (w 0x35c450483d8b1e 0x1fea326c0c10c9a 0x30447a47fb8806 0x193434a81250ffe)))) (q (q (q (w 0x1e363c683ce8c9b 0x220a43ac32501e5 0x10642b6487d8182 0x4ac094825c9107) (w 0x241e15088b69143 0x201e275853d100d 0xe0c1da8907059d 0x193433a8695024a)) (q (w 0x1ec42b749078532 0x11ec15084c7059e 0x494483868d116e 0x19d409681270d2a) (w 0xb3a3d8c2990c9a 0x22dc46382a1040e 0x19d414c87b10cda 0xd2c18d47b18c9a))) (q (q (w 0x1ec62cd87b0918f 0x241e270841f0b15 0x243e2a684270af9 0x3b403c80750c29) (w 0x97441288fc92b7 0x193433a812b0252 0xfac1ed48fd8182 0x1e6e3fb879a87b7)) (q (w 0x5dc3ff83830391 0x49410e84d50356 0x11c40a684830d2a 0xd43ae47f7895a) (w 0x5f40bb87ff048e 0x1a5409281ab0362 0x9141d887cc806b 0x165401a895b0d3e))))))) (q (q (q (q (q (q (w 0xbac16a82cd0182 0x31445b847d0542 0x12bc3fb868d1142 0x19d40968127043a) (w 0xd63d8869b0c9a 0xd40bec8fd0cd9 0x128c1b984ce806b 0xe0e1488382848b)) (q (w 0x6c40d580550f35 0x5341c183b50962 0x3b21c1c695024a 0xe0c0be44cf8182) (w 0x1ffc156885282fb 0x16321c1c985112e 0x4b4093847d05d6 0x13a20bec17d0d1a))) (q (q (w 0xc0c340464d8efe 0x1a4424b817d0d0a 0xd60968129006a 0x1daa096c2b30f81) (w 0x4ac01a8671024e 0x19b613e87b682fb 0x19c4093812b0481 0x2bc4154681806a)) (q (w 0x8f413e82d08d1b 0xa8401a8671024e 0x22ca348c12b116e 0x166c34d44f389e6) (w 0x22c2348c69102fa 0x1d761f78419109a 0x1414785ed0169 0x160db81b3001a)))) (q (q (q (w 0x116421381f90d3d 0x4940028109020a 0x9040be869b0d2a 0x19c4093812b047a) (w 0x363488675006a 0x25dc092c37508d1 0x185416d8357003a 0x2fc05c852f0ab2)) (q (w 0x9f43ae88790ae2 0x8f420c83ef0d2a 0x49c095800d0d12 0xd4338817d0d36) (w 0x6ce05c8614801b 0x340be859d0d35 0x41440a869e836f 0x1a6c00285930212))) (q (q (w 0x1a24340823d02fa 0x49c095800d036e 0x1e32002c0350ce2 0x31429a83d310ca) (w 0x109c2a2826104c6 0xd603c80f4801b 0xb5a084c39f08cd 0xfac342412784fa)) (q (w 0xc940d9417d800a 0x5f4078886701e6 0x16002868501be 0x3c20d9c0af0f39) (w 0x4ac094825d018a 0x2bc002867502fa 0xb8423740058d02 0x4ae170860c8253))))) (q (q (q (q (w 0x26720bec2e10c25 0x164440341b7875a 0xb8610f88f083f3 0x19fa074c54701d1) (w 0x304387446f882a 0xe0e2ca83828b23 0x275214ec5950539 0x15140bf45ed841a)) (q (w 0x1836196894282ff 0x128e2518527094d 0x4a193c231064d 0xb040bf40138762) (w 0xb0609e879c82ff 0x1f82253c46d0fd9 0x7ac137809d1202 0x9740c68241047a))) (q (q (w 0x140b282230fba 0x6340e6823c8c27 0x184e0b282230c26 0x88c30980250481) (w 0x5940c88251000e 0x231425c813d08da 0x13a631484e88c27 0x16bc0bec17d0a45)) (q (w 0xc1418180c704aa 0x1c1e683cf0eb6 0x90212ac00504a2 0x59412e46158286) (w 0x184630886228ce3 0x229a33ac3570ae9 0x1d4173467f82ca 0x4bc29b80370dde)))) (q (q (q (w 0x1a1618184928d03 0xe8c3d6468988da 0x2482348c3cd0636 0x5e40d646958e7e) (w 0x34c315469b80ea 0xc0c1e8469f81ba 0x31c115825c8ddf 0x82610483908e1f)) (q (w 0x3c23aec0bd12fd 0x262a3b5c0d3016e 0x229c390477f8182 0x47c1f580388f37) (w 0x5dc398879b0182 0x1ffc1da81a902ba 0x5439a872f0e26 0xa64117852b00f2))) (q (q (w 0x14dc060814b049e 0xfbc07a40398186 0xd606080348f37 0x196c32e88a70cc5) (w 0x1ede20787d08f63 0x1d243f0c4270ec5 0x1ec23f6c71d0e56 0x1f8439d47b18f6e)) (q (w 0x1fb43d887150e46 0x1ec6090845e8e77 0x1c7c3f0c40f071a 0x1cec335864b1226) (w 0x12bc28381870426 0x6a40d8859502ba 0x52c00887c10596 0x84e062829904fa)))))) (q (q (q (q (q (w 0x1d3c33387b70ea5 0x1cee13e82b90eee 0xa64061822d0426 0x540a5824f052e) (w 0x1ffc0fe811a8427 0x107419e83f907fa 0x84c01e83c106ba 0x14dc3e082cb0352)) (q (w 0xa5c14c80c30e76 0x30e00a814b049e 0x3b208dc4b11015 0xfac08d80390186) (w 0x1e40a58887006a 0x203201ac0c10022 0xe6197833b05c6 0x174061c21d0351))) (q (q (w 0x4cc29b82310072 0x15aa08dc2990496 0x33c01c414b881e 0x46c097829901aa) (w 0x84e060803501d6 0x84c1d880d505cd 0xd4060811b025e 0x1d4076411b81d6)) (q (w 0x4cc29b82138072 0x304193814d0496 0xb2e08d8299006a 0x4cc29b82310425) (w 0xa6401a80c10496 0xec434080ec8427 0xcf417d841d0782 0xc9e14c80c10666)))) (q (q (q (w 0xe239dc11b099d 0x1a0609780c10d02 0x269a3f6c2fb1019 0x143e2ca850f089e) (w 0xcb416a835b06a6 0xd5c1a8850e86b7 0x1fb4196835b0782 0x16c407d877705aa)) (q (w 0x69403a86810762 0xc9c3ff83b50e76 0x46c1658213025e 0x30414b82990522) (w 0x277207dc3eb006a 0x51c43981c3041a 0x46e06080fb049e 0x17dc03a80d501d9))) (q (q (w 0x21cc01a811b0392 0x51c124822f0462 0x3ee06080fb049e 0x196208dc1750351) (w 0x69407a417581a2 0x6bc0ee8680834b 0x7760a68299006a 0x772109c1a301e9)) (q (w 0x3ec109814d0026 0x46c0e441dd8182 0xe419e8075076a 0x4cc29b82311256) (w 0x92c14b82990522 0x3ec01a80c1049e 0x3040cc80f48073 0xb8a08dc03901f6))))) (q (q (q (q (w 0x14dc11883bf130e 0x3ec01a80c10492 0x77201ac039025e 0xe408d8035034a) (w 0x18da01ac0c101f6 0x191c00e80170042 0x46e09284628073 0x332092c3f30755)) (q (w 0x69612d8259009a 0x4e05d86fb0025 0x2ee029805707b9 0x14215842d0f45) (w 0x11741a2845883bb 0xb2e00288468427 0x1682193c0050f5d 0x140074357800a))) (q (q (w 0xd6e00285a4801f 0x169a1d5c0050b5d 0x142d643f3800a 0x168600285e48a1f) (w 0x17822d2c0050bcd 0x142d545a7800a 0x16b600285dc8b57 0x1c1a0dcc0050371)) (q (w 0x143d145af800a 0x82e002820a8b63 0x17aa2eec00511e5 0x1437645e1800a) (w 0x16d600285b48bcb 0x158a2b9c0050ae5 0x1437e4563800a 0x179e1c385b0800b)))) (q (q (q (w 0x176628785d902dd 0xc1427383f30c51 0x17ae3ab87d906d2 0x1922314c76504cd) (w 0x16ca340c71d071a 0x143c2e945b386ae 0x7432c45d3828a 0x1bb639a8021002e)) (q (w 0xc6a37dc3ab0655 0x1f7237ec38705fe 0x19d2383c169054a 0x4f4120467586aa) (w 0x13ce279897c8e77 0x1e8e06e80bb01dd 0x14dc29480df04c9 0xe0418b83dc8f5f))) (q (q (w 0x8fc01685d28703 0x8fc36a45d3847a 0x1fb62b4851b0a9a 0x1fde21682ff0799) (w 0x18223c9c35b0f25 0x139a403c4250842 0x2f444d480b83da 0xb7e2a282de901b)) (q (w 0x12a240ac13d0329 0x60c254482b82f6 0x12fc262856e908f 0x2196213875a909b) (w 0x21e615082b90ea6 0x199a44bc40f0ccd 0x2bc3e488a18512 0x88c12d80c501e2))))))))) (q (q (q (q (q (q (q (q (w 0x1d3c15082b10dce 0x22c616482c7109a 0xb2616382c91099 0xfbc39488790dd9) (w 0xcf419c833307d6 0x22de25584a090f3 0xb2616488790e9d 0xedc29c48799162)) (q (w 0x131411688f50a8a 0x12b424143b78986 0x654412825a8a73 0x92435b81370442) (w 0x81c06080fb049e 0xedc37382a107de 0xede16388790d9e 0x261c124899f1109))) (q (q (w 0xb1c1db88258182 0x1fc21dbc8790d9e 0x37c13348798a56 0x23c60b28258910b) (w 0x1b9c1f780fb0d6e 0x30412488f50442 0xedc3a382c70542 0x1d3a07dc2c7104a)) (q (w 0x88c47842c79142 0x23c63b686e6876f 0x3d2479c0d10101 0x1b3a053c0f3014e) (w 0x1cfa07dc0fb1162 0xb2407d48b18906 0xb26420832081f7 0x210247ec1650325)))) (q (q (q (w 0x12fc0ca8321026e 0x1c6c036838d0986 0x248603681949083 0x81c24381370e36) (w 0x87c01c84c3097e 0x250e199833d0672 0xf9c074883b0bed 0xbf418186e7126a)) (q (w 0xccc0c9831d02ca 0x1c6c036833d0672 0xbac42082f90e6a 0xe435b82071286) (w 0xccc19e8339043e 0x3cc06e85f681d3 0x3a439f483b814e 0x21064ac86e681d3))) (q (q (w 0x1b3a4a1c1650fe9 0x63409b813d10aa 0x2e42fb4959840e 0x1b9c0b2895892b7) (w 0x1adc2c3852b0a82 0x3a426284c101f6 0x38c0c2826292b3 0x25662ca895881c7)) (q (w 0x1b9c13083250309 0x122c0e1806311fa 0x3ec10380f30d6e 0xcf449a83eb01b2) (w 0x992192c3330672 0x213244ec263113a 0x25b60e1874f107e 0x25c60b288a70e35))))) (q (q (q (q (w 0x10c43c87cd107d 0x218429487d502b2 0x6fc4b886e7045a 0x11cc24580fb0386) (w 0x25643a986b701d2 0x38c1344325864a 0x57436b40e3845a 0x4f407d8207031a)) (q (w 0xc9436786b701d2 0x256605f879a90f3 0x1b3c09e88791081 0x1adc0748207064a) (w 0xf8c13240e9843a 0xf8e29e8586864b 0x9aa420c5a51261 0x1b440a4805900a))) (q (q (w 0xccc255871b0d2a 0x22c240ac33d0672 0x1b40ca8137027a 0x87c01c84bf040e) (w 0xcf4261821d0d6e 0x120243cc3330672 0x1c6a31fc4830c7e 0x205401c487990f2)) (q (w 0xce41998207043e 0x21e40748747067a 0x31c1e743338d6e 0x21e629e897c902b) (w 0x9a2199c21d0665 0x1d1c07d854501ae 0x9a619986cf01d2 0x24c07680b701f9)))) (q (q (q (w 0x70c08c811d0122 0x3ec19e8339038e 0x219c3b582e48123 0x1a6406c809107aa) (w 0x1b3a048c339062a 0x1b3a048c0910666 0x17c02b8333099e 0x15407640918122)) (q (w 0x127c0cf818300ba 0x130c0e184c10952 0x9a404880e90e8e 0x24619986cf0182) (w 0x100c207877d0e69 0x20fc333854d0ad2 0x14f4124875304fa 0x30404885290a56))) (q (q (w 0x1d1c0e183330d9e 0x174427409181d2 0x24e116877e80bb 0x20aa05bc80304b1) (w 0x3a626184c10a8a 0x97a07dc0bf12b5 0x75423d419f8796 0xd6c3cc426983a2)) (q (w 0x133e181898e8667 0x21da038c5b300e1 0x133a2d9c3090192 0x17442d3469982ca) (w 0x1e661f789868eff 0x612415c0d907b9 0xc5a0cec055033a 0x4f4481484f80c2)))))) (q (q (q (q (q (w 0x22c62a6856690ef 0x20ea498c1370485 0x1dac3ae85f700e6 0x47e201811e8ebb) (w 0x1a1241dc2fb0775 0xc5a4adc7570a3a 0xfc0ab497180b6 0x25de213899092eb)) (q (w 0x225e13e88970fa1 0x15f24bec2250479 0xf324bfc42909c6 0x261618183a50856) (w 0x125a310c5ab0c41 0x17a41c8498b864e 0x59c18488a48723 0x13142ce88828bd3))) (q (q (w 0x58c1f944c5897e 0xfc42b241638b4e 0xa042b348838a9e 0x17c18a498f8aa2) (w 0xce40bd80e904c2 0x2646176831a81d3 0x2666158829f0599 0x16763a7859d12d9)) (q (w 0xfca4cec0fd022d 0x6340c980c9004e 0x202c0f8825f0e1e 0x18242f1862709ce) (w 0xb52405c703096a 0xac4048899f8b3e 0x244150899e9347 0x269e060887e933f)))) (q (q (q (w 0x159c4b184cb0b61 0x167c16b827d0e36 0x8a40f8889b0e7e 0x97c2fb82210a3e) (w 0x31406780d504b6 0xdb421580c1134e 0x12d44cf875b0afe 0x1b9c2a680910e06)) (q (w 0x17da12fc59d1346 0x36407988670176 0x1ca41f6876b0872 0x9f44cb425f84be) (w 0x71c0df89988b3b 0x6fe12f84c50122 0x16d430483b70255 0x148c12a87f707e2))) (q (q (w 0x4f41de83a30e36 0x88c2a68703096a 0x95601680af0806 0x3d406780790bed) (w 0x95435b80f1130e 0x2bc0e9834d07de 0x15a43e48567047a 0x13143a782230a9a)) (q (w 0x6fc373825f0d9e 0x1b3c262874f1142 0x167c23141bf84be 0x22841f685690806) (w 0x15340df87290872 0x97c36784c50e9e 0xae44e541bf8e6a 0x1d4c39a85970982))))) (q (q (q (q (w 0x225c44441bf837e 0x9560df80910eb6 0x9543a7859b12d9 0x9560df8753084e) (w 0x1d1a12fc5170929 0x1b5c074815d099e 0x151419240e9878a 0x4641308059030a)) (q (w 0x70c15880d7023a 0x4ec0024119867a 0x169c06385ae830b 0x4f409c871b000a) (w 0x12d43e4823d005a 0x88c0df84270e06 0xc7a0e1c2a50546 0xbfc091832580da))) (q (q (w 0x12d42f284e708ba 0x1c6c34c81bf084e 0x16842d285cb0c5a 0x15344878813050e) (w 0x9f4169859b0e9e 0xa8415182a50386 0x1d4c2138091096a 0x70e12a86cf037e)) (q (w 0x4ec39f890d08ad 0x202c2f584ab0712 0xbf41b484a30e36 0x57c3ec8747018e) (w 0x1eec1db825b02ba 0x70c3ee875f0b06 0x130408c86e70446 0xce4228844f0e06)))) (q (q (q (w 0x1d4c21383c5067a 0x1adc12a86cf037e 0xac4074871a8233 0x2d2074c1bf084e) (w 0x74c1d385a70b76 0x153440985670ac6 0x1f2411e874f005a 0xb3416a827d0b36)) (q (w 0x12d415082a3054a 0x70e11181bf0122 0x166c3a384af0a19 0x1d6c3af874f0eae) (w 0x3a4373871b0386 0x109c04884bf0982 0x95436781bf0ea6 0x102c1c540e98232))) (q (q (w 0x3a404889888233 0x70e210832a81d3 0x15ca12ac0c907e5 0x16e405a438b8bc2) (w 0x5ac2d943a386ae 0x7bc0f9849487e3 0x2bc03189b4898b 0x2bc03c89b48ac7)) (q (w 0x8d40bc823f0bee 0x16ce13282610442 0xb40d2800f0b81 0x1f7411e804d013a) (w 0x3e11187c90eda 0x69605783eb01e1 0x3a439485b9847e 0x248c13286cf0442))))))) (q (q (q (q (q (q (w 0x3a439480df0a8e 0x6fc09086668b83 0x179408f84588bcb 0xfac3ae411f837e) (w 0x3a4394811f0c8e 0xbf40318948823f 0xfac1f080ef090e 0x1c6c26184bf075a)) (q (w 0x17960748729015e 0xa94105856311f9 0x150c3a987470546 0x1adc25a85e50a7e) (w 0xb2225ac0e90e52 0x1c6c25a838d00da 0x1adc0df84c3097e 0x4dc09e81390e7e))) (q (q (w 0x88c3e480d9047a 0x1704373811f0d9e 0x1adc07487290542 0x6fc22880348593) (w 0x151c2d941bf8592 0x3a439482a101be 0x12d60df86cf0592 0x17dc0ae80790351)) (q (w 0x31406e80d304ba 0x8f409b81a50122 0x12d437382230f92 0x1b3c16480e90e52) (w 0xfac1f04091837e 0x12ac39f40d3909e 0x1d1c09e85430942 0x1f741db823d02ba)))) (q (q (q (w 0x1ca426184c10446 0x200c2dc41a581d2 0x1b9c2e082b30ea6 0x2440748729034a) (w 0x6fe08f86cf0d6e 0x6fc06f81a50dcd 0x24407487290d6e 0x34a0d2c11f0d9e)) (q (w 0xce413087af02f6 0x1b9a069c2b10a8e 0x1ca438180d3001e 0x47c367809101d2) (w 0x37c478400f834a 0x3a4394800f018a 0x3e08f86cf0122 0x9f4163859b1099))) (q (q (w 0x3e08f86cf001e 0x150c19c87a3062d 0xeb41f583dd07be 0x3c0748729083e) (w 0x3f402d81168123 0xf7404880b901f6 0x1ca419e81c707d6 0x364007841f01d2)) (q (w 0x215a007c0e90e52 0x10b41e6809186d2 0x3a618583cc81a7 0xa9a07dc0510321) (w 0x6e42f7411f8be2 0x12920d2c1cd051e 0x249413241bf8302 0x7220e3c5250a96))))) (q (q (q (q (w 0x99c15482af0262 0x247a0e6c00f04ca 0xb40ca428f804a 0x12ec29142a9804a) (w 0x73c0ca42af897a 0x88c09c85cc858f 0x9bc2c042c9827a 0x11c4244430b8aaa)) (q (w 0x4a219cc4ab09d6 0xa044be41298c0a 0xcac2ed8170867b 0x230a0b8c2ff0606) (w 0x13443cf827d1262 0x3ee02580fa896b 0xf4402680470321 0xacc46d40fb81f6))) (q (q (w 0x4c413144bf8a82 0x18c0c944c18266 0x4e414282428987 0x16ce11383aa8ac7) (w 0x96c0b2857902f9 0x13ac1f1417d84ba 0x11c427588b68af3 0xacc2c445b98a7a)) (q (w 0x1644c645c18a82 0x173606388c880b3 0xeac01880290321 0x3c15645db8e1e) (w 0x72600781c8855b 0x1dda2f2c00f0f7d 0x3c32045eb801e 0x17c600787ee8bdf)))) (q (q (q (w 0x137a2fbc00f0ffd 0x3c42c44df801e 0x191e00788948c83 0x1ed2333c00f0f65) (w 0x3c43846b7801e 0x1b5e00788ac8d9f 0x5a373c00f1165 0x3c4184017801e)) (q (w 0x77e00781de8e07 0x7210bc00f042d 0x3c010401d801e 0xa5600782948043) (w 0x20d2102c00f0409 0x3c1c1471b801e 0xa76007829c8707 0xada394c00f1155))) (q (q (w 0x3c1b842b7801e 0xed600783b486e3 0x13ca39ac00f13b9 0x35c076400f801e) (w 0x2743c944f38dd6 0x16e4349473f8156 0x1d1e098868f0d42 0x17d23a7c0cf0c3d)) (q (w 0x167c32345f58aa2 0x1d7600b867a8ea7 0x98413280590239 0x16611680d70562) (w 0x18c2244c4eb0911 0x16ac146476b90f6 0xa644398702851b 0x5c01086308b57)))))) (q (q (q (q (q (w 0x8400e86328eef 0x88c38447a3802e 0x8400e875c8f67 0xb5c10a82ac8ebb) (w 0x4c43b547b585a2 0x7c09980150036 0x1e2429885888ed7 0x1eee2a080d70586)) (q (w 0x1ea43da82930769 0xdba3dac5930ce6 0x8430c47bf853a 0x164c3df47ef802e) (w 0x26923dfc29910e6 0x9e408e42c5858a 0x5b2046c0d5011a 0x146c11e416d9202))) (q (q (w 0x13842c542798ad2 0x202e04280948fff 0x722418c8430b61 0x8a15dc2bf0576) (w 0xafe00b8021003a 0x1fba16fc23505bd 0x743bb47ef803a 0x17340f7816e8eef)) (q (w 0x8542f5416f8e1e 0x1b5a41ac2d105ae 0x20d414d8293076a 0x20d60e9823c876b) (w 0xc721a2c3450635 0x1c143bc47fd8ffa 0x75414648438d96 0x13bc25041d583e6)))) (q (q (q (w 0x128604285f6851b 0xc6a27ac4f50a21 0x12c4241484d868e 0x33c318484f89a2) (w 0x21c603a862a90b3 0x21ce03c80750c3d 0x1d3a44ac1690929 0x1384251474f81aa)) (q (w 0x216606a8858912f 0x226e06a80cf0c55 0x1782444c27d1111 0x1332450c25d03de) (w 0x3a422b46218c42 0x22ae1cc846881d3 0x22b606880db0c39 0x22ce09781310355))) (q (q (w 0x1bea2f0c2870bc1 0x225a45bc309060e 0x1dfc0a2489785fa 0x230e18a84a88eff) (w 0x2326222844d0eed 0x77a164c13b0591 0xe3444941df83ee 0x161c1bf884483ef)) (q (w 0x16a444e48458aae 0x19b435445a984c6 0x1364156466d8486 0xb3c26c85ea8d53) (w 0x1aa43c848938ade 0x13dc43c41f983f2 0x13de373829b055a 0x1504159889f01c5))))) (q (q (q (q (w 0x7430e40e3845a 0x1c6a354c021002e 0x135c28a4879928e 0x13ac27688d889af) (w 0x236e26c81c8913f 0x120a314c5450c51 0x225a0ecc63f03b2 0x8944c5489782ba)) (q (w 0x2652478c51f044e 0xaec2f7491f8956 0x111422686a89247 0x24c6164823c924b) (w 0x8f24a4c04f0e7d 0x80c461496d8272 0xd62045c08f0116 0x7d40ce403d807a))) (q (q (w 0x1be1f5806e811f 0x21620cec22d1019 0x151449941f581ae 0x1c605580708407) (w 0x4b21acc0ab0f25 0x64046412d8b2a 0x23616e88b68033 0x71a045c1fd0115)) (q (w 0x240b741c78a62 0x5c6182817082df 0x5c200cc3370031 0x156c46d417185ba) (w 0x213a0fec5710aea 0xa841db42dd829a 0x2dc44b85828f27 0x99205bc4270fb2)))) (q (q (q (w 0x247a427c5270a6a 0x160a32bc4710cae 0x14d4270826b0542 0xbf406284a50946) (w 0x109c2a287d9079e 0x13e027835884d7 0x4d435084eb1115 0x4f433643598262)) (q (w 0x105420d87ee8cdb 0x222e01f83c290b3 0x99a44bc21105a5 0x151449181330262) (w 0x137417b8486916f 0xb440ef82d689bb 0x14e6238853883bf 0xafe20a841b057d))) (q (q (w 0x138425187651009 0x14643af857d0542 0x9ae2a2842704d6 0x1bde17482e50ded) (w 0x154a402c227047d 0x16822a9c42b074a 0x32461c27f050a 0x89411f400d8562)) (q (w 0x12a429a83b891b7 0x1d7c17e84e10542 0x15141e783d30f1a 0x138443183cc9267) (w 0x2da2c1c5830ebe 0xf4a05bc4270ebe 0x146064825d00a2 0xb8a379c13d0de5)))))))) (q (q (q (q (q (q (q (w 0x218e19f801d0042 0x249a17bc2f905ee 0xf4c3c685af06d2 0xf3c0f9875e924f) (w 0x123c6c9270f1a 0x1b5a493c13d0272 0x25f614d82930e36 0x9440038223124d)) (q (w 0x1f8e11187e2924f 0x262e20a841b0eb9 0xf324c6c3a5079d 0xe943c689499292) (w 0xe8a4cac0ab0856 0xb411e43a38156 0xe9c40a49978746 0x1174203890a902b))) (q (q (w 0xe9c1e7490b8426 0x1f4a4ccc3a30e7e 0x57c3ee499f820a 0x267c48549a3854a) (w 0x109c3c680c907e6 0x1e3605880b30446 0x196216fc0d105bd 0x25a4cfc0b9017e)) (q (w 0x7bc2d240978106 0x1c3c2e6881502fa 0xb0416483a7018e 0x1e743e481d10446) (w 0x235e06488d682fb 0xb6a0bec22302fa 0x8419f82e705c6 0x11bc1cc801d002e)))) (q (q (q (w 0xfbc20c84690236 0x131c37942db8b32 0x10664bc856d0e5e 0x19b436c80af0f59) (w 0x1fdc07d86fa8adb 0x89c01782ed132a 0x1f4c36c82430a42 0x90a2ccc0ab027a)) (q (w 0x1a3609e86d90d1a 0x143a379c68b056d 0x5f437dc0b10166 0x1ccc32f827f1186) (w 0x1eb64d1822311ae 0x1cbc4cac4d1123d 0x1eb411e87d3026e 0x88c2cd83b50d5e))) (q (q (w 0x1a2c05586f30dbe 0x1b1a379c2db0e72 0x230a379c6f305b6 0x88c3e946fb8df6) (w 0x230e13e87d28f5b 0x17724d3c0b30c29 0x1e1a4d4c243044e 0x241c26749ab81ae)) (q (w 0x26be3ff8832935b 0x162a0fcc4f703f1 0x2164222877b0f4a 0xae4278895d0fde) (w 0x220420a869489ef 0x1a564ae85570ef6 0x3c16285411191 0xc523d2c2b90dce))))) (q (q (q (q (w 0x4c409a84a906f2 0x155c2c281f90036 0x195a0fcc53d09d6 0x211a1bcc4d10956) (w 0x14b41ba83730032 0x13642b785110a4a 0xadc16985eb056a 0x14dc131401989da)) (q (w 0x14741e646578a52 0x232635083b4908f 0xb4c45288790e85 0xedc12e82a10796) (w 0xadc375822302ca 0x26c635d86a10e96 0x111449286990f45 0x1b9c3d282c5083e))) (q (q (w 0x1e8a3d2c2b909e2 0x1054263813d1206 0x1e943bd88eb0d2a 0x13dc15c84f112ba) (w 0x1a3c13e856c8f4b 0x10541d782770ef6 0x25743d2866f067e 0x22ca492c2b909e2)) (q (w 0x11143b7858b09f2 0x8741da833f082a 0xae44ae84f1124a 0x24961c489908edf) (w 0x1d740e484450589 0xa6414d82930ce6 0x116a162c2b909e2 0x13842ff858b05e6)))) (q (q (q (w 0xfc446288a70bb6 0x594481813f08f2 0x4fe2368251000e 0x13dc09f80e30c61) (w 0x8400b81210f7e 0x743d1875d067e 0x105415f84c70072 0x23ac17086950806)) (q (w 0x7e427882c50ef6 0xe615c83c512ba 0x1aec0b288a70e3d 0x38e36a829906de) (w 0x1c7a09fc147048d 0x22940cf8165099e 0x14c409f86bb02ca 0x17ac15582b5052a))) (q (q (w 0xa6435080e30542 0xe3419240e38daa 0x121a0cfc9410c96 0x67c2f5815112be) (w 0x14b429882dd0d76 0x13443cf88810606 0x1a8407187430e3e 0x4fa071c6d50532)) (q (w 0xdbc44985eb0a62 0x1c0a09fc299043a 0x227a0cfc6a108e6 0x21e428684150836) (w 0x1d0c26884ab0f3e 0xa64071874b033e 0xe436a86a1027e 0x20dc43c815881c7)))))) (q (q (q (q (q (w 0x1fe411689390fe2 0x3a09fc299027e 0x1cc2007c29b055a 0x1b1c357872f10ee) (w 0x15b4297841882b3 0xf0417586c0833f 0x15c42ba852f098e 0x19b4057819f04fa)) (q (w 0x1e7446b86fa833f 0x77a123c2231346 0x1a2c4be429592fa 0xaac43c82d68557) (w 0x2bc25a42ab8d16 0x25d41e042ad8782 0x1c6c27a42b5890e 0x2112149c2930dce))) (q (q (w 0xa7420a86ed123a 0x257434582990f06 0xafe3458702853b 0x7f2162c68b0769) (w 0xae427841fd8dce 0x105420d86ec85bb 0x1066483883285e7 0x130a08dc3ef0235)) (q (w 0x9a4476445b840e 0x129c3e9890305da 0x277a176c46d027a 0x84437344798726) (w 0x13c615185a0896b 0x1e9227ac66f09ed 0x14361e281f90d26 0x1d5c0f8890509d1)))) (q (q (q (w 0x17741f98689114e 0x90c29080a1005e 0x131c475827d0fa6 0x17a4253847b0696) (w 0x15dc4de846d027a 0x28434787a48143 0xf140fc84f50a1a 0xe414e86c68143)) (q (w 0x95c3af40a18142 0x7e626787630eae 0xf1435586bb1036 0x13a630986af053b) (w 0x1d2c160878d0cc5 0x2ac38b86b30e8a 0xe241c3832a89eb 0x3fc083855308ae))) (q (q (w 0xb41d583f31216 0x205405587c9047a 0x18e207fc22300a2 0x116400c8121043e) (w 0x9f40ef840310b2 0x1ad4337865101fe 0xf1435586bb1036 0x11641c48806820f)) (q (w 0x2cc082845f07e6 0x77c33584030162 0xaa2082c27d0e3e 0x20540d2c3a3034a) (w 0x109c4d182470616 0x143611188d70156 0x23dc28686a10209 0x4f416087d311ae))))) (q (q (q (q (w 0x88c2b084f5020e 0x1bcc39841058156 0x41611b84e9020a 0x14841d284e305d9) (w 0x1a92083c7570d12 0x13d633784e9856e 0x1b6a286c2b70dd5 0x109c083856d856e)) (q (w 0x176e4de85610a1a 0x1a843418427020d 0x158427a89bd0bb6 0x176e15b86e289eb) (w 0x1ddc1c6863d0031 0x100c20a841b08ae 0xadc2cc827d03be 0x13a409e88f70bb6))) (q (q (w 0x13d42b6850d084e 0x19dc006869283bf 0x13d40ef81310d42 0xcac2d982ec801b) (w 0x41c1a582f10856 0x1cc40ac84a70bd2 0xbcc39c86f306be 0x1ccc3578713033e)) (q (w 0x1584082800d0dea 0x612006c2370142 0x3fc123830b050a 0x88c4d188150cc2) (w 0x3fe21386f90e7a 0x57406288a30ebd 0x109c26787630eae 0x3fc15b86e0820b)))) (q (q (q (w 0x1a3c38a86b10e86 0x36050800d0e5e 0x1b54071813f0dd5 0x21f435140ff8d42) (w 0x21f436141078cde 0xa5209fc67f0d06 0xa6c01941598ce6 0x18ec10f80870032)) (q (w 0x115c3ae8385071a 0x56420184150836 0x16ac21386730d96 0x28407f8107027e) (w 0x16ac36140a1801a 0xada050c00d0142 0x2842d586bd0ce6 0xafc36340a1801a))) (q (q (w 0x117a050c0a1001a 0x1c0a07fc389081a 0x3405086c90d1e 0x19bc27b86ba801b) (w 0x155c2c2876e8143 0x4fe11b8038820f 0x18dc10f80870065 0xa4c18189d8810f)) (q (w 0xbac17b86ab02b3 0xa641bc82b50d66 0x14b429785590536 0x19bc26889790f3e) (w 0x6414e86b2830b 0x87c1cb86a50526 0x11640908639056e 0x109c0c2840310b2))))))) (q (q (q (q (q (q (w 0x19bc32880a10aee 0x1c7a00cc00d09a2 0x1d2c17582f702b2 0xa6c14c8379056a) (w 0x1a84296852f0ab2 0x134413b89790f3e 0x41e20f81068143 0x21e428a84ab1361)) (q (w 0x41c35088d90526 0x28420d841509a2 0xe601c86d4820f 0x116422f8385020e) (w 0x1dba083c0a10806 0x566268879106f2 0x227c16987930e95 0xe5c288850d0526))) (q (q (w 0x2364090864b1252 0x13440ac86a10cd6 0x41c050841b082a 0x5440e440398072) (w 0x251c43c87f9126e 0x1a8407182990dd6 0xe601c8237027e 0x235c40a82a31261)) (q (w 0x130433b40a18446 0xdd441441078526 0xbdc050810706ee 0x134448889b3055a) (w 0x15642ad852f0a4a 0x1604150879f04fa 0xe421389790a96 0x1b0c38289d88143)))) (q (q (q (w 0xad438d82eb0a22 0xa6414d83790ce6 0x14bc296879f09a2 0x138405089790ab6) (w 0x109c4bc854b0afa 0x223c37340a18072 0xcfc0908086820f 0x7c00a801b0c9e)) (q (w 0x106c20a829b020e 0x193c0908636810f 0x21e400f80150036 0x15f42708511043e) (w 0x134404388810a96 0x7940194087884e 0xe1404341078132 0x284201845908ae))) (q (q (w 0x3400c8039084e 0x64155800c8033 0x660448032801b 0x22ea019c8150745) (w 0x3041e0403981ae 0x12641818712810f 0x30406b85f08113 0x362cd800c8143)) (q (w 0x26a436c413f88a2 0xdc20acc13d0fa6 0x1cc0764185837a 0x15f40f984e6833f) (w 0x77e28c875f037b 0x61615881850bdd 0x17e20f2c79501d9 0x12e4326424786ae))))) (q (q (q (q (w 0x5a428e83a50d0a 0x1d2a13bc4cf0eae 0x7f214ac59b0ede 0xd6414ec51309de) (w 0xaae10e859b095e 0x9dc15582950d95 0x84c1c283870806 0x9de09f845d08b2)) (q (w 0x12bc090876f0c95 0x3b40d583a300f6 0x2bc0ae8137005a 0x88c3e487dd047a) (w 0xb5415082d704fa 0x38c09f821d0b36 0xa8433c80c50192 0xd4055827705aa))) (q (q (w 0x8742cd881508a2 0x1a4c1da40e3827e 0xe14201829c84ef 0xa562cd845d08b2) (w 0x12bc05b82a105a9 0x166c07181f904ee 0x1dba071c13f043a 0x166c09f88c90b36)) (q (w 0x38c34183b484ef 0x1ea2071c13f0b36 0x193c09086370436 0x7c00a801b0d42) (w 0x19cc1da429d876a 0x12bc1ac82948557 0x166c10e829d04ee 0xb40274295827e)))) (q (q (q (w 0x8fc11e83cd013a 0xa84401875f0f86 0xa5416b82d504fa 0x4fc10e859b01c6) (w 0x114401a859b0556 0x265c3e4404f827e 0x956063825481c7 0x9dc25783590769)) (q (w 0x13c213813f0b36 0xd43da86d484ef 0x109c09f845104ee 0x1a243a2404f809e) (w 0x7c44b7413f8972 0x4fc34488a70bc6 0xc6c01482f4827f 0x17ec4034277863e))) (q (q (w 0x88c071429584ee 0x9c014847e81c7 0x3616d800c8053 0x34027859b0589) (w 0x234c377400d85b6 0xa7605c8870809f 0xaae41982570931 0xab6295853512ad)) (q (w 0x1f4a15ac09d0745 0x117215fc73b0df6 0x1602162c38d0242 0x722176c5550546) (w 0x157c101849f09b6 0x1ca41f1852d0aba 0x80e159859509d6 0xbce39e813d11ed)))))) (q (q (q (q (q (w 0xd6625d84b90929 0x58a1b8c4ed1171 0x15443ee816382be 0xd3e1a7807e86ef) (w 0xde64b58363108d 0xed61f08449062d 0x103626c829b0ae9 0x1a1a23fc4310b81)) (q (w 0x151c3de4495801a 0xdcc00e8316894f 0xa6e14d85ea8983 0x16e226dc2b10f15) (w 0xeea030c33900c2 0x25b2273c2f7082e 0x14dc4e944e9850e 0x13be090894c89db))) (q (q (w 0xcaa019c0331331 0x9d424d44f5880a 0xb440ed81c90fe6 0x5fe159817f05aa) (w 0x215a0edc2330e35 0x1e437b449b883e 0xb7c0bd81ad0d36 0x13de00686c485bf)) (q (w 0x1262286c21d1165 0xd12296c303135a 0x215433943458692 0x118c1a9833e8693) (w 0x100c2b5455188ce 0x4bc24143c38786 0x95c3b14483826a 0x15342a7813e8ab3)))) (q (q (q (w 0xed4037455b8916 0xfac1d6854701be 0xbac23b83c280df 0xf0e4b58966876b) (w 0x121a2afc449067d 0x15b609a812f09a2 0x9722bac3670b61 0xfcc0a2816b122e)) (q (w 0x1a5c33e85a70ba2 0xcdc1be899c82d7 0x6c00f83d9062e 0x110c2af41c5838a) (w 0xf740e283de866f 0xa2434e84dd066e 0x3c401180af047e 0x4bc00d8015003e))) (q (q (w 0x88c1f583ad026a 0xb1434541358916 0xf7431b841f0872 0x260401181c500f6) (w 0x184c33780f30c3a 0xfac1d681350c36 0x6c00f80150916 0x5400f862f0ee6)) (q (w 0x203c01141358036 0x7c07881c5815e 0x5aa19bc01b002a 0x1fa438088e50162) (w 0x269c144840f0f92 0x229c0b4864f0446 0xcdc1f7868b0c3a 0x6c00a801f0c26))))) (q (q (q (q (w 0x5ae006869d0446 0x71219bc2890045 0x71600d8015003e 0x168428b84c506ed) (w 0x1c0447285690ba6 0x143c1118697081e 0xa243e480b10166 0x21fc34543778cfa)) (q (w 0x5400f802306ee 0x88c34e81c50036 0x5ae00683f102d6 0xe9c2bd85e10ae5) (w 0x1bbc41983d30a32 0xfc40b4861d0606 0x3434e825b04ba 0x19f400d8015003e))) (q (q (w 0x5ac06282230d2e 0xdcc18b4135826a 0xac40fa826082d3 0x5400f81350c62) (w 0x19ca09ac1310036 0x4d41a441c5915e 0x30a09ac12f0266 0xb52061c131025e)) (q (w 0x18dc1508595043e 0x30c30c806d076e 0x5400f831f00c6 0x1a0c18083870036) (w 0x4cc1a4876b026a 0x145c4bf40c3825e 0x138c34183010926 0x30e09a80c30d42)))) (q (q (q (w 0x10b4317877307b9 0x6c00a801f083e 0x10dc1d9855083eb 0x10fc4d7434987da) (w 0x19ec0b580c50572 0x165c1a4868710aa 0x1a2c09781330ed6 0x7c00a83010186)) (q (w 0x4d41af8683062e 0x1a72099c48b0036 0x34216816b90ae 0xb6c0fa816a8603) (w 0x138c180862f07da 0x1a2c18b81330d42 0x6c00a801f0186 0x30e09a835f0916))) (q (q (w 0x118a099c35308c5 0x104c19f41358826 0x3643dc416b882e 0xfac1ee41f587da) (w 0xc5e1f483be8603 0xcfe1d288830799 0x1f4a1a4c51907a1 0xe6c46c435f8fae)) (q (w 0xe3438f4377872a 0x16dc07b810b069e 0x117c1a3832b0b8a 0x153c472870d0ea2) (w 0x15ac13c81d30ad2 0xa243f680b10166 0xe56212840f046e 0x13cc0ae84c30d75)))))))))) (q (q (q (w 0x234406b826113a2 0x201c1f987b30dd6 0x1c21cdc70d0ea2 0x125c0c983090606) (w 0x1c343a886bb064e 0x12c40d843098e96 0x24a448f830900f6 0x23941cd84c90e86)) (q (w 0x4dc2b485190a2e 0x15ac263827903a6 0xa243f680b10166 0x484325840f046e) (w 0x24043774309872a 0x1c3423985d30e3e 0x20c21cac74b0312 0x1d641ca87430992))) (q (w 0x239438687510e96 0x153c28c85170a36 0x15ac13c81d30ad2 0x8dc14487ed0162) (w 0x39b881e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1182075622925584638699248678375628351238979588),(3,1491011),(5,9076798003793396162710),(6,2072663),(7,1148557009710719138),(9,118759403888787),(11,119860593524869),(12,62871780490838325591376017),(14,119860593524871),(16,119860593524883),(17,80273342496796),(20,59380405968901),(25,3468379714419549061124),(26,15033868457),(28,1499302),(30,13221855373),(32,120960776290437),(39,3800421132488084480022),(40,423386197420032007),(44,122058073088168),(46,14496882823),(48,140203236565127),(55,126458267099270),(56,2656412220204165152772),(64,14496743571),(67,120960373522613),(68,8264636797612181872678),(69,9076838540038198648975),(70,262474421489161483201370275844),(71,126455716831369),(72,572025878461669447),(73,1026921332502495364),(75,936828446482432135),(77,91816133935174),(80,135252212621474),(83,14496718984),(84,123709823844560),(85,67),(91,70126220505421030774784055),(93,999917878961578119),(97,1335399),(105,572025877991931983),(113,2213857015963588902918),(116,6612318099878378303702498200322054),(125,391858250309730311),(127,436891499951816733),(130,6752080344761731047497),(131,7674764372902818226318),(132,1153045214564909201),(140,563003284902903825),(141,140752589652175),(143,1765480327390117934),(146,1801492083522560018),(147,17181311037),(148,262474119626695511910847709250),(149,218259904036963),(150,17114259625),(153,9445746397715736699085),(154,1153045214564933848),(159,38217860717472568246997265673957744706),(162,10773348923201055662084),(165,563009333559263261),(171,810742502202318980),(172,30528181174660752589791238),(173,1026919682631049348),(177,2150098843603716459575852614696964),(180,126457864577158),(181,123709890871459),(182,88859848212345678522023959),(183,10847144930335655264275),(184,2150158273491089243907087965470759),(186,8264965586775809491040),(190,2576128489248662452534512252690452),(191,9445881511752878186658),(193,819750800968704134),(194,8523242539399945306257),(195,1035927981531652230),(206,125906363785349),(207,82473305383047),(210,20605184021130399021559871264281214982),(217,81917307691044),(219,136904097587350),(220,1806001728584532012),(222,110621398517228527652814911),(223,74357498236005667501957255),(225,1010191112170186332089059213378),(226,1335348),(227,1130504121851306078),(228,102266259734690),(230,1107986125593870486),(234,274855635860932423614562992156),(236,71335183677961894102442152),(237,100617327878306),(238,2576128491667288936085707345477676),(239,13503588675189469765710),(242,82472499314716),(250,15101255878),(251,436889300593090577),(252,4685936917166730846263),(254,1153060607593136290),(256,1108016912255041711),(257,9408947490659056935074),(258,140749636386961),(260,831924723608170158329017245737),(261,3910970979345934680080),(265,53332622811168),(267,102266460979345),(290,71939646596776409890603142),(291,1463706163987136516),(298,14647106643980540108804),(303,67627347927078),(304,104465886920854),(308,55531914371117),(309,70126220757660545743331415),(315,11953940563712092479558),(316,563000534983155748),(326,9076843046387410395302),(327,22542538678277),(329,77380587570801439376122018),(330,17614299425299583302691257629165535298),(333,139101040255138),(334,9371707179704289099902),(340,26391030702085),(341,4058747614811174461495),(342,70126220825223339737153670),(343,7181320242),(346,126113435359428612),(347,16980041890),(349,105015642783906),(351,2150185501824244315472405742198790),(352,454893802491289620),(354,436900845800628241),(355,490917101146767368),(356,21103644531929143198848045331077283846),(357,314470321470415540720478142508),(364,80273342496835),(365,2072801),(366,17181958351),(367,8560329682331811217570),(368,17114300561),(369,887298196832829572),(370,896305396087570564),(371,950348591616016516),(372,124804368744580),(374,69825297080375),(377,125351506649129),(378,1459221259950268420),(379,125908712800453),(381,125358017388676),(384,122060220711062),(388,42205990974791091822793644889946325021),(389,69825297096763),(390,12027736550504854511622),(392,999917878962151559),(394,117661570228358),(395,1121514518809706644),(402,360328107062009873),(403,2150190453584585897409895756611588),(405,15053020595190753755202),(407,923326993851793540),(409,3173137230899041058820),(410,932334193106534532),(411,5387052824449413259317),(412,140203236565190),(413,986377388634980484),(414,68723436593188),(415,563009333156831302),(418,51132458672198),(420,67625804152854),(423,9887945740058032709636),(427,1751936540138848260),(428,7181492262),(429,1769950938648330244),(431,4612140932571314167849),(437,38387453479846891496267846),(439,140750240579753),(440,9076843046387611984070),(443,9371959419221404950654),(444,463918595811434566),(448,549710667369995814319500083332),(449,17114243234),(453,94295812969522609358311713080224275525216212688715782),(456,262472305868950137102397882384),(458,23203903390052645444961634812211101672884083720210),(461,42207654238841737902792691190159777821),(465,126112335646474244),(469,1842008532686258180),(474,65287455058441276850929701),(475,463904850171043881),(476,1040435979809603750),(481,463924642991120452),(493,1108007568553951430),(494,999917878962077846),(497,9445881521099197178046),(504,56630687752199),(505,1787965337157812228),(512,120411020026004),(515,572010485097168925),(518,140754468700333),(524,633902376145341804362129260566),(544,118761350267027),(557,97315973308454),(567,140754468692184),(570,4501496501875354517541),(572,140752589619407),(575,9445881521098324664503),(577,129757943210147),(580,1148545463832297670),(586,16980295843),(589,122604070346862),(590,131404995559591),(592,851279846248161423),(593,1071984270166769830),(595,972895731106496695),(602,139100905939106),(607,140204712902839),(608,1035947775090065607),(610,56631426015279),(614,1639370194458083372),(615,463922444504735782),(619,9445872504002324308144),(621,118209782366358),(623,77380550686333686760734924),(627,69219305189674169667272909),(628,562979093835259945),(630,118761014583444),(631,563003286043729937),(632,122106193731488467680346156),(633,1143995678340399158),(634,1010196854899879905402200621122),(635,139102583685172),(646,15570641059),(647,1823994134176776196),(662,77380661150554418940813350),(665,69218973049151613246545970),(668,1062976521021759652),(681,572007736318550042),(684,31133308234815862628343847),(685,2535605764839689495776675809009730),(689,238715522013962260),(694,139103590449315),(697,170161456337575601869779096912309474443270),(698,2150170653798176453410861072367660),(700,1153061709118496958),(705,609136323133165828765366542398),(706,1153061709118496990),(709,1153061708313116862),(710,14430011573),(712,8117540269468389785732),(718,103913848496181),(720,1819512527466643500),(721,12617965744),(722,1842030525603495980),(723,1783483730447679532),(724,633899657538379061644565561512),(726,1769972931565568044),(727,119989355976491107170304004),(728,262470492037476332793191841836),(730,2576128490155799620174094440783916),(731,3350797),(732,140203236565158),(733,3252501),(737,3350807),(738,3350811),(741,3318049),(742,47832917008403),(743,3219749),(745,2028404386586195586886435954900998),(747,3252519),(748,252559716987521837668862312452),(751,14352044320389790793794),(753,14499618272979467206722),(754,9445746394416664862917),(755,17614238560735380151456110419145769004),(757,12819202210),(758,1153049059701104804),(762,563003834994483255),(763,103915996954786),(765,3252549),(766,3318085),(769,3252551),(770,14942340130748496445506),(771,1824007332880343058),(772,14610298737421724516418),(773,1787978535861379090),(774,138553499295951),(776,2990417),(777,463926290647785513),(778,454892702778163205),(779,80273342496875),(781,1026900988382969956),(782,80273342496840),(783,1134987379439861884),(784,32947139744644019507281964),(788,8781695141205171814550),(789,1143994578694602878),(791,963850593599782998),(792,819735405523927094),(793,1035908187637710950),(795,657604719426961424),(799,71335183677961894102401192),(800,17181409442),(803,140749770760354),(811,116011228913830),(812,1008886589873487968),(819,105015844151461),(824,463901001544704022),(826,1153060606586691772),(829,810728206269186100),(831,3800484190580187258921),(832,1134986279256858705),(834,495452590436966473),(838,8117540225481078906921),(840,66496380738436621734060102),(844,3800452665382795665449),(847,1144032512986611838),(852,119860593524808),(859,1148522920622260386),(871,140750106321058),(875,140749300924578),(876,454900949786730537),(883,139100905914530),(886,1008926177124515936),(887,463918595878494230),(888,563017029805056045),(893,262463237855265752723526688774),(894,436896997912944708),(895,92368977051688),(896,563000534513369133),(898,1035926876180766772),(899,572013781216305199),(900,391858251249369095),(901,140200014946439),(903,47832447107091),(909,12483698850),(916,140203236139170),(922,103365905580194),(925,454892702778335252),(927,243207025671061508),(931,89618654216292),(935,138548599619708),(937,123707340529826),(939,463922444504809545),(940,463924093772251215),(941,69827377741886),(942,981897982156111924),(944,9408812373322977894598),(945,463922444504735766),(946,1071984270166614182),(947,824251100920053800),(948,1013432525396541492),(950,34088551882774),(952,2089175),(953,10134519894),(954,1153060609405583580),(956,60480052568134),(958,123709823795381),(959,262473513614020486333089488900),(960,119308286689320),(962,14563409992),(963,140200014823574),(964,140200014921878),(967,1107986125593690175),(970,9999646748),(971,135802303979668),(972,15100706951),(973,15100706952),(974,30240126828564),(976,139647976980532),(979,12617949331),(980,17181958320),(981,120960776331412),(982,454896551404675113),(983,118211661512887),(984,436899746758762513),(987,572025878662840349),(989,140754602934455),(992,17181425833),(994,14429905059),(995,563017030140600349),(996,32989040254996),(997,121504424476732),(998,7748515316002725027965),(999,127005875388591),(1000,69827377725500),(1001,454896551270432809),(1002,12282405028),(1004,572010484829143110),(1005,274854729019115366590001463342),(1006,34088551882790),(1007,9445881522749001547998),(1008,563003284634443793),(1009,91812912341014),(1010,454892702644117542),(1011,115461875015701),(1012,32989040255012),(1013,103912238432364),(1014,9371756706103030153236),(1015,981897982156013608),(1016,103366241173637),(1017,1148555905367113890),(1018,30240126844950),(1019,572004986935435337),(1021,130306959974522),(1022,70126147164337931746328584),(1023,1153061707239112815),(1024,99517749108884),(1025,69825297104947),(1026,32988905766931),(1027,119687567288493311217205314),(1028,391851654179504150),(1029,792729751416569992),(1030,125906229543045),(1032,572010485164728400),(1033,572025878662783005),(1034,51682885427219),(1035,122058542530583),(1036,120960373522453),(1038,1126035161940942995),(1039,810716658913746996),(1040,8523368657784919343254),(1041,10067542025),(1042,14497054901),(1043,67626274054214),(1045,122060287959238),(1046,118761685811348),(1047,1026924081684324520),(1049,495452589698629654),(1050,490925348289396781),(1052,9482563306524796657800),(1053,8412706208290927378564),(1054,631424986976139899957829845014),(1055,103915996954748),(1056,33551602663459632861003820),(1057,8486312982319238668340),(1060,56630419439654),(1061,495452588557656105),(1062,490934695480574020),(1063,124807321936022),(1064,118759403626629),(1065,17181425839),(1066,12148162724),(1067,69827377872990),(1068,1139532215585407016),(1069,1153045214564909263),(1070,1153045214162247888),(1071,1153045214162247887),(1072,74357424264358147099336872),(1073,981897982156251268),(1074,572025878663061566),(1075,14496743557),(1076,972892978166177925),(1077,16577659013),(1078,990910675210543237),(1079,12617949362),(1081,1135000024628928636),(1082,972895729294164103),(1084,9445872502351714459810),(1085,140200014921894),(1086,140754468380834),(1087,15100723348),(1088,1153060609606852796),(1090,1108003718115508390),(1091,124806717800596),(1092,11811676221),(1093,990910678431998085),(1094,8302021240249378193558),(1096,69827377856604),(1098,495452590436704303),(1099,140750240579759),(1100,999903582626168977),(1101,139648111247486),(1102,74357424264358147099312296),(1104,311992928758700120052307689494),(1106,56631627399206),(1107,463926292795432998),(1108,140200014946454),(1109,1153045214430691533),(1110,100615448461384),(1112,69827377856572),(1114,138551150149807),(1115,127005875339414),(1117,12282282134),(1118,14497013908),(1119,69827377872958),(1120,17114259637),(1121,851235858467405865),(1123,490936345016475718),(1125,135252212596886),(1126,1026918033095172228),(1127,17114833111),(1128,12818825270),(1130,463924642386993193),(1131,391843407506776071),(1132,1144034165945630846),(1133,32989308690452),(1134,140754602655920),(1135,16912310332),(1136,972895730905170070),(1137,68725651243067),(1138,68725651234845),(1139,963839046244343894),(1140,69827176046639),(1143,90712461066248),(1144,2150190454793806905467598824349700),(1145,14497013907),(1146,103366375415956),(1148,110621398517228526578941998),(1149,247725470584791078),(1150,463901001410486280),(1151,68725651152941),(1152,56631425687559),(1156,454917440850272261),(1158,55531578957860),(1159,572025879535558743),(1160,8523702366),(1161,17248010364),(1162,1153061707843354814),(1163,56631627014151),(1164,436892599463755784),(1165,108312969494662),(1167,129757876101284),(1168,328789163828871185),(1169,1040432130780577942),(1170,454916893846347846),(1171,17614035657403322253988199937570127876),(1172,139649856028688),(1173,9298167939327409668244),(1174,17248010268),(1175,269902968788186869195566759980),(1177,69822218338743175975985174),(1178,981902380337037398),(1181,1108007568553853078),(1182,56631627382820),(1183,563017029805285453),(1185,463901001746030614),(1186,1143983031003447356),(1188,28412966863737468869582852),(1189,7969939277133034078216),(1191,122408425186410819356295234),(1192,436900846203641888),(1193,136903963369620),(1194,121504558719084),(1196,15100608645),(1197,495452590168531017),(1200,756673463385301032),(1201,563005485335814217),(1202,130307430326404),(1204,463901001544548359),(1208,126457663250575),(1209,68725651431484),(1211,55313042283370591749333065),(1212,1153060609606852828),(1213,9076798002144061571255),(1215,572024229798355023),(1217,14496702599),(1218,572013783632502857),(1219,14496727175),(1220,2089136),(1221,1139532215585505332),(1222,51683154124822),(1223,68726724976693),(1225,103912372674652),(1226,139103724937380),(1229,9224480049372071608498),(1231,123155302629472),(1232,8117513251720191443078),(1233,571987392802971689),(1234,1153061707239112879),(1235,454892702778236933),(1237,17114259622),(1244,75321446023236),(1247,1153061707440578750),(1250,17181958313),(1255,9076770979996205965462),(1257,118761350340756),(1261,562980193548083220)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2507515,get4 s2507515 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2507515 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7a1d9c4c7123d 0x1d2c19384970606 0x1aec09e87430766 0x15a428b870d0ea2) (w 0xece2b581d3026e 0x132404683090799 0x1d2c1ca839b0e86 0x146428b851b0ea2)) (q (w 0x15ac0e985690a9e 0x2bc05980b10766 0x239413c82370fda 0x3a2046c40f0512) (w 0x182440386010dfa 0x1bac38483f306b6 0x11dc26484af05be 0x4dc38687510d42))) (q (q (w 0x14e43a140e98916 0x2c41d9808d01d2 0x153c09b84c70166 0x15ac3f6851b0a32) (w 0xa24472856904f2 0x3c2046c237081e 0x102c22f40e99136 0xc3c1b842df8712)) (q (w 0xc3e144866a8613 0x9e21adc0431115 0x110c00543718512 0x3cc14e80f0872b) (w 0xdc07a429d9136 0x1e7214ec29d017e 0xeb418b439b826e 0x73411981c8862f)))) (q (q (q (w 0xd6c2018278839b 0x21d21adc3ef026e 0x105c26043b387d6 0xf6623184670826) (w 0x18ac1d9879d0dd5 0xfc05c869f0f42 0x3c201fc137015e 0xfac1df80430d3e)) (q (w 0x144201fc03f075a 0x105c45543b386a2 0x70e0e1845887bf 0x4dc05782430f41) (w 0xa761f7829c87d3 0x19aa1f6c8a104b5 0xd436a808d811a 0x343aa829d0e72))) (q (q (w 0x82a14ec03f0e5a 0x103c47288ff0fc2 0x6540c881e90cd6 0x1aec09b87510e3e) (w 0x3b4031800d0eaa 0xfc396829d0e72 0x1d5404687a0886f 0x23601f872d001a)) (q (w 0x88c3f484e907d9 0x226c01b84f3018a 0xa7435d81370ea2 0x1cb40068755011a) (w 0x128439a443f807e 0x1f843258929012a 0x53c38f866b0d42 0x343aa80370076))))) (q (q (q (q (w 0x1b5444d872d0e72 0x23421b803f087e 0x83c00c408d8e72 0x104c03e88d906ee) (w 0x17dc01b8591082e 0x20943cd898703c2 0xa7435086d50f42 0x3a200cc08d07de)) (q (w 0xa241ad403787de 0x343aa80370cd6 0xa241f440378e5a 0x23400c80370cd6) (w 0xfc396800d0eaa 0xde1a182f48033 0x3d201fc44305ed 0x15a2009c01310e6))) (q (q (w 0xe942a783f70202 0x103c403860908b2 0x1b2c0c286bc811b 0x31448b80c904fa) (w 0x19cc1e683d312e6 0x1b4c3f0863b081e 0x3a618283c509ee 0x1fa0c2c27d05c1)) (q (w 0x614085856b03ae 0x1b542e285b701ee 0x108421384550656 0x1f8431d83f301d2) (w 0xe1c046840f11ca 0x1b341e284f70da6 0x3dc086407f8d7e 0xcac016802b0b8a)))) (q (q (q (w 0xae17886fd08fa 0x156c2ca85850d95 0x1afc22b841f084a 0x1fa074c54b081e) (w 0xae36686bf0056 0x1fe087809f0215 0x2054052873f0219 0xd3c03f84550b5e)) (q (w 0x16dc01580030012 0x3a41c3808d0656 0x145c2a784c90996 0x1b5447285690ad6) (w 0x1b3435f87d10fc2 0x1d72004c40f0d92 0xae1fc837506a6 0x135a03fc4170eb9))) (q (q (w 0x19c186408d873a 0xe4c1cc875c80cf 0x118c234842f013f 0x29442f807e814b) (w 0x229203fc0a50826 0x29636486cb0e0a 0x18ea074c6850d85 0xe7c36180f7864a)) (q (w 0x138424884df070a 0x1a8c1ef80a501d2 0x1b2423683c509ee 0x3da052c3ef0d96) (w 0xe141cf86c30e0a 0x11ac27080e881ef 0x3a628a850b03b2 0x2244201876908c9)))))) (q (q (q (q (q (w 0x3dc07484c709a6 0x1b4c36586a3014a 0xb4a052c3c509ee 0x138445f82a10fd6) (w 0x153428a8513098e 0x8741e284f70da6 0x17433d40e9814a 0xfbc05381af017e)) (q (w 0x1c1418f80630f36 0x87407483850d86 0x1fa02ec59f014a 0x2962cf807f87ce) (w 0x1b12074c06d11f9 0xb3a02ec05d014a 0x3a431d40a583b6 0x81c394821f0d96))) (q (q (w 0x1b9c43c40e98ce6 0x139c3ae40f78422 0x4362a183088217 0x43e073854707c9) (w 0x20aa0c2c3ad07b5 0xfac27b802b06e6 0x151c4bd41d789ee 0x75e0eb898a83b3)) (q (w 0x81e19c80610629 0x161204fc413013d 0x364005429d8b2a 0x612005c54307d6) (w 0x6162a1802b06e6 0xac0c2800b0eb9 0xfec14e400b86a6 0x115c21386d5083a)))) (q (q (q (w 0x100c1c2800b0d8a 0x27c36383530056 0x20c08b400b83ae 0x3641ee816900be) (w 0xff4005802b07d6 0x2e1a983970eba 0xe841b980d90601 0xd4c01584510016)) (q (w 0x1b1c230807e8017 0x85c04a400b8016 0x162c28082d480bf 0xae01582b90b2a) (w 0x1b54408809f0d8d 0xe1400586c50056 0x17ec13b400b8806 0x1fe20f882a8057))) (q (q (w 0x1d72041c90112d1 0x3da04ac4430892 0x214083409f8b36 0x2541ee40f7841e) (w 0x574452410781b2 0x436255810c822f 0xc6a0b4c1bd0b01 0x10a41c3857d06d2)) (q (w 0x25e0398096830b 0x6f6214838708ad 0x9bc2b281d510ad 0x7562a6875b0fa2) (w 0x75e233800b08c5 0x99a107c3131041 0x3862a3823501c2 0x21a20fec59b03f9))))) (q (q (q (q (w 0x20433d426f817e 0x3641f583ad04de 0xa7605f886c8103 0x10d408584b300b9) (w 0x15c05d820f111a 0xeb404080dd00ea 0x1b5202ec54907d6 0x252a02ec05d0ee2)) (q (w 0x2ec17e867b0172 0x1b0c1378449020e 0x18c1d6898b0836 0x110433d408187d6) (w 0xbf418e826f05d6 0xeb404a81070176 0x26204ac06307d6 0x2b407c81110e36))) (q (q (w 0xe0433d80b909da 0x1f8431d807300ee 0x254196835d0ca6 0x36400583ad0ce6) (w 0x2e04086d307d6 0x15c31d807f0589 0x1e5405c867b1306 0x1b0c005829d0f56)) (q (w 0x2e1f5805d0d8e 0xc5c4e983f910c5 0x15c33d80b912a6 0x6dc13783e1139e) (w 0xeb400586d10a76 0xfac07980d907d6 0x394107400b81b2 0x1fe262857e80bb)))) (q (q (q (w 0x2452040c59f07bd 0xf5c2c740958b2a 0x14c4131409987aa 0xde2056c5410b1e) (w 0x122c09f40bb86c2 0xf3428e816c81cb 0x4bc4ca40f987a6 0xc4c0df41078d3a)) (q (w 0x3141a4410b8a8a 0x4fe17b84808223 0x5b605c80bf0669 0x20220dbc2330ccd) (w 0x113a024c04b0092 0x67a0dfc32d0662 0xa4190419f81aa 0x10142f3402985e2))) (q (q (w 0x83e109845908ba 0x143c44882ef1099 0x139416585a1068a 0x17d424682588427) (w 0x10ac10983c90452 0x12e43ad85cd009e 0xfc41818251000e 0x1d5c1d28212809f)) (q (w 0x13c151857b102a 0x1c25c830307e2 0xbc418d404f84a2 0x12e43028365099a) (w 0x98c191884084c7 0x12e42d286250b42 0xd94014827684c7 0x98c44883450c0a))))))) (q (q (q (q (q (q (w 0xa942d085fd0a1e 0x3241e482130eb6 0xe9c12880070972 0x22441a388c68053) (w 0x7cc42b4213868a 0x165416e42638eb6 0xa762ae847e84df 0x80a073c0e709b5)) (q (w 0x12e442042038a82 0xa4e2cd8292859f 0x4a615781290a45 0xa1c45881d30fd1) (w 0xb9c2538630855f 0x23ec0c642dd85ca 0x7cc1b282ce85c3 0x1d6c42b84570596))) (q (q (w 0x2f605e824e85df 0x4ce21c813310b9 0x215a048c3670121 0x1ae2180c36506c6) (w 0xdc18e4305801a 0x10cc09a4037863e 0x15742228588826b 0xd41f780128613)) (q (w 0x109c1c187548027 0x48434e830d88ba 0x472189c6490d02 0x3dc2f58085037e) (w 0xf1434e83850706 0x100c0434085907e 0x3de190845705d6 0x3dc20f85eb1131)))) (q (q (q (w 0x1e9c400883f010a 0x1cc30f83b10462 0x3b4031831300ee 0x1a7443f87370e3a) (w 0x21443a740858cd2 0x6fe04280f781ea 0x19a432486810f61 0x57427e84a88627)) (q (w 0xab4189820504ba 0x1a74201860d062a 0x14ac0088737078a 0x88433887490a6a) (w 0x81611686e90d72 0x22c0fb805f0c91 0x20fc14b82eb007a 0x1d2410289a10782))) (q (q (w 0x8b411786e90ce2 0x14ac11085350a6e 0x31435c83c50d3a 0x4600887370e3a) (w 0xf634e82171015 0x192434081210619 0x20fc148803b007a 0x1a7400882490496)) (q (w 0x21407580130cd2 0x1d3c0df83ef0e6e 0x3dc0784011810a 0xee02380488027) (w 0xf63f486fb0f39 0x12603b80730c3d 0x42009c0c10025 0x4c1f5872b0182))))) (q (q (q (q (w 0x5942dc87488023 0x127404c401382ba 0x75c040876880bf 0x132c13488b080e7) (w 0x1f4408081d4810b 0x109c202855308b2 0x26621382628117 0x125a07bc00b0d89)) (q (w 0x2c27b410182c2 0x75640f86d3037f 0x75e27084eb1085 0x2352102c2ff1231) (w 0x10944a842178a3e 0x2e40c0867a8497 0xac445e886704c2 0x98e36383ef01ae))) (q (q (w 0x6f43e8830b059d 0x1f6c175818484d3 0x9a4201840b0782 0x60433d80bf0d86) (w 0x243c04c8537046a 0x1d6c150826504c2 0x19cc49181cb0116 0x151424586bf0d9a)) (q (w 0x153413186c5084e 0x1b5400584f70da6 0x19cc0bf426381ae 0x19cc2ca820304c6) (w 0x8d43c4426384c6 0x1341d380ca84cb 0xcac26787570b86 0xcaa065c38908aa)))) (q (q (q (w 0x24fc22b42698176 0x14c402f42918816 0x1e243c383e503b2 0xacc2a380df0f5e) (w 0x1b542ca87ba80bf 0x3dc0ecc41f084e 0x32a07bc1d508b2 0x1d5c3b180bb074a)) (q (w 0x94435f86cd08ae 0x1b1407b82630d96 0x2c36281d90016 0x982065c6c303aa) (w 0x35c07982d5011e 0x1b1c2cf82b107de 0x215a047c2630196 0x205412340cb929e))) (q (q (w 0x109413b803b00d6 0x212a01dc2ff040a 0x162c365870509c2 0x107c13782b9040e) (w 0x1654362808f0d7a 0xbf419c870481ef 0x766137820683ab 0xf3428e88d50d96)) (q (w 0x1a8c35e80f703aa 0x2c36286d5011e 0xecc1e040f78d92 0x159c3ca8403098e) (w 0x237413e80090ad2 0x152c2ca800b0d8a 0xc241f1875d0a5e 0x3a42ca826f0572)))))) (q (q (q (q (q (w 0x1a8c35e86c70d86 0x19fc365853d011e 0x3dc23986c303ae 0x1a8c35e800b0d8a) (w 0xea004c6d5011e 0x14741e98029010a 0x1f6c3fb82ff070e 0xbb414886c30d32)) (q (w 0x109c04c890f0116 0x24005854d0d8a 0x1b1c35e86bf0d9a 0x6fc369808f0d46) (w 0xa62ac84ce8013 0x18c408840f03c9 0xbfc1e980c5040a 0xa4404580290fb6))) (q (q (w 0x1d6c152890f0a9a 0x1af436186cd0d7e 0x109c27b86d3011e 0xe1c363800b0d8a) (w 0xa4448780290fb6 0x1b343ad808b054a 0x153421386c30d7e 0x13dc369808f0d7a)) (q (w 0x2e363800b0d8a 0x2712014c5950f81 0x2c36a803b8b2a 0x18c10240098012) (w 0xbfc1e980c501da 0x1cc1f780088017 0x25c2004c0090b3e 0x20e42fb407386fa)))) (q (q (q (w 0x1a1c2cd887c810b 0x3a60af82e0811f 0x15ba07bc43b10b5 0xe0c00441bf8526) (w 0xb540ed886083ab 0x76e2fb800883af 0x24d20f2c2990011 0x24d2123c4310876)) (q (w 0x118c23384130726 0xa8c138426387be 0xca114c5550452 0x3ac428403380a2) (w 0x9be159889c81d7 0xa4e2a687c70cb5 0xabc3ad82910b69 0xa0447142998a9a))) (q (q (w 0xa9e153840b055b 0x9ea170c40306bd 0x9ee0e482b90fe6 0x22c2052c0a50b51) (w 0x14c13042ff8512 0xfbc1ef405380aa 0x26fc35440558b3e 0x20ea184c59f053a)) (q (w 0xc2e293886b0c7e 0xc2c0e680411159 0x1aa42848505075e 0x11443c2811b08d2) (w 0x191c16d86cf116a 0xb5410c87c10d06 0x1c7c2a687cb0b3e 0x1b3c13e82b10612))))) (q (q (q (q (w 0x1c74341859f00aa 0x864166411b85b6 0x73615880d7116e 0x1c7c08d82930e25) (w 0xc2634182b70e3a 0xc24050c0a10011 0xc262ca86830a8a 0x25140bfc17f0405)) (q (w 0x1b3c32d827d081e 0x1a0c15b871d0612 0x1eda101c11b0e26 0xc2638f865b04fa) (w 0x24116838310de 0x1a0c15b871d0e26 0x1c7c2a0826e861b 0x8dc38e8813116a))) (q (q (w 0x1a0c15b830d0cb6 0x80e101811b0e26 0x1654137c2930e3d 0x1c7418682030d9e) (w 0x46c3898683056e 0x1c74137830c8407 0x1a0c08d8713056e 0xacc2ca82d484df)) (q (w 0x8cc38d826f061b 0xb32101c6830406 0x1c74096821d0612 0x80c1588683056e) (w 0x90a08dc11b0e26 0x4b614388b103a6 0xd1c1c786110999 0x22c14882ee8407)))) (q (q (q (w 0x15343e8828b0506 0x53c05e408b881e 0x1d6c44487d0829f 0xa0e006872484df) (w 0x1c8a145c00d0e41 0xb8434642b7801a 0xbbe1bf84a285c3 0x2632160c0af0581)) (q (w 0x5bc05a43098842 0x1f6c1fa82708627 0xafa138c36d059e 0x94400380e911ae) (w 0x238215fc13d0446 0x304004431581b2 0xc5e20783a28183 0xc8e14388350acd))) (q (q (w 0x1fba192c8590ae1 0x20609a808108f2 0x1f7a196c8250011 0x14fc223876106f6) (w 0xcc400783248663 0x34356853f075a 0x3e33785930aae 0x1822192c7710d75)) (q (w 0x1c241f985d30992 0x14642a780b10166 0x1c042b487c90ad6 0x1d62198c2230512) (w 0xa2419885690a32 0x24f43584343881e 0x93413d813702a2 0xbac1a180090bee)))))))) (q (q (q (q (q (q (q (w 0x14ac49583bf0802 0x26942c486b30a52 0x1ad435385950b0a 0x3c35c84510cde) (w 0x1574495424d815e 0x1144057824d0a5e 0x752126c00f0572 0x1ae4337824d13b6)) (q (w 0xd84413424d801e 0x9ee14483310ad2 0x93420f845703aa 0x1ae420783250d5a) (w 0x19bc35a86a7001e 0x364078400f8d76 0x1a9c1a181d4849b 0xc96182866f0d6a))) (q (q (w 0x1acc1a1c7290f51 0x1ab43378595064a 0x194435d800f07d6 0xc964b086b8801f) (w 0xd16467800d0d59 0x112c02f4325864a 0x16542c4405f8d4a 0x221a4c2b30a82)) (q (w 0x1d9c13e82890fe2 0x14c42a587890ad2 0xd2625f86b90692 0x14640598949079d) (w 0xa241108569047e 0x35c35c80090f12 0xd2420f83451182 0x17c35683250d4a)))) (q (q (q (w 0x3e35d800f0ca2 0x1abc2cb80810f02 0xb42007c6bb001e 0x5a202fc2d5096a) (w 0xe1c22985e30c4e 0x8c61188008864b 0x1d32191c5210645 0x166c2064345801a)) (q (w 0xd3e144832c8693 0x220a3c1470011 0xa5c00442498492 0x93e1278008852f) (w 0xa7a116c22d0011 0x8bc004429f846e 0x5360a68008845f 0x220a8c1510011))) (q (q (w 0x8dc0ab415582aa 0x56e11b815a82af 0x221adc8a90011 0x221c00443618b1a) (w 0xd96417800886c7 0x221b3c8f50011 0x1f3400443698efa 0xdd642a800886db)) (q (w 0x221bbc7970011 0x24c0044035806a 0x6760ce80088127 0x2202cc0590011) (w 0x21bc00443798ea6 0x21e043800886f7 0x221bfc70b0011 0x440044381901a))))) (q (q (q (q (w 0x2f605e80088023 0x221c1c8510011 0x23c00443858faa 0x2160428008811f) (w 0x220a7c14f0011 0x8dc185400981d6 0xb5422d80ec81d7 0x21844cd8722846f)) (q (w 0x1ab407582750d1a 0x1f0410c871b0a12 0xffc3ad82a105aa 0xfbc3678263083e) (w 0x131c20983af0d0e 0xa7439682891162 0x1cac2cf8393126a 0x1f4439640eb85b6))) (q (q (w 0x11a412384030433 0x3ac2cf83ef04c6 0xb6c395865d0512 0x156343837900aa) (w 0x1c82075c2a30591 0x103c198405580aa 0x109413d8456848f 0x103c2b484bd048e)) (q (w 0x91e1448251000e 0x1d5a131c53f1275 0x85c12c42758a3a 0x6340e788b0842f) (w 0x46213dc139050e 0x59410b41198242 0xa843ff884a842f 0x4e4163429d842e)))) (q (q (q (w 0xb261a684cc858f 0x1cd2185c68703a9 0x8bc0e486870422 0x1a1c127824902a2) (w 0xda439042118182 0xc2c10c8403081e 0x794395865d04fa 0x103c3cc87208663)) (q (w 0xec41c0862f0432 0xc2c06083310a6e 0x794395865d04fa 0xa6c32042118422) (w 0x1f7202fc59b00be 0x1cb20f9c1f103e6 0x31411b403b8076 0x1f240b280af0fea))) (q (q (w 0xb44394827d0e4a 0xae4343859505aa 0xc2c01d872d0d5a 0x4f4164403b8e5a) (w 0x8660da833d131e 0x75a11bc5770075 0x8dc36e854102fe 0x165434382b90052)) (q (w 0x2961b780a48053 0x5fe32a82890dd1 0x1cb20ebc2ff0cbd 0x1adc2c340298052) (w 0xfbc2cf8080846f 0x1abc409808a8103 0x1a9c35a800f0102 0xd3a045c3050ca2)))))) (q (q (q (q (q (w 0x12c1d5429b84fa 0x3c213808a8097 0x15fa045c0810d5e 0x204c32842c983e6) (w 0x3e04086af001e 0x2061f580c10499 0x3e007808b0d5a 0xf8402d85eb0229)) (q (w 0x25e44b2405b81ba 0x3f402d85250eea 0x1040e086ff0172 0xd240fe83bd0776) (w 0x166c23783ad0cde 0x1ae404586ad07d6 0xbf44dc4041801e 0xbac06c831501de))) (q (q (w 0x1124188816d105a 0x1aac1f5804110b2 0x1ae404586ad0cde 0x7a412f400f801e) (w 0x1343b6404191d2 0x146c380404d8fba 0x22e02685d880b7 0xb2206ec3a70ddd)) (q (w 0xe4401540ef854a 0x10b41b5402b8c12 0x12a07ec30109c6 0x12e190831b004a) (w 0x2cc08182290009 0xabc07787c90fd2 0xa24111854d0fa2 0xa9415784f0800b)))) (q (q (q (w 0x3d400487728207 0x1f6a08ac0c101e2 0x108c45f825902ca 0xb3413781bd0542) (w 0x1c6c09b80e90e22 0xd9412786dd0442 0x9f4264836706f6 0x1c9c05587d11122)) (q (w 0x30410887230d0e 0x11440148035001e 0x23c395416d91ce 0xfbc08a408f82da) (w 0x206040808f0e42 0x922047c1b1001d 0x53400741158a6a 0x192c3f0866a829b))) (q (q (w 0x30c349416d8e3e 0x53e14b814e8363 0x1cc205ec1550179 0x13840ae80570952) (w 0x22fc12c80ed0cfe 0x1b7c397865901aa 0xcb400c88650f0a 0x4541bb82210462)) (q (w 0x5440a785a30102 0x51c00782cd0542 0x44127812f0e6a 0x204466837b001a) (w 0x8bc38d4057849e 0x15c0a882490e6a 0x15e01a824f025e 0x2f439a83650e35))))) (q (q (q (q (w 0x4bc01a8057029e 0x4bc0ea4057849e 0xfbc19640bd849e 0xb5202bc0bd00ae) (w 0x3c4084821f0226 0x261c03e40bd87de 0x2f43cd83ef0706 0x68c36b407d8b3e)) (q (w 0x76a05ec297025e 0x17aa084c50d0bda 0x4240d382d5038a 0x167c14b80f5017a) (w 0x1f61f7805700fa 0x7140ed85eb10a5 0xd205ec057052e 0x2c3ed40f580fa))) (q (q (w 0x79c32d869910ae 0x714332865503b6 0x264c207840b080a 0x4405580f5001e) (w 0x204213805703ca 0x4262ca80bc8017 0x1d2c28384ff0489 0x5740b2816d010a)) (q (w 0x35444d825d0012 0xdd411081c5018a 0x260f280110032 0x5b40cf80770c55) (w 0x3c008800901da 0x79405e86eb01ea 0xdd4118836300ae 0x26084800b0032)))) (q (q (q (w 0x85c24b857b04e9 0x1ce438983031096 0x2f439881650b2a 0x1b7c01a800f0102) (w 0x1a42005c07d0012 0xaa03bc42d0602 0x132c0e781d31242 0x1dc3ed88bf0b6a)) (q (w 0x4a4129818c810b 0x16d426581cf03a6 0x1f6c42b88bf078e 0x102420880850122) (w 0x15343e888b10806 0x1c4c39985950e72 0xd4007800b0916 0x794008827d0156))) (q (q (w 0x20436f865f017a 0x15c34581db03ce 0x20f2004c07d0012 0xd6c2a080c50402) (w 0x25cc2b480190a96 0x162005c22d0fa2 0xd40408691083e 0x5d41ad40598012)) (q (w 0xdb439c408586fe 0x794008887b0cae 0x15c0e282970576 0x45c05ec009045a) (w 0xe14049872f0086 0x1f3c3988303006a 0x8b402b81c503b6 0x10e04080090236))))))) (q (q (q (q (q (q (w 0xbac0c7815d0179 0x1b4497831d039e 0x1dc02c83911162 0x1f4410984030812) (w 0x11cc0ce80850e72 0x197c39883030086 0x3c13e80ab0e66 0x7940088385026e)) (q (w 0x7140ed87cf006a 0x2408d822d00ae 0x75400c40358102 0x2c2078663020a) (w 0x9f4040811b006a 0xaec1c281e50022 0x7140ed87cf052e 0x1f4004822d00ae))) (q (q (w 0x2e03a800e8013 0x133a004c0c10011 0x52a008c165084e 0x1f1416e40358512) (w 0x6b400740438c62 0x1664ed873680af 0x22c44c7823b02f9 0xce448f8739098e)) (q (w 0x1c17e83030e62 0x1cbc09b873304a2 0xa743984075827a 0x3ac39c80950b2a) (w 0xdc0c587dd0542 0x107c06383570bf2 0x4f403a83cd07a2 0x1ccc12880070276)))) (q (q (q (w 0x144a03bc22311ae 0x13ac103872906e6 0x1f625585950672 0x1c074803d0cbd) (w 0x88c46b873304a2 0x3ac03e87388103 0xdc398818b0fba 0xd5c03a85f911aa)) (q (w 0x1dc397851d074e 0x235c040813b027a 0x1ccc1288007078a 0xd0a003c2230d16) (w 0x1bb203ac5950d16 0xad203bc4490886 0x206026807d805a 0x1b72042c00d0cb9))) (q (q (w 0xfbc09a4093801a 0xb7416083be812b 0xb9c006862f07d6 0x2f6007861b05c6) (w 0x2a2060c4ab0361 0x2a61a8835507de 0x120c27d82450361 0xbec171813105d2)) (q (w 0xb8c17d80c10152 0x30417140f58152 0x1794177816a8213 0x6c41f7846908ce) (w 0x167c17181310212 0x2a605482fb01ea 0x79425786d9001d 0x87c33a808d04fa))))) (q (q (q (q (w 0x1432046c2eb0b36 0x8a07ac1b1095e 0x18dc046861f0536 0x3d400787d303ee) (w 0x10c111861d05f6 0x18bc0d881c507d6 0x2a432c82e305d6 0xcdc36c40438c36)) (q (w 0xbac30d80f5001e 0x10c006861f038a 0x28c025404385c6 0xc9411c832b0252) (w 0x2244458840b080a 0x247c2a68185098e 0x30c0d881c50e8e 0xbac16c861708e6))) (q (q (w 0x2a432c861d1236 0x19a025c2e30086 0xc8418d80990c06 0x101419285b10c12) (w 0x131c448898f0816 0x3c2a6812d030a 0x3d40e28747123e 0x185c02580c30362)) (q (w 0x11cc48d82eb05b2 0x196402182e30c3a 0x41c0d8404b8152 0x10e02182e30096) (w 0xfac31881b31059 0x71409e84950f8a 0x3c021856d0c36 0x8fa025c61f01ea)))) (q (q (q (w 0x12c05e821d024e 0x24111861f0b36 0xe6c2434067815e 0x20b4057806709a2) (w 0x3431783eb05ba 0x12c02182e90012 0x10e403b404b8c3e 0x1de2a0823680cf)) (q (w 0x24ba046c4b70c41 0x7b402040a9896e 0x2f62cd81be8083 0x249a07ac30701f9) (w 0x2ac19940fd8276 0x42610a800e820f 0x3a089c147001d 0x86c0074115841a))) (q (q (w 0x46e10e800e822f 0x3a093c4b1001d 0x12bc0074129895a 0x51e0cb800e825b) (w 0x3a03dc07b001d 0x684007407980f2 0x53e0b9800e8297 0x3a0a8c177001d)) (q (w 0x524007415582f6 0x5ae0cc800e8293 0x3a0b9c19b001d 0x6ac007417582f2) (w 0x5e60d4800e82ef 0x60a007c1af001d 0x6240ab417b8312 0x5f625c827082af)))))) (q (q (q (q (q (w 0x60e14382c71161 0x98a0c4c4ab00dd 0x204c011418b8896 0x3140c5818d8c56) (w 0x59402582e50fea 0x63e0fa86588317 0x62431882e50316 0xd8409384ab0c66)) (q (w 0x62c1b041898086 0x7d4376806f0c62 0xcbc17280430916 0x43a0c5c3350676) (w 0x13840ff817b0936 0x150c252849f0c56 0xb9402582e90672 0x18ca087c18905ce))) (q (q (w 0x1212087c10f0316 0xd4011418b829a 0x131c021818b032f 0xcec19a82e9027e) (w 0x43c0c7804b0312 0x20643ce410f85ca 0x78c0ab41898806 0x1fa0abc481090a)) (q (w 0x49c242407f89ca 0x6c40968176831f 0x62098c12f0262 0x19644bb82d70b2a) (w 0xfac1f7862f0c3a 0x229c31741998096 0x66416e819b8c3a 0x6ec0f0818704a2)))) (q (q (q (w 0x51c0ae812f0c36 0xd840cd41478916 0x186c021814702b6 0x1074043414782ba) (w 0x18ac0c48890810f 0x56c09f8339098e 0xba4021804b0012 0xcec17282e7026e)) (q (w 0x1fa20adc12f066a 0x18c40c3c04b066e 0x44c0a3863302aa 0x56a089c1370292) (w 0x51a0adc11302e6 0x56c3198187029a 0x1fcc03b414d826e 0x126400c84e10b2a))) (q (q (w 0x8c144812f1162 0x4fc0c58303098e 0x18cc03781470c5e 0x5343188155029e) (w 0xcec174804b0226 0x5cc30e815d066a 0x292089c043025e 0x150413e82b30b2a)) (q (w 0x229c0ae89aa814b 0x1874245806f0c5e 0xfcc47285a6825f 0x50403e809d081e) (w 0x51e3f487c90286 0xf0a0a6c3370095 0x153c1f585b1076a 0x1bbc29185f50c5e))))) (q (q (q (q (w 0x11b44b1861705b2 0xc5c4b9414f8096 0x51c0a7415b8146 0x2bc0a0861705b2) (w 0x1f243f4814302b6 0x12c23682230106 0x51c0f98894828f 0x18740978631029a)) (q (w 0x10c043846d0cb2 0xcec19782e70ac2 0x10941c540878096 0x13a428b870f03e6) (w 0x5944258699076e 0x88c1f8830311aa 0x159c0888260825f 0x4fc08984c70572))) (q (q (w 0xba40218127031e 0x1f9c12141118096 0x152c03b411384f2 0x140c27c84d50ace) (w 0x44c09b8487098e 0x18bc181811102ae 0x29430d861d00de 0x11441748043010e)) (q (w 0xcec173848b0096 0x12c0c680c3066a 0xb54139829e80ef 0x1962052c59f05ae) (w 0x131c08d80a5032e 0x49c0c784810292 0x12c2b082e90086 0x21c24486328187)))) (q (q (q (w 0x18ba088c2e505d2 0x51c318897700de 0x18ac2a6807f029a 0x1144319846d010e) (w 0x1be061861b0096 0x1bc09681110319 0x12c22880c30c36 0x1fe08d813080df)) (q (w 0x3bc208804f02f9 0x15343e8875b117e 0xae4318862b0446 0x12c14482d90562) (w 0x7d431740878542 0x29416a81cb010e 0x1964011811b0b3e 0x1fc172861d00de))) (q (q (w 0xb82037c04b0ac2 0xfac037804b066e 0x3040ab407f8c5e 0x10c03f861b021e) (w 0x1fe317806f05d2 0xbc07d83170cb1 0x90c290822707de 0x1f4c17086d906be)) (q (w 0x4ba043c04b027a 0xb6403b86310022 0x55c25586330c2e 0x1bc30e82e90086) (w 0x23c2008c07f0096 0x90c11f85630276 0x8c1df8289015e 0xc0c008865907de))))))))) (q (q (q (q (q (q (q (q (w 0x12ac0d8863305ce 0x185c16c861d02ae 0x1bc02582e90086 0x7ec0bd401180fe) (w 0x12c19b80868047 0x1bc008861b00fe 0x148407d40118012 0x42021c23d02b2)) (q (w 0x247a025c07901c2 0x151c442406f89aa 0x42408a81c880ef 0x1b8c3b186da80ff) (w 0x1e44ac40878dba 0x3cc06d80108183 0x14c00840a7814e 0x21243774053814e))) (q (q (w 0x14d42c140c38606 0x31413082670542 0x4262a281551266 0x29e053800b0021) (w 0xcf411f802d0289 0x173c2d68281044a 0x3540678010821f 0x36c0ba8786819f)) (q (w 0x165408d87a881ab 0x44600580f281b7 0x1ce1ee80730239 0x1dc007823300fd) (w 0x12e0aa804a80ef 0x98413381b7001d 0x28634580a08227 0xc0c02782ab117d)))) (q (q (q (w 0x1cdc36f82af0e26 0x13e00483c50516 0x18c0a5816b0ff9 0x22944cf872f01da) (w 0x213c130815d02ea 0x13c18182b101ae 0x229401b404f8e26 0x3b4130806302ba)) (q (w 0x18242fd82b101ae 0x1c4c1818213130a 0xf14145873701ea 0x16c201bc7330dea) (w 0xc7c0ca81610412 0x4ec035833d0322 0x1bd439985df0c1e 0xeac144880480c7))) (q (q (w 0x2bc4cf80450cbe 0x84c1958063006e 0x1bd43898303130a 0xa2c39b80f50e66) (w 0xde004804f078a 0x143c0c8806b0e25 0xedc387810301d6 0xdc36f816507e2)) (q (w 0x1ccc37a8009009e 0xde1e2828b0e6e 0xdc39881550071 0x1cc42a280a08073) (w 0x267c4114045806e 0x22ec0ae81810322 0x4f401b873101ae 0xf0201cc039008a))))) (q (q (q (q (w 0x267c17c84870ff6 0x14dc11a865902a6 0xf1414587370a9a 0x22dc01c872f08e2) (w 0x1cc406b88bb0302 0x151406b88cb006e 0x1b7a01cc0370e62 0xa2c39b8039000e)) (q (w 0x1432f4045878a 0x11408785d502de 0x1ccc37a82af01de 0x1cdc01c86df0a9a) (w 0xdc23983c50516 0x5a2002c0090e26 0x18b42a684c903ba 0x1cbc39981d70b4a))) (q (q (w 0x153407782af000a 0xa2c39b80370dea 0xde01c86df078a 0x95430a81431211) (w 0x10b4048851d07a6 0x1ccc2d3803701a6 0x88c15780050e5e 0x1b7c37a854d01de)) (q (w 0xf1414587370072 0x17340268572800b 0xbb41518281085a 0x1ccc37a8223000a) (w 0x1cdc01c86df0a9a 0x1600483c50516 0x3e0aa812d001d 0xde00280750e71)))) (q (q (q (w 0x1e7201cc9db0cbd 0x47a017c031005e 0xa0407e40318b5a 0x236a022c79d0f92) (w 0x133c389404f8502 0x224270858f083e 0x1e243c3853102ba 0x1439c85410566)) (q (w 0x1c4a031c0370e62 0x31403186df000e 0xf1414587370012 0x1cc40618712800f) (w 0x2b2031c007006e 0xf4c419841f09c2 0x18c0ae87130606 0x1c4a186df0566))) (q (q (w 0x1cc400480050e72 0x3441324007806e 0x1406d8738806f 0x23bc2424005800e) (w 0x16e423884ab02ba 0x18e0898056800f 0x1de442b84c50ae9 0x153423682cb0afe)) (q (w 0x132c0a0847a80d7 0x644032820a80eb 0xf405881630fca 0x1cec074828504fe) (w 0x88c4d387ad027a 0xa7420f869880cb 0x54414640898606 0x8400840a1825a)))))) (q (q (q (q (q (w 0x3dc00bc017003a 0x119a00ec3df012a 0x104c00b402187de 0x841ef84630726) (w 0x217c00b402187de 0x2561f38133026a 0xfbc47980c1014d 0x4d421e8016814f)) (q (w 0x861f7802107be 0x42037c14900dd 0x8d4005c00b00f2 0x30e002872080f3) (w 0x5da069c07b011d 0xa1c3bf40eb82ba 0x3de3e4879d009e 0x55406f804b00c5))) (q (q (w 0x12e09484710216 0xaf4005807f001d 0x1d9431483b901a2 0x3e275812d02aa) (w 0x1fe11180e90079 0x64a029c86700a5 0xacc16a407180e2 0x8ac04e825c8217)) (q (w 0x1b4091845e813b 0x11c08341138632 0x41e16186e8808f 0x8e2dc80610045) (w 0x10a030c22309d1 0x105400b4043827a 0x5400d8010822b 0x2a44c74015803e)))) (q (q (q (w 0x2fc008401b836a 0x1dc070800a8023 0x17a00fc12d02aa 0xbd40c2405f802a) (w 0x188c09d80a90bfa 0xa0410c833d0fa6 0x15340da8225131e 0x7a03bc4050816)) (q (w 0x112401f401f802a 0x2562cf8094807f 0x2a614082870b4d 0x72205fc20b0325) (w 0x542f540e1802a 0x47e00a86ce823b 0x7f2094c0150e51 0x5404f412f802a))) (q (q (w 0x2f600a80bc813f 0x2a007c015001d 0x364079824d0172 0x8843c78802802b) (w 0x584020819281e7 0x4c640986628083 0x42a099c8130ca9 0x47444b410b843e)) (q (w 0x18a09ac349025e 0x4b40aa826700f2 0x2e400840638a8a 0x1e608880f10023) (w 0x2e611e86fb0481 0x14a078c8130cb9 0x59c267411181ae 0x51622982948287))))) (q (q (q (q (w 0x396210842501c9 0x1d220a3c213129d 0x21433441498506 0xc0c20c8762810b) (w 0x53600686688297 0x53e3aa87710e55 0x182c092832903bd 0x1de03b82ac824b)) (q (w 0x54625c890f0e65 0x1ce20a9c7710cd5 0x1aa0abc7210ee2 0x54c32e41598752) (w 0x24e04986e882a7 0x181205fc327017d 0x3fc203894f12a2 0x1f240e8879c82b7))) (q (q (w 0x4fc20a812e82bb 0x43423884d10142 0x492086c543025a 0x6e409585230146) (w 0x1bc070826d0b4e 0x12441c480ca81c3 0x33418e83210fea 0x401780270197)) (q (w 0x143a013c0ab0006 0x20c4b1852302b2 0x16fc01380f708da 0x1e7402785ad0b42) (w 0x153438382230156 0xbc01280ca804f 0x215a001c0ab0006 0x148c246848f028e)))) (q (q (q (w 0x88c2a6809d0146 0x2d40008002804b 0x6e42d085bd004a 0x640987070156) (w 0xa8c19e808104b5 0x16fc00040038446 0x204c01380030b5a 0x9623680748003)) (q (w 0x102c18d834b0ad5 0xc8c3ec40278712 0x106c08a40758a9a 0x172403681228103) (w 0x83c16785ad040a 0x204c213890f00ee 0x1682041c0ab0132 0x16c203bc09900ee))) (q (q (w 0xac00d806d0082 0xcf403540418426 0x181403b8041027a 0xc0c4c280f50426) (w 0x9dc19f82688083 0x16942ff8303011a 0xc7c144811280d7 0xe2420580270636)) (q (w 0x2ac2d085cb00d6 0x50c03e406b8606 0xcf4205840f028a 0xc0c055804f055a) (w 0x1d4036802a80ef 0x84c02080250306 0x96181898501ea 0x8f2015c08b0fb9))))))) (q (q (q (q (q (q (w 0x1dc4391404188ea 0xd14393408b8e86 0x28e20584f4813b 0x16c37840b58386) (w 0xd7c486804280b7 0x46c0524043827a 0x2840708038814b 0x189c111854308e2)) (q (w 0x11cc2a680ef021e 0xe63998157055e 0x30c010c59f0041 0x40a065c0950143) (w 0x10401584090c0e 0x269c17f80b10fa2 0x1ccc05580590512 0x153407785610446))) (q (q (w 0x7c36f865f02ae 0x17c39b401f8e62 0x284065872f003e 0xb6c03780a4803f) (w 0xae04a801f0e4a 0x1b7c08680390e6d 0x30c39885430096 0x15a00fc02b003e)) (q (w 0x18c00c80d10016 0x3e0968155001e 0xfbc06080cf00f1 0x1600f80050057) (w 0x7e11e807d047d 0x4b408d80d302d9 0x9e409b80290ee2 0x122c002840f0512)))) (q (q (q (w 0xe60a9805f029e 0x10603d8117011d 0x3b40bc80c50fc5 0x1ea2025c07b022e) (w 0x343aa89130252 0x175c18940578072 0x32400f40598b76 0xb401940638446)) (q (w 0xce111823f047a 0x7bc01982a7100d 0x17cc031876d0fea 0x8fc46f802d00b2) (w 0x91c11180ab047a 0x1a41904059800a 0x3ac12c4069871a 0xb342ca82a10032))) (q (q (w 0x88c096811b05ae 0xe4006805904fa 0x1baa01cc0570916 0x3c02bc11b1312) (w 0x46c166400f8072 0x1d6c01982a104fa 0x53401cc427048e 0x166245800f000a)) (q (w 0x2dc09b82a50079 0x88c02880ab0082 0x122c00284271222 0x109c1628649025a) (w 0x16438e848b000a 0x122c002800f0072 0x42432a403d801a 0x122c002800f084e))))) (q (q (q (q (w 0x140078813007a 0x42437440518916 0x34213803d00a2 0xf6007848b000a) (w 0x197400ac3eb0029 0x122c00287c7007a 0x1caa002c00f0a9a 0x1400a800f80be)) (q (w 0x91c3314005807a 0xb4201ec0050e92 0x38a028c27d0b2a 0x1661f8806301ba) (w 0x16433582b900a1 0x196c123800d007a 0x244c1684051848e 0x201c162406f84fa))) (q (q (w 0xfcc2e98649124a 0x4dc01680b10096 0x8fc3f48059015e 0xfc411180ab00de) (w 0x1ee3aa83030572 0x17fc09080ff04ed 0x12c1d586810c92 0x4dc01681410162)) (q (w 0x2bc03787e900b2 0xc0c15c807b02ba 0x2743aa871d07e2 0x34055803d00a2) (w 0xae01580c2805b 0x15c016c03b005a 0x1d5c07287428077 0x1040138973024e)))) (q (q (q (w 0x19ac0b6840f0512 0x1d2c38f83030156 0x30c06d8019000a 0x2b200cc03b014e) (w 0x107c28e84e10136 0xc0c3b186ef1066 0x2c06280ec8077 0x41c01b803b0022)) (q (w 0x24c3aa871d01aa 0xb400280190292 0x178a005c029001a 0x84c07c85d5130a) (w 0x1b6c42b830309c6 0x109c01c86e30dca 0x2c01580050156 0xae21381f88033))) (q (q (w 0xfbc060874f00f1 0x24c38e802b0186 0x2c00280190292 0x140984019801a) (w 0xac4bb82928057 0x6400580a70186 0x30c082871c8057 0x640158149014e)) (q (w 0x660058005001a 0xabc38387270001 0x6439287110016 0x1dcc03c4001800a) (w 0x439083ef0182 0x3c400540018032 0x6400086dd00aa 0x16090815a8003)))))) (q (q (q (q (q (w 0x5400c8001001d 0x1d2430987408003 0x25c340400b8002 0xd741a9801108ae) (w 0x5c1dd882d0806 0x1124221803f0e6e 0xa84039841f0872 0x43a4800b076e)) (q (w 0x4d2005c3ad01b2 0x562cd83bd0b3a 0x149408e84d90179 0x11244e784c100e6) (w 0x5420d8081062a 0xeb4005859b08de 0x232005c3eb01b2 0x28c00b88910682))) (q (q (w 0x1cc2d284490886 0x25fc1ac82a10546 0x2ac0b283b70c26 0x153400089a300c2) (w 0x56409866301b2 0xd041dd808d12a9 0x110c033872f05ee 0xa8c03984390892)) (q (w 0x1841db86130542 0xeb406c80011346 0x2543984019802a 0x2c1f580150032) (w 0xbdc1878532802b 0x1dc403984490886 0x314150808b07d6 0x1d2c4a183b70c26)))) (q (q (q (w 0x1dc41e2800b002a 0x1ba2005c2230002 0x1baa00ac00b00be 0x5400587710266) (w 0x10e42cf83d8802b 0x2c00a86df03ea 0x274c00b400b87d6 0x150c06c8395139e)) (q (w 0x2c1d6805d0022 0xfac029400b87d6 0x37c15880e7046a 0x205c3fa400b8016) (w 0x4c011844d06fa 0x24c00082070672 0x2e40d240138016 0x205407e87e90f3a))) (q (q (w 0x2ac46b842705da 0x268c111800b013a 0xedc47c40158002 0xa842a58627037a) (w 0xb4c44085ad0806 0x9f4142827f026a 0x27c2cd80011346 0x168400280be802f)) (q (w 0x250c1db80470546 0x4dc09c89950292 0x1f243f480b10166 0x19415b8711002e) (w 0x268c04e80ab0cba 0x2c00080150e56 0x560058084800b 0x244c04480130291))))) (q (q (q (q (w 0x2c39580930002 0xafc3a0871d0eaa 0x274000872b002a 0x4e0058093000a) (w 0x14009800d0051 0x2c050800b0126 0xbc407d83a2800b 0x1b641218521044e)) (q (w 0x4e000813d0fa6 0x3c2001c003009d 0x13400f40158016 0xa200bc2230eda) (w 0xa6200ac00b002a 0x95c18483d30122 0x169c02283f3051e 0x109c0a88003102a))) (q (q (w 0x2ac4d1881310ca 0x88c46b845100c2 0x46403840038002 0x18943ee84cd03d6) (w 0xab407e83ab02c6 0xd403f80b10166 0x196c15f89db081e 0x5446b80610156)) (q (w 0x82a00cc0010446 0x11401782a900d2 0x2a41f680c704aa 0x18411180ab0502) (w 0x102c00d401f8002 0xc240188425055a 0x7c03180170066 0xc00080610156)))) (q (q (q (w 0xb7c12580b4802f 0x171c0c9806d0246 0x4ec1d5835703d6 0x57c074870f0fba) (w 0x88c46b80ab002e 0x3a400f40178002 0x88c000813d0f5a 0x9c1e584568037)) (q (w 0x18943fa84cd068e 0x2cc15683ab02c6 0x103c14480350162 0x6400d801713b6) (w 0x88c46b80610156 0x5e00a80030002 0x1c6434281d90e89 0x12e425d875105e6))) (q (q (w 0x2c00a8003002e 0x2c00280a10002 0x1bc420281708007 0x94041807504f6) (w 0x2642a680010156 0x109c14886db002b 0xc36e86e50186 0x84002854d0016)) (q (w 0x1484274806a802f 0x1d5c26781f100ee 0x14000895b010e 0x1b6c06186dd0dca) (w 0x1bac00581d90dc6 0x6600186e1002e 0x1ac342851f09d1 0x162c0b0807709c2)))))))) (q (q (q (q (q (w 0x107c468852d0296 0x1b6c0ec86e30032 0x1b9400280010dc2 0x5c37585950dba) (w 0x6600580030186 0x1584000817f0085 0x2c00186dd000a 0x103c1af401b8032)) (q (w 0x6400d817f0026 0x142b080010186 0x16001800b0dba 0x165400283ef0039) (w 0xe00180170dd6 0x1972002c00b001d 0x204c014400f8016 0xc02a800f000a))) (q (q (w 0xa4400a40058016 0xc128854d084e 0xc0c331400f800a 0x1b4175831f000e) (w 0x1400081f7071a 0x1e332800f0cd6 0x3c10f830d0cd5 0x1c31a86650006)) (q (w 0x2c061865b010a 0x3c496811e800f 0x1c330801304fa 0x30c04286650cb6) (w 0x8400280030016 0x14006871c800f 0x191405d8202801f 0x15e420f84ef08ae)))) (q (q (q (w 0x1654159810b0b12 0x16c38f854b0a82 0xd440987c70086 0xc0078289081e) (w 0x30c00280070002 0x404035400f8016 0x244c3dd40138606 0x3420f84270eaa)) (q (w 0xc00580c3000a 0x3b440e8048802b 0x60400880d7038e 0x1514255847104d6) (w 0x192400181050292 0x1c0078015058a 0x14006800b0186 0x1d54489810a8023))) (q (q (w 0x73407988c2802f 0x5243a0854501ae 0x192400b81050022 0x340008015058a) (w 0x3c00280c3000e 0x1aa008c00b0006 0xacc322852d02c2 0x190c325891f0b2a)) (q (w 0x3c3f088130006 0xa241af800d11be 0xd426382ad00b6 0x30c2078371026e) (w 0x1c00080110016 0x4c0024015800a 0x247c3a540138002 0x165408540178e86))))) (q (q (w 0x204c0018015002e 0xdc409b8035098e 0xab43e385170026 0x237c207835f00b6) (w 0x3400080070512 0x30c0078011000a 0xac408840018016 0x41f7800311e6)) (w 0x12 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h12 h28 h44 h52 h58 h59 h64 h76 h78 h79 h92 h96 h100 h106 h120 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u76 Z809 76) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2507515 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1170 85),(R u101 Z2320 101),Z3644⟩,⟨(R (R Z298 u69 69) u78 78),Z1507,(R Z2588 u122 122),(R Z3993 u100 100)⟩,⟨Z674,Z1771,(R u120 Z2895 120),Z4091⟩,⟨Z982,(R u101 Z2000 101),(R (R (R Z3234 u59 59) u64 64) u191 191),Z982⟩⟩,⟨⟨(R u65 Z32 65),Z1235,Z2383,Z3810⟩,⟨(R u1 Z414 1),Z1553,Z2642,Z4016⟩,⟨Z792,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u57 Z2928 57),Z4124⟩,⟨Z1025,(R Z2059 u100 100),Z3317,Z1025⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2420,Z3905⟩,⟨(R u106 (R u76 Z501 76) 106),Z1597,(R u101 (R u85 Z2742 85) 101),Z4037⟩,⟨Z901,Z1905,(R u121 Z3038 121),Z4146⟩,⟨(R u85 Z1066 85),(R (R u106 Z2168 106) u122 122),Z3427,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1388 u92 92),Z2475,(R Z3953 u78 78)⟩,⟨Z554,(R u37 (R u1 Z1678 1) 37),Z2806,Z4057⟩,⟨Z943,(R u37 Z1959 37),Z3158,Z943⟩,⟨(R u85 Z1107 85),Z2220,Z3521,(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),Z1194,Z2339,Z3665⟩,⟨Z336,Z1519,(R Z2593 u122 122),Z3999⟩,⟨Z690,Z1785,(R u120 Z2904 120),Z4099⟩,⟨Z989,Z2022,Z3260,Z989⟩⟩,⟨⟨(R u1 Z39 1),(R u57 Z1248 57),Z2390,Z3821⟩,⟨(R u65 Z437 65),(R u96 Z1580 96),Z2646,Z4021⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1879 37),(R u121 Z2937 121),Z4128⟩,⟨(R Z1036 u92 92),(R u57 Z2083 57),Z3322,(R Z1036 u92 92)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1337 u92 92) u122 122),(R u79 Z2426 79),Z3916⟩,⟨Z532,(R u96 Z1641 96),Z2770,Z4042⟩,⟨Z922,(R u37 Z1910 37),Z3052,Z4152⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2183,Z3470,(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z154,(R Z1392 u92 92),(R Z2487 u80 80),(R Z3959 u78 78)⟩,⟨Z558,(R u101 (R u65 Z1704 65) 101),(R Z2830 u56 56),Z4063⟩,⟨Z954,(R u37 Z1970 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z954⟩,⟨(R u21 Z1130 21),(R u106 Z2252 106),Z3545,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u120 (R u96 Z1217 96) 120),Z2349,Z3694⟩,⟨(R Z349 u69 69),(R u96 Z1527 96),Z2613,Z4003⟩,⟨(R u79 Z765 79),Z1809,(R u120 Z2909 120),(R Z4104 u100 100)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R Z2035 u56 56),(R u120 Z3292 120),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z45 1),(R u121 Z1271 121),Z2411,Z3866⟩,⟨Z465,(R u96 (R u79 Z1585 79) 96),(R u120 Z2686 120),Z4026⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1891 101),(R u121 Z2941 121),Z4134⟩,⟨(R Z1041 u92 92),(R u121 (R u106 Z2100 106) 121),Z3328,(R Z1041 u92 92)⟩⟩,⟨⟨(R u1 Z104 1),Z1341,Z2435,(R Z3943 u78 78)⟩,⟨(R u76 Z541 76),(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u120 Z2790 120),Z4047⟩,⟨Z927,(R u101 Z1932 101),(R u57 Z3112 57),Z4160⟩,⟨(R u21 Z1081 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3491,(R u21 Z1081 21)⟩⟩,⟨⟨(R Z163 u12 12),(R Z1470 u157 157),(R u121 Z2516 121),Z3983⟩,⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z1728,(R u120 Z2840 120),Z4083⟩,⟨Z962,(R Z1983 u167 167),(R Z3207 u122 122),Z962⟩,⟨(R u21 Z1142 21),(R u37 Z2278 37),Z3608,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u120 (R u96 Z1223 96) 120),(R u106 Z2367 106),Z3756⟩,⟨(R Z403 u80 80),(R u96 Z1539 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4008⟩,⟨(R (R u79 Z773 79) u80 80),Z1831,(R u57 Z2924 57),(R Z4108 u100 100)⟩,⟨Z1018,(R u120 Z2051 120),(R u120 Z3304 120),Z1018⟩⟩,⟨⟨(R u65 Z65 65),Z1294,(R u79 Z2415 79),Z3900⟩,⟨(R u106 (R u76 Z489 76) 106),(R u96 (R u79 Z1589 79) 96),(R u37 (R u21 Z2716 21) 37),Z4032⟩,⟨Z894,(R u101 Z1896 101),(R (R u121 Z2945 121) u122 122),Z4140⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u106 Z2161 106),Z3412,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3948 u78 78)⟩,⟨(R u79 (R u76 Z545 76) 79),Z1659,(R u120 Z2794 120),Z4052⟩,⟨Z932,(R u101 Z1938 101),(R u121 Z3137 121),Z932⟩,⟨(R u85 Z1103 85),Z2213,Z3505,(R u85 Z1103 85)⟩⟩,⟨⟨(R u76 Z181 76),(R u85 Z1487 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3989⟩,⟨(R u79 Z656 79),(R u106 Z1758 106),(R u120 Z2886 120),Z4087⟩,⟨Z970,(R u101 Z1995 101),Z3227,Z970⟩,⟨(R u85 Z1159 85),(R u101 Z2304 101),Z3632,(R u85 Z1159 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1171 85),Z2329,Z3645⟩,⟨(R u79 Z331 79),Z1510,(R Z2589 u122 122),(R Z3994 u100 100)⟩,⟨Z678,Z1773,(R u120 Z2896 120),Z4092⟩,⟨Z983,Z2009,(R (R (R Z3236 u59 59) u64 64) u191 191),Z983⟩⟩,⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z1239 57),Z2385,Z3816⟩,⟨(R u1 Z415 1),Z1566,Z2643,Z4017⟩,⟨(R (R (R Z798 u12 12) u15 15) u32 32),(R u37 Z1873 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4125⟩,⟨Z1027,Z2064,Z3318,Z1027⟩⟩,⟨⟨(R u65 Z71 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2421 79),Z3910⟩,⟨(R u106 Z505 106),(R u79 Z1598 79),(R u101 (R u85 Z2745 85) 101),(R Z4038 u100 100)⟩,⟨Z903,(R u37 Z1906 37),(R u121 Z3039 121),Z4147⟩,⟨(R u85 Z1068 85),(R (R u106 Z2169 106) u122 122),Z3430,(R u85 Z1068 85)⟩⟩,⟨⟨Z141,(R Z1389 u92 92),(R Z2484 u80 80),(R Z3954 u78 78)⟩,⟨(R u79 Z555 79),(R u101 (R u65 Z1692 65) 101),Z2823,Z4058⟩,⟨Z944,(R u37 Z1960 37),Z3166,Z944⟩,⟨(R u85 Z1109 85),Z2221,Z3522,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),(R (R Z1206 u32 32) u56 56),Z2343,Z3668⟩,⟨(R u79 Z343 79),Z1520,Z2594,Z4000⟩,⟨(R Z695 u142 142),Z1788,(R u120 Z2906 120),Z4100⟩,⟨Z992,Z2026,Z3261,Z992⟩⟩,⟨⟨(R u1 Z41 1),(R u57 Z1251 57),Z2394,Z3823⟩,⟨(R u65 Z443 65),(R u96 (R u79 Z1582 79) 96),(R u120 Z2674 120),(R Z4022 u100 100)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R Z1888 u5 5) 37),(R u121 Z2938 121),Z4131⟩,⟨(R Z1037 u92 92),(R Z2086 u42 42),Z3323,(R Z1037 u92 92)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1338 u92 92) u122 122),(R u79 Z2427 79),Z3917⟩,⟨(R (R Z533 u12 12) u15 15),(R u96 Z1647 96),Z2771,Z4043⟩,⟨Z923,(R u37 Z1911 37),Z3105,Z4153⟩,⟨Z1076,Z2188,Z3473,Z1076⟩⟩,⟨⟨Z157,Z1393,Z2488,(R Z3960 u78 78)⟩,⟨(R u76 Z600 76),Z1712,(R u120 Z2837 120),Z4064⟩,⟨Z956,(R u37 Z1971 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z956⟩,⟨(R u21 Z1131 21),(R u106 (R u76 Z2253 76) 106),Z3598,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u120 Z1218 120),(R u106 Z2356 106),Z3701⟩,⟨Z385,(R u96 Z1530 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4004⟩,⟨(R u79 Z769 79),Z1811,(R u120 Z2910 120),(R Z4105 u100 100)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u120 Z2045 120),(R u96 Z3294 96),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z62 65),(R u121 Z1274 121),(R u79 Z2412 79),Z3868⟩,⟨Z476,(R u96 Z1586 96),(R Z2697 u100 100),Z4027⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1892 101),(R u121 Z2942 121),Z4135⟩,⟨(R u21 Z1045 21),(R u121 Z2102 121),Z3351,(R u21 Z1045 21)⟩⟩,⟨⟨(R u65 Z116 65),Z1352,Z2437,(R Z3944 u78 78)⟩,⟨(R u76 Z542 76),(R u96 (R Z1656 u80 80) 96),(R u120 Z2791 120),Z4048⟩,⟨Z928,(R u101 Z1933 101),(R u57 Z3117 57),Z4161⟩,⟨(R u21 Z1083 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3495,(R u21 Z1083 21)⟩⟩,⟨⟨(R u76 Z172 76),(R u85 Z1475 85),Z2541,Z3984⟩,⟨(R (R (R u76 Z616 76) u80 80) u92 92),(R Z1734 u42 42),(R u120 Z2841 120),Z4084⟩,⟨Z967,(R u101 Z1985 101),(R Z3209 u122 122),Z967⟩,⟨(R u21 Z1144 21),(R u37 Z2287 37),Z3609,(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1225 96),(R u106 Z2372 106),Z3769⟩,⟨(R Z404 u80 80),(R u96 Z1541 96),Z2627,Z4013⟩,⟨(R (R u79 Z774 79) u80 80),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z2925 57),(R Z4109 u100 100)⟩,⟨Z1019,Z2052,(R u120 (R u96 Z3305 96) 120),Z1019⟩⟩,⟨⟨(R u65 Z67 65),Z1305,Z2416,Z3901⟩,⟨(R u106 Z495 106),(R u79 Z1591 79),(R u37 (R u21 Z2719 21) 37),Z4033⟩,⟨Z897,(R u101 Z1898 101),(R u121 Z3028 121),Z4141⟩,⟨(R u85 Z1060 85),(R (R u106 Z2164 106) u122 122),Z3415,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R Z2459 u64 64) u176 176),(R (R Z3949 u78 78) u100 100)⟩,⟨(R u76 Z546 76),(R u37 (R u1 Z1666 1) 37),(R u120 Z2795 120),(R Z4053 u100 100)⟩,⟨Z934,(R u101 Z1939 101),(R u121 Z3138 121),Z934⟩,⟨(R u85 Z1104 85),Z2217,Z3506,(R u85 Z1104 85)⟩⟩,⟨⟨(R u76 Z184 76),Z1496,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3990⟩,⟨(R u79 Z657 79),(R Z1761 u100 100),(R u120 Z2888 120),Z4088⟩,⟨Z971,(R u101 Z1996 101),Z3231,Z971⟩,⟨(R u85 Z1166 85),(R u101 Z2310 101),Z3635,(R u85 Z1166 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1180,Z2332,Z3661⟩,⟨(R u79 Z334 79),Z1517,(R Z2591 u122 122),Z3997⟩,⟨Z683,Z1774,(R u120 Z2901 120),Z4093⟩,⟨Z985,Z2011,Z3258,Z985⟩⟩,⟨⟨(R u1 Z37 1),(R u57 Z1242 57),Z2387,Z3817⟩,⟨(R u1 Z417 1),Z1571,Z2644,Z4018⟩,⟨Z830,(R u37 Z1874 37),(R u121 Z2935 121),Z4126⟩,⟨Z1031,(R u57 Z2076 57),Z3319,Z1031⟩⟩,⟨⟨Z88,Z1319,(R u79 Z2424 79),Z3911⟩,⟨Z512,(R u79 Z1599 79),(R u101 (R u85 Z2746 85) 101),Z4040⟩,⟨Z906,(R u37 Z1907 37),(R u121 Z3040 121),Z4148⟩,⟨(R u85 Z1069 85),Z2170,Z3449,(R u85 Z1069 85)⟩⟩,⟨⟨Z147,(R Z1390 u92 92),(R Z2485 u80 80),(R Z3955 u78 78)⟩,⟨(R u79 Z556 79),(R u101 (R u65 Z1698 65) 101),Z2824,Z4059⟩,⟨Z945,(R u37 Z1961 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z945⟩,⟨(R u85 Z1110 85),Z2222,Z3524,(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u96 Z1213 96),Z2344,Z3670⟩,⟨(R u79 Z344 79),(R Z1521 u32 32),Z2607,Z4001⟩,⟨(R Z696 u142 142),Z1791,(R u120 Z2907 120),Z4101⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2029,Z3262,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z43 1),(R u121 Z1265 121),Z2399,Z3825⟩,⟨Z455,(R u96 Z1583 96),Z2677,Z4024⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1889 101),(R u121 Z2939 121),Z4132⟩,⟨(R Z1039 u92 92),(R u121 (R u106 Z2093 106) 121),Z3325,(R Z1039 u92 92)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1339 u122 122),(R u79 Z2428 79),(R Z3941 u78 78)⟩,⟨(R (R Z534 u12 12) u15 15),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R Z2776 u56 56),Z4044⟩,⟨Z924,(R u37 Z1913 37),(R u57 Z3106 57),Z4158⟩,⟨(R u21 Z1078 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3488,(R u21 Z1078 21)⟩⟩,⟨⟨Z160,Z1447,(R u57 Z2490 57),Z3981⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z1724,(R u120 Z2838 120),(R Z4079 u100 100)⟩,⟨Z957,(R u37 Z1972 37),(R Z3205 u122 122),Z957⟩,⟨(R u21 Z1133 21),(R u76 Z2256 76),Z3601,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u96 Z1219 96),(R u106 Z2361 106),Z3703⟩,⟨(R Z400 u80 80),Z1533,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4006⟩,⟨(R (R u79 Z771 79) u80 80),(R Z1813 u100 100),(R u120 Z2911 120),(R Z4106 u100 100)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2046,(R u120 (R u96 Z3299 96) 120),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1277 121),Z2413,(R Z3896 u78 78)⟩,⟨(R (R Z481 u12 12) u42 42),(R u96 (R u79 Z1587 79) 96),Z2700,Z4028⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1894 101),(R u121 Z2943 121),Z4136⟩,⟨(R u21 Z1046 21),(R u121 Z2106 121),Z3359,(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z117 65),Z1353,Z2444,(R Z3945 u78 78)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u120 Z2792 120),Z4049⟩,⟨Z929,(R u101 Z1936 101),(R u57 Z3118 57),Z4167⟩,⟨(R u21 Z1085 21),Z2201,Z3500,(R u21 Z1085 21)⟩⟩,⟨⟨(R u76 Z175 76),(R u85 Z1478 85),Z2548,Z3985⟩,⟨(R (R (R u76 Z617 76) u80 80) u92 92),(R Z1737 u42 42),(R u120 Z2842 120),Z4085⟩,⟨Z968,(R u101 Z1986 101),(R Z3210 u122 122),Z968⟩,⟨(R u85 Z1156 85),(R u37 Z2291 37),Z3610,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u120 (R u96 Z1226 96) 120),(R Z2379 u78 78),Z3773⟩,⟨(R u1 Z408 1),Z1544,Z2639,Z4014⟩,⟨(R (R u79 Z775 79) u80 80),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z2926 57),(R Z4112 u100 100)⟩,⟨Z1021,(R u120 Z2053 120),(R u96 Z3306 96),Z1021⟩⟩,⟨⟨(R u65 Z68 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2417 79),Z3902⟩,⟨(R u76 Z499 76),Z1592,(R u37 (R u21 Z2720 21) 37),Z4034⟩,⟨Z898,(R u101 Z1901 101),(R u121 Z3036 121),Z4142⟩,⟨(R u85 Z1062 85),(R (R u106 Z2166 106) u122 122),Z3417,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3951 u78 78)⟩,⟨(R u76 Z547 76),(R u37 (R u1 Z1672 1) 37),Z2796,Z4055⟩,⟨Z936,(R u101 Z1940 101),(R u121 Z3143 121),Z936⟩,⟨(R u85 Z1105 85),Z2218,Z3517,(R u85 Z1105 85)⟩⟩,⟨⟨(R Z190 u100 100),Z1500,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3991⟩,⟨(R (R Z669 u69 69) u78 78),Z1765,(R u120 Z2890 120),Z4089⟩,⟨Z972,(R u101 Z1997 101),(R (R (R Z3232 u59 59) u64 64) u191 191),Z972⟩,⟨(R u85 Z1167 85),(R u101 Z2311 101),Z3639,(R u85 Z1167 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1182,Z2333,Z3663⟩,⟨(R u79 Z335 79),Z1518,(R Z2592 u122 122),Z3998⟩,⟨Z684,Z1782,(R u120 Z2902 120),Z4094⟩,⟨Z988,Z2016,Z3259,Z988⟩⟩,⟨⟨(R u1 Z38 1),(R u57 Z1245 57),Z2388,Z3820⟩,⟨(R u65 Z434 65),(R (R Z1577 u15 15) u32 32),Z2645,Z4020⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1878 37),(R u121 Z2936 121),Z4127⟩,⟨Z1034,(R u57 Z2080 57),Z3321,Z1034⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1336 u92 92) u122 122),Z2425,Z3913⟩,⟨Z528,(R u96 Z1634 96),Z2753,Z4041⟩,⟨Z920,(R u37 Z1908 37),(R u121 Z3041 121),Z4149⟩,⟨(R u85 Z1073 85),Z2181,Z3469,(R u85 Z1073 85)⟩⟩,⟨⟨Z151,(R Z1391 u92 92),(R Z2486 u80 80),(R Z3956 u78 78)⟩,⟨(R u79 Z557 79),(R u101 (R u65 Z1703 65) 101),(R Z2829 u56 56),Z4060⟩,⟨Z946,(R u37 Z1969 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z946⟩,⟨Z1129,(R u106 Z2250 106),Z3525,Z1129⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 Z1216 96),Z2345,Z3689⟩,⟨(R u79 Z346 79),(R Z1524 u32 32),Z2610,Z4002⟩,⟨(R Z697 u142 142),Z1808,(R u120 Z2908 120),Z4102⟩,⟨(R (R Z1012 u52 52) u148 148),(R Z2034 u56 56),Z3263,(R (R Z1012 u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z44 1),(R u121 Z1268 121),Z2409,Z3854⟩,⟨Z459,(R u96 Z1584 96),(R u120 Z2680 120),Z4025⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1890 101),(R u121 Z2940 121),Z4133⟩,⟨(R Z1040 u92 92),(R u121 (R u106 Z2096 106) 121),Z3327,(R Z1040 u92 92)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1340 u92 92) u122 122),Z2429,(R Z3942 u78 78)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u96 (R Z1654 u92 92) 96),(R Z2777 u56 56),Z4045⟩,⟨Z926,(R u37 Z1915 37),(R u57 Z3111 57),Z4159⟩,⟨(R u21 Z1080 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3489,(R u21 Z1080 21)⟩⟩,⟨⟨(R Z162 u12 12),(R u21 Z1449 21),Z2511,Z3982⟩,⟨(R (R u76 Z613 76) u80 80),Z1725,(R u120 Z2839 120),(R Z4080 u100 100)⟩,⟨Z959,(R u37 Z1974 37),(R Z3206 u122 122),Z959⟩,⟨(R u21 Z1140 21),(R u106 (R u76 Z2262 76) 106),Z3602,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u96 Z1222 96),(R u106 Z2366 106),Z3704⟩,⟨(R Z401 u80 80),(R u96 Z1537 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4007⟩,⟨(R (R u79 Z772 79) u80 80),(R Z1814 u100 100),(R u57 Z2923 57),(R Z4107 u100 100)⟩,⟨Z1016,(R u120 Z2047 120),(R u96 Z3300 96),Z1016⟩⟩,⟨⟨(R u65 Z64 65),Z1288,Z2414,Z3899⟩,⟨(R u76 Z488 76),(R u96 Z1588 96),(R u37 (R u21 Z2710 21) 37),Z4029⟩,⟨Z883,(R u101 Z1895 101),(R u121 Z2944 121),Z4139⟩,⟨(R u21 Z1053 21),(R u106 Z2147 106),Z3380,(R u21 Z1053 21)⟩⟩,⟨⟨(R u65 Z118 65),Z1358,(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3947 u78 78)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u120 Z2793 120),Z4051⟩,⟨Z930,(R u101 Z1937 101),(R u121 Z3132 121),Z930⟩,⟨(R u21 Z1086 21),Z2204,Z3501,(R u21 Z1086 21)⟩⟩,⟨⟨(R u76 Z178 76),(R u85 Z1481 85),Z2560,Z3986⟩,⟨(R (R Z644 u5 5) u15 15),(R u106 Z1755 106),Z2850,Z4086⟩,⟨Z969,(R u101 Z1988 101),Z3211,Z969⟩,⟨(R u85 Z1157 85),(R Z2299 u173 173),Z3613,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u120 (R u96 Z1228 96) 120),Z2382,Z3774⟩,⟨(R u1 Z411 1),(R Z1551 u78 78),Z2641,Z4015⟩,⟨(R u79 Z776 79),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u57 Z2927 57),(R Z4113 u100 100)⟩,⟨Z1022,(R u120 Z2057 120),(R u120 (R u96 Z3310 96) 120),Z1022⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u79 Z2418 79),Z3904⟩,⟨(R u106 (R u76 Z500 76) 106),(R u79 Z1596 79),(R u101 (R u85 Z2736 85) 101),Z4036⟩,⟨Z899,(R u101 (R Z1904 u69 69) 101),(R u121 Z3037 121),Z4143⟩,⟨(R u85 Z1064 85),(R (R u106 Z2167 106) u122 122),Z3424,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3952 u78 78)⟩,⟨(R u76 Z548 76),(R u37 (R u1 Z1677 1) 37),Z2804,Z4056⟩,⟨Z941,Z1958,(R u121 Z3144 121),Z941⟩,⟨(R u85 Z1106 85),Z2219,Z3519,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z270 u5 5),Z1506,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3992⟩,⟨Z672,Z1770,(R u120 Z2893 120),Z4090⟩,⟨Z980,(R u101 Z1998 101),(R (R (R Z3233 u59 59) u64 64) u191 191),Z980⟩,⟨(R u85 Z1168 85),(R u101 Z2316 101),Z3641,(R u85 Z1168 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
