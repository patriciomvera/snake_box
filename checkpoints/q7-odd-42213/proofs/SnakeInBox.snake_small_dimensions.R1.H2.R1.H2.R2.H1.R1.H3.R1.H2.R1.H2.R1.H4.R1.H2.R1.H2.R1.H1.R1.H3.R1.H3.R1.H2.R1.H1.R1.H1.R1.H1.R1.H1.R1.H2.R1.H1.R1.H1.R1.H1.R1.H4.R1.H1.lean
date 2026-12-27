import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2539998 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1564847) (lf 1013431976714698912) (lf 3506557)) (node (lf 10134659219) (lf 972891882211803272) (lf 140203773452495) (lf 16644636744)) (node (lf 15100813457) (lf 5704933395) (lf 140204511576254) (lf 15100813457)) (node (lf 26941055115281) (lf 14967070875) (lf 3424585) (lf 26941055115281))) (node (node (lf 13221568645) (lf 1630403) (lf 131407143297191) (lf 12080840756)) (node (lf 810731505810817156) (lf 14832771277) (lf 132507124760752) (lf 810731505810817156)) (node (lf 30239724216359) (lf 972894631594852500) (lf 3383707) (lf 30239724216359)) (node (lf 33538661720085) (lf 68725718556701) (lf 3359063) (lf 33538661720085))) (node (node (lf 11208417415) (lf 7822338331541218279556) (lf 2056427) (lf 2031644)) (node (lf 10268893321) (lf 14027448463) (lf 8523849851) (lf 10268893321)) (node (lf 10920940892388331913224) (lf 999917878962077846) (lf 3408169) (lf 10920940892388331913224)) (node (lf 2039991) (lf 53332690001999) (lf 3539297) (lf 2039991))) (node (node (lf 9731956871) (lf 118211393151111) (lf 9298240007368015970476) (lf 123157516910646)) (node (lf 85837127537679366701088780) (lf 62128917192721) (lf 139105067180253) (lf 85837127537679366701088780)) (node (lf 12684992653) (lf 119311307448473) (lf 3359031) (lf 12684992653)) (node (lf 1548349) (lf 14967038159) (lf 3375473) (lf 1548349)))) (node (node (node (lf 1204359) (lf 17114325175) (lf 1892579) (lf 3408255)) (node (lf 12013756563) (lf 1794253) (lf 8855513644349823500462) (lf 16644735060)) (node (lf 811043) (lf 14698586323) (lf 3187075) (lf 811043)) (node (lf 11879702673) (lf 53332555817045) (lf 3162443) (lf 11879702673))) (node (node (lf 13221798021) (lf 46734412161093) (lf 1071983720075411622) (lf 13423018056)) (node (lf 47832446984199) (lf 15906480325) (lf 1007667) (lf 47832446984199)) (node (lf 56627600613383) (lf 52232641470487) (lf 3178773) (lf 56627600613383)) (node (lf 1387137825643986964) (lf 123709890928845) (lf 3490135) (lf 1387137825643986964))) (node (node (lf 40134925950983) (lf 56630687899719) (lf 62129722466349) (lf 1925283)) (node (lf 14563942553) (lf 16040845519) (lf 8523833403) (lf 14563942553)) (node (lf 1925293) (lf 136903762043093) (lf 3162411) (lf 1925293)) (node (lf 16711590057) (lf 69825364418639) (lf 3359079) (lf 16711590057))) (node (node (lf 11745222791) (lf 8486466157489704943750) (lf 62129856897071) (lf 13422362691)) (node (lf 855771900466610318) (lf 123709085573265) (lf 1139548160517701820) (lf 855771900466610318)) (node (lf 7449600047) (lf 136904298930329) (lf 3506487) (lf 7449600047)) (node (lf 68723570810925) (lf 1843297) (lf 3482023) (lf 68723570810925)))) (node (node (node (lf 1089541) (lf 1548465) (lf 129757540286628) (lf 3539327)) (node (lf 46732801122323) (lf 1053962173398220994) (lf 13577312605488510992464) (lf 139653010145376)) (node (lf 1859747) (lf 1744981) (lf 3293443) (lf 1859747)) (node (lf 16174686377) (lf 51133398294557) (lf 3342667) (lf 16174686377))) (node (node (lf 2617434119) (lf 13758963909) (lf 62129453998121) (lf 15436284006)) (node (lf 10268893319) (lf 6376005711) (lf 1666398938913718322) (lf 10268893319)) (node (lf 6715398561535624495238) (lf 1540278906820018198) (lf 3293467) (lf 6715398561535624495238)) (node (lf 34638307680279) (lf 1008927827197329612) (lf 3490139) (lf 34638307680279))) (node (node (lf 84122371432583) (lf 98531217821735768159698950) (lf 16175177933) (lf 16912769148)) (node (lf 1270046982634954770) (lf 62127843434569) (lf 17114816731) (lf 1270046982634954770)) (node (lf 7315267629) (lf 123709622509721) (lf 3326251) (lf 7315267629)) (node (lf 16711491737) (lf 140202833862871) (lf 3506535) (lf 16711491737))) (node (node (lf 114908697059465) (lf 12101532530700077023240) (lf 69826438291503) (lf 2031683)) (node (lf 999903581216882830) (lf 132506252353741) (lf 69827243532351) (lf 999903581216882830)) (node (lf 11745419407) (lf 1794139) (lf 3277117) (lf 11745419407)) (node (lf 16980091067) (lf 12986944728738600452128) (lf 3252619) (lf 16980091067)))) (node (node (node (lf 4630683653) (lf 581699) (lf 13208364209916567371814) (lf 1245212)) (node (lf 10182836931262867980292) (lf 7315497029) (lf 13577312604388730732592) (lf 2031851)) (node (lf 10773096719422698307588) (lf 1531274456545656852) (lf 3449251) (lf 10773096719422698307588)) (node (lf 3691405331) (lf 53332555767837) (lf 3424597) (lf 3691405331))) (node (node (lf 11208302727) (lf 13490495621) (lf 1007723) (lf 2031768)) (node (lf 14429642899) (lf 100949364644900102929432590) (lf 1859795) (lf 14429642899)) (node (lf 26940786647049) (lf 119311441649815) (lf 3211553) (lf 26940786647049)) (node (lf 1396146124410372118) (lf 1135030266232471756) (lf 3440993) (lf 1396146124410372118))) (node (node (lf 110511187435657) (lf 127008023060679) (lf 132507057627309) (lf 16644472884)) (node (lf 119859250946194) (lf 62128917192781) (lf 1711436586065690716) (lf 119859250946194)) (node (lf 11879686309) (lf 123709622493385) (lf 3424565) (lf 11879686309)) (node (lf 94905178124558541550665754) (lf 140202699612375) (lf 3342701) (lf 94905178124558541550665754))) (node (node (lf 7674638256168252833928) (lf 972891882211819716) (lf 132507192058031) (lf 117661166649416)) (node (lf 10805780625) (lf 8855378520966094717072) (lf 1720444884831944766) (lf 10805780625)) (node (lf 16040452239) (lf 14832853203) (lf 3293511) (lf 16040452239)) (node (lf 69823216705591) (lf 123710025212113) (lf 3375485) (lf 69823216705591))))) (node (node (node (node (lf 1106053) (lf 17114325167) (lf 1013431976446263456) (lf 3539325)) (node (lf 10403094675) (lf 12175328519692063703106) (lf 140203773452463) (lf 117661971955796)) (node (lf 1843361) (lf 6107619411) (lf 140203706269886) (lf 1843361)) (node (lf 62125695672361) (lf 14698569883) (lf 3457353) (lf 62125695672361))) (node (node (lf 10000375941) (lf 1728707) (lf 130857387704518) (lf 12215058486)) (node (lf 954862087049461892) (lf 15906513101) (lf 132506990543024) (lf 954862087049461892)) (node (lf 56628003282983) (lf 990909030104334484) (lf 3178761) (lf 56628003282983)) (node (lf 11363464594523139899412) (lf 123709890978005) (lf 3408215) (lf 11363464594523139899412))) (node (node (lf 13355901063) (lf 1630279) (lf 1941613) (lf 12215148598)) (node (lf 14563877015) (lf 14966972615) (lf 8389615707) (lf 14563877015)) (node (lf 10994736881380318609442) (lf 999917328870719638) (lf 3424553) (lf 10994736881380318609442)) (node (lf 16711606425) (lf 69825498701911) (lf 3228003) (lf 16711606425))) (node (node (lf 96216999387271) (lf 127008023044231) (lf 1957999) (lf 16644489270)) (node (lf 85837127663781805736230924) (lf 123709085573321) (lf 139105000063196) (lf 85837127663781805736230924)) (node (lf 15906218125) (lf 136903762026649) (lf 3408183) (lf 15906218125)) (node (lf 33539064504349) (lf 17114587351) (lf 3408241) (lf 33539064504349)))) (node (node (node (lf 1597575) (lf 17114325167) (lf 15839543492) (lf 3441023)) (node (lf 14161240211) (lf 1695939) (lf 9372026984762365821102) (lf 16644751446)) (node (lf 1351843) (lf 14295916691) (lf 3195139) (lf 1351843)) (node (lf 16174686383) (lf 68725987057755) (lf 3195211) (lf 16174686383))) (node (node (lf 7231862348606289805445) (lf 42336097181701) (lf 62129454243913) (lf 14228324436)) (node (lf 1252047976952643590) (lf 15906611405) (lf 811091) (lf 1252047976952643590)) (node (lf 56628540203047) (lf 52232641372183) (lf 3227925) (lf 56628540203047)) (node (lf 1387141674136010772) (lf 139103322218709) (lf 3539287) (lf 1387141674136010772))) (node (node (lf 40134925950981) (lf 47833655336967) (lf 13429734148749316948012) (lf 16107462768)) (node (lf 14563877001) (lf 16040714383) (lf 17114833147) (lf 14563877001)) (node (lf 1532079) (lf 119311441764505) (lf 3244331) (lf 1532079)) (node (lf 1384601) (lf 123710025195735) (lf 3408231) (lf 1384601))) (node (node (lf 13892706439) (lf 1646665) (lf 69826572574799) (lf 14228676692)) (node (lf 999887088542466190) (lf 132505178595473) (lf 139104060407996) (lf 999887088542466190)) (node (lf 11879702695) (lf 136903761928345) (lf 3522871) (lf 11879702695)) (node (lf 68723570810909) (lf 53332689952801) (lf 3359091) (lf 68723570810909)))) (node (node (node (lf 1409359877) (lf 1548449) (lf 15839297700) (lf 10201726992)) (node (lf 29139004465157) (lf 1679437) (lf 13577312605488510992432) (lf 131956831289446)) (node (lf 1351717) (lf 1531274456545771588) (lf 3326211) (lf 1351717)) (node (lf 16174686353) (lf 68725718605853) (lf 3359055) (lf 16174686353))) (node (node (lf 4764917767) (lf 112713432342661) (lf 893035) (lf 1245291)) (node (lf 12282175639) (lf 7449731143) (lf 2056419) (lf 12282175639)) (node (lf 8486285992611741450374) (lf 1540282755446259734) (lf 3326235) (lf 8486285992611741450374)) (node (lf 34638307581975) (lf 1135030266232520916) (lf 3318163) (lf 34638307581975))) (node (node (lf 110511187370119) (lf 118211393167559) (lf 16175177901) (lf 116559507521576)) (node (lf 1270064574820999186) (lf 62128917192783) (lf 17114816699) (lf 1270064574820999186)) (node (lf 4094009381) (lf 136903762043081) (lf 3178801) (lf 4094009381)) (node (lf 4228358203) (lf 15101321431) (lf 3539303) (lf 4228358203))) (node (node (lf 6493974569610265067656) (lf 12101532530700077006856) (lf 110620845065368920025317422) (lf 2031811)) (node (lf 1318945) (lf 123709085556881) (lf 69826438225983) (lf 1318945)) (node (lf 16040452263) (lf 6376104027) (lf 3350935) (lf 16040452263)) (node (lf 16980091061) (lf 1585320401457250336) (lf 3449251) (lf 16980091061)))) (node (node (node (lf 4630814725) (lf 680003) (lf 13208337187768711561254) (lf 1245219)) (node (lf 117108257235091) (lf 7315628109) (lf 132507124990128) (lf 16644964464)) (node (lf 11611185285) (lf 121510599237829) (lf 3482023) (lf 11611185285)) (node (lf 6863008549520194945170) (lf 68725987057741) (lf 3473749) (lf 6863008549520194945170))) (node (node (lf 13355786375) (lf 14295867589) (lf 1941739) (lf 16912679036)) (node (lf 14429642887) (lf 14027448519) (lf 137454121795762) (lf 14429642887)) (node (lf 10920940892388331929636) (lf 999917878962176198) (lf 3178789) (lf 10920940892388331929636)) (node (lf 12819292327) (lf 1826911) (lf 3473761) (lf 12819292327))) (node (node (lf 110512261243017) (lf 118210990497927) (lf 16980484301) (lf 13087719478)) (node (lf 33537051025429) (lf 62128917192777) (lf 1711436586065690684) (lf 33537051025429)) (node (lf 15906250925) (lf 136904298930389) (lf 3473717) (lf 15906250925)) (node (lf 12819325083) (lf 14967070935) (lf 3211631) (lf 12819325083))) (node (node (lf 1812111379) (lf 7969930299079227113608) (lf 140203907735759) (lf 123158724870216)) (node (lf 1319065) (lf 1728595) (lf 1720444884026638398) (lf 1319065)) (node (lf 1450033) (lf 16846135515) (lf 3342663) (lf 1450033)) (node (lf 69823216672815) (lf 1013431976714764496) (lf 3391869) (lf 69823216672815))))) (node (node (node (node (lf 1204357) (lf 2089151) (lf 1013430876934635680) (lf 3359103)) (node (lf 12013707411) (lf 1695949) (lf 131407143362735) (lf 15772319828)) (node (lf 15100813465) (lf 5839151123) (lf 1148555359906676926) (lf 15100813465)) (node (lf 62125695639569) (lf 9224371956933029675162) (lf 3490121) (lf 62125695639569))) (node (node (lf 11074183301) (lf 1859779) (lf 130857387704486) (lf 1245251)) (node (lf 1237015) (lf 14027432077) (lf 1007715) (lf 1237015)) (node (lf 30239321546759) (lf 990910679573102740) (lf 3490067) (lf 30239321546759)) (node (lf 1387141674136125476) (lf 139103322218715) (lf 3424599) (lf 1387141674136125476))) (node (node (lf 13356032135) (lf 47834058006599) (lf 68727060930637) (lf 1597603)) (node (lf 10805780629) (lf 16040714439) (lf 8389615675) (lf 10805780629)) (node (lf 1433773) (lf 123709622509781) (lf 3457321) (lf 1433773)) (node (lf 1482905) (lf 69825498701903) (lf 3309923) (lf 1482905))) (node (node (lf 11745239183) (lf 7896134315035445444742) (lf 69826572574823) (lf 138550679928886)) (node (lf 10805797015) (lf 132505178595529) (lf 139105000063164) (lf 10805797015)) (node (lf 1433647) (lf 136904298930377) (lf 3424567) (lf 1433647)) (node (lf 68723570860085) (lf 17114587343) (lf 3441009) (lf 68723570860085)))) (node (node (node (lf 1597587) (lf 1564861) (lf 15839543460) (lf 3473791)) (node (lf 1220629) (lf 1794255) (lf 9372022478413690945710) (lf 16644833376)) (node (lf 1368227) (lf 14698602707) (lf 3227907) (lf 1368227)) (node (lf 11879686289) (lf 53332555816989) (lf 3244363) (lf 11879686289))) (node (node (lf 1543577607) (lf 46734143692805) (lf 62129454243881) (lf 14362542166)) (node (lf 10268893331) (lf 14832738445) (lf 811059) (lf 10268893331)) (node (lf 56628540137479) (lf 1540282755446358086) (lf 3211543) (lf 56628540137479)) (node (lf 12685058213) (lf 139103322218701) (lf 3391835) (lf 12685058213))) (node (node (lf 40134926016521) (lf 56629748359175) (lf 13429788191944845393964) (lf 2031651)) (node (lf 7969714099905612644488) (lf 1712209) (lf 16980599003) (lf 7969714099905612644488)) (node (lf 1053944579064430754) (lf 123709622509769) (lf 3260715) (lf 1053944579064430754)) (node (lf 2039977) (lf 15101321435) (lf 3424615) (lf 2039977))) (node (node (lf 13892968591) (lf 44535120453701) (lf 69826572574767) (lf 15435874371)) (node (lf 999903581619568790) (lf 123709085556937) (lf 2089087) (lf 999903581619568790)) (node (lf 11879702671) (lf 9150593986187843240136) (lf 3391803) (lf 11879702671)) (node (lf 68723570745373) (lf 1585320401457348688) (lf 3391859) (lf 68723570745373)))) (node (node (node (lf 4630585349) (lf 104466222547104) (lf 1892455) (lf 116557896908816)) (node (lf 46732801187861) (lf 7315529805) (lf 111225344864161882050265136) (lf 16644882534)) (node (lf 29140078370853) (lf 1531274456545771540) (lf 3350935) (lf 29140078370853)) (node (lf 3691421747) (lf 53332555767885) (lf 3375445) (lf 3691421747))) (node (node (lf 9597689991) (lf 14295834821) (lf 909419) (lf 1925272)) (node (lf 14429659287) (lf 5302181903) (lf 2056403) (lf 14429659287)) (node (lf 1384489) (lf 12617996332616565440534) (lf 3440925) (lf 1384489)) (node (lf 1396149973036711974) (lf 1135030266232520908) (lf 3375457) (lf 1396149973036711974))) (node (node (lf 84122371432581) (lf 127007486189767) (lf 139104396091597) (lf 16644374568)) (node (lf 14698111123) (lf 53331750395977) (lf 2072701) (lf 14698111123)) (node (lf 7315365933) (lf 119311441666201) (lf 3375413) (lf 7315365933)) (node (lf 4094124059) (lf 15101321423) (lf 3178861) (lf 4094124059))) (node (node (lf 7674638247921714299016) (lf 119310502125765) (lf 140203907735783) (lf 16913031292)) (node (lf 53328528777233) (lf 132506252353737) (lf 1720444884832075870) (lf 53328528777233)) (node (lf 12819226767) (lf 104576584825608357357961242) (lf 3547567) (lf 12819226767)) (node (lf 16980091053) (lf 1585320401323032608) (lf 3187075) (lf 16980091053)))) (node (node (node (lf 10000343173) (lf 811075) (lf 13208364209916567142438) (lf 1335448)) (node (lf 117108257235077) (lf 7315496973) (lf 1085498367919390896) (lf 16913465468)) (node (lf 6641602578041397330052) (lf 990910679573217476) (lf 3514795) (lf 6641602578041397330052)) (node (lf 1482805) (lf 53332555702301) (lf 3490133) (lf 1482805))) (node (node (lf 11208351879) (lf 13758931077) (lf 1958123) (lf 17046896766)) (node (lf 10268893333) (lf 14966989007) (lf 2040024) (lf 10268893333)) (node (lf 10920940888539839889416) (lf 999917878962176150) (lf 3227941) (lf 10920940888539839889416)) (node (lf 855784546461073558) (lf 53332690034775) (lf 3490145) (lf 855784546461073558))) (node (node (lf 7379454313395251101828) (lf 127007083520135) (lf 16980484269) (lf 116560447045686)) (node (lf 51129505521685) (lf 53331750363153) (lf 1711436586065559612) (lf 51129505521685)) (node (lf 12684992677) (lf 123709622493337) (lf 3506485) (lf 12684992677)) (node (lf 12550824091) (lf 17114587355) (lf 3285391) (lf 12550824091))) (node (node (lf 1812127763) (lf 972888033719779464) (lf 140203907735727) (lf 126457259802696)) (node (lf 15100813465) (lf 5839167571) (lf 140204511707358) (lf 15100813465)) (node (lf 26941189333009) (lf 14832853147) (lf 3375433) (lf 26941189333009)) (node (lf 1564859) (lf 8302034753247350751392) (lf 3416479) (lf 1564859))))) (node (node (node (node (lf 1597573) (lf 17114325179) (lf 13060772241828601151522) (lf 3383707)) (node (lf 12013723795) (lf 1679555) (lf 9372026984762366017742) (lf 131955623329876)) (node (lf 303139) (lf 14430150867) (lf 3162371) (lf 303139)) (node (lf 11216124826914795126800) (lf 1810525) (lf 3539273) (lf 11216124826914795126800))) (node (node (lf 13221666949) (lf 1613893) (lf 127008761233574) (lf 1597592)) (node (lf 47832446984211) (lf 14832738501) (lf 1007699) (lf 47832446984211)) (node (lf 56628540153895) (lf 1761367) (lf 3522835) (lf 56628540153895)) (node (lf 1387141674136125460) (lf 139103053766869) (lf 3473751) (lf 1387141674136125460))) (node (node (lf 1122313) (lf 56630151028807) (lf 68727060930605) (lf 14228414548)) (node (lf 10268876937) (lf 13893165199) (lf 8523833435) (lf 10268876937)) (node (lf 1532077) (lf 119311441764553) (lf 3522857) (lf 1532077)) (node (lf 2039989) (lf 69825364451415) (lf 3342691) (lf 2039989))) (node (node (lf 13892722831) (lf 8486430125394151096454) (lf 62129856897103) (lf 139650191573046)) (node (lf 10805764239) (lf 132506252353743) (lf 139104999932092) (lf 10805764239)) (node (lf 7449468967) (lf 123709622395033) (lf 3473719) (lf 7449468967)) (node (lf 33538661785629) (lf 9371954918371161194702) (lf 3457393) (lf 33538661785629)))) (node (node (node (lf 873787397950718084) (lf 1564849) (lf 15168209060) (lf 3506559)) (node (lf 29139004465171) (lf 1794243) (lf 1974385) (lf 138553498501216)) (node (lf 1466531) (lf 14430134419) (lf 3252619) (lf 1466531)) (node (lf 16174686381) (lf 68725718605909) (lf 3293515) (lf 16174686381))) (node (node (lf 4764803079) (lf 11953832472922519257092) (lf 57731273269289) (lf 15033630816)) (node (lf 118207768879251) (lf 1695823) (lf 679987) (lf 118207768879251)) (node (lf 127005875364007) (lf 1540282755446358038) (lf 3326231) (lf 127005875364007)) (node (lf 1499191) (lf 139103053717709) (lf 3440987) (lf 1499191))) (node (node (lf 9740205138888510980100) (lf 56630687883271) (lf 16980517101) (lf 2031779)) (node (lf 1269787) (lf 53331750412361) (lf 16980598971) (lf 1269787)) (node (lf 4094042157) (lf 136904298930391) (lf 3309867) (lf 4094042157)) (node (lf 2039961) (lf 123710025162959) (lf 3457383) (lf 2039961))) (node (node (lf 927837190414786694) (lf 12101532530700077023300) (lf 69826438291535) (lf 16107724912)) (node (lf 999903581619536014) (lf 132505178579145) (lf 69827243663455) (lf 999903581619536014)) (node (lf 12819226791) (lf 8265118743802991411352) (lf 3178813) (lf 12819226791)) (node (lf 11658900734477227884572) (lf 1585320401457348640) (lf 3506547) (lf 11658900734477227884572)))) (node (node (node (lf 2483200005) (lf 565315) (lf 13208364209916567371846) (lf 16644177936)) (node (lf 46732801122309) (lf 6241755205) (lf 13577312605488242360368) (lf 2031723)) (node (lf 29139809902597) (lf 1531270608053633044) (lf 3416479) (lf 29139809902597)) (node (lf 3959873587) (lf 68725987057749) (lf 3391829) (lf 3959873587))) (node (node (lf 10134560903) (lf 117111478853765) (lf 876643) (lf 16107372656)) (node (lf 118207768879239) (lf 7449731087) (lf 2056371) (lf 118207768879239)) (node (lf 26940786663433) (lf 122610110881991) (lf 3522845) (lf 26940786663433)) (node (lf 1396149973036711958) (lf 1135028616763703500) (lf 3408225) (lf 1396149973036711958))) (node (node (lf 110511187370117) (lf 113812943986823) (lf 139104396091565) (lf 116560312827956)) (node (lf 14698373275) (lf 62127843418185) (lf 68726792364093) (lf 14698373275)) (node (lf 7315234829) (lf 136903762043033) (lf 3391797) (lf 7315234829)) (node (lf 8254890043) (lf 17114603743) (lf 3309933) (lf 8254890043))) (node (node (lf 7674638256168252850312) (lf 119311039013061) (lf 132507192058063) (lf 116561655005256)) (node (lf 158331889221648) (lf 8855446076609906966728) (lf 1720444884832075838) (lf 158331889221648)) (node (lf 16040583343) (lf 14967087323) (lf 3178821) (lf 16040583343)) (node (lf 1564735) (lf 123710025212121) (lf 3219847) (lf 1564735)))) (node (node (node (lf 11074084997) (lf 1614019) (lf 127008828350631) (lf 11275534376)) (node (lf 117110136316053) (lf 14027432133) (lf 1085498367919390896) (lf 17047683198)) (node (lf 1368103) (lf 990910679573217428) (lf 3547567) (lf 1368103)) (node (lf 33538661834773) (lf 68725987057693) (lf 3539285) (lf 33538661834773))) (node (node (lf 13355835527) (lf 14295801989) (lf 1925347) (lf 12214255644)) (node (lf 10805780631) (lf 16040730831) (lf 2056315) (lf 10805780631)) (node (lf 10920940892388331929608) (lf 972895731106496662) (lf 3375401) (lf 10920940892388331929608)) (node (lf 1499289) (lf 69825498701915) (lf 3514795) (lf 1499289))) (node (node (lf 112161729912964) (lf 127008023109831) (lf 15906480301) (lf 117659958689846)) (node (lf 51131384602653) (lf 62127843385361) (lf 1711436585126035516) (lf 51131384602653)) (node (lf 15906218149) (lf 136903762026697) (lf 3522869) (lf 15906218149)) (node (lf 16845856923) (lf 140202699579599) (lf 3342703) (lf 16845856923))) (node (node (lf 82814444134824463330082835) (lf 972891882211819656) (lf 132507191861423) (lf 131954818023496)) (node (lf 1319057) (lf 6107603027) (lf 140204511707326) (lf 1319057)) (node (lf 62125695688745) (lf 16846151899) (lf 3408201) (lf 62125695688745)) (node (lf 17114325179) (lf 1013431976714764448) (lf 3441021) (lf 17114325179))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13e2350c2490659 0xbf419746a38982 0x7fc101814c8d4b 0x80e25384f883ff) (w 0x1682353c3df0675 0x12b40dc46a98c0e 0x14742e785690836 0xccc2d385a90a36)) (q (w 0x146e124842f024e 0x17ea355c6070ac1 0x1abe2db86ad8bfa 0x4840da46b189b2) (w 0x152c08c814303f6 0x1434284850f0a76 0x13da29dc0010a0e 0x12d427e46b388ca))) (q (q (w 0x1ade22784e28d6b 0x12a40db46b9899a 0x182c2b486bb89f2 0x16942d485190a3a) (w 0x1afe257832e8d7b 0x138a360c4b5063d 0xbf418a46c38996 0x1b1e05a833c8d8b)) (q (w 0xd02364c6070c09 0x178a365c3cf04a6 0x124426c86cd8d5a 0x7f4100814c8d9f) (w 0xd8c1b5867683fb 0x1a041b086888da3 0xd7c31546d18da2 0x1b4636886390c52)))) (q (q (q (w 0x19ee1b583690cf5 0x19ec34683670d01 0x1b4e1b2862e8cf7 0x19ee33d86390c52) (w 0x165236ac4cb09cd 0x1a3236bc5a10c0e 0x17cc29a46d98206 0x79c0d180e30ab2)) (q (w 0x68e2fb858a81c7 0x14d60e781cb0ca9 0x16d236dc1f30da9 0x1b7e30286dd8c0e) (w 0x17ae29085eb0961 0x156224ac4430929 0x81428046e18be6 0x169a372c3e30dc7))) (q (q (w 0x165a2d3c5cf0bd2 0x1ba62db86e78bfa 0x109a36ec6dd0b41 0x16fc2de46eb84b2) (w 0x1bb612c833e8b7b 0x14d430f81cd0c71 0x1bc62f985988ddf 0xcb4379c4a709e9)) (q (w 0x1bde26584e48deb 0x2aa37cc6070bf1 0xbd4202452d8a5a 0x1bf630385e08df7) (w 0x178a37fc44f09d5 0x16cc2c747018bfa 0x1c0e0a182830a9e 0xad615a82b70de9))))) (q (q (q (q (w 0xade0a185150aa1 0x5322a8c20501dd 0xf8c36346f5899e 0x14be28a852e8d8f) (w 0x3a382c5fd0aad 0x1572339c64f0ce6 0x1a2a383c59d0b7e 0x19e2384c35506d6)) (q (w 0x19e6384868106ae 0x1c2618c86e907e9 0xd02385c5bf0b39 0x181c2e4470d87a6) (w 0xe1626683848e1f 0x18122a7c54f0285 0xdf41ff46058dfa 0x40c1eb85508dfb))) (q (q (w 0x1c46101832e8aa3 0x1372370c6e10bfd 0x8d41904713873e 0x1c5e02c80cc8e2b) (w 0x1c6614f82a30815 0x150238dc23b0639 0xf9a38ec5570bfa 0x3a416183e78702)) (q (w 0x8d4207471f81de 0x1c8e0e086228e43 0x69a392c35f0979 0xebc38d4727895e) (w 0x1ca607980ee8e37 0x11cc14181a30bb5 0x3cc03b86128347 0x16962f985a48bb7)))) (q (q (q (w 0x1602395c32d0c16 0x1cbe2dc872d8be6 0x1592398c4cb09f9 0x6d42b2c60b0be6) (w 0x1342ed473389f2 0x16d413883f3008e 0x160413845db8afa 0x184c2dc804d0a32)) (q (w 0x3bc07980ff07e6 0x14842b081b9014a 0xf0c16d84310bb6 0x140c250863d0c6e) (w 0x188c0b7816b032a 0x71c0e081310c42 0x47c08686ef026a 0x12862f8850c82d7))) (q (q (w 0x102c207815f08c1 0x16061cf86188ac3 0x150e2f285f30a85 0x12842c645db8276) (w 0x1362250c2830002 0xfb22f2c5210bf2 0x17ec26e46b18d62 0x1abc26e47358a2e)) (q (w 0x16062c083f48e6f 0x5aa39cc1950349 0x99416382bb0586 0x18a425e83490c5a) (w 0x11412182210e4a 0xf0c196416b8842 0x1cf6221840a8e77 0x1cfe2cb85fd0afd)))))) (q (q (q (q (q (w 0x10323a0c3990c31 0x6540da474388b6 0x144e28a85128e8b 0x145630785bd07d9) (w 0x15a43a3c5bf0b51 0x14242bb822e8e93 0x15de26684ba845f 0x1d2e1cc80950629)) (q (w 0x14842ca874d8c32 0x90c1e1832d0b42 0x14860b5862b05fa 0x14843a7c1c70c41) (w 0x103c08981a88a43 0x16dc11385170aae 0x25416e83f50e12 0x3fc30c86130732))) (q (q (w 0x5bc394862901de 0x6540e6813102e2 0x107c022810d035e 0x12f419b833904b2) (w 0x18f43a785210c5a 0xce6391816b0c56 0x4c4290c1350ddd 0xcdc281816f0376)) (q (w 0x43417e862d097a 0x1cf42f24729808a 0x18b413a832d0b42 0xb0c19b84bf04ca) (w 0x5bc28184ff0776 0x43412182210262 0x107c29081c1008a 0x18ac19c8729072e)))) (q (q (q (w 0x179625e842102d6 0x16a428e85690e89 0x18822d4c1f7065a 0x4c417e85a90392) (w 0xeec0b7862d0c46 0x13f427f83370376 0x43412184cb097a 0x18ea0e4c045023e)) (q (w 0x18ac19c81c90bca 0x12f20b5c42102d6 0xbf419641c9866e 0x7260e48502866f) (w 0x53219cc3490979 0x1d240dc44d389a6 0x17962df85848b53 0x17fa394c2e107e5))) (q (q (w 0x129c18a46f18de2 0x14742ff859d09ba 0x14762ac855d0a32 0x1436287850d0001) (w 0x12bc28c85990629 0x147426e81a70bfe 0x110c08984128a1f 0xc5436b873a8a33)) (q (w 0x1754225455985fa 0x162614185890a12 0x15aa2a3c51f0a8d 0x10c4138456b8a3e) (w 0x147c2af459985b6 0x147628e81a68a3f 0x152c0a1455f8952 0x17fe25681b48a97))))) (q (q (q (q (w 0x1cf60da81f70a09 0x179a2c6c58d0505 0x1d262dd85e78bd2 0x17a42c147518932) (w 0x226044819a8b07 0xc4a3a9c45d0819 0x141c0004395872a 0x17a42a245098a12)) (q (w 0x411785068a8b 0x141e2d48330845f 0x13fa269c44109a5 0x6540dc47558996) (w 0x1d66183833c8eaf 0x14123adc23f081d 0x12a426e475d8412 0x155c2fd875f834e))) (q (q (w 0x1b741f945178a2e 0x8fc19245578666 0x1d8611a82808bf7 0x1d7a3b1c2350639) (w 0x5aa3b2c6010aba 0xb6c2ab416b839e 0x2541cc85588ecf 0x7ac04a851c8ab3)) (q (w 0x1da602382708a3b 0x12ea1b5c36b04c9 0x136a0efc1df03ba 0xfb23b5c44703d2) (w 0x16fc3b246dd8dba 0x70c098459d8b3a 0x168419b41c383a2 0x181424941d18c0e)))) (q (q (q (w 0x1686236817f09ea 0x12f23b6c3630979 0x72428182c306d6 0xda425e436b8442) (w 0x70a348c6910edf 0x434348836b02de 0x1b4c13241c3808a 0x72428182c3097a)) (q (w 0x884086813102de 0xd9425e416f808a 0x5ac0e6816e86d7 0x117c205416f8842) (w 0x12f4148826504ea 0x110426884d30586 0x6ec0e484ff0a06 0x884086816f025e))) (q (q (w 0x18f4210841f008a 0x4be210816b0386 0x4fa0b7c2bb07f9 0xc1c19041bb8a86) (w 0x7261d0851c8387 0xe8436286f109b9 0xdba13ac1eb012a 0x13d21fec25f04aa)) (q (w 0xe8418a441f88ca 0x13d430284968843 0x147620484268883 0xcea2a1c73f04e5) (w 0xc52348c30d0796 0x1742369c6a50dae 0xf5c28046d78b7e 0x1be637c85c88ee3))))))) (q (q (q (q (q (q (w 0x122a2c2c6d70b09 0x11c438146d7858a 0x12ac20d477388de 0x7ec1e387028eeb) (w 0xac414a844703f2 0x125c24984f709ea 0x181c2f985e10c16 0x49c20e85c90b9a)) (q (w 0x125a158c4650982 0xe8426e45c98bc2 0xeb417684048eef 0x110626084408ef3) (w 0x100a2e7c5e90b9d 0xf3c20145e987a6 0x90c214477b85ce 0x1dfe22784e48efb))) (q (q (w 0xc823c0c03b084d 0x1b3424c409f813e 0xa8c202478389b2 0x144e28980008f0b) (w 0x9ca3c1c4c10f05 0x18403b4787809a 0x165e38085968f13 0xcf2380c25d04fd)) (q (w 0x1194249478b87a2 0x184c0c286368f1b 0x1e4626984fe8f1f 0x1e4e30a81850d0d) (w 0x17323cac2f504fd 0xeac18f45cd8be6 0x7d40f8814c8be7 0x1e6604a84208f2f)))) (q (q (q (w 0x1b4a3cdc4090845 0x8419046d385fa 0x1e5612e87948f3b 0x140c280847d09a5) (w 0x1e8625984108f3f 0x81c28047a389c6 0x66a103c4d3029a 0x10f4246419b821e)) (q (w 0x121e21e8486891b 0x1222134c22104d1 0x8841334489887a 0x996110826484cf) (w 0x1b2a120c21f0481 0x43409846cb869a 0x43608681328263 0x1182099c43d0915))) (q (q (w 0x42c08e44618876 0x2260ee8088823b 0x11320eec43d0dad 0x10cc225443d8866) (w 0x94610c82508897 0x101a226c43508e5 0x41c08c4407886e 0xad61e482b48233)) (q (w 0xac221bc4350ee5 0x41c29d42b1885a 0x11ce2888000820f 0x1fa000c50b0001) (w 0x149c03f448b8a4a 0x142e2a4814280ff 0x7620a1c54d0285 0x162c14141d98ada))))) (q (q (q (q (w 0x14962c782828a23 0xae2141c5910505 0x16b41ba42b98b26 0x14ee2d883748a4f) (w 0x101a1bac5af06e9 0x171c20345498b86 0x101e2e284068a9b 0x12c22b6c5ed0961)) (q (w 0x181c15c44b18bde 0x7662fe81d88573 0x15b2293c5fd0a4d 0x16fc245456d8bfa) (w 0x14ee2df853a8917 0x1fa29bc5750a6d 0x17d4285407f8aea 0x62fb80008a17))) (q (q (w 0x14aa288c5f70a21 0x17c429e452b8be2 0x15262f885488a7b 0x14c20a1c5dd0285) (w 0x16cc2bc45318b66 0x11ce2d984728aeb 0x14ca292c5b30a49 0xa2c00745338ae6)) (q (w 0x88e111800e8517 0x3a10fc21f001d 0x89400742218442 0xa1e143800e844b) (w 0x3a147c28f001d 0x19d400745738cd6 0x162e337800e8af3 0x3a2c7c65b001d)))) (q (q (q (w 0x34148400f8c4e 0x16463228290801b 0xa42003c0070521 0x19242c8400b8016) (w 0x22608780888523 0x1532087c1110449 0x42420342258212 0x4260848548880f)) (q (w 0x15e22a4c6470ae5 0x192c2c5454d8ca2 0x15e6321858e8ae7 0x1e52007c61d001d) (w 0x16743cc458b80a6 0x19ca2c7c0950742 0x1a64003800b001a 0xbd411c82808b23))) (q (q (w 0x16762b581b68b27 0x92c28645ad8c22 0x16be1978333060a 0x12fc214846309ed) (w 0xb3403c45b18966 0xc0417f84a08b67 0x16fe16d82728943 0x13ac273815b0de9)) (q (w 0x143e2af850e82b7 0x5322afc4cb0a01 0x34a2e1c18d0312 0x175c21e407d80fa) (w 0xf642c840d38a4a 0x171e102855e8b8b 0x49c20d45d787c6 0x95e12b827a8bbb)))))) (q (q (q (q (q (w 0x16422f6c2ab09cd 0x1bdc27382ab074e 0xf6c2c845ef8996 0x4940dc45f187c2) (w 0x17de10282148beb 0x16d42b586c90d75 0x10e426c45fd8b82 0x189e1f083408c0f)) (q (w 0x19ca322c4c509b9 0x154a05cc0b90176 0x6d20c3c1870a16 0x181a2a9c19703f2) (w 0x3fc2fb46078866 0xc4019841a8bef 0x10e421a84f48c8f 0x192626484f88873))) (q (q (w 0x108a325c4750a05 0xa410f465184b2 0x19ae00b813c8cb7 0x13da32dc10b0cb5) (w 0xa9c1da466f8992 0x3411046758642 0x11362ef844c8d77 0x14122efc72f04e5)) (q (w 0x17c41a046d78966 0x7fc3cf40b98172 0x62c0ff87908deb 0x13342c8472f831e) (w 0x64c07f82148ee7 0x1e560fd854e8f23 0x1d23cfc46309e9 0x164203ac07901ce)))) (q (q (q (w 0x96413f40e788ee 0xb9417785908f4b 0x1ea614683b48f4f 0x196a3d5c4cf09c9) (w 0x15ac2e9465b8016 0xf141df85248f5b 0xf141df858c8f5f 0xc1c1a4831e8f63)) (q (w 0x63c0c5814c8f67 0x177e2ef83ec8f6b 0x1aee129825b0d75 0x109c21181730261) (w 0x1ee637483188f6f 0x9fe13f802104f1 0x1eee1f786e90629 0x1bda3dec1770911))) (q (q (w 0xc3c11145ed8bda 0xfbc36f84f48f7f 0x1f0626084f487df 0x1f0e22a83af0d85) (w 0x19a23e2c12d0371 0x1f1e10c821704de 0xcea3e4c29f0b21 0x4bc21247cb87b2)) (q (w 0x1f36276812f8846 0xeca3e7c2db07d9 0xfca1d9c3b90512 0xb8c20143b985ba) (w 0x1b3a3e9c3d50fa3 0x1ba3eac4650982 0x1be07680eb02ea 0x1cba0bac38707fd))))) (q (q (q (q (w 0xec133472f88ea 0xe601c87808faf 0xcba3c0c4510945 0x117427547d9894e) (w 0x1f7602982228fb7 0xfd23efc46509f5 0x1a823a4c4970e92 0x5ac21247758eea)) (q (w 0x102420647e18846 0x1f96204840a8fc7 0x1f823f3c2490665 0x11ac27a47e98812) (w 0x91415a82b88fd7 0xad636486a908d6 0x124215cc5a7082d 0xc1c18e45a78c0a))) (q (q (w 0xd661ac87628c0b 0x100a3b1c57d04e1 0x1fbe1a687ed85ea 0xc7a3f8c195034d) (w 0x69a013c31d004e 0x11f428147078e0e 0x140c0bc80ee8fe7 0x120412a84228feb)) (q (w 0xc1c1a586c684ab 0x5be1e7816e8d8f 0x4723fbc095034d 0xf9428147f982be) (w 0x7d427247fb88f6 0x16aa3fec45d0996 0xba4201459d8b3a 0xcf4161833e8fff)))) (q (q (q (w 0x200e1a4833c9003 0x69a38bc0f90e2d 0x201e2f588058aaa 0x202618f82a70641) (w 0x15b233ac675063d 0xea4192480b832a 0x203e1a784bc901b 0x204619d80430679)) (q (w 0x2ee05d82610681 0x98618383491021 0x472409c3530979 0x6b4206481588be) (w 0x13f43de8500835b 0x205e0f581a68f7b 0x20661c1837d063d 0x9f223dc47b0a05))) (q (q (w 0x1e14275481b84ba 0x207608283fe8f0b 0xd9c05b825b0e19 0x205e0ca8816903f) (w 0x28a1c0c3810df9 0x1eaa37ec0cd038a 0x15c2c947ab889e 0x208618587148b27)) (q (w 0xe12411c409081d 0x1c1c18b43858796 0xaf415f8502904b 0xb04038806e904f) (w 0xd607580cd006a 0x138a037c23504f1 0xa8c18e8071896a 0x15c13d4829853e)))))))) (q (q (q (q (q (q (q (w 0x20b608284029057 0x1f1a408c30d1021 0x10ac20b85d10bca 0x18960e786248f8f) (w 0x1f1a417c30f0dd9 0x19a410e821908ca 0x128c15f849a8cd3 0x94c172806e8f8f)) (q (w 0x1896312867080df 0xcf2302c2350c09 0xcf2418c30d07b6 0x1fe42054833861a) (w 0xbd414047f9881e 0x208604d8820906b 0x6e241bc3ab0639 0x342a448398d7e))) (q (q (w 0x1526342800b000e 0xd0419e82630f7d 0xa6c1b982828d0b 0x7e40fd870286e7) (w 0x20ee1ad84bc8f7f 0x57441ec0290239 0x138c259840d0816 0x3a41fc44f0dfe)) (q (w 0x18d4003800b001a 0xe941868384801f 0x76e0ed80d8870b 0x210617182ed0015) (w 0x136c00b851306e5 0x5e0d284dd034e 0x3aa1b9c30d0f95 0x7ac38947cb83b6)))) (q (q (q (w 0x7a426e47138982 0x2a42fa81189087 0x153c2a584730a7a 0x5e416584888233) (w 0x14f6379832e8597 0xcba379c44f0fc5 0xd1c38a45a98b52 0x11d43aa47e3860e)) (q (w 0x19462048650908b 0x13da394c0f50e51 0x1c3c20c48478aca 0x13041e184f49093) (w 0xb1616282649097 0x186a37dc3670df5 0xc6c3f2461b839e 0x213e25a8322909b))) (q (q (w 0x101223ec47d0f2d 0x186c3264851857a 0x1936121827c8c37 0x1232417c0af105d) (w 0x214e24d84a3057e 0x128a42ac0290481 0x1e1222ac45505e2 0x8742034785875a)) (q (w 0x42610e8108880f 0x200a10ec21d0449 0xd1c3024225860e 0x200e1b088208c0b) (w 0x162a410c355105d 0x64c2fb458b86ce 0x20a615088288bef 0x1ba2c9c3670b25))))) (q (q (q (q (w 0xe9c35c406f868e 0x17b626585ec868f 0x1ea2069c43301a5 0xf2415a46b9850a) (w 0x3432d42b585a2 0x152c21b81088cb7 0x13d40aa816903a6 0x183c30384d90d46)) (q (w 0x1d1c356856d0a4e 0x29c03d86a50b46 0x186c17e86250332 0x5a40e9854a80f7) (w 0x136435184f502aa 0x1d1c356860f0c0e 0x92c05483310b46 0x1894294852b0a12))) (q (q (w 0x74c3ca41698c36 0x181c26c86a302aa 0x168c3a386ad0c1e 0x5542a544378c36) (w 0x18242fc843909b2 0x74c0fd856d0bd6 0x14ea293c61b0362 0x67c141809901b6)) (q (w 0x183c356856d0c0e 0x87429384f90c12 0x10dc19682450492 0x2a428684730a26) (w 0x26630d81690c4a 0x14941ba80db01a1 0x142c2ea844b08d6 0x13d40aa81d303f6)))) (q (q (q (w 0x14c430384d90d46 0x169421b86ad0c1e 0x26435285a30e8e 0x8b417e862500f6) (w 0x17aa03dc61b0452 0x6c42898099843a 0x1a8c1258249014e 0x1aa4364832d065e)) (q (w 0xc52068c61b0c4a 0x17e42ca84dd00f6 0x1ee17e822d01a2 0x55425882b70439) (w 0x9240d881d303f6 0x1a8c21c84d909ba 0x1b24300832d065e 0xc4c2ca870b0d52))) (q (q (w 0x1ee30d82fd00f6 0x8ba068c5430625 0xaa427540db8c36 0x1aac354883882d3) (w 0x6c61538854833f 0x1bc4210422f881a 0xaa625484af09ba 0x105a189c5ff0831)) (q (w 0xc05143758492 0xc341a140a38012 0x29c0cc81b88687 0x10862418504882f) (w 0x1faa21bc85107fd 0xd1441b4505894e 0x14a610287708a4f 0x124424b815101a5)))))) (q (q (q (q (q (w 0x6d401880aa81a7 0xec1a04031836e 0x9643484037806e 0x131c1e384f48077) (w 0xbcc17480068157 0x6d630d82b082a3 0x2158c61b0a11 0x186c25040018c36)) (q (w 0x142630d85128943 0x11ca286c61b0a19 0x186c2a744738c36 0xade30d82b68a27) (w 0x142a295c61b0a95 0x186c0a1450b8c36 0x14c630d85ae8287 0x61a29dc61b0e05))) (q (q (w 0x186c3df41878c36 0x5e30d80168a87 0x1a2a08cc61b0231 0x18b21a5c6390696) (w 0xd2e1a5834906c6 0xd2c34183570c55 0x57c0ac849c8a97 0x1276158852282b3)) (q (w 0xa0a291c2db092d 0xb24007454f8a12 0xddc007456d86ee 0x1d542b6855e8b5f) (w 0x7cc37b86db0556 0x15b43fe81fe8adb 0x1d122b6c61d0c6a 0x4ac23881fb108e)))) (q (q (q (w 0x5a615381688257 0x139427584cd0761 0x11f623e875488e3 0x17fe08283510809) (w 0x9d613a84a90391 0x22e045838301b1 0x36634282670681 0xe0e1e083bd0b19)) (q (w 0x1c141d080950ebd 0x8a42a744a98d5a 0x181e08f877c8c03 0x1ee26083c300f5) (w 0x1aca30dc1270e89 0x111c29d46358982 0x50438e81a48d07 0x103441e840a8d23))) (q (q (w 0x10fc21d81490d67 0x10ee053832e8293 0x9921dbc3b707fd 0x149a1b2c34f06ca) (w 0x14242bd443f860e 0x14b6000852c8a4f 0x13a2bdc2490ee9 0x2d41a0404f893a)) (q (w 0x1aa4387857a893b 0x1b6e234853a8af7 0x5260e381cd0291 0xb6c378c3c307d9) (w 0x1af435f85ac8e07 0x1af6395841e8b5b 0x182c25585cd06e9 0x924232841f0d7a))))) (q (q (q (q (w 0x1af610284fe86eb 0x47238ec03f04cd 0x11bc27a472b804a 0x142c2ea446f878a) (w 0x14ac092850c8a17 0x1dc6236852a8ebf 0x12423bac4c1083d 0x119420e429b8536)) (q (w 0x106625284188efb 0x15ea20fc465083e 0x55424c457b824e 0x1e5601f80ea82ab) (w 0x1a623d4c0970a19 0x50c2b841498292 0x914141414383de 0x8b4122854e8ae3))) (q (q (w 0x75e0eb85ea8a9f 0x188431d856d0c79 0x4e009866a8adb 0xa0a0bec17d0a55) (w 0x13ec27c82b3098e 0x1a6604a86188cd7 0x41a324c1f90c91 0x872083c195022a)) (q (w 0x53c09d47bf8a12 0x1e6a3f5c1b303de 0x101c2f5482f88ea 0x60c0bf852a8bd7) (w 0x5f60c0817c9073 0xc5418b829701b5 0x18ec3cb86d481b7 0x153a0c0c1490c3a)))) (q (q (q (w 0x1fb22a7c2290496 0x79c0d547ed86ce 0x29c2454847822a 0x186c279841c8917) (w 0x13c404c4851824e 0x2660dc81b7024e 0x13c620484750849 0x17aa42bc1270839)) (q (w 0x102a277c4ef08ca 0x117408e45eb8966 0x7fe0a481fe90b3 0x7f20a6c1490299) (w 0x5242b041fd8292 0x1e5e0a487968ac3 0x1a103c149040d 0x5240ad40078292))) (q (q (w 0x170e0a485c282b7 0x32005c1490015 0x52437a400d8292 0x1ed60a487b48deb) (w 0x1aea397c1490e5d 0x52442046bb8292 0x5460a481509083 0x11f232dc1490cb5)) (q (w 0x154c0be41498292 0x1894286804f026e 0x4de07a83f4809f 0x18ba0bec19703ad) (w 0x15e20ebc0fb0206 0xcc223ec007001a 0x16c41a45538486 0x216e34c86208af3))))))) (q (q (q (q (q (q (w 0x3ba3f9c20b0fe5 0x1ae058806b0f96 0x15e23e5c24b0661 0xb2c077457986ce) (w 0x1fd610587f490bb 0x10823b4c2cd0ed1 0x1fd4103420b8416 0x1f2e05487ca8843)) (q (w 0x13aa00dc01b01b5 0x6c0d4485f82ba 0x2c23e401b862e 0x11a6234849688fb) (w 0x1802136c26d01a5 0x113c2f54601845a 0xb9424645eb8d6e 0x218e0ee842490c3))) (q (q (w 0x19ca00cc0190b7d 0x154a056c0ad0162 0xf542c840b18d52 0x21961ee85908aa7) (w 0x219e15a82450ec5 0x1ea434c3990c81 0x1114341407b872e 0x1e5602187948d07)) (q (w 0xc5a0b3c16709ed 0x9042b04015802a 0x1144118841290d7 0x21961f2886490db) (w 0x1902437c3770761 0x21ce0ca88718392 0x190243ac0950c81 0x21e634e887783d6)))) (q (q (q (w 0x1a82285c50b0895 0xae236ec2db0dba 0xdd412486a1094a 0xc5437483ec8573) (w 0x1ba617884048d43 0x14a243dc2ef0945 0x209c2c8852989a2 0x40c1ff84030542)) (q (w 0x12f2413c20507ae 0x1b9c00d487d86de 0x19c03b401b8e0a 0x22061c4854e90ff) (w 0xc522cec59d0d49 0xeb42c8417582ea 0xafc2c84883874a 0x1f4c1d28590910b))) (q (q (w 0x1a0433d877907fe 0x4b41278506910f 0x93e1328428825b 0x1a34340867b0ef1) (w 0x1f4c1e685909113 0x1cc624087309117 0x1a3431c80fd110d 0x221c444888a910f)) (q (w 0x18e407e86810cf6 0x54c0a148878d1a 0xae623282b89113 0x2094403822d0f7d) (w 0x1e7e3cf87e09117 0x4b2083c117020d 0x2144196412d8152 0x214635586a90e1e))))) (q (q (q (q (w 0x131c354854f0e75 0x69c412888b0aaa 0x220418b488b85fa 0x1aa4385873b062a) (w 0x220617e85550aba 0x16542b5817d020d 0x1d1c196417d8b3e 0xe24264854f0962)) (q (w 0x1d2c18a831703de 0xac410e856f02fa 0x6a40a981170a12 0x29c054888b1102) (w 0x54e17e81950786 0x147c0d388890351 0xe640fc81fb0b56 0x54c369859d0d4a))) (q (q (w 0x5f20a9c3c3032a 0x69c0d481170f7e 0x5f60ca859f0a3e 0xbf42ae870b0e99) (w 0x5f408b80da83df 0x29c05481ef0352 0x1bbc0ca862505fa 0x36e0e784bd0cf6)) (q (w 0x36c0f7c7410da5 0x73c25e867b0786 0x36e0e7819d10b6 0x3a10ec1cf0d31) (w 0x1804266845b055e 0xe1c1c884e709d6 0x18940be8315062e 0x49412585068713)))) (q (q (q (w 0x7540fd82b68963 0x6dc04c81a7108e 0x16542b5851f00fe 0xbf418a86d30b3e) (w 0x90c283407f832a 0x2662128423023e 0x116c0a68485001d 0x13ac26684cf08ba)) (q (w 0xe2403f838709ce 0x264258861d0c32 0xbf40ca86310812 0x1554058851c823f) (w 0x7843cb81a702e6 0x102430e8099023e 0x26631882fd032a 0xd9416182bb0801))) (q (q (w 0x117408e80030f6e 0xe1c113840b081e 0x5f40eb8315062e 0x12f404c80a70152) (w 0x8740a9862f0812 0x135417e863101b6 0x6bc0ce8625039a 0x69204cc1cf0dde)) (q (w 0x186c0fc81070fd6 0x6542b585470a3e 0x13c38580148163 0x6a409d813d0aba) (w 0x150430d81f9020e 0x654312801b0ac6 0x75c0ba4015824e 0xf0c373867b0c5e)))))) (q (q (q (q (q (w 0x105c2d485630776 0x4b434c8015014e 0x13e09382fd032a 0x89c27384b3081d) (w 0xc5c0f08113070e 0x1a640d381a9062a 0x92442885550b2a 0x1bbc0e78099009e)) (q (w 0x992027c19505fa 0xb743c34099807e 0x47e0e7872281b7 0x132c35e404f809e) (w 0x54e3fe81fe8277 0x16bc36a41758a02 0x78424084090e86 0x69c27f855f0226))) (q (q (w 0x167c28f82050352 0xbf425e867b0e9a 0x70431181950996 0x1dfc0b2848883ab) (w 0x45c0f082c90232 0x13fc2af81d3022a 0x186c20b81a9034e 0x18942b5851f040a)) (q (w 0x18c409381950996 0x1d3433d84bc82cb 0x188c0ea81650b3e 0xdba0e9c2fd0382) (w 0x120c25e818107ee 0x9242d5832c8303 0xeec0c0863102ca 0x4ec3fe81ff0abe)))) (q (q (q (w 0xc9c18881c10c46 0x9ac30e84d505fa 0x187c31e869903a6 0x1662027c04f039a) (w 0x73c027413b809a 0x13fc164855e809f 0x73c3a741658996 0x1eda027c04f0303)) (q (w 0x5cc28e41d5858a 0x20f40c784a2843b 0x1024205840d04ee 0x10341d6885484ef) (w 0x1024227883f0fca 0x85e10b8600858b 0x13c1b2c1cf0c65 0xe2608183fe809f))) (q (q (w 0xfde0e781c710b5 0x2a4053817d0e99 0x7bc311862505fa 0x73430f83c30382) (w 0x6a20f7c3f7039e 0x7e428f8401820e 0x158c18a861b0b3e 0x29c41f801b070e)) (q (w 0x10b409685a90c6e 0x6541fb81ef024e 0x71c17e861f0c46 0x9ac0e08625039a) (w 0xc9c18884bd06de 0xf0c02781cf07d2 0x6e0e781c70c42 0x15b431e885b03a5))))) (q (q (q (q (w 0x74e13584d50c3e 0x74a0f7c45703fd 0x7340e7836f0036 0xc9c18881c7097a) (w 0xb1431b401b87d2 0x1bbc318826b0862 0x12f4188867b0c5e 0x6c0e781cd038e)) (q (w 0x10bc37741d3809e 0x6c25e81d30cf6 0x190400dc365009e 0xcc053817c809f) (w 0x1d2c1cc85590da6 0xf0c0278033812a 0x148432a862505fa 0x71432c81bf0cc6))) (q (q (w 0x1642027c01b0c72 0x1bdc36a82ab06ee 0x1d540b284830f2e 0x193c3fe81ff0abe) (w 0x74c027869e83a7 0xca027c01b0d2a 0x7d40b4403385fa 0x1034014883d0482)) (q (w 0xa6204844f0816 0x12fc29581091015 0xe1c28f84e7108e 0x16ac2d181f903f6) (w 0xbf4197859d0da6 0x5f2162c095032a 0x12c404a86c500fe 0x85203fc2fd032a)))) (q (q (q (w 0x7f40a680ef02da 0x207422e84cf0186 0x1fc1c384eb09ce 0x1fe08282c50776) (w 0x139c157845b0ee5 0xe1c1c8860109d6 0x29c0be8315062e 0x193c17e807f0152)) (q (w 0x6fc3318641012a 0x9b203fc1c50cb2 0x1a9419884f30792 0x5b611482fd036e) (w 0x153c30083c9066d 0xc541c8816d014e 0x1aa42f3870b0f96 0x15542ad855d0d56))) (q (q (w 0x1fc0f08825034e 0xa434d8641012a 0x74c34f888704d6 0xbf4188804f0d1a) (w 0x195434a862509aa 0x71432c81950a42 0x6c31c81bf0cc6 0x1fe3a88702809f)) (q (w 0x18941e180330c81 0x18e40df86630dde 0x216420740338036 0xcc443416d8816) (w 0x7bc24d40338036 0x5f63978475108a 0x1a5401981d30d3d 0xa434d40338036))))))))) (q (q (q (q (q (q (q (q (w 0x18e40e586ef0862 0x67400d831104d6 0x6c34a804f0066 0x13e0e286388067) (w 0x1962020c041084d 0x6c019804f809e 0x196c17284a28067 0x102c26687b50462)) (q (w 0x1eac3da41d3881a 0x1eac25981d283df 0x1d520e9c44f0efe 0x9b60a987970906) (w 0xce00d86970065 0xabe340864f03a5 0x174c162c611083d 0x25c158856f0162))) (q (q (w 0x16a40538015012a 0x189426a88870786 0x1a5c2908655024e 0x71432c8195025a) (w 0xbf431c81bf0cc6 0x141c11c864c802b 0x29406080c3015a 0x193c07d88650842)) (q (w 0x198c0e28659032a 0x1ff437b845b037e 0x198c09380150d3e 0x1a0431c82fd037e) (w 0xabc34d85210caa 0x10b40e9869a802b 0xcc00a86ef0c9e 0x107a00ac01b0d02)))) (q (q (q (w 0x221a058c70f0d92 0x69c2ae870b0e96 0xbf40df8663032a 0x19040f080950c72) (w 0x6c00a81f30cb2 0x2540fc8400802b 0x174c2b586410c36 0x4b434b8465083a)) (q (w 0x6540938507014e 0x6fc33188510aaa 0x4b621782fd0492 0x1bfc1c388750d89) (w 0x21442ca812d0d36 0x92417e81bf0cc6 0xaac432412d885e 0x1ff437b86d50842))) (q (q (w 0x65428380a501f6 0xbf40df8663024e 0x4b434f864f0492 0x5401986250dde) (w 0x1962096c01b0c72 0x6c31c812d038a 0x1a7c1dd87f4825b 0x15543548851065a)) (q (w 0x65428381a7014a 0x10bc0df8663024e 0x3ec04a824905fa 0x1e5c32086ef0cb2) (w 0xcc09681e103e6 0x6c3278639002a 0x6e4318426802b 0x1e5a019c5210ca9))))) (q (q (q (q (w 0x1a52096c49b08f2 0x29407841f38856 0x8e622b814c81e3 0x1f9425e8277045d) (w 0x5a442a422f8812 0x1dfc259840b081a 0x12fc3cf4277889e 0x1fa431842ab8966)) (q (w 0x1aca157c46308ca 0x1f7a18bc4e30966 0x5b2198c61b0aca 0xe4600183378482) (w 0xfde22e885f0ea5 0x16620aec15d0821 0x11ac2e444018092 0x1b6a20fc2d1056a))) (q (q (w 0x21743ae442588ce 0x692104c2090166 0x2a4258445d822a 0x1a40bc824e88cf) (w 0xd3401d406980da 0x1b610d84a08077 0xaa20ccc1990915 0x8642a7424f8742)) (q (w 0x1ae004806a8553 0x109223cc4330d05 0x5c40344425886a 0xdd6215837480d3) (w 0x219a15cc42b0571 0x86433542d185a2 0x66618281988913 0x1aa245c1eb0951)))) (q (q (q (w 0x10e4244406b851a 0x122607e87d28873 0x1286218842f0d25 0x139c27584cf0471) (w 0x6f625b81bc8473 0x106a254c3cd0aa5 0x49c3be44b18f5a 0x12043e644b78492)) (q (w 0x179c2b344ff8812 0xe941e683fe8a3b 0x20fc426836e8a9f 0x8ba1b7c4bd089e) (w 0x113c41f836f1076 0xdbe13686d4845f 0x126c1a3823b01cd 0x1d6c012832481cf))) (q (q (w 0x6240ad4025847e 0x1c8c31c415b842a 0x15660c582148aa7 0x15961d383af001d) (w 0x15222b6c06701dd 0x1da2b7c3a5075a 0x165603380ef057a 0x16761d383af0b21)) (q (w 0x144a2d1c45b0d85 0x5922d4c1e303ce 0x1de400745af840a 0xdbc0b285648b93) (w 0x20ec3154165840a 0x103a300c0150acb 0x78408984e70636 0x12f415581a70352)))))) (q (q (q (q (q (w 0xa6c06942ab8812 0xb6c21882b50e06 0x8bc23186370156 0x189426a83270fd2) (w 0x179c2aa87250c52 0xaac2ae85bd0ab6 0x18bc1e181cd0c3e 0x18ac0ca86390c02)) (q (w 0xa6e2a98621002a 0x110c155c3f7062d 0x10c43818491070e 0x8bc231863705b6) (w 0x179c2de84090fd2 0x18a414d860d0c1e 0xc9c0e6861f0e4a 0x180431780150c56))) (q (q (w 0x13fc007429b8c72 0x18f41b783a7075e 0x187431586390536 0x3410f400f802a) (w 0x8fc11d82910016 0x86410d832c8537 0x46608a81188433 0x12f41af81cd045d)) (q (w 0x18940ca8118845f 0xc0e181832e8233 0x11243b84317878e 0x20e416b8499092e) (w 0xc1421d42d78b1a 0xf1e0e086388637 0x2ac27d81f905ad 0x2ae2dd85e7055e)))) (q (q (q (w 0x18cc31280dd0e06 0xfca157c4310786 0x189428682af0156 0x10c416d83c30c66) (w 0x4940cf40ab8126 0xc6c30c80ab0152 0xf0c35486c9056a 0x18ac41d862f0c6e)) (q (w 0x37430c40ab802a 0x2ac2da870307e6 0x18f41e181cd0c3e 0x18ac41d862f05b6) (w 0xf1c3118637002a 0x3e31c8621001e 0x18e400787250c51 0x1d12007c0150c56))) (q (q (w 0x3a055c1fb0242 0x18ac31c8327045e 0x18740b2400f802a 0x3e00780150c56) (w 0x1ca0b2c7f10cc5 0x2a42fa406380c6 0x13e419484ee845f 0x7e4264866f036e)) (q (w 0x8bc364810708e6 0x87c41b42af832a 0x1c00682910446 0x10dc1a382f10016) (w 0xca61ae83ab080a 0x11ca1e3c2b70899 0xfde2d4808f0126 0x168a21dc1cf0c79))))) (q (q (q (q (w 0x11261f288650b3a 0x165407483e701dd 0x7fc0a440e980ca 0xc2425d414983ea) (w 0x88c050832283ff 0xa4400680070016 0x1cea1f3c45b0536 0x133414d444d895e)) (q (w 0x12c224bc6b70bd6 0x6e628381b90956 0xc8e208872b0645 0x1fea11cc7970471) (w 0x14403144b1840a 0x41421b4063851e 0x204050428f86ba 0x20fc25981ac89df))) (q (q (w 0x6b622786b70dfe 0xa6c1f38071106d 0xa4411140718756 0x19fc216867c89f3) (w 0xb3c14144a18942 0x129c15c44fb85aa 0xd8418e42b986ea 0x49c0584375846a)) (q (w 0x141e0c185428163 0x12640a082270a31 0x14660c2804d0f0e 0x1c822a9c4b90821) (w 0xc8a085c10b0222 0x11dc3cd411182ba 0xc8e14d831c82bb 0x56223bc7270629)))) (q (q (q (w 0x51414282ef091a 0x1636090875e82b3 0x112a291c4310a45 0x1c1c3cc444b8532) (w 0xd1c17c45a3812a 0xe941ac8289051a 0xe1407288328beb 0x17d2072c3a507fe)) (q (w 0xbe21c2c6890612 0x39434545f58d6e 0x4041fd8385002a 0x17d2072c3a507fe) (w 0x13341d28289051a 0x4041fd80e506d6 0x13aa072c3a507fe 0x18e2080c45703ea))) (q (q (w 0x18e20fac1c1037e 0xf3c3e843859076 0x5434543fb869a 0xaec005826688af) (w 0xe940828403093a 0x1bf22fac351075a 0x3400380b500ba 0x17d41e786018016)) (q (w 0xe941d68351020a 0xd4408286008beb 0x1272300c3a5075a 0x17d430083cf04be) (w 0x44c348449d86a2 0x1a1c3c984310f46 0xa7c026819503c2 0x19743c282f10546))))))) (q (q (q (q (q (q (w 0x152432986150cae 0x10dc2ff81f50cee 0x4141a883ff0796 0xbc61e983fe853f) (w 0x12761a88105093a 0xbc61a8810505e1 0x2c14880b501b1 0xd4417483f902a2)) (q (w 0x17a21d2c3a5075a 0x12721d6c351020a 0xeb41788311074a 0xf3c3ff849c85e3) (w 0xd4408283ab0ade 0x87c21f43a585e2 0x1524005800d0522 0xbe20a8c2f302a2))) (q (q (w 0x54414f83291052 0x17fc1ff84370796 0xd4408282f1074a 0x3920a8c1cb038a) (w 0x73c2c840e58796 0xfec1a880e50ef2 0x13c20a8c10502a2 0x1172022c82f008a)) (q (w 0xe040ed41cb83d2 0x197c00a865c83b7 0xa7e16f85188523 0xb7e15b85d90879) (w 0x1d9a15cc3c30571 0xd4420142f18492 0xe06265877e8653 0xee21d2c0910f51)))) (q (q (q (w 0x73c32743ad81ea 0xeec2e343b98c3a 0xca61e8832887f3 0x34a21ec7b907d9) (w 0xa841ff443f8bce 0x127626887bc88bb 0x1c32278c3a307fd 0x137228cc351016a)) (q (w 0x5cc099438f871e 0x2c20b9c4270846 0x173c16240b1885a 0xfb2162c5670ad6) (w 0x13542b04427872e 0x87c143810f091e 0x5b42a642878772 0x43c0e381cd050e))) (q (q (w 0xa1e33983b9043e 0x3f61ea80fd00d5 0xc821eac4d103fd 0x129426e4549813a) (w 0x15860f585a28a9b 0x1d5a0aec25f02b9 0xb0403945a3824e 0x114420542c180f2)) (q (w 0x49c12481b88b8f 0xf0416785568beb 0xddc161829a8bff 0xb0e1838685067e) (w 0xb2621182c90675 0x1ba2020c0410f6d 0x111c26f44238752 0xf6c14d41ed83da))))) (q (q (q (q (w 0x8de11b854887b7 0x21ea097c409025d 0x94c003445988b2 0x2043f145498d76) (w 0x183611d880c8c03 0x28224ec28d0939 0x73c31040a18006 0x15ac2e683128c2b)) (q (w 0x10762c2841c8627 0x19622c2c73707d9 0x90c42b46158c2a 0xf6e1f083da8c43) (w 0x1b3c0a284430d65 0x1844189860a8c9b 0x16b4351431389ee 0x16b60f0879089ef))) (q (q (w 0x126621881830931 0x7ba329c2ef0f01 0x12ea0c5c18b0f2e 0x204042833d06fe) (w 0xb0c04384ba810b 0x21418f832106f6 0x1f92043c409060e 0x21a0f7c29b08a2)) (q (w 0x52c0cd4087800a 0xdcc40882668587 0x20bc022826486f7 0xdfe15083b4808b) (w 0xafc15d86b50d4d 0xd24183833a876b 0x191e32387c48caf 0x87232dc0b50e2d)))) (q (q (q (w 0x876243813304b2 0x1f72243c05304f5 0x8a41ca466b80ae 0x9cc0178250872b) (w 0xb3c1f6425184de 0x58402f4273878a 0x586131833e80bf 0x882167c09d0f39)) (q (w 0x195c13082250102 0x28600480a08103 0xd2401380810f65 0x13407b4081860e) (w 0x254393874a844b 0x16dc37385c10a3e 0x195e1a5831e84c3 0x15da143c2870ae5))) (q (q (w 0xf54005430d861a 0x5431643d58902 0x25412744818c56 0xa6c205424f8392) (w 0x158222fc45f0ae7 0x21c434e457785fa 0x1a2232cc6890cb2 0x2054411445788ae)) (q (w 0x15ce204829b0ae6 0x1bca177c2ef0501 0x6c622787e50362 0x164219fc267067d) (w 0x15ba337c3a30752 0xd9c244456f8756 0xca608283288913 0xb7a1dac3df0769)))))) (q (q (q (q (q (w 0x97c16442df8866 0x93e0f5824e84bf 0x1082164c435078d 0x9142ff43c78772) (w 0x86610c85308843 0xb5a298c42f0be9 0x93c31f42d78862 0x17fe08287ec8beb)) (q (w 0x4142ff83770df5 0x19ee00382868cef 0x17a233ec4090dd5 0x13c222ec3d308ba) (w 0x1dbc31d43cd879a 0x17a6216878c89e3 0xd6618483a306b1 0x18ea32dc3550cb5))) (q (q (w 0x1a0e34e867f839e 0x1edc142800310d5 0x1eda0b9c40902e6 0xf74280426584ca) (w 0xc0410b468789a2 0x85e18c831505fe 0xd44057830f0f15 0x1a462f6886e861f)) (q (w 0xa0c2a1852f0061 0xc625782ff0602 0x12be2db84a70e69 0x472297c4ff0089) (w 0x8c42c981590af2 0xa5426c415990da 0x126214ac39b07da 0x12c40224499888e)))) (q (q (q (w 0x15e6163871c808b 0xa9417b82bd00d5 0x184028807700e6 0x1ce0e2861480d7) (w 0x1e0a0e2c095102d 0x7e40ec42a58736 0x150a0cbc4c9032e 0x17120ecc2030a0a)) (q (w 0x2dc0b0420387be 0x13260e78636857b 0x7f4100845310a5 0x11d40974505841e) (w 0x72c3708842825f 0x17162b0861888eb 0x126a349c6d10979 0x1712352c4a310c2))) (q (q (w 0x1a9e17e85c5832a 0x120434187250c56 0x188c39288130c5a 0x1ad60e786290382) (w 0x60235dc8130c59 0x121c14346b58d6a 0x121e1aa882104b2 0x9fa35ec3d91065)) (q (w 0x63c22c46c584b2 0xd9c02b883488b3 0x62c25140578466 0x741454233889e) (w 0x103411d8460803b 0xa2e08e84091046 0x11f22fac5f50cb9 0x73c311445f88be))))) (q (q (q (q (w 0x98c02081608cbb 0x3e0e3800e8083 0x12f41b183490cbe 0x98e0cd830c82c3) (w 0xff40ee847d0296 0xcdc00280030f6e 0x1aca1b1c2910812 0xa1422d8133028a)) (q (w 0x157a1b1c40906c6 0x54c1b7826d0d22 0xa41b141538c86 0xfa40e681c702a6) (w 0xa441ab84090fc2 0xa42014c4bd02c2 0xa420a9c35f06a6 0xa4330835b069e))) (q (q (w 0x188a014c4bd02a6 0x54e25e866106d2 0x6920b0c04301dd 0x182c28f85a5089a) (w 0x117a148c84b0c22 0xd4e32184d309a2 0x51c22f819b03fd 0x99400480030516)) (q (w 0xa425e835f06a6 0x13fc276812f039a 0x10240a987e10906 0xa433286150bea) (w 0x4bc1a485f4825f 0xa43328615097a 0x1ab4389863e825f 0x1f84231884b0c12)))) (q (q (q (w 0x4bc33386150812 0xa60a980290cca 0xa432f83570c45 0x1862014c1c7097a) (w 0x54e30a812f849e 0xa20ffc2bf05ed 0xd3c07240298382 0x8f611e800684cb)) (q (w 0x14ea17bc4f10d1d 0x169c42543538b42 0xd8e079858086bf 0xe42131c00504c5) (w 0x77409987b7050a 0xef418143918812 0xc1c1a4831c8607 0xe2c261858487fb))) (q (q (w 0x117e05b8286889b 0x12f41ab834f0c5d 0x11f60e7862e86af 0xbf40e385c50c29) (w 0x12f401483690c5a 0x15921abc47d06ae 0xd5c1b4c47d039e 0xc44407848086af)) (q (w 0xbdc0e7862f06d2 0x117c342435786ae 0xcdc131800686d3 0xda4057868484c7) (w 0xda605a8626866f 0x8ec1b181ff0f11 0x5ec3c787e50b7a 0x212c22084430c1e)))))))) (q (q (q (q (q (q (q (w 0x118c1f483c306be 0xc9c3f481d50072 0x102401481af04d6 0x187c21882db091e) (w 0x7fe1ab8521039e 0x66c1ea82890ae5 0x13fc0e3828b028e 0x2426a81ff0876)) (q (w 0xd5c3f481d50006 0x9ac20483270a42 0x262478029035e 0x182435687130c31) (w 0x14bc30a843b1096 0x18ec0048637038e 0x73c3f48463001e 0x18ac1ab832704d6))) (q (q (w 0xc4443e4009839e 0xd5c1f483270012 0xe42004c26b039e 0xa40d784ff090a) (w 0x4e424a840c8337 0x179c0d485bf0226 0x167c2cd851f0b06 0x75621882db0632)) (q (w 0xc340ba82c30035 0x1edc1d8886f02d6 0x14001845b09c2 0x754113816d0fca) (w 0x152c30a819510b6 0x6bc25e8339038e 0x148430f83e90052 0x18dc004862d0c3a)))) (q (q (q (w 0x73c3f484630812 0xeca00dc38706ae 0x18b41ab83e90672 0x6c0b5c1cf0012) (w 0xe5c32681dc8037 0x102431d81730982 0x5b6315863708c6 0x12f431d81c90a95)) (q (w 0x6540e7861d06de 0x98a0b9c0290c2a 0xe440cd845b0296 0xa40d7816d0556) (w 0x10c416d862d04d6 0x1fa420485210c3e 0x18640b9843b06ae 0x240e786370036))) (q (q (w 0xa6c042821e8297 0x1ecc012804104be 0x6bc1a5830707fa 0x9620485210052) (w 0x6c01281c70295 0x73c004862d0c3a 0x96097863a8037 0x71c30a8521035a)) (q (w 0x18b400d83390c56 0x5ac014c1cf0012 0x6c19c80290362 0x73c13580090c5a) (w 0x18a400786ba8013 0x18aa007c1cf0012 0x18a439281c702a6 0x73c004800f0c76))))) (q (q (q (q (w 0x3e01c87008013 0x6e12e803904f9 0x19ea014c00709f1 0xa201cc00d0016) (w 0x11ac23c40298016 0xe9c1d780388083 0x40e081845c810b 0x150a097c2ed0071)) (q (w 0x73c30f414b88d6 0x5ae3ca826882a7 0x2020b6c5150ee9 0x129c1f7408187b6) (w 0x5d611f81c282e7 0x19520cdc3e50ad9 0xd541b4415382a6 0xf8c37a41ad84a6))) (q (q (w 0xa341ec837a835f 0x71e244856e8387 0x4720e4c3b50651 0x674044411d833a) (w 0x27e04f86148113 0xf9a051c19d0145 0x67408841d5833a 0x1c60ce80708223)) (q (w 0x13ba0eec19d0ff1 0x67432c41ff833a 0x2860ce80a084a7 0x70a0acc19d02b1) (w 0x6543fb419d86a2 0x4fc30382708387 0x97e0fc810684bb 0x98e3c284370071)))) (q (q (q (w 0x1272097c2e3025d 0x100c3f7812f0076 0xc1c191403b87a2 0x20ac2434269868a) (w 0x9b4275427184b2 0x952145c64f0d3a 0x95612c833b0972 0x17ea155c0b10b69)) (q (w 0x180436542c3813a 0x18141d483a3001a 0x9ec01b801c85c7 0xf3c18382350e2a) (w 0xee401c812f0a92 0x18141d483a3069a 0x203c337806f05c6 0x1dbc344401d8c0a))) (q (q (w 0x1be00a8682806f 0x11da171c1eb0eed 0x2072176c7050dce 0xc361e883290542) (w 0xc5418c82990061 0x1a2c0e7862c8063 0xc4c2e784188533 0x109420c43138ace)) (q (w 0x49c189861a8653 0x10440b1802a8627 0x6fc0b2402b8236 0x19ac1b087608237) (w 0x11a20b2c8030216 0xe7c28b433b82fe 0xaec014435783d6 0x8d4205827d0546)))))) (q (q (q (q (q (w 0x19ac18484b906c2 0x5960b288030216 0xea442082570071 0x14c1ba823506b2) (w 0x59411b8803050e 0x314075425786c2 0xfc01c837706fa 0xa1c38a82bb0086)) (q (w 0xa841b082371006 0x14c13e816506ea 0xd8411b8803050e 0x4da01fc23502ca) (w 0xfc140404385c2 0x8d4401828700a6 0xfe0b28361046e 0xa0413c80530441))) (q (q (w 0x9f402d81dc81d7 0x200c0858221021e 0x59411b8235013e 0x3140b5405b86c2) (w 0x9f41bb837d04b6 0x16c029800b1036 0xb941ba82a10e2a 0xd840b2823701d6)) (q (w 0xfc08582351006 0x14e3928639007f 0xa618583090051 0x14f202dc39f0c81) (w 0x27e36486a90786 0x31604281d50d85 0x9ba075c2db084d 0x4de114810b85aa)))) (q (q (q (w 0x149a0b2c27500dd 0x944180802f012e 0xe5409b83190b7e 0x85a017c2db0452) (w 0x5414c4137874a 0x10142a7812e82d7 0x71c08283670df6 0x1ad431c412f82d6)) (q (w 0x1722097c26b025e 0x75c1a680e507f6 0x4be1f4812f02a2 0x71e34087e70d15) (w 0x7561d5828f0709 0x754240880f0c71 0x5440e7845683bb 0x7560ea81dd0443))) (q (q (w 0x5441a280e500e1 0x115411e824081cb 0x138c0c585eb099a 0x203c227864f1106) (w 0x39609781d501ca 0xde00a80370901 0x12d4266829b0221 0x113c37f86b70966)) (q (w 0xa6400a856f006e 0x125c22b403783aa 0x542b78037039a 0x164200ac29903aa) (w 0x39400a40378796 0x18e41ad8070802b 0xf32038c1d50512 0x139c31c835b0426))))) (q (q (q (q (w 0x7540388039099a 0xe2038c3ab002a 0x18e41a782650206 0x1c4240801503aa) (w 0x98c1ae868880e3 0x41427384cd039e 0x15bc00a815102d6 0x754038815102d6)) (q (w 0x446110807081cb 0x170c2f9809b00c5 0xbe402f80390052 0xd7420282c31052) (w 0x3940f887970222 0x544082816b0ade 0x75400a83b900e2 0x17e0398015825e))) (q (q (w 0x5402f81810c71 0x17e1248856802b 0x1d12031c0f900d5 0x7ec35586c902ce) (w 0x1c603d806e80d7 0xec2039c4c3071d 0x1eea03dc285051a 0x3e42b640e582e6)) (q (w 0x4be3d685dc8223 0x2be05780b70ce5 0x54a05bc0530d11 0x13041714167839a) (w 0x5ce058855482d7 0x1f520e4c3510391 0x1ad20e6c4450736 0xee410f41d584d6)))) (q (q (q (w 0x2ee1f080ba83bb 0x8ca0e9c3b903a5 0xa140f741f18772 0x84e1ef825483df) (w 0xc3201dc34d0075 0xee419b421f86a2 0x8ce1aa82708443 0xcea11ac4330a15)) (q (w 0x10bc2bd4237885a 0x68e21a81a2847b 0x102120c4330b11 0x73c08d404188da) (w 0x46608b81188237 0x76212ac6250a59 0x6440a941d98436 0x4c609a813082a7))) (q (q (w 0x472086c1350219 0x4d402e411d826a 0x4d60b3867280bb 0x57c09a811d0301) (w 0x43c339840b081e 0x73c339410f83ba 0x2d433c8340826b 0x240e7863082bf)) (q (w 0xde1e780368323 0x776228823b0825 0x86e1ad835d0c71 0xafc007827f021d) (w 0x9643288409043a 0x20841aa84ed001f 0x180c2a685dc843b 0x96e2aa851f0e1e))))))) (q (q (q (q (q (q (w 0x177423184ad0e79 0x49c355870f10ae 0x7fe01381fe84c7 0x172007c821001d) (w 0x3ba132c2cf0222 0x4bc30d426f8af2 0x9c611882ee825f 0x192a13ac1cf0d19)) (q (w 0x74c0d84279840a 0x62c227812d0dfe 0x2c006810e825b 0x207c0874007800e) (w 0xe2005c30f0b26 0x360e4821f0a52 0x87c0e4819d000d 0x18c402f86288073))) (q (q (w 0x6761ae882c80bf 0xffc17383a3000d 0xd74082819d0846 0xf343bd8006833b) (w 0x5520d8c34508ba 0x9d4317414f829e 0x12440bd85b282ab 0x93420041c98926)) (q (w 0x12d41218262843f 0x168c052833d0682 0x4360b8810c84c7 0x4c20b8c1270651) (w 0x19f4204801b0906 0x43200dc2310ca2 0x3bc10481bd007a 0xb412a403d8166)))) (q (q (q (w 0x2ce0ca81ca805b 0x99a086c1e50c89 0x5d20b0c57902c2 0x27409a4175813a) (w 0x6f63a0862a826b 0x12602481290279 0x148a0e5c1cb0469 0x19b2104c46d02fe)) (q (w 0x1c6400342358cd2 0x126c259847f04ab 0x7bc2c842678946 0x18c4215862883df) (w 0x7cc029868084eb 0x26c15e810e83e7 0x2041fe427d860e 0x7ba040c3870772))) (q (q (w 0xbcc003415d82ba 0x7fc18f41ef85d2 0x1adc227826683ff 0x11940fb831284cf) (w 0x4542ed85e884ff 0x49c18985430306 0x6f2140c465085a 0x140a040c62f0102)) (q (w 0x133413341bd8596 0xee411c81530d6e 0x206040863884cf 0x1dac3e0814b0d45) (w 0x16dc2da86ad0d92 0x7d4331414b8982 0x36436c816e83eb 0xc7c0ff80a10682))))) (q (q (q (q (w 0xc1c1f48387004e 0xe843448345003a 0x20400a869d0c82 0xf3c13440a18772) (w 0x1a241c380d98796 0x28400a869d0742 0x972050c0810c82 0xe220b7c5450b06)) (q (w 0x2040508387069e 0x14d4040c08107a6 0x1a7c13f81608143 0x3ec05d83db0172) (w 0x1a6c0f986950bae 0xc9c1a581bf0cc6 0x9f4087823b007e 0x195c013831d0136))) (q (q (w 0xc9c34483070696 0x21a434e8081070e 0x2002050c68d0142 0x9c18e829b015e) (w 0x19041cc86890696 0xc9c35b84b5099a 0x20434e80a1070e 0x9e346805b0d1a)) (q (w 0xd441c380d907fd 0x1a741d08689020a 0x1904013808102a2 0x1a7a013c081039e) (w 0xa8403c40818bae 0x113c3e3859c80f3 0x14aa050c15304ce 0x4fa057c1e503d2)))) (q (q (q (w 0x8a412040bb830e 0xc5418c84d905fe 0x11ea06cc6e70d5a 0x93c320415387be) (w 0x61e255884882c3 0x7f20a6c3b90299 0xee43cb41f38772 0x7fe1dc820683fb)) (q (w 0x88a103c3b90b85 0xee40be42238772 0x8ee1dc826c82fb 0x522120c3b906dd) (w 0xee411c41498772 0x56e1dc815a8473 0x19aa043c3b9010d 0xee40c5425d8772))) (q (q (w 0x99e1dc85048317 0x4b20d7c3b9035d 0x93c344412d8772 0x20c4042832284d3) (w 0xd2c05a83071002 0x21619386390d12 0x141a043c087021d 0x1d241df83c50452)) (q (w 0x10c416d80e50e12 0x1c2c10f821684db 0xbb42ae82730afe 0x9f604a81c304c2) (w 0xa4c2bc8343000d 0xeec3d780ef0222 0xaac1f6427f816a 0x9f42d4827f050b)))))) (q (q (q (q (q (w 0x7ec13680f50c2e 0x1a54232831303ee 0xb6c3388697004e 0x18e434080950862) (w 0x494279874484db 0xefc017821701a6 0x158c2bf85e30e16 0xbb42ae83ed04e6)) (q (w 0x10c416d81c304c2 0x1cfc128402f812a 0x14ec2ba82290632 0x78c0f380950b52) (w 0x2ac28e8208824b 0xefc1e281248157 0xbfc36481d8824b 0xfb435082290b6a))) (q (q (w 0xbc0f38125087a 0x2ac04a843105b6 0x105407d826c805f 0x1a5c0138327005e) (w 0x135434086390ce2 0x4960df8662805f 0x1a340428639005e 0x190401980810d36)) (q (w 0x46c0468674805f 0x147c0f580b51062 0x1a7432087130c06 0x18e41a583070d1a) (w 0x1a743208269064e 0x1a7c3638638810b 0x1a74134808503b3 0x1242017c641005e)))) (q (q (q (w 0x178407080d3053a 0x215c2e9870f0a6e 0x57c0768243019e 0xc9c1dd83bf078a) (w 0x21605a8465085a 0x21604282ab07e1 0x17840e488470061 0x8c2b5851f0dce)) (q (w 0x43c2e985cb0e1e 0x3b4121808310ae 0xc9c1dd83c502be 0x2543388697004e) (w 0x1194216831303ee 0x3d430b8639016a 0x13341be84e88047 0xa4c2f8800701da))) (q (q (w 0x12440f0844305be 0x15542f081a7108e 0x16405180230162 0x21407a86170cb6) (w 0x7e405a80fb035a 0x65418981f703f6 0x19c401381bf0cc6 0xc4426a826b0c72)) (q (w 0x11942168641012a 0x55c08a80e28047 0xc4c0ca82810a86 0x1882018c465085a) (w 0x8c4305827b0b9a 0xefc263859109ea 0xfac0b9408386e2 0x20c2a18031108e))))) (q (q (q (q (w 0x6fc3318313035a 0xb64170861700b2 0x119401182cd05a6 0xd543388697004e) (w 0x10b432080950c72 0x2dc34d86950102 0x8e346802f0066 0xc619383bb02bd)) (q (w 0x18e4017821d0045 0xa8c150828a80b3 0xdcc2c881690466 0x16434f82130476) (w 0xd5426a802304b2 0x198a011c639005e 0xc412181bf10ae 0x17e438786c90eea))) (q (q (w 0x9ac31c871308ca 0xa4c0b84031885a 0x7b408684dd00e6 0x147c13186030406) (w 0x70c2b185cb0aaa 0x198c01f86890916 0xd543388027037e 0x1a7c21681eb0c72)) (q (w 0x190434a80330062 0xd5400740318d36 0x6fc00d400f8c72 0x3c10983730b22) (w 0x1a7401882590066 0x18e401783550046 0x2d4137400f8d1a 0x1dd40fb83bb0a32)))) (q (q (q (w 0x13742fc86c90c6a 0x1a5401c869f0982 0x54434e8105004e 0xdc110401b8c72) (w 0x1a2404681750c1a 0x18e41a881c50fe2 0x180c28f812503d6 0x3434f84c109ba)) (q (w 0x54434e81eb0036 0x190431c869b004e 0x714331400d801e 0x5ac30181bf0a3e) (w 0x41434e803b0d3e 0x74344863902a2 0x36320800f001a 0x2d4193834b0eb1))) (q (q (w 0xc1c38d85f10c72 0x3e19386890696 0x33405c86b90fad 0x2340ba88090cae) (w 0x147c05a80fb0fe2 0x1a740f587130c06 0x1a24183834b001e 0x1a343208639064e)) (q (w 0x91c036400f8cc6 0x8a425586470836 0x1c2c18c874b045a 0x70c2b185cb0aba) (w 0x6e04a819505da 0xc06480bf067d 0x5140bb811d042a 0x12d43d0849f091a)))))))))) (q (q (q (q (w 0x11c403d82a70542 0x62c22786ff0efe 0xc0f5869c8007 0x49c217801b03c2) (w 0x13b400783110066 0x190431c8697004e 0x198c3468681001a 0x3e0ec80038d2a)) (q (w 0x7840f583810d39 0xcc093842f0036 0xc34f800f0d12 0x190434b80270d2a) (w 0x198c3468681001a 0x3e188812c8007 0x34344834702b9 0x21a007c00d001e))) (q (q (w 0xd2c15e815d02ea 0x3431c8307064e 0xc007869d04d2 0x167408040038c82) (w 0x18e40df8002801f 0x40c41883b68007 0x5441a883d3016a 0xc08281b1020a)) (q (w 0x14c001c00d0c72 0x21bc07885a2803b 0x155435b86ab06fa 0x5e40bb81c3099a) (w 0x1a9432981e10f4e 0x113c0e984a30936 0x190400e86890316 0x198c34a8003001a)))) (q (q (q (w 0x70c34440238066 0x1c4c301851f00a6 0x198c011869d03d6 0x1a7c34680030c82) (w 0x74a011c639037e 0x7c08e402f8292 0x164422c886d04e2 0x7dc05281530d7a)) (q (w 0x1554355861b0b46 0x1a24017869d038a 0x8c0df8663003a 0xd5400686410066) (w 0x7634a86390006 0x1bb43d3825d0f49 0x20841aa80b51062 0x18e40068003003a))) (w 0x3b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1769950938648330244),(1,136353871888437),(3,14631420108),(4,2040039),(5,9408924968811555791001),(6,136355549732917),(7,9335169526510068023469),(9,10920940888539839766533),(10,2072801),(11,34714098371530974360876913147404806476809793323014),(12,812122821762973230237036380165),(13,1182081070102540204171199503626355990642081821),(14,136354475991093),(18,138548666343477),(19,14429167669),(20,117112150016204),(21,8338811121961370976389),(22,387322213545615364),(25,2031656),(26,549710667148427715454281367700),(30,5172608729671458778632950497091625),(32,314474553079813667132507963450),(33,12987016787981905403921),(34,1148550411634524360),(36,89464348038160787060326407),(39,2031668),(41,1745097),(43,8892344066157594222725),(45,136347831246941),(46,7379346223155702169641),(47,7261672150977268573082575450857513),(49,72543814219039465127682183),(52,8523413693230765957263),(53,15237582629110666403887),(55,8322211925),(56,4685909891720541708343),(58,7674638251220450508936),(60,66800715491499987898040456),(62,1270064574820999191),(63,21103786612797236257140692157595197488),(68,100067571884085),(69,14161494171),(76,963883583378350223),(79,15237582622516415488022),(80,1139547061341560872),(85,314470925711887846411140980777),(86,136349710737540),(87,14610384314609596538926),(88,124826276857168573564903465),(89,11363757329598632009769),(91,16644644948),(93,402912933776525056609226295581475596271624),(98,631425893449053622705019093045),(104,257519336601526065335468851208),(108,567611759686290794390156833034557498687508),(109,99135754568056224505733137),(114,314470019017617731374547206164),(115,626472622171612146155740766384),(116,42207532655818064223487422742362464392),(117,106390084321065885277790281),(126,123708950913159),(128,139104395952301),(131,421971238626495623837783361260723659489286),(132,26643054691),(133,99135754568058423864770628),(136,8191286718313780134033),(140,51509734987502575441508606129801043986),(141,1387192801896603668),(142,774709854475821097),(143,2039862),(146,16644251702),(149,4686022490505305563183),(151,257522661627091298389806456873),(152,819750800901324841),(153,1144046262788145326),(154,959350843269857414),(155,65969835572562788519445135619644628998),(157,99136086609449551411879953),(161,37480611392548597035008028),(165,480499806122379202895107205605555138125877),(166,12483674284),(167,13577312602188096708653),(170,1835104),(172,628946386224120657592515239989),(173,9335043397681277042833),(176,136347831148597),(178,47834460495901),(179,2039848),(181,14020097521897116704797),(182,314474553079777631738687881296),(183,70620065061555931141512658512138018824),(190,140204713058535),(192,2039860),(195,15237506058024617926694),(197,16980517041),(200,2039910),(203,15385156547615750807578),(204,15827698258648691277843),(205,9408771827179080302737),(206,1085491220154327193),(207,15237433991081509568534),(209,277332120254960645426268094510),(215,140203907539116),(218,172884213875445638383925584918761343156265),(220,257522661221262924919569956886),(221,13614165527149926465544),(222,9408920467961177161871),(226,11363757346091440709661),(227,103372308125991632708026390),(229,51177813416251232398275582572271878185),(230,314474553079782138637051363405),(232,1860038328989687878),(234,2040009),(235,1319008),(237,8302007715702909395090),(238,132505447014564),(239,124258908332187),(247,123709689569425),(248,16980517072),(249,1564844),(250,2031670),(254,16980091054),(255,140202632134828),(259,12483698833),(261,1148555359436914863),(268,119998505593084561550655492),(269,15101272277),(271,99136086636484343516962823),(273,116008275722372),(274,10625653371771702968329),(279,11437373169107428777991),(282,8486403063658440163395),(283,13577312601638340780073),(284,139104395952302),(286,124825391327875845084078121),(288,140204712976604),(295,68725181423645),(297,1135043459766722610),(298,124259445383374),(299,1080987619922878617),(301,6267574083974059259697620790468649),(303,421971238626495625348940635779010127872006),(306,2475676756396874065900678616357727569789894697),(307,139654151848127),(313,12987079838376689000521),(314,1035937875659464809),(315,1139543211104600252),(316,140203907670238),(318,11601929382714598245994422641910073953229023289373),(321,15053020595190753755202),(322,2576145825246059586599376893960233),(323,131951194325124),(328,2576175537922622588514282166984740),(330,114860939934234693262360653),(332,1753174),(333,119861063303365),(335,911223011752229737491532685329),(338,2576175538829722858170914072797232),(340,262470492369558262365773406226),(343,37728467801991923714147593660138508100020136460292),(344,1751936540138848260),(346,15237582624165011775561),(347,1842030525603495980),(348,4685981958111478079561),(352,7637744768020833730696),(353,990910679572750469),(354,93998668456996079970009126),(356,33854018585804027250196524),(357,131957436235919),(359,7969952822022145908869),(360,38387564205347329960124424),(363,539068416266718458408634578121970246172713),(376,279805582297442755326731616278),(379,138555176222816),(385,1540284404982276118),(393,314470019275912664308439752745),(395,1540300897656692758),(397,1540282755446136851),(408,314470925933343354736255344681),(412,16711868629),(419,139104395944149),(425,95043827675928402801898306081223493289915441576509481),(427,15385147560757058314260),(434,2039915),(437,16711950537),(447,1135030266232520913),(449,119687567288493311217205314),(466,14647097636781151133702),(470,12986944728737324965905),(483,1148539962314195094),(486,1013430327178862752),(507,262463237855265752723526688774),(508,17114832991),(515,27112816739),(523,1396163716931960851),(526,12138453053641413148710),(527,38387564205347329960124464),(528,3579060206902842753046),(529,8892344072205713907872),(539,1013430876934627488),(540,123324527485173324740878398),(541,17047691390),(543,70617752574672206731010799249809571906),(544,314474553079809160784370073648),(548,1148557009845215445),(549,1639371844329447468),(550,4612122919274396909628),(555,139104865665236),(556,132504910110893),(560,1135039063399170220),(563,26297162171439285639913479),(567,14093884496543895789647),(569,1823994134176776196),(570,37783433282871452972195881),(576,139102583947416),(588,111225787599515054718165033),(592,1080990367828746281),(596,136354543165644),(599,1589839394113216572),(600,17114734799),(603,7261417109033268289162141384499241),(612,16712073328),(635,38388006882169101574660118),(637,123314344747334449559576642),(644,1842008532686258180),(646,1787965337157812228),(647,4612100396326377136148),(648,14499618272979467206722),(649,1819512527466643500),(653,31133308234815862091358230),(655,3547445),(657,111225344864155832655675433),(658,14942340130748496445506),(661,1783483730447679532),(664,31133049917338539434254358),(665,3350811),(666,1253416),(669,262470492037476332793191841836),(673,2576128490155799620174094440783916),(674,3481897),(675,3547433),(677,136903760986196),(680,140202833264782),(681,129756533653668),(683,29319919505397767626555414),(684,1085471976418828448),(688,4612068869479248314397),(693,3547447),(696,1010191111911895880212456988738),(699,4612077878327770497053),(705,3481929),(709,8892371098750474723463),(710,2150098843603716459575852614696964),(711,4612068869479718101021),(712,136354073264332),(714,62568921720526574835605640),(715,3023189),(716,99136086609449551411879944),(718,1139547059999383758),(721,11437445226701668032534),(724,14905446626656480772125),(726,132503903019069),(727,17114833103),(728,115461677079162465094197310),(734,3514721),(735,99136086640987943144554504),(739,132506319429828),(743,3481959),(747,17114833111),(750,108202698242201285109932073),(751,257520848090887012944982867976),(754,3514697),(755,3481969),(758,140204712763580),(759,9408979024651333779644),(763,140203907317905),(766,13023973324872827199510),(767,1085491220154228889),(774,1013428677710028948),(781,11437445230550093045801),(786,67),(804,1720444882952609847),(814,16711598134),(823,1117016417478811854),(825,136349240836228),(826,76170591758970140204089492),(827,1085491219952902297),(831,16913473660),(835,17114554558),(841,16710795336),(844,83568588398613),(849,1720444885033271358),(851,5608373196195585515573),(852,3383639),(853,3383607),(854,3416445),(855,3121505),(856,37783433354953239219109968),(858,2039880),(860,138553499295951),(863,1540282755446104086),(864,1130524467246309524),(866,8523368657784785150085),(868,3383679),(870,3121521),(875,1148548762098712766),(878,279805582297442758076450619465),(879,3137889),(880,3121461),(881,17114808542),(882,17114808535),(883,3416405),(887,40),(888,12987079838376689066064),(892,3121511),(897,106390158108042179981795401),(898,3416373),(900,29319845709414273399390228),(903,3383655),(904,115465033918152339079282710),(905,14020097521897922011165),(911,628941247698974383220416757902),(913,16711352374),(916,12987016787982039621649),(918,3449161),(920,1148557008704356559),(921,38387896201690914952200230),(924,1387141674270367780),(931,3514711),(932,279807698175895011507852148768),(941,124259109470341),(945,15200585535083281694728),(946,15790975927630359339028),(948,12102005439999112716358),(949,14020088513050473570349),(950,16711852185),(957,8892344072205848141984),(967,1080947483116707881),(968,132503903371409),(983,122408425186410819356295234),(984,119688342092277903713206338),(993,1148557009375371469),(996,1117012568382750917),(999,12987016787982040137801),(1002,314474553079800153585719410768),(1004,1540298698834763798),(1005,139102986404013),(1010,15839584452),(1016,1387141674270367764),(1017,140203907596463),(1022,17114833069),(1026,1855516035382657044),(1027,36875853429412795251048468),(1031,16711950551),(1033,16711868617),(1036,986407079945396372),(1040,1040449724912705683),(1043,140204377383128),(1044,1139529467276435661),(1053,16711950549),(1063,1130524467044843668),(1067,108202919607636518030991401),(1074,140204377366732),(1078,132504910110884),(1081,1116961432769323061),(1083,136347830951989),(1084,138555108597813),(1087,7674777876553801015432),(1090,1117024113858846924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539998,get4 s2539998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x19dc3bd81590b21 0x18e41aa800d020a 0x18e40058003003a 0x2e001801d001a) (w 0x20842c586c50ce5 0xd5400e82f50016 0xe31c800d0006 0x2e23786df04e5)) (q (w 0x6840578049026d 0x1ab406c854509ba 0x10bc2b185670dce 0x3440c3857c801b) (w 0x13cc3d7822901b6 0x7616e804d085e 0x742ef844b0d61 0x1304217804d05ba))) (q (q (w 0x1cb42f3829e803b 0x17042dc85bb0a8e 0x16ec231816e8047 0xefc21f402f8e92) (w 0x39411485bb078a 0xde0b380028063 0x8dc0bf81230375 0x148c2cb83188073)) (q (w 0x85429d817b0452 0xf141df81e103ce 0xa1413e81f903ee 0x119416d83130156) (w 0x18c431980f30e46 0xc4384403b8012 0x1862018c2db07ea 0x119426a80310076)))) (q (q (q (w 0x18ac16d82350c62 0x18ac34c80090942 0x8943a440318692 0x79429d817f0072) (w 0x144429c82db0a1e 0x11943198235049e 0xefc260800b039a 0xb6c0b687d5088e)) (q (w 0x4a420e40398c62 0xe41d2824d043e 0x18ec0b681cd0f62 0x18cc31884650062) (w 0x2425082db046a 0x18dc31483490c56 0xdc31e834f0c5e 0x1862018c003004e))) (q (q (w 0x152a00dc1e10036 0xc42eb8327004a 0x7bc20140258006 0xc01284bc8063) (w 0x940e78002804b 0x5ac37081c4804b 0x9440980028073 0x1ad400d8276804b)) (q (w 0x18ac00486310c66 0x176400e86128037 0x79428982b70f22 0xee319848f03c2) (w 0xb42a3801d0175 0x24404b86030bb2 0x143c26e8513056e 0x186c2d1803b03f2))))) (q (q (q (q (w 0x4ac0058267001a 0x6c31d84c108ea 0x18f4315842f024e 0x2419386330c62) (w 0x65419c848f0d6a 0xdc01387230c4a 0x18ba005c003004a 0x2e001800b101e)) (q (w 0x12cc26882550945 0x12c4372818f08a6 0x754012800b035e 0x1294399400b8006) (w 0x73c005400d825e 0xe6c1a940038006 0x2e26083c30716 0x183200dc05308ad))) (q (q (w 0x1584320401d8436 0x21cc344402585fa 0xb6022869e804f 0x126c25188291109) (w 0xc00d4037868e 0xee35483168037 0x694182825f0249 0x1b2435f832f0e22)) (q (w 0x16d42b5851f0d52 0x155c1f9824b0b82 0x1a5c338869f0786 0xb6c001868b0c72) (w 0x16bc2ce403f8d02 0xbc434a80498482 0x115c019803f07f2 0x1a04001868b0d3a)))) (q (q (q (w 0xb1c04c403f8d36 0x19242c640598e3e 0x1aa4364819f0636 0x65408a8117100a) (w 0xa5c2a1406d8786 0x12c0a085bf0306 0x192438182d70432 0x179c2de81b7062e)) (q (w 0x1aa436485450b06 0x15542ad855d0d56 0x10c4122806d0356 0x6aa039c3c3032a) (w 0xccc2d5851f00da 0x1902036c3c300e6 0x1ce2da870301ba 0xb5c10c804b0031))) (q (q (w 0x1ce42ad85830bce 0xc5c18d864904be 0x1aac35486c9036e 0x10c4122824b00e6) (w 0x198c03683c3032a 0xc3458639037e 0x1ca00cc6710d2e 0xf0c00c83330d52)) (q (w 0x18e40df866300da 0x1a5c001868b0d02 0x1a7a00cc69b0ce2 0x14c434a80190092) (w 0x18e40df8663032a 0x1a2c340869d08ae 0x14c019803f0006 0x66001869d08ae)))))) (q (q (q (q (q (w 0xfe00180a108ad 0x62c22780e70fc9 0x115c28d80498d2a 0x49434080030d16) (w 0xc34583c30c72 0x49c0dc401b8036 0xfe40e3406d832a 0x168c2b4874700a6)) (q (w 0x5f434a81bf0cc6 0x6401f801b0d3e 0x18e4001869d08ae 0x1c4c35787ce8033) (w 0x12cc034401b873e 0x1f6426e403f8416 0x16dc2da86ad0d52 0x1b3424c40698f9e))) (q (q (w 0x4e414840738ed6 0x11ac12282d1083e 0x11341cd80730a86 0xf0c26084f700d2) (w 0x185a03dc43105b6 0x15fc2f18061053e 0xd5c07782870a82 0x23404d80bd013a)) (q (w 0x1a6c34084310c72 0x3d401780428103 0x10c416d804d030a 0x23c0cc8764805f) (w 0x119c14983830a1a 0x5340ef82fb0052 0x3b42ca803f019e 0xeec1cf819501de)))) (q (q (q (w 0xa41568074807f 0xc8435c837906fe 0xac01f80c30586 0x13541f48011047e) (w 0xab403c40298812 0x12ec2c8829b109e 0x1654185808901aa 0xa4056828701da)) (q (w 0x18e434b867100c6 0x65412983bb0102 0xbc30b84d50cc6 0xfa42048641073e) (w 0x1a6c001868b0d02 0x6240c681fe8053 0xeec01786170052 0x1024320839f00d2))) (q (q (w 0x3ec0ca85310d2a 0x198c03d869f040a 0x1a6c3408639037e 0x19c434b80030d16) (w 0xa1c18586748057 0x14401fc0551032 0xbc1dd861701da 0x32c06080c700d2)) (q (w 0x1904129802b073e 0x102426a80fb040a 0x1a5c34d807b0d3e 0x65429886950ce2) (w 0x1a0431c81bf0cc6 0xae1f480030d16 0xf4124806d0cc5 0x18e4001868b0d2a))))) (q (q (q (q (w 0x62017c69b0862 0x2da015c0330056 0x64015803d82c2 0xf0c13c869e8057) (w 0xa540e540438776 0x17e42aa85b509b6 0xb241cd847480d3 0xc0c19982b30346)) (q (w 0x7e403486a9013e 0x65426084f703f6 0x10c2478671005a 0x198c0ca85310d2a) (w 0x1a2c3408639037e 0xcc015803d0006 0x12bc36e40198032 0x1ca2015c2db07da))) (q (q (w 0xf0c34084310046 0x10a2011c0030d16 0x165409881330812 0x3ec02c806301d2) (w 0x110c1c3807e805b 0x84426784e502b6 0xfa4016817b040e 0xb6c34e80fb037e)) (q (w 0x1a7c15c86950862 0xb6340869b0d16 0x1b2427282bb0b61 0x19c2da816300ee) (w 0xe1c2ce87030582 0x83c03181310fb6 0x7dc10081f3041a 0x19040118617005a)))) (q (q (q (w 0x3ec01980a507d2 0x115c31c8019037e 0x1a7c15c86950d3a 0x1a0434d80030d16) (w 0xe1c11385de805b 0x88a02cc31f0642 0x1902028c05100aa 0xc2c02886170046)) (q (w 0x11c06580c700b2 0x18e434f83c3005a 0xc345869d08ae 0x1a0434d843105b6) (w 0x11241e340238066 0x294011802d8ffa 0x115c31c801901f6 0x122011c0030d3a))) (q (q (w 0x1a7422b85b5047a 0x14634080030d16 0x64c3c880e903f9 0x10bc093800c80ab) (w 0x21fa006c1950492 0x1540f9800f05d6 0xda007c19308ae 0x64c00780cb089e)) (q (w 0xf0c02883ad0c2e 0x3ec0df86630d3e 0xfa434586810c72 0xc34e84570c82) (w 0x16743f98238801f 0x3c3e184b110ca 0x6401980a50046 0x14c001869d08ae))))))) (q (q (q (q (q (q (w 0x3e001869d08ae 0x1a8c03e81970c11 0xa0c2a1853b0a66 0x8c22282a48047) (w 0x10c4026818505a2 0xde16d83c3089a 0x8c000804b05a1 0x1bc407b839b0a72)) (q (w 0xb6c05480a707e6 0x1372000c3c30862 0x16dc0a586ad0736 0x113403980370002) (w 0xf0c26080ab0036 0x131408c400185b6 0x4fc0a080170242 0x15ac2a3851f0d5a))) (q (q (w 0xcac09d85870afe 0x2a405381950782 0x5e0c2804d0862 0x1a54231840902dd) (w 0xeb401587490b76 0x10c416d839f01ea 0x19040c28681009a 0x198c34b8671002e)) (q (w 0x1a6c3408639037e 0xa6a00bc0030d16 0x1d6c207828701aa 0x96c36b87390226) (w 0x1a0421886950596 0x6341e3401b8d36 0xa4065803e8047 0x18e41cf80810036)))) (q (q (q (w 0xeec26a866307d2 0x3bc011864100c2 0x66c1dd832b01da 0x29410280170c2e) (w 0xc34581bf01f6 0x15c419640178c72 0x24c25384450a12 0xd5c35484dd09be)) (q (w 0x1f3c2db85b50d5a 0x190416d844d073e 0x29c34b8671002e 0x198c34d86810152) (w 0xc3458639037e 0x16d415481d0802f 0x8a41c180eb089a 0xe94066804701a2))) (q (q (w 0xbf41cb850f011a 0x1a7c00b868906da 0x1a6c16d84310002 0xcc05286970ce2) (w 0x198c07d80a9014e 0x3c31c8019037e 0xfa4001868b0d02 0x10bc11e87628003)) (q (w 0x5e16e804d0492 0x3409581f900d1 0x13041e18195047a 0x1ce43248106801b) (w 0x17e42b5851f0d92 0x130402d84dd0c06 0x1a5c338869f0786 0x6fc33180a9014e))))) (q (q (q (q (w 0x6e001868b0c72 0x1754141844b0215 0x1794158850909be 0x172c2e881170d5a) (w 0x96c42b80b30e72 0x140c34a8463085e 0xef41e080430656 0x29c34b86710776)) (q (w 0x1a2c102848f0152 0xc02240238006 0x130c28484fa8053 0x46c26e801307da) (w 0x96c2fc853f0b6a 0x9242178127047a 0x16c01180290d2a 0x29c34b86710036))) (q (q (w 0x18e40df86630152 0x4001868b0d02 0x600780190066 0x6000803d001d) (w 0xe741c684210a49 0x19c432080df0b52 0x14d405580010d2e 0x18e40df86630d36)) (q (w 0x1a7c001868b0d02 0x6a40498142801f 0xc6c0a7858d0232 0x1aa40cf85e703f2) (w 0x16ec2fe856b0a3e 0x6541e185c10b6a 0x4c00787028027 0x1a2c00086970ce2)))) (q (q (q (w 0x2ac21882db0006 0x198c29a869f0d36 0x3e3408639037e 0x102005c4d70015) (w 0x1c0c35885b50076 0x5ec20f84410016 0x7a427b81f7042a 0x19c400784c103ca)) (q (w 0xf0c00081e10d2e 0x1a7c0df866301f6 0x10c416d80030d16 0x18e429a86810d36) (w 0x149415a85b48017 0x16a41ce838d07e6 0x190416d83c301be 0x2ac00086970ce2))) (q (q (w 0x1a0429a869f0d36 0x1a2c31c81bf0cc6 0x6cc21c400f8006 0x177c09e85990456) (w 0x144c08c84730096 0x179c324814f056e 0x15ac2a386c90e5a 0x17042da85b90b76)) (q (w 0x10c416d83c30e06 0x3c05480a70156 0x1a5c338869b0016 0x1a2c34f86810002) (w 0x6fc33185350006 0x7cc2ac400b8c72 0x7c2007c1010472 0x5c024401385d6)))))) (q (q (q (q (q (w 0x3c2ce80130c2e 0x1a241e1800103c2 0x198c07d868100e2 0x1a2c34f8535037e) (w 0x21e400586390006 0x294017400b8002 0x8144328731005a 0xc22b863901f6)) (q (w 0x17bc2f686390a6a 0xc22b800103c2 0x12c4340800b0d3a 0xc34e84570bde) (w 0x21dc005800103c2 0x1a7422b80530002 0x600088770006 0x532005c09b0269))) (q (q (w 0x3b42c8806501ae 0x3e07c811101de 0x434682570c71 0x101421b87c88027) (w 0x940374019879a 0x10c425b401b8d12 0x6633780188047 0x149429583c90c91)) (q (w 0xbec40384070212 0xe4c0118019063a 0x136c3b584dd088a 0x1c3c364806b0c06) (w 0x3f42aa851f0cde 0x19c4046800b0236 0x130408281950d2e 0x1a241ae81eb0cc6)))) (q (q (q (w 0x5434e803302ca 0xc34586810d36 0x2e31c80010d1a 0xb3c010801f0aa5) (w 0x7cc230800f00ba 0x22c1328590801f 0x7e06680ed1032 0xd402e800503b5)) (q (w 0x7c1e6840303de 0x33400a800f028e 0x74254835d020a 0x19bc00c8324800b) (w 0xd74005800501fa 0x18e408281650d12 0x1a2c01980010d1a 0x1634f86410006))) (q (q (w 0x4346835d104d 0x6c002800b8c72 0x198c0ca80030d16 0x1fc404782ae800b) (w 0x17e42b5851f0e72 0xb0c1c384dd0c06 0x1a2c34b867103d6 0x4426080330006)) (q (w 0x18e4000868d06ba 0x1a3400a869d0c82 0x65405682530002 0x1a3400a86390cc6) (w 0x2c013400f8002 0x1a7c00a869d0cc6 0x1a34002869b001e 0x12a40ce40058002))))) (q (q (q (q (w 0x1a341ae81050846 0x6c00286390002 0xc3458663032a 0x1a22002c639037e) (w 0x1a3431c82570072 0x115a005c0050002 0xc005869d0026 0x7d4320869f000a)) (q (w 0x21b422c811c8017 0xcc2ff84a900ae 0x4346800b000a 0xd9c413400b8c72) (w 0x43468639000a 0xfdc0d440018016 0xae431e4005834a 0x18b431886370c52))) (q (q (w 0x55400080090006 0x2005c001039e 0xf94062400f8382 0xc24086e307ba) (w 0x40e7800b0996 0x4e00182988023 0x59c26e86f900bd 0x140428184bf08c6)) (q (w 0xe7c102802b0776 0x10ac004863b03d6 0x4c00581cf0322 0x426480010022) (w 0x2e00780010cba 0x2c007c1cf0c31 0x73c314400b8002 0x2e0aa800b0002)))) (q (q (q (w 0x8bc20b81190009 0xb142aa81fb03f2 0x65409380b10662 0x9ac3494005885a) (w 0x2c000806f0023 0x73c31540198026 0x4600880008037 0x2c00882fd0b1d)) (q (w 0x2e00c81eb0026 0x2c007c00f0001 0xfa400a82f68017 0xf3401840118002) (w 0x6d40eb83bb0f1e 0x1631283e9000a 0x15441eb82050379 0x1b0427e4013814a))) (q (q (w 0x137419a83870776 0x23423184a50956 0x1d1c3f8805f0bba 0x15a438286ad0b9e) (w 0x4c2d185630ace 0xd6c37780050876 0x2413a81eb06ca 0xa640e786290492)) (q (w 0x1600081910006 0x65400285770c55 0xa6400081cf0c46 0x70400580110006) (w 0x2002c0010992 0xdac000401182ce 0x16007800b000a 0x2e003829b0b8d)))))))) (q (q (q (w 0x99c251876900a9 0x3fc0c98009089e 0x3413385ac801f 0x184c2be800f0cfe) (w 0x14c400b823d014a 0x240e08623032a 0x10bc1f48005091e 0x10ec1e181910492)) (q (w 0x73c00182990002 0x2a004c0110002 0x1a1c1dd86e30966 0x2e00284b1040a) (w 0x78439c811303b9 0x8f430985550bee 0x1a1c003800b002e 0x64400284b1040a))) (q (q (w 0x1c8c00182990002 0x2400d876d0002 0x2002c0110002 0x2002c0050d6a) (w 0x6c00281551076 0x1a9c03740058002 0x73c00280030532 0x6000811f0002)) (w 0x402740038302 0x6 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h15 h28 h32 h44 h58 h59 h64 h78 h79 h92 h96 h114 h116 h122 h123 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2539998 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u96 (R u79 Z1587 79) 96),(R Z2485 u128 128),Z3878⟩,⟨(R u65 Z434 65),(R Z1870 u116 116),Z2849,(R Z4111 u60 60)⟩,⟨(R u79 Z812 79),(R u57 Z2074 57),(R (R Z3260 u123 123) u128 128),(R u79 Z812 79)⟩,⟨Z1194,(R u101 Z2317 101),Z3654,Z1194⟩⟩,⟨⟨(R u65 Z65 65),(R u101 (R u65 Z1698 65) 101),Z2639,(R Z3923 u12 12)⟩,⟨(R Z506 u78 78),(R u101 Z1933 101),(R (R Z2910 u116 116) u128 128),(R Z506 u78 78)⟩,⟨Z941,(R Z2167 u122 122),Z3341,Z941⟩,⟨Z1305,Z2348,Z3716,Z1305⟩⟩,⟨⟨(R u65 Z128 65),Z1760,(R u101 (R u85 Z2746 85) 101),(R (R Z3958 u60 60) u78 78)⟩,⟨(R u92 Z599 92),(R u101 Z1988 101),(R u57 Z3106 57),(R u92 Z599 92)⟩,⟨(R Z1015 u28 28),(R Z2221 u123 123),Z3509,(R Z1015 u28 28)⟩,⟨(R u96 (R u92 Z1427 92) 96),Z2387,Z3764,(R u96 (R u92 Z1427 92) 96)⟩⟩,⟨⟨(R u79 Z331 79),Z1809,Z2803,Z4056⟩,⟨Z693,Z2031,Z3192,Z693⟩,⟨(R u85 Z1110 85),Z2264,Z3572,(R u85 Z1110 85)⟩,⟨Z1500,(R u79 Z2426 79),Z3826,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u79 Z1598 79),(R u121 (R u114 Z2516 114) 121),Z3882⟩,⟨(R u65 Z449 65),(R u101 Z1891 101),Z2855,(R Z4121 u60 60)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u121 Z2096 121),Z3318,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u96 Z1216 96),Z2330,Z3661,(R u96 Z1216 96)⟩⟩,⟨⟨(R u65 Z71 65),Z1723,(R Z2646 u123 123),(R Z3928 u12 12)⟩,⟨Z532,(R u101 Z1937 101),(R u57 Z2925 57),Z532⟩,⟨Z946,Z2183,Z3412,Z946⟩,⟨(R (R Z1312 u28 28) u58 58),Z2366,Z3722,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z151,Z1773,Z2769,Z4008⟩,⟨(R u92 Z610 92),(R u101 Z1998 101),(R u57 Z3118 57),(R u92 Z610 92)⟩,⟨(R u85 Z1064 85),Z2252,Z3517,(R u85 Z1064 85)⟩,⟨(R u92 Z1435 92),Z2399,Z3784,(R u92 Z1435 92)⟩⟩,⟨⟨(R u79 Z343 79),Z1817,Z2813,Z4079⟩,⟨(R u79 Z771 79),Z2046,(R Z3209 u122 122),(R u79 Z771 79)⟩,⟨(R u21 Z1144 21),Z2268,Z3578,(R u21 Z1144 21)⟩,⟨Z1518,Z2435,Z3830,Z1518⟩⟩⟩,⟨⟨⟨Z35,(R u96 (R u92 Z1643 92) 96),(R (R u114 Z2592 114) u122 122),Z3886⟩,⟨Z469,(R u101 (R Z1904 u69 69) 101),(R Z2880 u64 64),Z4140⟩,⟨(R u85 (R u65 Z875 65) 85),Z2117,Z3325,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u96 Z1226 96),Z2336,Z3670,(R u96 Z1226 96)⟩⟩,⟨⟨(R u1 Z102 1),(R u114 Z1750 114),Z2666,(R Z3933 u12 12)⟩,⟨(R u79 Z543 79),(R u37 Z1960 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u79 Z543 79)⟩,⟨Z983,(R (R Z2194 u44 44) u59 59),Z3447,Z983⟩,⟨Z1353,(R Z2377 u78 78),Z3739,Z1353⟩⟩,⟨⟨Z172,Z1791,(R u114 Z2791 114),Z4014⟩,⟨(R (R Z639 u5 5) u15 15),Z2017,(R u121 Z3143 121),(R (R Z639 u5 5) u15 15)⟩,⟨(R u21 Z1080 21),Z2256,Z3525,(R u21 Z1080 21)⟩,⟨(R u92 Z1440 92),Z2414,Z3791,(R u92 Z1440 92)⟩⟩,⟨⟨Z386,(R Z1843 u44 44),Z2824,(R Z4097 u60 60)⟩,⟨(R u79 Z776 79),Z2051,Z3227,(R u79 Z776 79)⟩,⟨(R u85 Z1167 85),Z2276,Z3602,(R u85 Z1167 85)⟩,⟨(R u96 Z1530 96),(R Z2459 u64 64),Z3854,(R u96 Z1530 96)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u37 (R u1 Z1672 1) 37),(R Z2616 u59 59),(R (R Z3918 u12 12) u78 78)⟩,⟨(R Z480 u12 12),(R u37 Z1911 37),(R Z2885 u64 64),(R Z4157 u60 60)⟩,⟨(R Z906 u50 50),(R (R Z2143 u44 44) u58 58),Z3333,(R Z906 u50 50)⟩,⟨(R u57 Z1251 57),Z2342,Z3710,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z117 65),(R u114 Z1754 114),(R u37 (R u21 Z2720 21) 37),(R (R Z3937 u12 12) u60 60)⟩,⟨(R u79 Z551 79),Z1983,(R u121 Z2942 121),(R u79 Z551 79)⟩,⟨Z1001,Z2205,Z3470,Z1001⟩,⟨(R (R Z1365 u28 28) u59 59),(R Z2381 u78 78),Z3760,(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨Z185,Z1799,Z2795,(R Z4047 u60 60)⟩,⟨(R (R Z669 u69 69) u78 78),Z2025,(R (R Z3179 u58 58) u64 64),(R (R Z669 u69 69) u78 78)⟩,⟨(R u85 Z1103 85),Z2260,Z3566,(R u85 Z1103 85)⟩,⟨Z1470,Z2420,Z3817,Z1470⟩⟩,⟨⟨Z405,(R Z1865 u116 116),Z2839,Z4104⟩,⟨(R u79 Z808 79),Z2060,(R (R Z3234 u59 59) u64 64),(R u79 Z808 79)⟩,⟨(R u85 Z1171 85),(R u101 Z2307 101),Z3649,(R u85 Z1171 85)⟩,⟨Z1566,Z2463,Z3873,Z1566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u96 Z1588 96),(R Z2486 u128 128),Z3879⟩,⟨(R u65 Z437 65),(R u37 (R Z1888 u5 5) 37),Z2850,Z4114⟩,⟨(R u96 (R u79 Z813 79) 96),(R u57 Z2076 57),(R (R Z3262 u123 123) u128 128),(R u96 (R u79 Z813 79) 96)⟩,⟨Z1195,(R u101 Z2320 101),Z3656,Z1195⟩⟩,⟨⟨(R u65 Z66 65),(R u101 (R u65 Z1703 65) 101),(R (R Z2641 u116 116) u123 123),(R Z3924 u12 12)⟩,⟨(R Z510 u78 78),(R u101 Z1934 101),(R (R Z2911 u116 116) u128 128),(R Z510 u78 78)⟩,⟨Z943,(R Z2168 u122 122),Z3351,Z943⟩,⟨(R Z1309 u28 28),Z2356,Z3718,(R Z1309 u28 28)⟩⟩,⟨⟨(R u65 Z129 65),Z1765,Z2753,Z3986⟩,⟨(R u92 Z601 92),(R u101 Z1995 101),(R u57 Z3111 57),(R u92 Z601 92)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2222 u123 123),Z3510,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u92 Z1430 92),Z2388,Z3769,(R u92 Z1430 92)⟩⟩,⟨⟨Z332,Z1811,Z2806,(R Z4062 u60 60)⟩,⟨Z697,Z2042,(R (R Z3205 u122 122) u128 128),Z697⟩,⟨(R u85 Z1112 85),Z2265,Z3574,(R u85 Z1112 85)⟩,⟨Z1506,(R u79 Z2427 79),Z3827,Z1506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u79 Z1599 79),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3883⟩,⟨(R u65 Z450 65),(R u101 Z1894 101),Z2856,(R Z4130 u60 60)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u121 Z2100 121),Z3319,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u96 Z1217 96),Z2332,Z3663,(R u96 Z1217 96)⟩⟩,⟨⟨Z87,Z1725,Z2653,(R Z3929 u12 12)⟩,⟨(R (R Z534 u12 12) u15 15),(R u101 Z1939 101),(R u57 Z2926 57),(R (R Z534 u12 12) u15 15)⟩,⟨Z954,Z2188,Z3415,Z954⟩,⟨(R (R Z1314 u28 28) u58 58),Z2367,Z3724,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z157,Z1774,(R Z2776 u50 50),Z4010⟩,⟨(R u92 Z611 92),(R u101 Z2000 101),(R u121 Z3132 121),(R u92 Z611 92)⟩,⟨(R u85 Z1066 85),Z2253,Z3521,(R u85 Z1066 85)⟩,⟨(R u96 (R u92 Z1437 92) 96),Z2409,Z3786,(R u96 (R u92 Z1437 92) 96)⟩⟩,⟨⟨(R u79 Z344 79),Z1818,Z2814,Z4082⟩,⟨(R u79 Z772 79),Z2047,(R (R Z3210 u122 122) u128 128),(R u79 Z772 79)⟩,⟨(R u85 Z1156 85),Z2269,Z3579,(R u85 Z1156 85)⟩,⟨Z1519,Z2444,Z3833,Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 (R u92 Z1644 92) 96),(R (R (R u114 Z2593 114) u116 116) u122 122),(R Z3895 u12 12)⟩,⟨Z476,Z1905,(R Z2881 u64 64),Z4150⟩,⟨Z883,(R (R Z2138 u44 44) u58 58),Z3327,Z883⟩,⟨(R u96 Z1228 96),Z2339,Z3680,(R u96 Z1228 96)⟩⟩,⟨⟨(R u1 Z103 1),Z1751,(R u37 (R u21 Z2710 21) 37),(R Z3934 u12 12)⟩,⟨(R u79 Z544 79),(R u37 Z1970 37),(R u121 Z2939 121),(R u79 Z544 79)⟩,⟨Z985,(R (R Z2195 u44 44) u59 59),Z3449,Z985⟩,⟨Z1358,(R Z2378 u78 78),Z3756,Z1358⟩⟩,⟨⟨Z176,Z1796,(R u114 Z2792 114),Z4023⟩,⟨(R (R Z640 u5 5) u15 15),Z2019,(R u121 Z3144 121),(R (R Z640 u5 5) u15 15)⟩,⟨(R u21 Z1081 21),Z2257,Z3545,(R u21 Z1081 21)⟩,⟨(R u21 Z1449 21),(R u79 Z2415 79),Z3792,(R u21 Z1449 21)⟩⟩,⟨⟨Z400,(R Z1844 u44 44),Z2829,(R Z4098 u60 60)⟩,⟨Z777,Z2052,Z3231,Z777⟩,⟨(R u85 Z1168 85),(R u37 Z2278 37),Z3613,(R u85 Z1168 85)⟩,⟨(R u96 Z1539 96),(R (R Z2460 u44 44) u64 64),Z3861,(R u96 Z1539 96)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u37 (R u1 Z1677 1) 37),(R Z2618 u59 59),(R Z3920 u12 12)⟩,⟨Z489,(R u37 Z1913 37),(R (R Z2907 u116 116) u128 128),(R Z4162 u60 60)⟩,⟨(R u114 Z928 114),Z2154,Z3335,(R u114 Z928 114)⟩,⟨Z1282,Z2343,Z3712,Z1282⟩⟩,⟨⟨(R u65 Z118 65),(R u114 Z1755 114),(R u101 (R u85 Z2736 85) 101),(R Z3938 u12 12)⟩,⟨(R u79 Z556 79),(R u101 Z1985 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u79 Z556 79)⟩,⟨(R Z1011 u28 28),(R Z2217 u123 123),Z3488,(R Z1011 u28 28)⟩,⟨(R u92 Z1372 92),Z2382,Z3761,(R u92 Z1372 92)⟩⟩,⟨⟨Z187,Z1800,(R u114 Z2796 114),Z4052⟩,⟨Z677,Z2028,(R (R Z3180 u58 58) u64 64),Z677⟩,⟨(R u85 Z1106 85),Z2261,Z3568,(R u85 Z1106 85)⟩,⟨(R u85 Z1487 85),(R u79 Z2421 79),Z3820,(R u85 Z1487 85)⟩⟩,⟨⟨(R u1 Z411 1),Z1866,Z2840,Z4105⟩,⟨(R u96 (R u79 Z809 79) 96),Z2064,(R (R Z3236 u59 59) u64 64),(R u96 (R u79 Z809 79) 96)⟩,⟨Z1182,(R u101 Z2310 101),Z3651,Z1182⟩,⟨Z1571,(R Z2482 u128 128),Z3874,Z1571⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u96 (R u79 Z1589 79) 96),(R Z2487 u128 128),Z3880⟩,⟨(R u65 Z440 65),(R u101 Z1889 101),Z2851,Z4119⟩,⟨(R u96 Z822 96),(R u57 Z2080 57),(R Z3263 u123 123),(R u96 Z822 96)⟩,⟨Z1201,Z2325,Z3658,Z1201⟩⟩,⟨⟨(R u65 Z69 65),(R u101 (R u65 Z1704 65) 101),(R (R Z2642 u116 116) u123 123),(R Z3926 u12 12)⟩,⟨Z512,(R u101 Z1935 101),(R u57 Z2923 57),Z512⟩,⟨Z944,(R Z2169 u122 122),Z3408,Z944⟩,⟨(R (R Z1310 u28 28) u58 58),Z2358,Z3719,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z130 65),Z1770,Z2767,Z3992⟩,⟨(R u92 Z603 92),(R u101 Z1996 101),(R u57 Z3112 57),(R u92 Z603 92)⟩,⟨(R u85 Z1060 85),Z2250,Z3512,(R u85 Z1060 85)⟩,⟨(R u96 (R u92 Z1432 92) 96),Z2390,Z3773,(R u96 (R u92 Z1432 92) 96)⟩⟩,⟨⟨(R u79 Z334 79),Z1813,Z2811,Z4063⟩,⟨(R u79 Z751 79),Z2043,(R (R Z3206 u122 122) u128 128),(R u79 Z751 79)⟩,⟨Z1129,Z2266,Z3575,Z1129⟩,⟨Z1507,(R u79 Z2428 79),Z3828,Z1507⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 (R u92 Z1633 92) 96),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3884⟩,⟨Z459,(R u101 Z1895 101),Z2858,(R Z4138 u60 60)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u121 Z2102 121),Z3321,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u96 Z1222 96),Z2333,Z3665,(R u96 Z1222 96)⟩⟩,⟨⟨(R u1 Z90 1),Z1727,Z2654,(R Z3930 u12 12)⟩,⟨(R u79 Z539 79),(R u101 Z1940 101),(R u57 Z2927 57),(R u79 Z539 79)⟩,⟨Z956,(R (R Z2191 u44 44) u59 59),Z3424,Z956⟩,⟨(R u92 Z1325 92),Z2369,Z3735,(R u92 Z1325 92)⟩⟩,⟨⟨Z160,Z1775,(R Z2778 u50 50),(R Z4011 u60 60)⟩,⟨Z613,Z2011,(R u121 Z3137 121),Z613⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2254,Z3522,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u96 (R u92 Z1438 92) 96),(R u79 Z2412 79),Z3787,(R u96 (R u92 Z1438 92) 96)⟩⟩,⟨⟨(R u79 Z346 79),Z1819,Z2815,Z4089⟩,⟨(R u79 Z773 79),Z2048,Z3211,(R u79 Z773 79)⟩,⟨(R u85 Z1158 85),Z2270,Z3591,(R u85 Z1158 85)⟩,⟨Z1520,(R (R Z2456 u44 44) u64 64),Z3835,Z1520⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u96 Z1656 96) u128 128),Z2594,Z3907⟩,⟨Z478,(R u37 Z1908 37),Z2882,(R Z4151 u60 60)⟩,⟨Z894,(R (R Z2140 u44 44) u58 58),Z3328,Z894⟩,⟨(R u57 Z1239 57),Z2340,Z3707,(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z115 65),(R u114 Z1752 114),(R u37 (R u21 Z2716 21) 37),(R Z3935 u12 12)⟩,⟨(R u79 Z545 79),(R u37 Z1971 37),(R u121 Z2940 121),(R u79 Z545 79)⟩,⟨Z989,(R Z2196 u59 59),Z3454,Z989⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z2379 u78 78),Z3758,(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨Z178,Z1797,Z2793,(R Z4031 u60 60)⟩,⟨(R u79 Z657 79),Z2022,Z3158,(R u79 Z657 79)⟩,⟨(R u21 Z1085 21),Z2258,Z3563,(R u21 Z1085 21)⟩,⟨(R u21 Z1455 21),(R u79 Z2417 79),Z3810,(R u21 Z1455 21)⟩⟩,⟨⟨Z402,Z1846,Z2837,Z4100⟩,⟨Z792,Z2054,(R (R Z3232 u59 59) u64 64),Z792⟩,⟨(R u85 Z1169 85),Z2299,Z3620,(R u85 Z1169 85)⟩,⟨(R u96 Z1541 96),(R (R Z2461 u44 44) u64 64),Z3866,(R u96 Z1541 96)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u37 (R u1 Z1678 1) 37),(R Z2619 u59 59),(R Z3921 u12 12)⟩,⟨Z500,(R u37 Z1915 37),(R Z2908 u116 116),(R Z4165 u60 60)⟩,⟨Z930,(R Z2164 u122 122),Z3337,Z930⟩,⟨Z1288,Z2344,Z3713,Z1288⟩⟩,⟨⟨(R u65 Z126 65),(R u114 Z1757 114),(R u101 (R u85 Z2742 85) 101),(R Z3939 u12 12)⟩,⟨(R u92 Z594 92),(R u101 Z1986 101),(R (R (R (R Z3099 u116 116) u122 122) u123 123) u128 128),(R u92 Z594 92)⟩,⟨(R Z1013 u28 28),(R Z2219 u123 123),Z3491,(R Z1013 u28 28)⟩,⟨(R Z1393 u123 123),Z2383,Z3762,(R Z1393 u123 123)⟩⟩,⟨⟨Z190,Z1801,(R u114 Z2797 114),Z4054⟩,⟨Z684,Z2029,(R (R Z3181 u58 58) u64 64),Z684⟩,⟨(R u85 Z1107 85),Z2262,Z3569,(R u85 Z1107 85)⟩,⟨(R u85 Z1490 85),(R u79 Z2424 79),Z3823,(R u85 Z1490 85)⟩⟩,⟨⟨(R u1 Z417 1),(R Z1868 u116 116),Z2841,Z4107⟩,⟨(R u79 Z810 79),(R u57 Z2067 57),(R (R Z3258 u123 123) u128 128),(R u79 Z810 79)⟩,⟨Z1188,(R u101 Z2311 101),Z3652,Z1188⟩,⟨(R u96 (R u79 Z1582 79) 96),Z2483,Z3875,(R u96 (R u79 Z1582 79) 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u79 Z1595 79),(R Z2511 u50 50),Z3881⟩,⟨(R u65 Z446 65),(R u101 Z1890 101),Z2853,Z4120⟩,⟨(R u21 (R u1 Z836 1) 21),(R u121 Z2093 121),Z3317,(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1206 u32 32),Z2329,Z3660,(R Z1206 u32 32)⟩⟩,⟨⟨(R u65 Z70 65),Z1712,(R (R Z2644 u116 116) u123 123),(R Z3927 u12 12)⟩,⟨Z528,(R u101 Z1936 101),(R u57 Z2924 57),Z528⟩,⟨Z945,Z2170,Z3410,Z945⟩,⟨(R (R Z1311 u28 28) u58 58),Z2361,Z3721,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z141,Z1771,Z2768,Z3996⟩,⟨(R u92 Z605 92),(R u101 Z1997 101),(R u57 Z3117 57),(R u92 Z605 92)⟩,⟨(R u85 Z1062 85),Z2251,Z3515,(R u85 Z1062 85)⟩,⟨(R u96 (R u92 Z1433 92) 96),Z2394,Z3774,(R u96 (R u92 Z1433 92) 96)⟩⟩,⟨⟨(R u79 Z335 79),Z1814,Z2812,Z4064⟩,⟨(R u79 Z755 79),Z2045,(R (R Z3207 u122 122) u128 128),(R u79 Z755 79)⟩,⟨(R u21 Z1142 21),Z2267,Z3577,(R u21 Z1142 21)⟩,⟨Z1517,Z2429,Z3829,Z1517⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 (R u92 Z1637 92) 96),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3885⟩,⟨Z465,(R u101 Z1898 101),Z2859,Z4139⟩,⟨(R u85 (R u65 Z873 65) 85),(R u121 Z2106 121),Z3322,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u96 Z1223 96),Z2335,Z3668,(R u96 Z1223 96)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1735 u50 50),Z2657,(R Z3931 u12 12)⟩,⟨Z542,Z1958,(R u57 Z2928 57),Z542⟩,⟨Z980,(R (R Z2193 u44 44) u59 59),Z3430,Z980⟩,⟨Z1341,Z2372,Z3737,Z1341⟩⟩,⟨⟨(R Z163 u12 12),Z1785,(R u114 Z2790 114),(R Z4012 u60 60)⟩,⟨Z618,Z2016,(R u121 Z3138 121),Z618⟩,⟨(R u21 Z1078 21),Z2255,Z3524,(R u21 Z1078 21)⟩,⟨(R u96 (R u92 Z1439 92) 96),Z2413,Z3789,(R u96 (R u92 Z1439 92) 96)⟩⟩,⟨⟨(R Z349 u69 69),(R Z1839 u44 44),Z2823,Z4096⟩,⟨(R u79 Z775 79),Z2049,Z3225,(R u79 Z775 79)⟩,⟨(R u85 Z1166 85),Z2271,Z3598,(R u85 Z1166 85)⟩,⟨(R Z1524 u32 32),(R (R Z2458 u44 44) u64 64),Z3840,(R Z1524 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u37 (R u1 Z1666 1) 37),(R Z2615 u59 59),(R Z3915 u60 60)⟩,⟨Z479,(R u37 Z1910 37),(R Z2884 u64 64),(R Z4156 u60 60)⟩,⟨Z897,(R (R Z2141 u44 44) u58 58),Z3331,Z897⟩,⟨(R u57 Z1248 57),Z2341,Z3708,(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z116 65),Z1753,(R u37 (R u21 Z2719 21) 37),(R Z3936 u12 12)⟩,⟨Z547,(R u37 Z1974 37),(R u121 Z2941 121),Z547⟩,⟨Z995,Z2201,Z3458,Z995⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z2380 u78 78),Z3759,(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨Z182,Z1798,Z2794,Z4039⟩,⟨(R u79 Z660 79),Z2023,Z3178,(R u79 Z660 79)⟩,⟨(R u21 Z1086 21),Z2259,Z3564,(R u21 Z1086 21)⟩,⟨(R u21 Z1456 21),(R u79 Z2418 79),Z3816,(R u21 Z1456 21)⟩⟩,⟨⟨Z404,Z1855,Z2838,Z4103⟩,⟨(R (R (R Z798 u12 12) u15 15) u32 32),Z2058,(R (R Z3233 u59 59) u64 64),(R (R (R Z798 u12 12) u15 15) u32 32)⟩,⟨(R u85 Z1170 85),(R u101 Z2304 101),Z3632,(R u85 Z1170 85)⟩,⟨Z1553,Z2462,Z3868,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u101 (R u65 Z1692 65) 101),Z2636,(R Z3922 u12 12)⟩,⟨Z501,(R u101 Z1932 101),(R Z2909 u128 128),(R Z4166 u60 60)⟩,⟨Z936,(R Z2166 u122 122),Z3339,Z936⟩,⟨Z1294,Z2345,Z3715,Z1294⟩⟩,⟨⟨(R u65 Z127 65),(R u114 Z1758 114),(R u101 (R u85 Z2745 85) 101),(R Z3945 u78 78)⟩,⟨(R u92 Z597 92),(R u101 Z1987 101),Z3105,(R u92 Z597 92)⟩,⟨(R Z1014 u28 28),(R Z2220 u123 123),Z3508,(R Z1014 u28 28)⟩,⟨(R u96 (R u92 Z1426 92) 96),Z2385,Z3763,(R u96 (R u92 Z1426 92) 96)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1808,(R u114 Z2798 114),Z4055⟩,⟨Z687,Z2030,(R (R Z3184 u58 58) u64 64),Z687⟩,⟨(R u85 Z1109 85),Z2263,Z3570,(R u85 Z1109 85)⟩,⟨(R u85 Z1493 85),Z2425,Z3825,(R u85 Z1493 85)⟩⟩,⟨⟨Z429,(R Z1869 u116 116),Z2842,Z4110⟩,⟨(R u96 (R u79 Z811 79) 96),(R u57 Z2070 57),(R (R Z3259 u123 123) u128 128),(R u96 (R u79 Z811 79) 96)⟩,⟨Z1189,(R u101 Z2316 101),Z3653,Z1189⟩,⟨(R u96 Z1583 96),(R Z2484 u128 128),Z3876,(R u96 Z1583 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
