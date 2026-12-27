import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2696161 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105563317338136) (lf 57349) (lf 57349)) (lf 8412526040113556504708) (lf 13490495621) (lf 24696946736)) (node (node (lf 110510650499207) (lf 876579) (lf 110510650499207) (lf 110510650499207)) (lf 15906218149) (lf 15906513101) (lf 141304157438144)) (node (node (lf 99516339626131) (lf 1925315) (lf 99516339626131) (lf 99516339626131)) (lf 103915996995749) (lf 188022327492678) (lf 3522869)) (node (lf 119859250954395) (lf 7084401006900703232156) (lf 141302345490593) (lf 3539301))) (node (node (node (lf 1409359877) (lf 100066027552796) (lf 1409359877) (lf 1409359877)) (lf 26940786663461) (lf 118211393167559) (lf 1859795)) (node (node (lf 1155085) (lf 125355600674856) (lf 1155085) (lf 1155085)) (lf 12819226791) (lf 16040730831) (lf 3514795)) (node (node (lf 30238247673875) (lf 16644751446) (lf 30238247673875) (lf 30238247673875)) (lf 1107989974220161174) (lf 14967087323) (lf 3506497)) (node (lf 121506572181645) (lf 4228243487) (lf 1603340847750348836) (lf 3539313))) (node (node (node (lf 13221798021) (lf 12214255646) (lf 13221798021) (lf 13221798021)) (lf 1044931881915957412) (lf 128106595147913) (lf 8389615675)) (node (node (lf 10035389090457605734408) (lf 138550545711156) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 91880723694654925561987088) (lf 5436416017) (lf 3522841)) (node (lf 100615582834823) (lf 68723839311931) (lf 12839492372788972978204) (lf 3539273)) (node (lf 864779649611399312) (lf 106115691421873) (lf 136904835899561) (lf 3383707))) (node (node (node (lf 7305658333200028598407) (lf 12214255651) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1532067) (lf 1695939) (lf 1153060609606910172)) (node (node (lf 12013723795) (lf 123158187999296) (lf 12013723795) (lf 12013723795)) (lf 12282405043) (lf 1761491) (lf 3457321)) (node (lf 153933305790472) (lf 106115557187765) (lf 139103053652125) (lf 3178845)) (node (lf 29139809902597) (lf 565315) (lf 8389501029) (lf 13087408144)))) (node (node (node (node (lf 9518817198302440767492) (lf 117657945423896) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 30239321546759) (lf 125907840311429) (lf 1007699)) (node (node (lf 84122371432581) (lf 2031651) (lf 84122371432581) (lf 84122371432581)) (lf 8707709976289488437388) (lf 13758931085) (lf 3187075)) (node (node (lf 99516339658901) (lf 16913031292) (lf 99516339658901) (lf 99516339658901)) (lf 99517749035156) (lf 1540278906820018198) (lf 3473719)) (node (lf 51129237069845) (lf 35738356244511) (lf 1013431976714698912) (lf 3457383))) (node (node (node (lf 4630683653) (lf 109961632350236) (lf 4630683653) (lf 4630683653)) (lf 10920688686960707141640) (lf 927851487757353094) (lf 16712130775)) (node (node (lf 918828891648401540) (lf 138549740404776) (lf 918828891648401540) (lf 918828891648401540)) (lf 35737416622121) (lf 16040845519) (lf 3211535)) (node (node (lf 47830836387863) (lf 15772418144) (lf 47830836387863) (lf 47830836387863)) (lf 4228358203) (lf 16846151899) (lf 3227973)) (node (lf 1288063580369010702) (lf 105565935583414) (lf 130307497435301) (lf 3252619))) (node (node (node (lf 2617434119) (lf 13422362654) (lf 2617434119) (lf 2617434119)) (lf 1044931881915941000) (lf 1044949476249747652) (lf 16980598971)) (node (node (lf 7674638247921714299016) (lf 109963377180726) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 106114751766697) (lf 114912858284177) (lf 3490079)) (node (lf 118209782145159) (lf 35738221977645) (lf 123709890977949) (lf 3260747)) (node (lf 1335331) (lf 141300197744801) (lf 136355080077480) (lf 3506559))) (node (node (node (lf 13745036271621) (lf 548899) (lf 13745036271621) (lf 13745036271621)) (lf 3288703013) (lf 1925339) (lf 1153060608667254972)) (node (node (lf 15944596496403) (lf 16644571200) (lf 15944596496403) (lf 15944596496403)) (lf 12282388627) (lf 14430134419) (lf 3244331)) (node (lf 88520954929289) (lf 139100906021045) (lf 123160269373654) (lf 3375457)) (node (lf 55528894275589) (lf 1614019) (lf 8389500973) (lf 125353990062096)))) (node (node (node (node (lf 1597573) (lf 15771828248) (lf 1597573) (lf 1597573)) (lf 3691307015) (lf 47834058006599) (lf 679987)) (node (node (lf 110511187370117) (lf 98967321215016) (lf 110511187370117) (lf 110511187370117)) (lf 3288719375) (lf 8707854109071898083468) (lf 3260675)) (node (node (lf 12147957909) (lf 13422649416) (lf 12147957909) (lf 12147957909)) (lf 34638307581975) (lf 999917328870719638) (lf 3277117)) (node (lf 51129237020685) (lf 4362592311) (lf 1859683) (lf 3342701))) (node (node (node (lf 10000343173) (lf 10469859356) (lf 10000343173) (lf 10000343173)) (lf 1333091880732491784) (lf 1477224663142154308) (lf 140754200477928)) (node (node (lf 9961593105863934074886) (lf 13087703092) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 35737416605737) (lf 53331750412361) (lf 3178773)) (node (node (lf 30238650327059) (lf 15772450916) (lf 30238650327059) (lf 30238650327059)) (lf 12685107355) (lf 53332555816989) (lf 3211591)) (node (lf 123705863938201) (lf 1581121) (lf 1062975421309026468) (lf 3375485))) (node (node (node (lf 10134560903) (lf 876574) (lf 10134560903) (lf 10134560903)) (lf 10994736881380318609442) (lf 1044949476249747592) (lf 1711436586065690716)) (node (node (lf 1204243) (lf 12214689846) (lf 1204243) (lf 1204243)) (lf 797232803100295312) (lf 123709085556881) (lf 3309861)) (node (lf 963870386017198214) (lf 68723839311917) (lf 15101305037) (lf 3211601)) (node (lf 811043) (lf 141300197630113) (lf 893035) (lf 9663922192))) (node (node (node (lf 22541666230281) (lf 13422362659) (lf 22541666230281) (lf 22541666230281)) (lf 7315234853) (lf 6241787981) (lf 3129406)) (node (node (lf 29139004497941) (lf 14362001475) (lf 29139004497941) (lf 29139004497941)) (lf 33538661834773) (lf 14161584277) (lf 3457327)) (node (lf 87971199090824) (lf 139101174472885) (lf 1843297) (lf 3490145)) (node (lf 99517145063557) (lf 1613893) (lf 139104127590605) (lf 138548129792016)))) (node (node (node (node (lf 1335443) (lf 10469269532) (lf 1335443) (lf 1335443)) (lf 100616656707719) (lf 4899528711) (lf 2023635)) (node (node (lf 110512261177481) (lf 13087604776) (lf 110512261177481) (lf 110512261177481)) (lf 11142112670088899641358) (lf 5302181903) (lf 3375365)) (node (node (lf 12147925125) (lf 123159664394326) (lf 12147925125) (lf 12147925125)) (lf 1396149973036613654) (lf 6241869907) (lf 3375425)) (node (lf 10478164998020038557708) (lf 4228341815) (lf 59930162274341) (lf 3441009))) (node (node (node (lf 11074117765) (lf 286750) (lf 11074117765) (lf 11074117765)) (lf 97318121808009) (lf 1477224663142137864) (lf 17181909224)) (node (node (lf 113261375783055) (lf 125356405981236) (lf 113261375783055) (lf 113261375783055)) (lf 35737416572945) (lf 5436448841) (lf 3408153)) (node (node (lf 47832446984199) (lf 2031851) (lf 47832446984199) (lf 47832446984199)) (lf 9224227824150620029082) (lf 68725987057693) (lf 3408201)) (node (lf 106113677861009) (lf 175926223028284) (lf 24025776166) (lf 3473789))) (node (node (node (lf 13355835527) (lf 11274616867) (lf 13355835527) (lf 13355835527)) (lf 1925293) (lf 1695949) (lf 141304224768221)) (node (node (lf 10403094675) (lf 12885450816) (lf 10403094675) (lf 10403094675)) (lf 3959857203) (lf 1008921229322190992) (lf 3326247)) (node (lf 1261021641035644936) (lf 68723570810909) (lf 139103322218653) (lf 3473751)) (node (lf 1859747) (lf 9445602264933595480224) (lf 1958123) (lf 98965710602256))) (node (node (node (lf 79791760533807327459983364) (lf 15033172003) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686285) (lf 5167947789) (lf 141304224555201)) (node (node (lf 10182836931262867980292) (lf 15301640259) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 1387141674136125460) (lf 14094467220) (lf 3391797)) (node (lf 50029859676187) (lf 103915996946589) (lf 23623114832) (lf 3391845)) (node (lf 125905692565637) (lf 11953940561512599404548) (lf 16040935630) (lf 10939990040))))) (node (node (node (node (node (lf 286725) (lf 10201096216) (lf 286725) (lf 286725)) (lf 1368103) (lf 125907571875973) (lf 24696717360)) (node (node (lf 92919001325703) (lf 1925155) (lf 92919001325703) (lf 92919001325703)) (lf 12684992653) (lf 14027432077) (lf 141303889002688)) (node (node (lf 10537312403) (lf 2031683) (lf 10537312403) (lf 10537312403)) (lf 103915996995733) (lf 188022327492630) (lf 3359031)) (node (lf 119859250946194) (lf 9298023808194401632412) (lf 141302345474257) (lf 3359079))) (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (lf 22542605918217) (lf 113812943986823) (lf 1859763)) (node (node (lf 86321394720901) (lf 11275165736) (lf 86321394720901) (lf 86321394720901)) (lf 12819226767) (lf 14027448463) (lf 3547567)) (node (node (lf 47830433718291) (lf 138552827412566) (lf 47830433718291) (lf 47830433718291)) (lf 1107986125593821334) (lf 14832853203) (lf 3522881)) (node (lf 6936696433977169445004) (lf 96111964126363120197550110) (lf 130307766132933) (lf 3359091))) (node (node (node (lf 7231862348606289805445) (lf 12885426206) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560081976655523119240) (lf 128107132035269) (lf 1007707)) (node (node (lf 114910844690577) (lf 105565330604086) (lf 114910844690577) (lf 114910844690577)) (lf 106114751783081) (lf 6510223377) (lf 3277083)) (node (lf 118207768879239) (lf 33539064504349) (lf 12839492374438441746460) (lf 3162443)) (node (lf 1008894837687255184) (lf 106115691421857) (lf 128108474212521) (lf 3408255))) (node (node (node (lf 1122313) (lf 12215148598) (lf 1122313) (lf 1122313)) (lf 1925307) (lf 1794255) (lf 1153060609606910140)) (node (node (lf 14161207443) (lf 125357211287616) (lf 14161207443) (lf 14161207443)) (lf 12550840499) (lf 1794259) (lf 3506473)) (node (lf 153933305774088) (lf 106115557187741) (lf 9298167940976811278492) (lf 3277149)) (node (lf 55528894308389) (lf 581699) (lf 7315693645) (lf 109960827043856)))) (node (node (node (node (lf 1106053) (lf 123155503644696) (lf 1106053) (lf 1106053)) (lf 3691323431) (lf 15369543813) (lf 1007667)) (node (node (lf 92918464454789) (lf 2031779) (lf 92918464454789) (lf 92918464454789)) (lf 1433647) (lf 15906611405) (lf 3195139)) (node (node (lf 10537345173) (lf 117661166649416) (lf 10537345173) (lf 10537345173)) (lf 846776247694688404) (lf 122609976533143) (lf 3506487)) (node (lf 51129237069837) (lf 4362592315) (lf 1153045214564941984) (lf 3506535))) (node (node (node (lf 4630814725) (lf 117658213859356) (lf 4630814725) (lf 4630814725)) (lf 1333091880732508196) (lf 963883583311200390) (lf 16712130743)) (node (node (lf 918828892453732493) (lf 100067638165556) (lf 918828892453732493) (lf 918828892453732493)) (lf 26941189333009) (lf 14966972559) (lf 3326223)) (node (node (lf 30238247673863) (lf 16644833376) (lf 30238247673863) (lf 30238247673863)) (lf 4094124083) (lf 9224371956933029675162) (lf 3260741)) (node (lf 1288063580368977934) (lf 105565935583406) (lf 1062977070778040516) (lf 3449251))) (node (node (node (lf 4764917767) (lf 14362001438) (lf 4764917767) (lf 4764917767)) (lf 385069) (lf 936859236700815496) (lf 1135045110511911098)) (node (node (lf 7674638256168252850316) (lf 117659958689846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318390276241) (lf 123709085573265) (lf 3522847)) (node (lf 819738705199775878) (lf 35738221977629) (lf 16980353243) (lf 3293515)) (node (lf 303139) (lf 106115557105825) (lf 128108407095464) (lf 3539327))) (node (node (node (lf 22541666164741) (lf 1597475) (lf 22541666164741) (lf 22541666164741)) (lf 4094042157) (lf 1053962173398220994) (lf 3129466)) (node (node (lf 29138736029715) (lf 138551351017536) (lf 29138736029715) (lf 29138736029715)) (lf 6863008549520194945170) (lf 14698569875) (lf 3260715)) (node (lf 87971199107220) (lf 139100906021021) (lf 123160269373646) (lf 3408225)) (node (lf 88255274378863047984037892) (lf 1630403) (lf 68726792429645) (lf 9664552976)))) (node (node (node (node (lf 1204359) (lf 16644243480) (lf 1204359) (lf 1204359)) (lf 88858040197222780681601030) (lf 5302198343) (lf 1666398938913718322)) (node (node (lf 110512261111941) (lf 100066832859176) (lf 110512261111941) (lf 110512261111941)) (lf 4228243495) (lf 1695823) (lf 3293443)) (node (node (lf 99516339626117) (lf 15772221512) (lf 99516339626117) (lf 99516339626117)) (lf 1396149973036711974) (lf 1108007568553951382) (lf 3211583)) (node (lf 51131384569877) (lf 35738356146207) (lf 827491) (lf 3285391))) (node (node (node (lf 11074084997) (lf 15771861020) (lf 11074084997) (lf 11074084997)) (lf 92919941079177) (lf 12101424440460528091144) (lf 140754200477928)) (node (node (lf 96216999387271) (lf 109963242962996) (lf 96216999387271) (lf 96216999387271)) (lf 26941055115281) (lf 5436465225) (lf 3277077)) (node (node (lf 47832446984211) (lf 16644866148) (lf 47832446984211) (lf 47832446984211)) (lf 16845873339) (lf 68725718605853) (lf 3227975)) (node (lf 106113677893777) (lf 35738356260913) (lf 1062977070777794724) (lf 3391869))) (node (node (node (lf 11208302727) (lf 1925150) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 1044949476249731208) (lf 1711436586065690684)) (node (node (lf 1543675923) (lf 15772074038) (lf 1543675923) (lf 1543675923)) (lf 864788446912544912) (lf 123709085524113) (lf 3211559)) (node (lf 963870385950048390) (lf 68723839311901) (lf 16980386013) (lf 3359063)) (node (lf 1351843) (lf 869299194305052832) (lf 876643) (lf 9663963152))) (node (node (node (lf 40133852274697) (lf 13423108168) (lf 40133852274697) (lf 40133852274697)) (lf 7315365933) (lf 7315529805) (lf 25636585534)) (node (node (lf 29138736029701) (lf 14362894422) (lf 29138736029701) (lf 29138736029701)) (lf 29140480991253) (lf 14832672917) (lf 3211569)) (node (lf 1269787) (lf 106115557073053) (lf 193520556802128) (lf 3514795)) (node (lf 125906229469349) (lf 55530505183301) (lf 139104127590573) (lf 85772107743256)))) (node (node (node (node (lf 1597587) (lf 10940022812) (lf 1597587) (lf 1597587)) (lf 783718705347707014) (lf 5839118407) (lf 2023603)) (node (node (lf 110512261243017) (lf 109962437656616) (lf 110512261243017) (lf 110512261243017)) (lf 11879702695) (lf 1504246261309030414) (lf 3416479)) (node (node (lf 6641530511650192507012) (lf 125358687682646) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11437260579116744491030) (lf 8255152219) (lf 3408193)) (node (lf 88521223397525) (lf 4228341791) (lf 1603340847750594628) (lf 3457393))) (node (node (node (lf 13221601413) (lf 1335326) (lf 13221601413) (lf 13221601413)) (lf 128104984289445) (lf 128106595147973) (lf 2056315)) (node (node (lf 1187857) (lf 12080472116) (lf 1187857) (lf 1187857)) (lf 4362477609) (lf 6510223437) (lf 3424537)) (node (node (lf 84022336846697872777953286) (lf 16912449643) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1548349) (lf 68725718491165) (lf 3424585)) (node (lf 123705863905425) (lf 1441187619047702576) (lf 196819158614054) (lf 3506557))) (node (node (node (lf 11208417415) (lf 11275624488) (lf 11208417415) (lf 11208417415)) (lf 1433763) (lf 1679555) (lf 141304224768189)) (node (node (lf 12013707411) (lf 13087801408) (lf 12013707411) (lf 12013707411)) (lf 3557187603) (lf 1728595) (lf 3375401)) (node (lf 1261021641035644936) (lf 68723570745373) (lf 16980353229) (lf 3490135)) (node (lf 1351717) (lf 1153027620231053472) (lf 1925347) (lf 100065222246416))) (node (node (node (lf 79791760605864921497911300) (lf 15033720928) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 15906250925) (lf 7315628109) (lf 141303956119745)) (node (node (lf 86321931657363) (lf 15302418532) (lf 86321931657363) (lf 86321931657363)) (lf 1387137825643986964) (lf 120960373522580) (lf 3424565)) (node (lf 10404369013426366930962) (lf 139100905971885) (lf 193520556802128) (lf 3424613)) (node (lf 125906229436549) (lf 13758963909) (lf 16040935598) (lf 92369177608216))))) (node (node (node (node (node (lf 286727) (lf 13087473688) (lf 286727) (lf 286727)) (lf 30239724216359) (lf 15369609413) (lf 202317387923504)) (node (node (lf 110511187370119) (lf 1335403) (lf 110511187370119) (lf 110511187370119)) (lf 15906349229) (lf 14832738501) (lf 1157563659344150720)) (node (node (lf 12147925139) (lf 2031811) (lf 12147925139) (lf 12147925139)) (lf 103366241173668) (lf 1540278906820018198) (lf 3408183)) (node (lf 1286173) (lf 1564735) (lf 141302345474209) (lf 3408231))) (node (node (node (lf 4630585349) (lf 10469531676) (lf 4630585349) (lf 4630585349)) (lf 26940786663433) (lf 118210990497927) (lf 1728691)) (node (node (lf 95118293082253) (lf 15771959336) (lf 95118293082253) (lf 95118293082253)) (lf 8781505959783715618958) (lf 14966972615) (lf 3383707)) (node (node (lf 17044108140551) (lf 125359358771296) (lf 17044108140551) (lf 17044108140551)) (lf 1107989974220062870) (lf 16846135515) (lf 3547567)) (node (lf 8117414157133615890572) (lf 106115691405495) (lf 130307766132901) (lf 3391859))) (node (node (node (lf 1105927) (lf 548894) (lf 1105927) (lf 1105927)) (lf 1044928033423917192) (lf 128106595131529) (lf 1007675)) (node (node (lf 6493974569610265067656) (lf 12214362166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524493969) (lf 101553310987325458780586000) (lf 3326235)) (node (lf 118209782161559) (lf 68723570860085) (lf 15101305051) (lf 3195211)) (node (lf 1008911880453062808) (lf 141300197744829) (lf 136904835670185) (lf 3441023))) (node (node (node (lf 22541666164743) (lf 12885426211) (lf 22541666164743) (lf 22541666164743)) (lf 1053944579064430754) (lf 1925327) (lf 1153060609606779068)) (node (node (lf 7748434236364146507923) (lf 12885778496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12148170899) (lf 1728659) (lf 3522857)) (node (lf 88520954929301) (lf 139101174472891) (lf 123710025195735) (lf 3293533)) (node (lf 55528088969221) (lf 680003) (lf 7315693613) (lf 117657408552976)))) (node (node (node (node (lf 1204357) (lf 125354526933016) (lf 1204357) (lf 1204357)) (lf 2751782919) (lf 8412634141899923931268) (lf 811091)) (node (node (lf 110510650499205) (lf 16912449571) (lf 110510650499205) (lf 110510650499205)) (lf 3288719399) (lf 14832738445) (lf 3227907)) (node (node (lf 99516071190661) (lf 123158724870216) (lf 99516071190661) (lf 99516071190661)) (lf 103366241058964) (lf 135804653068439) (lf 3522871)) (node (lf 51131384569883) (lf 35738356211759) (lf 1153045214564843680) (lf 3539303))) (node (node (node (lf 78582687194285503361908741) (lf 123155772080156) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1333088032240467976) (lf 1646665) (lf 16577650871)) (node (node (lf 918828892453707908) (lf 105565196386356) (lf 918828892453707908) (lf 918828892453707908)) (lf 3288719401) (lf 8781650092566125265038) (lf 3457297)) (node (node (lf 47830433718279) (lf 138553498501216) (lf 47830433718279) (lf 47830433718279)) (lf 94905178124558541550665754) (lf 1810525) (lf 3293509)) (node (lf 88521223381137) (lf 105565935550638) (lf 1062977070778040484) (lf 3187075))) (node (node (node (lf 4765048839) (lf 15033171998) (lf 4765048839) (lf 4765048839)) (lf 385059) (lf 8560226109437932765320) (lf 2072701)) (node (node (lf 7674638256168252850312) (lf 123157516910646) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766673) (lf 123709085556937) (lf 3178789)) (node (lf 963853893275631750) (lf 68723839311925) (lf 14832853149) (lf 3342667)) (node (lf 319523) (lf 141300197728433) (lf 136355079848104) (lf 83572547584016))) (node (node (node (lf 40133852209157) (lf 1335363) (lf 40133852209157) (lf 40133852209157)) (lf 7315267629) (lf 1679437) (lf 25636585534)) (node (node (lf 29139004465171) (lf 13422362691) (lf 29139004465171) (lf 29139004465171)) (lf 1482805) (lf 14832787653) (lf 3309867)) (node (lf 84122707067016) (lf 106115557138605) (lf 123160269340878) (lf 3440993)) (node (lf 99517413531813) (lf 1728707) (lf 68726792429613) (lf 15771762704)))) (node (node (node (node (lf 1335431) (lf 138548666662936) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 5839069255) (lf 2056439)) (node (node (lf 92919001391241) (lf 105564391079976) (lf 92919001391241) (lf 92919001391241)) (lf 3154436111) (lf 5436465223) (lf 3326211)) (node (node (lf 10537312389) (lf 16644636744) (lf 10537312389) (lf 10537312389)) (lf 1396149973036711958) (lf 1108003719927611542) (lf 3277119)) (node (lf 51131384569869) (lf 4362592303) (lf 1053967672365564066) (lf 3375473))) (node (node (node (lf 13221568645) (lf 16644276252) (lf 13221568645) (lf 13221568645)) (lf 128104447402149) (lf 1477220814650114056) (lf 17181909238)) (node (node (lf 113809185431687) (lf 117659824472116) (lf 113809185431687) (lf 113809185431687)) (lf 3288703017) (lf 6510223439) (lf 3211543)) (node (node (lf 30238650327047) (lf 138553766936676) (lf 30238650327047) (lf 30238650327047)) (lf 12819325083) (lf 68725987057741) (lf 3293511)) (node (lf 123705863938193) (lf 1441187619047702576) (lf 6644359207) (lf 3416479))) (node (node (node (lf 13355786375) (lf 2031646) (lf 13355786375) (lf 13355786375)) (lf 1417379) (lf 745549) (lf 1711436586065559612)) (node (node (lf 1812127763) (lf 16644489270) (lf 1812127763) (lf 1812127763)) (lf 1466419) (lf 1008921229322191048) (lf 3227943)) (node (lf 1253401) (lf 33538661785629) (lf 15101304989) (lf 3408215)) (node (lf 1368227) (lf 1153027620231151792) (lf 1007723) (lf 10939924496))) (node (node (node (lf 40134926016521) (lf 14362001443) (lf 40134926016521) (lf 40134926016521)) (lf 11879686309) (lf 6241755205) (lf 141304224751841)) (node (node (lf 29139004465157) (lf 15033172035) (lf 29139004465157) (lf 29139004465157)) (lf 33538661720085) (lf 14765670596) (lf 3326257)) (node (lf 17044376608787) (lf 139101174472877) (lf 23623114844) (lf 3539297)) (node (lf 125905424130181) (lf 55530236715013) (lf 1067481769849749676) (lf 10200793112)))) (node (node (node (node (lf 873787397950718084) (lf 92369446043676) (lf 873787397950718084) (lf 873787397950718084)) (lf 819750800901554310) (lf 5839052807) (lf 2056403)) (node (node (lf 6198790635083801870468) (lf 117659019165736) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819243183) (lf 14027448519) (lf 3449251)) (node (node (lf 1237015) (lf 14362173526) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 6241869851) (lf 3440961)) (node (lf 121506840682645) (lf 4228309039) (lf 1603340847750594596) (lf 3482023))) (node (node (node (lf 11074183301) (lf 11274616862) (lf 11074183301) (lf 11074183301)) (lf 128104447385737) (lf 110514274869385) (lf 1024123)) (node (node (lf 26939175854089) (lf 15772057652) (lf 26939175854089) (lf 26939175854089)) (lf 3288670225) (lf 6510223433) (lf 3473689)) (node (node (lf 100615582834835) (lf 16913358972) (lf 100615582834835) (lf 100615582834835)) (lf 35738222026805) (lf 12839366271999406604316) (lf 3457353)) (node (lf 123708011454617) (lf 175926223028272) (lf 24025546790) (lf 3539325))) (node (node (node (lf 13355901063) (lf 12080021539) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 1794253) (lf 141304224522429)) (node (node (lf 14161191059) (lf 109964048269376) (lf 14161191059) (lf 14161191059)) (lf 3959873587) (lf 6107619411) (lf 3408169)) (node (lf 153933305790484) (lf 95509714830349899919622172) (lf 14832738461) (lf 3539287)) (node (lf 29140078370853) (lf 1153027620096835744) (lf 2056427) (lf 105562780467216))) (node (node (node (lf 84122371432583) (lf 15301640227) (lf 84122371432583) (lf 84122371432583)) (lf 12684992677) (lf 14027432133) (lf 141304157634784)) (node (node (lf 99516071190675) (lf 1925187) (lf 99516071190675) (lf 99516071190675)) (lf 11363464594523139899412) (lf 14765555860) (lf 3473717)) (node (lf 102265051635858) (lf 139100905971869) (lf 141302345490653) (lf 3457381)) (node (lf 6641602578041397330052) (lf 125907840344261) (lf 7315529777) (lf 98966247473176))))) (node (node (node (node (node (lf 286739) (lf 109961363914776) (lf 286739) (lf 286739)) (lf 3154452519) (lf 13758931077) (lf 1007715)) (node (node (lf 110512261111943) (lf 1925283) (lf 110512261111943) (lf 110512261111943)) (lf 15906218125) (lf 15906480325) (lf 3162371)) (node (node (lf 86321931657349) (lf 16912449603) (lf 86321931657349) (lf 86321931657349)) (lf 103366241173652) (lf 188022327394326) (lf 3424567)) (node (lf 33537051025429) (lf 35738356244535) (lf 1153045214564942032) (lf 3424615))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (lf 26940786647049) (lf 118211393151111) (lf 1126035161941164210)) (node (node (lf 112710479126669) (lf 16644374568) (lf 112710479126669) (lf 112710479126669)) (lf 1450033) (lf 13893165199) (lf 3178761)) (node (node (lf 30238650343447) (lf 15033262176) (lf 30238650343447) (lf 30238650343447)) (lf 9076653868811560468630) (lf 14832853147) (lf 3178821)) (node (lf 1288063580369010710) (lf 106115691372719) (lf 128108474179749) (lf 3506547))) (node (node (node (lf 2617368583) (lf 1597470) (lf 2617368583) (lf 2617368583)) (lf 1044931881915957384) (lf 128107132035209) (lf 16980599003)) (node (node (lf 7674566190327676371080) (lf 13087719478) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 123709085573321) (lf 3522845)) (node (lf 118209782145171) (lf 68723570860061) (lf 139103322218715) (lf 3244363)) (node (lf 1008911880453062800) (lf 141300197744817) (lf 136355080077512) (lf 3473791))) (node (node (node (lf 40133852209159) (lf 12886237248) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 1794243) (lf 1139548160517701820)) (node (node (lf 1220629) (lf 15772155968) (lf 1220629) (lf 1220629)) (lf 12550856883) (lf 14698602707) (lf 3195179)) (node (lf 84122774184073) (lf 103916399665309) (lf 123710025162959) (lf 3318163)) (node (lf 55528894341157) (lf 811075) (lf 8389501005) (lf 123154966773776)))) (node (node (node (node (lf 1335429) (lf 10201423896) (lf 1335429) (lf 1335429)) (lf 3691372583) (lf 1630279) (lf 811059)) (node (node (lf 92919001325701) (lf 16912769148) (lf 92919001325701) (lf 92919001325701)) (lf 4228259887) (lf 15906480269) (lf 3252619)) (node (node (lf 10268876933) (lf 125357748158536) (lf 10268876933) (lf 10268876933)) (lf 1499191) (lf 1108007568553951430) (lf 3391803)) (node (lf 33537050976269) (lf 35738356211743) (lf 1153045214430625952) (lf 3309933))) (node (node (node (lf 9463472261) (lf 125354795368476) (lf 9463472261) (lf 9463472261)) (lf 1333091880732508168) (lf 44535120453701) (lf 141303956300009)) (node (node (lf 1171471) (lf 12080144436) (lf 1171471) (lf 1171471)) (lf 4362477615) (lf 1712209) (lf 3522833)) (node (node (lf 47832447000599) (lf 15301697636) (lf 47832447000599) (lf 47832447000599)) (lf 12819341499) (lf 68725987057755) (lf 3342661)) (node (lf 106113677893785) (lf 105015844192430) (lf 1044961022799544484) (lf 3219847))) (node (node (node (lf 9597689991) (lf 15301640222) (lf 9597689991) (lf 9597689991)) (lf 483363) (lf 1044945627757707400) (lf 68726792364093)) (node (node (lf 7674638256168252833928) (lf 125356540198966) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 114912724066449) (lf 3227941)) (node (lf 963870386017198226) (lf 35738221912093) (lf 139103053766813) (lf 3359055)) (node (lf 417827) (lf 141300197728417) (lf 1925227) (lf 85771570872336))) (node (node (node (lf 40134925950981) (lf 1597603) (lf 40134925950981) (lf 40134925950981)) (lf 4094009381) (lf 5436448837) (lf 25636585534)) (node (node (lf 15944596496389) (lf 13423370312) (lf 15944596496389) (lf 15944596496389)) (lf 33538661834789) (lf 14832787605) (lf 3326251)) (node (lf 87971199107208) (lf 106115557138589) (lf 122610177982670) (lf 3473761)) (node (lf 125905692598437) (lf 1859779) (lf 110016824868412175078228012) (lf 16644177936)))) (node (node (node (node (lf 1597575) (lf 10469228572) (lf 1597575) (lf 1597575)) (lf 96218610196615) (lf 47833655336967) (lf 2023651)) (node (node (lf 110511187435657) (lf 11274838056) (lf 110511187435657) (lf 110511187435657)) (lf 4228243471) (lf 5436465167) (lf 3350935)) (node (node (lf 12147990677) (lf 138551887888456) (lf 12147990677) (lf 12147990677)) (lf 1396146124410372118) (lf 1108007568553853078) (lf 3350935)) (node (lf 10478164998020038606868) (lf 4362592287) (lf 1876069) (lf 3408241))) (node (node (node (lf 10000375941) (lf 138548935098396) (lf 10000375941) (lf 10000375941)) (lf 128104447402121) (lf 1477224663142154248) (lf 16712122600)) (node (node (lf 113811198713999) (lf 123157382692916) (lf 113811198713999) (lf 113811198713999)) (lf 4362477613) (lf 53331750395977) (lf 3375385)) (node (node (lf 47832447049751) (lf 2031723) (lf 47832447049751) (lf 47832447049751)) (lf 16845889723) (lf 53332555702301) (lf 3375433)) (node (lf 123708011454621) (lf 1441187619047702576) (lf 24025776198) (lf 3441021))) (node (node (node (lf 10134610055) (lf 16912449566) (lf 10134610055) (lf 10134610055)) (lf 1532077) (lf 12175328519692063703106) (lf 1711436585126035516)) (node (node (lf 10134659219) (lf 138550679928886) (lf 10134659219) (lf 10134659219)) (lf 3691421747) (lf 941365585509941392) (lf 3309863)) (node (lf 13745439023113) (lf 68723570810925) (lf 139103322218701) (lf 3424599)) (node (lf 1466531) (lf 1153027620231151776) (lf 1941739) (lf 92368640737296))) (node (node (node (lf 40134926082057) (lf 14362632278) (lf 40134926082057) (lf 40134926082057)) (lf 12685025453) (lf 7315497029) (lf 141304224751809)) (node (node (lf 10182728842672787832836) (lf 15033983072) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1387141674136125476) (lf 14765670548) (lf 3375413)) (node (lf 32437673631771) (lf 139101174472861) (lf 193520556802128) (lf 3375461)) (node (lf 125906229502117) (lf 11953832472922519257092) (lf 1135037413930401964) (lf 10200834072)))) (node (node (node (node (lf 1089541) (lf 98966515908636) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 98530627489893313900199942) (lf 2056371)) (node (node (lf 7379454313395251101828) (lf 123156577386536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 16040468655) (lf 14966989007) (lf 3482023)) (node (node (lf 17044108140563) (lf 15772336214) (lf 17044108140563) (lf 17044108140563)) (lf 1107989974220161190) (lf 12765696388745191374874) (lf 3473729)) (node (lf 121508719763613) (lf 4228309023) (lf 1603336999258325028) (lf 3506545))) (node (node (node (lf 13221666949) (lf 12080021534) (lf 13221666949) (lf 13221666949)) (lf 792726454291169416) (lf 128107132035271) (lf 8389615707)) (node (node (lf 44533509398543) (lf 16644472884) (lf 44533509398543) (lf 44533509398543)) (lf 4362477585) (lf 53331750363153) (lf 3490073)) (node (node (lf 118207768879251) (lf 16913465468) (lf 118207768879251) (lf 118207768879251)) (lf 35738222026781) (lf 12839492374438441861148) (lf 3490121)) (node (lf 123708011454609) (lf 175926223011888) (lf 136904835899593) (lf 3359103))) (node (node (node (lf 13356032135) (lf 12080930868) (lf 13356032135) (lf 13356032135)) (lf 1925295) (lf 1925325) (lf 139104127525053)) (node (node (lf 10403111059) (lf 117660629778496) (lf 10403111059) (lf 10403111059)) (lf 3691405331) (lf 5839151123) (lf 3424553)) (node (lf 1261021641035644936) (lf 95509714816837451367415836) (lf 16980353181) (lf 3440987)) (node (lf 55528357437477) (lf 1597507) (lf 1941613) (lf 9664225296))) (node (node (node (lf 92918464454791) (lf 15302156388) (lf 92918464454791) (lf 92918464454791)) (lf 11611185293) (lf 14832771277) (lf 141304157634752)) (node (node (lf 10268876947) (lf 1597547) (lf 10268876947) (lf 10268876947)) (lf 1387141674136010772) (lf 1761367) (lf 3506485)) (node (lf 119857237680274) (lf 139100905906333) (lf 141302345490641) (lf 3506533)) (node (lf 8412490009117514285188) (lf 15369576645) (lf 24696946768) (lf 100065759117336))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14024a0c38f0771 0x106c2804943882a 0x199c2af8834928b 0xc924a3c33b0696) (w 0x1db218ec31d0c36 0x15d4192c6bb0f56 0x252e17083209293 0x44c4a6c1f10619)) (q (w 0x254631e866e929f 0x18243374953873e 0x1de63da877892ab 0x1d4c28349578f2e) (w 0x256e35b89598d4a 0x1224054495d82c2 0x257e1b783068153 0x1cdc4b0c7c10ea5))) (q (q (w 0x105421a850712c7 0x16ec307831692cb 0x1a7c35087890e16 0x82c28387590eb6) (w 0x1f04381469f882a 0xc544b4c6b712cf 0x1eca4b5c2d702ba 0x25be3b5896d8f6a)) (q (w 0x25ce2ba89718ca2 0xc4a4bac5eb0a6a 0x7ac128839d040a 0x1a2434786cd0dd2) (w 0x1b3600486870d1a 0x11ac05680b50191 0x66c06c817c816b 0x25de4b086b68337)))) (q (q (q (w 0x182c18a49798a06 0x1f14385897b8cde 0x1d5c3ad869d0d42 0x25f630885028d43) (w 0x19844bfc61d09ed 0x260e16b83149303 0x1f043df4985826e 0x19bc4c4c7b1130f)) (q (w 0x145a4c5c63d0caa 0x1084288c5110c32 0x100427c45178ace 0x18744c7c119131b) (w 0x264e4b687969323 0xbe24cac5ff0ca2 0x26661a5899781e2 0x4a4283499b8c22))) (q (q (w 0x19dc33a88e0933b 0x24b433d88ea933f 0x164c2db499f933e 0x268e08884f69343) (w 0x1d124d2c7b50e35 0x1aa622b86a90f5e 0x1da24d3c1bd1099 0x26ae3df89a98f82)) (q (w 0x1e8c30949ad8af2 0x1eac37d47a38d4a 0x26be21280608df7 0x26c63c4879d0eb1) (w 0x18e24d9c9670ded 0x235446489b58b8a 0x170447149b79126 0x204a4dcc89511d2))))) (q (q (q (q (w 0x26ee403880d0b7e 0x1d4a4dec5c30b55 0x26a628087539352 0x1c843b8c7730ee1) (w 0x1be24e0c579137f 0x1dc42bb49c3934a 0xbea4e3c7c9138b 0x19aa4e4c69b0df2)) (q (w 0x273628089cb8c12 0x19ba4e7c3fb09e9 0x1f0438c49d18722 0x27560d7881693a7) (w 0x4ea4ebc7c10f61 0x259c38c413b8d6a 0x2766088881e8d6b 0x9924edc61b060d))) (q (q (w 0xa5418949dd8592 0xfec27e4297852e 0x2786305866a93bf 0x1e524f1c1111121) (w 0x279e3c189e58f82 0x17144f4c62b0c6d 0x27b635a83bc93d7 0x23024f7c11102d9)) (q (w 0x1ed43cb49f18222 0x27d63b4857893e7 0x115c37687670e95 0x18a431a49f784a2) (w 0x27ee48a890b13f3 0x18d24fec2190645 0xb9418349ff8c56 0x72501c1051403)))) (q (q (q (w 0x12644e64a05820a 0x28262e28636940f 0x1992505c4250039 0x1a5c3774a0d86e2) (w 0x138427b46ef84a2 0x2846307859e941f 0x992509c37d0cc9 0x42c4ec4a158c92)) (q (w 0x285e2af84f693b3 0xef250cc2e1060d 0x28762bc8a1b937e 0x287e227847d08a1) (w 0x1be2510c27504c9 0x241400e4a238f6a 0x1dcc37f49059116 0x289e08184fc944b))) (q (q (w 0xef44e9c9d30f7d 0x28ae4e183be9453 0x28b645b81bd1159 0x237a505c3eb1415) (w 0x2382517c919037a 0x2132518c1b1035e 0x7541224a338362 0x177c3344a3583a6)) (q (w 0x28e63e08782946f 0x190c3374a3b8eee 0x18643128322947b 0x1bb63768250947f) (w 0x180c4f2c9e50f7d 0x19b2521c6711483 0x7b41244a4593ca 0x274c3364a478592)))))) (q (q (q (q (q (w 0x292e4aa85029493 0x99402d82c3048d 0x28d407082e302a6 0x211c00e4a47948e) (w 0x50c09f88479076 0x662527c84b149b 0x18b419141998a72 0x7540eb886314a3)) (q (w 0x295635a83b894a7 0x1a963528703062d 0x296617c8a578dee 0xbe437dc6fb0f6d) (w 0x3c429c83590caa 0x29763d587b694b7 0xbfc52fc6fb0ca9 0x281608c8a0494c3))) (q (q (w 0x78c15d8a2b05fd 0x299629c865494c7 0x277a533c5250c4d 0x25c0b749df8aba) (w 0x29ae270851294d3 0x189a536c9890ca5 0xe441894a6f8cb2 0x29ce38c83b894e3)) (q (w 0x29d61c88a550625 0xee44d2c9a50f65 0x1be43da86dc94ef 0x29ee083817094f3) (w 0x29f636f87ab0e39 0x16ba53fc4870bed 0x297c17b4a8187fe 0x1fd2541c3590a72)))) (q (q (q (w 0x14b427a4a85871e 0x1d5e3d58756950f 0x2a2e2808a898f8a 0x1cea546c3970779) (w 0x2a463b68a8f8f56 0x2a562bc8a93886e 0x1f14383c7ab0e0d 0x2a663378313152f)) (q (w 0x1f3254dc1370fe9 0x1ea43464a9d80ea 0x17da54fc0090dd2 0x2a862d585af0502) (w 0x17dc13d82810491 0x2a961bd82649547 0x1e64553c7ab0dbd 0xda61b48aa49553))) (q (q (w 0x1db434e86df0451 0x1a763b885788453 0x179c29a89710ae5 0x1a6c3d986548dbf) (w 0x2a964b7865492e3 0xb5c17b4aab8af6 0x2abe303859c955b 0x16aa558c2e10611)) (q (w 0xe441de4ab38be2 0x2ade16b8312956b 0xdae1b5837f04c9 0x19ba1bfc1e30b3d) (w 0x1a5c34a4ab99356 0x1a5e17280e48d2b 0x9242d7827b14fd 0x7253fc1f30b5a))))) (q (q (q (q (w 0xb8418381130202 0xd341a987fd0fe6 0x271c4a941138676 0x1d6e3b9875a9577) (w 0x4045004abd8e16 0x28060f1822a8203 0x189a55fc391156d 0x18f432a4ac18c8e)) (q (w 0x2a661cf8a989587 0x25bc2bd4ac58c7a 0x26a64d48574958f 0x1952564c5e1119d) (w 0x270c1dc4a7794ee 0x15ea566c2f91597 0x2a942ba4acf897a 0x2b4655e8506954b))) (q (q (w 0xefc569c9a50ca5 0x2af418b4ad5869a 0x2b5e2f48652957b 0x1ae256cc12912b9) (w 0x1dcc39f4adb92da 0x1b0256ec6e30e7f 0x2b7e0b186c18d46 0x2b8615d85e115a9)) (q (w 0x15e2571c11d02c1 0x1a340044ae58986 0xa6c1ea468d8d1e 0x1784487468f8542) (w 0x2ba603b843495cf 0xc12575c4770ca1 0x1a8c3724aed85c2 0x2bbe351870c8dcb)))) (q (q (q (w 0x12f421b4af18626 0x1c0257ac07715e7 0x2a7c1284af78d46 0x2be60fb8aec953f) (w 0x10c257dca910af5 0x1ba41284afd897a 0x2bfe30783128dd3 0x166a580c6090ca1)) (q (w 0x1d1c22b4b038c0e 0x2c161b082648e8f 0xd9e1bc836704c9 0x1e6a1bcc9a50cad) (w 0x2c1e3b7879b8f3a 0x1ae2584c57b0c0a 0x2802585c6f90f6a 0x1a8c3d04b0d8576))) (q (q (w 0xc1a351c7230c0a 0x9f41834b0f807a 0x1cf63ce873c9623 0x2c560b18b138d7a) (w 0x1f8a58bc60b13a1 0x29d258cc4bd0986 0x1cc3eb4b1b8676 0x2c545794b1d80ee)) (q (w 0x17cc2d64af380ee 0x2c7e0938318962b 0x582590c60b0cdd 0x1a1c004496992d2) (w 0xe7c58f46878d12 0x1b863ce86e08d13 0x2af42824b238d7a 0x1aee3d586ba964b))))))) (q (q (q (q (q (q (w 0x2ca60ae8b278e3a 0xe3c18c4b2b877a 0x2cbe0948840965b 0xc5a598c06d02c5) (w 0x14b427b4b3385ae 0x210259bc0e7166b 0x1be417c4b39872e 0x1da42ba4b3b8d36)) (q (w 0x2cfe20585ae967b 0x14125a0c39f1315 0x2c9c0b04b438c22 0xe4453b4b27877e) (w 0x14e459e4a778c7a 0x2d1e0798162968b 0x19525a4c0a50195 0x2d3617c8b4b8c16))) (q (q (w 0x1a6e34d86f90f66 0x1be635f8a2505f1 0x289628387530af1 0x2122589cb1302c1) (w 0xb541904b4f8252 0x2d4e20584fc96a3 0x2d5627282e90c4d 0x39c56fcadf0ee9)) (q (w 0x1bfc5a64b578aea 0x26fc2bd4b4d8f76 0x2d6e04480c696b3 0x334062848309a9) (w 0x2d7e3e086da96bb 0x139450b47038e06 0x2d8e1c78ab696c3 0x2a92565cacb05ed)))) (q (q (q (w 0x17843284b6586b2 0x2da6296865096cf 0x194a5b5c2d71589 0x5c25b6c5e906ae) (w 0xae41df4b6f8136 0x2dce1ac882296e3 0xe0a582c36d1609 0x27943004b7584fa)) (q (w 0x2de61568b778cd6 0xc624d9c9b305f1 0x16b25bdc3bd0d6a 0x13f25bec5af090e) (w 0x14b42cd8b7f87e2 0x2aa41174b818c0e 0x2e0e094884c9553 0x13e2594cb29077d))) (q (q (w 0xd4c1df4b8589c2 0x2e263e08776970f 0x16725c5c3970cdd 0x2e3e17d8b8d8c1e) (w 0x1c943d587010ef6 0x58a380c7bd0f6e 0x1dc1174b919646 0x291652286009727)) (q (w 0x2e5600c80150299 0x2c125cbc60d0b6d 0x2e661ed83d7058e 0x186c33185a50609) (w 0x2e6e31c86350c2a 0x198c30f82750609 0x130421b427584f6 0x5dc0bc89f6973b))))) (q (q (q (q (w 0x1efe5c487be973f 0x1f12520ca410cd5 0x19ec31a4b898f56 0x94c12b83aa9743) (w 0x34005814c9747 0x2e9e33d89f8974b 0x2bb252eca5d0ef5 0x1452587c2e1161e)) (q (w 0x2ea6316814709d2 0x24125d5c4e10a29 0x1c43f14bad828e 0x24f45824baf80ee) (w 0x19ec4ff4bb186e2 0xd8c1b982649767 0xdce360815a86c7 0x16e432989d70f05))) (q (q (w 0x18da4ebc5930bc2 0x7fc1824bb58b7e 0x18e25dbc25705c6 0x17c1914bb98cf6) (w 0x18342dd4bbb80ba 0x28161f58a04977b 0x2efe30089e70b6d 0x18043ccc7ab0f31)) (q (w 0xa8410d4bc18f0e 0x189451f83211787 0x1eac3e2866a978b 0x82c2de8bc78f0e) (w 0x1e543014bc98c7a 0x17845e085b89797 0x2f36029816e9783 0xc8c1908bbb1785)))) (q (q (q (w 0x275a5e1c1450a2a 0x164c5e04bcf8c7a 0x5c401983089783 0x2d0c18d4bd1821a) (w 0xc6a5e9c7090eb2 0x1f1438486730c16 0x1e1c3c487ab0f3a 0x2f5e4ab860097ab)) (q (w 0xf6c1ee83a706c5 0x2f6e30385b697b3 0x2f4e1cf813717a5 0xc6a5eec1110611) (w 0x16e4392860f0e1a 0x4dc4a98bd50f96 0x13342c7470d873e 0x1eac3bd4bd58aae))) (q (q (w 0x2f7e2a9858e8ef7 0x19cc5c4cb890f0d 0x290631e8a4097c3 0x294a3c4c79d0f11) (w 0x2f0e5e18a53828a 0x15262b285490b15 0x29ea3c1cb5f0f05 0x17843294b5f8122)) (q (w 0x80c08e832297c7 0x1df63ce877c97cb 0x2f9e0b7803102d5 0x5c45f4c03509f1) (w 0x14b427e4beb821e 0xc1c1978b7497db 0x4441834b758612 0x1cee3cc873a97df)))))) (q (q (q (q (q (w 0xc1a3ccc29b07b5 0x154c3324bf18c3e 0xe941324bf38cf2 0x2fde2a9866897eb) (w 0x2f325fcc3f10b3d 0xa745104bcd80b6 0xc1c18682e31443 0x44427c4bfb87ba)) (q (w 0x19444c9860497fb 0x3006311830497ff 0x2ff2311c6230611 0x12042c74c0389c2) (w 0x1a5634a8008980b 0x2ffa603c5650a21 0xe141eb4bff8c7a 0x1e6418f4c098676))) (q (q (w 0x10542de4799874e 0x303619783aa9817 0xe0a607c3971315 0x7ec1844c1184ba) (w 0x3056257858c9827 0xb844a582a10645 0x30664e98670982f 0x1cec21b4c1b8776)) (q (w 0x16e239dc4c10c06 0x305c6064c1d8b26 0x2c441844c1f9296 0x3400581529623) (w 0x308e15d8c1a9843 0x2e6c14085570be9 0xc1430a86630cca 0x306a612c6350c36)))) (q (q (q (w 0xe1418e4c27872e 0x30ae33882031853 0x5ba616c61909ed 0x27cc3004c2f8b02) (w 0x16140b847b38f66 0x1c8e392872293e7 0x30ce3e58c318776 0xc7a61ac3970775)) (q (w 0x13043024c37870a 0x10542c985ba9873 0x30f631d86669877 0x2e2c61fca890a05) (w 0xb8460f83069883 0x311614086689887 0xc2427c83ff03fd 0x312615e87f0988f))) (q (q (w 0x1f8a625c0dd0c4d 0x4c0a74c4d857a 0x16c18f414f82a2 0x313e5c4867082a3) (w 0x1e1a628c4150b7a 0xc3c52947878f56 0x74c0eb8bdc8f57 0x31562a984f698a7)) (q (w 0x315e1ba836504c9 0x1f725f5c61917d5 0x30cc5c54c59857a 0x1b2a62dc3970c7a) (w 0x29b44a846cb8e4a 0x31762d1866094db 0x112a62fc63d1715 0xd4c4104c61881e))))) (q (q (q (q (w 0xd4c4144c6391ae 0x1c8c1de4c65922e 0x317c1cb8a2898cf 0x187c2eb86629453) (w 0xdc41eb830717f6 0xb84172815297f7 0xe413f81fe98d3 0x2a601d80a898d7)) (q (w 0xbaa635c1d318d5 0x177432542eb83ae 0x17e62ec85f88c97 0x17ea215c3eb0855) (w 0xfac21445d98bb2 0x16561f785948853 0x872206c3e90819 0x75410d421d83aa))) (q (q (w 0x17d62eb85f48437 0x7fa2fbc5d70bed 0x74c0fe41ff83a6 0x8060e9820083fb) (w 0x18c22fdc62b1295 0x18ac3194c6d8c52 0x31c6314863698df 0x257a510c1d31441)) (q (w 0x17442f7495f8212 0x84e0e682128bdf 0x107a1fcc3e107f1 0xf841fb441f87c6) (w 0x7ae0e581ea87ef 0x9d2596c1371659 0x175c551427586f6 0x2ede1308bb69547)))) (q (q (q (w 0x2d925e2c6191789 0x20140894b658a72 0x2f0e1878bc28227 0x1b3205ac0170169) (w 0x1a4c00446cd8396 0x1a2e34580088d27 0xb2004c6910011 0x1b9c128402d8d32)) (q (w 0x94637582508d23 0xcb214cc6f10531 0x1d0c22b432d8e1e 0x1b9e3a284568d33) (w 0x115a375c74908ad 0x1d3422b46f18e96 0x126e3a7849a88af 0x184a28fc75f0a3d))) (q (q (w 0x1e9c309470f8f4a 0x126e3e0849a8c27 0x1c3a196c7b50659 0x1e74356470f8f6a) (w 0xa663ce82988d5b 0x1b2235fc7730d7d 0x1c9436346c98ee6 0x1abe39286ae8d8f)) (q (w 0x1a2a34cc7ad0d31 0x1ebc348468b8f5e 0x1b9e3d786e68d23 0x1b52367c7a90d9d) (w 0x1ea439446d58f52 0x1ca63d487328e4b 0x22395c7930e55 0x1e4c12840098f26)))))))) (q (q (q (q (q (q (q (w 0x1bae3c986ea84a3 0x1cd2396c7670e59 0x1d9c3b247338ece 0x1a4e3b386928e6b) (w 0x1aaa378c7670de1 0x1c5c36246ab8e2e 0x1b6638b86d88d8b 0x7237ac7170de9)) (q (w 0x118400e47179202 0xfb61f6801c88c3 0x721f4c3e90039 0x23fc00e474390d6) (w 0xf7e1ef801c8e8b 0x721f5c3eb0039 0x116c00e43ef87de 0x119e233801c88b7))) (q (q (w 0x723a4c8990039 0x23bc00e474b91f6 0x1d3e46d801c8e9b 0x723afc9090039) (w 0x231c00e476591e6 0x1dce402801c8ecf 0x723c9c8f70039 0x1f8400e479d9162)) (q (w 0x76413801c8f4b 0x11aa00dc01b08d5 0x4423547a790de 0x5e00b846a8023) (w 0x1c5a235c8870f4d 0x7642ca4717910e 0x1d0e0e487428b2b 0xf7a3a2c8850e89)))) (q (q (q (w 0x7641f743df90da 0x1d2642d874887df 0x1d323a5c87f0e95 0x219c3a7474d90e6) (w 0x1d7e447875e8e9f 0x1d9a3b2c8770ec9 0x1fe43b9476790c6 0x1e4e43d87928ee7)) (q (w 0x1e923cec85f0f39 0x206c00e47a58faa 0x1e9e2e08a7e803b 0x2f0a089c7f90225) (w 0x2c05a47a98c5a 0x1eb61708a46816b 0x16823d7c1e3171d 0x284417b47b583c6))) (q (q (w 0xd3441b47c183c6 0xb6454f47d58696 0xbe40f087e185b6 0xcc0ff480585fe) (w 0x1f02413c3091622 0x24123e0ca230ef2 0x24e400880170036 0x1c6c3bc859c90c7)) (q (w 0x178457083bf0c0e 0x4f41f4486b83c6 0x4f4482486f8282 0x2e3417b48998282) (w 0x1ef43db8af70ef6 0x22c60f185e10ca6 0x231e1c781370629 0x1f2c46dcaef0629))))) (q (q (q (q (w 0xb5c1cf895311df 0x30ac60e48f3826e 0x17d4142866491ef 0x13f4243861d11f7) (w 0x23fe2a9898109ee 0x69c5f1818d0ca1 0x1f2c3e186cb12da 0x178431e839f12a6)) (q (w 0x242617283089203 0x43c3a44a1183e6 0x178461c4a4781fe 0x10544594a7f857e) (w 0x2e3e0f8830895c3 0xd4c40f4bc385c2 0x23ec3304c39869a 0x31ce27283e891f7))) (q (q (w 0x23ea63ac4fd1346 0x2f8a63bc4f5090e 0x1de44b686571702 0x2e0653f85e10f2e) (w 0xe3c16b89b31309 0x50409e879c9367 0x1bf43be859c98f3 0xbdc63ec60718f7)) (q (w 0x31fe2f081e31162 0x2152640c55f0cd1 0xb345fa4c83824e 0x2fd61ee83d7058e) (w 0xb1c642c3a707b5 0x15da643cbf518ae 0xd344354c898a5a 0x182c63f486b8576)))) (q (q (q (w 0x47428a48b19162 0x322e19d83be98ff 0xb8c646c03d0609 0x31ac0d24bb7976e) (w 0x181c3284c8f861a 0x32463bc896d0b3a 0x10e2649c4bd0871 0xa042fa4c9595f6)) (q (w 0x1994182848b192f 0x326630a861b0cc6 0x19a4332827b1429 0x81c1068a9e942b) (w 0xf414081fe953f 0x199430f8305060e 0x2edc1834c9b8cd2 0xb1c1324bb785c6))) (q (q (w 0x4843464c9d859a 0x164c10585b8993f 0x12d425d84569943 0x19aa652c5791947) (w 0x187c3334ca78c86 0x29c1858ca98bea 0x29e0d28c6b014a 0x1452655c5e30bfd)) (q (w 0x329c6514cad8c3a 0x19b432286ee995f 0x58a658ca3d1946 0x49c4bd4cb381de) (w 0xaec1df4cb5873e 0x32e62e88600996f 0x32ee0e681cb0455 0x241265ec6c10f41)))))) (q (q (q (q (q (w 0x15e265fc08d0102 0x1e3c2f74cc18eea 0x4ac34a478f8de2 0x1ac03286949987) (w 0x331e4d58574998b 0x1a5416e81210629 0x77c10482050dde 0x3326118822f03ca)) (q (w 0x484665c2df0629 0x33346628cc8999b 0x8ac5f2815c998b 0x332624585f497cb) (w 0x1c42667c6490cc9 0x2a21afc35f04a2 0x69427d80a7050e 0x29e2af81170cce))) (q (q (w 0x45c0d28c6b0615 0x187c0534cd18abe 0x2435940a799a2 0x334629885748013) (w 0xb340564cd39946 0x31c066844b0912 0x335624480ac859b 0xc1c0ed80e717c9)) (q (w 0x2f9631682e115da 0x13da66bc39f1085 0x336e2af8cd9822e 0x337609080e902b9) (w 0x19c266fc20b0b75 0x108c2254ce1873e 0x2bbc3728cc499c7 0x33143c68ca0998b)))) (q (q (q (w 0x24dc6688ca31112 0xe7c42a4cc59206 0x3282662ccc519cb 0x33143b48ce79472) (w 0x1a7634e879e998b 0x24cc6628ce98c06 0x138466d883499d7 0x156c4e74ceb99d6)) (q (w 0x33be1cb885499db 0x2f9636086e517c9 0x1652678c11909ed 0x5244824cf39272) (w 0x218c2108ba90a2a 0x33cc31386471322 0x138425e891519da 0x33ac46a82e10c5a))) (q (q (w 0x15e45f2877499eb 0x248467588d519ea 0x33ae074869297cb 0x1d3a67ac40f1341) (w 0x33de00880170036 0x10e411885990c09 0x15e267cc077097a 0x26444824cc5998a)) (q (w 0x2ea428a86270292 0x235431682e119e6 0x24542708cf5198a 0x1e6c3b8893319f2) (w 0x1c8451c8aa7151e 0xefc38c871d0e3e 0xdf449088e9106a 0x26465f2833b06e2))))) (q (q (q (q (w 0x17fa5f2c209062d 0xe6c3374cc58bbe 0x7442ce887c99e7 0x4ac64f4cf58396) (w 0x32c41cc86ee993f 0x49c18a4caf995e 0x5245dd85149963 0xc1c0828119120a)) (q (w 0x13841b8862d05c2 0x5840778cc299f3 0xc4c112816319ba 0x2bbc36082dd0732) (w 0x32bc65187cb0dde 0x33442bc82b5055a 0x330e48189371112 0x49c344822502c1))) (q (q (w 0x1dd457786c110aa 0xdc40d980a6844b 0x8961128cc2814f 0x56433789870d6d) (w 0x1f2c36581a69987 0x2bbc4c3897a99bb 0x23524bdc7750ed2 0x29c41a8cf9044a)) (q (w 0xaf43f7892109c2 0x87c4c882bb11d2 0x8962f0859a814f 0xf841f388f9120e) (w 0x1754329893a9323 0x18f45f14cf98ba2 0x33f633e83dc99f7 0x336267fc5d50ca1)))) (q (q (q (w 0x17f42bd4d0189c2 0x341607384f89a07 0x25b4683c63d0ca1 0x24cc2f085750ed6) (w 0x20d2684c0a7127e 0x342429685391a02 0x29e053893f1242 0x2eb2683c5e11a0d)) (q (w 0xa3c3364bad8292 0x342e07381629a13 0xa41fb86950e5d 0x174c2ce4d0d87c2) (w 0x344630785ba9a1f 0xc4a689c12710ad 0x174467f4d15851e 0x2600480f899ff))) (q (q (w 0x3072025c04b0b75 0xdc450c40f9851a 0x126024804a9a2f 0x166a025c46f07ed) (w 0x1dc1164d198b26 0x347625887469a37 0x19aa68fc37115d9 0x19143374d218baa)) (q (w 0x122692c38b1a47 0x138427d4d278b26 0x343a695c3f11a53 0x2c0c3294d0f8ba2) (w 0x34be02083e89a5b 0x1d2a698c0270459 0x34ce008801b002e 0x8ba69ac62d1295))))))) (q (q (q (q (q (q (w 0x8c269bc6bd0dc2 0x2ec269cc1631646 0x34aa5d8c371111e 0x181c3354d2b81ce) (w 0x34f61c2866e9a77 0x33da697c1d31a5d 0x49c18b4cf791ce 0x13e424285629a7f)) (q (w 0x350e00d83ea9a83 0x11426a2c7290e8d 0xc940b04d47895e 0xac43764d498aea) (w 0x5c3b24d4b8552 0x353648f801b0022 0x2a462bc8a910871 0x2b8a6a7c9870cdd))) (q (q (w 0x29f41174ae380ee 0x2eb42894d51877a 0x2c446234d538c5a 0x311e4c782e5020a) (w 0x18b421281490a29 0x355e39183b89aab 0xee2549ca930af5 0x356e19f8d599492)) (q (w 0xfc43608d0b1a51 0x342e2bc8a910eea 0xee26aecd2513ed 0x19c26afc6bb0e3a) (w 0x30641de4d61930e 0x359632486669ac7 0xc526b3cc4f1941 0x259c4c38b17962e)))) (q (q (q (w 0x35ae36081609ad3 0x28626b6c61d09e9 0x218a6b7c36f022e 0x82c1164d718ab6) (w 0x25a64b483189ae7 0x11bc3288a5d0b35 0x2a5c4a94d758bd6 0x2eda344c6891aef)) (q (w 0x1032199c64b0666 0x35e627b84f9090a 0x25426bdc00d020a 0xeac18f4cc7998e) (w 0x35f60ea825b04c2 0x35fe5768b0f03fd 0x144c287805d0295 0x307c5d18d7e9b03))) (q (q (w 0x14b45ab4c1f8bf6 0x10325abc4f509f2 0x13e42428d7f8022 0x2bbc3c64d8389ee) (w 0x2b4e56983b89b0b 0x2d5a6c3cd610ed1 0x14b45074b5789c2 0x103c63f4d8981ce)) (q (w 0x362e3e5867098ff 0x5626c6c9bf0ae9 0x5826c7c70b0d7e 0x36461178b239646) (w 0x364e10f85cb18e1 0x2d5e5ab83f11521 0x13526cac52d0ae9 0x14e42ba4d97893a))))) (q (q (q (q (w 0x75c0e983049b33 0x367619285789b37 0x1dc5ab4d9f82c6 0x364c0534b57897a) (w 0x45c08c801c9b27 0x368e08b88169b43 0x366a6d2c36f0619 0x350a6d3c81b06de)) (q (w 0x143a6a1c421084a 0x259c18a4da98ad6 0x2c1c2bb4dab8e32 0x36be270898e9b5b) (w 0xefa6d8c63f0ca1 0x2042284db3934a 0x36860828da09b6b 0xfac0eb8ac108d5))) (q (q (w 0xe446b44db787de 0x114450f84d89ad3 0x16562ed8594943f 0x36e622880350891) (w 0xe446b487190779 0xfac2308da89b77 0x35546be8c4708ce 0x35f66d784e105c2)) (q (w 0xaec6dec3971ac5 0x230c6e0c8411b7f 0x18a410f85711afa 0x2dea6becd93014e) (w 0xaec6dd4dc38416 0x210c1cf8d669b8b 0x145408e8dc511c6 0x41427c4dc589c2)))) (q (q (q (w 0x109421d8db71b8f 0x1a046768dc50842 0x138431486370ae2 0x82c6a84db79b5e) (w 0x29c6db8d7c9aa3 0x32341834d7d9b26 0x10ec6e383ea991b 0x36de6d784e1084a)) (q (w 0x371631e8a490779 0x29c3148d7d0c69 0x3726292864a9afb 0x10ec6db84f504c2) (w 0x9842304db789c2 0x143c294856b0c96 0x35543138db71752 0x36de6d784e105c2))) (q (q (w 0x167460e82210c01 0x1de43c3879b1b97 0x19ac3e187c50f8e 0x37362f085930c7a) (w 0x37464678dcf91ae 0x36de2ca85711b6e 0x15d46e9c9ab0cd5 0x18d433b8db69bab)) (q (w 0x29c3148d7d0c6e 0x18f43354d939b26 0xe7c3e388571b6f 0x375e6508d670f12) (w 0x375c42786891269 0x18a431a86770416 0x32be65785fe9baf 0x29c6be8dd71b25)))))) (q (q (q (q (q (w 0x364e34086349afb 0x212a6ebc7870e39 0x237c6ecc2bb1b7a 0x375c1de4ddb9afa) (w 0x375e15d83911942 0x20aa6eec1271095 0x372a6efc5391ade 0x28e43bd879b0b26)) (q (w 0x19443d887b70f72 0x246c2f0863d1b97 0x377e6be8ddb1bbe 0x248c6f0c6770c69) (w 0x376c3158ddf1bc7 0x30b26efcd7d014e 0x379631b8c2d822e 0xad43ca87c7195d))) (q (q (w 0x2f0451c8789055a 0x232c2f0820b1942 0x23c448e891b1bbe 0x18d2657cd7d10ea) (w 0x248c33b83711932 0x29c6be8ddb195e 0x32be07c83bc814f 0x166a6bec38f10a9)) (q (w 0x10321f9c3f30bd6 0x13420f4ddb890e 0x49c1c781aa9bbf 0xe3410783129bcf) (w 0x37ae10883169bd3 0x1bb43748693193e 0x37be24a85b69bdb 0x10c44764df18af2)))) (q (q (q (w 0xc7a6f9c3e307c2 0xd343294df5842a 0x37e619b864a9bef 0x2b26fdc53912e5) (w 0xbe06580cd005e 0x5c26fec11d0639 0x131c2c64dff821e 0x380e31e89949c03)) (q (w 0x2dda702c70f0f85 0x19d431a4b778c7a 0x1f0c4b68be29c0f 0xea412e83ac9c13) (w 0xeb609b89008753 0xdc24681a10159 0xde06380cd04f2 0x6862f0863d1489))) (q (q (w 0x1236048810d02e1 0x13f2480c67917f5 0x18ac7034a458b0a 0x38362a984fc9c17) (w 0x2ff2707c5a311f5 0x2f4401a8e118c4a 0x38560a2816a9c27 0x10a239dc4150e75)) (q (w 0x105454a4e1780aa 0x386e4e386709c33 0x3876191805302d9 0x140a70fc6090a05) (w 0x322710c5750ea6 0x1174056829d1b2e 0x15ac5d181c70756 0x17c02c82e7063a))))) (q (q (q (q (w 0x144c6aa8bbb084e 0x166a064c4e10a2a 0x18f45b24d978bbe 0x14e41ac898a96cb) (w 0x388e3048aa49317 0x1452712c08902e1 0x1d22713c145147e 0x130c3024e2980aa)) (q (w 0x38b604283ec9c57 0xafc584c4c31611 0x38c625284289c5f 0x13a4719c5150a26) (w 0x104c2db4e358c52 0x38e61cb86709c6f 0x5ba71dcdad0c05 0x169c0ff4e3d8286))) (q (q (w 0x297432b4e3f8082 0x5ac02881709c83 0xc32722c3cf1c87 0xd40208171079e) (w 0x39263048e209c8f 0x2b1c32b4e4b954a 0x393e58881fe9c9b 0x279c2de4e518612)) (q (w 0x464082874893cf 0x18ac0a885fa9ca7 0x27e444e415185c2 0x395e02d821a9cab) (w 0x15d272cc2a70c01 0x19dc4fc4ab99572 0x1044503849a9cb7 0x16da24dc98712c2)))) (q (q (q (w 0x39762838a079362 0x16ea112c5930449 0x27942ff4e5f9362 0x13d2731c66b1cc3) (w 0x138427a4e6587e2 0x39a65888e3e9ccf 0x1cea735c3ff09e9 0xe94510473b80e6)) (q (w 0x1cdc21b4a2195da 0x39be0c681a69cdb 0x2eaa643c1bf190d 0x164c2ce4e718292) (w 0x39d626e8e209ce7 0x25bc32b4e778a5e 0x39e629a85e7159e 0x39ee0e681cf0625))) (q (q (w 0x13da73ec12f0a09 0x69a73fc4f5007e 0x254c3e586cb073e 0x29ee0478a7a9d03) (w 0xc3418382e51a5d 0x3a16078815c9d07 0x19b2743c3910d41 0xf9416b870f0f86)) (q (w 0x3a261c8863d07ce 0x2112745c6771419 0x100427e4e8d826e 0x131c2c44e8f822a) (w 0x441ef4e918ace 0xf841bf4e938036 0xa040fe4e9587ce 0x3a661bb86689d2f))))))))) (q (q (q (q (q (q (q (q (w 0x337a74dc09b02d9 0x199266fc3e707c6 0x7cc1864e9d86ee 0x3a861ff84f89d3f) (w 0xbe2751c55f0ccd 0x1b240d34ea595ee 0x3aa6265858c9d4f 0x13e2755caf70f01)) (q (w 0x25dc0ae4ead8c32 0x14524bbc12f1cfa 0x5aa757c513094a 0x18a42894eb1837a) (w 0x49c4bd85749d67 0xb5c6584eb5871e 0x3ade2af8a0e9963 0x3ae627b848509f1))) (q (q (w 0x5c26a0cd4109ed 0x1df42cf4ebb806a 0xa9c1214ebd8dfa 0x225a75fc20303b6) (w 0x36ac1dc4ec199be 0x3b160d7816a9d87 0x162a763c2b90779 0x18f44e84ec98aaa)) (q (w 0x3b365c485b69d97 0x18f41f383e30cda 0x3b343354ecf920e 0x3b3631e83e707c6) (w 0x32c2309c75b0c25 0x154427e4cb1873e 0x264451d8cde9da3 0x3b4e270850e99bf)))) (q (q (q (w 0x3b56287805d0a25 0x144276bc4870be9 0xe3c1de4427884e 0x18a42708ed49db3) (w 0x3b76364870a9db7 0x23641c88c4f0b6d 0x3b7e1f383e30cee 0x17fa770c05b0a29)) (q (w 0x2642771c59b12ae 0x18c2772c7550ef2 0x260470686190b46 0x171466f88969dcf) (w 0xffc2d54cdf8b7e 0x241c33b88d89dd3 0x19ac338863d0722 0x3bb616b82f89dd7))) (q (q (w 0xc1a777c083048d 0x2ff427e86250cba 0x13846764ef18222 0x3bd60858a169de7) (w 0x18743324ef789c2 0x3bee30b8a809df3 0x3bf630a861d1da9 0x3b760d38edd0629)) (q (w 0x13f2602cc050cd1 0x3c060888eff87fe 0x3f417284e901c9 0x139427b40e5827e) (w 0x23f400b8e929e07 0x109e0a184269d27 0x3a82782c2870bed 0x19e45064f0789ca))))) (q (q (q (q (w 0x3c2e30e86609e13 0x3c3623e848109ea 0x2b5a787c6190c69 0xe4418a4ad786a2) (w 0x4bc789c2d71e23 0xafc26086029e2b 0x6f43ef88d91e2f 0x3a342844f198376)) (q (w 0x1e2c3ad89f911e2 0xf9c1f283e30b6e 0x17da746c903118a 0xe447674f1b850a) (w 0x3a3433a867b11b2 0x3b5278ec903118a 0x3fc1ef4f1f89ce 0x1e2c39f8df29e43))) (q (q (w 0x11fc7864f238b6e 0x3c96547871c9e1b 0x3baa793c2bb0c05 0xf8c280875b0f92) (w 0x3bae74688c507ca 0x37ca794c34d05ed 0x23b425e894312c6 0x1704760496387ca)) (q (w 0x1cdc3bc8a391322 0x23c239ccdf30e72 0x1ce4760ceeb18e2 0x3b0239cc8c50c9a) (w 0x231439c8cdf99be 0x337c47647398c9a 0x23143268739097a 0x362a39ccf1d11ea)))) (q (q (q (w 0x3b7c7464cdf95de 0x1ce64628739120e 0x12f41f383e31e45 0x26b64d68670918b) (w 0x31c26c5c10f1e41 0x26c4134e8d8b8a 0x3b7e0858a0e9d83 0x90239cc7391205)) (q (w 0xffc2244eeb8406 0x3c8624f844a9e3b 0x3c8e0a18511010a 0x1484795c4290a1d) (w 0x3cb675c856308c6 0x399a797c111141d 0x139c2894f3187fe 0x3cd6087816c9e67))) (q (q (w 0x3cde316814514d5 0x18842d78e970b55 0x3ce607f8f069d2f 0x50479dc08502dd) (w 0x1ce44f489029e7b 0x382c4b188f49e7f 0x50470e4f418e72 0x3d0476689069c3b)) (q (w 0x3d0e27c84e111e2 0x1c8c46c82bb0775 0x241c3c683c906b2 0xe147a085bb02de) (w 0xc84478820300a6 0xf8c31284e1147e 0x1ce40a0862b07ce 0x12f457d8df29e8b)))))) (q (q (q (q (q (w 0x14b4476858511ea 0x10cc39f8b4c95f7 0x18c03e87df0982 0xf841f18afb02de) (w 0x14b439c814111da 0xc741e480c88867 0x15402f857d02de 0x5043158e711db6)) (q (w 0x241c1ac84328fbf 0x13d43ef88f11e82 0xf7c45788251e8a 0x3fc08781110216) (w 0x18ac31a8f4301ce 0x17042df88970e72 0x22ba219c9031e7e 0x1de444b8ef11d2a))) (q (q (w 0x3b343c28a09120e 0x23e41f189a112c6 0x10cc39c862b0c6a 0x1f7c6c54afb9206) (w 0x13e427a810f0216 0x240c39c89f909c2 0x21123efcafb11e2 0x26443bb898718be)) (q (w 0x10cc31a867b11b2 0x23d470589070c56 0x362a219c7390fbe 0x154c27a47df80be) (w 0x10ce219890295f7 0x37ce01a803f02d9 0x18b402980551c4d 0x3a5622e856a9c4f)))) (q (q (q (w 0x3bc64c38b8b1089 0x5b403184350e6e 0x23b41f083e31b16 0x319a39bc43307fe) (w 0xc743a082bb070a 0x20c0298435112e 0xf841f1816d00c6 0xe147674c678e72)) (q (w 0x362e39c8053063a 0x2b0c29c8f1911e9 0x5bc77887b10f2a 0x18f4476864d1b16) (w 0x4440858c39104a 0xffc476873718ce 0x23d239bc63d0866 0x18ac31a867b118a))) (q (q (w 0x1ce421983ff11da 0x1cde39b88d91206 0xf9c1f182030b75 0xf941f18500918b) (w 0xb5431e87a298cf 0x1ddc51c88c50646 0xf94481862b1322 0x1cdc326873907ce)) (q (w 0x12942a58e928e6f 0x144c28a84f71d72 0x241c39c862d09c2 0x397c28048c58e6e) (w 0x80c1f383e507c6 0x14543ef88c49b17 0x18ac6c588f109c2 0x5ba3efc7391206))))) (q (q (q (q (w 0x19c2064ce270192 0x23c4280875b0f92 0xe1417483df0192 0x28fc18e83231dea) (w 0x382c6f08df30fbe 0xf941f189030c56 0x1cdc48384330e72 0x3d0477285048193)) (q (w 0x23c408e83e507c6 0x21bc200840b028a 0x1ce4219886d0192 0x18ac5da40c99206) (w 0x7cc07e830887bf 0x10ce04d816e87cb 0x16da39bcec102d9 0x7f21f3c3e707c6))) (q (q (w 0x7cc55847df84fe 0x362e1a683b8918b 0xc5a749c08d0895 0xb8c1824ec192fa) (w 0xb0c4ee4ecf83e6 0xe641ce89f693bb 0x3bc602081fc9dcb 0x3c6617081170611)) (q (w 0x359279fc63d1ba9 0x5a1b5c26506d6 0x9926b2c4c7099a 0x19943308285065e) (w 0xf4018823e9e83 0x1f863f082f89e87 0x3d1630c80ff09f1 0x29925fdc67717f5)))) (q (q (q (w 0x273a532c63d06b2 0x2f940f549cf8aa2 0x1ba434986cf0272 0x1c0c65d46cf8dda) (w 0x292a7a3c2bb14e2 0x17842ce4f498722 0x16ec3c18cba9e97 0x7440e684150576)) (q (w 0x223433b88649e9b 0x72c0e78f289e9f 0x3d4656288609e53 0xaf4114c22915c9) (w 0x22404787d310b2 0x2b14430813d0e86 0x18c0e581cf039a 0x5ac0b8883900a2))) (q (q (w 0xf3c5e84f53835e 0x4f450c82e10e86 0x20e456288610282 0x2064541885d039a) (w 0x72c0e7863d1ea6 0x20e42fd8f5097a3 0x21745e8816b0792 0x18f47a988191506)) (q (w 0x19ec33b8879111a 0x2a0e0e581cf039a 0x10e25e8c62b1885 0x286c5724f5195ba) (w 0x3d4e1cb8a1b857e 0x3d560d688390fa6 0xe1443085fb10b9 0xefc1de8a710696))))))) (q (q (q (q (q (q (w 0x73c0e6872315de 0x12f404b88709eaf 0x1dd457285790fa6 0x5ac7aa88191eae) (w 0x25442c4f5582da 0x3d6615f82bb0fa6 0x2a0c432816d1eaa 0x1f2c3364f5581ce)) (q (w 0x206441c8f57072e 0x5b40b58f590362 0x21e433a888d0c7a 0x39c54188651eaa) (w 0x3d5e51488389eab 0x27b6596838f13d9 0x23c3e9822910b1 0x218409e87430112))) (q (q (w 0x18c0e581cd13da 0x2182114c83900a2 0x8a46dd8875028a 0x3d5c446867510f2) (w 0x2a0c4328f59023a 0x6b415f87d28453 0xef41dc834b1032 0xe3c18c89670e32)) (q (w 0x314443849ed839a 0x32ea596c1cd1412 0x29f615d83bd14fa 0xe5c5968f5790b2) (w 0x18ac0a28875165b 0x8a40b889ed10c2 0x2a0c432811d1072 0xc1c58d88608453)))) (q (q (q (w 0x73c0e6861b0c56 0xcec4a6885893db 0x1d0c6dd8a750576 0x5140a1813f10c2) (w 0x7344f68b2d10ea 0x4745418865039e 0x3d54114885d1072 0x26c4283422981ce)) (q (w 0x3d3a4a6c4151876 0x32ec33582bb0c7a 0x1e343c486e50f8e 0x18d42e28859183a) (w 0x18ac43e81cd0c6e 0x2c6e3158de093db 0x2cb629c83531549 0x12f47a7cdd30af1))) (q (q (w 0x18ac5da89ec9eab 0x1da44b0894293db 0x3d5430484bd0af2 0x3d644f688709eb3) (w 0xc1c06b874293db 0xc7c10a8369161e 0x220c0e485fb02a2 0xeea7adc62b05c2)) (q (w 0x2c40bd818d017e 0x3d6c1c28670817f 0x1b0c35580be8777 0x125c28e86eb08ae) (w 0x142bc857508e2 0x21a4127824d000e 0x1dc40d581a71102 0x1f2c3e487230d96))))) (q (q (q (q (w 0x2fe7a18bc2800b 0x21f4126c94d10e1 0x91c43a85c10b8a 0x4740e680510292) (w 0x7342e2824c849f 0x21e400283ba849b 0x18ac12686330cea 0x284443a887d000b)) (q (w 0x93c3a1814701ae 0x304a05fc11d017e 0x27b4053424d821a 0x20e405f8f56849f) (w 0x305c150829d10ca 0x2fe1c2862b074e 0xec41d58005176d 0x20e408e887d070a))) (q (q (w 0x35c3a1814910ea 0xda458782e1060e 0x160e48883017e 0x160028b1b10c9) (w 0x1d0c2ca83371895 0x7240f6821904ca 0xeee31582e11106 0x1fdc1278e0710f1)) (q (w 0xeec42c81110c56 0xc1431580050646 0x2fc1b48307161e 0x1617081c91106) (w 0x21641d28a7d10c9 0x140fb81f304ca 0xe1405f8369060a 0x1617088830392)))) (q (q (q (w 0x54406b81190e85 0x20e205fc0050bf6 0xcec43282bb184e 0xb8405f83071a2e) (w 0x160028f5b10b2 0x16e205fcd5f02b9 0x105456c41c98f06 0x27e443a424f80ee)) (q (w 0x73420a85ba8777 0x317c41c449783a2 0x7342dc87890f8e 0x2f1c2dc46c383a2) (w 0x223431e81d1039a 0x1942002c0050e87 0x21f42f08cf514ba 0x22060a2851490d3))) (q (q (w 0x27b60e581cd1a35 0x27f253ec119171d 0x144444b8f8292 0x2ede15e8cba800b) (w 0x29f25fccbf909f5 0x272c2814c4b85c2 0x357e2cf887c9a37 0x5ba7a1c07102c5)) (q (w 0x154c7974f579c4e 0x7440e685b89eb7 0xdc453888649ebb 0x3d743c68aef184a) (w 0x220c0e781cd0cea 0x1982441c00510c2 0x18941844c258aa6 0x3d8609b88389ebf)))))) (q (q (q (q (q (w 0x3d8e2ab85f50cc5 0xc5a441c8831111 0x7344a64f65825e 0x3d9e2e08638929b) (w 0x2184097894d10fa 0x21c27b4c3bb000a 0x27ba7b4cf69136a 0x1e2c39f843700c6)) (q (w 0x30ec20a84bd023a 0x1704438887d129a 0x220c43c81cd0b8a 0x3da43fb89f910ea) (w 0x1e247ae48838c72 0x73409783170e12 0x25360028861039e 0x1f4c09b80bd0355))) (q (q (w 0xf741c281b91072 0x14430837107aa 0x125c43840bd854e 0x2f415d88649073) (w 0x1b84364822d1976 0x72c0e687090e16 0x25343fb888310b2 0x1b267b08316817b)) (q (w 0x21840e781cd017a 0x3a8205ec3bb000a 0x2f444443bb89c2 0x220e33b8888817b) (w 0x29c438487890b71 0x21940e881cf039a 0x2f400288611106 0x2f63c385b8800b)))) (q (q (q (w 0x73433b8f4710c9 0x313c2dc4883839e 0x27be54b866c929b 0x18a46c94f478722) (w 0x1600287429ec3 0x3d723a1caef0d91 0x1e2424b4f699472 0x7347b24f6b8e12)) (q (w 0x186c5ee4f65839e 0x4445b74f6d8c6e 0x311a7b8c1bd1edf 0xd847674c4789ca) (w 0xbf41ac88189ee7 0x72c0e780e70216 0xfda7bac00510ba 0xc2cf859d0bd6))) (q (q (w 0x1acc39581d10396 0x73c1ac82fb01ee 0x21740e580070006 0x288c0aa8779000a) (w 0x21c4750887d05ee 0x1442e81cb039e 0xc5a001ca231eea 0x734762811d1ed6)) (q (w 0x27fa003c865039e 0x1c43088891506 0xbdc43283591032 0x72c7ba80031e52) (w 0x217438784db1446 0xe0e781d1000a 0x21e433584bd138d 0x206427b852d0aaa))))) (q (q (q (q (w 0x72c17d80e701e2 0x217438784db1446 0x1e0e781d1000a 0x17ae43e85e119e9) (w 0x16fc2f546b38b82 0x18ac00388710c6e 0xffc27d40078ef2 0x1fdc00388888bd7)) (q (w 0xfc46af40078006 0x7440e584f91d42 0xc5c38487891072 0x39c0e781cd025e) (w 0x1fdc003886105f6 0x73c38784db0006 0x1442e81d10396 0xe31e87791446))) (q (q (w 0x3d72003c4810b55 0x28da001c0030f0a 0xa1c2fa472b8676 0x3d344384839891e) (w 0x19942af8818946f 0x223433b86389abf 0xd2c6af4ec58006 0x1c1451182f70676)) (q (w 0x1854315886114e2 0x21740e581cf039a 0x2194001888d000a 0x13ea6afc6311d8a) (w 0x20642af8ea30c3a 0xcec1a580e71e53 0xbdc17d83f10bbe 0x72c0e7859f0b3a)))) (q (q (q (w 0x2bdc002885d03a2 0x3d363b587790eea 0x3d227b5c9e910c1 0x4bc5778e870f96) (w 0x39c5bf4f499eca 0x1de417d859f1eef 0x14b458686dd1446 0x73c0e68f4d0aea)) (q (w 0x1442e81d10396 0x21947a48f6a9e9b 0x27243824f499d8a 0x72c0e781cd14e2) (w 0x8a47b5800510ba 0x21946af8f490fee 0x2bdc3c64d5f9d8a 0x73c7ae82fb1d8b))) (q (q (w 0x3d26002885d0396 0x3d224e4c9c90db9 0x3d2631586350452 0x28de6af85bf146d) (w 0x21f40018f4d1119 0x39c4e44f4d946e 0x73c0e688ff161a 0x1442e887d0396)) (q (w 0x28dc7a688790cea 0x3ca24e4c003111a 0x3c419d85df07e2 0xbdc67a859f01ce) (w 0x1e1457b877905f6 0x21c443e8c3b0f1a 0x73c0e685c50b82 0x1442e81d10396)))))))) (q (q (q (q (q (q (q (w 0x2c366af8003111a 0x21644e48de110c9 0x18ac001888d161a 0x18d24e4cf490fee) (w 0x39c11483f11d5a 0x2bdc3bc82fb0b3e 0x1fdc61d878d0f0a 0x1704586887110fa)) (q (w 0x72c0e781cd0b8a 0x357c002885d03a2 0x73c0e687428453 0x3c3a3a1c9c910c2) (w 0x218411488591106 0x2c36001888d1392 0xbec37b89670d91 0xfc458684f901ce))) (q (q (w 0x7343a187810b3e 0x21840e881cb039e 0x1b26002885d1392 0x1f4c3a1c1b907b5) (w 0x2edc3fb8385054e 0x1b947b28e7b1976 0x219424b878d15de 0x21f42df8a3710e2)) (q (w 0x8a442c88830d92 0x22346af89c910c2 0x127c2c740038006 0x125e1cb83b88453) (w 0x1402364c4710a81 0x1f4e33584950c12 0x2222430c4af0af1 0x103c22740038006)))) (q (q (q (w 0x27261f88d049107 0x12f403b8f5113d9 0x16fc31e886893db 0x223443c89ed10e2) (w 0xfc4296855f0aaa 0x3c427c84f71032 0x1384002885d01ce 0x31c417d800310ea)) (q (w 0xc43a81cb039e 0x1bda434c00510ba 0x21a643489ed9ed2 0x28de0018c7110e9) (w 0x2bec2968acf10f1 0x167c44683f109ea 0x1e2c3bc87710d66 0x21f443885b90f0a))) (q (q (w 0x216451b85c10b8a 0x7440e581cd10d2 0x1ace001887509c2 0x1de417e89c90b3d) (w 0x16e43c6878515ee 0x19dc43e88650696 0x73c0e689f90b82 0x1442e81d10396)) (q (w 0x21d42708ef51032 0x1635987f70006 0x219415d81c91975 0x73400288591bc2) (w 0xc43a862903a2 0x14361888c800b 0x27b47ba8a828397 0x22340e5886513f2))))) (q (q (q (q (w 0x1fdc0018875000a 0x21d431486370d66 0x13844c640038006 0x72e2ab8c04800b) (w 0x39c0e6c4e118a9 0x746244840c839f 0x155e0b783c90639 0x200a001c0031111)) (q (w 0x123c78240c98192 0x1b0e2708eb28d67 0x2e3a3fbc62d1ce1 0x6462348038c5a) (w 0x21660098e349033 0x31d242ec6750c71 0x17443c748658222 0x21a62388d748f1f))) (q (q (w 0x321a438c03f1c8d 0x118c2b648758cf2 0xb941f245698ad2 0x15b62728d7a87cb) (w 0x307a24dc4b30935 0x2643f748798c56 0x21c482487d914e 0x7b468f4889914e)) (q (w 0xdfe2c9837e911b 0x272600180ef19d5 0x157c08b897f1425 0x2ebc54e880692ff) (w 0x1d1c39283f693db 0x28de0f482fa9427 0x2a0e10680650459 0x1a7a54ec4870cd1)))) (q (q (q (w 0x27fc4614b0d825e 0x2ff47348bdc971f 0x44431a86190c36 0x259c4b08ec0975f) (w 0x137c0918504976f 0x3af417d4c05882a 0xa3c57f85b8983f 0x1042d3840c95ff)) (q (w 0x4445fe8eb9188f 0x209c04183ec98eb 0x209e0e986250066 0x164c643c4150b6d) (w 0x33ae4988d329977 0x58c0b080d31a19 0x48c2814cf58006 0x34ce648876a9a0b))) (q (q (w 0x14126afc5e1159e 0xb7c18b4d75882a 0x43471242df8266 0x4447278bdc9af7) (w 0x38d60de81709c4b 0x39fc0b68f2d1841 0xb8430d808f0016 0x7c4186836f06e2)) (q (w 0x29f4312898f0222 0xfa42b184fa9c8f 0x209c727c45b08ce 0x1fc2413c1d30222) (w 0x20d2734c7cf0a72 0x1d4c2834e718a72 0x4dc1cf8a4a8ea7 0x3ace10b823e9cf7)))))) (q (q (q (q (q (w 0x15b2557caaf17c5 0x390c5b7879307ca 0x2d044664ebd8222 0xdc439b892d027a) (w 0xc1c2b6852d0676 0x4c17283e510ca 0x391c426887b0222 0x26d430c8c749e0b)) (q (w 0xf3c123823f0c6a 0x282463a4f298796 0xc3430d86250f5a 0x16c4958f29060e) (w 0x1e4c041816d0286 0x4444948ebd1e0a 0x261c67047ad9c8e 0x3af62bb876918eb))) (q (q (w 0x6e43f788550986 0x14b45048b6f11aa 0x3ae427c89a3081a 0xc1c50c861b0c4a) (w 0x39ca74fc1111d3e 0x14e42f08e419c82 0x3ca4499893f106a 0x44411a823d02e2)) (q (w 0x76c1b783710676 0x7cc72387ad1d3e 0x91c77788269e0b 0x7cc1b783711c8e) (w 0xf2c11c8170904f 0x209c04d856c8473 0x44411c81f3048e 0x118c2158a1e8473)))) (q (q (q (w 0x13942b6813f1a82 0xf3c02d8639120a 0x8cc0b8816d0372 0x4440f98f050472) (w 0x1eb474f836f06e2 0x3acc13242339c8e 0x393c234808313ba 0x75c31282e51a82)) (q (w 0xd841b782330612 0x44474f836d06e2 0x1f8a119c7ad1c8e 0x12f42618913193a) (w 0x4400d87a48473 0x162a3d6c7ed002e 0xa3430142298452 0x209e3bc87ae8fdb))) (q (q (w 0xb5c50fcdab076d 0x28442b64dab8722 0x17c2884a11820a 0x1542884e4780b6) (w 0x17944fb4e4f80a2 0xc2cf859d08ee 0xe7c09b83189d3f 0x3a4e2008e929d67)) (q (w 0x140a782c1291a35 0x30c43de4f298252 0x134426580109863 0x23ec2f986609e5b) (w 0x3d3609481609e93 0x3d462bc84710ae9 0x20125cfc003173d 0xc54f48058006))))) (q (q (q (q (w 0x1a1e0018686953f 0x1a52345c0030d15 0xc34646958006 0x1a4e00186928d1b) (w 0x1bba376c0030dd9 0xc37446ef8006 0x1a4600186908dd3 0x3572128c00304a1)) (q (w 0xc4fb4d5d8006 0x352e0018d4a93ef 0x34321afc00306bd 0xc0044d0d8006) (w 0x327e0018c9e8013 0x3b926f6c0031bd9 0xc3f04ee58006 0xe00186ce8fc3))) (q (q (w 0x27a2367c1030e91 0x1bac3b14f5d8b82 0x15aa364c6c90ec7 0x14542528f658a42) (w 0x3dae34986ec9ed3 0x242a7bac4190b75 0x78c44e4f79897a 0x25411f4f7b9236)) (q (w 0x245c25f87f09efb 0x355e6ab87ca9eff 0x25327c0c3971c72 0x1a1c3534f838b26) (w 0x1b4203dc07b0d4f 0x5ba0f5c1eb0d26 0x1b5410946d1812a 0x12f45214f858dd2)))) (q (q (q (w 0x3e2625e86029f0f 0x6c00880170f25 0x1a5422b4f8b9252 0x3e3e30785b89f1b) (w 0x13a431681470a25 0x2a762428a9c9f23 0x112a7c9c1e305f5 0x187c3304f9588fe)) (q (w 0x3e660de858e9f2f 0x189430c81450641 0x1a643b0853c9f37 0xbe401381ea8a7b) (w 0x1a2c09d41eb85ee 0x122c24085888277 0x3e7614380aa8ec3 0xe3c18a86b51281))) (q (q (w 0x100408784fc9f3f 0x3e8e018844a9f43 0xc527d2c40109fa 0x198a7d3c2d7025e) (w 0x38427d4c5d70bba 0x44472183071d06 0x5bc06b81709c23 0x1c0e381822e9f57)) (q (w 0x98c12f830f075d 0x4f40a087169f5b 0x3ebe4ff88d28e2f 0x3eb61e389391f5a) (w 0x2c7a7d8c20b156d 0x175c7744b1f8416 0x16fc2d64ee98bb6 0x8ac5c981db1226))))))) (q (q (q (q (q (q (w 0x189a7d9c5db0bae 0x43c278871705d6 0x5c47d5816f0222 0x24e47d9862f1022) (w 0x76c03185ad0b62 0x98c2ee822b045e 0x13c645285db0bae 0x20440b8810f0e2d)) (q (w 0x18c452891300ee 0x82c469831d07fe 0x24e27d9c203114a 0xf438b4fb58b7e) (w 0x244c03b881102e2 0x3ecc2d585b11f6a 0xc742ed85d700c6 0x80c452820b11a6))) (q (q (w 0x3e2c11c8a408e2f 0x173433b867b127a 0x117c1318887054e 0x16c41ff846908ca) (w 0x1c5c11881db0b5a 0x176c2eb82a709e2 0xf4445289311f5a 0x98e3148bb48473)) (q (w 0x24e433b8db71279 0x8e611c86db130e 0x18a476d84e11e55 0x13c62df8ee887a3) (w 0x18e22e6c5e913ed 0x2f247d747178b7e 0x247c38b8913082a 0x24e411c88a513f2)))) (q (q (q (w 0x183c64348879262 0x17742eb8c249e57 0x3e2425e8dac984b 0x3ebc27889129f5f) (w 0x11a4232845f1f16 0x175c3308c250a5a 0xa9c443893d0bba 0x8e649889390472)) (q (w 0x1b6a278c21b063d 0x395c190488799ce 0x17845bb4e57863e 0x19dc5e0893c9f67) (w 0x54417084f09f6b 0x2ebc31c44f18c56 0x24f45d88fa8975f 0x82c7da8bc104be))) (q (q (w 0x97c7d684f111a6 0x2ec611c82a7114a 0x24e2712c98f1c49 0x43c71a4bb19762) (w 0x37847d9893c9f5b 0x3ede35f8e849f6b 0xa9c49c862b1f69 0x221c1154fb58472)) (q (w 0x3ed4469820b1f73 0xa9c5d888bd03c6 0x24a211cc8a50472 0x3ebc4894bb18aa6) (w 0x117c2a989b51f16 0x1984296846908ca 0x19dc15385dd0bae 0x3ebe11c893d1272))))) (q (q (q (q (w 0x26d448984c11481 0x247c20a84309f6b 0x17042d58c7107e2 0x8ca7ddc5db0bae) (w 0x3ed449c4f719ee2 0x119416787ad054e 0x8e47d7845f08d2 0x3e2c2618a409f6b)) (q (w 0x11a4232845f0cf6 0x1eb47d78fb51272 0x117c1538239059e 0x141a11cc46908ca) (w 0x3a8c41947ad825e 0x17843004faf927a 0x16b477885aa9f6b 0x9662ed85d704b2))) (q (q (w 0x16c22edc4df0e1d 0x4cc2814ef18816 0x236e08e88da9f7b 0x3efe09f80ff02d9) (w 0x5ba7e0c39710a5 0x3641f54fc3828a 0x4bc6dd40d9807e 0x3f161708bdc9b77)) (q (w 0x17741a6834b1f5d 0x2bea7d7c33b0bae 0x138473f4fc789c2 0x239a7e5c5531f93) (w 0x9cc2ce4fcd9f82 0x12f47dd427384de 0xcf41a486ee9f77 0x261c4aa89429f9f)))) (q (q (q (w 0x270c1db495592c2 0xc2408483829fa3 0x27a44694fd3860a 0x82c0f18fb89fab) (w 0xb6416d8a9e9f73 0x1e635380789faf 0x247a353cd110625 0x36f44294d1193f2)) (q (w 0x8e611c88e7054e 0x8c27ecc61b0609 0xe146fe4fdb80ee 0x3b8602f8ee09bfb) (w 0xefa7eec05f0851 0x31c448f4fdf85ea 0x28043c18c1c9fc3 0x39cc51d8ca09403))) (q (q (w 0x3f962f08fe383c6 0x3e9a12cc2591262 0x96445e4a5594aa 0x257c6a04259914a) (w 0x18dc08886190c36 0x244c7dd840c92bf 0x117e22f8a7b16de 0x117c4f4825911a5)) (q (w 0x20cc0d7810b09f2 0x257c30c88bd14ca 0x1f144b68a8f0c6e 0x24f42348db70f86) (w 0x18e433d89290cee 0x178473942599022 0x3ba4120893103b6 0x80c1058913114a)))))) (q (q (q (q (q (w 0x141c4be8317082a 0x2bbc7ea8239025e 0x1d5c3e187790f96 0x19dc49e8db70f8a) (w 0x8e67f0863904b2 0xcec7d78bef1179 0x19c43e587230772 0x18dc469861b0722)) (q (w 0x96611c88e713d2 0x25f422fc8ef0ce1 0x4bc1c88e871067 0x9644088fd512bf) (w 0x8e67f0823911ce 0xbe418a80d303d5 0x2f8c10882d71f62 0x18f41a68abf15ae))) (q (q (w 0x25b43e58af715de 0x9661c889510f86 0x204625e89c50f15 0x26d448984151342) (w 0x3ba667386f695af 0x2b5c45281e305ee 0x24a256bcbb105ae 0x105461285bd1022)) (q (w 0x16fc45289130416 0x198429682390b82 0x24c2408c5dd0bae 0x234c48f881115ae) (w 0x22f46f0862b0c52 0x19841b8833b0a5a 0x175c2ee86771f52 0xc1c31284f69023)))) (q (q (q (w 0x309620684f495af 0x16e42e282211149 0x1de43c389131ce6 0x8863e187c5097a) (w 0x398a7d4c4bd1cc5 0x8e47d98db70442 0x8862f0863d0b26 0x24f27d7c38512a1)) (q (w 0x24a2110c8110442 0x214a110c2211742 0x12cc7724fb38e1a 0x18044a88ca704d2) (w 0x1f1c1f98e730bfe 0x28e43c487790f2a 0x26d44898cbb0f0a 0x17847d9820b114a))) (q (q (w 0x18a4469891f0b26 0x173c110862f0c56 0x204449e823911fa 0x247c1058fb28443) (w 0x18d4315862911a6 0x17044528811127a 0xfce11c82211262 0x1e1c4a1860d190d)) (q (w 0x173e6db87c50eae 0x82c2de8c7f062d 0x11942b583d091fb 0x19ec2e7891f08d2) (w 0x24c42df891307e6 0x8e4408893d0442 0x1dc45678bb08443 0x34442968cbb0f16))))) (q (q (q (q (w 0x24c42eb85dd0cc2 0x8e42e289130b82 0x18041d9866c87e7 0x25b43ca87c717c6) (w 0x17843c28a390f12 0x32ec68844658c7a 0x239c1f9893d08ca 0x24c42e289130442)) (q (w 0x19c21f9c2390b82 0x1da4234c9871f82 0x88447384bd0af2 0x244c1f986751252) (w 0xfce11c88a50b8a 0x1e6c2cd842f0bfd 0x25443e187c70ef2 0x178423289a11f82))) (q (q (w 0x244c2c983f3127a 0x22942e085c51262 0xfce11088e70472 0xefa408c10b02d5) (w 0x375c46948a59b1a 0x239c1f986350c56 0x8e42df89310442 0x47447b88d29763)) (q (w 0x28e44c38e211942 0x15d46ea87690c12 0xcec613885291ef 0x1a0447b852d0cce) (w 0x175c2ee891f1762 0x239c2b883f30576 0x8e42df89310442 0x14b464586668473)))) (q (q (q (w 0x11a438c87690aea 0x27e434085d70bba 0x8e41f982bb0ae2 0x3f3211cc22111ce) (w 0x244c25e8a1d0442 0x239c1f982bb0472 0x178c4fb42398442 0x274c33544698bca)) (q (w 0x24f41a6863d077e 0x18ac2788e07117a 0x358c1c2839111a6 0x88447382bb04be) (w 0xfcc10f82391252 0x1a844be88ee8443 0xe440978ecb0473 0xfce545866a84bf))) (q (q (w 0x321a278c33b076d 0xfcc3e2860d0f0e 0x5ba1f9c4150cd6 0xfc45f645d780fa) (w 0x214e0f182f68bbb 0x2b3a45ec3911aa1 0x30cc4a848d395be 0x23be02c842891cf)) (q (w 0x23de2c981e31e95 0x16c2489c0eb1bd9 0x327c374491f83b6 0x24c626985889253) (w 0x15d42bc852f1945 0x48c0968694927b 0x19041a28652943b 0x27da56fc9f71517)))))))))) (q (q (q (q (q (q (w 0x17fa5d8c52f096a 0x1bb25f6c60304da 0x24e2619c3950716 0x2f6c33642218442) (w 0x322e08a8b529273 0x19ac688c6070b71 0x4dc4be88c69b1b 0x3ece09c868c9e97)) (q (w 0x3de34386b101ed 0x2042358c2930b71 0x4e434a4fbb835e 0x1a5420e85049f83) (w 0x17b43294505943a 0x3f3603882308bdb 0x326e1b886791935 0x21327eac6410ca5))) (q (q (w 0xd2c17f4fe1836e 0x9443884fe783c6 0xd442f6425186ba 0x17b6042875e86bb) (w 0x426084836f191d 0xf72388c3411fa9 0x422647c3710cf2 0x30ac6c64109835e)) (q (w 0x18ec69e83209857 0x7541324d3d8c2a 0xc8419183a5074e 0x846984fe98442) (w 0x8401382309a63 0x3fb624a85fe9fd7 0xbfa155c2ab0dd1 0x33ca7f7c1dd0692)))) (q (q (q (w 0x7743664cf38c8a 0x19ba366c1e305ae 0x1ba27f8c6450652 0xaaa7f9c2b5055a) (w 0x1e411642ab8566 0x1a3437482ab051a 0xe4c37442ab8192 0xaac11542b38712)) (q (w 0x1942155c0c9153e 0xe43ef43938c16 0x75418f40398b62 0xd5417f47df83ae) (w 0x82c2de4ff583ba 0x3fe60a0875e9fef 0x7f2665c1331995 0x8841324ffb8be6))) (q (q (w 0x2d611080b484cb 0xd9a3d3c2210f4d 0x88455043678442 0x2c161108b049543) (w 0x2f621b1c22106c5 0x88462b4bd98442 0xda6110836898af 0x425ccc2211731)) (q (w 0x8845fa40118442 0x28561108a1497eb 0x5a64ec2211939 0x88400d40178442) (w 0x360e1108d828037 0x350a6bfc2211afd 0x88443a4d438442 0x28861108a2090eb))))) (q (q (q (q (w 0x27727a0c2211e81 0x8846b249dd8442 0xdae110836a9acb 0x1fd2110c2211e59) (w 0x6f44164f2d934e 0x443ce4ffd835e 0x400615d86049fff 0x1d7a801c38d0dd9)) (q (w 0x3f8440b50058036 0x6c00b8ffe9fc3 0x4400d87489fff 0x3dcc3248f62a00f) (w 0xb0c13a89dd142a 0x2772647c371191e 0x3d8e1ee83d7074a 0xd9462b89dd1909))) (q (q (w 0xd3432b4c859ec6 0x402e30582f6a013 0x401600880172009 0x403619e83490dd9) (w 0x1952807c3531039 0x74c184500ba016 0x164c2cf501183ae 0x28ce5198816a027)) (q (w 0x405640b81ad0fa1 0x168280bc09502e1 0x2e5419145a18bc2 0x4a47424b9583aa) (w 0x406e0db8842a033 0x40760de81b11045 0x235a80fc1f315d9 0x6ec3e74ff99ff2)))) (q (q (q (w 0x5c80347cf8362 0x40861d28264a00f 0x223a647c679191d 0x2832811c1d31a3e) (w 0x9225f8c37117e2 0x7cc7b985c313ba 0x40861d390209ee7 0x8fa647cd9b191d)) (q (w 0x2774812c2170106 0x40a613882f6a04f 0x3d8c5ec82c306c5 0x40ae0d8816a9ec7) (w 0x180a816c6b30085 0x382c3af4b07960e 0x2682817c141027a 0x3fa462149b19362))) (q (q (w 0x3d8a818c2e11622 0x219a819c1b70cf6 0x1f246c650359b4e 0x40de3ac875b0f12) (w 0x39f281cc99317c5 0x4bc0ae4e5f9cbe 0x40ee06687ee9cfb 0x39b624d84111cd9)) (q (w 0x3b3c6008b1504c9 0x914124829b06d2 0x30060d983d2962b 0x1d7a581cb0316cd) (w 0x161a767c08f0106 0x1c8c3d0503d8ade 0x7cc51a8b148f43 0x40fe15f8c26962b)))))) (q (q (q (q (q (w 0x17da820c2690c01 0xa162d68285090e 0x1704311830d0b5e 0x76c775504383e6) (w 0x1ddc7394eeb854e 0xb747028d22a08b 0x7b41324e058c8a 0x411e183830d05c6)) (q (w 0x106c512436786ce 0x18543195049896a 0x3c6a745c6771d16 0x3f642d785ad07fa) (w 0x7cc2e28a090c2e 0x413610785b8a097 0x26d22e6c5e70b99 0x1e841de504f8cea))) (q (q (w 0x2d7c7d5879ca0a3 0x130c3f750538362 0x415e15783bca0ab 0x37ca7b1c1b71ec5) (w 0x12742154df39842 0x397282cc44f08a6 0x287422b505b8836 0x7d420185b2a0bb)) (q (w 0x7d4201902d0b86 0x40b630b85ae83eb 0x26fe2bd89bf077d 0x307282fcb0b02b9) (w 0x76c7394be197c2 0x418e5dd83eaa0c3 0x91414dc29b0439 0xa9c30150658492)))) (q (q (q (w 0x170431b5067895e 0x250c3038a06a0d3 0x15ea503c3f3082a 0x1f24615506b8986) (w 0x41b63ac875b0f12 0x18ca837c68d0565 0x75412050718b82 0x76c17e507383a6)) (q (w 0x41de4da890ea0eb 0x106c7c650799ece 0x130c301507b883a 0x41fe15f83bca0fb) (w 0xb2e16582c504c9 0x400a715c2bf1c55 0xafc60d5003870e 0xca41378250a103))) (q (q (w 0xafc5838ae484df 0x1e542ff4b078986 0x421635b815ca107 0xe2c1ca82b71f09) (w 0x4226094815ca10f 0x338234ec69d0bfd 0x1b3261fc137187e 0x2af428146cd83c2)) (q (w 0x422e14e8a14957b 0x30aa846c75b0a01 0x28e44c38503023a 0x16fc467508f92c2) (w 0x183c2db50919192 0x42565ea85f4a127 0x326284bc79b1f11 0x201284cc67706e2))))) (q (w 0x1cac3d748059fea 0x16fc31847af85fe 0xb5461b8b20a137 0x427e585815ea13b) (w 0x2af2850c27d03f9 0x16ba104c1390412 0x7fdc5ab1ff6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,28317776298909169624835092882556359134184931999748),(2,118210990080133),(3,8560320698774741164228),(4,19949194611137382822494212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(22,124521868339641412000743429),(23,515044718053547161499015979150),(27,66800826099900788803485832),(28,71335072983970160288530573),(36,196819158228999),(37,1459210814321369092),(60,178283313818643190094904737796),(61,178283314408939000453610389508),(83,8412530502476195242009),(84,108313439240333),(90,4422080338314117699579800034803847),(94,28253634598),(95,2398355985746165415956),(100,548888),(108,7342691439533838475398),(114,968373436022988947),(123,19948309149407446254534660),(124,196819359768623),(128,103366241001619),(132,68916889154720540321357977),(137,55313964661118766353457176),(157,163424406791147737239764647940),(167,117659959230615),(168,1121500773102297223),(204,85838345315539249942134796),(205,102265387180181),(208,68726255239216),(228,19932135462),(229,9445872500153832145056),(230,139103322169492),(231,139103322169365),(232,1026930679424852100),(245,51177306242105847302383458256748167174),(250,76170776149823840748372101),(254,810742502202318980),(255,1026915284316102788),(256,1026919682631049348),(260,3210102794234831904775),(265,10846928735012546469894),(269,95668787273862),(270,100067236438150),(272,1013429776952729733),(274,195721459179588),(276,1153045214430617760),(281,1008912431551160473),(284,1724926490199908374),(294,1031423832416788613),(295,391853302507364377),(296,307041168638452088749129302044),(300,562986241667555381),(303,562997786539647001),(305,136904567349449),(306,102266259734690),(311,307041168638461097597651427356),(313,1603336999258267693),(314,1153060604975915181),(322,76170886956420411942215844),(331,1396146124410445839),(332,15680011712221449338894),(333,100067437764742),(341,402911936165812396683125696196599705812996),(345,14610298723676822274079),(357,837766848812695697),(358,34564005145020738812721936535580115076),(367,1396163716931960851),(373,837769598330101906),(398,104465886920854),(402,2892057),(406,126035017979635242799349786),(409,9298289542015040790696),(430,14020088513049668362285),(431,307041168527758110209454997532),(433,869298643609600157),(435,6678505073937625620628),(436,1139514621721690274),(437,76473265944715673285705885),(441,1950072384023330824),(444,1445724207111176252),(447,1603336997244936233),(457,1711436585126035507),(468,12886466742),(470,4612140929822199373853),(477,125908511432852),(488,1121518367436030152),(495,136904567234743),(498,1031423831812808851),(499,2932803),(500,887298196832829572),(501,896305396087570564),(502,950348591616016516),(503,124804368744580),(505,8187994185),(507,1459208065542299652),(508,1459221259950268420),(518,1026932878649892996),(527,12027664488512367419398),(531,999917328669024391),(532,113263121064070),(533,117661570228358),(537,905316444572688534),(555,15053020595190753755202),(557,923326993851793540),(559,34088551858198),(560,932334193106534532),(562,197370726621249),(563,986377388634980484),(564,269902968825080357342314709038),(565,119860593524899),(582,905323041642455173),(587,175926223011871),(589,227054990254153),(632,1441255788969967664),(642,1012738318503120915942388940804),(648,122060220711062),(651,1013428127551529110),(655,15495814511654205014042),(670,262472305979671133941301526556),(676,9445746396066401747101),(683,77680605177702377904586888),(692,15034212566),(694,125357748822163),(714,1868003),(720,1603350193599184932),(742,309517956961044677848063229998),(743,8389320777),(747,720660063086321799),(748,1958062),(749,15385134050510213890067),(750,9932873797),(757,1031445275041407124),(758,76169742915970285777748092),(759,13429788191944442740780),(762,130307430383788),(763,138554371571884),(764,1958094),(765,1121500773102297238),(777,1544801748974714930),(785,124806717800596),(805,138555311210682),(835,1751936540138848260),(836,562980192541466649),(837,1769950938648330244),(838,1787965337157812228),(839,1153027620096827559),(840,1769972931565568044),(841,1823994134176776196),(842,1842008532686258180),(843,7748447747163028619411),(844,14352044320389790793794),(845,15385147558008749203476),(846,7248552016),(847,391853303446970390),(848,188570405363734),(849,176478864670768),(850,1860016886029533206),(851,13209264911147591983142),(852,9998612718994336612418),(853,3350799),(854,3481873),(855,3547409),(856,196819158556719),(857,16913375373),(858,2629943),(861,3449113),(863,3514649),(864,3547417),(865,136904097587350),(866,3350811),(867,3547421),(868,2515281262251981717995589676318748),(869,3547423),(870,51509734935509093791522631834990166022),(871,6198813155830516449320),(872,761196308224721041),(874,3252519),(876,3350823),(879,563017030140821581),(880,3481897),(882,3547433),(883,14499618272979467206722),(884,1783483730447679532),(885,14794766178158820032578),(886,1819512527466643500),(887,1842030525603495980),(888,14942340130748496445506),(890,3350833),(892,1265544484197122068),(893,3121461),(896,14056905428455328612372),(897,1400645875143065608),(899,3449143),(902,562997785868419103),(903,1878068121400131634),(904,1711436585125814331),(907,140754200338633),(913,3547457),(914,3252549),(916,3252551),(917,1153060607592603709),(918,3318085),(921,3318087),(922,3318109),(923,68916188124400893555818644),(924,1491011),(925,391853302977077265),(926,3481929),(927,3514697),(929,9445602264932789985425),(930,80273342496875),(931,14610298737421724516418),(932,756685010740740136),(933,1026900988382969956),(934,900800198816596040),(935,864771401797632064),(937,194069641347094),(939,3449175),(941,3514711),(943,1134987379439861884),(944,1067476821644779680),(945,12876304794493026664514),(946,963850593599782998),(947,819735405523927094),(952,3514721),(953,684627416702812184),(956,3416421),(957,3449189),(958,3481957),(961,2941225),(963,3449191),(964,3481959),(967,307042076661112988414421516332),(969,1008886589873487968),(972,77380329122715877623849120),(973,3481969),(974,810728206269186100),(976,3023169),(977,1860053722890649650),(978,657604719426961424),(979,76171514145718916993065096),(980,7933045808234115694745),(981,118209782243481),(982,1540278906014588953),(983,59156893428488453847937601113900220436),(985,25569361968),(986,13134568224770857803817),(991,3137893),(992,15385039458423552778281),(999,1013398437112283152),(1001,1720563079983013967),(1002,1134992872366907445),(1007,135252682399907),(1008,51177427936563469212387987540404125700),(1014,202315508604967),(1019,118210789040263),(1025,968374537145360519),(1026,51177427936563469212387985891740778502),(1032,87971467567254),(1036,110513066672275),(1043,126041880375618785197236244),(1049,1540278905477718038),(1052,15906668685),(1059,80273342496798),(1065,11363649245956354228265),(1068,1121514518138241171),(1070,139104932921569),(1072,23624032353),(1073,136354073264332),(1074,8117382633035467374724),(1076,4612235513113841639501),(1077,563005483121025065),(1079,7268841412844082880644),(1080,9482513769128321556613),(1082,9335065917328345809041),(1084,75264044851100023598153878),(1086,1117003217700716560),(1088,9076766473646994022553),(1089,1044945627622998087),(1091,163284255170601),(1092,9150490364358582894632),(1094,9334921796642577686697),(1100,1116993323170717828),(1106,436899745752383536),(1112,563005482785480745),(1118,292764215570407432),(1122,1031424932129874068),(1123,11437373174605322534943),(1129,3579082721599223398408),(1133,1950141655940522034),(1139,562985691710455856),(1143,113263121064079),(1145,562997785868541983),(1147,1603350193599062057),(1149,9445872513899271258316),(1150,886458768956118884226209038377),(1151,1153060608130424980),(1152,76472859994752709356159124),(1154,136349240836228),(1156,99516809379987),(1161,3456759796463128546018536984818365511252484100),(1167,1062975421309026341),(1172,2150098843603716468584700197396484),(1176,8302034753246343725201),(1180,210030746452030),(1182,15054128499942419603522),(1184,1441187618913443871),(1185,188022327492681),(1186,188022327492687),(1187,76473782579684604398510133),(1188,18858385500),(1189,1107989974220185750),(1190,6577176614),(1191,846776247090651269),(1192,25636610110),(1193,210015109963807),(1194,227054990204990),(1195,3023205),(1196,227054990180374),(1197,154487222747158),(1198,391851652166107144),(1199,47833118335001),(1200,3383639),(1201,109957673050179),(1202,391853304319229960),(1203,3383607),(1204,2287643984011888607240),(1205,2287643992258225815572),(1206,3416445),(1207,3121505),(1208,1878069772278267964),(1209,563017030879158364),(1210,563017030409396301),(1211,3210102802481504526356),(1212,154487222845462),(1213,194067963502614),(1214,188022327238678),(1215,140754468380829),(1216,1153060608667254932),(1217,1396149973036736534),(1218,11437373172956055117855),(1219,3383679),(1220,3137917),(1221,563003283896442909),(1222,115462211010693),(1223,115462211281029),(1224,195729983045699),(1225,3121521),(1226,563017030879117392),(1227,11363464594523139842073),(1228,11363487112521276694553),(1229,11363568183911840456729),(1230,1540278906014392345),(1231,1157562001754161216),(1232,24025800774),(1233,120960373399705),(1234,3121473),(1235,869283249036984350),(1236,436899747228958790),(1237,3137889),(1238,6510215230),(1239,64987179143083960426365063),(1240,23019167814),(1241,26296534923593984560586772),(1242,140754200109225),(1243,1153021564997255208),(1244,1049444273005002792),(1245,1049422282772512792),(1246,8707894651363880632489),(1247,3579082725450198777904),(1248,21542740048),(1249,2629941),(1250,235851754471504),(1251,210562987032656),(1252,14942159953224739758086),(1253,3129427),(1254,210029672849478),(1255,123709152665801),(1256,210014908719159),(1257,3137857),(1258,869283249036443676),(1259,563017030409093158),(1260,84122639171612),(1261,135802303979668),(1262,869296994543542434),(1263,112713432014996),(1264,3129395),(1265,756688860037414952),(1266,3137905),(1267,24763744294),(1268,16712007863),(1269,136902688039081),(1270,900803498021822473),(1271,20871856190),(1272,1134991228737126452),(1273,9482639885309171630216),(1274,27649646672),(1275,262470492037476332793191841836),(1276,17181909207),(1277,140750910832712),(1278,9076622340864785694855),(1279,17181909175),(1280,454892702644117542),(1281,12617949331),(1282,896315842521899142),(1283,5839142985),(1284,136905708085417),(1285,7933005284632488460420),(1286,9445872513898734166197),(1287,14765711508),(1288,109963310866579),(1289,262470492037476336092465086468),(1290,77380587498732848208527522),(1291,139102315061396),(1292,103366375415956),(1293,53330676531217),(1294,15089828501747556081668),(1295,19647332235249081641205782),(1296,7121303503347090104497),(1297,3416373),(1298,436896997980028950),(1299,120959433678995),(1300,68723839205407),(1301,169878909059120),(1302,6641553030194527731764),(1303,7895931627206777421888),(1304,725165861937872960),(1305,725163659088871452),(1306,127554691555464),(1307,11363649242107861958661),(1308,3383655),(1309,2941285),(1310,25636331582),(1311,116010759012502),(1312,8389263408),(1313,5369217072),(1314,1157548812446998676),(1315,756688860038086696),(1316,21542944830),(1317,1720563079982858262),(1318,968358042658701342),(1319,689133764974657566),(1320,968374537145335958),(1321,968374536138596406),(1322,26296534932603932728795161),(1323,1391642524783001622),(1324,18135916674785816262918164),(1325,37783433305389451108917273),(1326,3121509),(1327,1391681012522254396),(1328,37783433282875301464145940),(1329,3726535069854014447636),(1330,1711436584387518493),(1331,9076816019291618558130),(1332,905311496300576913),(1333,135254830145686),(1334,563017030878871612),(1335,77682819070750989487849650),(1336,1396151622304153638),(1337,226503757905980),(1338,292766964819312678),(1339,563000535318757431),(1340,2531625),(1341,761196308493181061),(1342,99517749076101),(1343,13577366643733887983633),(1344,1044961022799585444),(1345,1333088032106160135),(1346,684582881716527128),(1347,14094467165),(1348,3137879),(1349,1711436585125765173),(1350,175926222913567),(1351,3449161),(1352,436893149219553288),(1353,3579082725450735730696),(1354,436893149219569672),(1355,3137847),(1356,549469394464718879),(1357,684594975807307799),(1358,1153060606586691772),(1359,262463237744544753136515039236),(1360,9298203974172413624516),(1361,9298226493818341236872),(1362,563017030140919868),(1363,3449129),(1364,1661854653530554376),(1365,4612235510914415722556),(1366,1387141674270367780),(1367,114861087508179586625536036),(1368,100617461989524),(1369,9335097462319832735940),(1370,175926222970928),(1371,1396149973036736550),(1372,67076719607870),(1373,4612122918174146879519),(1374,3210102794234831880214),(1375,1396151622304178214),(1376,9335160511064878760114),(1377,208915598639164),(1378,562980193346830367),(1379,209463475404880),(1380,1026920778988101686),(1381,2398355985748044693540),(1382,2398355985748044693524),(1383,193520556802121),(1384,170979897163798),(1385,4612235516959917588540),(1386,4612235516959917514800),(1387,120958897004692),(1388,391851652568784904),(1389,3121433),(1390,2695465),(1391,517249969098023311461261407400700556984364),(1392,900818887359651892),(1393,1261090913690918937),(1394,23623114769),(1395,1026930674592751688),(1396,12101392913613734617113),(1397,14020088513049064480837),(1398,103366375415972),(1399,3547447),(1400,1950092727203282982),(1401,3578997151558109700116),(1402,12101501001654193168409),(1403,3547445),(1404,1031427681043259565),(1405,139103322128580),(1406,1477234008990990404),(1407,13209264902900382294054),(1408,1711436585126035539),(1409,114861087508179586625798212),(1410,869298644079460514),(1411,6510092305),(1412,486442092244369425),(1413,2531609),(1414,391853303446970393),(1415,103366375415941),(1416,99517749108884),(1417,180871340670984),(1418,9335097462316812542088),(1419,14094708623936871391254),(1420,109960827248721),(1421,139104932602039),(1422,756683907134595081),(1423,11437260579116140453913),(1424,25636094003),(1425,163279154626568),(1426,26297162157928486757777430),(1427,2398346971949840908296),(1428,2398346971949840908308),(1429,2398355979149095649300),(1430,563017030140698653),(1431,819702964561322007),(1432,1261048029516038149),(1433,1396146124611698710),(1434,14094073949),(1435,14093623317),(1436,100059920719926),(1437,1878034033519509524),(1438,27649646684),(1439,1044961022799282309),(1440,563000534983172127),(1441,1540278906014556182),(1442,226507784724509),(1443,1261037034399662085),(1444,62870636653085369849487502),(1445,1711436584052031539),(1446,15790975927630359339028),(1447,900767759061950487),(1448,1107989974219931699),(1449,125908846542981),(1450,1126035161940942995),(1451,968327251097886745),(1452,176478126571600),(1453,62870046267194771252543621),(1454,554659404659050867546205044872),(1455,905311496569036933),(1456,139098758217875),(1457,11437274089915827929119),(1458,68725986730013),(1459,1711436586065633372),(1460,1711489362825265260),(1461,562980193548156959),(1462,1711436586065240109),(1463,905316444572688532),(1464,1441187618913329169),(1465,7084252354570109820981),(1466,76169411045732989051043988),(1467,8389492784),(1468,67077457436713),(1469,2398355982998929981462),(1470,1044961022799618212),(1471,14765162565),(1472,44734867466663405753434129),(1473,1008859098927800343),(1474,14430011540),(1475,1441220604597764125),(1476,3137895),(1477,210014908719135),(1478,1603340847750209572),(1479,1153058406689931318),(1480,163279154610184),(1481,10920801280799883444249),(1482,9076761955202617335960),(1483,24025653318),(1484,77378373754332164943773841),(1485,9445872513349582291125),(1486,1477220814649696264),(1487,2150128559605231334346751075393563),(1488,136905708282049),(1489,12886466733),(1490,117657945956485),(1491,136904298913985),(1492,118210789040275),(1493,135254360244374),(1494,1117010917370028164),(1495,1153058405952585881),(1496,20771337609745775726571586984662646828),(1497,136904298733751),(1498,136905708314825),(1499,1860034478551121942),(1500,136904768757953),(1501,1107994922022486151),(1502,196818151981094),(1503,59380205142064),(1504,68726255124518),(1505,824258248953725061),(1506,7785350250207089180806),(1507,2941050),(1508,68724174807081),(1509,27649507376),(1510,91819959591047),(1511,68726255222822),(1512,9187343340453273714836),(1513,15643230826159879274527),(1514,9445872500153832251552),(1515,23958749232),(1516,77378373722804218773110941),(1517,24025980998),(1518,99517749035161),(1519,1153060607928959136),(1520,67076987797542),(1521,1711436586065633340),(1522,11437229051169969717255),(1523,87971199107205),(1524,115458654150789),(1525,135800424702085),(1526,24696717357),(1527,103366241173657),(1528,9445872497404247711892),(1529,1139548159779283132),(1530,77378373745326065200660625),(1531,1153060608667295932),(1532,107602515458931721138618404),(1533,76473745438468247414636692),(1534,115461875736729),(1535,563009333223882800),(1536,7121298999746992775313),(1537,118210654806169),(1538,1540278906215669779),(1539,1013430327111630998),(1540,1153027618216861757),(1541,196818420441126),(1542,105565935607982),(1543,563000535318757407),(1544,9298023808193663434908),(1545,1031423832416747653),(1546,1153045214564450385),(1547,1107986125795221654),(1548,2629694),(1549,35738289143856),(1550,24025800742),(1551,30528992813381748808515604),(1552,117659959222405),(1553,35738289143849),(1554,8412706204991989809284),(1555,35738154827807),(1556,100616455241791),(1557,210030747377814),(1558,135804451463325),(1559,9482639886408683274376),(1560,1715907196317302832),(1561,1819512527936544812),(1562,1441187618913386527),(1563,1107986125593821247),(1564,810733703222796349),(1565,1612344197774909478),(1566,1139540462862303355),(1567,47834259185695),(1568,4501397412237050896406),(1569,9076662876011016405140),(1570,9445872497403912102053),(1571,1049450876786745509),(1572,1134986279256465449),(1573,100617462030469),(1574,900799095143538729),(1575,2940990),(1576,47833655263270),(1577,12148039833),(1578,139103322128532),(1579,1139516821281816738),(1580,864770297587703849),(1581,562985691576139807),(1582,77380587633865579531305157),(1583,210015110045727),(1584,936859236566106183),(1585,9297978754048064987190),(1586,9298059818841827450941),(1587,22951944259),(1588,963869838073323654),(1589,125355601207437),(1590,140754200363223),(1591,140754200363191),(1592,16712007895),(1593,950367834143244420),(1594,27716411423),(1595,77380587633867778487451858),(1596,6752319063033396625460),(1597,1391671665264181284),(1598,1391679912071176228),(1599,1108003719926571031),(1600,1153060608666992797),(1601,136343133036567),(1602,77380587377132908953485472),(1603,196819158753353),(1604,193528878342224),(1605,125908846616709),(1606,103366241173637),(1607,76472859994756558921998496),(1608,15385147566807594008612),(1609,1477234008990973960),(1610,3579082725450735714312),(1611,130307430383781),(1612,9445872512250003554485),(1613,76472970819353782246613160),(1614,869296994543485073),(1615,14647012062339038109700),(1616,196819359817769),(1617,15053020599039849799746),(1618,15054128489496455102530),(1619,3129435),(1620,76472970796826987681177772),(1621,202316918161485),(1622,1130538760830238870),(1623,13209309964186497302575),(1624,1396146124611641369),(1625,1261023840260128773),(1626,1720545485649076249),(1627,175926223011881),(1628,24696938544),(1629,196819360079945),(1630,3023129),(1631,1117003218305556617),(1632,28991823952),(1633,4501284790907399471112),(1634,24698003536),(1635,68725987049534),(1636,130307430523052),(1637,1396163717401862163),(1638,1396149973036507155),(1639,1153060607593251003),(1640,193520556793885),(1641,123323420585954959595946013),(1642,887303695062114436),(1643,105557411749943),(1644,120960373399709),(1645,139102315258013),(1646,1724912744223948822),(1647,2547774),(1648,25636036639),(1649,7674777890300112208007),(1650,16643514423),(1651,227055929581609),(1652,6510215216),(1653,1026940575633997924),(1654,139102315454665),(1655,16643530815),(1656,120960373399685),(1657,25636069407),(1658,84627611602420354080899078),(1659,981897982156210240),(1660,208924121587772),(1661,208915598712892),(1662,76171477229694629965070496),(1663,208915598762076),(1664,120960708944029),(1665,1585326998728441905),(1666,1540278906819649555),(1667,208915598712924),(1668,210014908588079),(1669,66498852615649448935235592),(1670,2804229396311583113222),(1671,195720251220004),(1672,24025980966),(1673,1134975279509479447),(1674,11437229051170506792998),(1675,1139516820879220884),(1676,195720318328900),(1677,210029672849430),(1678,980480551227314684194674253890),(1679,1139516820879220900),(1680,3129451),(1681,25636094011),(1682,25636118587),(1683,196819359555591),(1684,120960709066900),(1685,120960708026389),(1686,114861087508179586625601596),(1687,108312969494662),(1688,1333088032240345093),(1689,13023964325372771401764),(1690,968378385771700374),(1691,1265537886321950728),(1692,1771072098453726330888),(1693,3129443),(1694,1720513058647195798),(1695,11437229051169768464409),(1696,9298167939327006572692),(1697,65894390187793823386845316),(1698,12064648055249806393410),(1699,1044945627757215825),(1700,436899743067717640),(1701,14905446628855839596585),(1702,981902380337037398),(1703,27716960318),(1704,2398355982998930006024),(1705,9150584977888808198276),(1706,968389382095954055),(1707,210560839303228),(1708,67074571878460),(1709,549474892828336157),(1710,7748142939086975578280643652861996),(1711,4612140935322240884772),(1712,3383358),(1713,4362584112),(1714,1013429776953188487),(1715,55529498402857),(1716,227053513662486),(1717,238045945315336),(1718,16846127300),(1719,106115154485405),(1720,1139547059999424718),(1721,1333095729023189000),(1722,1540278906820042774),(1723,170982447177759),(1724,1026936177184374916),(1725,815239503753126021),(1726,136343804436535),(1727,8412697195593711812805),(1728,74357129229057802105979026),(1729,8412697197792869286036),(1730,2941239),(1731,2891838),(1732,14429167637),(1733,1441220604597878837),(1734,25638518822),(1735,1400633229484130312),(1736,1771072099553237975048),(1737,1135044011805638848),(1738,23624130657),(1739,1603411766250586180),(1740,193522435891229),(1741,12617949347),(1742,18858385488),(1743,436893145997934600),(1744,99515802632220),(1745,99515801780252),(1746,869294244891959444),(1747,106115020120092),(1748,74357203029547646484857030),(1749,2398346975800010866710),(1750,202866405638224),(1751,118210990350469),(1752,1711436585126035547),(1753,209461327659056),(1754,8560226109437932347527),(1755,3129469),(1756,1044949476249747589),(1757,391848905400516633),(1758,4362469407),(1759,4362412063),(1760,100059920646185),(1761,2398355982998930006038),(1762,68723839320112),(1763,115461875736723),(1764,138555311235258),(1765,4612235516962333753385),(1766,8389435433),(1767,1135007168433930281),(1768,1135032462637187113),(1769,2891898),(1770,8188076124),(1771,55529699729449),(1772,117653516066857),(1773,1067478469435760772),(1774,963817602948472855),(1775,12027664488512367419431),(1776,139104933036225),(1777,9187586551876387045462),(1778,1121523865329508509),(1779,10551830374376292950030),(1780,1396151622304153647),(1781,1396146124410241031),(1782,421967748591690496340042742049644080152580),(1783,196819158704207),(1784,1612482187222589519),(1785,963878634367688837),(1786,9076653868811560542377),(1787,14020088513050138124341),(1788,138555311210687),(1789,563017030879158301),(1790,100616454529047),(1791,87971198992517),(1792,9445746397715132653728),(1793,68726725247056),(1794,441397847620280375),(1795,139104933036257),(1796,1724947384947744828),(1797,139104932864183),(1798,139103322013844),(1799,633901773896644844117984641221),(1800,103366241026201),(1801,815239503753060485),(1802,968374535937269908),(1803,113263121064073),(1804,436896997980053512),(1805,53332488618046),(1806,9076622340863711936647),(1807,188024743452694),(1808,436899747228958742),(1809,563003285909954620),(1810,68916520255867863820468377),(1811,968374535467376775),(1812,7342560826347343609896),(1813,1657384043010334737),(1814,63778253305456582278062212),(1815,486442092244508689),(1816,122608969900166),(1817,9076766473647127969926),(1818,1013416029299310728),(1819,196819158687817),(1820,25636118559),(1821,53332488618032),(1822,968361891083649159),(1823,1049447026616762533),(1824,4612172462718655627300),(1825,87971199090823),(1826,9482495752528909729927),(1827,122060220457095),(1828,553996086655246358),(1829,4612122918174616682518),(1830,4612172460519632535612),(1831,122060220211335),(1832,8412530547011919970436),(1833,815243901531111464),(1834,1153058405079498792),(1835,9076653868811560534184),(1836,24697512044),(1837,139104932782273),(1838,53881908805654),(1839,29621892683360896284934169),(1840,25703579728),(1841,8188166224),(1842,14765670469),(1843,14765711556),(1844,9297861653862831333392),(1845,125908847050953),(1846,391857153348542472),(1847,86441627476100410050322454),(1848,1116978477884252253),(1849,195720318328868),(1850,436899747497435158),(1851,563003285842878486),(1852,563003284903239740),(1853,1720563079982800927),(1854,1261055728110739476),(1855,14765670533),(1856,562980192071663638),(1857,887312492832915590),(1858,1261037034668236822),(1859,188570606690326),(1860,562986791423369269),(1861,9335174025162362724533),(1862,136903627710633),(1863,120959769223301),(1864,8302025743298712903840),(1865,936859236700397701),(1866,123160269275341),(1867,70126147096801536703266948),(1868,9445872506202152771741),(1869,905316444102901908),(1870,9445872513898734166173),(1871,59152795997940253360276976861945643044),(1872,125908175888532),(1873,1139548160517439645),(1874,1950091627557437460),(1875,1932078327082991638),(1876,9445746397715132317841),(1877,2924853),(1878,16577495188),(1879,1108003719927685270),(1880,1013416029299327124),(1881,1396163716931960863),(1882,3579082717203190243353),(1883,139102650605716),(1884,14094540948),(1885,887297097791078533),(1886,436899746758975519),(1887,8560050433308336906277),(1888,12618969110134265266198),(1889,2398355985748178911254),(1890,2941237),(1891,1441187619047546897),(1892,1153045214564450461),(1893,210015110045751),(1894,1024067),(1895,9297920205609078169724),(1896,123708817047700),(1897,135254830145734),(1898,1108007568553951367),(1899,130307430326444),(1900,1441187618577842207),(1901,136904097587335),(1902,2287643990609361059862),(1903,120960708747417),(1904,1108003719927357575),(1905,486444291670540356),(1906,262470492037476332793527459884),(1907,633901773859715322775500120212),(1908,169881324937257),(1909,1044928025571156005),(1910,1387141674270367764),(1911,8560081976655523029127),(1912,1062975421308764293),(1913,139102650998985),(1914,139102315061401),(1915,139102650605721),(1916,1153060607593439420),(1917,1112516666678911140),(1918,138003609215111),(1919,125908846977172),(1920,1031445274437263513),(1921,14765162643),(1922,1720563079982604313),(1923,125907571474579),(1924,9335178524913699397813),(1925,1153060608667254995),(1926,140754468610253),(1927,17181909203),(1928,1396151622304153622),(1929,1396151622304178198),(1930,11437373174605322559513),(1931,202315038990353),(1932,100617461989533),(1933,138554371571901),(1934,1044961021591625926),(1935,1108007568822427783),(1936,8228180212511533465736),(1937,64987400661665223802036359),(1938,2695489),(1939,202315508752425),(1940,1540278906819698713),(1941,196818420441139),(1942,869283245211238424),(1943,120960708944025),(1944,125908847091913),(1945,1108007568822427798),(1946,84122706968709),(1947,122060220588185),(1948,125907571515539),(1949,905311496300576903),(1950,905324141154082951),(1951,8389402716),(1952,77380587633858430155210914),(1953,1261030437329993745),(1954,135802840621203),(1955,170982245933111),(1956,9445872513898734256301),(1957,12618969110134936494111),(1958,1261055726500126728),(1959,8188076112),(1960,23623114829),(1961,53330676277265),(1962,8188076105),(1963,7932924198398115102855),(1964,6510272585),(1965,1139534415212748953),(1966,136904567087273),(1967,116010624778388),(1968,1135044010329170112),(1969,77379554359464781218594973),(1970,123160269398222),(1971,140754200338601),(1972,74357203052068943492169878),(1973,262463237744553761983627837444),(1974,1121523862712123545),(1975,905323042246492313),(1976,905329640121639065),(1977,69218419633349396719222920),(1978,1612342547567656967),(1979,14764515349),(1980,963880277930328145),(1981,8412679160296561352741),(1982,6494015113553259995281),(1983,9298059812248247607377),(1984,4362567711),(1985,6778503206),(1986,262460819745340580137078677510),(1987,53331213402160),(1988,202316649668656),(1989,1008926177124515936),(1990,262470492037476332790507159556),(1991,24025391142),(1992,122060220588179),(1993,11363649242107862130708),(1994,8154384229017440518280),(1995,1153060608667254963),(1996,9445746396615688069273),(1997,968389931113570457),(1998,1067465272343003277),(1999,2398346975799809400854),(2000,120959769190533),(2001,7674750867053080649861),(2002,990906280721301637),(2003,11437373172956055117849),(2004,67077457846345),(2005,87971199082632),(2006,1013416029299212421),(2007,25637150845),(2008,1396149973036736553),(2009,119989097627488584571437060),(2010,202318528946224),(2011,1932073379146440726),(2012,454893802491346985),(2013,106113409425558),(2014,1540278906819895315),(2015,118207768846472),(2016,123615875086332472095555588),(2017,968374535937269896),(2018,100617461989529),(2019,139103322169540),(2020,14765711493),(2021,139103322169477),(2022,10920688686960572833809),(2023,15089914069593136472110),(2024,1391648023146627120),(2025,623979815102177205570130706585),(2026,1711436585125773371),(2027,262463237560108839246212947972),(2028,135802303979684),(2029,10920801280799883427865),(2030,113263121064103),(2031,11806208970290171781141),(2032,869283245211238428),(2033,486444288784637993),(2034,563005482449936425),(2035,93091014645392451370721300),(2036,9076667379610442629270),(2037,1333091880732368901),(2038,202317387915335),(2039,11363487112520941248532),(2040,25636085819),(2041,1783483730447704105),(2042,11363433064927097757716),(2043,196817279442985),(2044,76167972019532010070442038),(2045,626467786025566774630070681732),(2046,869283249036984348),(2047,981897982156111924),(2048,1657384041869484073),(2049,14905446628856175190060),(2050,1135026966690889852),(2051,981897982156013608),(2052,14020088505352482988085),(2053,114859316620739711664037924),(2054,14905446628856040955950),(2055,6198808639032118452264),(2056,12148039828),(2057,195719848296484),(2058,725163654659670032),(2059,761196308224704657),(2060,10330568523584068886553),(2061,1013398437381013534),(2062,1013398437112578076),(2063,1031427681043259561),(2064,869299743725289634),(2065,869295345544487036),(2066,6494042136800291659911),(2067,477901076671890490673880834183),(2068,11363685274753373192237),(2069,1013396238090027156),(2070,1112516666678870180),(2071,75263934130086690006532220),(2072,1107986125795016852),(2073,75263934175139180162859165),(2074,99516741582876),(2075,2809894),(2076,1661896990164557884),(2077,74961075454363176883257360),(2078,77379554481081215631360206),(2079,35738154688529),(2080,202317387636773),(2081,9298280535363058737300),(2082,226506643906596),(2083,6936791018916199809172),(2084,53332153065494),(2085,9298280535364401012905),(2086,196819158491183),(2087,1139547610023534761),(2088,202864257908784),(2089,557133772842391774619338063924),(2090,136349106315345),(2091,175926223028271),(2092,8560253131035562279046),(2093,53881908879382),(2094,2150158273491163044391430960373764),(2095,169876224393236),(2096,195724143591525),(2097,74356280534697629862477956),(2098,8560108998253152895110),(2099,24697774257),(2100,136905708314793),(2101,193520556802065),(2102,23019839638),(2103,2150098845719631791801134055735300),(2104,1153058410315161769),(2105,127555161366691),(2106,11363937476332505939988),(2107,9445854487402173464648),(2108,1153058405146722376),(2109,262470492369517728869279481860),(2110,202316649463825),(2111,175926223028241),(2112,35738289143825),(2113,27649736784),(2114,226501073223700),(2115,262462935697602330610704375814),(2116,1261055726500126740),(2117,77380587498734498214191266),(2118,235851083300934),(2119,227061432770642),(2120,9187527987482803634230),(2121,24025546803),(2122,633901773416988961405568123040),(2123,233652731060272),(2124,9335174033409236803765),(2125,1153058410315161801),(2126,1720510309868027955),(2127,1391626030229389320),(2128,851279296895164548)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696161,get4 s2696161 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696161 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x428e51a89dd048d 0x1fe4439809b1469 0x28e44c38d8c946b 0x429e0948854a14b) (w 0x1d32446c88d2041 0x42a600d8011002e 0xbfa597c12f165d 0xff455950ab9616)) (q (w 0x153e2a7866487fb 0x2c82559cb2105f5 0x29d41dc8b2193a6 0x2f5c7394a758722) (w 0x17c42b0866097af 0x42b666f8fb08ac3 0x582652c6ef1949 0x1dc6cf50af80ca))) (q (q (w 0x42c624088fa9b3f 0x19821c0c32f0701 0x12f46cf50b1a162 0x34844f28cb89b3f) (w 0x255e4ab900093cb 0x126e259849b1795 0x2a325e5c2af2019 0x2b7464950019382)) (q (w 0xefa56ec0211fd6 0x77417b4feb9382 0x2c865908acca167 0x3e7266ac03b19a9) (w 0x18a4703448f891e 0x936170824c9f3b 0x288285ac4751a19 0x137479443c18782)))) (q (q (q (w 0x1e606480789443 0x2e5209dc0c90275 0x413c8254b9583ae 0xd9e80883669e53) (w 0x411a0fac09303e9 0x17442e650119b36 0x11a62e884688b9b 0x2bfa823c3e320f5)) (q (w 0x187c69e4aff841e 0x39b62598e6c9a7b 0x3a7a702c3991c09 0x157c56b4d0f9a1e) (w 0x18e256bc37d022e 0x186427a84871c1e 0x18d430a85530cc2 0xdc46474e9f8cea))) (q (q (w 0x412e0948e20991f 0x25343e5860f15e1 0x401a578c671129b 0x2a5c71c507b8996) (w 0x42445dc50b7930a 0xe4485b50b99186 0x16ee6c285baa16f 0x2aca6c2c6a50d6d)) (q (w 0x78417d4ab39446 0x1c6c4c38ab2a177 0x2c841dc4ab38e32 0x397c3078b249643) (w 0x4a46204e5f825e 0x2bbc3c486a69883 0x19b2353c75d0eb2 0x17d41b550bd9a22))))) (q (q (q (q (w 0xadc15786ee86d7 0x40461b49010a17f 0x333e1b48ccf04c9 0x2c82441c3f11105) (w 0x1de43d750c199de 0x21523d7c1e31446 0x42263d786b92112 0xef24bcc97902b9)) (q (w 0x417c17d4ab39566 0x3fba82fc2db0246 0xe54619900d1456 0x19482f8ab30d26) (w 0x30cc6b14a2b80d6 0x137c09189789567 0x7743498ab292f3 0xaec032806b1456))) (q (q (w 0xd245594a2b92f2 0x256e4ad815ca187 0x2c82861cbcb2185 0x288c41350c59866) (w 0x431e1cb883e904f 0x23ea864c6750c61 0x329c65250cb8c8e 0x288c4c387751fde)) (q (w 0xe5435c86b70d82 0x28ac6b181630716 0x138c4314a2b8576 0x152c2ad9006994b) (w 0x2d860818b60a19b 0x433e4558e0b116d 0x15e4868c32502b9 0x3a6286ac12921a7)))) (q (q (q (w 0xf427e4e998abe 0x43662058b3f21af 0x28561ec82c71429 0x2d4286dc6951945) (w 0x1f4c2bc4b51870a 0xee45e583bc8fa7 0x69286ecc331797 0xf72051c0a3022a)) (q (w 0x572845c3d72116 0x152c6b850df9292 0xa7614e82649ae3 0x18743238ced10c5) (w 0x2c861cb8b20a1c3 0x3e5a871c2b71865 0x3e5e30f862518ee 0x439619f834f0dd9))) (q (q (w 0x438e1dc90e3077d 0x147e26e86430a3d 0x439e1a183550dd9 0x167a874c47d0819) (w 0x92c80650eb804a 0xbe286ed0dd21c6 0x134c22950ed85b2 0x139474e811a89a7)) (q (w 0x154c73584fd0c3a 0x2412877c3ff0cf2 0x9a41df50f18206 0x2152879c34905fe) (w 0xe3c52a50f5a032 0x43de57b8f9294ab 0x20d280dd01b1045 0x6c1f450f981e2)))))) (q (q (q (q (q (w 0x102c202846b002e 0x6c1f684faa1f7 0x11ac00b80111afe 0x19c20b895c9aff) (w 0x43f60db908a882f 0x1dd287fc4db142d 0x42ba357c0c10d5e 0x4b420b50af825a)) (q (w 0x78c0ee8002882f 0x2bbc3e58a4a8007 0xddc33c90fc9497 0x3f7e7ef8230a1fb) (w 0xe447898e871495 0xaec1a78ab29497 0xe2c6a54ab3a1c6 0xa743c3bf0772))) (q (q (w 0xe187873905ae 0x3f7e39186e51fbd 0x1dc25e82bb1982 0x36766ce8160a203) (w 0x440e2a5855b1ffd 0x3da882c4dd0a05 0x137c7de40f78192 0x15e46688d1c9f7b)) (q (w 0xa456e4d1d9ea2 0xe741028ab695bb 0x442629b89f6a20f 0x442e25e82bb1fd5) (w 0x35fc5ad84ab0b11 0x101c01d840b0442 0xee27b84e309fa 0x2d6e15d82bf0fad)))) (q (q (q (w 0x35fe07f810f0f25 0x39ea886ceed11a9 0x2cc0624e7b8f96 0x44461a5882ca21f) (w 0x2bea5f2c13917c9 0x11ac1f6911387d2 0x5c88ac0110036 0x1f047bb82fea22f)) (q (w 0x3b407a86929eef 0x446e2068afaa233 0x29e61188a7905fd 0x214a88cd11921cd) (w 0xb5c4294fd19fa2 0x447e2ef8fe2a23b 0x389630c861b1c49 0x448617f82db1a19))) (q (q (w 0x152c891c4e309e9 0x82c6c2815ca24b 0x3282893c12f05ae 0x3bb2894c7090f12) (w 0x3462585c15d1616 0x39c87f512b87e2 0x1be637c815ca1ff 0xb5c097912d81e2)) (q (w 0x25844be82f8a25f 0x44c635c86b71446 0x4a4899c0f11d0a 0x57289bc813226b) (w 0x2641235131a262 0x3e9c7db870aa273 0x3c48934fa7826e 0x4dc56889849f6f))))) (q (q (q (q (w 0x18345fc4985873e 0x7b41824ad189b6 0x259c4b08f4a97f3 0x1fbc03989149e97) (w 0x94c12b83aea24f 0x44ee20a895c875f 0x44f6461834b1041 0x5c1f6811b09f5)) (q (w 0x43ec235801b0022 0x44a47d8513f8be2 0x3e9e1cf8fa6a283 0x214c8a1c6110a01) (w 0x1e043bb8af712c2 0x1adc4b0897ca28b 0x42ae8558162a28f 0x421274ec55f1d39))) (q (q (w 0x2c4c21b4bb7976e 0xb5c1a5912c9627 0xc5c30685baa10b 0x397c30885bb964a) (w 0x18d45cd9098964b 0xfc43da4e5f86e2 0x426675582fe8f6b 0x7960f283f50b3d)) (q (w 0xc121fac12f1615 0x44b60e981d706e2 0x446e2a98e7f2235 0x2c927b5c2dd1ed5) (w 0xfa427a4b25825e 0x443e03e910ea293 0x6f4114514b88ce 0x453e2638586a29b)))) (q (q (q (w 0x32928a8c0d70235 0x2fda652ce6b229e 0x187c1b88bf90bea 0x161a5fcc55311f6) (w 0x443c1f45153899a 0x315c66a80ff058e 0x3d2474e84f71cfe 0x191c27191250cca)) (q (w 0x163c78684d710c6 0x222c2a981bd229a 0x3d2689b883499ab 0x19ce33986090a11) (w 0x2bea887c61d2235 0x3f8c45951378c3a 0x3c3488751559136 0x43228abc5532162))) (q (q (w 0x3b9c62a51598c2a 0x31748924ee78aa6 0x168c89b4c5d8c8e 0x44de2a98bf70cca) (w 0x43ec89f8f0b15f5 0x11ac1f64f0b8aa6 0x18742b0801722b7 0x3c2c57d8b611916)) (q (w 0x45622b0c55321f6 0x3c2e2a98665226e 0x8fc89bc77920c1 0x457629b857aa2b3) (w 0xaa41de515f896e 0x4dc35088328553 0x406442643bd873e 0xaa61ca82a88d43))))))) (q (q (q (q (q (q (w 0x20ce0658283005d 0x3d445598cd10de1 0x408416387429567 0x19ac304908e8e87) (w 0xfcc3048a06a033 0x281e6b6866487e7 0x217a6b6c20b2149 0x80c8524d9b9b36)) (q (w 0x45861de884ca11f 0xefc1dc82b72005 0x457625d915ca2c7 0x1f023b1c7630a81) (w 0x1f060f188532242 0x3f02890c06b1439 0x32ca7decc671f7a 0x1ac5a34cb380d6))) (q (q (w 0x459620d89a09f83 0x1f4e4c389610fa5 0x459e1a782b1077d 0x1c9a8b4c10b09f9) (w 0x399421a46878d0e 0x45ae4a1841509b6 0x45b626784c9200d 0x16c2873d0e705f1)) (q (w 0x42c40b516f8c42 0x334e6698578a2e3 0x415a1d0c3a10ce1 0x415e8b190e5071a) (w 0x45ce27e886f02d9 0xffc04d85c308a5 0x7547be87a4a2eb 0x64007801503a6)))) (q (q (q (w 0x3ece0998fb29efb 0x458a8bbc5d10bfd 0x941fc5163a1ca 0xff2218c4370862) (w 0x4bc74251798c42 0x3cc07586949d0b 0x170c1ff844ca2f7 0xbbe1778e72a2fb)) (q (w 0x406258ac5c31629 0xabc7c25019930e 0x2d1c0f490eaa2ff 0x46062e18a80a1d7) (w 0x33b28c1c1f31a3d 0x1274215801722f2 0x26c8ba9125089e 0x441f6517987fe))) (q (q (w 0x2ba620a8ae8a30b 0x25845c586091285 0x137c09d4b8b930e 0x461e1c58a9e8277) (w 0x3a5a8c4c3f311b9 0x2724872518b821e 0x114c02a8448a31b 0x315c1e18df4a31f)) (q (w 0x39fc50386250c32 0x281a01fcc85007e 0x154c5fc837107f6 0xd2c1dc4df58cf2) (w 0x464e0758978a323 0x4656096841d0a0d 0x458a682c4df1a09 0x24c28cbc15d1392))))) (q (q (q (q (w 0x10744ac4931836a 0xadc3005199825a 0x46761cf884ca337 0xc2a7e6c2bd1f99) (w 0x467e3338c97992e 0x31161b48c45199d 0x2cc64e48b310d25 0x3bc2069c0d301ed)) (q (w 0x18e448a4ef183f6 0x468e1f98914a343 0x468e8d186772311 0x44667c9911910a5) (w 0x46868d183f32341 0x42b28aad155121d 0x226c45991a58722 0x39ca8d3d1a107e6))) (q (q (w 0x1bc09d495792ae 0x8c44a185071a4e 0x28e45c589550766 0x1ddc8a286e512c2) (w 0x1be20a81e30f02 0x4ee1a58f8110a9 0x30ec16d820d01ed 0x2bdc3c4885305fe)) (q (w 0x18743ae8759128e 0x42c56884fb0a02 0x177c09d88350abe 0x167c0f28e7307e2) (w 0x164c0f1841500de 0x245449988a7117e 0xfcc464406f82aa 0x469c03789e903cb)))) (q (q (q (w 0x226a037c5cb2342 0x3a6441443b387e6 0x455440385df1f6e 0x1bc1d983f311ba) (w 0x2c3444844fba346 0x1bc27d87fd1166 0x18ac2e5863289f7 0x238458d88cc95a3)) (q (w 0x30ee27d8f591256 0x30ec48a8ad11191 0x20fa27dc4fb2346 0x1ff44598891049e) (w 0x2b468808af2849f 0xaec65d87830461 0x227c40581e300ee 0x1bc27d8f59124a))) (q (q (w 0x30ee7c0884895e7 0x3ac07985e5230d 0x28ac5eb8d631402 0x78c47689110576) (w 0x1bc403890f1136 0x93c27d8af3121a 0x3a7c453406f80de 0x13ee74f8812849f)) (q (w 0x1bc1f98e9f1229 0x28ae7ac892a80df 0x1af44b0873d22d5 0x197427b4af38d6e) (w 0x44431b861913b6 0x3ede1c589f69a4f 0x31bc46e895f1191 0x2ebc40385cb1cbe)))))) (q (q (q (q (q (w 0x44061f9891500de 0x20a438c87691565 0x33a425a8ad72032 0xaec4038dbb1192) (w 0x44048d185cb1a4e 0x243448888ed1136 0x1be03783f3122a 0x2ace03b8ad910a9)) (q (w 0xedc336833b1879 0x177c2f286f11866 0x180465384b90966 0x1c8c3ca87c71e4e) (w 0x32ec3c68a390f12 0x24cc45388e90576 0x19e44818937122a 0x1bc2a991010cea))) (q (q (w 0x30f61de885480df 0x2352693c6451a1d 0x270c4294f27987a 0x224a4e1c34b077e) (w 0x121c8cf51018722 0x13f430e86251d46 0x157c08b837d19b6 0x455634a8cd2a28b)) (q (w 0x30ee414834b1875 0x45ae32283990cdd 0x45da8c3c52d1e61 0xd345695177897a) (w 0x304e08c8c12a33f 0x3cd27eecfdd0639 0x37dc47251a18122 0xd3445d51a39176)))) (q (q (q (w 0x24da587c33b161e 0xe5c8cf51a79f3a 0x4044018744a33f 0x2c3c45d883105c2) (w 0x125c6fb833b06a6 0x1f0c451872312da 0x358c33882bb0f96 0x174433d88e5072e)) (q (w 0x469c49d89ff0baa 0x234448e8851126e 0x469e5c48d20961f 0x37527aac5d51ea9) (w 0x3d5448851a98a5a 0x24bc8d389a09eab 0x39fa8d3c40f04c6 0x34843e1896d16d2))) (q (q (w 0x17542e88d550e8a 0x2da627091a71752 0x4427c849f1f45 0x1d147798401224a) (w 0x24ec2708d550a1e 0x469c3168ba916d2 0x2c3c49389371eaa 0x15da3a2c8d1123a)) (q (w 0x1bda587c6ef1946 0x18f416b82f91a9e 0x13f48c584f496d3 0x270e15d89c29a9f) (w 0x16b27aac96d0cad 0x8ac2dc81db0b22 0x2f827d1c6e10f12 0x2a825f0c39d041e))))) (q (q (q (q (w 0x118c26b518b8c2e 0x39ac85851a788ba 0x138c2a38647234e 0x469e130817ca163) (w 0x315429583310335 0x19942a3864709c6 0x66e2a3858b0c8e 0x46ae0eb81d90c4d)) (q (w 0x66a8d3c019234d 0x46be33c91ad8aca 0x46bc8d8ce9f1241 0x46ce74f9126a35f) (w 0x21528dace9f1069 0x433c45f51b79d3e 0x46dc27d9135219f 0x15c4332833b236a))) (q (q (w 0x191c2a38a0d061e 0x44d68d781bd0cf2 0x27fc45f8f4910a9 0x46bc332833b141a) (w 0x55432385470cf2 0x42c43a18c569e93 0x27fc2c7888b1026 0x19e43328375226a)) (q (w 0x151e7a486470a8e 0x1d0e33c8cd51025 0x19e43238e9d0a8d 0x19841ba90948a8f) (w 0x19e42a9806f0cca 0xf5a66ac679190a 0x347c1b881f72042 0x1984114913e9e93)))) (q (q (q (w 0x33547a485531d3a 0x315a66ac6790a8e 0x19e430f86150f32 0x1fbc153873a8f33) (w 0x24548108a1507b2 0x19a478585f31026 0x18742a98e6b0f32 0x43821ecccd50cf2)) (q (w 0x154c0378e0b0452 0x19e46428cd507b2 0x1cee705888a87b3 0xdc45fb85a9140d) (w 0x1e662a986791a3e 0x131c50ac4a51f49 0x154c33c8ca521de 0x1cc89d4ca588b2))) (q (q (w 0x1e642b08ca5122a 0x382c40985470cf2 0x46cc579815a8f33 0x2bce7058553122a) (w 0xc8c3e282030179 0x33b447d86151a7a 0xfc08d84e501ae 0x154c33c8f9711fe)) (q (w 0xfe70589330b26 0x2bcc01f9089114d 0xc3c33c90cf01e2 0x24cc0db88350aa6) (w 0x15c442a81290f32 0xf640df87ef1026 0xf5201fce0b0e76 0xdc4446864913ba)))))))) (q (q (q (q (q (q (q (w 0x1e6401f8f091936 0x215440987ef0252 0x6fc33c85531c16 0x2fca01fc73b07b2) (w 0xb44347831f0c2a 0x19e40fb902107aa 0x21d468f82e106e2 0x326a05ec64d2046)) (q (w 0x86a05ec0bd0aa6 0x51c7f4832304a6 0xb4617480130c5a 0x3c43d786dd1f99) (w 0x154c87e882b07b3 0x22743f2891b1ef6 0x19e416888b51012 0xb4643a80bd007e))) (q (q (w 0x3152347c4210a1d 0x1cee2708fcb0236 0x246c4158f7b07b1 0x22d4404889d0fca) (w 0xb442a990fd0e76 0x2f401f867910ea 0x2a74114846a85a3 0x1cec2a98377036e)) (q (w 0x19e400c88771f8e 0xfc05e82d107b3 0x159c8a742d18a8e 0x354c2b385608f33) (w 0x21d649084e11f96 0xb4433c85471c16 0x21d205ec03f017a 0xfc2a386792306)))) (q (q (q (w 0x2482168ce0b017a 0x2fe243ac03f1c16 0x223633c8371153a 0x159c1e18a9d0035) (w 0xba40a38f910642 0xf647b18c850e76 0x21d43168fc7111a 0xfc2a3867905a2)) (q (w 0x31ec7c9403f817a 0xb462b3868e817b 0x22021ecc5671c01 0x8a488a468f8c5a) (w 0x19e479e8bd50aa6 0x151e01f81bd0a8e 0xfc70581550e85 0x27c0b8403f8a8e))) (q (q (w 0x127400b84288a8f 0x11ac1f48fc68e77 0x134411080170036 0x88478684d68443) (w 0x3e642c582290aca 0x1d0e0de86790aa6 0x445a43ac5671d51 0x1d0c1ec91ad17aa)) (q (w 0x1e621ecc679037a 0x46b488980170aa6 0x52c28b47438cf2 0x1d0a440c01508d6) (w 0xf6401f888109c2 0x32b23a1c679235a 0x3bcc3a148818c2a 0x2236005814a8e87))))) (q (q (q (q (w 0xfa2579c359225d 0x5725f9c149028e 0x2c925fcc1610042 0x287a63dc211083a) (w 0x12ac05c4a1fa006 0x321634186688173 0x13f427c85230ac5 0x1f6404b88b28a47)) (q (w 0x212404b87d09937 0x154427a4ca582e2 0xd5c8594cada1f6 0x7ec3118b3e99ab) (w 0x34f629784569a3f 0x380630d86250a1d 0x3aa61f583ed0a1d 0x2f7a784caf70e81))) (q (q (w 0x17ba110c8750442 0x32aa2f7c6ef0f22 0xd2c7c047918976 0x32ae1a68f8097bf) (w 0x3d26320863f0b99 0x239a4f3c9e71f11 0x35c0a64f638576 0x180c26087e69f23)) (q (w 0x25844cd8d749f2f 0x57435c86b71446 0xd345654d7581e2 0x3e6639486e89597) (w 0x74c0eb82551fa5 0x13c46cd4fd384c2 0xaec3c68a010e46 0x1d2c1c88ca10416)))) (q (q (q (w 0x1d243d582630ece 0x3c00c874f1412 0xb4a278c629002a 0x9541209065012a) (w 0x96c0ea81d3002a 0x408e1c7883aa007 0x3df615382bf1ef9 0x3c00c8a530ecd)) (q (w 0x21b412c4a53802a 0x41947e9885ea0cb 0x3c00c874f0c9a 0x1c227e9ca53002a) (w 0x1d247d882bb212e 0x5400780190b82 0x3df47c350658722 0x3c00c874d0b96))) (q (q (w 0x18dc43d9065002a 0x1e741c886291f3a 0x3c00a874d18a6 0x3f4c4478a530032) (w 0x3c00c874f09e2 0xeac3ef44f1802a 0x3c00c87670c56 0x96e130825b002a)) (q (w 0x400c2e283f30e99 0x96c18784f110ee 0x6400780151116 0xeac85687488757) (w 0x1e743a7825b0722 0x64007801518a6 0xd341db425b9116 0x105425e8a248757)))))) (q (q (q (q (q (w 0x96e12d87f889e3 0x2b0a529d0230ecd 0x17f42184f7d9872 0xe5c41d4f878bc2) (w 0x13f429686569fa7 0x3cdc7188514a007 0x38c6270862d028a 0x16661f885992005)) (q (w 0x2d9a801ceb90819 0x171451a50238a5a 0x12f455d4a35885a 0x3784562888ea0cb) (w 0x39ea844c25b0c52 0x1c2c57788770eb6 0x1d241058fb12112 0xb5c00a800f0032))) (q (q (w 0x3b7c3b24e7b873e 0x41947ac881b0a5a 0x19dc43d888f16ca 0x1d343fc825b0cf6) (w 0x540078e7b146a 0x26c428350658032 0x170409b84150e96 0x41944fc863910ee)) (q (w 0x6473d8a350e9a 0x241441d8015001e 0x141e00a8019001e 0x2a02214c49d0851) (w 0x39ee43f89b18b7e 0x21ea832cbb304b5 0x1eac43b90651eb2 0x373444747ab8ff2)))) (q (q (q (w 0xf7c6f087490e96 0x18ac3d58873146a 0x54007876704b6 0x256212dc9050032) (w 0x1eae4c389511bfa 0x3c00c850704b5 0x314c42f425b802a 0x217c1b88d9a8a0f)) (q (w 0x96c5ee885e946b 0x96e3fc81d303ae 0x314e19d834d1b35 0x2df60ec81d316f9) (w 0x17da6fed0511f11 0x24125bec5ad16fa 0x3e2600a8019001e 0xe0a828c4bd1359))) (q (q (w 0x217c6cd8309022e 0x9840e981d704aa 0x18a43ef8a528707 0x640078f590eca) (w 0x41441c28f89002a 0x419631687de94a7 0x41968328f5910ed 0x1d9c832838520a1)) (q (w 0x419600c8015001e 0x7640e9825516f9 0x2df61ac88b084ab 0x4194278812f04b5) (w 0x324c03b825aa113 0x16c42e083f10e92 0x177c2f0887f04aa 0x1db44b68a8f0cae))))) (q (q (q (q (w 0xcec29c85730ed6 0x28d481a8d9b111e 0x54007801910be 0x219c25e81d903a6) (w 0x20ea6cdc88b14a6 0x17043a4820b1a7e 0x54007801904aa 0x41c442d503585ae)) (q (w 0x2bbc81a86771ada 0x12f42b987750ed2 0x18a48328a5310ce 0x6400790890eca) (w 0x42564458d9b002a 0x19942ef863b1cc5 0x40d2858c6770cd2 0xfc4649874115de))) (q (q (w 0x1d24270807709ea 0x12f485882550b82 0x1d948328a5310ce 0x5400c800f2112) (w 0x40d6296888b1b36 0xfc417c8f091925 0x283c03b84f501ce 0x9542e0874909c2)) (q (w 0x6400790890eca 0x419444582d7002a 0x283a649c52d1b36 0xcec64983770236) (w 0x294c433852d206a 0x6400790890eca 0x5546cd82ed002a 0x2a72649c25b212a)))) (q (q (q (w 0x30926cdc67706ee 0x46ac325845d0a4a 0x18a46498de109c2 0x6484487651116) (w 0x10b41308015001e 0xb02292ca5310ce 0x28ec4d046f58dea 0x14a4287840f1a32)) (q (w 0x178427082610c96 0x377c2db4261911e 0x1cbc1fb48678b72 0x294e29a86ef1477) (w 0x195a612c52f1b61 0x369c18285390676 0x952649c1d303ae 0x31f43294da78b7e))) (q (q (w 0x39ea63ec70105fe 0x28da6d8c1d903a6 0x7a45118779171a 0x7640e989b0946f) (w 0x18a4504885a83b3 0x3c00c8765014e 0x17843a549b1802a 0x3c00c888f1b4e)) (q (w 0x3e242928873002a 0x377e33b89b4971b 0x206a73dc2bb1a71 0xb5c17d80f11d32) (w 0x36c488f81e31dd2 0x19dc3ce8ddf0e92 0x540078019225a 0x39c56d8e7c9037))))))) (q (q (q (q (q (q (w 0x75c4d883091926 0xa9c5bb49b183a6 0x149443985c520e6 0x3f8c3a44adb9f12) (w 0x2b6c00a800f0032 0x2e343a589b10f3a 0x6440d888f1b4e 0x14944398015001e)) (q (w 0xfc4130481b9f12 0x14b427091ab09ea 0x2e343a5863d12e6 0x2c6c5ca888f1b4e) (w 0x6440d87670c56 0x14944398015001e 0x1e92130c1551f12 0xa9c15f82430132))) (q (q (w 0x74c00a800f0032 0xaec42d85c503aa 0x358c7c4852510e6 0x5400780190e9e) (w 0x9843a78fd304c2 0x96c00a800f0032 0x98633d89b483ab 0x1f7c292c9871f5d)) (q (w 0x23dc3b387770c56 0x178413087491fc6 0x75443d8e9f111e 0x206e00a800f0032) (w 0x1d9c19d820b179d 0x206c42f8bb3060a 0x9843a48e9f111e 0x5400781d70032)))) (q (q (q (w 0x75e0ea887b03a6 0x96c2c9812f1cb9 0x18ac43b8767082a 0x3c00c863513f2) (w 0x75443d867b002a 0x5400781d70e9a 0x3c00c874b0032 0x155427e41d7802a)) (q (w 0x2c344fc87649037 0x1d9c12d8f670e92 0x75443d867b13fe 0x3c0eb81d90e9a) (w 0x42b20ebc019002a 0x159c76941d9873e 0xbb40eb83829363 0x18f481c86008707))) (q (q (w 0xe146914adb8bc2 0x18ac3ef8f85130e 0xa3415b804d0f62 0x2b6c4d08be30ece) (w 0x119431e8259179e 0x21ac1a6888510da 0x3c00c81d70e9e 0x223c1c1879d002a)) (q (w 0xe0e00a800f0032 0xaec6298fd311cd 0x21fc12a85c10e92 0x75c3a7888f0706) (w 0x3a7c00a800f0032 0xefa0eac1d510f6 0x155468041d7857e 0x2a604a80a884ab))))) (q (q (q (q (w 0x6400781d51209 0x18a4287400f802a 0xe0e314890483ab 0x119c2b8856b1d51) (w 0x1f7e314800f08c2 0x166a436c2bb1b89 0x164c731887f885e 0x1d343a585e11342)) (q (w 0x18dc31e85c50b82 0x1f0c3e287790f0e 0x1d7c43687491c72 0xe5c3ef8f8b1f3a) (w 0x116c2308467108e 0x358a3efc629001e 0x3daa423c2bb0722 0x2fe4666831500ce))) (q (q (w 0x1c1e35d870702c2 0x27da3efc7df1209 0x19ec6d448859c6e 0x1f7c67b83ed13f2) (w 0xe0c1f5845b08ce 0xe0e482800f08c2 0x3632394c72910cd 0x1c2457787890f96)) (q (w 0x2e362df8aa08fbf 0x2f25cac55509e9 0x1c045b383930c0e 0x2e343a585e103c6) (w 0x39c22d83ef0c9a 0xfb427a852d09f2 0x1d9a05ec00f07d2 0x3f9c16b8cf71636)))) (q (q (q (w 0x29bc4ff43939f26 0xb5c3b3862b14df 0x1d9a629c3ef05aa 0x33dc6f0862b1942) (w 0xe4c37b8a391386 0x3c233846108b6 0x33ac2df8ffa8727 0x157c00e8c530726)) (q (w 0x13d407380bd0ebe 0xfb41f483ef09f2 0x116c230821f05da 0x42a4482800f08ce) (w 0x3c22d846108ce 0x3c1f69148803b 0x113c04c84d8817b 0x171448243938892))) (q (q (w 0xfac1f483931387 0x116c23084672152 0x314e00e8749001e 0x46c04d89c3089d) (w 0xfa427c8c530aaa 0xbb485483ed07d6 0x118405e801d0e92 0x76007846708b6)) (q (w 0x11241c9858309e9 0xfb41f583e9136a 0x118423390a90b8a 0x2f6482800f08b6) (w 0x18f45b38ce70f61 0x2e343a580bd0e92 0x119c854864d10c6 0x3c1f4845b08c2)))))) (q (q (q (q (q (w 0x2e34199439387de 0xb8431380bd07d2 0x42a4315801d0f3a 0xfb422d846108ce) (w 0xe4c3b383ef001e 0x116c230846710c6 0xfa4543864d001e 0x29ba05ec00f07da)) (q (w 0x39f2199c62b05c2 0x3e2c19987671292 0x2bec073852d0ee6 0x218c27c84f517fa) (w 0xfa41f780bd0ebe 0x119c1c18d4d07da 0x1e74007845b08c2 0x1704550401d803a))) (q (q (w 0x13d42968b6719d6 0x1d7c31e89590f62 0x4bc00e841507de 0xfa41f68bfd0ee6) (w 0x116c23083831a9a 0x3e2a05ec00f08ce 0x2f474f83339eb2 0x11841c18d4d003a)) (q (w 0x2f6007846708b6 0xe0c6a68f590039 0x3c233845b08c2 0x1d2c1018bce8727) (w 0x36842e08353063e 0x13e44f4874f1bf2 0x3e2c74f8bb30ebe 0x18ac17086270726)))) (q (q (q (w 0xfa41f780bd0ece 0x119c22d846107da 0x97472b40bd801e 0xb843138df90c96) (w 0xfbc58687670c56 0x1dcc05e8afb0e92 0x741f483ed17fa 0x116c23083831a9a)) (q (w 0x3534199800f08ce 0x119c22d84610706 0x395a199c01d001e 0x353219bc25d066e) (w 0x116c230838307e6 0xe0e00e800f08ce 0x3b521c9c5671da9 0x1b048cb43ef8aca))) (q (q (w 0x1c550445b8e46 0x11323a5c449000f 0xa0424081fd0066 0x13e2226caa10b56) (w 0x4343b2474f821e 0x5043b2477381fa 0x1f43b24949827a 0x23c3b249598112)) (q (w 0x3ac34549c38106 0x164c3588cae94df 0x314e4d28cb6950f 0x32be1a98c938cae) (w 0x311e75c8c4709f1 0x2d2c4294ce7861a 0x402a429ca2312da 0x18c25a5ca2312da))))) (q (q (q (q (w 0x186430e84871c1e 0x121e27b84fd1302 0x27da4c0d00317f9 0x458a675c5330a76) (w 0x33aa090c1211662 0x8c21a3c34706b6 0x1dc6ce4b239646 0x14e4699857499d7)) (q (w 0x2cce1058b329a47 0x10486b4d33825e 0x33c25180c49a9b 0xd8a6d0c1b31b1b) (w 0xaec11542c7858e 0x2d665ac8b709b4f 0x16ee10584150b75 0x43c01989f31a99))) (q (q (w 0xeae15d83aa9b53 0x2f8a6d8c593183d 0x2bdc3dc82f70c16 0x178473987810efa) (w 0x10401e84f89bbf 0x3c842884df989c2 0x15142a8873a9c1f 0x35ca2c6c58b0b1a)) (q (w 0x1534008473b80ee 0x37c0d14d738aba 0xd6417f40df81ae 0x149c0c14e9981e2) (w 0x371e2728dc68307 0xd6e1ad85e90cad 0x36c2237c46f07f1 0x15947994db183c6)))) (q (q (q (w 0x31f62f08c7c9d53 0x13da3a7c4010e9d 0x42c27b4f098a9a 0x206e085881a9ed7) (w 0x13da7c4c5550b11 0xbfa7c5c4e5020a 0x2b327d7c26b04d2 0x3b2a7e9c2d701e2)) (q (w 0xe441dc8719130e 0x14227fdc3531fcf 0x2f4c3538789177a 0x105409b88a90416) (w 0x410c65d89348d4f 0x1f1446089f10f0e 0xe5c3538e39216e 0x3aea5dece9f122e))) (q (q (w 0x2f4e73f84f90b0a 0xedc4f8810b0fa9 0x22a408e82bb02d6 0x18340dd85c10a12) (w 0x32ec64387f1126a 0x1e543ab87871e2e 0x19c44aa87c50e32 0x2ef446b89e9082a)) (q (w 0x2ef674f8397122e 0x282449a8a631151 0x30ba75dc62b07be 0x215a617c6c31c4e) (w 0x30bc4918ebb177a 0x27fc817899f0faa 0x42c4f880e70ae2 0x3a7c08780ff0ebe))))))))) (q (q (q (q (q (q (q (q (w 0xe4415f8d629d77 0x6f40dd88eb0fe2 0x259c7d850039d3e 0x3fda1dac3b50e32) (w 0x82c624822f0f06 0x1f44548917082a 0x3fc3af8ecf010a 0x5bc0b58be700c6)) (q (w 0x24d23c1ce9f2006 0xc5448b91290e2e 0xe7c16b88a90d4e 0x1d6c3e386728d4f) (w 0x105465d878b0f12 0x9847b38917126a 0x47442b839f0d4e 0x267c4fc89230f06))) (q (q (w 0x3a7c4f8857111d6 0x3ec616b8acc8ce7 0x1f5407390038722 0x3a7c08589f10ce6) (w 0xed615d83b48ce7 0x248c805d0b710ad 0x40be74f85c118e2 0x1032805ce9f2015)) (q (w 0x18a475c8bd31412 0x248c4fc84e1170a 0x19cc74f902f2016 0x13dc01a8c72a017) (w 0x155440d8e4302e2 0x1f541da4c738362 0xe448058c731152 0xed674f888f0ce6)))) (q (q (q (w 0x22a4805c2bb184d 0x3aec63988570faa 0x3a7c44783b511ae 0x5146178e309d77) (w 0x3aec5048bbd1246 0x235c4ff862b10ae 0x248a1dace9f076a 0x161442b8a0f177a)) (q (w 0x28245088ecf02e2 0xed44f888c10c6a 0x16144da4bbd9d3e 0x29f42068b6f185f) (w 0x186c75c84f717fa 0x23048218bbd0c32 0x2ef674f83b513e2 0xe441db8fa30e3d))) (q (q (w 0xcec78d8e510416 0x18bc75c8bd311ae 0x186430d862b13b6 0x23045d782bb13e2) (w 0x3a7c5de88a9076a 0x3846238bdc9d77 0x390c0b883e9088a 0x13dc5fe858502d6)) (q (w 0x390c71f8a4481c3 0x13941f68b1117ba 0x2f4a070c0e10c4a 0x3860708da91ebe) (w 0x2ef45d78ebb0c6e 0x223c1da88c113e2 0x1a9c46043b59d3e 0x311c2e0830910ae))))) (q (q (q (q (w 0x38d408e84451af2 0x186c339878309f2 0x248c46b8beb0c32 0x27fc5dc81bd0c6a) (w 0xed4475899f13f2 0x324a1dac5711d3e 0x118c2b146739872 0x16fc78e46a788b2)) (q (w 0x27c67248dd48f07 0x42522c49f09b1 0x13da5decd430842 0x2f4e296853913b2) (w 0x7425d0cba11159 0x1f3c40d81a50076 0xd4c61c87d913b2 0x1e6c3298a7f0676))) (q (q (w 0x22cc3e187c712da 0x20fa01dc8b90bc2 0x25b481141d198be 0x18f40e887c30076) (w 0xee30c8ba11172 0x239a0e8c4051da1 0x30240d047cf8722 0xe14536481b95b6)) (q (w 0xa9c1ee83db0676 0x206e31e85e11036 0x2f22604cf550f2d 0x22ac4fc88b515c2) (w 0x16fc7b3889113fe 0x82c5784d43876a 0x22ac1c88f671122 0x350c5dc88ad13fe)))) (q (q (q (w 0x82c7c78a709a87 0x273c1ff8b8c94e3 0x14226d4c6190c2e 0x6ec04a816f023a) (w 0x3c5c64387d90c1a 0x1d5c6d488b315c2 0x18a445a87c70f36 0x29c444885c10c6e)) (q (w 0x1f2c57787c50f0e 0x19d4460839112a2 0x29c66a1867b115a 0x2244436d0c710d9) (w 0x29c445589e90b82 0x19d4460867b115a 0x6ec0b84a719a86 0xafc12487d9007a))) (q (q (w 0x22aa01ec08f054e 0x119460e820b13d2 0x29c445c8bb9115a 0x9140ed8bd69a87) (w 0x350c448808f007a 0x17842328c1d0406 0x2ee44568a711172 0x18642a98e7e807b)) (q (w 0xf446086750c62 0x23c0dd8dfe807b 0xaec15f88910fb2 0x1f642608bfe9a87) (w 0x22cc6a181710112 0x14b445c85e1021e 0x29fa5ffca71076a 0x6c43ec8c391812)))))) (q (q (q (q (q (w 0x22e42f08bff0376 0x22cc29683b514e2 0xde61bc8b8697ff 0x27e4610862b1741) (w 0x28b45f388ad0cf6 0x2d9a5ffc57117fe 0x2d9e31e89531312 0x19ca604c6731459)) (q (w 0x19ce53888b90bc2 0x22b46a1c67b1035 0x15c48298c090ce6 0x2244048852d0016) (w 0xf45ff85e10b8a 0xf61da8a711172 0xec73f46739f42 0x19cc538803d076a))) (q (q (w 0xf63df89508077 0x40aa339c6291da5 0x22ac63c818513b2 0x30a44a84bff8076) (w 0x1ec43ce8987179a 0x30e40b58be301fe 0x2ffc31a8ba10b02 0xec455862b18f2)) (q (w 0x2e8653888b90c7a 0x18f47658c391c11 0x22b45168d429813 0x29c445c85711812) (w 0x42c6394ba19742 0x217e5d0885f1813 0xed25d0c9ff1155 0xafc1bc485f90be)))) (q (q (q (w 0x6c43ec881f1872 0x17842b88a2d0376 0x380a1bcca711172 0x178442f8379182a) (w 0xde653888b9076a 0x13d423e84430819 0x18641bc852d0b0e 0xec53886390c6a)) (q (w 0x4fc3ce437990be 0x11944d044438286 0x110c288840f08fb 0x1f6461c903e8887) (w 0x5bc0dd81b1107e 0x2b6c5ff8c388f3b 0x26c4488b5b1942 0x11944d08ae1012e))) (q (q (w 0x19d44608443116a 0x217c1bc867b115a 0x28b653888b90076 0x224415385c5048d) (w 0x22ac1c8820b0342 0x80c516879d18f2 0x11944d08c1d15c2 0x19d44608443116a)) (q (w 0xec42f867b115a 0xee1bc8a711172 0x2dbc3ec81b90d01 0x224426188b3136a) (w 0x18f46e68e630b9e 0xec45b864d0bc2 0x2e7c0d34379916a 0x1e761c88f828887))))) (q (q (q (q (w 0x1ba242fc7a10c01 0x77c68747298e52 0xaec6de883e83bf 0x40dc3ef8ec0945b) (w 0x77c7724a718416 0x124c3c887c7194e 0x1e543c4839d0732 0x32847c191030eee)) (q (w 0x22e447d8d6d0b26 0x22ac2df8ced0416 0x27fc31c86150c32 0x22ec45786771bc2) (w 0x230474f88b71122 0x28b444841df9166 0x3a340efc1df115a 0xef445548af9166))) (q (q (w 0x22d445981df13d6 0x3d640efc83f115e 0x431c82881de907f 0x18a44608de1115a) (w 0x2a520efc83f116a 0x46a41fcceb18fe 0x3a7c45b48af8016 0x21b40efc8c103be)) (q (w 0x2c345d0486d9122 0x373445c48bb9166 0x2ffe4488ba183be 0x22445ff85bf1175) (w 0x22d401d87fd0cf6 0xfcc45948bb974e 0x2e9c45a88bb04c2 0xb2410048bb9772)))) (q (q (q (w 0x1dec43f89a097ff 0x164c3d887b71472 0x21407f801c90ff 0x2e8260acbe702d6) (w 0x22425d0c8b304c6 0x22cc3148ba11412 0x130c6e985769743 0x6e440f87d90a72)) (q (w 0x207e0ef863d035e 0x30564598c1502dd 0x30a60ef863d1ba5 0x12bc02e80570599) (w 0x42c0878577003a 0x1f6464d8fab02e2 0x207c60a8c2920d6 0xde445c401d9166))) (q (q (w 0x14b429c89d91dfe 0x77c4598ba1003a 0x22e42df88b2803b 0xde60978a70859b) (w 0x19b240fc4bd1929 0x138447e494d929a 0x1f143c385b90c1e 0x82c0ef8db70fbe)) (q (w 0xde43fe48fd8c52 0x23f445a85cf003a 0x22fa47ec8bf03be 0x30a42bb4a719742) (w 0x1ff40ef84e117a6 0x22fc53884bd16ae 0x173c6e682cc94e3 0x29c445a863703be))))))) (q (q (q (q (q (q (w 0x22fc47e88ab0c56 0x1eb404c8882859b 0x1de43ab87d91a32 0x1f0c3e284c30ffa) (w 0x36dc73188b3003a 0x27a445a88ab0b9e 0x22e42f0863d18e2 0x22fc0ef82cd1122)) (q (w 0x17147d488b2803b 0x18f445c85e1003a 0xb3444888bf03be 0x462c24584f4803b) (w 0x173c45983ff137a 0x185c30c8629116a 0x193400e85c10c6e 0xb3444888bf03be))) (q (q (w 0x8e611c8950803b 0x8e2166c2b50c09 0xb1c5fa47d9825e 0x22ec45b42c797b2) (w 0x276200ec8bf003a 0x32b47ff4883830a 0x23f629486269177 0x36e06b80db0a26)) (q (w 0x1a32538d0d10af5 0x2e325abc06d00ce 0x2e3675083ff0c42 0xf425d0c0e71709) (w 0x1b425e9c4630aca 0x261c49c46d18376 0x1246f549399472 0xffc5de84488093)))) (q (q (q (w 0x2447164bf59de6 0x30a6200844a982b 0x2b263cc4591d29 0x2ffc12242838506) (w 0xe7c4d64bff848e 0xba40a3832298ff 0xffc5134c9b8c5a 0x2fa60878be8944f)) (q (w 0x2bbc3c390930629 0xe444e887cb0f8a 0x22e42e089e91156 0x21b4207811d08fa) (w 0x18f427081d50d86 0x21b60ef801d115a 0xfc4656c7790449 0x22ec27a87c31172))) (q (q (w 0x15942b3857d1b6e 0x74270868110da 0x21b64fc81df0c9a 0x13d445dcc790819) (w 0x35c1f54d439cfe 0x374e3398edb0d86 0x22ba6f5c6bf02c5 0x36429548af8026)) (q (w 0x21b445f40d989ea 0x34a62058d2890db 0x138473f8dd3141d 0x38b60da85889c13) (w 0x2b3a71fc4b10af1 0xe44763496f92de 0x1de44b68d2c9c93 0x38e45c489a09a5b))))) (q (q (q (q (w 0x3a564c38db69713 0x3cc5374ebb8dee 0xcbc13b829c94df 0x385a14ec23f04ef) (w 0xcbe75785150882 0x20aa01cc0390921 0xfda248c80901e2 0x2e5c2804e17804a)) (q (w 0x41ba280ca3912c2 0x1a325cbc11f024a 0x14fa760c11f024a 0x299a29fc54308aa) (w 0x41418544eb89d6 0x16bc59f83e88a87 0x299c0fd838294cf 0x2b062738ac094cf))) (q (q (w 0x10260fd84090b61 0x2be259fc55b0ccd 0x316257cd021160a 0x15344574c598576) (w 0x3b4627184f909ea 0x3c7607f810f08c1 0x3d562a28551200d 0x1a327d1c2b9170d)) (q (w 0x3327d4ccb3215e 0x154443142cb8596 0xb5c54c4fff8a8a 0x25260a289489533) (w 0x454a5fdd12d17f5 0x19d477350238aa2 0x3c2e33a8f0a9dcf 0x347a0e9c1d31889)))) (q (q (q (w 0x139c1f74c458232 0x139e1d38af887df 0x43f212cce8904b1 0x152c62e4af98ab2) (w 0x17be2e885ee98bb 0xcda68fc1411ead 0x4444c042e785ce 0x2606075905e866f)) (q (w 0x1b225dbc12f176d 0x288c3e046c988e2 0x3a2604d84508f83 0xe0a7abc5d12345) (w 0x94c608502b8022 0xfb434787669823 0x274c24b468f87d6 0x6bc5b7502f98be))) (q (q (w 0x408418f50358216 0x345668a822aa073 0x1e4a4cbc359132d 0xc5281fc13f0286) (w 0xc32194c32b0652 0x1344854432b821a 0x3ba455650438996 0x355c4e8505383c6)) (q (w 0x40c781505f8722 0x230c23e88ce9e07 0x292424b506591ae 0x11bc21a4a49872e) (w 0x32c442b4437886e 0xd3c71b8b9e88df 0x11b41078593034e 0x2bc449a8941024e)))))) (q (q (q (q (q (w 0x20dc48b8857200a 0x3a342b285670b82 0x241c49d8c7104aa 0x1f143c386cb0e46) (w 0x1f2c577846f03be 0xcca5cfc3910ce2 0x15f42288f8b010e 0x103c4da85c50afe)) (q (w 0x29f46438509122e 0xc5416a860f0c22 0x77c5cf8923025e 0x2bbc3ab878708de) (w 0xe4433887cb0f8a 0x4bc4f488d688df 0x2e7e49183b5102a 0x2052802c3f3122d))) (q (q (w 0x1714802506f876a 0x2e7e49188a9173e 0x2c5a839c3f31245 0x1e343c48aef0f8e) (w 0xa9c1204b178722 0x1e6c687860103b6 0xc5438287090ef2 0x45ac4e884690c16)) (q (w 0x155466c4d0f8722 0x116c78a883703be 0x116e483893b15de 0x116c3e58ca71a1d) (w 0x2c5c2dc904d0406 0x24d42c98c7b20b6 0x23ac30c8da911ae 0x17141308a0913d2)))) (q (q (q (w 0xed440a9073122e 0x2e7c49188a9120e 0x103c58b89a088b7 0x144c0ea8b9f823a) (w 0x11be270862908de 0x103c8c889390e31 0x15f42aa81d5106e 0x13846258e7f1182)) (q (w 0x15c44cf8857072e 0x103c5f9851483ab 0x374c2be8b8909ea 0x235c42b81d51af2) (w 0x282444784e108de 0x24d42b889f9133e 0x116c31486370b82 0x236c3e541d59152))) (q (q (w 0x182426d89d10a2a 0x405a22dc3910c22 0x754837446f8376 0x230615f8ab483ab) (w 0x236e1da8d131029 0x215a49ccda91769 0xaec6b48719151a 0x253246dc1d511b6)) (q (w 0x2e9c4914a8d8416 0x23ac1da8815161a 0x23aa687c1d511b6 0xc5a689c8db174e) (w 0x3acc42b5017a252 0x344c49181d50416 0x1c5c65089349a27 0x15c446d899f03aa))))) (q (q (q (q (w 0x1c243c48d0f122e 0x47459148db9a26 0x267c4ff4d0f83b6 0xaec6de88569a27) (w 0x235c0ea85711a26 0x1a1c21b41d591b6 0x1a1e2aa8e8e886f 0x236e27185451cd5)) (q (w 0x1f4a689ca111d9d 0x3ace35b86c10eea 0x8b411582bd00f1 0x17b604885ec80f3) (w 0x3fe282dcf59122d 0x41ce5e1906f827a 0x13c2844c6811369 0x3b3c0b684f1823a))) (q (q (w 0x8cc84489171422 0x235a849c1d5125a 0x18944c75073a0e6 0x424c49f4a7d94fa) (w 0xcc46088264a12b 0xb9434b8a031622 0x1114623469789ca 0xc34312863717fa)) (q (w 0x5b41e78bef13b6 0x425449f8baf02d6 0x235c1cf8a42a163 0xf3c6248a190986) (w 0x24b4454893f175e 0x215c0dc87f1037a 0x41bc46b4a19a12a 0x1234721875ea0df)))) (q (q (q (w 0x286480290b39032 0x1f43af4a19a12a 0x455400450058112 0x50c09f875ea18f) (w 0xe3c15d8b7aa19f 0x47410590951152 0x248c84a88a910ae 0x268a84ad06f219e)) (q (w 0x24fa868c4e30a8a 0x5c286bc92d03aa 0x344e0888b6f1a26 0x248c6e383f112c9) (w 0x384c48b90cf0ebe 0x5c4859811d00c6 0x344c088816b1c86 0x3a6c40c85ec8ebf))) (q (q (w 0x40122f6c11102da 0xee43f8833b1406 0x67c34b49659d8e 0x339a34bcf8b1406) (w 0x3cbc63884e1033e 0x40140e38f4b1246 0x24fc4b287190d2e 0x15c444783b1071e)) (q (w 0x215c2f6875f21ae 0x2596088816d1152 0x350404f85211c9d 0x3cbc60184e1006a) (w 0x6e40d790b11246 0x5b43af90d70ae2 0x25944754d138222 0x5b24b2c5ed1a26)))))))) (q (q (q (q (q (q (q (w 0x3a6e0888a111d9e 0x18b47bf8e191245 0x18c34b8c43200a 0x259446b816d1a26) (w 0x223c2f689171d36 0x17b63af90d70222 0x28645ba8c111cad 0x353427c819f0c32)) (q (w 0x32344918bdd1a5e 0x514170813d0282 0x44446b907320de 0xf4234bc75f0bda) (w 0x67c3538d410a42 0x50c86784011d06 0x4447978c0309c2 0x1d7c2f690d70ae2))) (q (q (w 0x1d7c61090948ebf 0x17b408888eb127e 0x24fa34bc697061e 0x300c8678871175e) (w 0x44434b8a191246 0x424c49145ed8bda 0x4442f6893f0ebe 0x2fa40198f5e8bdb)) (q (w 0x3f483146978222 0x3cea3afc2e1021a 0xb84528488f8286 0x189464b8ea292cb) (w 0xdf427b89df0c3a 0x390250cc1170abe 0xc1c184833b03b6 0x44840b14a518bc2)))) (q (q (q (w 0x42c0b84b7582ba 0x344e15f8b86992f 0xd041c58c311fa9 0x29a60dc8a689863) (w 0x28b6516801d1159 0x2d7c7d5805d0705 0x3ab431b4d4182de 0x1bb4396804a9c83)) (q (w 0x3a6e10385b89caf 0x30962f08c251945 0x22ac456825f03bd 0x2d0c18a48ab803a) (w 0x13f25a1c96712c2 0x11f445c4407880e 0x27ac4f485c115c2 0x22b600e88ad03be))) (q (q (w 0x22ac4568a2d1121 0x2c4a01dc03b0ffa 0x21b445a47fd8982 0x24c229403b8076) (w 0x22b61cb8ab89157 0x2e1245cc68113fd 0x36cc1ae4ae18062 0x36da1aec3510562)) (q (w 0x1f4a4e9c2a913a6 0x1f4e38c87210ee2 0x22dc4368f591169 0x14e44df486d8076) (w 0x422444848b586a6 0xec32688b3145a 0x76436801d03be 0xee201dc7530ae9))))) (q (q (q (q (w 0x104454a41df8722 0x14b47be47538962 0x411a436cf890b12 0x11cc328489197f2) (w 0x2242239c5350ae6 0x15ce4ce81291a0a 0x17ba166c5e90599 0x38b2136c28f04da)) (q (w 0x7445f48918aaa 0x22ce25388ee803b 0xc1a45bc46b1779 0x232a45fc2e501fa) (w 0x120c05648ef9576 0x9344a4894a8907 0x2bbc3728d14937f 0x2c1400e4205840a))) (q (q (w 0xdc61b8801c945b 0x19c2575c47515d5 0x1142582c3910f8e 0x80c207824720ce) (w 0x1e243cd85b91342 0x227404d85c5160a 0x2c162c983911ace 0xfbe1f78393002d)) (q (w 0x33aa014c0291425 0x18646214d15823a 0x4c409a80f69acf 0x2b2c5668ec3004e) (w 0x19aa07bc38f05ae 0x3fc1c1413197b6 0x138462a8fcb026b 0x5a60b48e129597)))) (q (q (q (w 0x107a5d7cbaf0039 0x1a9c2154bdb8e66 0x40c1c14db38896 0x3c0c2334e13822a) (w 0xb9c6e4864b1d1e 0xe0c08a800485cf 0x13846aa82e716aa 0x18ac5da8595001e)) (q (w 0xb9e08a898c800b 0x29b2233c3f106fd 0x82c80b464b8c7a 0x29b63808650931b) (w 0x1a2610586891091 0x21245aacd771961 0x265c093909e9aef 0x20a442489ed01e2))) (q (q (w 0x27b616b81b7037e 0x1fd26e4ceed1195 0x182455c4a999532 0xb5c4c64e2d9c42) (w 0x83c57f8298931b 0x3b2214bc39d052e 0x1ed427e4299836e 0x2e123dac52d0c9e)) (q (w 0x312c00e4aff9d06 0x355417483829d47 0x51427091a10f52 0xba427487a89d93) (w 0x223c2198be70706 0xb6c2ed4433828a 0x17c029844a89d3 0x1ea602e844a8bb7)))))) (q (q (q (q (q (w 0x223e0a481470705 0x12b2767c13d0705 0x273a256c4210ace 0x10844d84f3b89c2) (w 0x14c028831c9363 0x2ea47548bbc9e97 0x725d4c62d028e 0x17b440a4d6f9ade)) (q (w 0x3dfe7a887629efb 0x1c4e34887130745 0x2bdc3ab914305ed 0x3f566db87cb0f8a) (w 0x3a1e154900d1d0d 0x7aa802ccab1095 0x46b20f5c2f901d6 0x182c59d500d8cea))) (q (q (w 0xaec65b8ad50e36 0x405e3058df69677 0x24b2833ca290fe9 0x350c704506f83aa) (w 0x1b047a688409a87 0x39c3da4f4d80ee 0x78c3bc8c91104e 0x3a3c78183828f6b)) (q (w 0x32466828fa8904f 0x163a839cbdf1081 0x1564334508989a2 0x25ce31f8972a127) (w 0x1bba6a1c52d1a85 0x405c17c509586a2 0x42c674f81d4a02f 0x3dde0f18a231eed)))) (q (q (q (w 0x214e7bb852d10a5 0x5743048b2d0011 0x1dd43608e2117f2 0x15d43b489611a0a) (w 0x42ce4b68cfa8013 0x20fa877c6951279 0x43f625e883f80ee 0x33aa053c0a70039)) (q (w 0xe2c7e84ceb8252 0x248a7e8c2d9067a 0xe0a881c8df10d6 0x5c4721813d0112) (w 0x444e08581ad02d6 0x2aba88aca291091 0x2abe2f0877912da 0x445e1a580f114c5))) (q (q (w 0x150a88fcb2d1041 0x78c60f454385ca 0x1c46c84c1f85ae 0x44a67af84f6a243) (w 0x17843bc896d1605 0x21c6438801c9607 0x369600e81171b49 0x101e0088d73080d)) (q (w 0x3faa6b9c34d1dd9 0x18fc5554feb857e 0xe7c3fa512d8a5e 0x2d8408a8382a26b) (w 0xd3407b513b9d6e 0x2b7e5b68ade81ef 0x2da289fcbb91231 0x2a5c7894b698722))))) (q (q (q (q (w 0xe4428a811d0ce2 0x450e52e8d06952f 0x1e8668987a114fd 0x163a689cef71059) (w 0x44628a4c55322ae 0x2bbc57b820517ca 0x78c16b830f0e72 0x2bfe57f801c840b)) (q (w 0x10325f2c64d1b25 0xe7c55c4d939be6 0x37ce1de87f49573 0x201a88cc11d1d5d) (w 0x138c7845153a216 0x34b42cc8aae9e13 0x722ccc96d0bc2 0x18f44564307860e))) (q (q (w 0x446088801c955f 0x33da696c5711ec1 0x377267bc4cd098e 0xd4c82f4ddd825e) (w 0x131c6b29184a2af 0x448ad5163899a 0x403e80788a8a2b7 0x33c408c8d4d1ebd)) (q (w 0x460e45d8e6699e3 0x46166bc86251ca1 0x18f4415915711bd 0x464615d8b86a2af) (w 0x20aa807d00f1129 0x2b28d1c8df06a6 0x2b606680c704f2 0x1ada815c0172055)))) (q (q (q (w 0x6c81551ab9ad2 0x42260da9088a057 0x42242a488752055 0x217c55a4549836a) (w 0x18247a3831490eb 0x341a7a3c3910c22 0xd1e31e8be3068e 0x456a844c1170039)) (q (w 0x14c473a515b802e 0x361e6c385749ceb 0x40aa7e9c34b1fa5 0x15e28d7c54b0ab6) (w 0x49c1cf91b392f6 0x12f441f883d236b 0x8860df8220a36f 0x46e63e58aef1961))) (q (q (w 0x17844cb86fb0cad 0x237c48d882b1872 0x40aa61cc2ed1246 0x3ac5ab44cd899a) (w 0x14b453b51bb82c2 0x3d0c192906aa37b 0x2da61a68b68a37f 0x470632986fb1dd9)) (q (w 0x470252aca551099 0x194a8e1c0f106b2 0x284a814c3572052 0x14cc29d91c58056) (w 0x341c8b28d190b3a 0x3d744878ae70b26 0x25b43bc891111da 0x19ac3e287870f86))))))) (q (q (q (q (q (w 0x2f841a351c78c7a 0x3d9a8e4c63d22ca 0x472e12c88dd0cf6 0x3f6446e833b20bd) (w 0x7cc31c86370cf6 0x243c2e091cb003a 0x23b48e388c92392 0x1e1c3e1896d1222)) (q (w 0x471e31e866b0f8a 0x16742998fed2389 0x164c68389a11a32 0x2444476890f15ce) (w 0x159c854846d20d2 0x471c48586290aca 0x1de44b687870f36 0x19ac3e187c50f8e))) (q (q (w 0x26f2236c8290c7a 0x14b41ff8e6b0c42 0x25b46fb86550bbe 0x230c31e866b0f86) (w 0x3ca47ae801d227a 0xd4c67d4df784c2 0x17144f488c3119e 0x42a674a87b09fdb)) (q (w 0x11b46fb82611fda 0x262467d4df783aa 0x208289ecdb71fdb 0x11b42e28df713d2) (w 0x96400e4df783aa 0x238c6d48a08a38b 0xd643e1896d19f6 0x748e288231b6e)))) (q (q (q (w 0xd1a8e2c1d504c2 0x398c4b687871bde 0x17843e187c517c2 0x208c4718db70b26) (w 0x18f4187873911ca 0x282430c89a2868f 0x1fcc8e48808a38f 0xc3c39c880f101a)) (q (w 0x21c7c587a4a397 0x103c2288db90132 0x455c0978f470a12 0x1f2c39191cb1182) (w 0x1e1c3ab87c312da 0x471c31e89d10f8a 0x3a342bf857d068e 0x17148e289b51e52))) (q (q (w 0x37dc0ea846d04c2 0x27ac6d488ce88db 0x1f0c4b68cfb1412 0x75431e866b03aa) (w 0x1341468f848f4b 0x1f0c859890e9bef 0x1e944648db71eba 0x27ac3ff47a583aa)) (q (w 0x103c8324e8d900e 0x21c4f5857f08a2 0x3d1e2e289b51e52 0x1f0c4878ae7226d) (w 0x23246db8f5d15da 0x40419983b11e8e 0x74236833b129e 0x1e960ea87a5069a))))) (q (q (q (q (w 0x253e464903311b9 0x171413089e91185 0x11b400787a5129e 0x2a2c0f48e568f4b) (w 0x39cc5f08e631a32 0x18f45b687790bc2 0x253e6db87c312da 0x28c46a0857f08a1)) (q (w 0x15c440090790136 0x210a518c2610b8a 0x1e942368a311962 0x9846db87cb15de) (w 0x1e940ea894f03aa 0x3f62518c26111ca 0x44f4739833b03b6 0x3ca431b88e30bc2))) (q (q (w 0x1f0c3bc8a31003a 0x9842e281d51b6e 0x39cc77581a09463 0x1de41c885e10f3a) (w 0x30b26a0cdb70f86 0x744da86370afa 0x75451882590b8a 0xb2a518c7a508da)) (q (w 0x9740598637047a 0x18647af83ed2086 0x33647848cf106ce 0x6d45088555022e) (w 0x230400e87e30597 0x1e94236800f04b2 0x28c46db87cb0e46 0x3d9c487436783aa)))) (q (q (q (w 0x237433d81b71036 0x754518846d06ce 0x33b447d43679d3e 0x337c78a43ed9cd6) (w 0x18f456a446d8722 0x1ccc1348c328f4b 0x219c4a88e730c02 0x37bc4c3877b0f36)) (q (w 0x26543d887b70f72 0x178423285931a0e 0x31941dc42698c7a 0x1c8c46087e30596) (w 0x21cc4e883910f96 0xb2e74f81d50c7a 0x1443e182a722b1 0xe1419189510342))) (q (q (w 0x2b9c3a681510432 0x3d7462582e1121e 0x284416588c90c56 0x467a165ce9f03aa) (w 0x23247ae884915ce 0x18f4165801d04b2 0x2122165ce9f03aa 0x2324414890f075a)) (w 0x2ecc14c89fb1ece 0x75416588dd0cf6 0x14cc3671d3e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,421967749017621098016838501415330152333316),(2,76171514082654778448740509),(3,9298203974172413665476),(4,20771155055678128526502677260663963654),(7,163),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,1474612),(20,262470492037476336092465086485),(22,124521868339641412000743429),(23,515044718053547161499015979150),(27,66800826099900788803485832),(28,4787215711312213236697871265726632),(29,436899747228860438),(30,23958888510),(31,139103321989303),(36,13209264926540284968967),(37,1459210814321369092),(55,1139536063473451095),(60,6003771518439443305990304754089988),(61,178283314408939000453610389508),(81,8117414157133615865989),(83,8412152194057900466201),(84,7268791877096472420489),(86,515044717463179285298995593348),(90,4422080338314117699579800034803847),(92,122607224619151),(94,9187293793158442303620),(95,2398355985746165415956),(100,548888),(105,1033125767164584837124),(108,5071152112789361013403091452731526),(109,74357276821027540949966995),(111,6936696433976968110220),(112,636371608423528090519278395540),(114,968373436022988947),(123,37781330187413862595395608),(124,196819359768623),(128,103366241001619),(132,68916889154720540321357977),(136,10268876852),(137,55313964661118766353457176),(144,3568500365629602877203728050688416765691748358),(152,25638518854),(154,84122639843460),(157,136343804354589),(167,117659959230615),(168,1121500773102297223),(180,815235655328145541),(193,121508518387858),(204,85838345315539249942134796),(205,1153060607929073883),(208,68726255239216),(228,19932135462),(229,9445872500153832145056),(230,139103322169492),(231,139103322169365),(232,125909182554260),(233,9445872497403442348197),(234,138555177050236),(235,175926223011857),(236,30240126869535),(239,175926223011895),(242,109963377303606),(245,51177306242105847302383458256748224518),(250,9298190447976543060101),(254,810742502202318980),(255,1026915284316102788),(256,1026919682631049348),(258,1072088114281993252032808820765),(260,3210102794234831904775),(265,10846928735012546469894),(269,95668787273862),(270,100067236438150),(272,77380587521267341570089105),(274,195721459179588),(276,1153045214430617760),(281,1008912431551160473),(284,562997786338320406),(294,1031424932129742981),(295,139103321784360),(296,307041168638452088749129302044),(298,123709488013469),(300,68723839262773),(301,1335320),(303,562997786539647001),(304,1121520015763841193),(305,136904567349449),(306,102266259734690),(308,37782843027614933805760577),(310,37480722248663321505382449),(311,307041168638461097597651427356),(313,1603336999258267693),(314,1153060604975915181),(315,105016045478050),(321,918838238302544004),(322,76170886956420411942215844),(331,15681344921747711213615),(332,1121520015696535624),(333,100067437764742),(334,57733181517058012800630920),(340,175926222905385),(341,402911936165812396683125696196599705812996),(345,14610298723676822274079),(355,77378373722796522057474193),(358,1657393387718156329),(360,9076811512392852299977),(367,1396163716931960851),(371,115462211084421),(373,837769598330101906),(375,13134568224770388041779),(387,103366039601204),(398,104465886920854),(402,2892057),(404,1396149423549374486),(405,846776246755074181),(406,126035017979635242799349786),(407,9076847541189870796937),(409,1121495822816559236),(411,8412661163496614076548),(419,8412580074510306770999),(429,1711436584051908637),(430,4612235513111626752041),(431,307041168527758110209454997532),(433,869298643609600157),(435,1121520017240039496),(436,1139514621721690274),(437,626466576767606675387157069981),(440,139101174472756),(441,1950072384023330824),(444,47832447131673),(447,1603336997244936233),(448,7084410015749225414812),(449,9798992004),(457,9076811512392852299911),(464,25635971103),(468,12886466742),(469,11806479192865823432745),(470,4612140929822199373853),(471,12819284141),(473,109962437779496),(474,136904298406012),(477,125908511432852),(478,5838921759),(480,869299743725363377),(488,1121518367436030152),(492,1139534415212847257),(495,136904567234743),(498,1031423831812808851),(499,2932803),(500,887298196832829572),(501,896305396087570564),(502,9445872513898734305481),(503,9076811512392852275335),(505,712777),(506,3210003715043230949396),(507,1459208065542299652),(508,1459221259950268420),(510,9335097462319832735945),(515,981897979001733253),(516,8707894651364148945029),(518,1026932878649892996),(523,47833654960135),(527,12027664488512367419398),(531,999917328669024391),(532,114912388505734),(533,117661570228358),(536,99143871148963304418385990),(537,968384433085481113),(539,6652877960071084024494451570294788),(545,389300641610713888257781824311457378181142),(550,41875387953297746902003608734978605221),(555,15053020595190753755202),(557,9076766467042205769783),(559,34088551858198),(560,932334193106534532),(562,197370726621249),(563,1603389776017661993),(564,32946955232168386186657838),(565,119860593524899),(566,391848905400557593),(567,1013402835159777425),(569,14021110831815758454861),(574,68726255304769),(577,941346890590560388),(579,1153060609539670164),(582,905323041642455173),(583,130302598054029),(584,7895909108658213396501),(587,175926223011871),(589,47834058006576),(598,71939388270291888180371598),(614,1013429776953229513),(617,8560302670631463428232),(627,8449478085502700003490),(628,15385134050510213914643),(629,9076816019291618295955),(632,83019638169673),(637,139103321653272),(640,27716673606),(642,1012738318503120915942388940804),(643,10939998260),(648,122060220711062),(651,1013428127551529110),(655,1891562427138105370),(657,9298167931629485654164),(658,27717525629),(670,262472305979671133941301526556),(671,1567320846489067548),(673,103366241058963),(675,495226796502223160088556781700),(676,9445746396616157536401),(679,9445872513898667016349),(683,77680605177702377904586888),(688,633901773121827541579378098328),(692,15034212566),(694,125357748822163),(697,846835615589688247499975024665),(710,9445746397714662875296),(714,1868003),(716,1878082416863387708),(720,1603350193599184932),(733,3210062261838185570326),(742,37782953658532082238308398),(743,8389320777),(747,720660063086321799),(748,1958062),(749,936859236566360199),(750,9932873797),(757,1031445275041407124),(758,138550613057660),(759,37480722248663321169739820),(762,130307430383788),(763,138554371571884),(764,1958094),(765,1121500773102297238),(777,1544801748974714930),(785,124806717800596),(805,68726725001276),(825,136904097587398),(835,123708548292741),(836,7379260619023351881753),(837,1769950938648330244),(838,1787965337157812228),(839,64985740238497216365363254),(840,1769972931565568044),(841,1823994134176776196),(842,1842008532686258180),(843,99516071092357),(844,14352044320389790793794),(845,15385147558008749203476),(846,7248552016),(847,391853303446970390),(848,84633071946762460648939545),(849,176478864670768),(850,1860016886029533206),(851,1135030266232430748),(852,9998612718994336612418),(853,3350799),(854,3481873),(855,13023761630398553096200),(856,196819158556719),(857,16913375373),(858,2629943),(861,3449113),(863,3514649),(864,3547417),(865,136904097587350),(866,3350811),(867,3547421),(868,307041169708493862060008423452),(869,3547423),(870,51509734935509093791522631834990166022),(871,6198813155830516449320),(872,1013402835159793809),(874,3252519),(876,3350823),(879,563017030140821581),(880,3481897),(882,3547433),(883,14499618272979467206722),(884,1783483730447679532),(885,14794766178158820032578),(886,1819512527466643500),(887,1842030525603495980),(888,14942340130748496445506),(890,123615026459538941398024208),(892,2213848007114865426452),(893,3121461),(896,14056905428455328612372),(897,1400645875143065608),(899,69952773394358380187960934883754450966),(902,562997785868419103),(903,1878068121400131634),(904,1711436585125814331),(905,262462633466165444101101944862),(907,140754200338633),(913,3547457),(914,3252549),(916,7261365111017482284250844644098092),(917,1153060607592603709),(918,3318085),(921,3318087),(922,3318109),(923,68916188124400893555818644),(924,1491011),(925,10920801284648174125081),(926,3481929),(927,3514697),(929,76472860093842898354847876),(930,7181353014),(931,14610298737421724516418),(932,756685010740740136),(933,76170886956420412210725060),(935,115462211051653),(937,436896997912944648),(939,3449175),(941,3514711),(943,74356280534699279129976981),(944,1067476821644779680),(945,307041169708493860410606764060),(946,963850593599782998),(947,819735405523927094),(952,3514721),(953,7896021699202881994838),(956,3416421),(957,3449189),(958,3481957),(961,1121522215256924358),(963,3449191),(964,3481959),(967,307042076661112988414421516332),(968,202316918300749),(969,1008886589873487968),(972,9445746396616157946057),(973,3481969),(974,55529699729446),(976,4612140922126289051665),(977,1860053722890649650),(978,563009331411722288),(979,76171514145718916993065096),(980,7674750865950549016711),(981,15237834854883752861766),(982,1540278906014588953),(983,1032519373351505834276999733268),(985,25569361968),(986,126035128867287808038314025),(991,3137893),(992,1032472520945181810018459394054),(999,562985691576197168),(1001,176478126530639),(1002,1134992872366907445),(1004,562997786338320409),(1007,2547750),(1008,51177427936563469212387987540404125700),(1014,202315508604967),(1019,118210789040263),(1022,2693539900480882352136),(1025,968374537145360519),(1026,51177427936563469212387985891740778502),(1032,87971467567254),(1036,110513066672275),(1037,1153027618217369701),(1039,436899746289319944),(1043,120959769223302),(1049,515044718533180521813973803150),(1052,15906668685),(1055,609131486839280785675740586009),(1059,4362526761),(1065,15385147562956551528489),(1068,1121514518138241171),(1070,139104932921569),(1071,21542830128),(1072,23624032353),(1073,136354073264332),(1074,8117382633035467374724),(1075,13209336984136403501128),(1076,4612235513113841639501),(1077,563005483121025065),(1078,940902440125533548230730555457),(1079,7268841412844082880644),(1080,9482513769126442344500),(1082,59377990426672),(1084,75264044851100023598153878),(1086,1117003217700716560),(1087,1715930838434717769),(1088,138003139313814),(1089,86321931657268),(1090,59485102989456423724620065657267273772),(1091,163284255170601),(1092,9150490364358582894632),(1094,819738705199775877),(1095,118209782145156),(1096,1013431975908974737),(1100,1116993323170717828),(1106,436899745752383536),(1109,8560226109437798326405),(1110,549492487027695647),(1111,810733705035423879),(1112,563005482785480745),(1113,13423403151),(1114,4612122911576070422557),(1115,8043748803320638677191),(1116,1135044010328981687),(1117,8412724226537056411780),(1118,292764215570407432),(1119,103366240968851),(1120,175926222970897),(1122,1031424932129874068),(1123,11437373174605322534943),(1129,3579082721599223398408),(1133,125909182669001),(1139,562985691710455856),(1143,529893347551058141458824036383),(1145,562997785868541983),(1147,1603350193599062057),(1149,9445872513899271258316),(1150,9076816020391130185906),(1151,1153060608130424980),(1152,76472859994752709356159124),(1154,136349240836228),(1156,99516809379987),(1161,3456759796463128546018536984818365511252484100),(1167,1062975421309026341),(1172,2150098843603716468584700197396484),(1176,8302034753246343700625),(1180,1135044010664796361),(1182,15054128499942419603522),(1184,1441187618913443871),(1185,188022327492681),(1186,188022327492687),(1187,76473782579684604398510133),(1188,824242854582845526),(1189,1107989974220185750),(1190,67074370494502),(1191,4612163455518058668085),(1192,25636610110),(1193,210015109963807),(1194,227054990204990),(1195,3984951627468455092260),(1196,7895895594564756512854),(1197,391851652166107156),(1198,391851652166107144),(1199,47833118335001),(1200,3383639),(1201,109957673050179),(1202,968374537346662550),(1203,3383607),(1204,2287643984011888607240),(1205,2287643992258225815572),(1206,3416445),(1207,209463475404873),(1208,1878069772278267964),(1209,563009333559525467),(1210,563017030409396301),(1211,3210102802481504526356),(1212,47830433693715),(1213,194067963502614),(1214,188022327238678),(1215,140754468380829),(1216,391842307055493139),(1217,1396149973036736534),(1218,391851654179627039),(1219,3383679),(1220,3137917),(1221,563003283896442909),(1222,454893802491289622),(1223,115462211281029),(1224,195729983045699),(1225,3121521),(1226,563017030879117392),(1227,11363757328498918924313),(1228,11363487112521276694553),(1229,11363568183911840456729),(1230,1540278906014392345),(1231,1157562001754161216),(1232,24025800774),(1233,120960373399705),(1234,3121473),(1235,869283249036984350),(1236,436899747228958790),(1237,3137889),(1238,6510215230),(1239,64987179143083960426365063),(1240,1108009217821368521),(1241,26296534923593984560586772),(1242,140754200109225),(1243,1153021564997255208),(1244,1049444273005002792),(1245,1049422282772512792),(1246,8707894651363880632489),(1247,74357387370869999881363542),(1248,21542740048),(1249,7895967656007152246870),(1250,235851754471504),(1251,210562987032656),(1252,14942159953224739758086),(1253,3129427),(1254,210029672849478),(1255,123709152665801),(1256,210014908719159),(1257,68723839197225),(1258,869283249036443676),(1259,563017030409093158),(1260,84122639171612),(1261,135802303979668),(1262,869296994543542434),(1263,112713432014996),(1264,3129395),(1265,756688860037414952),(1266,876592),(1267,436889300727365670),(1268,16712007863),(1269,136902688039081),(1270,306287364843642956155075181799184739409945),(1271,20871856190),(1272,53332488675350),(1273,9482639885309171630216),(1274,27649646672),(1275,262470492037476332793191841836),(1276,17181909207),(1278,9076622340864785694855),(1279,17181909175),(1280,454892702644117542),(1281,12617949331),(1282,896315842521899142),(1283,1153060607593316540),(1284,136905708085417),(1285,7933005284632488460420),(1286,9445872513898734166197),(1287,14765711508),(1288,109963310866579),(1289,262470492037476336092465086468),(1290,8228238763155584000133),(1291,139102315061396),(1292,1139536063540666525),(1293,53330676531217),(1294,15089828501747556081668),(1295,8194355942810861777645007886712854),(1296,1540281106178498585),(1297,3416373),(1298,436896997980028950),(1299,1031445274437066899),(1300,68723839205407),(1301,136354474942537),(1302,869298643609600052),(1303,7895931627206777421888),(1305,725163659088871452),(1306,139101174259764),(1307,15385071001762416197637),(1308,3383655),(1309,1837510434241421316),(1310,25636331582),(1311,116010759012502),(1312,8389263408),(1313,5369217072),(1314,1008928926104912016),(1315,756688860038086696),(1316,67074571862047),(1317,391848905400557590),(1318,968358042658701342),(1319,689133764974657566),(1320,6678523076788779524188),(1321,20771337609745775394498664061647290372),(1322,554626155029547350045281919001),(1323,1391642524783001622),(1324,18135916674785816262918164),(1325,37783433305389451108917273),(1326,3121509),(1327,1391681012522254396),(1328,37783433282875301464145940),(1329,3726535069854014447636),(1330,1711436584387518493),(1331,70126147164347283568476294),(1332,905329638242435217),(1333,135254830145686),(1334,309521886043794948979329105940),(1335,14499438108649850052614),(1336,3579082725447514112020),(1337,226503757905980),(1338,35738154885158),(1339,563000535318757431),(1340,18135842865286575351300104),(1341,761196308493181061),(1342,110513066680453),(1343,13577366643733887983633),(1344,1044961022799585444),(1345,1333088032106160135),(1346,684582881716527128),(1347,1612464595237609519),(1348,3137879),(1349,1711436585125765173),(1350,67074370494505),(1351,3449161),(1352,436893149219553288),(1353,3579082725450735730696),(1354,436893149219569672),(1355,74356870952116167113105461),(1356,5608359667802369736728),(1357,684594975807307799),(1358,1153060606586691772),(1359,262463237744544753136515039236),(1360,9298203974172413624516),(1361,9298226493818341236872),(1362,563017030140919868),(1363,3449129),(1364,1661854653530554376),(1365,4612235510914415722556),(1366,1387141674270367780),(1367,563003285909807135),(1368,100617461989524),(1369,9149976913864391204889),(1370,175926222970928),(1371,1396149973036736550),(1372,549492487027613727),(1373,4612122918174146879519),(1374,3210102794234831880214),(1375,1396151622304178214),(1376,9335160511064878801074),(1377,208915598639164),(1378,562980193346830367),(1379,209463475404880),(1380,1026920778988101686),(1381,1139534415212519558),(1382,2398355985748044693524),(1383,193520556802121),(1384,29319144665577230682103833),(1385,4612235516959917588540),(1386,4612235516959917514800),(1387,16980025501),(1388,391851652568784904),(1389,68726255222832),(1390,3578997139463481761797),(1391,517249969381982002508687944186045084901422),(1392,118210654445701),(1393,1261090913690918937),(1394,23623114769),(1396,12101455965657785245721),(1397,1711436586065436741),(1398,103366375415972),(1399,3547447),(1400,4161200166),(1401,4612077861835095908377),(1402,12101501001654193168409),(1403,3547445),(1404,1139534413736198301),(1405,139103322128580),(1406,1477234008990990404),(1407,968377283910877236),(1408,1711436585126035539),(1409,1878069770868981828),(1410,616558824511748983465947177015),(1411,6510092305),(1412,486442092244369425),(1413,2213857015963387609108),(1414,391853303446970393),(1415,7139670653093562221772285350887468),(1416,99517749108884),(1417,2951807853050911178760),(1418,9335083936124767641736),(1419,197366699712534),(1420,109960827248721),(1421,139104932602039),(1422,756683907134595081),(1423,11437260579116140453913),(1424,292766964684939284),(1425,1771072098453726347272),(1426,391851654179504153),(1427,2398346971949840908296),(1428,2398346971949840908308),(1429,2398355979149095649300),(1430,563017030140698653),(1431,100061396803607),(1432,1002816059322052934992117514246),(1433,1396146124611723286),(1434,14094073949),(1435,14093623317),(1436,100059920719926),(1437,37782916652444047657738260),(1438,27649646684),(1439,1139548160517578940),(1440,563000534983172127),(1441,15237402456538739040278),(1442,226507784724509),(1443,1261037034399662085),(1444,62870636653085369849487502),(1445,15385147558008749203492),(1446,15790975927630359339028),(1447,900767759061950487),(1448,1107986123713929267),(1449,125908846542981),(1450,562980193548099609),(1451,14647043593583743614985),(1452,29319845686888028388532241),(1453,92368640942129),(1454,554659404659050867546205044872),(1455,905311496569036933),(1456,16979828883),(1457,11437274089915827929119),(1458,68725986730013),(1459,563005484932980767),(1460,562985691240636436),(1461,562980193548156959),(1462,1711436586065240109),(1463,905316444572688532),(1464,1441187618913329169),(1465,7084252354570109820981),(1466,123622995624126564679229460),(1467,8389492784),(1468,67077457436713),(1469,2398355982998929981462),(1470,563005482315620381),(1471,14765162565),(1472,44734867466663405753434129),(1473,1008859098927800343),(1474,14430011540),(1475,1441220604597764125),(1476,55530035355679),(1477,1860034479759302687),(1478,9298280535364602503316),(1479,1153058406689931318),(1480,163279154610184),(1481,10920801280799883444249),(1482,123709152592029),(1483,2150098845719631791801134525636612),(1484,77378373754332164943773841),(1485,9445872513349582291125),(1486,1477220814649696264),(1487,896299345753153591),(1488,14430011413),(1489,12886466733),(1490,117657945956485),(1491,136904298913985),(1492,68010010372119423368839315),(1493,135254360244374),(1494,1117010917370028164),(1495,1153058405080047668),(1496,20771337609745775726571586984662646828),(1497,136904298733751),(1498,136905708314825),(1499,391843406701338644),(1500,136904768757953),(1501,1107994922022486151),(1502,8043748802220925706402),(1503,59380205142064),(1504,68726255124518),(1505,824258248953725061),(1506,7785350250207089180806),(1507,2941050),(1508,68724174807081),(1509,14906410421716555120693),(1510,91819959591047),(1511,68726255222822),(1512,9187343340453273714836),(1513,1121520016971981000),(1514,9445872500153832251552),(1515,59380406288420),(1516,77378373722804218773110941),(1517,14942250052158476574726),(1518,99517749035161),(1519,35737684926493),(1520,67076987740207),(1521,1711436586065633340),(1522,1121531562179428477),(1523,87971199107205),(1524,115458989695109),(1525,135800424702085),(1526,24696717357),(1527,103366241173657),(1528,9445872497404247711892),(1529,7932987261437885997188),(1530,626467786025530756280291500194),(1531,1153060608667295932),(1532,153933305790469),(1533,9335174003719268466836),(1534,115461875736729),(1535,574473094121388434720839237764),(1536,7121298999746992775313),(1537,118210654806169),(1538,1540278906215669779),(1539,1013430327111630998),(1540,123705931047065),(1541,196818420441126),(1542,105565935607982),(1543,563000535318757407),(1544,1135012671898640540),(1545,125906229543045),(1546,7785431311701242953865),(1547,1107986125795221654),(1548,2629694),(1549,35738289143856),(1550,24025800742),(1551,30528992813382848521510932),(1552,117659959222405),(1553,35738289143849),(1554,1010273924621897149609019056194),(1555,35738154827807),(1556,936859236700323973),(1557,210030747377814),(1559,9187491980133040201889),(1560,563009331411771440),(1561,1819512527936544812),(1562,1441187618913386527),(1563,1107986125593821247),(1564,41875306786510853586609371674990493721),(1565,900805692213436469),(1566,16643711031),(1567,47834259185695),(1568,4501397412237050896409),(1569,9076662876011016405140),(1570,127558718234757),(1571,1049454175321366676),(1572,1134986279256465449),(1574,900799095143538729),(1575,2940990),(1576,47833655263270),(1577,209461327659049),(1578,139103322128532),(1579,1139516821281816738),(1580,105562780344361),(1581,562985691576139807),(1582,1153060608466002139),(1583,210015110045727),(1584,936859236566106183),(1585,9297978754048064987190),(1586,9298059818841827450941),(1587,22951944259),(1588,963869838073323654),(1589,125355601207437),(1590,140754200363223),(1591,140754200363191),(1592,16712007895),(1593,1013398987137556628),(1594,27716411423),(1595,77380587633867778487451858),(1596,15034212557),(1597,47832447000583),(1598,4612140914978658222100),(1599,53331683106847),(1600,1153060608666992797),(1601,136343133036567),(1602,76473708738658527365038268),(1603,196819158753353),(1604,193528878342224),(1605,125908846616709),(1606,103366241173637),(1607,9335065917328211648672),(1608,983027764680737519795907567641),(1609,4612172457769041362985),(1610,3579082725450735714312),(1611,87971467567240),(1612,9445872512250003554485),(1613,118209782268051),(1614,869296994543485073),(1615,14647012062339038109700),(1616,196819359817769),(1617,15053020599039849799746),(1618,5903647235698736742416),(1619,3129435),(1620,76472970796826987681177772),(1621,68723839246367),(1622,229256563826756),(1623,4612172457769041207325),(1624,1396146124611641369),(1625,1261030437598470149),(1626,1720545485649076249),(1627,175926223011881),(1628,24696938544),(1629,196819360079945),(1630,3023129),(1631,1117003218305556617),(1632,28991823952),(1633,4501284790907399471112),(1634,24698003536),(1635,68725987049534),(1636,130307430523052),(1637,1396163717401862163),(1638,1396149973036507155),(1639,77380587498728999716487330),(1640,193520556793885),(1641,15054128489496454905885),(1642,11363757328498919055401),(1643,105557411749943),(1644,120960373399709),(1645,139102315258013),(1646,1724912744223948822),(1648,25636036639),(1649,7674777890300112208007),(1650,16643514423),(1651,8597128604234179584148),(1652,6510215216),(1653,29319661219451688064376857),(1654,139102315454665),(1655,16643530815),(1656,14765432965),(1657,25636069407),(1658,84627611602420354080899078),(1659,8302016732800520552512),(1660,208924121587772),(1661,208915598712892),(1662,76171477229694629965070496),(1663,208915598762076),(1664,120960708944029),(1665,1585326998728441905),(1666,188022327025683),(1667,208915598712924),(1668,210014908588079),(1669,66498852615649448935235592),(1670,2804229396311583113222),(1671,6088105614258915713032),(1672,24025980966),(1673,9335061425821332537372),(1674,5571353603409503920153),(1675,1139516820879220884),(1676,195720318328900),(1677,210029672849430),(1678,119696643127111071534956573),(1679,968374535937269895),(1680,3129451),(1681,4612172462718990975005),(1682,25636118587),(1683,7220842382678651786947532222218276),(1684,1031445275376517253),(1685,120960708026389),(1686,1135044009725001825),(1687,108312969494662),(1688,1333088032240345093),(1689,11437373169107630104601),(1690,968378385771700374),(1691,1265537886321950728),(1692,1771072098453726330888),(1693,3129443),(1694,1010196854899879905402200621122),(1695,11437229051169768464409),(1696,8560050427264512827447),(1697,616563056600947145166629912669),(1698,12064648055249806393410),(1699,1044945627757215825),(1700,436899743067717640),(1701,14905446628855839596585),(1702,14765301893),(1703,70126147137333933349601433),(1704,2398355982998930006024),(1705,9150584977888808198276),(1706,968389382095954055),(1707,210560839303228),(1708,67074571878460),(1709,549474892828336157),(1710,7748142939086975578280643652861996),(1711,4612140935322240884772),(1712,3383358),(1713,4362584112),(1714,1013429776953188487),(1715,7785390790851347792020),(1716,227053513662486),(1717,238045945315336),(1718,27716411433),(1719,106115154288692),(1720,139104865722574),(1721,11363757335096324431892),(1722,26296830094016060927975446),(1723,7379260619023351980057),(1724,1026936177184374916),(1725,815239503753126021),(1726,136343804436535),(1727,1008890439170834528),(1728,74357129229057802105979026),(1729,8412697197792869286036),(1730,1265541735216627734),(1731,6510313534),(1732,14429167637),(1733,1441220604597878837),(1734,7637744768020833730696),(1735,1400633229484130312),(1736,1771072099553237975048),(1737,68916667843341699014639769),(1738,23624130657),(1739,1603411766250586180),(1740,193522435891229),(1741,9335174010317412245661),(1742,436893145997950984),(1743,436889298781020180),(1744,62569032400989367489888392),(1745,99515801780252),(1746,106113879220276),(1747,1333101226581344292),(1748,9298280545261885071561),(1749,2398346975800010866710),(1750,202866405638224),(1751,118210990350469),(1752,3726548576804404535316),(1753,41875225674210250540883216700263170182),(1754,8560226109437932347527),(1755,3129469),(1756,1044949476249747589),(1757,391848905400516633),(1758,4362469407),(1759,4362412063),(1760,100059920646185),(1761,2398355982998930006038),(1762,68723839320112),(1763,13154820243),(1764,93095184136492409348857876),(1765,4612235516962333753385),(1766,8389435433),(1767,1135007168433930281),(1768,1135032462637187113),(1769,9187478466033005797508),(1770,8188076124),(1771,55529699729449),(1772,117653516066857),(1773,1067478469435760772),(1774,117651435364375),(1775,563005482785480740),(1776,139104933036225),(1777,9187586551876387045462),(1778,1121523865329508509),(1779,10551830374376292950030),(1780,1396151622304153647),(1781,235846922043400),(1782,421967748591690496340042742049644080152580),(1784,1612482187222589519),(1785,83568722632728),(1786,76472970819343336886149289),(1787,262464748901864311817639362599),(1788,14429757573),(1789,563017030879158301),(1790,436889300391936048),(1791,87971198992517),(1792,122060220711091),(1793,68726725247056),(1794,53881573171255),(1795,139104933036257),(1796,1121518367771648162),(1797,139104932864183),(1798,139103322013844),(1799,64987400661665223802011784),(1800,103366241026201),(1801,10537312390),(1802,968374535937269908),(1803,1459208065542299657),(1804,436896997980053512),(1805,53332488618046),(1806,9076622340863711936647),(1807,188024743452694),(1808,436899747228958742),(1809,563003285909954620),(1810,9113718503640625643673),(1811,968374535467376775),(1812,7342560826347343609896),(1813,1657384043010334737),(1814,436899747228794902),(1815,486442092244508689),(1816,968383883329609862),(1817,9076766473647127969926),(1818,1013416029299310728),(1819,196819158687817),(1820,25636118559),(1821,53332488618032),(1822,968361891083649159),(1823,193520556695625),(1824,136904768520340),(1825,87971199090823),(1826,9482495752528909729927),(1827,122060220457095),(1828,1441187618577784849),(1829,4612122918174616682518),(1830,4612172460519632535612),(1831,122060220211335),(1832,8412530547011919970436),(1833,815243901531111464),(1834,1153058405079498792),(1836,24697512044),(1837,139104932782273),(1838,53881908805654),(1839,1153060609539449013),(1840,25703579728),(1841,8188166224),(1842,14765670469),(1843,14765711556),(1844,9297861653862831333392),(1845,125908847050953),(1846,47834058006536),(1847,86441627476100410050322454),(1848,1116978477884252253),(1849,195720318328868),(1850,436899197472710678),(1851,563003285842878486),(1852,563003284903239740),(1853,2398261396959851085832),(1854,1261055728110739476),(1855,14765670533),(1856,562980192071663638),(1857,887312492832915590),(1858,10330568524685056909337),(1859,14906410421716555046953),(1860,8560226109437932544153),(1861,9335174025162362724533),(1862,9187239740612098310168),(1863,120959769223301),(1864,8302025743298712903840),(1865,936859236700397701),(1866,3383421),(1867,70126147096801536703266948),(1868,11363757328497979400217),(1869,196819158425641),(1870,1153060609606557853),(1871,16980582625),(1872,125908175888532),(1873,100616656429108),(1874,1950091627557437460),(1875,1932078327082991638),(1876,1108009218089869462),(1877,2924853),(1878,16577495188),(1879,1108003719927685270),(1880,1013416029299327124),(1881,154487893975119),(1882,3579082717203190243353),(1883,139102650605716),(1884,14094540948),(1885,2531453),(1886,436899746758975519),(1887,8560050433308336906277),(1888,14647012049144898576388),(1889,2398355985748178911254),(1890,2941237),(1891,1441187619047546897),(1892,968384433085546649),(1893,210015110045751),(1894,1024067),(1895,824242854582861956),(1896,986396082614501511),(1897,135254830145734),(1898,1108007568553951367),(1899,130307430326444),(1900,1441187618577842207),(1901,136904097587335),(1902,2287643990609361059862),(1903,120960708747417),(1904,1108003719927357575),(1905,486444291670540356),(1906,262470492037476332793527459884),(1907,1139547610292166804),(1908,169881324937257),(1910,1387141674270367764),(1911,8560081976655523029127),(1912,1062975421308903557),(1913,139102650998985),(1914,139102315061401),(1915,139102650605721),(1916,1153060607593439420),(1917,1112516666678911140),(1918,138003609215111),(1919,125908846977172),(1920,1031445274437263513),(1921,14765236371),(1922,1720563079982604313),(1923,125907571474579),(1924,14698127508),(1925,1139547610292166844),(1926,140754468610253),(1927,17181909203),(1928,1396151622304153622),(1929,1396151622304178198),(1930,11437373174605322559513),(1931,202315038990353),(1932,100617461989533),(1933,138554371571901),(1934,932334193576419462),(1935,1108007568822427783),(1936,8228180212511533465736),(1937,64987400661665223802036359),(1938,2695489),(1939,16644489303),(1941,196818420441139),(1942,869283245211238424),(1943,120960708944025),(1944,125908847091913),(1945,1108007568822427798),(1946,84122706968709),(1947,122060220588185),(1948,125907571515539),(1949,123709488210121),(1950,905324141154082951),(1951,8389402716),(1952,77380587633858430155210914),(1953,1261030437329993745),(1954,135802840621203),(1956,4612240021110173220910),(1957,104465886683271),(1958,130872934979979741818593305),(1959,8188076112),(1960,23623114829),(1961,53330676277265),(1962,1013431426019033128),(1963,14020390286112150470763),(1964,6510272585),(1965,1139534415212748953),(1966,136904567087273),(1967,116010624778388),(1968,1135044010329170112),(1969,562985691710455849),(1970,123160269398222),(1971,140754200338601),(1972,74357203052068943492169878),(1973,120960373203097),(1974,1121523862712123545),(1975,905323042246492313),(1976,905329640121639065),(1977,69218419633349396719222920),(1978,1612342547567656967),(1979,15385575404921151725609),(1980,963880277930328145),(1981,8412679160296561352741),(1982,138550612819992),(1983,7139715221655244070559828821950492),(1984,4362567711),(1985,6778503206),(1986,262460819745340580137078677510),(1987,812186593374775197870089355313),(1988,1013431975908999325),(1989,14765432979),(1990,262470492037476332790507159556),(1991,24025391142),(1992,963853893275656326),(1993,11363649242107862130708),(1994,8154384229017440518280),(1995,13577812523738041229360),(1996,1472735356159115308),(1997,968389931113570457),(1998,139104932864215),(1999,2398346975799809400854),(2000,120959769190533),(2001,11806479192864413949969),(2002,990906280721301637),(2003,3209981195944106106905),(2004,983009019209995691254937231378),(2005,87971199082632),(2006,1013416029299212421),(2007,1387137825576951828),(2008,2398355985748178935828),(2009,14647106643980540108804),(2010,202318528946224),(2011,2150158270771006118245676999884844),(2012,454893802491346985),(2013,106113409425558),(2014,15090976931199420915716),(2015,118207768846472),(2016,1261037035473543173),(2017,968374535937269896),(2018,100617461989529),(2019,139103322169540),(2020,14765711493),(2021,139103322169477),(2022,1333088032106160145),(2023,15089914069593136472110),(2024,3726535069304258691113),(2025,2398355982999265452057),(2026,4612077870081903075364),(2027,262463237560108839246212947972),(2028,135802303979684),(2029,10920801280799883427865),(2030,7600959387707968512150),(2031,130868618288730361684992008),(2032,869283245211238428),(2033,486444288784637993),(2034,563005482449936425),(2035,68723839303735),(2036,9076667379610442629270),(2037,436893148682616849),(2038,210564866154556),(2039,11363487112520941248532),(2040,25636085819),(2041,1783483730447704105),(2042,11363433064927097757716),(2043,196817279442985),(2044,76167972019532010070442038),(2045,68723839262749),(2046,869283249036984348),(2047,136354543149262),(2048,436893148682518559),(2049,292766964819337236),(2050,963839045505916981),(2051,981897982156013608),(2052,14020088505352482988085),(2053,35738154770463),(2054,1139547610023682263),(2055,9298023796647515365416),(2056,9334867748498441519252),(2057,195719848296484),(2058,725163654659670032),(2059,940927521757171778295085572116),(2060,27717460055),(2061,8301899612812734611484),(2062,1013398437112578076),(2063,1031427681043259561),(2064,869299743725289634),(2065,1153045214564819145),(2066,6494042136800291659911),(2067,477901076671890490673880834183),(2068,114859316620756203868667949),(2069,14631420108),(2070,1112516666678870180),(2071,68723839303711),(2072,1107986125795016852),(2074,905329639316234393),(2075,2809894),(2076,74356059173768746019111074),(2077,74961075454363176883257360),(2078,77379554481081215631360206),(2079,8265109703064537825376),(2080,202317387636773),(2082,226506643906596),(2083,32039855025575894636969988),(2084,53332153065494),(2085,3579082729299630088217),(2086,196819158491183),(2087,1139547610023534761),(2088,6510157886),(2089,454896551404675113),(2090,136349106315345),(2091,14906410421716555063325),(2092,8560253131035562279046),(2093,1135017065582436439),(2094,2150158273491163044391430960373764),(2095,67074571862071),(2096,195724143591525),(2097,74356280534697629862477956),(2098,9298185939429985140790),(2099,684615867199520792),(2100,136905708314793),(2101,193520556802065),(2102,23019839638),(2103,138555176222816),(2104,1153058410315161769),(2105,819690869933645853),(2106,11363937476332505939988),(2107,9445854487402173464648),(2109,68010121075103512023670824),(2110,202316649463825),(2111,175926223028241),(2112,35738289143825),(2113,27649736784),(2114,2398324456700751585302),(2115,262462935697602330610704375814),(2116,10537312308),(2117,77380587498735597725696160),(2118,235851083300934),(2119,3383463),(2120,9187527987482803634230),(2121,9445872506202488275101),(2122,123617277219031559224901678),(2123,233652731060272),(2124,1607818055877165076),(2125,1153058410315161801),(2126,1720510309868027955),(2127,1391626030229389320),(2128,851279296895164548),(2129,8560158547195238596744),(2130,3383334),(2131,136345280520215),(2132,3121277),(2133,2213847999418284015624),(2134,34088551882793),(2135,1261055727171215367),(2136,16711950460),(2138,3431418694817707868166),(2139,391848905400557599),(2140,75263934125553948018868278),(2141,11363433067675876753413),(2142,210030746386470),(2143,1842030526073356337),(2144,1116928445742751764),(2145,1819512527936528437),(2146,122105418783588137755312148),(2147,7139670653092602819918924917817348),(2148,1139547611433074913),(2149,9445872501804106473676),(2150,1139532215585407016),(2151,9298127371192272715900),(2152,123709756448921),(2153,436893145997950996),(2154,3579060207449779937300),(2155,16912449632),(2156,1044961022799741061),(2157,262472608100405034158728986628),(2158,1819630178432196661),(2159,436899743067717652),(2160,1139548711078707401),(2161,1819630178432196668),(2162,14905446628856040898589),(2163,1000348642941646050462498267156),(2164,1026935627428962436),(2165,107604728577300715888910341),(2166,1387141674538803220),(2167,871547570499917299766064627716),(2168,1116979029250982020),(2169,11807303351597028188180),(2170,10331293621817249603609),(2171,15975335260535250034708),(2172,1116978473051824149),(2173,125908712800453),(2174,74356870952060642312658969),(2175,139098757685269),(2176,819747495520755752),(2177,76170222706931845258715177),(2178,188022595969046),(2179,1396146124611772457),(2180,17614238568165740544017971682778382365),(2181,436889300391919657),(2182,11364311342172256772116),(2183,9335183030162929844424),(2184,8264843959344669630517),(2185,100615851286673),(2186,900788649783205936),(2187,3726535066004918345753),(2188,1108003719927685143),(2189,9335079445721226248392),(2190,11363649245956488470569),(2191,55011880739633654969933878),(2192,1771072099553237975057),(2193,14765744324),(2194,16980336836),(2195,1117002668414541833),(2196,120958427103380),(2197,195726291075173),(2198,563003285842821180),(2199,3210003715043230982169),(2200,3210003713941840248852),(2201,3210003713942108708886),(2202,83567112019992),(2203,229259248238693),(2204,8560194570494699421841),(2205,139102650605702),(2206,8389435452),(2207,9187523501481603629142),(2208,454897650916302889),(2209,196271214993500),(2210,139103523217565),(2211,154487222591510),(2212,9445872501804441862304),(2213,36391186522030295863961056291794813060),(2214,9445746396615620960409),(2215,9445746397716005118153),(2216,6641530511650326749316),(2217,60451899227814768448708632),(2218,871541827770093105021299245060),(2221,981900731069595794),(2222,193520556679197),(2223,1585320400316342301),(2224,123151745474615),(2225,68010121084113462272213138),(2226,196819360079951),(2227,1441187617906696221),(2228,120959433679001),(2229,25636069431),(2230,8043721778971679006760),(2231,1062975420302393508),(2232,84122638991388),(2233,66497672316802844511502468),(2234,1031438677367398553),(2235,202317320953929),(2236,76473118411317472434397337),(2237,15089733919008555704326),(2238,8449545644995675234440),(2239,2150096367723601017846802868920326),(2240,1031448572972048548),(2241,68917036863802562450096260),(2242,8412616117054107451524),(2243,125908511432797),(2244,109964048392256),(2245,9298271529816292950212),(2246,2150098845719558013830939430526982),(2247,1044949476249731207),(2248,1441220604597706781),(2249,47832312782867),(2250,188022327025671),(2251,435607954788752551008007783661828038639622),(2252,227054989811719),(2253,202317387800621),(2254,123151745278007),(2256,110511187476613),(2257,7896071240446439505981),(2258,35737819324457),(2259,10940022939),(2260,14832058465),(2261,154485746229270),(2262,1153060607929049303),(2263,16980353230),(2264,139103322161238),(2265,436893148481249302),(2266,436893148011290649),(2267,609131486839600550595132842009),(2268,1724908897409687577),(2269,983009018693486863787871092757),(2270,995364241488183351),(2271,3579082704007037354001),(2272,37783433354932895636430868),(2273,37783433354930146722947097),(2274,623997043734042824877072941111),(2276,7708202052238606120988966946005021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696161 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2e33d81bd1035 0x113c25783f11dc5 0x1ffa3a6c09b1d12 0x11f4207874d1a82) (w 0x27ac2e285930bc2 0x268c2c28f6e90e7 0x964504801d0c32 0x27ac467880d20ee)) (q (w 0x193449c829910e6 0x217483748738532 0xa642e2857110e6 0x21ce15f8c3490bb) (w 0x26843c487c71b6d 0x164c2f0874d081e 0x267c31b8da911c6 0x21744008639209e))) (q (q (w 0xa6413085c50ae2 0x21762a291228e9b 0x2ef20cdc6750335 0x24224fdce090a8a) (w 0x1c8c24b4909820a 0x2b9e12c88ce9463 0x30b68e185e111c5 0x19cc4e7800f13f5)) (q (w 0x27ac42049cf89c2 0x3c547e9882a93f7 0x2bbc24b89fb0722 0xd3443687bd0e46) (w 0x40ac2638555139e 0x21b600e85510a8a 0x230a4fdc5e71dc9 0x27ac3a6886d238a)))) (q (q (q (w 0xa64130864d06ce 0xb4c123486d8aaa 0x304413e80ad043a 0x13e47418909087a) (w 0x21b453e8a0508c2 0x19344f582610b8a 0x108c2638555001e 0x151481584a70532)) (q (w 0x30b441140ad8aa2 0x30bc056421d9186 0x75c3ed40ad8532 0xb5c78a8c3885a7) (w 0x1ef43918aef05a6 0x193410e834d1586 0x2944467443d8c7a 0x29dc52888e2894f))) (q (q (w 0xb94501833b094e 0x13cc230843d003a 0x1e0c6dc8099010e 0x27ac2e284510892) (w 0xe0a21ec52d001e 0x2b427284ed1156 0x40ac263843d0846 0x9842aa85510a8a)) (q (w 0xa642e289cf0e9a 0xafc56d40ad86ce 0xd3457390030fb6 0x13dc735821d01ce) (w 0xe0c7c584e5003a 0x18f40498099010e 0x10f620e9086843b 0x41945e78adb15a6))))) (q (q (q (q (w 0x18f432688cf1592 0x13948b144a791a2 0xffc46d8e6b08a6 0x232c63184a689db) (w 0x350441744a78c9a 0x87c2538fe706a6 0x230a253c2610b8a 0x87427684a7068e)) (q (w 0x3c2e289cf13d6 0x17146f2421d84c2 0x3b8c1f8885c868f 0x406c7c484af19ee) (w 0x238c2f0859316aa 0x377a253c1851186 0x2b9c5e78adb1d7e 0xd1c00e84a7069a))) (q (q (w 0x3c0c1c1808709da 0x3c056821d0d0e 0x17144f5874d04c2 0x40aa056c3670532) (w 0x154c0cd9023229e 0x15c4056906f0cea 0x114a056c29906ce 0x1f0c25787792256)) (q (w 0x178431e8db71cc6 0x17940f38bd6843b 0x190c6ea4299856e 0xd9e1058da6868f) (w 0x3902253c6190c6d 0x20f242ec3ff0b7e 0x39c4f1834d1366 0x21b61ef889310ba)))) (q (q (q (w 0x3a3a455c40120b1 0x27fc44949b38abe 0xdbe1b7801c939f 0x273a446c00d1119) (w 0x27e444e883d077a 0x278e87484f4939f 0x29f67aa90fb09e9 0x26c22c6c58d0ce5)) (q (w 0x117486549b18c52 0x19ec1de8e549823 0x30b65d98893107a 0xc12617c9c71b6d) (w 0x2ada0fbc1f706da 0x384400e4c3595de 0x1de411288a09873 0x226c3e189df171a))) (q (q (w 0x22741f88f591b6e 0x312e3268a0f09fa 0x227c40e85391ba9 0x46a444f4cdf8c7a) (w 0x227267bcc2d0c7a 0x1b043ab80050ae6 0x14bc3e587c51136 0x36dc44984bd0976)) (q (w 0x20f45aa8f4f1baa 0x42c08b87fb003a 0x18f466f8cf71896 0x30b444f864d1146) (w 0x36dc4c48d06800b 0x26262a58c10822f 0x22a2625d1b919c1 0x399a66fc0051cb6)))))) (q (q (q (q (q (w 0x35068d78cf7a1f6 0x30441ff8f591135 0x3c3c6764c11a24a 0x30448038f591136) (w 0x19dc616889f235e 0x144548cdf113a 0x186473588fa9823 0x226c45486350c2a)) (q (w 0x4bc4f84da79eb2 0xe7c4bd906a93e3 0x6e408e883d0fae 0x13cc222817102da) (w 0x1fec31c8f591136 0x11646d3852d13e2 0x224c66f889d1822 0x19dc616889f1636))) (q (q (w 0x3b926f2c0051152 0x9cc3388ca70f22 0x1de44c3879b05f2 0x1dac3b4876f15ee) (w 0x45b43eb906b0eea 0x291c04284230896 0xb5c451889701ce 0x3782231c49308c6)) (q (w 0x22842c984631d5a 0x27c43fd8de50e2e 0x3d6444d8da70a5a 0x397c00e8c2d113e) (w 0x227458d88930cee 0x116400288a919be 0x118e45380059822 0x3c8a608cc8d0039)))) (q (q (q (w 0x41042ce4c2d8842 0x1542144c8d8bca 0x22cc0528b49018a 0x1b3e08a86ce8853) (w 0x112422990d91c51 0xffc27a84e50c42 0x337e784907a9693 0x45b26a7c3ff1a9d)) (q (w 0x369e73f8e930a42 0x43343988493083d 0x341c64688a90d22 0x394a20fc52d1146) (w 0x16fc1dd844f00a2 0x381420f88a107fe 0xc6402685b5041e 0x1e5400e87cb15de))) (q (q (w 0x116c33887b10eee 0x10b41c88d69152e 0x47427084ff112a 0x229c23186291756) (w 0x2d6c6b1441f881e 0x223c41e8da7072e 0x18a45d584e1112a 0x116e45384630ce6)) (q (w 0x166c6b18e6f1a05 0x164c1dc883d113e 0x2284365881d07de 0x340472983f107f6) (w 0x283c27a8f310f96 0x19c438c8777003a 0x25ec6b48a97083e 0x47422d88932202))))) (q (q (q (q (w 0x103c45386291756 0x107e2708463112a 0x422212ac2550039 0x2254326900f069a) (w 0x4bc5e8889288b7 0x2d1a2cdc005023a 0x40bc41e45b596ae 0x22a4002845b112a)) (q (w 0x17ee2fd801c8d23 0x25ee25d85e71c99 0x20f25e8cce70c6d 0x1444a88a9155e) (w 0x2abe3488a0f0a5a 0x26a2172c2e50039 0x276c5e84d039c46 0x26a426d8d030676))) (q (q (w 0x26a600e889b082a 0x2f4631b85a71ca1 0x268c27e86190c4a 0x340e00e912919e2) (w 0x13f46788bd11ebd 0x2f4627b86250c32 0x14bc5524da7803a 0x2c0c3824de58c7e)) (q (w 0x2ff444983f1118e 0x294416a862505c2 0x14b44d4886d1142 0x7400288951a06) (w 0xec20e800890db 0x242968bd08013 0x7443687fb0b36 0x32ac0028895112e)))) (q (q (q (w 0x260028895107a 0x166e20a8b1d1625 0x1a4455780091139 0x4dc2dd40099152) (w 0x2bac25c84388b77 0x7b60f6801c8873 0x72175c2ed05d5 0xc2400e4305860a)) (q (w 0x1a464a5801c8613 0x721b0c3610039 0xc2c00e436d86da 0xc36186801c8617) (w 0x7208dc2ed0235 0x41400e40fd81fa 0x436086801c820b 0x7208cc1190039))) (q (q (w 0xb8400e41f183e2 0xc06180801c85c3 0x72181c3030039 0x7cc00e42e385c6) (w 0x7ee0fd801c83e7 0x8020fec2ed03f9 0xdf400e420185da 0xdee1bd801c86fb)) (q (w 0x72436c9a30039 0x1e9c00e48c795da 0x252e558801c8f4f 0x724d1cb9b0039) (w 0x300c00e49a997fa 0x9d613a801c94a3 0x72558cb110039 0x305c00e436986d2))))))) (q (q (q (q (q (q (w 0x2bb65cc801c95d7 0x72311c6230039 0x2f0c00e4b0399b6 0x2e6664c801c9623) (w 0x72432c8650039 0x34d400e4b9b98d2 0x2f4668b801c9787 0x722b6c56d0039)) (q (w 0x263c00e48199032 0x2ff6729801c931f 0x720a8c1510039 0x123400e487990f2) (w 0x300e680801c891b 0x7260bcda30039 0x3a0c00e4c699e02 0x2836506801c9933))) (q (q (w 0x721e0c3c10039 0x2fec00e40e581ca 0x336e7ad801c97f7 0x725eecbdd0039) (w 0xbb474b47378e6e 0x345e6d7801c9a03 0x72462c8c50039 0xf9400e4d359e5e)) (q (w 0x368e78c801c87cb 0x726d7cf6d0039 0x35ec00e42338466 0x25fe4bf801c9af7) (w 0x72508ca110039 0x3dc400e4a05940a 0x38167ec801c9bdf 0x72126c24d0039)))) (q (q (q (w 0x40c400e41098212 0x388e7b9801c9c23 0x72714d01f0039 0x240400e4c8f991e) (w 0x2fc65f8801c9203 0x724edc9db0039 0x40400e4e419d16 0x2b5e56b801c8203)) (q (w 0x725f7cbef0039 0x333c00e4e519cbe 0xe061768380999f 0x72729d0110039) (w 0x2c5400e4e259c4a 0x15861768560962b 0x720e9c1d30039 0x37d400e4e559de2))) (q (q (w 0x3116622801c9beb 0x7272bc2ed22a1 0xcdc00e4e5fa28a 0x39be7c5801c866f) (w 0x7205ec0bd0039 0xbb422643338666 0x339e673801c889b 0x72741c2ed2141)) (q (w 0x280c00e4dc79b8e 0x386070801c9407 0x3d5a273c4e70039 0x310c00e4e8985da) (w 0x1026204801c9887 0x2ffa533ca670039 0xbb401c4bff85da 0x3a2e1768ed08073))))) (q (q (q (q (w 0x72457c2ed115d 0x434400e4c139826 0x25964b2801c9d2f 0x722f6c5ed0039) (w 0xcac00e4ead9ebe 0x286650c801c8657 0x723afc75f0039 0x26fc00e46978d2e)) (q (w 0x3afe7e2801c937f 0x72768cf7d0039 0x359c00e47738ee6 0x150e2a1801c9acf) (w 0x720b4c1690039 0x461400e48bf917e 0x33c6678801c9dd7 0x7266cccd90039))) (q (q (w 0x7dc00e49099212 0x7de1768d4e803b 0x40aa176c59310cd 0x234a2a6c54d0aba) (w 0x441c494486780ee 0x8b2469c2d7062e 0x34fc42541c98392 0x1b361cc86cc845b)) (q (w 0x42ea494cd8f062d 0x2d544254d3f81e6 0xddc24882f89a9f 0xe644694ef18676) (w 0x234e0f081dd156e 0x2ade10583851299 0x177c55b8e5907a9 0x16e43038ef10cc6)))) (q (q (q (w 0x234c38487890f36 0x18546a789230cee 0xb5c0aa88f1123a 0x37740b04ab78416) (w 0x8b403b870b0d7e 0xb5c31985bf1216 0x353c491422d8416 0x2adc11686771a9f)) (q (w 0xbea116c21f1ef6 0x55430a8e9d0922 0x18d4116867705ae 0x212a116cd4f0cee) (w 0x234c39d4ab79896 0x1bdc37e89670dc2 0x246a116c20b045a 0x18f452d47178e2e))) (q (q (w 0x3fc5e687648e77 0x296e4a4816b063a 0xc8c5e682370435 0x2ecc490423782de) (w 0x8a48154d4f9232 0x24120e5c6790396 0x229a72cc0811d26 0x18941834ef1996e)) (q (w 0x32dc34d871a9e03 0x3aae7558e989e1f 0x602263c4c70999 0xafc47341818a4e) (w 0x14b467b44cd872e 0x18f422e84590caa 0x1f0c4b68cfb1266 0x1884750452792a2)))))) (q (q (q (q (q (w 0x114c02a8a0514ce 0xc5a533cdc70892 0x1acc8b747038e06 0x7ec08c804309f2) (w 0x16ba359cdc7120a 0x130c81d4f158c46 0xd0484a4f19895e 0x1cb470b8ee29e47)) (q (w 0x1cb62c985e10dda 0x79e1ab81e71bbd 0x346485a906b00f5 0x28e43bd87710092) (w 0x1edc3dd80eb15de 0x47040f487bd0f62 0x17847f28ddf17c6 0x19041a282d70b26))) (q (q (w 0x25ee29a897a8093 0x31ec824868d0e8e 0x55c1dd89211cee 0x24dc07380f301d6) (w 0xfd44904f299206 0x1ef432a852d1e62 0x24cc7948eed15ee 0x240c1a286410092)) (q (w 0x30943964049922a 0x346432b86ef08ea 0x15da396c5e103ce 0x195c7a48f29896a) (w 0x1cb449991870caa 0x245448189370092 0x1ef418b820f02be 0x259c3be86bf0ee2)))) (q (q (q (w 0x1bdc37e86ff15ee 0x36da024c2d71dda 0x24cc2cc872d8f86 0x248402480e70776) (w 0x5e46a24049922a 0x1e6c0d382ed0f22 0x1f143e386cb0f0e 0x240c49b86710f96)) (q (w 0x124c093839f1266 0x20d42b888551eca 0x166649089150776 0xd6442a81270091) (w 0x41ac6b687688093 0x112c4448e590fde 0x41468b8905084a 0x3bcc23f893f0092))) (q (q (w 0x13cc2968921122a 0x1adc4b38b1e8093 0x18c093888902b2 0x35166c78cb0963f) (w 0x18c0188b1f020a 0x127c225839f024e 0x1244318bbd10aa 0x245444580e709e6)) (q (w 0x1664024c5211242 0x11fc4314599906a 0x2b1c5324b1f8a42 0x3a3c8784d8f8a72) (w 0x43c74185b09e5f 0x3a0e27a84fd0c42 0x32425a9c10f16a5 0x1c6438e89610d76))))) (q (q (q (q (w 0xee48b38c329923 0x14c437887471922 0x27244bc4f478a6e 0x30cc37490af0d1a) (w 0x459c1548cb30716 0x3d1c3e98eb30772 0x33447a88d5c9393 0x1b0475989870eea)) (q (w 0x357615491670d6e 0x3ea2759c0e912f1 0x240c49b8c911aba 0x25b480b4c919d66) (w 0xc41f54d5d9446 0x13948b18449115e 0x39ac1ff84ed1dfe 0x1a1c41a44ed91b6))) (q (q (w 0x3cec5d44687920a 0x3f241c14ba98032 0x2ea65d484e11aaa 0x1bdc4b38cb110a9) (w 0x6406c801a9e8f 0x395c08d85170a22 0x3cec27086151cfe 0xf601e822481b3)) (q (w 0x52c75488b70a29 0x14aa45bc2d107de 0x145c8d3846b0aca 0x22dc30a814b07d2) (w 0x145c60380168297 0x1efc6db4017884a 0x76c499893f0b42 0x3b5c333846b860a)))) (q (q (q (w 0xfc40be82570662 0x1d0c1e7846a82fb 0x94c14f80b50382 0x1e6474884ad0bb2) (w 0x5f4295902b098e 0x5c286805100ae 0x13d408d83f10296 0x185430d86291cfe)) (q (w 0x2ea479884e1116e 0x364799414b9e76 0x35c28b801b0aca 0x52c79d80131cde) (w 0xfa40a1801681b3 0x3e8407f825b09ea 0x52e79d84e102aa 0x1d0c38c88c111d1))) (q (q (w 0x2d54658893f12ce 0x3a3c46a88550fde 0x204c28689310206 0x9543148f3b002e) (w 0x24145d4814b01b2 0x3640818e8f0c52 0x36408188b70296 0x3cec5d484e10296)) (q (w 0x89200bc4e109ee 0xfc4499893f2286 0x145c06b83bb09f2 0x14b4270801b1362) (w 0x5c2a885450aa6 0x45ac6468f988037 0x261c3bd879b05da 0x1ec43db87b91472)))))))) (q (q (q (q (q (q (q (w 0x18f42c98d0717c2 0x396478e809c81b3 0x112c2e18e4f0062 0x24cc1ff8ea10e96) (w 0x24dc46a893f01b2 0x3c270842d09fe 0xb4430b862d0926 0x131c5de89b10ace)) (q (w 0x14b4270800f2056 0x5c2a885450aa6 0x102405540178036 0x6bc0dc836d091e) (w 0x100c18680430c46 0x6e0fd848d0122 0x43ea04ec33b2379 0x13847e38eaf1d52))) (q (q (w 0x36670083088157 0xc220a5c1bb1af5 0xe7c7c1417d8c36 0x5bc07d89588383) (w 0xca41af429f82d6 0x1c8c57783b91e26 0xd2c76142d18722 0x182c82f433185ae)) (q (w 0x5721afc3911d86 0x248a204c0e72356 0x39c787446b8cee 0x123e33a9102891b) (w 0x12b62e181f30b65 0xf9411989c31c69 0x339c31b450d8222 0x4444ed89210a2f)))) (q (q (q (w 0x44418386251d42 0x1516296886c8a57 0x35ec4a488ef149d 0x151a2ecc1b902d6) (w 0x176420583cf1c86 0x2ebc33d8919097a 0x4442a289211352 0x242c1b889230a1a)) (q (w 0x24847228bae8a8b 0x139460987650222 0x14ac28685450c4a 0x3e54291450d91be) (w 0x30540b68e3500ba 0x3ce400d8ea10eca 0xdc428683ff18d2 0x21dc088852b06de))) (q (q (w 0x2ed4490401b91be 0x248a286cea10c32 0x2272291cde11b1e 0x19dc7b3852ba15a) (w 0x363c4658923073e 0x2484291c5230c56 0x212c41587e5097e 0x390c0d78a2f0372)) (q (w 0x1516485801b11be 0x20ac3f284bf0a45 0x6bc51781b91096 0x3d9a291c8df0036) (w 0x2ec04f8abb08d6 0x14ae1cf852a88d7 0x2543f284c308d5 0x2a3444e446b8a56))))) (q (q (q (q (w 0x44fc1da85c10c7a 0x232c1cf846b1232 0x5ac0b88949149e 0x14b448588df0a46) (w 0x15143b284e509ee 0x6e490801b0a1a 0x5c42ef80330b61 0x148c48c84bd132a)) (q (w 0x242c491867b0c7a 0x24845da8de10c6a 0x14b427c86190c42 0x237c00d8b530816) (w 0x18642e586368037 0x5f431a446b89f2 0x148e514884a8a1b 0x227415c8ee71246))) (q (q (w 0xb5c15e87028a57 0x232c286811d0416 0x237c6a7867b1d62 0x256444e87e50a56) (w 0x18c0188033011e 0x37fa006c00d1232 0x1f92295c571145e 0x246a2a2c46f1702)) (q (w 0x382c7ae89230f42 0x6c43f28c211056 0x43c0b8816d08de 0x151e29581550e9a) (w 0x382c49182b91451 0x6ec4258c210fca 0x2274295817102da 0x424c49142b98a8e)))) (q (q (q (w 0xcec1a5834d1056 0xae608782b88a57 0x23c01a803108d5 0x15c415c800d0122) (w 0x177c2959052801b 0x27fc46542b99fc6 0x227424782b908d7 0x1f9215cc3b11236)) (q (w 0x35743cb8a7f0da2 0xd342f0854501ce 0x3470589491246 0x232a247c1550e9a) (w 0xae41da848f04b2 0x468a15cc9211236 0x21dc1da811118e6 0x4442a2448f8762))) (q (q (w 0x5543a6848f076a 0x389431b448f9236 0x2ebc08880e11dd6 0xae40068877091e) (w 0x3fb44a840e19242 0x246c16583b48573 0x38649080e111be 0x2534165c39f1095)) (q (w 0x232c105848f8c7a 0xed444e85711a9e 0x211c465452b9242 0x1e24688454593fe) (w 0xe4455f8709129a 0x237c2a2889c8a8f 0x82c1c8894c8a8b 0x468c4418e108bb3)))))) (q (q (q (q (q (w 0x212a311c8df069a 0x188c47386d1872e 0x176446589490c56 0x19d4491863d0576) (w 0x227429588df0a8a 0x1e9a006c921001a 0x248c12c83e51386 0x232c46f86750c2e)) (q (w 0x3d7489f86390c6e 0x15c4070800d0b82 0x1934340800d9242 0x42c53d8d7881c3) (w 0x143430c8c4687cb 0x14ae08886350c72 0x24840708259136a 0xafc6fe40e191be))) (q (q (w 0x6b408e829e8a8b 0x1f2c1a4882b05a2 0x212c71c8f8117be 0x151c10785450fca) (w 0xe440068919123a 0x138c22c80b4853f 0xa946bc85f90942 0x409410b80b303e6)) (q (w 0x94c16281531842 0x44450889c302da 0x270c0b883a9038e 0x2b5c0888a111ca6) (w 0x3443b842d053e 0x384491830f11be 0x45e4582891a8167 0x248c059890b0b8a)))) (q (q (q (w 0x2ce46f892101c2 0x232c3158a091215 0x212a070c9210166 0x3c5c3ca89871c72) (w 0x212a070c8df01c2 0x1f94889882b17be 0x2cc46588df01c2 0x1dcc4a489fc81c3)) (q (w 0x310a14fc2e1021a 0x38414f8b111292 0x248405988cb0c56 0x12f429c8e028167) (w 0x2824085890b1056 0x24842f0800d1232 0x38649090691236 0x3b8a14fd0691241))) (q (q (w 0x242c25e8e030bba 0x246c2c985e11412 0x3448c80e1053e 0x2cc4908de31242) (w 0x177c644866081c3 0x1f243cd87710bfe 0x185425e86710f8e 0x3448c89b51216)) (q (w 0x2cc33b884b073e 0x2484070862b1196 0x206c7b3891a853f 0x248414f89230166) (w 0xb466108be6858b 0x1dcc07d898b1055 0x5bc0b580831386 0x2c6459a8aba8753))))) (q (q (q (q (w 0x186404d809502ce 0x232c425839f0752 0x38414f89230c56 0x59e00689191242) (w 0xf3419c81731d01 0x2f3412390a3078e 0x4740b38fab0eca 0x212c1cf82d10752)) (q (w 0xa7c49182c50c5e 0x1854059800d1232 0x38431588cb0c36 0x130c55d41679242) (w 0xa7c49141738a72 0x20ac3f2884b02e6 0x232c0b381af0372 0x248405980e10c56))) (q (q (w 0x290a059c00d1232 0x2464070c4c3057a 0x59e059889d001a 0x1f940dc884711bd) (w 0x2cc44e839f02ce 0x22746df88de82cf 0xaf467441738166 0x232c58d8172853f)) (q (w 0x59e491892102ce 0x20ac3f284c31b1d 0x401446f81af0372 0xb16006891902ce) (w 0x5cc48d84e7137d 0x227443b862b1b9a 0xb1449081670166 0x1f9429c906a858b)))) (q (q (q (w 0x1dc40d781b91056 0xb1446589530f92 0xea6006891902ce 0x29d43f281ad2345) (w 0x1c8c1d488df1c92 0x232c10589530f96 0x2cc44e8167058a 0x5cc42541679096)) (q (w 0x459c7db41738762 0x231a162c3b90552 0x27646d343a986d2 0x3448c852d0a72) (w 0x2fea2a2c9210166 0x5cc46f81670222 0x59c61c45dd9242 0x188e85486548bf3))) (q (q (w 0x1774491863d0a8a 0x37222a2c5f90676 0x6c073810f14b6 0x254447b83851236) (w 0x5cc0b380b3113a 0x1edc57b89870ef6 0xd6453287bd0f62 0x362a2800d1232)) (q (w 0x232c0b3c2cb2159 0x227400689231636 0x24840b988df0166 0x59c44e400d8a8a) (w 0x42c00d41678166 0x36006882b02e6 0x22740068dcd1235 0x237c3158de30166))))))) (q (q (q (q (q (q (w 0x1512006c92102e6 0x3600688cb02ce 0x3a82059c65f0bed 0xa1c02141678216) (w 0x1422021c1f90b62 0x30848d04173a06e 0xffc225842307d6 0x3c2708f39182a)) (q (w 0xd346078854850f 0x20d2165c52d127e 0xb2c2af813b8276 0x108c78e8eff11d2) (w 0xffc22584530b7e 0xb2e0078f39182a 0xc7c08e820302e5 0xec4810801b2342))) (q (q (w 0x189430c82870596 0x10c20784e109b6 0x112c2118f1d07d6 0x188479c800f182a) (w 0x2cc185401b87fe 0x10c00d81fb1caa 0x108c78e83eb1dfe 0x112c310862508b2)) (q (w 0xffc79c800f182a 0x174088816c8037 0x112c270801b0856 0x3ce40078c1507fe) (w 0x174277816c8087 0xffc22584e10856 0x3ce400d800f182a 0x229c59d893e8167)))) (q (q (q (w 0xa1e07387d502e7 0xb2e410835911ad 0x44321f5c1bd02dd 0x195c3de8af70646) (w 0xd641f5892b0a72 0xa1c4748835127e 0x45a407385df0be2 0x10c0598eff0072)) (q (w 0x456c21585db00ba 0x114c22585bf0036 0x189430c83ff22ea 0x305427084e30c42) (w 0x158a00dcf39001e 0x27145a6404388fe 0xa1e29c80b386b2 0xfae29c83591e1d))) (q (q (w 0x24fc49582871069 0x39c25781f70b7e 0x6c8b180431dfe 0x7de0078f3909c6) (w 0x26f40f784810bed 0x6c31083ff2302 0x2dc45a5871a850f 0x23a40d7817089df)) (q (w 0x177645384ef0a8b 0x15162ee834d0a89 0x76c2d885df1c05 0x24fc26487ef0a8a) (w 0x277c42e852d22b6 0xffc0fb810b22d2 0x6c2578c150c42 0xa1c79c84e3001e))))) (q (q (q (q (w 0x4624e801083ef 0x7843078e9b0fc1 0xa1e17f82f903ba 0x1a6a2a2c2ad0c05) (w 0x44222eec3590a72 0x12748ad45f78a62 0x170c4de844f0902 0x3054271862107fe)) (q (w 0x17e600d8f39001e 0x113c68083fd0021 0x3a0c59f40118c42 0x18748ad91af0902) (w 0x3a0c333462f89c6 0x1c2615e8e3a8e07 0x1d0e453892b0fde 0x1c0e30e87030a5a))) (q (q (w 0x82c1c2831f11a9 0x186485286710406 0x18143ca89870c4a 0x177c45387ef057a) (w 0x16fc31784c90e06 0x30541ff81f70022 0x3c00d9163095e 0x462fc8f3909c6)) (q (w 0x24ac29684af1c75 0x132445387ef057a 0x44423f885d22b6 0x458c2fc801118d2) (w 0x3ce400784e30036 0x3594671902a8023 0x39ac1ff88db0aa2 0x1d3c79c8383010a)))) (q (q (q (w 0x1324671401b8022 0x112c02c803683ef 0x46bc2908042806f 0x109461685110896) (w 0x91a02cc0850286 0x17c26c816f0186 0x113c353847f00ba 0x2142e1917922ea)) (q (w 0x3ce41c1801b00b2 0x440b38e6b0e9e 0x363c49f405987fe 0x30e84d892b106a) (w 0x24ac41a80b3127d 0x29a434280c28167 0x46bc26c918b176a 0x26a421f849d00ba))) (q (q (w 0x1d3c79c83830036 0x11fc25783ff02ce 0x2ca061c0111cd6 0x11fe257852d235e) (w 0x16fc23f84c90e85 0x26a425780c3089e 0x2142968ea101ce 0x1d3c79c83830036)) (q (w 0xffc00881671cd6 0x6e401b40c380b2 0x23a405984c30fde 0x229c8d7893f07d6) (w 0x16fc211892b106a 0x16406184530896 0x3ce41c180850036 0x1d3c0b383ff1352)))))) (q (q (q (q (q (w 0x39ac2968ea101ce 0x363c41a40118022 0x2cbc6ee88ca806f 0x1394271915a80b3) (w 0x25840978d1a8167 0x377454d40c3930e 0xfae0438e2282cf 0x231475181051209)) (q (w 0x1366825885488ff 0x17e60ae82031b09 0x7da081c1031e0d 0x261c68d462f8102) (w 0x40c1c1468592c2 0x3522381c08d0102 0x204c1dd89210252 0x1554495852d0022))) (q (q (w 0x4548df88888e97 0x24ac081874b01ce 0x44409852d0aaa 0x43523a5c7ef00c6) (w 0x36dc49f47658986 0x24ac11486790ee7 0x56435b89870eca 0x4a43f7806301ce)) (q (w 0x1c0c3a58f311242 0x1d2c27e80111026 0x1d2e42a870307fe 0x3bfa3ccc7651241) (w 0x2a023d0c74b0a9a 0xff61ff83fd089a 0x130c3028cbd1e85 0x2ddc49f444d857a)))) (q (q (q (w 0x111c01c85df0be2 0x21c02a83ff07fa 0x1c0c3f782bd120a 0x153451381151112) (w 0xff63d090890e96 0xffc1fe8e8b2055 0x45448290890022 0x1d2c2a68a270f42)) (q (w 0xff43108e6a87fb 0x3c3a1fec74b0a9a 0x14b42af893f069a 0xb9c27a80e71112) (w 0xffc31081031d42 0x247c277460591d2 0x396464987ef0bbe 0x111c2e18441114e))) (q (q (w 0x157c49f8aa1069a 0x23a41ff852d0aba 0x24a2277c1030c0a 0x235409782d70416) (w 0x14402988890646 0x248430c862501ce 0x13d427e88271916 0xffc08184ef1e62)) (q (w 0x13be008881300c6 0xffc2568f1b060d 0x1fbc2618e3a8c0b 0x11044538e590576) (w 0x24ac5508605088e 0x15542af86250c42 0x13f475089df0a5a 0x23a427790890206))))) (q (q (q (q (w 0x4a46ce444787fe 0x4440983bb1242 0x1fbc261885500c6 0xff40db892b0366) (w 0x3cc43cc44ef888e 0x1fbc27780e7033a 0x6dc0d9892b10aa 0x44409844707fa)) (q (w 0xff669f9046833b 0x1d94510897d10fa 0x18c49b812915b2 0xc408d80d110aa) (w 0x457435b89611446 0x58c35c86c10eea 0x67441a80f100c6 0x1fba223c0111026))) (q (q (w 0x111c7838ae5197e 0x18c0b186c10eea 0x204c0ce883501e2 0x4bc59344478022) (w 0x22242a188d50676 0x24c0f9847f057e 0x204c453887d010e 0x41aa23fc0630022)) (q (w 0x3d0c0c8c0c10322 0x1c8435d86ad0ee2 0x130c15d871d0e3e 0x63c357906a89df) (w 0x3020c7c4c30326 0x46fc35e81950d5a 0x13bc0eb818f02c6 0x431a060c2bb0986)))) (q (q (q (w 0x3bc371812d0ee2 0x76c73d82311646 0x204c49b89030a86 0x63e06888e90576) (w 0x32cc0b190af218d 0x1c7439086bb0ee2 0x3440c7833b196e 0x1fbc0468081120a)) (q (w 0x240c474847f0182 0x67441a8063126e 0x30622380111026 0x3462728d950bd5) (w 0x1fbc26182bd0321 0x1ab40688383011a 0x431c02290af0d7a 0x111c03189371206))) (q (q (w 0x20d407780e901ce 0x2360088813033a 0x4bc46a8bd10ee5 0x1da4360898702c2) (w 0x18c073808d0eea 0x30422380111026 0x195c2fe8230811b 0x252c29c81db0af6)) (q (w 0x1bba068cbd1127e 0x115c14782dd056a 0x41244b483171b22 0x4bc73a812f0416) (w 0x259c49b890311aa 0x1b043ba915d0d6e 0x204c031808d02c6 0x63e0ce88350022))))))))) (q (q (q (q (q (q (q (q (w 0x414501833b01a1 0xb846098f4b120a 0x1b843ba818f09ce 0x1ae435e86c112da) (w 0x18c007808d02c6 0x44409819d106a 0x3c52046c0c1088e 0x24c0f98905020a)) (q (w 0x23423185c307d6 0xffc00784470182 0x35c439d893e811b 0xb5c02485110842) (w 0x1cb2060c921085a 0x3abc6b8893f0bba 0x35c06088d50c5a 0x4440983ff1b8e))) (q (q (w 0x1384798819d106a 0x23449083bb01ce 0x393c2cc88d48183 0xc406083831aaa) (w 0x24841dd8f3109c2 0x44409842d011a 0x34dc0ac408d833a 0xc72060c12f0416)) (q (w 0x3d244b840d189ce 0x3e8c1a98caf0e36 0x124c5c8822f040e 0x14b42a98fff127e) (w 0x23a40ce88351206 0xaf406088d501a2 0x3c008881300c6 0x23449580171242)))) (q (q (q (w 0x1aec8538158831f 0xc9c1c28ec70e3a 0x23a40c78e6b0c32 0x30446a82e101a2) (w 0x14402987ef057a 0x46c44483830102 0x204c00780e70062 0x24840ce80630022)) (q (w 0x206046892b002e 0x1e1c0788359050d 0x1f2c3e284e715ee 0xe146e2895111d2) (w 0x1140288053064e 0x1a6a060c9371206 0xc2c3cb80f106b2 0x16c42ef8f1b0c02))) (q (q (w 0x254465389fa831f 0x261c46a835b0ca2 0x1b7436d80c112da 0x76c0198fcd0706) (w 0x39643f782bd031e 0x2a842e18441114e 0x189431084930c7a 0x40ac49f852d0c32)) (q (w 0x7447068eff1d42 0x240c1ff800f0102 0x20d449b80111026 0x24ac46d84c7033a) (w 0x37ac5a64081811a 0x4440980f100c6 0x24fc1ac84f50a5a 0x67441a84e515f6))))) (q (q (q (q (w 0x24ac1ff80811b8e 0x14e47254081811a 0xc1c5e8833b127e 0x2f0a046c12905c2) (w 0x32cc8aa40c1911e 0x3acc35b8769232a 0x24dc4819019206e 0x176c01f86b2831f)) (q (w 0x63c49588db098e 0x229c1ff80d10406 0x3044908d6f106a 0x388c27382e11826) (w 0x3c00888130102 0xfc3d486b281a3 0x2041ff88db098e 0x57480c86b6831f))) (q (q (w 0x63c495808d01ce 0x2484068811d10aa 0x139c41a8c130182 0x444098d6f05c2) (w 0x3a4863408d801e 0x1adc3b48e7d1966 0x82c1cf8af081a3 0x229c04688d510aa)) (q (w 0x236040800f1c46 0x345c074c1050705 0x108c359418f8776 0x131c22585531ffe) (w 0x64604083ff11b6 0x82c0cacd7d16f5 0x418c15d88d5025e 0x170c30c8625114e)))) (q (q (q (w 0x299c2258e6b19e2 0x131c0c88dc71242 0xffc00788db002e 0x23a404080111026) (w 0x25dc46a4191811a 0x13d407384db147e 0xffc02e805f09fa 0x444098f311242)) (q (w 0x281427e419d881e 0x6761ff800f033a 0x14e4117c3531149 0x24ac2d28c85127e) (w 0x342193c8e90576 0xb54097820b0d4a 0xc9c463830511aa 0x34649589371206))) (q (q (w 0x4740978aeb11a9 0xcec49f8b2906d2 0x229c15d80d1116a 0x170c2578045106a) (w 0x241407390890c32 0x13d4678844f0896 0x24840ce8dc709fa 0x204c1ff800f1e62)) (q (w 0x64449580810022 0x2482068c08d11d2 0x204c26d84e109b2 0x14b40c8892b0022) (w 0xcec452419d81a2 0x2352193c2e1060e 0x34429683271b76 0x24ac04688e90576)))))) (q (q (q (q (q (w 0xc9e00888130322 0x7dc8d7822f127d 0x46fc41a89050fde 0x39c8448119020a) (w 0x24ac04083ff064e 0x204c068852d0322 0x23447482bb0022 0x144408e819483ef)) (q (w 0x20d446a80490416 0x63c84484251aaa 0xaec0fb89210776 0x24ac0088813085a) (w 0x34404688e90322 0x122c5514049833a 0x229c2e184ad162a 0x2041ff80d10092))) (q (q (w 0x24fc1a681728093 0x6dc2b78760811b 0x177c457808d11d2 0x116401c85f10856) (w 0x2d5446a403981ce 0x2e945e2893f011b 0x24ac409867910aa 0xaec42f8ef081a3)) (q (w 0x177c06888e90696 0x1a1c2c38d4d0b62 0x2cc21184a50706 0x3bfc31084e50072) (w 0x124008800f1cd6 0x170c453844b002e 0x24ac46d84c708a6 0x201201cc3ff0102)))) (q (q (q (w 0x16f457b820d040e 0x1a6c32a87850f7a 0x3c4068c3590c7a 0x154c41a893f02e7) (w 0x229c01c852d0aaa 0x114c22585c3081e 0xffc49588db098e 0x24dc00888131206)) (q (w 0x45ea01cc0490102 0x13620c8cb75215e 0x28842b9419589ba 0x3cfc01c419d90aa) (w 0x436a0fbc52d127e 0x4a456c8a2500ca 0x6460c8893c80cb 0x43ba117c41b0a01))) (q (q (w 0xc9e35f877117f2 0x19408a81f5114d 0x114000841d120a 0x4a473b89371206) (w 0x204c01c893f10aa 0x289c79889210022 0x8486d400183ee 0x4a456c895b144a)) (q (w 0x179c580904a8043 0x451c17d40658a6a 0x19482380f317f2 0x419387bb0042) (w 0x24dc4818e99106a 0x260442a81291cee 0x24fc00888130072 0x1240fb8f311242))))) (q (q (q (q (w 0xc9e8ca832683eb 0x7d437b86ff12c2 0x24fc49b89031302 0x4440981290092) (w 0x3cc4490803910aa 0x1d6c19341f583ee 0x4738803a864f 0x204c094893f083a)) (q (w 0x248401c88550022 0x45f2000c1f71e62 0x78486a88a7095e 0x84346840f01e6) (w 0x1eec03287470002 0x20449b8903064e 0x4a48248e770092 0x3cc4490893f10aa))) (q (q (w 0x44409803903ee 0x204c024919303ea 0x7dc79889210022 0x86079895a8003) (w 0x103c8be84af21a5 0xe407980810042 0x429c00888130092 0x942010c0111026)) (q (w 0xab415a89871fe2 0x2d1c69c8e7b0d6e 0x229c03581e12156 0x193449b81850042) (w 0x204c000804901e6 0x1bbc66940218022 0xd0c156877500cb 0x42ac69c86c106aa)))) (q (q (q (w 0x229c03581e11966 0x204c07989371206 0x45f420789cc83eb 0x261c3ba8579095e) (w 0x20435b86c112c2 0x20d40fa90f50072 0x12401c88130042 0x395c70740218022)) (q (w 0x3cc46b8855f0842 0x7c01089210776 0x124040801107fe 0x32f40ac40218002) (w 0x1c415e811d0c06 0x127c45387ef0a22 0x112c2e184af0992 0x39c6b88421089e))) (q (q (w 0x204c1ff83bb1e62 0x20600080810022 0x157c41a80f121bd 0x12401c80010a5a) (w 0x1d8a0fac0111026 0x1d6c7a887c9194e 0x1a142818e210ed2 0x28740ae41f7a092)) (q (w 0x24dc48180f119a6 0x4440980210092 0x1adc01c80811242 0x429c0fb435b8ed2) (w 0x15e425a86c909ba 0x240c3b4835b0aea 0x401c864d126e 0x20449080111026))))))) (q (q (q (q (q (q (w 0x17ac07390d486b7 0x140c82384db0976 0x441442a899d1a0a 0xe4010893703ea) (w 0xd6c4b080811242 0x248485380111026 0x8600888130102 0x1a1408e89990bf5)) (q (w 0x1da41c2860b15ee 0x15d46c38dd50eea 0x1dc419f80648073 0x1f241dc826b055e) (w 0x228c71c83971b7a 0x229c0028895112e 0x6cc0514081907a 0x2072051c55f06ee))) (q (q (w 0x22543678bfd17be 0x38e20fac8a7000a 0x14b425e835b938e 0x1444a81f5141e) (w 0xfae44d883d114e 0x291c3a48e5710b1 0x31547e586cf17fa 0x227a210c8a709c2)) (q (w 0x22821f5c42107d6 0x107c0fa8b891d42 0x1384002889507d6 0x43320fac83d114e) (w 0x2d6c79883ff0c5e 0x107c5c48dbd1142 0x7d441e8005112a 0x414444d43eb914e)))) (q (q (q (w 0x1444a83eb072e 0x29f220fc83d114e 0x107c44f900d0726 0x7d4453862909c2) (w 0x224c8db87fa8727 0x227c28a87f70286 0x172c5c490c9081e 0x1444a83931142)) (q (w 0x229c31481f5107a 0x7d61f5889b09c2 0x22a444a8c0f1079 0x38242aa900f0a5a) (w 0x14557889f10b6 0x355a1c9c1f5114e 0x29f46c1895108b6 0x159c41e83970aca))) (q (q (w 0x138400288950726 0x2abc44f80171152 0x340a0fac8a703ea 0x132c2cd43938222) (w 0x3c3426390071136 0x19d40cd8587095e 0x7d444e8129114e 0x2c743fe419b907a)) (q (w 0x403c81743eb8fae 0x10541f581b5083f 0x229c00288951136 0x22a40fa889d0252) (w 0x2254498841e836b 0x28a21f5c8a9000a 0x22a40da83eb16b6 0x229c00288950336))))) (q (q (q (q (w 0x4dc198419b907a 0x133445441b5871e 0xd2c0da88931c16 0xe4c0d887d7103a) (w 0x22540cd87fb0376 0x229c0fa889d000a 0x134466f419b907a 0xee45ad845b201e)) (q (w 0x1f2c39183971b7a 0x1444a88a918be 0x16242c58675114e 0x66e41e88a70336) (w 0x1444a8555083d 0x66c2a988a9114e 0x1c8c040419b907a 0x406438c80808663))) (q (q (w 0x66c44f81f5113a 0x19c419887ca8103 0x204880819b113e 0x2064538005112a) (w 0x22541c990b71079 0x20440e88930abe 0x22740cd889f0012 0xcc6453800503ea)) (q (w 0x224c198895f0ff5 0x7d444e8005112a 0xcf47c24331914e 0xe5c7c082af1f06) (w 0x286441e82991b7a 0x1444a88a31142 0x226c4138045061e 0x7d444e83311eb2)))) (q (q (q (w 0x24040881d0abe 0x2ed4453819b113e 0xcc43158f591136 0x2274453819b113e) (w 0x7d42b4408183ea 0x229a0cdc24f0102 0x16fc5a4424f939e 0x227c127857d0afe)) (q (w 0x204453819b0012 0x89422d8b7e8663 0x1f0c3bc857d227a 0x227c12780051b6e) (w 0x66c45480810012 0xcc41d94009914e 0x7d444e80091142 0xbdc13886008013))) (q (q (w 0x3e12040c349056e 0xe54338419b809a 0x93e25985fe83eb 0x3442138c7ed1a21) (w 0x2212198cd09051a 0x365c33343938d62 0x40aa1d9c63b0c0e 0x154c008914d1312)) (q (w 0xfae33c81bd17aa 0x394420fd1352159 0xfac40980ad000a 0xf52002c42d0cf2) (w 0x1c41b940ad875e 0x6fc33787ef0f96 0x21540978229073e 0x5c002892110c6)))))) (q (q (q (q (q (w 0x281c1fd86470c76 0x39c30a863506e2 0x19e4506861d09ee 0xffc6fa80090aa6) (w 0x154c33c8371140e 0x2fdc05685f480e3 0x3c32489dd061e 0x154c33c845911f6)) (q (w 0xa941018a5886e7 0xdcc19d83c318ae 0x23ec073864913ba 0x116403882d711fe) (w 0xc3c02c84ab0452 0x12a40078005002e 0xdce33c8553229e 0x3c1b985c309d9))) (q (q (w 0x55433c8229036e 0xdce0388553000a 0x40f21f5c8db0ac1 0x154c33c8989098e) (w 0x19e41b983eb0843 0x1c400b800502aa 0x32c47e687d086e7 0x78c3d787050dba)) (q (w 0x10ac0ec884e8857 0x23fc11480e7037e 0x5c00286790842 0xdcc00480710aa6) (w 0x3a7450a811a86e7 0x18742729163229e 0x39ac46d8eff07d6 0x154c0388373001e)))) (q (q (q (w 0x1633c800502aa 0xc3c02c833b1615 0xb0c105800880e3 0x259c18b8203054a) (w 0x5744b586b7070a 0x1924007837384ca 0x1c45fb86650be6 0x159c25584a900b2)) (q (w 0x19e42a982d7061e 0x17cc324837287d7 0xb5c33c8bf70cca 0xa921b9c00f0aa6) (w 0xf0c1e58c570bf2 0xb5c187805906e6 0x395c2884373801e 0x128424e83731f96))) (q (q (w 0x45341f585870946 0x19e42a98229036e 0x1c4332437381ce 0xdcc88d861d09c2) (w 0x154c22c800501ce 0x43e458540718cf2 0x199402c833b1d3e 0x1c427b861d09c2)) (q (w 0x154c1878229036e 0x154c8a684fb0cf2 0x43e44ad40718cf2 0x30f2114c88b15f2) (w 0x159443143739d3e 0x4bc20a82288787 0x46c400289151026 0x49c6a242299d3e))))) (q (q (q (q (w 0x39c42a8813224e 0x158411088ff1d3e 0x1433c8229235a 0x191c0e5422180e2) (w 0x154c0de86790cca 0x3fc8a541cb8442 0x40ac0598c9d18aa 0x2d4c78684d70506)) (q (w 0xddc62b91490b1e 0x6f42a981cb06ca 0x19e4038800f0442 0x4444804071800a) (w 0x2ce03881bd146a 0x59c40991271985 0xf5407383851242 0x27740df8e9f17e2))) (q (q (w 0xdc40598005191e 0x154c50686490c76 0x2ce007867900e2 0x46c40378f0b1879) (w 0x1c41b880050166 0x39bc1f783e8800b 0x147e38fcb153a 0x283430a861d001e)) (q (w 0x1c41b886790aa6 0x1c60f8830c800b 0x116401780b704c9 0x2ce1b991b0805f) (w 0x281c3328a9d221d 0x21bc6b340b78aa6 0x4444368d4d09fa 0x11bc3f741679d7e)))) (q (q (q (w 0x72e15d82bf0012 0x8a608882e10e6d 0x942f186951475 0x2682012c59f0b3a) (w 0x25c0374283978e 0x3324332406f812a 0x1a4c74343738cc6 0xa7418f43cb9f82)) (q (w 0x28e44c390bc853b 0x108658d881287d7 0x127c2008ae10895 0x11064ff88128857) (w 0x3a32223ce8d0011 0x37347318009097a 0x18f433d880b0bc2 0xc3c40684411026))) (q (q (w 0x204a220c421102a 0x3d7440944599766 0x2de425d8bb088b7 0x18f473186511516) (w 0x11be5da880688c7 0x10a4404888f1755 0x18ac237842d1eb2 0x7e40d9880b19fa)) (q (w 0x29423185df0512 0x2407087cd193a 0x203c3fc80c908b6 0x25b44c587f304ce) (w 0x205440589510f86 0x202c4c587f306c6 0xe1422084e708b2 0x1fe481083a5074e)))))))) (q (q (q (q (q (q (w 0x19520fcc421102a 0xabc0cd4267966e 0x221b1c5b90b6e 0x2a7c7ba43a59c52) (w 0xb6416d81e1050e 0xa1e17c82ff0c1e 0x42aa210c3f31241 0xf2a214c0f300d6)) (q (w 0x1c8c36086e51506 0x1b464f8d1c8883 0x1afc3b8816302ba 0x199430a863488b3) (w 0x2c6c465445b8cee 0x344048ab708c7 0x361a22dc45b06e2 0x14b448c884b073e))) (q (q (w 0x116e23191b108b6 0x116c46f8dd90011 0x58c84b86bc88c7 0x246223fc2bb00ee) (w 0x4144485448b9d3e 0x118c74f89b51232 0xea2250c385093b 0xb8418f8215046a)) (q (w 0x381211acc6f0c56 0x41421d4cb9903e6 0x232c1b888df0722 0x242c43b84a1046a) (w 0x118c74f8919136a 0x12b6730866c8947 0xb244ee864906e5 0x12741c888df07aa)))) (q (q (q (w 0x232c25183a920e2 0x118c43b84a1046a 0x5447c885fa846b 0x147456782ec8753) (w 0x1b4c36b86e70e66 0x6ac14a84990426 0xc8c3c8811d034e 0x1b2c3c3879b0ee2)) (q (w 0x1f1c3e48203009a 0x2e247c187cb0f8a 0xb8448d884b1c72 0x2474465862b1c52) (w 0x136368821f11e2 0x102418382d508bd 0x19d448c804d0da2 0x237c006880908c6))) (q (q (w 0xc3c02c82350cee 0x118c0068809009a 0x19d448c867711be 0x30641dc404d846a) (w 0x31224ec3910813 0x1f9402880cd0906 0x9dc1519081029a 0xc7c0e280e3070a)) (q (w 0x18ac10a8aeb0c4e 0xc042ca849d1196 0x3446f887703e6 0x17042d640c58676) (w 0x252c24e88ca838b 0x3160f880c48603 0x2bac14e80511f21 0xc0e181862b042a))))) (q (q (q (q (w 0x237c026833b0939 0x232a241c2350cee 0x31418084830606 0x196c1bd836906fa) (w 0x19d446f804d0676 0x3443b82350cee 0x44e43f2404d88c6 0xe4455a907f054e)) (q (w 0x242c2a382031832 0x13448585c50722 0x13622d88df08c6 0x232a062cfcf1945) (w 0x118c485804d13d6 0x212c1cb9050809b 0x122c22d88df009a 0x8d666e866e809b))) (q (q (w 0xfa481f84251755 0x389440c898f002e 0x29442838def0022 0x18d4495430189c2) (w 0x1044388e3502fa 0x13840888d7917d2 0x106006830114a2 0xdbc1b0818101c9)) (q (w 0x34d42838c9907d2 0x158a0c0c11114a2 0x2eac29089db06e2 0x3eec0de80551c9e) (w 0x4440a18e4302da 0xc0669a8a51090a 0xc040c0840b0081 0x22020c00d14a2)))) (q (q (q (w 0xdc418342498492 0x30627380c08607 0xc220f9c1f30011 0xcaa1bec0fd05ca) (w 0xc0457f41fb83f6 0x17b41b8832b8222 0x116e314906887d3 0x2baa0c0c3010301)) (q (w 0x23543168301828a 0x1ec44c3885512a6 0x28b441a85390caa 0x18f4445833b06de) (w 0xfa4020800d0656 0x282c28a4041801a 0x24140a1888b122a 0x4fc0a189048657))) (q (q (w 0x31e4522844a87d3 0x21c452844638a16 0x34020818113f2 0x60651c8e368083) (w 0x1452241c1b90bad 0x50c0b680551e02 0x122e1619024890b 0x24aa250c61f060d)) (q (w 0x128e49985e11a46 0x4260d181830211 0x14b43f784c30e85 0x24ac61c84f70372) (w 0x18944ed82331bc2 0x145a0c1c5ed0606 0x68e5f7862513b6 0x1c3226bcf590081)))))) (q (q (w 0x13be42784d98416 0x18dc5da8dcd2122 0x276c0d18a090012 0x4425141a38082) (w 0x135c0d18835122a 0x220d1c30d03b6 0x82c49284a3a0d2 0x25b43c3831b2392)) (q (w 0x1f2c3e187c515de 0x4dc4a9839f05aa 0x20b4466884d060e 0x3240d1892b124e) (w 0x60c4ed804102aa 0x307 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,138555109974217),(1,421967749017621098016838501415330152333316),(2,139103321989175),(3,9298203974172413665476),(4,1376296),(6,14362550358),(7,163),(8,15369576601),(11,15101255881),(13,125909182521497),(14,1031430429486719028),(16,16644874441),(18,7220787912409269526703147860434950),(20,262470492037476336092465086485),(22,124521868339641412000743429),(23,4219253760957356236317245979197585),(27,9150287690827794350133),(28,616549451499449475482995892249),(29,436899747228860438),(30,68726255288382),(31,139103321989303),(32,106113140441140),(33,9298167940976811319452),(36,136354811420724),(37,1459210814321369092),(38,139104932773974),(44,117659958190103),(50,871541827770093120966097207325),(55,9335079406134445023319),(56,846769648611401780),(60,6003771518439443305990304754089988),(61,178283314408939000453610389508),(64,13578190782673145184301),(70,9150404784415152791577),(78,995399429886844983),(81,1139516819134095493),(83,8412152194057900466201),(84,7268791877096472420489),(85,9335160512714548895894),(86,9445602263833681199277),(89,139103322161207),(90,4422080338314117699579800034803847),(91,9445872501804441862332),(92,122607224619151),(94,9187239737317724815412),(95,2398355985746165415956),(96,69218936142184559628288052),(97,227054990057497),(98,2150175605558518039854150073098286),(100,548888),(104,2535563671552663996185190596845588),(105,1033125767164584837124),(108,8191322751509583790132),(109,74357276821027540949966995),(111,6936696433976968110220),(112,53330475032593),(114,968358592548855860),(116,81922609938484),(123,37781330187413862595395608),(124,196819359768623),(126,84122639949876),(128,103364630306868),(129,125907571548307),(130,10000425012),(132,2542547681860384847756883857856299436608684084),(134,84122639835188),(136,10268876852),(137,55313964661118766353457176),(139,8389435484),(140,10000310324),(141,5756068780064155664437),(144,3568500365629602877203728050688416765691748358),(152,25638518854),(154,84122639843460),(157,136349911359541),(165,1013394038529761332),(167,117659959230615),(168,1121500773101920308),(179,8117432184176844677172),(180,689133765310586932),(185,2535563671552663996185190596845593),(190,135800693096500),(192,227055728451657),(193,554655475207442281631635898420),(199,1031442525657808948),(200,58491711198742370810111272035281084441),(202,9150021960307435036697),(204,85838345315539249942134796),(205,262464748901864310168371920935),(206,103373488870683059329531929),(208,68726255239216),(218,3210026233041367851037),(224,55529028501535),(226,9187541524128665510052),(228,441375306021109768),(229,9150598454598668132401),(230,139103322169492),(231,139103322169365),(232,125909182554260),(233,9445872497402972512308),(234,138555177050236),(235,175926223011857),(236,30240126869535),(239,175926223011895),(242,109963377303606),(243,68726255165485),(245,51177306242105847302383458256748224518),(246,95119098552372),(248,92919806599220),(249,125905154768936),(250,25636118575),(251,307041169856054304399752921110),(252,869299743725125656),(253,1031427679029600308),(254,774711505958502453),(255,1026915284316102788),(256,1026915284114505781),(258,1072088114281993252032808820765),(260,3210102794234831904775),(265,10846928735012546469894),(269,95668787273862),(270,1044945623596376165),(272,9335065917326264557621),(274,195721459179588),(276,8412620621752239833140),(278,338956798216909478896820821898106134405145),(279,27716673615),(281,1008912430745722932),(282,549473241480249366),(283,609136926009709714779413880982),(284,562997786338320406),(292,1044931881580167208),(294,1031424930250530868),(295,202317387915337),(296,307041168638452088749129302044),(298,123709487816756),(300,68723839262773),(301,1335320),(303,562997786539647001),(304,1121520015763841193),(305,136904567349449),(306,102266259734690),(307,14020471320668671541269),(308,37782843027614933805760577),(310,37480722248663321505382449),(311,307041168638461097597651427356),(312,1657521483708760111),(313,1603336999258267693),(314,1153060604707446836),(315,105016045478050),(321,8188108870),(322,76170886956420411942215844),(323,59489200055998263686884989809308540948),(331,15681344921747711213615),(332,55529699713069),(333,100067437764742),(334,4989940759148084847494068526399624),(335,53331682992145),(340,175926222905385),(341,402911936165812396683125696196599705812996),(345,14610298723676822274079),(348,68726255239228),(354,53171269989667405922270528088012300317),(355,77378373722796522057474193),(357,9297978754047796494389),(358,1657393387718156329),(360,963870386554085509),(361,11806735941475494232118),(367,1396163716931960851),(368,12282388532),(369,12550823988),(370,12013690932),(371,115462211084421),(373,837769598262722613),(374,13209336985785670942792),(375,13134568224770388041779),(384,9076766458802043297844),(385,1139516820543406132),(386,103366039732276),(387,103366039601204),(388,97867541938228),(389,846774597487591476),(390,103365100077108),(398,104465886920854),(402,2892057),(403,8701463237016501236929521508335634),(404,1396149423549374486),(405,614092616356500707783503544392),(406,126035017979635242799349786),(407,9076847541189870796937),(408,210030746279983),(409,1121476580557750324),(411,8412661163494734856244),(419,6510313563),(429,436899746759057439),(430,4612235513111626752041),(431,35738154885142),(432,106115557187636),(433,7261365111016707430917860086874152),(435,1333101227520892964),(436,1139514621251829812),(437,626466576767606675387157069981),(438,106115557072948),(439,106115556941876),(440,139101174472756),(441,9445872513899270996140),(444,47832447131673),(445,139100905906228),(446,90170222338100),(447,1603336997244936233),(448,7084410015748688412725),(449,9798992004),(457,59485102989456423724620065657602916396),(464,25635971103),(466,1031427681042202664),(468,75263528333258758529654836),(469,11806479192865823432745),(470,4612140929822199373853),(471,12819284141),(473,107603732989098573951705156),(474,136904298406012),(477,125908511432852),(478,5838921759),(480,869299743725330484),(481,9150598493086072553676),(485,53174799168548895386710690205729439750),(488,1121518367436030152),(492,1139534415212847257),(495,136904567234743),(498,68916520251357665915281561),(499,2932803),(500,1117010915356762244),(501,27716468774),(502,9445872513898734305481),(503,9076811512392852275335),(505,712777),(506,3210003715043230949396),(507,1459208065542299652),(508,1459221259950268420),(510,419245490143172625989889735177264083181586),(515,981897979001733253),(516,4362584124),(518,1026932878649892996),(523,47833654960135),(527,684577383487184920),(528,16644751433),(531,999917328669024391),(532,2213848002167801323525),(533,8228216244607288656005),(536,99143871148963304418385990),(537,968384433085481113),(539,6652877960071084024494451570294788),(540,114860054490519153861533704),(542,2150150841014744379751957803630631),(544,8782545821619176133271724700672018),(545,389300641610713888257781824311457378181142),(547,9187163135436759826456),(550,3984933591626784342033),(555,15053020595190753755202),(556,8701416192574039760048982419775508),(557,136904567349417),(559,34088551858198),(560,932334193106534532),(561,554664543147299161713780326536),(562,197370726621249),(563,1603389776017661993),(564,32946955232168386186657838),(565,1153058408166506550),(566,391848905400557593),(567,9187586560119972364312),(569,14021110831815758454861),(574,68726255304769),(575,3578997148809330630676),(577,869278850789548167),(578,74356870853012241870020660),(579,1153060609539670164),(581,7121231435306416414855),(582,45037098881030268018663465),(583,963839045505835046),(584,7895909108658213396501),(587,175926223011871),(589,47834058006576),(590,4362567735),(592,138001326964788),(593,136905708314664),(595,16712007891),(598,67077457707070),(611,123709689569481),(614,562985691576000529),(617,8560302670631463428232),(620,562997785868443679),(627,8449478085502699847732),(628,15385134050510213914643),(629,9076816019291618295955),(630,4706086072595375068549585390731317),(631,8412278302546397159465),(632,83019638169673),(642,1012738318503120915942388940804),(643,10939998260),(646,1153058404811571252),(648,122060220711062),(655,1891562427138105370),(657,963839045505916976),(658,27717525629),(659,9150553447188153221180),(661,1153058407227531316),(670,262472305979671133941301526556),(671,1567320846489067548),(674,202315508604969),(675,35737819324454),(676,9445746396616157536401),(678,14832746653),(679,9445872513898667016349),(683,77680605177702377904586888),(692,15034212566),(694,125357748543540),(710,77380439947316950916989088),(714,1868003),(720,1603350193599184932),(730,983009018693486863787871059973),(733,3210062261838185570335),(742,37782953658532082238308398),(743,8389320777),(748,67074571821097),(758,138548733771828),(759,37480722248663321169739820),(762,130307430383788),(763,2150175606465101724096830399414301),(765,1121500773102043188),(777,1544801748974714930),(785,68727664771132),(791,932355636938809479),(805,68726725001276),(825,136904097587398),(834,27716673558),(836,7379260619023351881753),(837,1769950938648330244),(838,1787965337157812228),(839,64985740238497216365363254),(840,1107989974219931700),(841,1823994134176776196),(842,1842008532686258180),(843,84121834528820),(844,14352044320389790793794),(845,15385147558008749203476),(846,7248552016),(847,391853303446970390),(848,84633071946762460648939545),(849,176478864670768),(851,1135030266232430748),(852,9998612718994336612418),(853,3350799),(858,2629943),(861,3449113),(863,3514649),(864,3547417),(865,136904097587350),(866,3350811),(867,3547421),(868,307041169708493862060008423452),(869,3547423),(870,51509734935510604948797150121458548742),(874,3252519),(876,3350823),(879,563017030140821581),(880,3481897),(882,3547433),(884,1783483730447679532),(885,14794766178158820032578),(886,1819512527466643500),(887,1842030525603495980),(888,14942340130748496445506),(890,123615026459538941398024208),(892,2213848007114865426452),(893,3121461),(896,14056905428455328612372),(899,69952773394358380187960934883754450966),(900,436899746758860817),(903,1878068121400131634),(904,1711436585125814331),(905,262462633466165444101101944862),(907,9445854479707739553878),(913,3547457),(914,3252549),(916,7261365111017482284250844644098092),(917,1153060607592603709),(918,3407997),(922,3318109),(924,1491011),(926,3481929),(927,3514697),(930,7181353014),(931,14610298737421724516418),(934,1121520013615366168),(935,115462211051653),(937,436896997912944648),(939,3449175),(941,3514711),(943,74356280534688833165500468),(945,307041169708493860410606764060),(947,819735405523927094),(952,3514721),(953,25637650680),(956,3416421),(957,3449189),(958,3481957),(961,1121522215256924358),(963,3449191),(964,3481959),(967,307042076661112988414421516332),(968,202316918300749),(969,1008886589873487968),(973,3481969),(974,55529699729446),(977,1860053722890649650),(978,563009331411722288),(981,15237834854883752861766),(982,1540278906014588953),(985,25569361968),(986,126035128867287808038314025),(991,3137893),(992,1032472520945181810018459394054),(999,562985691576197168),(1001,176478126530639),(1002,1134992872366907445),(1004,562997786338320409),(1007,2547750),(1008,51177427936563469212387987540404125700),(1019,118210789040263),(1025,968374537145360519),(1026,51177427936563469212387985891740778502),(1032,87971467567254),(1036,110512194084916),(1037,1153027618217369701),(1039,436899746289319944),(1043,120959769223302),(1049,515044718533180521813973803150),(1052,15906668685),(1055,609131486839280785675740586009),(1059,4362526761),(1065,15385147562956551528489),(1068,1121514518138241171),(1072,23624032353),(1074,8117297059693469925428),(1075,3579082721600297181204),(1076,4612235513113841639501),(1077,563005483121025065),(1078,120960373170228),(1079,7268841412844082880644),(1081,1441187618913247249),(1082,59377990426672),(1084,75264044851100022725591092),(1087,1715930838434717769),(1088,138003139313814),(1091,163284255170601),(1094,100065759912069),(1095,118209782145156),(1096,1013431975908974737),(1100,1116993323170717828),(1106,436899745752383536),(1109,8560253131031535730821),(1110,549492487027695647),(1111,702645114753835061),(1112,563005482785480745),(1113,13423403151),(1114,4612122911576070422557),(1116,1135044010328981687),(1117,8412724226537056411780),(1118,292764215570407432),(1119,103364361871412),(1120,175926222970897),(1123,103366375276596),(1129,6287809440369651736244738735775769),(1133,125909182669001),(1139,562985691710455856),(1145,562997785868541983),(1147,1603350193599062057),(1150,9076816020391130185906),(1154,136349240836228),(1156,11007057972),(1161,3456759796463128546018536984818365511252484100),(1172,16624574865259053319356424),(1180,1135044010664796361),(1184,1441187618913443871),(1185,188022327492681),(1186,188022327492687),(1187,76473782579684604398510133),(1189,100616321007668),(1190,67074370494502),(1191,4612163455518058668085),(1192,25636610110),(1194,227054990204990),(1195,3984951627468455092260),(1198,391851652166107144),(1199,47833118335001),(1200,3383639),(1201,109957673050179),(1202,968374536339898420),(1203,3383607),(1205,2287643992258225815572),(1206,3416445),(1207,209463475404873),(1209,563009333559525467),(1210,563017030409396301),(1212,47830433693715),(1213,68725986926652),(1215,140754468184116),(1217,1396149973036736534),(1218,391851654179627039),(1219,3383679),(1220,140754468765915),(1221,563003283896442909),(1222,454893802491289622),(1223,115462210887732),(1224,195729983045699),(1225,3121521),(1227,11363757328498918924313),(1229,11363568183911840456729),(1230,1540278906014392345),(1231,1157562001754161216),(1232,24025800774),(1233,9445872513349582290996),(1234,3121473),(1235,869283249036984350),(1237,3137889),(1238,6510215230),(1239,64987179143083960426365063),(1241,139101711081605),(1242,140754200109225),(1243,1153021564997255208),(1244,1049444273005002792),(1245,1049422282772512792),(1248,21542740048),(1250,235851754471504),(1252,17614238568164833406926900441416704025),(1253,3129427),(1256,210014908719159),(1257,68723839197225),(1258,869283249036443676),(1259,563017030409093158),(1261,135802303709236),(1263,112713432014996),(1264,3129395),(1265,8412706204992325353604),(1266,876592),(1267,436889300727365670),(1268,16712007863),(1269,136902688039081),(1270,306287364843642956155075181799184739409945),(1271,20871856190),(1272,436899747228737561),(1273,9482639885309171630216),(1274,27649646672),(1275,262470492037476332793191841836),(1276,17181909207),(1279,17181909175),(1280,454892702644117542),(1281,12617670708),(1283,1153060607593316540),(1284,136905708085417),(1285,7933005284632488460420),(1287,14765711508),(1288,109962505379892),(1289,262470492037476336092465086468),(1291,139102315061396),(1293,53330676531217),(1294,15089828501747556081668),(1295,8194355942810861777645007886712854),(1297,3416373),(1300,68723839205407),(1301,136354474942537),(1302,869298643609600052),(1304,238048629981215),(1305,725163659088871452),(1307,15385071001762416197637),(1308,3383655),(1310,25636331582),(1312,8389263408),(1313,5369217072),(1316,67074571862047),(1317,391848905400557590),(1318,968358042658701342),(1320,118210654576692),(1321,20771337609745775394498664061647290372),(1322,554626155029547350045281919001),(1323,1391642524783001622),(1326,3121509),(1327,1391681012522254396),(1328,37783433282875301464145940),(1329,3726535069854014447636),(1330,1711436584387518493),(1331,70126147083293487673917492),(1332,905329638242435217),(1333,135254830145686),(1334,309521886043794948979329105940),(1335,14499438108649850052614),(1336,3579082725447514112020),(1337,226503757905980),(1339,563000535318757431),(1340,18135842865286575351300104),(1345,1333088032106160135),(1346,684582881716527128),(1347,1612464595237609519),(1348,3137879),(1349,1711436585125765173),(1351,3449161),(1352,436893149219553288),(1353,3579082725450735730696),(1354,436893149219569672),(1355,74356870952116167113105461),(1356,5608359667802369736728),(1359,262463237744544753136515039236),(1362,563017030140919868),(1363,3449129),(1364,1661854653530554376),(1365,4612235510914415722556),(1366,1387141674270367780),(1368,97868145918004),(1369,9149976913864391204889),(1370,175926222970928),(1372,549492487027613727),(1374,3210102794234831880214),(1376,9335160511064878801074),(1377,208915598639164),(1378,562980193346830367),(1379,209463475404880),(1380,1026920778988101686),(1381,1139534415212519558),(1382,2398355985748044693524),(1383,193520556802121),(1384,29319144665577230682103833),(1385,4612235516959917588540),(1386,4612235516959917514800),(1387,16979828788),(1389,68726255222832),(1390,3578997139463481761797),(1391,517249969381982002508687944186045084901422),(1392,118210654445701),(1393,1261090913690918937),(1394,23623114769),(1395,8412535021469925122101),(1396,12101455965657785245721),(1398,77378373754321719448969268),(1399,3547447),(1400,4161200166),(1401,4612077861835095908377),(1402,12101501001654193168409),(1403,3547445),(1406,1477234008990990404),(1407,968377283910877236),(1409,139102315061300),(1411,6510092305),(1412,486442092244369425),(1414,391853303446970393),(1415,7139670653093562221772285350887468),(1416,824251650474549300),(1417,2951807853050911178760),(1419,197366699712534),(1420,109960827248721),(1421,139104932602039),(1423,1117015317967151310),(1424,292766964684939284),(1426,391851654179504153),(1428,2398346971949840908308),(1429,2398355979149095649300),(1430,563017030140698653),(1431,100061396803607),(1432,1002816059322052934992117514246),(1433,1396146124611723286),(1435,14093623317),(1436,100059920719926),(1438,27649646684),(1440,563000534983172127),(1441,15237402456538739040278),(1442,226507784724509),(1446,15790975927630359339028),(1447,900767759061950487),(1448,1107986123713929267),(1449,125908846583941),(1450,562980193548099609),(1451,14647043593583743614985),(1452,29319845686888028388532241),(1454,554659404659050867546205044872),(1455,905311496569036933),(1456,16979828883),(1457,11437274089915827929119),(1458,68725986730013),(1459,563005484932980767),(1460,562985691240636436),(1461,562980193548156959),(1462,1711436586065240109),(1463,905316444572688532),(1465,7084252354570109820981),(1466,123622995624126564679229460),(1467,8389492784),(1468,67077457436713),(1470,563005482315620381),(1473,1008859098927800343),(1474,14430011540),(1475,1441220604597764125),(1476,55530035355679),(1477,1860034479759302687),(1478,9298280535364602503316),(1479,1153058406689931318),(1481,10920801280799883444249),(1482,123709152592029),(1483,2150098845719631791801134525636612),(1484,9445872512250003554356),(1485,963868736682508340),(1486,1477220814649696264),(1487,896299345753153591),(1488,14430011413),(1489,12886466733),(1491,136904298913985),(1493,135254360244374),(1494,1117010917370028164),(1495,1153058405080047668),(1497,136904298733751),(1498,136905708314825),(1499,391843406701338644),(1500,136904768757953),(1501,1107994922022486151),(1502,8043748802220925706402),(1503,59380205142064),(1504,68726255124518),(1508,68724174807081),(1509,14906410421716555120693),(1511,68726255222822),(1512,1139516820878950452),(1513,1121520016971981000),(1515,59380406288420),(1516,77378373722804218773110941),(1517,14942250052158476574726),(1518,97867541979188),(1519,35737684926493),(1520,67076987740207),(1521,1711436586065633340),(1522,1121531562179428477),(1523,87971199107205),(1524,115458989695109),(1525,135800424702085),(1526,24696717357),(1527,103366039642164),(1529,7932987261437885997188),(1530,626467786025530756280291500194),(1535,574473094121338893473657421877),(1536,7121298999746992775313),(1537,120960708747316),(1538,1540278906215669779),(1540,123705931047065),(1541,196818420441126),(1542,105565935607982),(1544,103366039478324),(1545,125906027847732),(1547,81917106176028),(1549,35738289143856),(1550,24025800742),(1551,30528992813382848521510932),(1553,35738289143849),(1554,1010273924621897149609019056194),(1555,35738154827807),(1556,936859236700323973),(1557,210030747377814),(1559,68725987049552),(1560,563009331411771440),(1561,1819512527936544812),(1562,1950092727203307558),(1563,1107986125593821247),(1565,900805692213436469),(1566,16643711031),(1567,47834259185695),(1568,4501397412237050896409),(1569,9076662876008936013876),(1570,127558717841460),(1571,1049454175321366676),(1572,1134986279256465449),(1573,30240126787609),(1574,900799095143538729),(1575,2940990),(1576,47833655263270),(1577,209461327659049),(1578,139103322128532),(1579,1139516821281816738),(1580,105562780344361),(1581,562985691576139807),(1582,1153060608466002139),(1584,936859236566106183),(1585,9297978754048064987190),(1586,9298059818841827450941),(1587,22951944259),(1589,125355601207437),(1590,140754200363223),(1592,16712007895),(1594,27716411423),(1595,77380587633867778487451858),(1596,15034212557),(1597,47832447000583),(1598,4612140914978658222100),(1599,53331683106847),(1600,1153060608666992797),(1601,136343133036567),(1603,196819158753353),(1606,1657520382720884781),(1608,982999348172468244482850267161),(1610,3579082725450735714312),(1611,87971467567240),(1612,887312490618208308),(1613,118209782268051),(1614,869296994543485073),(1615,14647012062339038109700),(1616,196819359817769),(1617,15053020599039849799746),(1618,5903647235698736742416),(1619,3129435),(1620,76472970796826987681177772),(1621,68723839246367),(1622,229256563826756),(1624,1396146124611641369),(1625,1261030437598470149),(1626,1720545485649076249),(1627,175926223011881),(1628,24696938544),(1629,196819360079945),(1632,28991823952),(1634,24698003536),(1635,68725987049534),(1637,1396163717401862163),(1638,1396149973036507155),(1639,77380587498725151291490356),(1640,193520556793885),(1641,15054128489496454905885),(1642,11363757328498919055401),(1643,105557411749943),(1644,120960373202996),(1645,1139534415212519476),(1648,25636036639),(1650,16643514423),(1651,8597128604234179313716),(1652,6510215216),(1653,29319661219451688064376857),(1654,139102315454665),(1655,16643530815),(1656,14765039668),(1657,25636069407),(1658,84627611602420354080899078),(1659,1031445275578392782),(1660,208924121587772),(1661,208915598712892),(1662,76171477229694629965070496),(1663,208915598762076),(1666,188022327025683),(1667,208915598712924),(1669,66498852615649448935235592),(1670,2804229396311583113222),(1671,6088105614258915713032),(1672,24025980966),(1673,9335061425821332537372),(1674,5571353603409503920153),(1675,118210989957172),(1676,195720318328900),(1678,119696643127111071534956573),(1679,968374535937269895),(1680,3129451),(1682,25636118587),(1683,7220842382678651786947532222218276),(1684,1031445275376517253),(1685,120960708026389),(1686,1135044009725001825),(1687,108312969494662),(1688,1333088032240345093),(1689,11437373169107630104601),(1690,120960708714548),(1693,3129443),(1694,1010196854899879905402200621122),(1696,1139536614437609678),(1697,616563056600947145166629912669),(1699,1044945627757215825),(1701,14905446628855839596585),(1704,2398355982998930006024),(1705,9150584977888808198276),(1706,968389382095954055),(1708,67074571878460),(1709,549474892828336157),(1710,126035128867268016761905172),(1711,4612140935322240884772),(1712,3383358),(1713,4362584112),(1716,227053513662486),(1717,238045945315336),(1718,27716411433),(1719,106115154288692),(1720,139104865722574),(1721,11363757335096324431892),(1722,26296830094016060927975446),(1723,7379260619023351980057),(1724,1026936177184374916),(1727,1008890439170834528),(1728,74357129229057802105979026),(1731,6510313534),(1732,14429167637),(1733,1441220604597878837),(1734,7637744768020833730696),(1735,563003285104402461),(1737,68916667843341699014639769),(1740,193522435891229),(1741,9335174010317412245661),(1743,436889298781020180),(1744,62569032400989367489888392),(1745,100616321081396),(1746,106113879220276),(1747,1121517264769810484),(1748,9298280545261885071561),(1749,2398346975800010866710),(1750,202866405638224),(1751,1121523861571182644),(1752,3726548576804404535316),(1753,41875225674210250540883216700263170182),(1754,8560226109437932347527),(1755,3129469),(1756,1044949476249747589),(1758,4362469407),(1759,4362412063),(1760,100059920646185),(1761,2398355982998930006038),(1762,68723839320112),(1763,13154541620),(1765,4612235516962333753385),(1766,8389435433),(1767,1135007168433930281),(1768,1135032462637187113),(1769,9187478466033005797508),(1770,8188076124),(1771,55529699729449),(1772,117653516066857),(1773,1067478469435760772),(1774,117651435364375),(1775,563005482785480740),(1776,139104933036225),(1778,68725987041340),(1779,10551830374376292950030),(1780,1396151622304153647),(1782,421967748591690496340042742049644080152580),(1784,1612482187222589519),(1785,83568722632728),(1787,262464748901864311817639362599),(1788,14429757573),(1789,563017030879158301),(1791,87971198992517),(1792,122060220711091),(1793,68726725247056),(1794,135802303840308),(1795,139104933036257),(1796,1121518367771648162),(1797,139104932864183),(1800,1107986123714625588),(1801,10537312390),(1802,968374535937269908),(1803,1459208065542299657),(1804,436896997980053512),(1805,53332488618046),(1806,9076622340863711936647),(1807,188024743452694),(1808,436899747228958742),(1811,968374535467376775),(1813,1657384043010334737),(1814,436899747228794902),(1815,486442092244508689),(1816,968383883329609862),(1817,9076766473647127969926),(1818,1013416029299310728),(1819,196819158687817),(1820,25636118559),(1821,53332488618032),(1822,968361891083649159),(1823,193520556695625),(1824,9335174025162362724404),(1825,87971199090823),(1827,122060220457095),(1830,4612172460519632535612),(1831,122060220211335),(1835,5756068781163868618805),(1837,139104932782273),(1838,53881908805654),(1839,139103523020852),(1841,8188166224),(1842,14765670469),(1843,14765711556),(1844,9297861653862831333392),(1846,47834058006536),(1847,14765154356),(1849,195720318328868),(1850,436899197472710678),(1852,563003284903239740),(1853,2398261396959851085832),(1854,1261055728110739476),(1855,14765670533),(1858,10330568524685056909337),(1860,14020390255875379257397),(1863,120959769223301),(1865,936859236700397701),(1866,3383421),(1867,123709756219444),(1869,196819158425641),(1871,16980582625),(1872,125908175888532),(1874,1950091627557437460),(1875,1932078327082991638),(1876,1108009218089869462),(1877,13171538247721515458585),(1878,116009483796532),(1879,1108003719927685270),(1880,1013416029299327124),(1881,47830702170131),(1882,3579082717203190243353),(1883,139102650605716),(1884,14094540948),(1885,2531453),(1886,436899746758975519),(1887,100616321048628),(1888,14647012049144898576388),(1890,2941237),(1891,1441187619047546897),(1892,968384433085546649),(1893,210015110045751),(1894,1024067),(1895,824242854582861956),(1896,138546787024920),(1897,135254830145734),(1898,1108007568553951367),(1899,130307430326444),(1900,1441187618577842207),(1901,136904097587335),(1902,2287643990609361059862),(1903,120960708747417),(1904,1108003719927357575),(1905,486444291670540356),(1906,262470492037476332793527459884),(1907,1139547610292166804),(1908,169881324937257),(1909,8412616109905939562548),(1910,1387141674270367764),(1911,8560081976655523029127),(1913,139102650998985),(1914,139102315061401),(1915,139102650605721),(1916,1153060607593439420),(1917,1112516666678911140),(1918,138003609215111),(1921,14765236371),(1922,1720563079982604313),(1924,14698127508),(1928,1396151622304153622),(1932,74959894790674969426403409),(1934,932334193576419462),(1935,1108007568822427783),(1936,8228180212511533465736),(1937,15089999660526313381934),(1938,2695489),(1939,16644489303),(1940,193520556802127),(1941,196818420441139),(1942,869283245211238424),(1943,9150575962989415014534),(1944,125908847091913),(1946,84122706968709),(1947,122060220588185),(1950,905324141154082951),(1951,8389402716),(1952,77380587633858430155210914),(1954,135802840621203),(1955,1391748627990749209),(1957,104465886683271),(1958,130872934979979741818593305),(1959,8188076112),(1960,23623114829),(1961,53330676277265),(1964,6510272585),(1966,136904567087273),(1968,1135044010329170112),(1969,562985691710455849),(1970,123160269398222),(1971,140754200338601),(1972,74357203052068943492169878),(1973,120960373203097),(1979,15385575404921151725609),(1980,963880277930328145),(1983,7139715221655244070559828821950492),(1984,4362567711),(1985,6778503206),(1986,262460819745340580137078677510),(1987,812186593374775197870089355313),(1990,262470492037476332790507159556),(1991,24025391142),(1993,11363649242107862130708),(1995,13577812523738041229360),(1997,968389931113570457),(1998,139104932864215),(1999,2398346975799809400854),(2000,120959769190533),(2002,990906280721301637),(2003,3209981195944106106905),(2004,983009019209995691254937231378),(2005,87971199082632),(2006,1013416029299212421),(2007,1387137825576951828),(2008,2398355985748178935828),(2009,14647106643980540108804),(2010,202318528946224),(2011,2150158270771006118245676999884844),(2012,454893802491346985),(2013,106113409425558),(2014,15090976931199420915716),(2015,118207768846472),(2017,968374535937269896),(2019,139103322169540),(2021,139103322169477),(2024,3726535069304258691113),(2026,4612077870081903075364),(2027,262463237560108839246212947972),(2029,10920801280799883427865),(2030,7600959387707968512150),(2031,130868618288730361684992008),(2032,869283245211238428),(2033,486444288784637993),(2034,563005482449936425),(2035,68723839303735),(2036,9076667379610442629270),(2037,436893148682616849),(2039,11363487112520941248532),(2041,1783483730447704105),(2042,11363433064927097757716),(2043,196817279442985),(2044,76167972019532010070442038),(2045,68723839262749),(2046,869283249036984348),(2048,436893148682518559),(2049,292766964819337236),(2050,963839045505916981),(2052,14020088505352482988085),(2053,35738154770463),(2057,195719848296484),(2058,725163654659670032),(2060,27717460055),(2062,1013398437112578076),(2064,869299743725289634),(2067,477901076671890490673880834183),(2068,114859316620756203868667949),(2069,14631420108),(2070,1112516666678870180),(2071,68723839303711),(2074,905329639316234393),(2075,2809894),(2076,74356059173768746019111074),(2079,8265109703064537825376),(2082,226506643906596),(2083,32039855025575894636969988),(2084,53332153065494),(2085,3579082729299630088217),(2086,196819158491183),(2088,6510157886),(2089,454896551404675113),(2090,136349106315345),(2091,14906410421716555063325),(2092,8560253131035562279046),(2093,1135017065582436439),(2094,2150158273491163044391430960373764),(2096,195724143591525),(2097,74356280534697629862477956),(2098,9298185939429985140790),(2099,684615867199520792),(2100,136905708314793),(2101,193520556802065),(2102,23019839638),(2103,138555176222816),(2105,819690869933645853),(2106,11363937476332505939988),(2110,202316649463825),(2113,27649736784),(2114,2398324456700751585302),(2116,10537312308),(2117,77380587498735597725696160),(2118,235851083300934),(2119,3383463),(2120,9187527987482803634230),(2124,1607818055877165076),(2125,1153058410315161801),(2126,1720510309868027955),(2127,1391626030229389320),(2130,3383334),(2132,3121277),(2134,34088551882793),(2135,1261055727171215367),(2136,16711950460),(2139,391848905400557599),(2140,75263934125553948018868278),(2143,1842030526073356337),(2144,1116928445742751764),(2145,1819512527936528437),(2146,122105418783588137755312148),(2148,1139547611433074913),(2151,9298127371192272715900),(2155,16912449632),(2158,1819630178432196661),(2160,1139548711078707401),(2161,1819630178432196668),(2162,14905446628856040898589),(2163,1000348642941646050462498267156),(2164,1026935627428962436),(2165,107604728577300715888910341),(2166,1387141674538803220),(2167,871547570499917299766064627716),(2169,11807303351597028188180),(2171,15975335260535250034708),(2173,125908712800453),(2174,74356870952060642312658969),(2175,139098757685269),(2178,188022595969046),(2181,436889300391919657),(2184,8264843959344669630517),(2185,100615851286673),(2186,900788649783205936),(2187,3726535066004918345753),(2188,1108003719927685143),(2190,11363649245956488470569),(2191,55011880739633654969933878),(2192,1771072099553237975057),(2193,14765744324),(2194,16980336836),(2195,1117002668414541833),(2198,563003285842821180),(2199,3210003715043230982169),(2200,3210003713941840248852),(2201,3210003713942108708886),(2203,229259248238693),(2205,139102650605702),(2206,8389435452),(2208,454897650916302889),(2217,60451899227814768448708632),(2218,871541827770093105021299245060),(2222,193520556679197),(2223,1585320400316342301),(2224,123151745474615),(2226,196819360079951),(2229,25636069431),(2232,84122638991388),(2233,66497672316802844511502468),(2235,202317320953929),(2237,15089733919008555704326),(2239,2150096367723601017846802868920326),(2241,68917036863802562450096260),(2244,109964048392256),(2245,9298271529816292950212),(2246,2150098845719558013830939430526982),(2247,1044949476249731207),(2248,1441220604597706781),(2250,188022327025671),(2251,435607954788752551008007783661828038639622),(2252,227054989811719),(2253,202317387800621),(2254,123151745278007),(2256,110511187476613),(2258,35737819324457),(2263,16980353230),(2264,139103322161238),(2265,436893148481249302),(2266,436893148011290649),(2269,983009018693486863787871092757),(2272,37783433354932895636430868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2696161 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x60c0d1c2e117dd 0xc6e72183828307 0x1c645f81af00e2 0x6bc1868c6b0211) (w 0x4240fd831a8213 0xc1c45f82e300e2 0xc1a038c183035e 0x13fc721816b1736)) (q (w 0x1c603881bd0082 0x390c0b880330705 0x21341de88cc8213 0x20d429c8ab88307) (w 0x7ee31e88d510aa 0x54a18dc1830081 0x5ac02084ff1032 0x135e0de8b6f1c86))) (q (q (w 0x3ae487d84cb1065 0x3a5c5ee81ff09f2 0x327457682a30296 0x2e6c00c80e3145a) (w 0xdbc02084ff02a6 0x390c038836106da 0x27a00cc1bd02d6 0x6f471a86971c86)) (q (w 0x6626b801901c7 0x40aa071c4d701c5 0x21940e88583005e 0x3a5c044807d1dd6) (w 0xf3400780e31c6a 0xd841b6836f0032 0x6626b81bd00e2 0x10427f8a1102a5)))) (q (q (q (w 0x640de8e4302d6 0x7ec495401989ae 0x1c41b885ed06de 0x8cc5d7402f8032) (w 0xbe00c802f00fb 0x2322044c0190635 0x2ec40f8ca509b2 0x20646e3809f07e2)) (q (w 0x369c19980630a5a 0x24721817105a2 0x2241e785ed0466 0x6433e804109fe) (w 0x660388371005e 0x14e441a852d1b4d 0xdc431e85ec805f 0xbc19d8aa500e2))) (q (q (w 0xdbc1b885ed0466 0x4f4084402f80e2 0x3afc03e85fb079e 0x1c41b685072042) (w 0xbc49540418032 0x5a471a402f8082 0x6409e81410706 0xbc0de816b005e)) (q (w 0xbe04180088033 0x20ba00cc1110031 0x4fc42c40419036 0x1f65d388cc80e3) (w 0x13845f490cf065d 0x38c477085568107 0x15da044c4e1028a 0x243b8845b1a86))))) (q (q (q (q (w 0x235c67081d90f92 0x6448b84bd0112 0x27e40ea815504b6 0x20c83784e110ae) (w 0x20e3148e5b18e2 0x2476481d911ad 0x396c42b80831412 0x215a041c0190c52)) (q (w 0x64004809f83b2 0x80c0e088568177 0x26c30c874f17fe 0x6405d8a090b8a) (w 0x3d6448b8011126a 0x2ee041906f001a 0xe143ca908f0639 0x130c070c0e10c06))) (q (q (w 0x38e53487f11892 0x138c0d780431b65 0x1d3c200809102e2 0x5047fc810f1f42) (w 0x27ac00480e3027a 0x3d6448b80bb11ae 0x41bc041800d03aa 0xe7c7ac88488177)) (q (w 0x3e5a071c019215a 0xd9451c8c9d0f2a 0xf6c1eb8ff7054e 0x38c48689a7082a) (w 0x96c8568385073e 0x2400c800d02aa 0x20c1da80bb0cee 0x52e63b866081c7)))) (q (q (q (w 0x197c2fa82c90159 0x315c1009026815b 0x2b4331837506ca 0x364c27c810f1e3a) (w 0x3d9c0a591af0ab6 0x20c0aa825b0032 0x186430a867713fe 0x2332056c0bb1bc2)) (q (w 0x2b407188c91eb2 0x27fc1da8083001a 0x1c22056c0bb0cee 0x18bc22587db095e) (w 0x3d143b380850846 0x1dc483587da81c7 0xdfc0b8877f0372 0x641f884f3088a))) (q (q (w 0x233407188cf0a5a 0x1d3c31c89ff076a 0x33b481589b50012 0x440a5852d1312) (w 0x378430a8619015a 0x1da2071c0bb0cee 0x112c2578577214a 0x3d141c180850846)) (q (w 0x2624676902b0e9e 0x1864008814b0a5a 0x38c1058de10c2a 0x19dc05689b50012) (w 0x1f7c18b41698176 0x13cc222816d023a 0x440a5863902d2 0xb5c6f086150c32)))))) (q (q (q (q (q (w 0x24071820b0032 0x2ec33b80ad136a 0x3284102878c82d3 0x5a44928927105a) (w 0xed4041800d0032 0x446f086191dea 0x19dc05689b50012 0xbea041c0e30176)) (q (w 0xb7c36680791a62 0x1f7c36d86f7083a 0x3247ac90a51792 0x82c31e894d05ae) (w 0x87404140798012 0x3daa056c09b0b8a 0x2994328882f0a5a 0x24946db87c312da))) (q (q (w 0x20c31e8019015a 0x282430c82610022 0x299481a882e815b 0x24946db87c312da) (w 0x4413080ad0bc2 0x15da056c0830032 0x5c429680951632 0x20a40d7810b09ee)) (q (w 0x25b43b8861914ca 0x243c3e187c920d2 0x2b400c8f591b6e 0xf9205dc0830bc2) (w 0x25b4532882f035e 0x116c2708db70f86 0x2b400c80bb001a 0x163a05dc0830bc2)))) (q (q (q (w 0x213c5a0852d13c6 0x35e4085804106b2 0x2ecc5f586191592 0x24940de867b0c6a) (w 0x10604185e10032 0x38e32a8b3705f9 0x4240b880a901bd 0x3ff44168fbb0216)) (q (w 0x1bdc071833b06b2 0x76c0f78e950f62 0x23340e285ab05ae 0x170433d86170c32) (w 0x1047ae8f6720d2 0x18f400c85df0176 0x2492020c0ad0106 0x19ec48785ff097a))) (q (q (w 0x1864112863520d2 0x20c27e84f707e2 0x20b433d83dc8153 0x180425e82a71ffa) (w 0x2a408588290bfe 0x194419d83590a5a 0x1ec43bb87950ca6 0x10474a80190106)) (q (w 0x106041863d015a 0x2012054cdb70105 0xf241ac816b01ce 0x4747dd831d105a) (w 0x80c103820d0a12 0x105464385bd0c1a 0x24944ff8011121a 0x55406488cd124e))))) (q (q (q (q (w 0xa1a056c0190106 0x3eec75882cb01ce 0x321c3068509023a 0x2ecc85c88d1082a) (w 0x55406483b1015a 0x1d5c3e58af70c9a 0x1de447b87c50f0e 0x25b45b680410012)) (q (w 0x20c31e80a90f86 0xcbc04440a98032 0x1f4044c1451d92 0x18a44fc84e118e2) (w 0x2a602080a9001a 0x2f22056cba71099 0x4448680bb882a 0x99c77640df924a))) (q (q (w 0x1864071ca2312da 0x18d41eb833b0e5a 0x2b400680df0cf6 0x42b41c2839f1e5a) (w 0x640aa80a91fca 0x10400480830c7a 0x1e42e88b768153 0x37e2058b84815b)) (q (w 0x205c7dd810b149a 0xa9c056800d109e 0x554071833b07a6 0x42b41c28fe50c7a) (w 0x2dac4b68a6513aa 0x20c02080090416 0x1e2056c0190152 0x1384387800d0ba6)))) (q (q (q (w 0x18f40aa80ad09b6 0xb5c05480410106 0x1e6041872d0032 0x13844fc86290111) (w 0x102c347408998e2 0x42c0388143170a 0x233c41080111f76 0x1f0c4b68a650112)) (q (w 0x96c00c8db71b9a 0x104004808302aa 0x2322044c0790152 0x3b3a056c8cf0022) (w 0x6bc7dd8b5f1e7a 0x2902071c011105e 0x20a48898b19189a 0x25b453280ad01c6))) (q (q (w 0x36dc7ac87c31b9a 0x2a403c8089001a 0x20c00c80410012 0x299429c896e8083) (w 0x1d34458800880f3 0xd6429c86568107 0xe9c7a0893e8113 0x12fc2ab831d1b1e)) (q (w 0xcac46a87ef1256 0x15ac7b28529106a 0x6476a8ee11d5e 0x6f47dd84830082) (w 0x96c347814302de 0x122a054cfbf02aa 0x38e00c82530402 0x104054862d11a9))))))) (q (q (q (q (q (q (w 0x20d46c780188153 0x24ac48a84bf1f76 0x1043f7816f037a 0x3bba084c1430906) (w 0x290c153823f0b4e 0x10341cf90ad0012 0x12fc42a801908ba 0x5bc0de892b122a)) (q (w 0x50c24180410fde 0x35c427a856b02d3 0x129402f8109127e 0x50c0b781bd0152) (w 0x5a489241098082 0x24fc03084ab0ad6 0x12fc7dd88351b1e 0x1fbc0de892b122a))) (q (q (w 0x50c0b780190906 0xf3c33341698082 0x429484141c58cc2 0x1dd20e8c1c50bbe) (w 0x21541cf8577186a 0x10400c8915097e 0x80c0e8852d0406 0x22046c7893f02d2)) (q (w 0x20d405480190212 0x24ac48a84bf1f76 0x1043f7816f037a 0x22084c1430906) (w 0x16a41058169848a 0x7146ed81d10b46 0x262c49f8d7109ea 0x3bf47238427073e)))) (q (q (q (w 0x24ac48a84bf0212 0x6441a88550fde 0x120c7dd80a90082 0x4260a1816f037a) (w 0x2e44d782030381 0x44499848301c6 0x3efc505851110aa 0x560208143002a)) (q (w 0xe7c00a91410011 0x42400888551266 0x5605480410032 0x2a2c5b6839312a1) (w 0x1e544b68a39130e 0x17fc29a852f0f2e 0x18f42f085931c06 0x9c06940a9897a))) (q (q (w 0x34e4f789828173 0xc41b482150539 0x7c41708b111822 0x38e3158e108063) (w 0x2152084c2551095 0x38a0e8c8571f3a 0x330407386c115c6 0x98c42484bd08fe)) (q (w 0x2162071c4ff014e 0xc405e89eb111e 0x215407180091006 0x2134316883b05c2) (w 0x2722018c85703a2 0xe435b815d0326 0x2443c9019023a 0x3d644248a09176a))))) (q (q (q (q (w 0x3a7c56b884d102e 0xc442588550c56 0x215c42288510762 0x13d42af811a8063) (w 0x127c58f403989f2 0x38e2ea8e88817b 0xb1a0e8c115080d 0xb8481c41ef8366)) (q (w 0x81600b858c8403 0x36a10ec62b1c39 0x3c5fa40db81ba 0x8ce1f08a1281bb) (w 0x3572014c3e10051 0x640b34245869a 0x8a6008822882cf 0x3faa129c52f12e5))) (q (q (w 0x784001425b8986 0x9862f38f868007 0x201a133c2d7143d 0x1ed4429429d93da) (w 0xb261648008858f 0x220f6c1ed0011 0xb3c00442c38586 0xb3e2e080088597)) (q (w 0x22168c5c50011 0x8ec00442fd8b86 0x25604a80088477 0x2204cc0990011) (w 0x23c004409b8136 0x22e0458008811f 0x2203fc07f0011 0x7c40044087810e)))) (q (q (q (w 0x85610a800883e3 0x2210bc2170011 0x8f400440938126 0x86610c8008847b) (w 0x22120c2410011 0x91c004423f847e 0x261218008848f 0x7fa10dc21f0435)) (q (w 0x87c0fe41ff843e 0x90e10f85ca83fb 0x15a210fc21f0b91 0x139c348431b88c6) (w 0x16bc14081fc8657 0x4446e41fd8b56 0xd3453b428191c6 0x1d743e58f048667))) (q (q (w 0x57c01182fa86cb 0xddc2a7415f81e6 0x1e2c09843758c8e 0x2c45543938f92) (w 0xed62b383c2874f 0x157c50b8d551e5d 0x11c05843c389c2 0x1fbc8938b9c808f)) (q (w 0xac21b43cf922a 0x30145c98231041a 0x1dc20a8757154e 0x75a1edca8f15d2) (w 0xf3e3f783cf1e4a 0x1d1c39784b30861 0x1b40338b570d2a 0xf76613885480db)))))) (q (q (q (q (q (w 0x8647a5823f054e 0x33c02780ca87c3 0x32e7938920809f 0x5aa1f2c5330b99) (w 0x23c7d6440781fe 0x5bc0a08382884f 0x4f420344319f56 0x10c47a58382880f)) (q (w 0x116e5a78806886f 0x1176218802f0705 0x2f9c68f80fb0705 0x5140d784639c2a) (w 0x3e6c7708e328907 0x122e0a2862d063a 0xb1a252c08f1e69 0xbc00a42c78bc2))) (q (q (w 0x2eac7578fdc8957 0xbea259c62d09c2 0x2ef226bc0eb05b6 0x2eac2ca82e911fa) (w 0xfec5f985130f26 0x3554316887b0802 0x50476744db89c2 0x13ee1c78fb089c7)) (q (w 0xe3c5b186b50755 0x14061678c70871f 0x141e04980870705 0x3542284c1151ba5) (w 0x18da285c0770576 0x3ecc133451385a2 0xa133c7470de2 0x1c6c65b4003870e)))) (q (q (q (w 0x157420284fc8a2f 0x139410e83828a53 0xc1b3421d8c4a 0x1b8418982df1bd2) (w 0xb5c37b86fd12ce 0x7c475f40038416 0x5ac04a81c685bf 0x185c00341c782da)) (q (w 0xffc2df8bb514ce 0x150e20780d08627 0x153e4c389cb0f45 0x223a2abcb551099) (w 0x3d942b18eaf022a 0x18a45c28e670a42 0x261c615456189c2 0x389c00a45639472))) (q (q (w 0x12aa00ac4e10016 0x1f9a255c00b09c2 0x29422b4c3971d8e 0x344c496456f8816) (w 0x15fe6ff84308ae7 0x80c2c1c2a7048d 0x16260f98dae8b0f 0x2e222c5c2cf13d1)) (q (w 0x7c4186458d882a 0xb3c2c44599821a 0x3afc10e8c468b13 0x9342cdc9e90222) (w 0x418c3fb8382849b 0x4646fc894a8b3f 0x103c62789a08b4b 0x370a2d4c6291756))))) (q (q (q (q (w 0x1a0431c45ab8576 0x3e4c76289a08b5b 0x114c22582d1081e 0x7f631081fc8b63) (w 0x23322dec4e11c65 0x2eaa02ec05d152e 0xd4570405580aa 0x1460288054806b)) (q (w 0x399c6e980d71ed1 0x15631484e1170a 0x15b417281f30611 0xc84150821a81af) (w 0xba40a38c9b0437 0xc86257878285cb 0x4f4174821b0645 0x18ac04280910f26))) (q (q (w 0x170631585128437 0x104470858d1099 0x24340c1858b124a 0x170e04781708b1b) (w 0xa6e124829b02d1 0x16362c685c10305 0x171631b862b0305 0x16340208dd711c1)) (q (w 0x30a22e4c5bf124a 0x290c5c484af081e 0x4f43c9884d072e 0x24942e488cd0282) (w 0x23842e282bb0b7e 0x298a0a0c58d0082 0x2334114810b2222 0x39c02088e11bae)))) (q (q (q (w 0x16fc492814102da 0x60a0a0c58d0b8a 0x5062c681410436 0x5040c1c3f31219) (w 0x86e0f9894a8283 0x3ed2114c1411255 0xd14876458d855a 0x172639283f88b8b)) (q (w 0x23c11e837d0705 0x144c0c1423d805e 0x9dc12045cb8c56 0x78453c45cd863e) (w 0x349454f45d380d6 0xedc38c898707d6 0xf2a1dbc2bb1866 0x1bfc51186bf0e36))) (q (q (w 0x174c34983b71fde 0x7f427a43b78576 0x35fa1f5c5bf07fe 0x40fc5078515084a) (w 0x50448c862909c2 0x28b410a82008baf 0x7b4124436d86da 0x90410b805304ca)) (q (w 0x101c213845c80a7 0x23c1c141bd837a 0x7b44634241805e 0x86403f823e880f) (w 0x11768bb8910884f 0x176e10c814912c9 0x24621bdc37b080d 0x42fc22b44078452)))))))) (q (q (q (q (q (q (q (w 0x17ae1018c0a8bbb 0x15e22f8c64f0bfd 0xafc83e45f3896a 0x17ee101823e8bf3) (w 0x6c404d8b5f0861 0x17ee0ed85fa8863 0x17e0b4805f0535 0x1352302c2cb1801)) (q (w 0x33c6c682890902 0x101c40540a5814a 0xa2619d8604819f 0x1ffa240c2e30609) (w 0x1a4226ac8c30032 0xb5c66a4605828a 0x238c00c880c8c3b 0x19742428afe8c9f))) (q (q (w 0xe0a242cd350222 0x2d7203fc07f0116 0x4848cb408b8366 0x1946249902a8243) (w 0xe0a32bc1151a51 0x44475c465b8e9e 0x17c4143465f89c2 0x15ca2f8c4bd059a)) (q (w 0x2dca2b9c34d0696 0x3540bd4661869a 0x180a06ac1ab0352 0x27da0bdcc4d1632) (w 0x9bc17d41a98742 0x5143fa426f85f2 0x198e31685128743 0x43ca336c5131191)))) (q (q (q (w 0x35233cc72315ee 0x358c3e582910d96 0x26b206ac24b0352 0x34ec6f8424b8962) (w 0xa463ba878d0f96 0x1fbc89384bf1a15 0x49c8d94687922a 0x1a4682889148d1f)) (q (w 0xa4439a872321b9 0x1a4234bc7630a82 0x474069469199de 0x235431d88810722) (w 0xf0c781814b1416 0x3c27080211366 0xec429686830d22 0x15c463c414b8ae2))) (q (q (w 0x1a44280840c8d23 0x1a9662588488d23 0x9741b546ad9192 0x40ac56082eb04ae) (w 0x10942ca8451093e 0x3bcc798866305a2 0x44ec78180510d22 0x13847048e671cfe)) (q (w 0x3c296814b0c52 0x95e80188d48297 0x400a0a5c14b0275 0x165406d425d8696) (w 0x3bcc79880dba056 0x22bc08d85bd1d5e 0x22ea175c4e11cae 0x39fc280836b8a26))))) (q (q (q (q (w 0x18a42708e091cce 0x3c2b8852d0296 0x198e0938f9e8297 0x1abe5668b970df1) (w 0x3b0205fd1bb017d 0x1d1c05f811f0b6a 0x1c8435d87711c7e 0x2fe1a68d8b0e3a)) (q (w 0x21522dace7f1aa5 0x1ace49f86b19956 0x1c9413046b58296 0x17741598413049e) (w 0x2a3c3cd83bf056e 0x1dd43b6876f0e46 0xec4696424f8712 0x2fc127857884c3))) (q (q (w 0x244a05fc4bd069a 0x35cc1c382b7004e 0x362c1df8de9155a 0xd343918aef15ee) (w 0xb3c319402785ae 0xe1e16b8662849f 0x52e35a814b04c1 0x9860f1909906fd)) (q (w 0x39c6558d9f1091 0xe26296814b141e 0xdfc209c7bf0cd5 0xfc4655884f0c7a) (w 0x52c1c48e671e62 0x12f452043898a5a 0x1fd22eec8070576 0xe245078cab22e2)))) (q (q (q (w 0x40021c4c52d0a72 0x150425887351a96 0x11d454845418ec6 0xf2a2a0c5410d92) (w 0x49408f87230d82 0x147451e82350f96 0xcf412585410c86 0x47e03b8f81072e)) (q (w 0x49615d84bd19d1 0x52c48a811f10a9 0x47e1c48903126e 0x13d42c983f1183d) (w 0xf0c49980e711aa 0x20d408f8021141e 0x24fc270814b0a5a 0xa44162411f8712))) (q (q (w 0x58c35f86c10e42 0x240c49b891500ee 0x13d41f882608497 0x3c412580211266) (w 0x47c29b85310696 0x47e0a5852d09c2 0x4ea125c34b2215 0x204c1c4893f1dee)) (q (w 0x3ee446b411f823e 0x245c7988d55126a 0x384c085881508fe 0x98615d84e1141e) (w 0x36f4424847f0fe9 0x355442042918576 0xaec8d28dbd0522 0x283c77b8e1309c2)))))) (q (q (q (q (q (w 0x245a130c52d04c2 0x298c49a824b07fe 0x14b441b87d51cce 0x27a4467429184c2) (w 0x92c40b42c58486 0x109415d8dbd1092 0xe0c31481431756 0x138473f8a0f01fe)) (q (w 0x283c73f82eb0a5a 0xa44296862909c2 0xe240a58d8904c2 0x514231411f823e) (w 0x283c73f82ea8297 0x986314824b89c2 0xa4615d8dbd1099 0x2492175c9f90cea))) (q (q (w 0x223c02e43899f3a 0x249c14c8c330b52 0x384c2808f9d0712 0x18a42708a0f1cfe) (w 0x193429f873505d6 0x1760c2811f0a5a 0xe261a68b211099 0x41ba1e5cb21109d)) (q (w 0xd341e543898712 0x159487d834d227a 0x283c07383890ace 0x3c8378e091cce) (w 0x17608f852d00ba 0x30aa1c4c3911ac1 0x15a21e5c7850f86 0x158c51981ad0e32)))) (q (q (q (w 0x469446681450296 0x4c1724463830a 0x134481540138c52 0xe5c7b142e58996) (w 0x1f3c59c44cb8fea 0xe3a268c2bb1ec6 0xfec06d438f8416 0x46c2de8eaf1e62)) (q (w 0x283c73f88af1cae 0x36e31484e11cce 0x21321fdc05d0a5a 0x122a28ec5732016) (w 0x16a44668541870a 0x140449285732006 0x39c2eb903f0a3a 0x15a62708a0f1cfe))) (q (q (w 0x5c2c08859086d 0x5142708e091cfe 0xe5c420800f13fe 0x1f548d28f63070a) (w 0x10de2b48f9d20de 0xe0c2c082411c79 0x283c73f863501fe 0x3c31484e11c12)) (q (w 0xfec2b484370ae7 0x17608f852d00ba 0x24ca1fdca4910a9 0x2154055840f1712) (w 0x3f2c316888f0fee 0xe4438c8bca886f 0x1cd421b88d50712 0x3f2c5b0853f0706))))) (q (q (q (q (w 0x24ac0c289370c9a 0x174359805d023e 0xe065d18380823f 0x204c078834b2181) (w 0x10dc12b453f906a 0x20d40e7834b1596 0x17408f813a839f 0x21541cb852680bb)) (q (w 0x22ea08fc34b076a 0x11ec1364257885a 0x1a7467489ad0c8a 0x3cc446e84bd1e9e) (w 0x210a136c52d0b2e 0x355446183b59896 0x2004136825711ba 0x39fc7338e0911c2))) (q (q (w 0x3784007852d09c2 0x17429682612276 0x2bd212bc64d0c52 0x414a130c3930e7e) (w 0xa1a136cfe30e56 0x2372293ca231472 0x238c4dc8f310be2 0x1de43c3879b044a)) (q (w 0x1f0c3e287c715ee 0xfc4073866b0f96 0x18f47338a0f18da 0x239446c88eb0d02) (w 0x15a602e852d11c2 0x16f648b8d771191 0x175e2968f311b3e 0x374410587df1665)))) (q (q (q (w 0x90c21d8bab023a 0x39c73386290bae 0x2a6221dc52d141e 0x20543ff863d0416) (w 0x10ee63689ff0876 0x2c641308c4d1485 0xf141e485a7014a 0x103c1c29021078e)) (q (w 0x1fdc63884b30486 0x399c73f8d55111e 0x14b45078e1300a2 0x14600784e10c52) (w 0xb5c6258db1109d 0xfc402885d71ba2 0x36c50780e71cce 0x201a028c43b0a5a))) (q (q (w 0x2bdc3c3879b0be2 0x1f2c3e287c71e62 0x20546e68db7101a 0x15a402880c9101e) (w 0x14b450780e704ae 0x10d420787f680a3 0x155c03b88cd014b 0x1f147988a8f121a)) (q (w 0x41bc6e68db7124a 0xfc412b80511016 0x36c5078e131cce 0x2a440640518a5a) (w 0x144c25188ba8153 0x38247338e7f00a2 0x3c314852d09c2 0x42940cd839280a3))))))) (q (q (q (q (q (q (w 0x98607c819a84af 0x17a45b68faf0f65 0x10ee1688638886b 0x3e4a125c62d0495) (w 0x46d442a45699dd2 0x23544478c2a8b4f 0x2bbc51c89871962 0x1a1c3ba87690146)) (q (w 0x215448a84bd0af2 0xf0c62588d48147 0x23a429688550146 0xbe2051c05d1256) (w 0x1c1476e8a23031a 0xb5c6588127073e 0x92c46a418d81e2 0x14b442a818d0baf))) (q (q (w 0x14440980a3106a 0x179414782568147 0x26b43b487710c8a 0x15e47a7869d19d2) (w 0xa3e5aa885484af 0x7bc3f784c31e9d 0x174474828f11aa 0x3c31e8539106a)) (q (w 0x204c051867d127e 0x3d3a028c0511256 0x327c0b040a38962 0xfc46a44b196ae) (w 0xa3c46a45f1800a 0x14b473f828f9aa6 0x17c449f84e11026 0x18ce028805d11d2)))) (q (q (q (w 0x198e2b2856719ed 0x261c847909d132d 0x2f8c3de87b115ee 0x235431686631266) (w 0x18f42968855031a 0x23a42f8893f06b2 0x20d4409863300ba 0x195c147418d80a2)) (q (w 0x13842da428f89c2 0x24fc2968855011a 0x23602e88e90be2 0x14542dac40f0505) (w 0x2d5446a862d175a 0x198c0e888551266 0x138404685670aca 0x17c449f863d0a5a))) (q (q (w 0x204c0c6805d11d2 0x22c4499408d80a2 0x138432b8d52831b 0x1445d3808c83a3) (w 0x15967ce906e8a2b 0x14404686338ae2 0x2ddc54582608caf 0x238c2f08283183a)) (q (w 0x25b43c38b6d0946 0x210c3e187c516aa 0x200432b863d1b6e 0x18a402e851511ca) (w 0x3c7044261811a 0x432412186630caf 0x15c483780170c52 0x1a1e6e688e28ceb))))) (q (q (q (q (w 0x1ad60078e090cc6 0x16bc2ef8591177d 0x114c20780330b66 0x19d2201c4031b72) (w 0x17413085150d6a 0x1462968051011a 0x13dc73f84ab0269 0x144296808d89c2)) (q (w 0x215209ac05d11d2 0x5446a826183b2 0x13dc73f80ff0706 0x23a4028852d09c2) (w 0x90209ac13500ba 0x39fc1b54515827e 0x14b42708e091cce 0x3c09a85010c52))) (q (q (w 0x164663f825686d7 0x199c46183810915 0x3504421864703b2 0x399c63882430b46) (w 0x2eac2128eaf0082 0x39fc1c186290286 0x16be50780ff09c2 0x14b4411853911d6)) (q (w 0x4d4020805d11c2 0x14b476f836b00a2 0x14b42b9436b80a2 0x159429686b48b67) (w 0x15962d980410ae2 0x230c2d9ccd72159 0x4d42b2836a8ceb 0x24ca028c05d00a2)))) (q (q (q (w 0x312c42a405d9e62 0x34440cd8130826b 0x2fb442a8f4f19e6 0x28e44c3879b0662) (w 0xdae71d87690ede 0x159640981350bad 0x2b3c48a811700b9 0x14453287bb0ee2)) (q (w 0x38dc13889f680bb 0x19042f48a390f36 0x1da43b786070c7e 0x2b3c73c8aab1c9a) (w 0x240c49b8915097a 0x159402e893e84e3 0x1ca202ec8351256 0xdac5674565a09a))) (q (q (w 0xdae49b8915097a 0x2eb405e80931851 0xdac5de8eaf0a1e 0x156c09a88d50c5a) (w 0x144270854b235e 0x1744958813001e 0x3ca40bc869880bb 0x11e41fb872710aa)) (q (w 0x1dc40cc8197044a 0x1edc3dd86c70ef6 0x31f404481e90f7a 0x10b401089330bc2) (w 0x240c49b805104e2 0x17449f835901e2 0x1764958813106a 0x4d446a83c306d5)))))) (q (q (q (q (q (w 0x174409892b00a2 0x24fc0288f3e80bb 0x439a02ec92b00ba 0x288c4b38a39052e) (w 0xb5c35c86b70d7a 0x2f610c83228127 0x1ba209aca5f1dd9 0x24520cbc34506ae)) (q (w 0x3d1c7c9427190ce 0xa5e010893305ae 0x3abc287842b1759 0x92c2a591af177a) (w 0x3bcc14b88d50c5a 0x844998b7d127e 0x14441a80f104e2 0x138402e892b1026))) (q (q (w 0x34ac64a424b801e 0x245425e807704e2 0x24ac40980510abe 0x17247f9435780ba) (w 0x2a3c6af8fdb0872 0xd1417a86e512da 0x3cc3ba876b0eda 0x9c45678c951556)) (q (w 0x245425e8077126e 0x1441ab893f0c7a 0x204c495824b00ba 0x2354073829684e3) (w 0xa5e27083c3142e 0x3cc2d0804b0aed 0x341c3db87010ef6 0x24cc2f0842d00a2)))) (q (q (q (w 0x16340cb87250042 0xb1c458876b0f2e 0x24cc0f18297127e 0x24dc12582710042) (w 0x12e02e892b1026 0x14402ec63d0c45 0x12c2f8893f06b2 0x427c776424b906a)) (q (w 0xa3a138c35901e2 0x17c43b9428f8cc6 0x24cc68387b1130e 0x24fc4098051051e) (w 0x92c02585550be2 0x3c132424b91d2 0xa3e0078a2c84cb 0xda214bc00f17b1))) (q (q (w 0x3c43742c7801e 0xd16007846085eb 0x40821abc00f1779 0x3c6674369801e) (w 0xf0e007908a86d7 0x2fca1fbc00f22e5 0x3c0f7442b801e 0x10e60078dd283df)) (q (w 0x3c72230c00f09cd 0x3c13b4479801e 0x806007820084ef 0x13b2273c00f0ebd) (w 0x3c53344ed801e 0x156e0078c088a1f 0xcaa2c6c00f1415 0x3c0b3432b801e))))) (q (q (q (q (w 0x30600780c082cf 0x167a284c00f0a11 0x3c189459f801e 0x14e00780528627) (w 0xdb202ac00f00a9 0x3c2e6436d801e 0x14fe29f824a801f 0xee42578cc5128d)) (q (w 0x1e5446087ef1122 0x23541c883890e32 0x198c70981d11dfa 0x12c2ac824b039a) (w 0x18ec06945598a7e 0x204c8018127128e 0xe5c02581cd01ce 0x10dc46a40d38496))) (q (q (w 0x384c6ed885501a6 0x12c0e68fcb1f8e 0x34e2ac853f0496 0x39c46a863d0269) (w 0x14433184f703a2 0x1554270824b069a 0x19fc2a441358096 0x1ef439181d70fde)) (q (w 0x4d449985e12012 0x34c49f834d0aaa 0xec402580510a7e 0x12e02580170496) (w 0x18b43b48c7511a9 0x37c1f48eaf0aee 0x3af446a40d389c2 0x34c6bc84a5028a)))) (q (q (q (w 0x12ac8d7847910aa 0x23a4028808d09c2 0x24ac0258915097a 0x235400a8e30811b) (w 0x23a4046804b04c2 0x245425e8036802b 0x5600a892b127e 0x196a01bc10f01bd)) (q (w 0x26c27084ab1f7e 0x236025801511d2 0x180c46a85630f29 0x29a43f782bd1f72) (w 0xfa453490550096 0x1384010874f1266 0x23a400a808d0096 0xd2c24e40159256))) (q (q (w 0x5609d8014811b 0x34e2b187950bf1 0xe142458ce511a9 0x19543d8898712a2) (w 0xf6449f80510c7a 0xf6449f83590096 0x24fa087c04b11d2 0x12c00a8259039e)) (q (w 0x235441a8015021e 0x47c21b893e826b 0x43c0258e311e6e 0x5c09a8835002a) (w 0x14540b84015802a 0x540d7810b1022 0x902087c8e90096 0x3ee0b7816b01f6))))))))) (q (q (q (q (q (q (q (q (w 0x3bdc49f8ac510a9 0xb5c24188d50416 0x54025848311aa 0x1aca087c10f11d2) (w 0x43c00a804b1dee 0x12e1bf85ee802b 0xe5c56189a50755 0x81c554410f869a)) (q (w 0x4c208fc545055a 0x28e44c38bab081e 0x2b3c5388769023a 0xf4209ac4bd0c52) (w 0x4ee06d86a71eca 0x38ec5f683310581 0x1e6c4c8868b0de6 0x1cc3bc8a39130e))) (q (q (w 0x1dac3b4876f00ce 0x3ac25e857b192a 0x39c27c83f101e6 0x378427084a3026a) (w 0x5402883b10c52 0x203c054881480cf 0x378425180670192 0x13d2033c0150c52)) (q (w 0x157c28481150d22 0x399457e4073942e 0x2eac757840f235e 0x29c43b6811d151e) (w 0x14427084bd159e 0x205a09ac0150c52 0x3c475b882306b6 0x14425e813501ce)))) (q (q (q (w 0x15c400a8f6100ce 0x1cc00a413580ce 0xe84757407389c2 0x36c04691af0ffe) (w 0x18a427080730fe6 0x19c400835b002a 0x1ce0288135097a 0x1a0440a824f0151)) (q (w 0x4d4064880f00e6 0x15c400a862900ce 0x1ce08a80de80cf 0x138425e8629107d) (w 0x2c6c20f87fe8153 0x73e1ad87f4826b 0x18da09ac1351002 0x12f409a41d18486))) (q (q (w 0x45409d41358152 0x7e4259888f01be 0x4542ee8800822b 0x20542b8841f0ffe) (w 0x123208ac0a9026a 0x4540e84135869a 0x5402880670c52 0x16a41c284b280cf)) (q (w 0x52489d8c3a822b 0x18a4251890f022a 0x543568e5b11ba 0x243a0e8c067100e) (w 0x245c08b81d78946 0x54314805103a2 0x1a9440341d180ce 0x36f442441f980ce))))) (q (q (q (q (w 0x2c6c125c8dd0576 0x19c0e881f91192 0xc3c2de41f9802a 0x22cc1e3808a84c3) (w 0x2eac2598eaf065e 0x1cc447408b89c2 0x1f1c3cd817b0116 0x27fc638813b1b6e)) (q (w 0x232448b85710c52 0x2b0a039c80704c2 0x2372045c34d18a6 0x45c487808b00e6) (w 0x19c0e881f9122e 0x16a2033c01500a2 0x18a41c88a97173e 0xb54357407389c2))) (q (q (w 0x20b431380f10696 0x7c73f913b0cb2 0x223c0a489f9109a 0xa6403988cd022a) (w 0x249447a892711c2 0x378428085951f3a 0x3e7440584e10c52 0x210a08ac067002a)) (q (w 0x746199817b96aa 0x1784683887f1c05 0x238a130c92503f3 0x2e9c13042c183f2) (w 0xb041a6805c84c3 0x41bc280826100bb 0x454033801500a2 0x237413481d6822b)))) (q (q (q (w 0x13fc7ce8ba7122e 0x45448689110c52 0x456033801500a2 0x39c0788eb71059) (w 0x24a488c8d4083af 0x18c416b820b18ba 0x18a458d8677119a 0x2382130c1d709c2)) (q (w 0x10e2130c26105d6 0xb067e585530cc6 0x986270826118aa 0x1b0c28480df111d) (w 0x1e4c54780a485d7 0x36dc1f8840b0f8a 0x4ec1758c790ac2 0x155c466906f0026))) (q (q (w 0x29603b826120de 0x81408e82711fc1 0x40aa09dc67b0d86 0x9c62b386630aa2) (w 0x541388b550275 0x4ee03b805103a2 0x5ce39c81731041 0x7741f38af7050d)) (q (w 0x195453087850f7a 0x19840e8c63d0d36 0x2e9c44780df01ce 0x103c09d874502e6) (w 0x195c3618ed30aaa 0x41bc0528bd304e2 0x18a402884ff04c2 0x45403b801500ce)))))) (q (q (q (q (q (w 0x267c0eb8e7a814b 0x24940f181f9125a 0x174837413b80ee 0x18c409d90c90cf6) (w 0x18a402880a50486 0x17600a811500ce 0x223c5778b330ffd 0x39c32a80df0f7a)) (q (w 0x41bc1ac80d10c7a 0x154c08e840f0fe6 0x195c3618ed30aaa 0x203c064862904e2) (w 0x7e483740a59016 0x2f4c052880d1f3a 0x19c028805d1016 0x81202ec015022a))) (q (q (w 0x90c48b8271053a 0x19ec4648631000a 0x92c5e986291766 0x454033805d121a) (w 0x27141c9405d802a 0x210a033cbab081e 0x29602088c31d7a 0x4560468073105d)) (q (w 0x2102033c62900cd 0x514052835b022a 0xe04654406780ce 0x2eec8d78ba318f2) (w 0x38c479b8bab1d5e 0x138477a81450916 0x3bd425e8066814b 0x174280805109c2)))) (q (q (q (w 0x41c40b4067802a 0x40540b8816f149a 0x41e1c8808d1436 0x17402080671ec1) (w 0x1cc4664067802a 0x14044928629014a 0x7e4496804111c2 0x14040288067124a)) (q (w 0x5c2033c01500ba 0x161476d83d108f2 0x18a431a85730afa 0x5403380710482) (w 0x12d45ed406780ba 0x8441ad8bcb1712 0xe242a381070e32 0x30ea039c4ff0722))) (q (q (w 0x3f0c06987e3035a 0x243403988c9028a 0x13fc13489171c0e 0x244403882410c52) (w 0x1404487804111ba 0x17400a805100ce 0xd140a18eae80cf 0x16bc01b91af00e7)) (q (w 0x18dc34082431dea 0x10431484e113f2 0xd6c420403780e2 0x168c33340a5897a) (w 0x46bc30f83812246 0x1a045dd8ef51a82 0x122c5d58eaf0486 0x51471889e913fe))))) (q (q (q (q (w 0x18a427091a5014a 0x32da01bc0370082 0x2382052c5630e32 0xde02080370a3a) (w 0xd64330901d0295 0x7543d8863d0caa 0x230c0a28e0b0ac6 0x4694083c0410b66)) (q (w 0x14400a805d00ce 0x239c2a08840822b 0x3e740ea810f069a 0xdc08381150576) (w 0x14400a805d00ce 0x41e1a581de806f 0x19c01b80410495 0x144a01bc01500ba))) (q (q (w 0x45c406405d8c52 0x341c2a787b080cf 0x213a087c63d0b26 0xb5c087880d16aa) (w 0x45608b88ce821f 0x3741ab849f0ce5 0xffc7989125235e 0xda06ec4e119da)) (q (w 0x134a09dc01500ba 0x170446b414b8132 0xb5c2b4884e82e7 0x205a0ebc5bf03b2) (w 0x39c0788eb703b2 0x27c314863703ae 0x4ec01b8015083e 0xbec3ef88d2813f)))) (q (q (q (w 0x35b43d886f719fe 0x82c187873905ae 0x39c1dd810e83af 0x4ec01b805103ae) (w 0x27e09d841f013e 0x24d44678b1b11c5 0x138402a8038821f 0xdfc30584128073)) (q (w 0x223401c83f11b62 0x19dc4c4902b1d5e 0x13842b886291186 0x1004749831a8073) (w 0x19cc447849f006a 0x152c8d783571d5e 0xe46aa913b01b6 0x13842b8862919da))) (q (q (w 0x10fc29086728073 0x182c2da40438086 0x100402185b10896 0xe0c73f803505ce) (w 0x235c6aa86370026 0x13842b886290072 0x194201cc263021e 0x1cc433982ed0a42)) (q (w 0x26841f38a6f081e 0x1ddc3728a391506 0x3ae41f8837f0f02 0xe40738b85141e) (w 0x1384131810f03c6 0x20ba01cc42d09fe 0x29b202ac8f901a2 0x152068c1e30bc2))))))) (q (q (q (q (q (q (w 0xb9c200804318c2 0x4c1c18e7f006a 0x193431480d10c6e 0xd62708d550c7a) (w 0x2eac17484eb06ad 0x3ae4200842b0706 0xd40738b85141e 0x98c2ca81151aaa)) (q (w 0x15c427f87450c52 0x19a01cc03909c2 0x1ffc58d881504c6 0x233201cc0391002) (w 0x267c4ff906f1f3a 0x372c46740438072 0x2e8202ac2631592 0x98c00b803509b6))) (q (q (w 0x18f427f874500aa 0x14404f80390086 0xd609d8037002a 0x1a0201ccdbd1081) (w 0x18a484d85bf01ba 0x205a021c3b10ae2 0x13846aa88572276 0x36f4045884f222e)) (q (w 0x10c6de87f50576 0x1448d28dc10576 0xd400a80370276 0x10c00b82908087) (w 0xd601b813b006a 0x10e02083df0ce9 0x1563ee8c5920f9 0x190c32287c70351)))) (q (q (q (w 0x103c4d082830f12 0x3ca42bb84af0896 0xfc402a80971086 0x1e541bf8c8d0f22) (w 0x23842b187690eee 0x164c47280c91c16 0x238c2d988c3028a 0x10402e81550086)) (q (w 0x15408b88ea80ab 0x10402e804311c6 0x36f406990148087 0x10cc052834b028a) (w 0x469415d8039028a 0x233201cc04300ba 0x17402191a5002e 0x5401b80350072))) (q (q (w 0x118c416405580a2 0xd341a5906f1c0e 0xe402a8145014a 0xd4021805d0c52) (w 0x560288015006e 0x5448a8f591241 0x28e42f587aa806b 0x108448a4037882a)) (q (w 0x33ea021c0150073 0x1461ac89970df6 0x5449085f11455 0x3c40498e8480ab) (w 0x5748758a1c80cf 0x235480c86b70eee 0x14c4378845700ce 0x24dc48180f10a6e))))) (q (q (q (q (w 0x19e2c980151242 0x1b2423d84751dc5 0x1d5c0ce408b8ec6 0x24e3e587c50d82) (w 0x248449b8455194e 0x19c0454097802a 0x17c449589371206 0x2512033c593127e)) (q (w 0xa0c1c986090eb6 0x25c033409f8836 0x24cc00a8921013e 0x27847c940678042) (w 0x1ae435b8a23130e 0x14dc4bc87471f52 0x204a04bc08b01e2 0x1a52033c8e900ce))) (q (q (w 0x1b043bc84e921d6 0x1f2c3e1841d1946 0x19ac14185931cc6 0x14bc31e89371206) (w 0x24cc2f080151242 0x84c2dc40a58042 0x2b7c3d88a392332 0x27da068c7470daa)) (q (w 0x1ef457b85c5086a 0x193400040d395be 0x2f3c1468ada81b7 0x14f4078835901a6) (w 0x3b8a069c5e10c7a 0x34a06ec47508e2 0x164c06e89371206 0x106c14140d38bc2)))) (q (q (q (w 0xbbc38741158c7a 0x329c89e87c30ef2 0x164c08a80d30a32 0x248406d89330bc2) (w 0x19c052863d002a 0x3e2033c8130086 0x3445bb87c50f0e 0x164c2f0863d1b6e)) (q (w 0x11ec06e40a5822a 0xd2c07890c481a3 0x22e068808b0de2 0xb6460e8a871f09) (w 0x1074391870f0f0e 0xa0c3e587c30f8a 0x22c3218519194e 0x3462c9829908da))) (q (q (w 0xa0c1c986092119 0x13a4012823081a7 0x1f0c10686e50ef2 0x190c6538a010f96) (w 0x34404582bb03c6 0x24cc2c98299013e 0x240c01c842d0042 0x204c00a8921126e)) (q (w 0x22e81788548073 0xe603386b10071 0x1a148bd86f704dd 0x4bc63d912f073a) (w 0x46548bd82f880cf 0xa4c80c90370dee 0x412c03388d50746 0x19c430586090c8a)))))) (q (q (q (q (q (w 0x24ac49b89030cd6 0x248449f88e90be2 0x7a417f4067802a 0x4654682917b0d1a) (w 0x1f2c3e28af70eae 0x54490890300ce 0x1a143bb827280cf 0x36e2c9812f1dca)) (q (w 0x36c46a90191679 0x27c49b89030ce2 0x24fc47485f11256 0x1c5403389370126) (w 0x240c3a386eb08ae 0x84499809f126e 0x19e00a8921122a 0x24e25d8dad0f21))) (q (q (w 0x19c2f881951255 0x245401089330126 0x23a42f880551256 0x248449f80391026) (w 0x28c41b24055802a 0x3e0a033c81310aa 0xe5c6df8dbd22fe 0x11b4413804510aa)) (q (w 0xcf41a588350abe 0xa64409893700ce 0x5449080211266 0x15602a893f0086) (w 0x42a468380011265 0xe402a80430c9a 0x28dc11982248003 0x17840ae86b90ef2)))) (q (q (q (w 0x1dfc68c4039a092 0xe40758029064e 0x1ea01cd0490bc2 0x57c0b08e2b01d6) (w 0x1b0457b879702ba 0x11d468c87810ef2 0x1564c682d708f6 0x146c28c86132209)) (q (w 0x31ec16b80550ec6 0x15609790850b26 0x1be4538838d0189 0x35aa033c2d712d6) (w 0x38bc3ba807b80f6 0x115c65185e30af6 0x19c07980eb22f6 0x3161a5913280cf))) (q (q (w 0x15e473985fd077d 0x1da40ae82f305e2 0x1c8c36087790e1e 0x44143ae875512c2) (w 0x164c3b1851b0a32 0x57a06dc0c52092 0x1dd482386c115ee 0x15d430884dd09be)) (q (w 0xee06d803b1c42 0x36e11784b513e9 0x2b4a06ec6a3077d 0xabc15986e90c82) (w 0x2c4c5ab80dd056e 0x3e6544910481bb 0x1a4c385875b2329 0x1bdc81486ed1bda))))) (q (q (q (q (w 0x3cc07580c30f62 0xe641ce863d05ae 0x266c4a140c38fb2 0x1ae435b8a2312c2) (w 0x19e461989548277 0x2d5c68e87750ed2 0x3c409d81631662 0x4ee6ba8123025a)) (q (w 0x46547a88d0d06fd 0x11043ae87750f02 0x1d8a0b0c0eb03c6 0x13740d389f702ee) (w 0x30fc646820f0d96 0x1f2c25d87770f2a 0x164482486851f06 0x24dc48185930ce2))) (q (q (w 0x84499839f1c5a 0xd40cac8551242 0xbd4534419d802a 0x103c22587ef0802) (w 0x95c72e84af0986 0x164c46a809b126e 0x11e20d4c0211266 0x185430f90e1017a)) (q (w 0x3e840e2889907ee 0x41ac2ff852d0bbe 0x26c0dc87ef0986 0x6a205ec7950ed2) (w 0x449088e9033a 0xc520cec015006a 0x447437b896719ca 0xd4010893305ae)))) (q (q (q (w 0xaf407041c5833a 0x6e444c87ef0986 0x13e2070c57f074e 0x3fc272877908ce) (w 0x21444c83830796 0x24cc10f80e10122 0x21600080150042 0x6740e2809191aa)) (q (w 0x992070c8e9006a 0x387c32a419d8592 0x1dac3b4896d12c2 0x130c56341c5959e) (w 0x20d43f785390112 0x6e600081af0372 0x28425780c70fdd 0x1dc40cc857720d6))) (q (q (w 0x2243de87bb0d8e 0x54c41a80570a72 0x5bc7d580e70216 0x17840dc81710afe) (w 0x5400080211266 0x23a401a80898136 0xb32050c00101c2 0x3f52063cb6d1326)) (q (w 0x1044736849b044e 0x44b429a80c71dca 0x12f431e8239038a 0x245449b890311aa) (w 0x2902063c0151242 0x6bc0638297054e 0x433e8079106a 0x245425e85710c9a)))))))) (q (q (q (q (q (q (w 0x31e05080e111d2 0x38406380210319 0x3d6448a40218142 0x19c44c380bc8143) (w 0x235410c831d070a 0x215407f8137120a 0x24fc8d0816d02de 0x26c08e80151242)) (q (w 0x22400040bd8002 0x844748035017a 0x1d425f8e188113 0x215409b809080eb) (w 0x8447480151242 0x2482010c0350112 0x405e80150352 0x652044c8e9006a))) (q (q (w 0x23a401a80bd002a 0x21447440898112 0x117a01ac089006a 0x235416b8137073e) (w 0x5442a8921006a 0x14b408581a4806b 0x9e43e487710aee 0xe141b484c312a2)) (q (w 0x33f40f783d70fde 0x15c433e88f311aa 0x215400a89210676 0xd6441a81af0c9a) (w 0x44748021006a 0xd64e081068043 0x12dc07a86431f19 0xd412e8d590fa6)))) (q (q (q (w 0x4cc1c8834b020e 0x3be201aca4b0272 0xcec2af8ef50d06 0x2f7c7c0893f106a) (w 0x15c400088551956 0x1f02010c0210762 0x39cc1158477041a 0x2163bc81e306fe)) (q (w 0x2482044c0150195 0x245438c80151716 0x22442a81bd11d2 0x21cc00080211256) (w 0x23a442a88350696 0x24ac0448001037a 0x316c49f40918042 0x6ec04887ee817b))) (q (q (w 0x24ac04480010afe 0x315405e40918042 0x90407f84e50396 0x23a441a834b0122) (w 0x24ac0448855037a 0x902048c0010042 0x6c407d857f027a 0x224010892b0122)) (q (w 0xafc1ee40918002 0xd2c2bf81bb0fde 0x20d404d81bd11d2 0x8449580910862) (w 0x24ca044c0010112 0x23a2048cb7d0036 0x205ec93f0be2 0x31e010892b0ab6))))) (q (q (q (q (w 0x24cc1a58f770a2d 0x17c42a9801b11d2 0x8449580430112 0x24fa065c8350002) (w 0x22441a80cb0122 0x10c00080211256 0x3d644144001818e 0x1f9c7ac87e28043)) (q (w 0x3d6435640438fca 0x2467ac88068113 0x3e9c42640898112 0x224067882d119a) (w 0x2260008015009a 0x1e641580791215 0x974468813b1191 0x1ffa063c73901e2))) (q (q (w 0x31c4078807006a 0x60c01087392312 0xd60008015009a 0x58c66980230a09) (w 0x1adc3b482ff1336 0xf2c83690191446 0x48c08e80f10696 0x3d644768911018a)) (q (w 0x82011d1890122 0x31e00a807916ca 0x32e48683f31231 0x2260008b1b0111) (w 0x8404480230069 0x8e0008015009a 0x5401181830099 0x1e449140238002)))) (q (q (q (w 0xd4063905a806b 0x5401180cb002a 0x347ac82288047 0x2f7c4248023002a) (w 0x8a401080412312 0x54011800d0002 0xd680a816e8047 0x540268b651245)) (q (w 0x348403240798002 0x1b0414989870eea 0xd545db896b0d6e 0x44bc0978e850686) (w 0x784214408981e2 0x58c11182fe818f 0x1da43608af7214a 0x31c50e8cd30eea))) (q (q (w 0x1ada065c0f12262 0x2de2070c15d0d0a 0x1994334863b0bbe 0x429207dc52d0bee) (w 0x361c3b487130526 0x38409480fb0aea 0x32c19d834306aa 0x230c33b89b701b6)) (q (w 0x446880f10e72 0x1dd43058ea481f7 0xfb207fc5751baa 0x41e31886150c32) (w 0x13d427e84e50235 0x233c34683ff003e 0x1ce406d80d10e8e 0x14c429688d102aa)))))) (q (q (q (w 0x3acc09680ff0a6e 0x3ec1a580c50196 0x3c404488d111ae 0x19c2044c739085a) (w 0x261c34290a50622 0x39c83a805e818b 0x14b425784f708a2 0x1bdc3b485750af2)) (q (w 0x19dc400809b018a 0xb5c31b86390c32 0x17e046800105a2 0x236407804111c9) (w 0xe741cc8ff500c9 0x35b485686f70ed2 0x3d47de8cd280cb 0x40dc0328769062e))) (q (q (w 0x1ce40468d6d0fbe 0x1968d2820b05ae 0x17dc772820f1f05 0x1da48ae857519a2) (w 0x2004140809f018a 0xd5404686390cee 0xb4402f834b0686 0x10b4000873900ca)) (w 0xbf 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2031669),(1,93393430666822635571552297),(2,139103321989175),(3,9298203974172413665476),(4,8560081975006121230376),(6,14362550358),(7,609136623999638260204197675048),(8,15369576601),(9,1121514516997365801),(10,1761333),(11,15101255881),(12,12953264180),(13,125909182521497),(14,1031430429486719028),(16,900805693891338268),(17,123158725361717),(18,7220787912409269526703147860434950),(19,1072093856864009292164001865753),(20,32039854985043498058162197),(22,124521868339641412000743429),(23,84121834545192),(24,6752066813069107642393),(26,5645379301268032552976),(27,1860087259807277129),(28,1393940871415209487626111982490223014114959382),(29,168797668312493184646530636312410050469910),(30,68726255288382),(31,139103321989303),(32,16711688345),(33,1008923977698115600),(35,9961593105865477586959),(36,136354811420724),(37,59153161101113509815155993466995310633),(38,139104932773974),(39,7674638256168252833927),(40,4612140911130166140953),(41,70124560519167615516966952),(42,11327819766300214751092608473933060328656675971097),(44,117659958190103),(46,136903627710504),(47,5131947336629369192788498833448984),(50,5050770630803226920833631115255832),(51,649853695361186164707990163729819431420426280050243059718),(54,446468079699679226743785983839210970431497),(55,9335079406134445023319),(56,1121514518138265747),(57,74356870952121120821756036),(58,436896997510029329),(60,53332085743645),(61,71945925768770209907491716692155875332),(62,9187446928742328041526),(63,80274080735272),(64,13578190782673145184301),(65,616562146253613621367038976024),(66,1032531457001225226876203958313),(67,110510113611816),(68,4077214987660967828031274739802137),(69,136347830984764),(70,136896378830872),(71,84121834528808),(72,900803494868082712),(73,55531847516237),(74,84122371432488),(75,11327819766300380985736578910826194773470966259737),(76,110510650499112),(77,110511187370024),(78,995399429886844983),(79,6778708047),(80,136352864411735),(81,67076719501385),(82,170158797780159607339834139412241221746713),(83,8412152194057900466201),(84,9187446875958454591513),(85,9335160512714548895894),(86,819739251532431414),(89,139103322161207),(90,4422080338314117699579800034803847),(91,9445872501804441862332),(92,1365185175439756402694),(93,562997787076517929),(94,136354542354496),(95,170158797699029965600570773317827042730009),(96,8449577165794013380660),(97,309517049565595593038905942037),(98,27716673591),(99,270245117452034053),(100,548888),(101,2150175604651270245792770729156633),(103,123159664394264),(105,6778708038),(106,3144549367671789509581268793495295169998872604),(107,900801299199983656),(108,8191322751509583790132),(109,6510272591),(110,11419185926181417037340920973328820514876417032210),(111,125908510998661),(112,47830433710100),(113,1711473419906539573),(114,968358592548855860),(116,81922609938484),(123,37781330187413862595395608),(124,210562584338454),(126,84122639949876),(128,103364630306868),(129,125907571548307),(130,10000425012),(131,9445872513349783879881),(132,1013396233592930334),(134,84122639835188),(135,9187505437598829510710),(136,10268876852),(137,55313964661118766353457176),(138,68726255444047),(139,8389435484),(140,10000310324),(143,43983619563528),(144,435607954788769882471158209312550874718214),(146,53331213426729),(152,25638518854),(154,5497692734500765081641),(160,1121519462786007127),(165,8560302670631463428136),(167,117659959230615),(168,1121500773101920308),(175,93097618525725993520513029),(176,144296507045533847955513947450091977777173),(179,120958561230900),(180,1044926384022028328),(185,9298280519966069801000),(189,7084112709445952643097),(190,135800693096500),(192,227055728451657),(193,123158724870231),(199,1031442525657808948),(200,58491711198742370810111272035281084441),(203,14610384314609596538926),(205,262464748901864310168371920935),(206,869296994543583272),(208,68726255239216),(209,103366375186484),(218,3210026233041367851037),(224,55529028501535),(227,67706930150789202828230696),(228,441375306021109768),(230,139103322169492),(231,5608247098154462748696),(232,309517049750094561722172252180),(233,9445872497402972512308),(234,138555177050236),(242,109963377303606),(243,68726255165485),(245,51177306242105847302383458256748224518),(246,95118829191208),(248,90718635196456),(249,125905154768936),(250,25636118575),(251,307041169856054304399752921110),(252,68726255485001),(253,1116992773616017505),(254,70126147096801533481099305),(255,1026915284114505769),(256,9076667379610039926836),(260,3210102794234831904775),(265,10846928735012546469894),(266,100617059360808),(267,96218475716648),(268,100616522227752),(269,1031424929914322984),(270,9187428908844314689668),(271,136355080077353),(272,9335065917326264557621),(274,195721459179588),(278,338956798216909478896820821898106134405145),(282,549473241480249366),(283,609136926009709714779413880982),(285,128104984256552),(286,1049422835011190824),(287,792724804889280552),(288,84122438541352),(289,128108407095337),(290,15385147566805177770004),(291,1044931881714384936),(292,1044931881580167208),(293,109964048269353),(294,9187509982985469501492),(295,1153058410315161640),(296,307041168638452088749129302044),(297,68726725288027),(298,123709487816756),(299,3911164660520472461352),(300,68723839262773),(301,53330676514833),(303,562997786539647001),(305,136904567349449),(306,12483674284),(307,9683451999282390914212826949053867856548195565572),(310,77380587498685011264446505),(312,1031448024693031127),(314,1153060604707446836),(315,12819341489),(320,864775247806136384),(321,8188108870),(322,76170886956420411942215844),(323,59489200055998263686884989809308540948),(324,7121298982702481383464),(327,106115557081140),(328,123151745294377),(333,8560108995502494761000),(335,53331682992145),(340,175926222905385),(341,402911936165812396683125696196599705812996),(345,14610298723676822274079),(348,68726255239228),(352,9335174023513431007381),(353,106114751782952),(354,9187505479380271284265),(355,139100905914420),(356,106114751766568),(357,106114751537192),(359,136904835899432),(360,136904835670056),(361,11806735941475494232118),(367,824242853374230568),(368,12282388532),(369,12550823988),(370,123709689569425),(382,128108474212392),(384,9076766458802043297844),(385,1139516820543406132),(386,103366039732276),(387,103366039601204),(388,97867541938228),(389,846774597487591476),(390,103365100077108),(393,1135044010664599604),(400,1121522214787137617),(402,2892057),(404,1396149423549374486),(405,9076829514694921470004),(406,126035017979635242799349786),(411,8412661163494734856244),(419,6510313563),(430,4612235513111626752041),(431,35738154885142),(432,106115557187636),(433,7261365111016707430917860086874152),(435,1333101227520892964),(436,106115691372716),(437,9445872497402972569652),(438,9076667382909312073768),(439,106115556941876),(440,139101174472756),(441,9445872513899270996140),(442,1153060607526183069),(444,47832447131673),(445,1139511322648936488),(446,90170222338100),(447,1603336997244936233),(449,9798992004),(451,2398346975800010727449),(455,4611978782643293855775),(457,3506246),(466,1031427681042202664),(467,1044952774784123013),(468,75263528333258758529654836),(470,4612140929822199373853),(471,12819284141),(473,107603732989098573951705156),(474,864726316518645785),(475,17613609744134317276156612384978518022),(478,5838921759),(480,869299743725330484),(481,9445872497404247769248),(487,74960780162293326263320601),(488,1121518367436030152),(493,1042375739433842825079795556377),(495,136904567234743),(496,614075690214227306773746253864),(498,309517956481375282138479706141),(500,1117010915356762244),(501,75264081870698852899004457),(503,9076811512392852275335),(505,712777),(506,3210003715043230949396),(508,1459221259950268420),(509,136347629658172),(510,419245490143172625989889735177264083181586),(513,8560320688878599053360),(515,123159664861280),(516,4362584124),(518,1026932878649892996),(523,47833654960135),(528,16644751433),(531,6752301054681798467624),(533,968382234062151812),(541,140754200109096),(542,2150150841014744379751957803630631),(545,389300641610713888257781824311457378181142),(547,9187163135436759826456),(550,3984933591626784342033),(555,15053020595190753755202),(556,8701416192574039760048982419775508),(557,900803494196871191),(558,202323562160225),(560,1031430430359216180),(562,197370726621249),(564,32946955232168386186657838),(565,1153058408166506550),(567,9187586560119972364312),(569,14021110831815758454861),(574,68726255304769),(575,3578997148809330630676),(576,103366643712052),(578,9482765999846794141748),(579,1153060609539670164),(583,963839045505835046),(584,7895909108658213396501),(587,175926223011871),(592,138001326964788),(593,136905708314664),(595,16712007891),(598,67077457707070),(600,983009018693486864887382687748),(611,123709689569481),(613,5608373184099279773720),(614,562985691576000529),(616,819723856020733993),(618,819690320177823768),(619,1387137824704372755),(620,562997785868443679),(625,100615582834820),(627,9076694401206528942132),(630,574473397533615120672154124341),(631,8412278302546397159465),(632,83019638169673),(637,2398346975800010727444),(640,136904567349288),(643,110510717607976),(645,2693517402825925402649),(646,1153058404811571252),(647,8560320688878599569460),(648,122060220711062),(649,136905708085288),(655,1891562427138105370),(657,963839045505916976),(658,27717525629),(659,69294386177920401674945081340261113876),(660,125907839983764),(661,1153058407227531316),(673,4036509028176432477398178690474004),(678,14832746653),(683,8264704347755549990937),(685,15100780697),(689,27717460118),(690,7261365111017482284250844644171820),(694,125357748543540),(695,1031442522436575284),(703,100616052613256),(705,1044926382142267432),(707,1044909883629305895),(708,1121522211564716072),(709,136904567087144),(710,968384434159108228),(716,846760851511083048),(717,9187379369248413483060),(719,9076766458802244567172),(720,1603350193599184932),(722,118209781997620),(723,1116946039270989849),(724,1121514514782396478),(725,292768064330866710),(726,1135044010866114752),(733,3210062261838185570335),(736,136902688038952),(737,720660062952005672),(738,1387177408666705940),(741,9187487455635644801064),(743,8389320777),(745,18135842865286574613102597),(748,67074571821097),(749,968374534258720808),(758,138548733771828),(760,139104865755329),(761,23623114831),(762,130307430383788),(763,2150175606465101724096830399414301),(764,202316649603089),(765,792708303892570149),(770,9076766462650870865972),(782,11363757329598632009769),(791,932355636938809479),(793,136904298913916),(805,68726725001276),(807,1026875694917255192),(811,136904097628375),(815,118211258556468),(817,1031448024693047511),(822,9187586534276080255016),(826,864791188308664361),(834,27716673558),(835,1026926276545871913),(836,7379260619023351881753),(837,1769950938648330244),(838,1787965337157812228),(839,3579028672358394355737),(841,1823994134176776196),(842,1842008532686258180),(843,20605184110272661574500004429369352220),(845,15385147558008749203476),(846,7248552016),(847,391853303446970390),(848,84633071946762460648939545),(851,1135030266232430748),(852,9998612718994336612418),(853,3350799),(861,3449113),(863,3514649),(864,3547417),(866,3350811),(869,3547423),(876,3350823),(879,563017030140821581),(882,3547433),(884,1783483730447679532),(887,1842030525603495980),(888,14942340130748496445506),(890,123615026459538941398024208),(899,69952773394358380187960934883754450966),(904,1711436585125814331),(905,262462633466165444101101944862),(907,9445854479707739553878),(913,3547457),(914,3252549),(924,1491011),(926,3481929),(927,3514697),(930,7181353014),(931,14610298737421724516418),(937,436896997912944648),(939,3449175),(941,3514711),(952,3514721),(956,3416421),(957,3449189),(958,3481957),(963,3449191),(964,3481959),(967,307042076661112988414421516332),(968,202316918300749),(973,3481969),(974,55529699729446),(978,563009331411722288),(982,1540278906014588953),(991,3137893),(1001,176478126530639),(1008,51177427936563469212387987540404125700),(1037,1153027618217369701),(1043,120959769223302),(1052,15906668685),(1059,4362526761),(1072,23624032353),(1076,4612235513113841639501),(1077,563005483121025065),(1078,120960373170228),(1081,1441187618913247249),(1082,59377990426672),(1088,138003139313814),(1091,163284255170601),(1095,118209782145156),(1106,436899745752383536),(1110,549492487027695647),(1114,4612122911576070422557),(1116,1135044010328981687),(1117,8412724226537056411780),(1118,292764215570407432),(1120,175926222970897),(1123,103366375276596),(1133,125909182669001),(1139,562985691710455856),(1147,1603350193599062057),(1154,136349240836228),(1156,11007057972),(1180,1135044010664796361),(1184,1441187618913443871),(1185,188022327492681),(1189,100616321007668),(1190,67074370494502),(1191,4612163455518058668085),(1192,25636610110),(1195,3984951627468455092260),(1198,391851652166107144),(1199,47833118335001),(1200,3383639),(1201,109957673050179),(1203,3383607),(1206,3416445),(1210,563017030409396301),(1212,47830433693715),(1213,68725986926652),(1215,140754468184116),(1217,1396149973036736534),(1218,391851654179627039),(1219,3383679),(1223,115462210887732),(1225,3121521),(1227,11363757328498918924313),(1230,1540278906014392345),(1231,1157562001754161216),(1232,24025800774),(1233,9445872513349582290996),(1237,3137889),(1238,6510215230),(1241,139101711081605),(1243,1153021564997255208),(1244,1049444273005002792),(1245,1049422282772512792),(1252,17614238568164833406926900441416704025),(1256,210014908719159),(1257,68723839197225),(1259,563017030409093158),(1261,135802303709236),(1263,112713432014996),(1266,876592),(1267,436889300727365670),(1268,16712007863),(1272,436899747228737561),(1273,9482639885309171630216),(1275,262470492037476332793191841836),(1276,17181909207),(1279,17181909175),(1280,454892702644117542),(1281,12617670708),(1283,1153060607593316540),(1294,15089828501747556081668),(1297,3416373),(1300,68723839205407),(1308,3383655),(1310,25636331582),(1312,8389263408),(1316,67074571862047),(1317,391848905400557590),(1320,118210654576692),(1321,20771337609745775394498664061647290372),(1322,554626155029547350045281919001),(1323,1391642524783001622),(1326,3121509),(1333,135254830145686),(1336,3579082725447514112020),(1337,226503757905980),(1339,563000535318757431),(1345,1333088032106160135),(1346,684582881716527128),(1347,1612464595237609519),(1352,436893149219553288),(1353,3579082725450735730696),(1354,436893149219569672),(1359,262463237744544753136515039236),(1366,1387141674270367780),(1368,97868145918004),(1369,9149976913864391204889),(1370,175926222970928),(1372,549492487027613727),(1374,3210102794234831880214),(1380,1026920778988101686),(1384,29319144665577230682103833),(1385,4612235516959917588540),(1386,4612235516959917514800),(1387,16979828788),(1389,68726255222832),(1390,3578997139463481761797),(1394,23623114769),(1395,8412535021469925122101),(1396,12101455965657785245721),(1399,3547447),(1400,4161200166),(1401,4612077861835095908377),(1402,12101501001654193168409),(1403,3547445),(1409,139102315061300),(1411,6510092305),(1412,486442092244369425),(1414,391853303446970393),(1415,7139670653093562221772285350887468),(1417,2951807853050911178760),(1419,197366699712534),(1420,109960827248721),(1421,139104932602039),(1426,391851654179504153),(1428,2398346971949840908308),(1429,2398355979149095649300),(1430,563017030140698653),(1431,100061396803607),(1433,1396146124611723286),(1440,563000534983172127),(1441,15237402456538739040278),(1442,226507784724509),(1446,15790975927630359339028),(1448,1107986123713929267),(1449,125908846583941),(1452,29319845686888028388532241),(1456,16979828883),(1458,68725986730013),(1459,563005484932980767),(1460,562985691240636436),(1462,1711436586065240109),(1466,123622995624126564679229460),(1467,8389492784),(1468,67077457436713),(1470,563005482315620381),(1473,1008859098927800343),(1475,1441220604597764125),(1476,55530035355679),(1478,9298280535364602503316),(1479,1153058406689931318),(1482,123709152592029),(1484,9445872512250003554356),(1489,12886466733),(1491,136904298913985),(1493,135254360244374),(1494,1117010917370028164),(1497,136904298733751),(1498,136905708314825),(1500,136904768757953),(1504,68726255124518),(1508,68724174807081),(1511,68726255222822),(1512,1139516820878950452),(1513,1121520016971981000),(1515,59380406288420),(1520,67076987740207),(1521,1711436586065633340),(1522,1121531562179428477),(1537,120960708747316),(1541,196818420441126),(1542,105565935607982),(1544,103366039478324),(1545,125906027847732),(1547,81917106176028),(1549,35738289143856),(1550,24025800742),(1553,35738289143849),(1554,1010273924621897149609019056194),(1555,35738154827807),(1559,68725987049552),(1560,563009331411771440),(1563,1107986125593821247),(1566,16643711031),(1568,4501397412237050896409),(1569,9076662876008936013876),(1570,127558717841460),(1573,30240126787609),(1576,47833655263270),(1580,105562780344361),(1581,562985691576139807),(1585,9297978754048064987190),(1586,9298059818841827450941),(1587,22951944259),(1592,16712007895),(1597,47832447000583),(1599,53331683106847),(1600,1153060608666992797),(1601,136343133036567),(1603,196819158753353),(1606,1657520382720884781),(1608,982999348172468244482850267161),(1611,87971467567240),(1612,887312490618208308),(1617,15053020599039849799746),(1619,3129435),(1622,229256563826756),(1625,1261030437598470149),(1626,1720545485649076249),(1627,175926223011881),(1628,24696938544),(1629,196819360079945),(1635,68725987049534),(1637,1396163717401862163),(1638,1396149973036507155),(1640,193520556793885),(1641,15054128489496454905885),(1644,120960373202996),(1645,1139534415212519476),(1650,16643514423),(1651,8597128604234179313716),(1652,6510215216),(1653,29319661219451688064376857),(1656,14765039668),(1658,84627611602420354080899078),(1660,208924121587772),(1661,208915598712892),(1666,188022327025683),(1670,2804229396311583113222),(1671,6088105614258915713032),(1674,5571353603409503920153),(1675,118210989957172),(1678,119696643127111071534956573),(1680,3129451),(1683,7220842382678651786947532222218276),(1687,108312969494662),(1689,11437373169107630104601),(1690,120960708714548),(1694,1010196854899879905402200621122),(1699,1044945627757215825),(1708,67074571878460),(1709,549474892828336157),(1712,3383358),(1713,4362584112),(1716,227053513662486),(1719,106115154288692),(1721,11363757335096324431892),(1722,26296830094016060927975446),(1724,1026936177184374916),(1728,74357129229057802105979026),(1731,6510313534),(1740,193522435891229),(1741,9335174010317412245661),(1743,436889298781020180),(1744,62569032400989367489888392),(1745,100616321081396),(1746,106113879220276),(1748,9298280545261885071561),(1749,2398346975800010866710),(1751,1121523861571182644),(1754,8560226109437932347527),(1755,3129469),(1758,4362469407),(1759,4362412063),(1762,68723839320112),(1766,8389435433),(1767,1135007168433930281),(1770,8188076124),(1771,55529699729449),(1772,117653516066857),(1773,1067478469435760772),(1774,117651435364375),(1775,563005482785480740),(1776,139104933036225),(1778,68725987041340),(1779,10551830374376292950030),(1785,83568722632728),(1787,262464748901864311817639362599),(1789,563017030879158301),(1792,122060220711091),(1794,135802303840308),(1795,139104933036257),(1797,139104932864183),(1800,1107986123714625588),(1801,10537312390),(1803,1459208065542299657),(1804,436896997980053512),(1805,53332488618046),(1819,196819158687817),(1820,25636118559),(1821,53332488618032),(1823,193520556695625),(1824,9335174025162362724404),(1827,122060220457095),(1831,122060220211335),(1837,139104932782273),(1838,53881908805654),(1839,139103523020852),(1841,8188166224),(1843,14765711556),(1844,9297861653862831333392),(1847,14765154356),(1849,195720318328868),(1850,436899197472710678),(1852,563003284903239740),(1853,2398261396959851085832),(1854,1261055728110739476),(1855,14765670533),(1863,120959769223301),(1867,123709756219444),(1869,196819158425641),(1871,16980582625),(1872,125908175888532),(1875,1932078327082991638),(1876,1108009218089869462),(1877,13171538247721515458585),(1878,116009483796532),(1879,1108003719927685270),(1881,47830702170131),(1882,3579082717203190243353),(1885,2531453),(1887,100616321048628),(1891,1441187619047546897),(1893,210015110045751),(1894,1024067),(1896,138546787024920),(1899,130307430326444),(1900,1441187618577842207),(1901,136904097587335),(1907,1139547610292166804),(1910,1387141674270367764),(1913,139102650998985),(1914,139102315061401),(1917,1112516666678911140),(1918,138003609215111),(1924,14698127508),(1928,1396151622304153622),(1932,74959894790674969426403409),(1935,1108007568822427783),(1936,8228180212511533465736),(1937,15089999660526313381934),(1939,16644489303),(1941,196818420441139),(1951,8389402716),(1957,104465886683271),(1958,130872934979979741818593305),(1959,8188076112),(1960,23623114829),(1961,53330676277265),(1964,6510272585),(1968,1135044010329170112),(1969,562985691710455849),(1970,123160269398222),(1980,963880277930328145),(1983,7139715221655244070559828821950492),(1985,6778503206),(1991,24025391142),(1993,11363649242107862130708),(1998,139104932864215),(2000,120959769190533),(2002,990906280721301637),(2004,983009019209995691254937231378),(2011,2150158270771006118245676999884844),(2019,139103322169540),(2021,139103322169477),(2024,3726535069304258691113),(2027,262463237560108839246212947972),(2031,130868618288730361684992008),(2032,869283245211238428),(2034,563005482449936425),(2035,68723839303735),(2036,9076667379610442629270),(2039,11363487112520941248532),(2042,11363433064927097757716),(2045,68723839262749),(2050,963839045505916981),(2052,14020088505352482988085),(2057,195719848296484),(2060,27717460055),(2069,14631420108),(2070,1112516666678870180),(2071,68723839303711),(2082,226506643906596),(2083,32039855025575894636969988),(2084,53332153065494),(2086,196819158491183),(2088,6510157886),(2091,14906410421716555063325),(2092,8560253131035562279046),(2093,1135017065582436439),(2094,2150158273491163044391430960373764),(2096,195724143591525),(2098,9298185939429985140790),(2099,684615867199520792),(2103,138555176222816),(2105,819690869933645853),(2116,10537312308),(2120,9187527987482803634230),(2125,1153058410315161801),(2130,3383334),(2135,1261055727171215367),(2136,16711950460),(2139,391848905400557599),(2145,1819512527936528437),(2155,16912449632),(2160,1139548711078707401),(2161,1819630178432196668),(2162,14905446628856040898589),(2164,1026935627428962436),(2167,871547570499917299766064627716),(2171,15975335260535250034708),(2174,74356870952060642312658969),(2175,139098757685269),(2178,188022595969046),(2181,436889300391919657),(2185,100615851286673),(2186,900788649783205936),(2191,55011880739633654969933878),(2192,1771072099553237975057),(2194,16980336836),(2200,3210003713941840248852),(2203,229259248238693),(2206,8389435452),(2217,60451899227814768448708632),(2218,871541827770093105021299245060),(2223,1585320400316342301),(2224,123151745474615),(2226,196819360079951),(2229,25636069431),(2235,202317320953929),(2237,15089733919008555704326),(2241,68917036863802562450096260),(2244,109964048392256),(2245,9298271529816292950212),(2246,2150098845719558013830939430526982),(2247,1044949476249731207),(2248,1441220604597706781),(2250,188022327025671),(2253,202317387800621),(2254,123151745278007),(2258,35737819324457),(2263,16980353230),(2264,139103322161238),(2272,37783433354932895636430868)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2696161 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104068c2d10b59 0x402f881500ca 0x10483988c280bf 0x224000805f0ffe) (w 0x23aa02fc02300f2 0x238a032c8150082 0x24d2044c80d0082 0x1ffa07dc8150022)) (q (w 0x182c87b40ff8082 0x46e2ba8dd50eea 0x164c08d8531012d 0x180208dc0db01e2) (w 0x17dc3cd878f055a 0x361c3e384bb0a62 0x334a099c671135a 0x4e635b876916ea))) (q (q (w 0x4cc3898207214a 0x4a41a183550236 0x239407080cb01b6 0x43a065c0f111b2) (w 0x241c49d811b176a 0xc3c2e080cb1636 0x2065c0010c56 0x2874669411b8b82)) (q (w 0x1e6c3b88cb918ce 0x1c6438f872112c2 0x3c415d8cb71652 0x32c08d834b018e) (w 0x329c693866a818f 0x261c3be91651d36 0x164c37b86fd1472 0x80c27183228197)))) (q (q (q (w 0x1e1c1558c1d003e 0x1f2c3e2841d0dca 0xb6416d866b0506 0x3e4c7fa82d50c16) (w 0x78c06580010c56 0xad4155401f8192 0x1f0c20e86e5010a 0xb6433582830f96)) (q (w 0x78c06582f70c16 0x147c58740858192 0x42943c382ad0ed2 0x61c54f8c1d1402) (w 0x2141a183550326 0x32400f80ed01ea 0x2ed458d810f1002 0x18ac187808d00ca))) (q (q (w 0x406385c1085a 0x12ec04089f6803f 0x180c1c5860b0836 0x306c653866b0262) (w 0x288c3cd8d2103ea 0x1c6c38f8a39130e 0x32415d8cb70e32 0x31c00f85c10696)) (q (w 0x1e4011805f0002 0x30c070401f96ca 0xde421d8677106e 0x17e4188825025e) (w 0x208203ccb1b106d 0x20ba040c05f0b82 0x1e43158bb51b9a 0x208c02f88210102))))) (q (q (q (q (w 0x17c4af882080bf 0x1ac0f08e7a80f3 0x4b41db90c30d26 0x7f2035c0e112f2) (w 0x16fc1ff8ea10806 0x1ac0738161105e 0x20942168ce9095e 0x170402f82bb1062)) (q (w 0x1dc40c8405f80f2 0x2c1c08e803480f3 0x208c04d90b71496 0x1fcc00a882b0082) (w 0x10441191a50002 0x205a01ac0010fe6 0x208c2e082bb1b7a 0x1fcc01a88210082))) (q (q (w 0x20ac011800100be 0x10ea00fc01f002a 0x259c4cb8b33133e 0xb5c35c86b71446) (w 0x41ba01ac6a1025e 0x2df4492405f9636 0x17c2e0862b176a 0xd64708035119a)) (q (w 0x2ca4091812d076d 0x249c47a85cb0576 0xd41a583f5119a 0x54067891901e2) (w 0x8c00f882d0002 0xb3c028891a803f 0x5402689230c72 0x433d82d70002)))) (q (q (q (w 0x8c6ee8b328047 0x3c477686f712ce 0x54026892306b2 0x2ecc46540238002) (w 0x5446f8023006b 0x3a7c83740238002 0x4858801e80a3 0x17c57981e480bf)) (q (w 0x2040c01f0046 0x20401191891766 0x42c40004023803e 0x21600688088103) (w 0xb3c31e82830111 0x5404284150c72 0x13643fa40c38002 0x104403867b0186))) (q (q (w 0x1ffc0008015010a 0x8c04080010082 0x3aec17c40c3803e 0x62475340c785ae) (w 0xe7c5a081370726 0x10541ac80c71086 0x8c46e8015010a 0x7c04080c31186)) (q (w 0x41bc89e89b88187 0x44f485711c16 0x1bdc5b68286821f 0x2d4c27185630f62) (w 0x1f143c381d10a5a 0xcb2091c63d0cd6 0x195437481890736 0x834307868d16da)))))) (q (q (q (q (q (w 0x3b407a896d040e 0x48c3e18c0b190e 0x210c33587c50f0e 0x27a431e810f0486) (w 0x54042808d0192 0x382c837835911ba 0x2ecc00085711002 0x7c00080230186)) (q (w 0x232c27d884a8047 0x30e078834b002a 0x16600a80591ae9 0x30c02c83f51191) (w 0x16601180f10696 0x14ec71b828d1f6d 0xae456d81e70a66 0x7e42c98bcf08ca))) (q (q (w 0x17a429340c38696 0x32dc3d287190e36 0x162c48d40ed8576 0x23c41a580c301da) (w 0x41bc00a8001123a 0x400a804d1216 0x265a061c0f10ae2 0x1c6437b83b916a2)) (q (w 0x35d408e80370696 0xde06180010c56 0x2b6c0f38df708f9 0x17142c5890f179e) (w 0xc3c078834b1d76 0x30e00080371222 0x3fbc4cb8fd71f1d 0x1c6438d8a391446)))) (q (q (q (w 0x30c15d8cb70ba6 0x20401b88ed1222 0x7c02c80f10696 0x2542c340378046) (w 0xe5c3ed8c5111ce 0x1ffc1678841099a 0xd2c1d8825920ca 0x4c202cc4150c9a)) (q (w 0x32dc38c8a39130e 0x1641a584d08187 0x8c00f80010102 0x16600a8037010a) (w 0x16446481b51091 0x5401b80850046 0x6ec04a857e80b3 0x203442784cd0fd2))) (q (q (w 0x420a858b08fa 0x3b600a80850696 0x3b4041858b121d 0x30a076c34b0002) (w 0x5404284150696 0x2122061c08101da 0x20406180eda05e 0x8c1a5801f00b2)) (q (w 0x19ec21d4023806e 0xd6407880c6806f 0x2004041828080b3 0xdc461835900b2) (w 0x1c5a02cc42d0002 0x237c465867b1fca 0x426a061c001002a 0x4bc52b40c79b52))))) (q (q (q (q (w 0x3d616b820b1dda 0x42444678da90c61 0x3aac47b410f885a 0x19ec087812383c6) (w 0x193407880f51186 0x31c04440f586b2 0x20043ff867b1fca 0x2df414041318c9a)) (q (w 0x3d409880410267 0x402c80c3085a 0x14b42a1844880b3 0x236c27683ff098e) (w 0x55447288d90b7e 0x48c47140f581e2 0x4cc40040f581ea 0x42168bb301ea))) (q (q (w 0x7c01180590236 0x2da4465405980be 0x3d600a800d0922 0x1c6c0ac812f05a5) (w 0x2d3434d80630d7e 0x131c296814b08a6 0x55446d84ed07fe 0x3aec20e87e08237)) (q (w 0x2a1c12c88d120ca 0x9140f4871b0f0a 0x2b9c2f08ddf03ce 0xd6432680f10236) (w 0x1ffa078c7390762 0x20c573801b04b2 0x7c21680f501e2 0x8c00082d106b2)))) (q (q (q (w 0x8c2e0805900be 0xe3c427401b8002 0x449c886b119e 0x17c3268023003e) (w 0x213a078c01b00b2 0x21ac1ac902f07be 0x16407880010046 0x385a00dc01b00be)) (q (w 0xfc41040238e4a 0x3f8440d403f8442 0x10541678985105e 0x15c401b88290c72) (w 0x1665d988210cf6 0x3f9441480c7105d 0x2ecc4108059161a 0x20dc02087f30cf6))) (q (q (w 0x544158041007e 0x11f4417403f8002 0x96441040598b16 0x20ac20a8059018f) (w 0x401f8823002a 0x20a42e080c680b3 0xfc411800100b2 0x16600d801f00be)) (q (w 0xd347b18397102d 0x17c00f803f1046 0x248a00dc01b00b2 0xfe1f9801f809a) (w 0x6cc31d8b191e9d 0x157c33b83c30cca 0xfc486891706ee 0x400d801f2312))))))) (q (q (q (q (q (q (w 0x312c42b403f802a 0x10ec33b806511ae 0x18bc81540598b82 0x186477a405fa24a) (w 0xed44008513018f 0x170402c88eb1186 0x166000801b007e 0x3c622683790fb5)) (q (w 0x3c4466826d1249 0x20e4815827b1b42 0x366c2228ed701ce 0x121c08383eb0bbe) (w 0x26cc58d8c81140e 0xddc2af867706ea 0x942078c0010036 0xbfc0e482d9040e))) (q (q (w 0x2a0c68680251f26 0xdfc3c88c8d09ae 0x1e5449a859303c6 0x2ed436d86f70eee) (w 0xde446b862b2032 0x41bc49d8907085a 0xfc00d818501e2 0x54000801f00b2)) (q (w 0x1ffc13689ba81e3 0x157c33b8b1b020e 0x6c02080f100ca 0x401f842d00b2) (w 0x943c88cf480cb 0x1adc3bb879506fe 0x164c02288d9085a 0x24c1fe402583c6)))) (q (q (q (w 0x329c33580970c16 0x9451c89871342 0x236404f80cb09ae 0x7c0f1859311ca) (w 0x238c413801511c2 0xfc00089b307d6 0x6c475855f00b2 0x87433a402580ca)) (q (w 0x94400810b1dea 0xfc03288eb1366 0x9602c801b0002 0x13743218c411091) (w 0x1da42ba8f510d2e 0x257c46481852032 0x60c7ac891111da 0x400f801b004a))) (q (q (w 0x43fc0fb403f802a 0xea02cc18501c2 0x154033803b88aa 0x2344597805880ab) (w 0x1662e0873912be 0x2132032c4c92055 0x7c02c88cd216e 0x16600085c1002a)) (q (w 0x114c27a8621000d 0x15449a409387fe 0x209c02280870126 0x24ec39c82d1085a) (w 0x170446b812f2092 0x31ec0334055a0de 0x463a033c12f2092 0x39c7098a71095e))))) (q (q (q (q (w 0x19a04bc3ff171a 0x157404b89350076 0x235c09780550a5a 0x1ce402c893b20de) (w 0xfc21682d10b82 0x6c00a801f004a 0x3d4c021403b8002 0x9040b881ad1092)) (q (w 0x6c4038b610216 0x9400a803b019e 0x1ffc063866c807f 0x1562538ef48087) (w 0x10c02a90b70fe9 0x3d6401f82d10b82 0x33c000801b003e 0xfe01280150076))) (q (q (w 0x33c01f80d120b5 0x54000801f0076 0x2b4201dc0250762 0xd24025403f882a) (w 0x32dc85786011a1a 0x3ac25d83950716 0x1c6435b87770f2a 0x1a140708ce91ac6)) (q (w 0x329a01fc03f0576 0x45ec7ef8ca30f96 0x33a4096806b02ae 0x1d6c1c940438576) (w 0x279402183e318ce 0x5400f803f0576 0xfe012803b0002 0x329a021ce8f07d5)))) (q (q (q (w 0x2f5c103846901f2 0x78c7e8809f1402 0xfcc4868043124a 0x5400f88f50576) (w 0x2e0c000906f0abe 0x5400f801b007e 0xfe012803b0002 0x2104085821d1de9)) (q (w 0x36f442489b30fea 0xec15d801b234a 0x12e01f8001004a 0x105415d820b13cd) (w 0x7c7ac804a80ab 0x5401f80cf0002 0x444c03a87f08097 0x15640a805511ae))) (q (q (w 0x42c27b8e8f0439 0xdfc01182b280b3 0x1b943bc8ec70462 0x15dc3ba876b0e46) (w 0x179402c852d10ae 0x1fc426189570bc6 0x449d82bb2226 0xd9a011c1e3122e)) (q (w 0x78c01188d7110e 0x205402a891701f6 0xec01f80cf0096 0x54000801f0036) (w 0x3dfc2ba4023804a 0x8e0408022804b 0x12f4011863d1e9d 0x246a01dc0151216)))))) (q (q (q (q (q (w 0x14b42ae81172316 0xfe30c864d09ea 0xfc1ff894f1235 0xb442e085131196) (w 0x246448e803b085a 0x4011801b002a 0x57c88290468077 0x341416b812f0f5a)) (q (w 0xb3c03182468097 0x45ec487820302b6 0x183422b80a50b72 0x116c28191050be6) (w 0x46543c3896302aa 0x1f0c4b684730096 0x1d5c3e487710c7a 0x1f2c3608af70f8a))) (q (q (w 0xb2c7ac89111b6e 0x1f243b88ae50fc6 0x60c8c48f591b6e 0x156011803b0002) (w 0x38c3f5828919f1 0x4bc4c1804b070a 0x294467404b8c9a 0x1934296852f0126)) (q (w 0x25b4239873905a2 0x264468863d0f86 0x1dc457285c10fb6 0x12c2ba8db70f92) (w 0x1d5c3b8847315ca 0x2bbc3608af712da 0x1f2c3e187c50f92 0x2332025c63d1b6e)))) (q (q (q (w 0x15402585c10aae 0xec00080230036 0x4164211854c8077 0x40c2838093089e) (w 0x212a025c2d107fe 0x242c73c8de5017e 0x8c1a688f1123a 0x117202ac0150076)) (q (w 0x93a033c0e31326 0x1a04464890f0c56 0xec43268259227a 0x4654877406b869a) (w 0x1d743ba80f301d6 0x2061a6802707ea 0x154035cf5900d5 0x15601d80230002))) (q (q (w 0x7a4112904d14a5 0x1e343de87112012 0x17846ef81e70f02 0x232c48d80270b26) (w 0x1ce41a68015123a 0x3cc075807a804f 0x1ef40978211057e 0x24bc4eb8ad52382)) (q (w 0x17442ea80e311a2 0x1ee39c834d0762 0x36c01c81e920b9 0x379404088cf1bbe) (w 0x1ce4013897b00f6 0x15421685c10096 0x193400d8001002a 0x9e011803b069a))))) (q (q (q (q (w 0x1e2422b916500d9 0x1d64075917b0e7a 0x4a44ce913112ba 0x23d4011834d109a) (w 0x246420b8415124e 0x9c486803b002a 0x2db479581ea8073 0x2bdc4b6878917c6)) (q (w 0x250c3ae87550eb2 0x105c1a6863f09ba 0x44c407580dc80ab 0x12e42f3884d0252) (w 0x23d41a680550072 0x8c01d8415124e 0x9c48680151232 0x170452a88cc8073))) (q (q (w 0xd3401389190072 0x401180150076 0x23dc73c83f8804f 0x1a343bc872f032e) (w 0x3ac20c876b22f6 0x2a4454a857901e6 0x47c48e88f11b3e 0x5448584bd00ee)) (q (w 0xfc5da40398046 0x373448d83ff0b7e 0x400a80230036 0x157409a8b8c8077) (w 0xe201fc0430a5a 0x21140c840398076 0x1b043cf876f22ee 0x2bd43a0873f0e7a)))) (q (q (q (w 0xee20a84bd19d6 0x1f2c3e486c100f1 0x23b448880559b6e 0x9c01c80230076) (w 0x15748c58bb48077 0x1b61ff80430b7e 0x9c01c8ecd00a9 0xf7c49740558046)) (q (w 0x1541bc8dcd11a2 0x8c01380390076 0x1b449240398002 0x24640c1864d1b9a) (w 0x8c00d80150072 0x210a013c0270002 0xee3fa80398082 0x156403804111b9))) (q (q (w 0x214000806b1eb2 0x5401380cf0046 0x1a044a780fe80d7 0x9c04680890c72) (w 0x12c2e082d1085a 0x6c011864d00d6 0x213a036c0150002 0x44f40c288cf01ee)) (q (w 0x1704025806d069a 0x193400d800100d6 0x1ae00a80270046 0x212036c2d70b75) (w 0x5401380cf0122 0x444c03a87dc80f3 0x237401c806d1186 0x21400d80790082)))))))) (q (q (q (q (q (q (q (w 0x1ac00a8027019e 0xd348a940398002 0xd34885406d8046 0x33c03580390046) (w 0x2af203ac027002a 0x1b7a03cc2090172 0x182426e82670976 0x35cc55681e100f2)) (q (w 0xb5c10580030c3a 0x96c3f191131192 0x243c294902b0926 0xd34064818500ea) (w 0x42c784886b0576 0x2141d8806700da 0x5406780390046 0xe00d806b004e))) (q (q (w 0x2f24617840f0641 0x3f9404480430a5a 0x18dc6e689ba8073 0x19e21687ff0c56) (w 0x1f7462c852d1611 0xa0488980590bc2 0xe403380411186 0x33c0358003085a)) (q (w 0x6c0118027002a 0x8c12c80398002 0x1b605687fe80cf 0x21ac326803f1019) (w 0x14b42618b58807f 0x4488980590fd2 0x21ac033806d007e 0xc2168039069a)))) (q (q (q (w 0x8c00d800100d6 0xe00a8027019e 0x43a2013c2cf0c71 0x18d430c8b951cfe) (w 0x15540db867b0b1e 0x237a013c67b004e 0x9c46e801507e6 0x9e000801b0006)) (q (w 0x212a01cc55b1001 0x8c1a68015070e 0x8c12c8026807f 0xe541c5819a80cf) (w 0x11f415c8bcf00d7 0x162c48d807583ce 0x400a891d1196 0x19c01383f3069a))) (q (q (w 0x1d448740798046 0xd3448888c90b16 0x4011806700f2 0x8b446f4027804e) (w 0x400a891d1216 0x36da033c30f0e72 0x1d66998aef0f96 0x19e013802300ce)) (q (w 0xaec01f812f1b55 0x9c0118067069a 0xd601a88de807f 0xfcc46e8bb31191) (w 0x40018015006a 0x54802403f807e 0x3b2033c023007e 0xfc03383f3069a))))) (q (q (q (q (w 0x2ecc3ff403f8046 0x2ec01c80418082 0xd34265403980aa 0xfc042855b0072) (w 0x40118015004e 0x230a013c01b0006 0xdc12c803982f6 0x400180270b82)) (q (w 0x79c035403f8046 0x233c83282b9179e 0xe41a6803f11a2 0x542e0804b006e) (w 0xc011864d0036 0x30a01cc0270002 0xe4011830f00ea 0x43a01fc003004e))) (q (q (w 0x193433d8bb31b9a 0x10c011803f0d0e 0xc2aa80270072 0x213a01fc0010036) (w 0xfc435834d205e 0x9c01180390086 0x6c00185550002 0x156c01b88008073)) (q (w 0x230c02c8800807f 0x10c0448fe50082 0x15540008023007e 0xe4013801b0006) (w 0x17040258ae6807f 0x20c326801b002a 0xfc1a6842d0006 0x401c80270046)))) (q (q (q (w 0x203402c8ae6802b 0xd3404180150086 0x9c2168039007e 0xc2aa80010046) (w 0x14446640018036 0xc3c39c84588007 0x16dc0cd85b8802b 0x8e8d889228037)) (q (w 0x2aa013c2c30339 0x18b47e38fcb0856 0x334471f86f08073 0x133c032403fa2be) (w 0x10e1c886708083 0x232a025c5351a79 0x5f40394051802e 0x4408881f301ae))) (q (q (w 0x166000856f09c2 0x1212032c1451c21 0x19e00089f90c52 0x23a4035c84711a9) (w 0x34d48d780590032 0x3abc316800100ce 0x15bc8d7806707d2 0x42f684e11a6a)) (q (w 0x1d6251891480e7 0x21b203cc0010b11 0x1e47ac892b0aa6 0x7cc756817d00ea) (w 0x1d600080110222 0x93203cc0110141 0x2b203dc0010022 0x1e4423807b1eb2)))))) (q (q (q (q (q (w 0x1d600680750b2e 0x154c77381671e4d 0x340888075080e 0x3d640a040758002) (w 0x1d447488dd1dce 0x17b40088073001a 0x4600081110032 0xbf42128087089d)) (q (w 0x1ce00083ff031e 0x433384f30615 0x86c60980e880eb 0x1e600082e10bb6) (w 0x302040d0e521c5 0x43f2041cbd10232 0x41bc008881509c2 0x18a42518263122e))) (q (q (w 0x4c2cf4089927e 0x24617085a5011b 0x2152049c11901bd 0x12f403c88d518fe) (w 0x1ce2808073122a 0x168c00482a710e9 0x2600081f30bbe 0x2403a833b0811)) (q (w 0xfbc77e83910c36 0x393c723840511d2 0x1408289050cc6 0x7347e585531f8e) (w 0x140446a80731256 0x22427081f300f2 0x36f43fa40058002 0xb040e640098576)))) (q (q (q (w 0x44004880080e7 0x4944744009800a 0x1d60008049122a 0x1204bc00115ad) (w 0xe44285407580ea 0x1d4495803911aa 0x224024891511d2 0xe60008009000a)) (q (w 0x18a487e82630495 0x244466407589c2 0x238403b82bb117a 0x98c03a8073121a) (w 0x22400480390c52 0x20a002c001000a 0x12f42d340098002 0xe64958049122a))) (q (q (w 0x204c00488d50be2 0x404480050022 0x1604480051cb6 0x402489150842) (w 0x7c189905a8013 0x4004906f000a 0x1d645c88d680e7 0x3d642378efb100d)) (q (w 0x7cc1678e9f019e 0x27a403640838002 0x2267ac88471376 0x20041b886771345) (w 0x7c04185970112 0x2474f80cf0022 0x20e000800500e6 0x7cc1ff902d0a25))))) (q (q (q (q (w 0x3a044c001059e 0x86c1d482c70542 0x7cc31582e1074a 0x3902007c001059e) (w 0x257c4f888dd0a5a 0xfcc000890d1192 0x441678089001e 0x3a7c002801f0106)) (q (w 0x1f6a007c0730012 0x44942578041053e 0x446483ff0a1e 0x4552008c37913d2) (w 0x1da47598cb3215e 0x2b5c80c80210d6e 0x42442df88ed1222 0x42cb83790022))) (q (q (w 0x1f9c15e91208023 0x2334020812f0416 0x16fc28789e9224a 0x3a7c008890d07fe) (w 0x20c00783f30002 0x1cc0048005003e 0xe0c2908f1e800b 0x15bc0be837d2056)) (q (w 0x7cc08880591a6a 0x204c000865f0002 0x3f9c4744009810a 0x14088830d0676) (w 0x3e409800103e6 0x3c00080191be5 0x18f42ec40098012 0x23a40048005001f)))) (q (q (q (w 0x2400c88128013 0x3c8c02540098002 0x1060008da48023 0x2202cc0010125) (w 0x194a01cc0010072 0x38dc19d865507ca 0xb5430782dd060a 0x2bbc4b68787062a)) (q (w 0x1f2c3e187c5041e 0x320c6728951129a 0xe412a88350c7a 0xc3c39c80051242) (w 0x12448a81f30012 0x448440098002 0x1ce5a18a728073 0x422004cc3d0011))) (q (q (w 0x9c2041c8170002 0x7ea044ca6b1d52 0x33944a64091861e 0x24002820b0c7a) (w 0x18b408880648013 0x16444740658002 0x8fa049c62d0112 0x11841478f4b0586)) (q (w 0x410c83a503e6 0xcec04580048143 0x235400c88e90346 0x22e00088130012) (w 0xf3c1f08277084d 0x241420a80a111d2 0xe460989210676 0x24540f98079074a))))))) (q (q (q (q (q (q (w 0x2446a82e10092 0x3c8a03cc0010116 0x12c1a086c501aa 0x22b452485350a5e) (w 0x2154050c63d072e 0x18f40518903126e 0x24c4958005122a 0x4024800911aa)) (q (w 0x24c1a983fa8127 0x24e00289210c7a 0x747f48c131759 0x2484316809311d2) (w 0x400488d505c2 0x22c55980788013 0x12448a8009082a 0x2a142d540098002))) (q (q (w 0x25341cf803a803b 0x1426a820b0c7a 0x12600080090a02 0xec43148be50009) (w 0x1ffa03cc0090092 0x3b6c1c18071003a 0x2f4c0448271023a 0x98c280804900f2)) (q (w 0x2404280590c52 0x6140508840803b 0x2102024c8d10e72 0x28c0248c631492) (w 0x193400788c9119a 0x18f4004850104c6 0x142c632400f800a 0x126326839114ee)))) (q (q (q (w 0x12402ccc6309a1 0x95413886570a5a 0x14326800f17a6 0x4004850104c6) (w 0x185c142902c801f 0x7cc16784a31c0a 0x400480050c9a 0x1432683128093)) (q (w 0x122038c0010012 0x3c4658079908e 0xd84029400f803a 0x18dc31c8e05079a) (w 0x237c62283830002 0x7cc28082cf0072 0x1a2201cc0010012 0x1400482630152))) (q (q (w 0x14c8ce894c80a7 0x14e002863d0416 0x82c421839f1299 0x1431e8053174e) (w 0x3c01c801d0012 0x230c87e807c80a7 0x18a413180531192 0xe400e800909c2)) (q (w 0x123c002401d801e 0xe400e88cb0416 0x155466c400f801e 0x236c263401d8002) (w 0x241ff85bf0a1e 0x18c70c40398002 0x1b425e84f102da 0x3c3ff81110b2e))))) (q (q (q (q (w 0x162029c00100f2 0x1ffc02980cf0ab6 0x3c27f80050c9a 0x3a82029c0790092) (w 0x22d431088212112 0xffc28784af000e 0x19342cb88c92122 0x1e415d8009000a)) (q (w 0x12a003c0010092 0x2a4c56e8b13143a 0x105423f84bd0ea6 0x1400382bb00ee) (w 0x2344024800f0e72 0x1d02003c07900a6 0x13f41f88ae91e9a 0x464441090890aaa))) (q (q (w 0xe446483db0e3a 0x14c15d8007119a 0x142cb804900f2 0x1e000800f0e72) (w 0x14326831300a9 0xea029c0010012 0x24029869f026e 0xe447040538092)) (q (w 0x1364424405591ba 0x14c0028b0d00e2 0x1e0038049001e 0x3c0388f591191) (w 0xe40f24049800e 0x3c0038049119a 0x214046858a800f 0x241708c130c56)))) (q (q (q (w 0x162c004400f8002 0x18ac046890a8073 0x232024c00105c2 0x14e00082e10c56) (w 0x15c4002864d1171 0x18e1d880070012 0xcaa036cd0f1885 0x14c46f84bd1a2a)) (q (w 0x1c4024800f0c56 0x1c1708c130072 0x3e00080630012 0x18ac6d1908900d9) (w 0x14e479f40498002 0x1446e8d6f1052 0x18c7ac800100e2 0x148a007c007001e))) (q (q (w 0x1448c80350576 0xe4029800f061e 0x2400382e11826 0xaec51440538002) (w 0xf6c38e919080c7 0x1b615d8845102e 0x1b203cc203186d 0x419c03b804900c6)) (q (w 0xaec1d88597222a 0x2403d807100a6 0x160038039000a 0x1402983f300a9) (w 0x2ecc0c14005801e 0x3c0298071000a 0xa6a002c009000e 0x992003c383011e)))))) (q (q (q (q (q (w 0x9d410b82c70902 0x4017824902d2 0x1e000837d000e 0xc22004c0010609) (w 0x4183400f8002 0x126000830c8073 0x3f2029c0012111 0x408240558002)) (q (w 0x1c6000810c80db 0xb8203bc0010231 0x4171407b8002 0x226000837080fb) (w 0x231a045c00110d9 0x44a5408d8002 0x24e0008a50811f 0xb1a050c0011561))) (q (q (w 0x458140a38002 0x2a60008b98814b 0x15b2055c00117a1 0x44c740ad8002) (w 0x29e00080a68173 0x304205dc00102a1 0x460140bf8002 0x30e0008c168183)) (q (w 0xf02063c0011931 0x407240cb8002 0x3560008d1681a3 0x36ba06bc0011a69) (w 0x44bf40dd8002 0x38e0008e0481bf 0x276a072c0011c21 0x408040e98002)))) (q (q (q (w 0x3b6000836a81d7 0x952078c00103a5 0x472f40f38002 0x3de000833681eb) (w 0x339a07cc0011cdd 0x450140fb8002 0x3fe0008c4281fb 0x3ab2080c0010401)) (q (w 0x427341038002 0x41e0008ebe820b 0x35ba084c0011da1 0x466c410b8002) (w 0x43e0008cda821b 0x44208cc0011d2d 0x467841118002 0x47e000836e8237))) (q (q (w 0x362091c0010a19 0x400c40d98002 0x49600083a88033 0xc0a018c0010061) (w 0x4250412d8002 0x4ce00081f08263 0x7b209ac00102cd 0x42cd413b8002)) (q (w 0x506000852a827b 0x8f20a5c0010601 0x40d141518002 0x55e000859882a7) (w 0x176a0acc00106f5 0x41b6415d8002 0x58600085a482bf 0x193a0b1c00105bd))))) (q (q (q (q (w 0x430241678002 0x5a604384508003 0x2320b7c11f0071 0x34720b8c33b03b6) (w 0x1dc400a80ef0962 0x3f405f8382802b 0x1b403b8382817f 0x1dc099800e81df)) (q (w 0x1b40a380fe801f 0x1ec0ae800f0706 0x67c074406d8c5a 0x170a07fc16b1d5e) (w 0x4fc0638383033e 0x13842a680ff0286 0x31e04980d70222 0x35408485c7000d))) (q (q (w 0x4fc1f48b671a5e 0x31c42a81c70286 0x44449988d50d06 0x204c06b852d0126) (w 0x1e46a8847000a 0xca40d584990ac9 0x2c5c3e58aef0d96 0x24dc2c986711712)) (q (w 0xadc00283911266 0x35a438c8941156a 0x24e42a88d5024e 0x215404984bd0d1d) (w 0x482049c8d50722 0x1c6435b82af0422 0xe446b08d6315e2 0x484192803e818f)))) (q (q (q (w 0x333400a40ffa0ae 0x1c7439089670d76 0x4ac38340158e32 0xabc01f80ff0eda) (w 0x5455a9057056e 0x24c00340158722 0x1e474892b1242 0x19449580a71025)) (q (w 0x2484002800700da 0x15e44d5916a800f 0xcd409d8264807f 0xe0c02a80d10092) (w 0x17d4333405582ae 0x46ba049c0050112 0x4ec04984f31e42 0x144444080e901c6))) (q (q (w 0x3f42c685071756 0xa92068c0d50112 0x15ac13284a90586 0x24c32386491dfa) (w 0xb2409d823e8127 0xb0c0e183d281ff 0xce4279826500be 0x36047008efd01d2)) (q (w 0x3fc2c684e10032 0x3541c180d100b6 0x3f42a5817f0a0e 0xa94132405f8112) (w 0x4b4024807d0476 0x12a4228844b09e6 0x24c8d7805f093e 0x16c07f80570b1a))))))))) (q (q (q (q (q (q (q (q (w 0x141c06a838301a2 0x12202dc08901fa 0x17e1c180498266 0x18b40ae815f017d) (w 0x1dc024407d80f6 0x384c02f40498706 0x24e029816e80bf 0x292024c0fd0091)) (q (w 0x122402740a589c2 0x14005840d21d2 0x331c29680c081ab 0x24fc4958855073e) (w 0x24649f892b0122 0x29c048807d11a9 0x6440989211256 0x386a048c005000e))) (q (q (w 0xf241e3852d1e32 0xe1404483730cce 0x29449040c1800a 0x1a401640a58122) (w 0x115c34a83f10fde 0x62c4c3844b016a 0x76c298853702ea 0x9c24980e7093e)) (q (w 0x2455c82350cde 0x192487081311dfa 0x30430f863b0c8e 0x3441d780570bea) (w 0x3bcc043842500b6 0x24ac41a89371206 0x49c0448049008a 0x23541cf80191026)))) (q (q (q (w 0x26002885500fa 0x2448a84bd18fd 0x24ac42a807d11aa 0x29400380911242) (w 0x644958813014e 0x432003c005000e 0x18dc30c80e9013a 0x3ba004c01f00a6)) (q (w 0x12b2013c3230432 0x241c882d11ef2 0x246c00f85e10c7a 0x12f412b4009800a) (w 0x237c004846a805b 0x14e408b400993f2 0x27e400f891b1056 0x1400386810012))) (q (q (w 0x247b089188013 0x544174009800e 0x203449788cf121e 0x2122022c0050e72) (w 0x1f2c24c86cb1bce 0xcfc4d080430aca 0x4741af8b17069e 0x20a41c885a90b26)) (q (w 0x11440388c91222 0x18a404b80670a26 0x22ec32b4043809a 0x15e2708e7f1cce) (w 0x14b40e7405b800a 0x144c03384bd00b6 0x144c02b405b8c52 0x5202bc0050c52))))) (q (q (q (q (w 0x3ad407d80c310a2 0x27e4270852d0cba 0x15c314851318e2 0x114471401580b6) (w 0x1d140164045800a 0x13439c8043002a 0x6042344015800e 0xfc3218769073a)) (q (w 0x3d3c2bc89ad0d3a 0x23744618593097a 0x144c39c8045002a 0x18a4036809700ce) (w 0x560038009009a 0x23d403680c71199 0x202c02e890d124e 0x23840338097105a))) (q (q (w 0x1c004804d002a 0x195c35383d08013 0x13840298d78802b 0x3ac02f800b000a) (w 0x1c004805d023e 0x138473f91828017 0x3d92016c005002a 0x17400a802d0d4e)) (q (w 0x1c72d800b000e 0x434415400b8012 0x144c29685390c32 0x246c00f890b022e) (w 0x41840204015800a 0x14e43cb882b0ef2 0x5425e81f90bfe 0x7c48d89190bc2)))) (q (q (q (w 0x1400380090016 0x1ec0b0859e8013 0x2e8c0ff400b8c52 0xb60a280e4802b) (w 0x2032005c0130015 0x4e00288011bae 0x210a01fc00b0ffd 0x82c42388e30382)) (q (w 0x19c3404043800a 0x10c01f800713f2 0x2405380070012 0x7043fa403f800a) (w 0xec405381670416 0x233a021c0050032 0x2401f80430016 0x373a022c005000e))) (q (q (w 0x396c02180450016 0xfe0038009007e 0x10e01f82910011 0x238472d8dcd20dd) (w 0x1c01f89250086 0x2022003c0050012 0x2464004800d014e 0x24ca003c005000e)) (q (w 0x28c0244009800a 0x22a006c2150432 0x18e430c80e90cba 0x6aa01fc51305a2) (w 0x3da021c6ab008e 0x18dc06e86190266 0x30f40034045800a 0x947d48746808f)))))) (q (q (q (q (q (w 0x272445240259ea2 0x1ba2026c2b1069e 0x356a02bc3950716 0x28f4012405b8c8a) (w 0x1f4c4c386bb0ee2 0xaa438c871d0e42 0x134759805b0dd2 0x240c648804d00ae)) (q (w 0x2840ff4025926e 0x3e8427b86250206 0x16e32e8057800a 0xe40ff865d0235) (w 0x27fc03d808f0142 0x2e40ff405f800a 0x3562033c61904fa 0x4631e8cc70022))) (q (q (w 0xe2c377804b1ba9 0xd7481584930022 0x234402989df1e12 0x18f439c911f119e) (w 0x22e400289d304be 0x2322008c0070c9a 0x1aa2025c25f0b9e 0x6ac0d380b102f2)) (q (w 0x45943c885f910aa 0x1f1c36587870f36 0x84410787cb0f8a 0xc3c39c8f830ce2) (w 0x5b408e89370722 0x2447489150136 0x25c41a88130222 0xe4482880070212)))) (q (q (q (w 0x257c003406991d2 0x22c42380688117 0x1d5c8ca406991d2 0x3e0c33882130f8a) (w 0x3b41458080811f 0x33442ba86f10a5a 0x27c25d87190ed2 0x20d40ac82572032)) (q (w 0x24fc06f8903126e 0x235447480090d06 0x2452040c00700d2 0x13fc7ac821f074e) (w 0x2840ff8033000a 0x1ec4098111020e 0x9441a4033800a 0x204019893f01be))) (q (q (w 0x1a446a868311d2 0x6b464b4025800e 0x2b9402487ef005e 0x192c41a87710676) (w 0x3b2c1c88b2d0f92 0x204c00485e111d2 0x97c474402f8c7a 0xbe0128007005e)) (q (w 0x14c01c833b2279 0x2354596807b106a 0x18f4017800911d2 0x12d4520402f804a) (w 0x94c1ae8c3113ee 0x24dc47482bb12ea 0x242f08b791206 0x96012863d005e))))) (q (q (q (q (w 0x243c0888847007d 0xbe00288e3101a 0xea019c111007d 0xee423820b0382) (w 0x10a017cf59005d 0x5b46698849023a 0x114488882902a2 0x1407a81110066)) (q (w 0x10e04c8d46807f 0x201c3e682d1135a 0x1e1c4d0840f007e 0x1f2c3e287690d96) (w 0x27c0628b07041e 0x1c7ac879d0ce2 0xfe1c8830f0e72 0xfc40080332311))) (q (q (w 0x940038109005e 0x12bc2838450807f 0x14b4207857901f2 0xb444f88e5d0ed2) (w 0x238c8c485930d0a 0x1c01f812f0116 0xba01fc005004a 0x9400381090076)) (q (w 0x1c01f8379007e 0x17047ac890e805f 0x4f201dc005119e 0x111c01988c902c6) (w 0x44402d40339eb2 0x2034162815313fe 0x110a01fc005119e 0x1f2c1a782070d96)))) (q (q (q (w 0xe5c71c8c271f06 0x1bc0b68841023a 0x124c25d84c30fb6 0x15c29691af1c76) (w 0x208415d8f591192 0x44402f88c311a2 0x232022c00501ea 0xe14611833b002a)) (q (w 0x1ffc02f8077024a 0x32427f80451002 0x4240028033007e 0x1f6c0218256802b) (w 0xce16885c111a2 0x23c36582950355 0x19c401886d90f96 0xe1408e8cd31f06))) (q (q (w 0x406418f83230ed2 0x20a403d862b001a 0x2c1c01988c91222 0x103c1f18f5901ea) (w 0xce002803b01a6 0x230c01fc5c12311 0x5403a8033000e 0xce0038025005e)) (q (w 0x17c6b183850249 0x55447188cf0576 0xd1c4fb4043800a 0x3ba022c04d0bee) (w 0x114410805f0176 0x12ec1c283950716 0xaec4f28ce91ac6 0x4e2022c00501ea))))))) (q (q (q (q (q (q (w 0x208c02f901901ce 0xf8c02288e51186 0x13fc06d804301a6 0xcc00a800501ea) (w 0x94003802f00ea 0xb440a08806802b 0x19c074402f8c72 0x4440a086350246)) (q (w 0x147ac802f0026 0x46241bc843a8067 0x94003803304be 0xce00a864d0d02) (w 0x27fc15d8ac916ed 0x145c78f59005e 0x27fc7ac89b68087 0x230c008804a808b))) (q (q (w 0x1a040198043008a 0x1c01280150c9a 0x54326868113fe 0x17ec8094011804a) (w 0x19ac3e28787183a 0x5634287770766 0x540148e1702b5 0x1d1c3f787250596)) (q (w 0x21c296853715ca 0x24544f886b70ed2 0x1247ac809f0d0a 0x39d449b89030112) (w 0x5604b8835025e 0x39c42a812901c1 0x24fc00a88d50156 0x6400388130012)))) (q (q (q (w 0x3d6401740158022 0x1142012c1090cee 0xb4404c840f10c2 0x24d448b87f101a6) (w 0xa60028ae51eb2 0xf5403082a301e1 0x80c296840f047e 0x34c165807f029e)) (q (w 0x243c3f181c10aea 0x3f405485131092 0xa404486770092 0x3d64342876915ca) (w 0x4bc187801909fe 0x245a012c005004a 0x564080402982e6 0x2a428988c9001a))) (q (q (w 0x1401480890cee 0x1c00a80251eb2 0x12bc6da400d8022 0x1da457285790fde) (w 0x34c80c821f081e 0x2fc7ac8915000a 0x235403d893f0112 0x440038009008e)) (q (w 0x2a46f04015801a 0x424012c0890cee 0xde40064029800a 0x1c00880150052) (w 0x23413f804e8053 0x32c1e283690792 0x3e9407c83830176 0x15d473484af0a5a))))) (q (q (q (q (w 0x103c3b48ae50af2 0x42c80c89ff0486 0x24d446b89e901a6 0x540148025000a) (w 0x140088007001a 0x42c6fd8834801b 0x11c00485e111aa 0x26006863d0022)) (q (w 0x12bc16881690091 0x398c403833b081e 0x3d646e6913d0506 0x1431e81670bc2) (w 0x186c049882e802b 0x243c3b485131b32 0x960028f590d0a 0x130c612826b0de9))) (q (q (w 0x1a147318b770f62 0x18f4418913d17c2 0xa62f0830f0e72 0x1040ed86852089) (w 0x942f08dfb0052 0x6400a812f0c7a 0x6400a83790762 0x3d6433640158762)) (q (w 0x47c085805301d2 0x20842e08020804b 0xec2f08dfb004a 0x20ba010c0150c7a) (w 0x233c0859019168a 0x540108dcd000a 0x44003800d0012 0x83c8c68e7c8013)))) (q (q (q (w 0x2c940398c7b0d6e 0x3609784151686 0x3f459585070b05 0x83c19d918d05a2) (w 0x31ec1af890d0406 0x4bc1c8800d15e2 0x249c47a80cf1bae 0x3d4416892509fe)) (q (w 0x24003892b125a 0xa442e5400d800a 0x1c495800d119a 0x2a431a400d8012) (w 0x34470899f0112 0x14004892d1256 0x248b08006801b 0x1ec01380e4800f))) (q (q (w 0x307403c89508023 0x24940068a39130e 0x1c466862b00f6 0x5600280091256) (w 0x1ddc67d81711ce5 0x1c46680150f62 0x24492800d0bc2 0x2600b8007800a)) (q (w 0x3606c81650a21 0xd4c53b852d01ad 0x5600380f3106a 0x1427080ad1b01) (w 0x9603688c28043 0x9e46a8ffb1069 0x40a58c0d00a9 0x6600c815d0c5a)))))) (q (q (q (q (q (w 0x54408889f301ad 0xbe02880068053 0x204c003810f0165 0x212019c10911aa) (w 0x23544098033002a 0x2140328812802b 0x211c4674015802a 0x211c0174033800a)) (q (w 0xbe00a808500ba 0x31c401782430051 0x1c00a808513f2 0x10bc6564029800a) (w 0x11f44a884ad0f86 0x201c0ea863d0bc2 0xe4400985131f3a 0xec4014880d0ffe))) (q (q (w 0x1c00a80850c52 0x7fc0064013800a 0x41400c8ba30b02 0x52c016823700e2) (w 0x1ec31481450002 0x1400389e913fe 0x52408982b88003 0x80c18f8323070a)) (q (w 0x44068465183a 0x4c03d8e0703aa 0x1c00a80850c52 0x3bf2000c0050762) (w 0x2dc06a86670b02 0x3f2c7e380ef1bb6 0xcec00281cd0aa6 0x435c76c8497054e)))) (q (q (q (w 0x23043f780070ae2 0x26004885511aa 0x261c46a8cb510a9 0x4004871912ce) (w 0x2407980268013 0xec40364009800e 0x346df8854801b 0x18cc00340098012)) (q (w 0x20bc1a9902e8027 0x1efc1124015800a 0x2b4c6318ecb0033 0x399c1f880150bc2) (w 0x1c07980210afa 0xe5c31e864d02aa 0x27e402e80010026 0x213a000c0090c52))) (q (q (w 0x20c0034015800a 0x164c646801a8043 0x1d1451c877b0f36 0xe2c3d887b70f72) (w 0x2b4c67d8391072a 0x542f0802106a6 0x400480130c7a 0x18c42388408003)) (q (w 0x600480130002 0x24000800b0019 0x400f89208003 0x159421782248013) (w 0x1f0c1a084950ef2 0x254415c84ad056e 0x164c23e84650342 0x246c004863d0bc2))))) (q (q (q (q (w 0x141c88001123a 0xd8a005c0011196 0x2b4c0d0834106a2 0x3074101831f070a) (w 0x2484315859308ca 0x246c004863d0bc2 0x1ec1878001123a 0x46ec80050016)) (q (w 0x405e80068003 0x2600380230c66 0x144998ba711c5 0xfc400c8db68017) (w 0x23740fc852d1cce 0x400588e900ba 0x339401e400d800e 0x7e42968e6707e2))) (q (q (w 0x1c0058017122a 0x23540038ba70002 0x24003800d174e 0x1c6e6800a801b) (w 0x360048001001a 0x403e830f0049 0x34000800b1b9a 0xd2005c0070012)) (q (w 0x18f426084ad073e 0x212c0df87e50bc2 0x246c004867b1036 0x1c00088df1242) (w 0xda006c0050016 0x2484006890b1b9a 0x24005891b11be 0x60028001000e)))) (q (q (q (w 0x2540664009875a 0x1fa405781bb05ca 0x316c43981ab054e 0x20bc4278353026e) (w 0x1c8c000855b0232 0x7544a887cb0d96 0xe4449980071d3e 0x2e1c417400b800a)) (q (w 0x1864123801d054e 0x243c16885130132 0x1fa43078203190e 0x4bc4608f110632) (w 0x2bbc3c3800b101a 0x25443e587c50e46 0xe440198e9f03aa 0x40038933119e))) (q (q (w 0x2cc46a400b800a 0x1c00084ff1d3e 0x1d44015868a801b 0x131466582250b3a) (w 0xafc4348aef0ef2 0x68425687cb0f86 0x1c2b8839113a2 0x164c08a85e10c7a)) (q (w 0x11f420e84651976 0xef400040138002 0x33ea00ac8d510aa 0x76c19d85a114ba) (w 0x189408183f10072 0x1554029801d09fa 0x4c86b4017800e 0xae2009c0070ae2)))))))) (q (q (q (q (w 0x2f3c56d847d087a 0x5c0098c6311a2 0x1c2b8800d21ae 0x3600587390002) (w 0x211c02c401380d6 0x4c74f90d7002e 0x2c00680070ae2 0x435c74f80bc8017)) (q (w 0x210a006c0070ae2 0x238c00b88230012 0x26002800b001a 0x1400083f3121d) (w 0xf5429287768027 0x38c0ed823b1ce6 0x4c2f0913d0676 0xdc33d8bb90c6a))) (q (q (w 0x54003800d0012 0xdc0f240098016 0x400380091186 0x32004c0150016) (w 0x13bc000400b8016 0x240058dcd000a 0x233c6e680028017 0x15c4004800b11aa)) (q (w 0x4d4001c005000e 0x11a48cd819a8013 0x6ac0bc8177052a 0x106c365879b034e) (w 0x2e247c187cb0f8e 0x240c49b830f1c72 0xe5c04b88351266 0x244098129017a)))) (q (q (q (w 0x435c00188550aa6 0x1400080070ae2 0xc6df80308017 0x2f42a980091026) (w 0x1c2b890d70016 0x1f0c89b808c8013 0xc89e866b0676 0x24005c5e10c7a)) (q (w 0x1a004c0051266 0x3192006c0092162 0x423e82b9082a 0x4c00b800d0c9a) (w 0x138c0a680bb070a 0x3c2e08011015a 0x18ac03d800109fe 0x1400680030012))) (q (q (w 0x1c5d9803e801f 0x3c00180090002 0x80c5e0884e8003 0x1ec6e28385063e) (w 0xaec51480090c56 0x14001800d0002 0x245d980068003 0x2c47140038006)) (w 0x1400680010006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h44 h47 h51 h52 h56 h58 h59 h63 h64 h79 h92 h106 h108 h120 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u115 := (R u51 Z2594 51)
  have u55 := (R u63 (R u56 (R u51 Z2811 51) 56) 63)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696161 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3925,(R u1 Z3 1),(R u1 Z3 1)⟩,Z934,(R u106 Z1753 106),(R (R u56 (R (R Z2881 u52 52) u55 55) 56) u64 64)⟩,⟨⟨Z174,Z4005,Z174,Z174⟩,(R u85 Z1109 85),(R u101 Z1934 101),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨Z491,Z4094,Z491,Z491⟩,Z1319,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3570⟩,⟨(R (R Z668 u69 69) u79 79),Z1547,Z2471,Z3783⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3945,(R u1 Z37 1),(R u1 Z37 1)⟩,Z990,Z1796,(R u121 Z2942 121)⟩,⟨⟨Z247,Z4026,Z247,Z247⟩,(R u85 Z1166 85),(R u101 Z1987 101),Z3337⟩,⟨⟨Z515,(R Z4130 u60 60),Z515,Z515⟩,(R Z1390 u92 92),(R u101 Z2304 101),Z3618⟩,⟨Z715,(R u63 Z1573 63),(R (R Z2567 u52 52) u58 58),Z3832⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3965 u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1037 u92 92),Z1854,(R u57 Z3112 57)⟩,⟨⟨(R Z379 u16 16),Z4048,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1203,(R u56 Z2030 56),Z3439⟩,⟨Z546,Z1504,(R Z2354 u42 42),Z3660⟩,⟨(R Z824 u79 79),Z1634,Z2688,Z3881⟩⟩,⟨⟨⟨Z139,Z3985,Z139,Z139⟩,(R u85 Z1069 85),(R u101 Z1894 101),(R Z3205 u122 122)⟩,⟨⟨(R u65 Z446 65),Z4070,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1265 121),(R u121 (R u106 Z2093 106) 121),Z3512⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1527,Z2375,Z3742⟩,⟨Z897,(R u37 (R u1 Z1666 1) 37),(R u56 Z2764 56),Z3905⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3930,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z944,Z1757,(R u57 Z2924 57)⟩,⟨⟨Z178,(R Z4011 u60 60),Z178,Z178⟩,Z1128,(R u101 Z1938 101),Z3318⟩,⟨⟨Z497,Z4100,Z497,Z497⟩,(R (R Z1338 u92 92) u122 122),(R (R Z2196 u47 47) u59 59),Z3577⟩,⟨Z678,Z1556,(R Z2483 u108 108),Z3789⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3949,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1010 u28 28),(R Z1814 u115 115),(R u121 Z3028 121)⟩,⟨⟨(R Z296 u69 69),Z4032,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1187,(R u101 Z1998 101),Z3384⟩,⟨⟨Z519,Z4136,Z519,Z519⟩,(R u21 Z1449 21),(R u101 Z2316 101),Z3635⟩,⟨(R (R Z748 u16 16) u47 47),(R (R Z1602 u79 79) u127 127),Z2586,Z3854⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3969 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1041 u92 92),(R Z1865 u108 108),(R u121 Z3138 121)⟩,⟨⟨Z402,Z4053,Z402,Z402⟩,Z1219,Z2044,Z3465⟩,⟨Z558,Z1511,Z2359,Z3666⟩,⟨Z830,Z1642,(R (R Z2695 u115 115) u120 120),Z3885⟩⟩,⟨⟨⟨Z152,Z3989,Z152,Z152⟩,(R u21 Z1077 21),(R u101 Z1901 101),(R Z3210 u122 122)⟩,⟨⟨Z460,(R Z4076 u60 60),Z460,Z460⟩,(R u121 Z1277 121),(R u121 Z2106 121),Z3521⟩,⟨Z596,Z1533,(R (R Z2431 u79 79) u127 127),Z3758⟩,⟨Z903,(R u101 (R u65 Z1692 65) 101),(R u56 Z2768 56),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3935,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u51 Z956 51),Z1770,(R u57 Z2928 57)⟩,⟨⟨Z182,Z4017,Z182,Z182⟩,(R u21 Z1132 21),Z1957,Z3323⟩,⟨⟨(R u106 Z501 106),Z4108,(R u106 Z501 106),(R u106 Z501 106)⟩,Z1358,(R Z2218 u108 108),Z3602⟩,⟨Z689,(R u63 Z1560 63),Z2488,Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3955,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1015 u28 28) u52 52),(R (R Z1839 u44 44) u52 52),(R (R Z3099 u108 108) u122 122)⟩,⟨⟨(R Z323 u5 5),Z4037,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1193,Z2016,Z3412⟩,⟨⟨Z524,Z4143,Z524,Z524⟩,(R u85 Z1481 85),Z2333,Z3644⟩,⟨Z816,Z1606,(R Z2592 u122 122),Z3873⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3975 u79 79),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 (R Z1059 u5 5) 21),(R Z1869 u108 108),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z406,Z4059,Z406,Z406⟩,(R Z1231 u120 120),Z2052,Z3495⟩,⟨(R Z563 u79 79),Z1515,(R u106 Z2366 106),Z3690⟩,⟨(R u21 (R u1 Z849 1) 21),Z1652,(R u37 (R u21 Z2710 21) 37),(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z158,Z3993,Z158,Z158⟩,(R u21 Z1083 21),(R u37 Z1907 37),(R (R u63 (R (R (R Z3236 u47 47) u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z471,Z4083,Z471,Z471⟩,Z1294,(R u106 Z2152 106),Z3540⟩,⟨(R (R Z617 u92 92) u108 108),Z1539,Z2435,Z3762⟩,⟨Z923,Z1712,Z2796,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3941,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,(R u51 Z1775 51),(R u121 Z2937 121)⟩,⟨⟨Z186,Z4021,Z186,Z186⟩,(R Z1154 u55 55),(R u37 Z1971 37),Z3329⟩,⟨⟨(R u106 Z505 106),Z4124,(R u106 Z505 106),(R u106 Z505 106)⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2281 37),Z3614⟩,⟨(R Z697 u16 16),(R u63 Z1566 63),Z2560,Z3828⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3961 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1027,(R (R Z1844 u44 44) u52 52),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨(R (R Z350 u69 69) u79 79),Z4042,(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,Z1199,(R u56 Z2023 56),Z3433⟩,⟨⟨Z532,(R Z4157 u60 60),Z532,Z532⟩,Z1496,Z2345,Z3653⟩,⟨Z820,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R (R u51 Z2616 51) u52 52) u55 55) u59 59),Z3877⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3981,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1064 85),(R u101 Z1889 101),Z3187⟩,⟨⟨(R u65 Z437 65),Z4065,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u57 Z1242 57),(R Z2061 u120 120),Z3506⟩,⟨(R (R Z586 u16 16) u28 28),Z1519,Z2371,Z3721⟩,⟨(R u85 (R u65 Z875 65) 85),Z1656,(R u101 (R u85 Z2742 85) 101),Z3901⟩⟩,⟨⟨⟨Z163,Z3999,Z163,Z163⟩,(R u85 Z1105 85),(R u37 Z1912 37),Z3306⟩,⟨⟨(R Z484 u42 42),Z4087,(R Z484 u42 42),(R Z484 u42 42)⟩,(R (R Z1311 u28 28) u58 58),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3564⟩,⟨Z622,Z1543,(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3776⟩,⟨Z928,(R Z1737 u42 42),(R (R (R Z2853 u115 115) u120 120) u127 127),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3926,(R u1 Z6 1),(R u1 Z6 1)⟩,Z936,Z1754,(R (R u56 (R (R Z2884 u52 52) u55 55) 56) u64 64)⟩,⟨⟨Z175,Z4006,Z175,Z175⟩,(R u85 Z1110 85),(R u101 Z1935 101),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u106 Z492 106),(R Z4097 u60 60),(R u106 Z492 106),(R u106 Z492 106)⟩,Z1320,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3572⟩,⟨(R (R Z670 u69 69) u79 79),Z1550,Z2475,Z3784⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3946,(R u1 Z38 1),(R u1 Z38 1)⟩,Z992,Z1798,(R u121 Z2943 121)⟩,⟨⟨Z284,Z4028,Z284,Z284⟩,(R u85 Z1169 85),(R u101 Z1988 101),Z3339⟩,⟨⟨Z516,Z4131,Z516,Z516⟩,(R Z1391 u92 92),(R u101 Z2307 101),Z3619⟩,⟨Z718,Z1574,Z2579,Z3833⟩⟩,⟨⟨⟨Z87,(R Z3966 u79 79),Z87,Z87⟩,Z1038,Z1856,(R u63 (R u57 Z3117 57) 63)⟩,⟨⟨Z399,Z4050,Z399,Z399⟩,Z1213,(R u56 Z2031 56),Z3446⟩,⟨Z547,Z1506,(R Z2355 u42 42),Z3661⟩,⟨(R Z825 u79 79),Z1635,Z2689,Z3882⟩⟩,⟨⟨⟨Z141,Z3986,Z141,Z141⟩,(R u85 Z1073 85),(R u101 Z1895 101),(R Z3206 u122 122)⟩,⟨⟨(R u65 Z447 65),Z4071,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1268 121),(R u121 (R u106 Z2096 106) 121),Z3514⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1529,Z2379,Z3746⟩,⟨Z898,(R u37 (R u1 Z1672 1) 37),(R u56 Z2765 56),Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3931,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u51 Z945 51),(R u106 Z1758 106),(R u57 Z2925 57)⟩,⟨⟨Z179,(R Z4012 u60 60),Z179,Z179⟩,Z1129,(R u101 Z1939 101),Z3319⟩,⟨⟨(R u106 Z498 106),Z4104,(R u106 Z498 106),(R u106 Z498 106)⟩,(R Z1339 u122 122),Z2214,Z3578⟩,⟨Z680,(R u63 Z1557 63),(R Z2484 u108 108),Z3791⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3951,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1011 u28 28) u52 52),(R Z1817 u115 115),(R u121 Z3029 121)⟩,⟨⟨(R Z297 u69 69),Z4034,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1188,(R u101 Z1999 101),Z3390⟩,⟨⟨Z520,(R Z4138 u60 60),Z520,Z520⟩,(R u21 Z1452 21),Z2325,Z3637⟩,⟨(R (R Z749 u16 16) u47 47),(R (R Z1603 u79 79) u127 127),(R Z2588 u122 122),Z3861⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3971 u79 79),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1044 21),(R Z1866 u108 108),(R Z3155 u127 127)⟩,⟨⟨Z403,Z4055,Z403,Z403⟩,Z1220,Z2046,Z3467⟩,⟨(R Z559 u79 79),Z1512,(R u106 Z2361 106),Z3668⟩,⟨(R u21 (R u1 Z836 1) 21),Z1646,(R (R Z2696 u115 115) u120 120),Z3886⟩⟩,⟨⟨⟨Z155,Z3990,Z155,Z155⟩,(R u21 Z1078 21),(R u101 (R Z1904 u69 69) 101),(R (R u63 (R (R (R Z3232 u47 47) u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z462,Z4077,Z462,Z462⟩,Z1282,(R u121 Z2109 121),Z3522⟩,⟨(R (R Z614 u92 92) u108 108),Z1536,(R (R Z2432 u79 79) u127 127),Z3759⟩,⟨Z906,(R u101 (R u65 Z1698 65) 101),Z2770,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3937 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,Z957,(R u51 Z1771 51),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z183,Z4018,Z183,Z183⟩,(R u21 Z1140 21),Z1958,Z3325⟩,⟨⟨Z502,Z4109,Z502,Z502⟩,(R (R Z1363 u28 28) u59 59),(R Z2219 u108 108),Z3608⟩,⟨Z690,Z1561,(R u57 (R u51 Z2490 51) 57),Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3956,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1018,(R Z1841 u52 52),(R (R Z3100 u92 92) u122 122)⟩,⟨⟨Z332,Z4038,Z332,Z332⟩,Z1194,(R u56 Z2017 56),Z3417⟩,⟨⟨Z528,(R Z4145 u60 60),Z528,Z528⟩,(R u85 Z1482 85),Z2339,Z3645⟩,⟨Z817,Z1608,(R Z2593 u122 122),Z3874⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3976 u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R Z1870 u108 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u1 Z408 1),Z4060,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1232 u120 120),Z2055,Z3500⟩,⟨(R Z564 u79 79),Z1516,(R u106 Z2367 106),Z3716⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1653 u92 92),(R u37 (R u21 Z2719 21) 37),Z3898⟩⟩,⟨⟨⟨Z159,Z3994,Z159,Z159⟩,(R u21 Z1085 21),(R u37 Z1908 37),(R u63 (R (R (R Z3237 u47 47) u55 55) u59 59) 63)⟩,⟨⟨Z473,Z4084,Z473,Z473⟩,Z1296,(R u106 Z2161 106),Z3546⟩,⟨Z618,Z1540,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3763⟩,⟨Z924,Z1724,Z2797,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3942,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z985 u115 115),(R u51 Z1782 51),(R u121 Z2938 121)⟩,⟨⟨Z187,Z4022,Z187,Z187⟩,(R u85 Z1156 85),(R (R Z1983 u47 47) u55 55),Z3331⟩,⟨⟨Z506,Z4125,Z506,Z506⟩,(R Z1367 u59 59),(R u37 Z2284 37),Z3615⟩,⟨Z698,(R u63 Z1569 63),(R (R Z2562 u52 52) u58 58),Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3962 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1028,Z1847,Z3105⟩,⟨⟨Z353,Z4044,Z353,Z353⟩,(R u56 Z1200 56),(R u56 Z2025 56),Z3434⟩,⟨⟨Z533,Z4158,Z533,Z533⟩,Z1500,Z2349,Z3654⟩,⟨Z821,(R (R Z1630 u16 16) u64 64),(R (R (R u51 Z2618 51) u52 52) u59 59),Z3878⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3982,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1065 85),(R u101 Z1890 101),Z3188⟩,⟨⟨(R u65 Z440 65),Z4066,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u57 Z1245 57),Z2064,Z3508⟩,⟨(R (R Z587 u16 16) u44 44),Z1520,(R u106 Z2372 106),Z3722⟩,⟨Z883,(R Z1657 u92 92),(R u101 (R u85 Z2745 85) 101),Z3902⟩⟩,⟨⟨⟨Z164,Z4000,Z164,Z164⟩,(R u85 Z1106 85),(R u37 Z1913 37),Z3309⟩,⟨⟨Z486,Z4088,Z486,Z486⟩,(R (R Z1312 u28 28) u58 58),(R (R u106 Z2168 106) u122 122),Z3566⟩,⟨(R Z643 u5 5),Z1544,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3778⟩,⟨Z929,(R u106 Z1749 106),(R (R (R Z2854 u115 115) u120 120) u127 127),Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3927,(R u1 Z10 1),(R u1 Z10 1)⟩,Z941,(R u106 Z1755 106),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z176,Z4007,Z176,Z176⟩,(R u85 Z1111 85),(R u101 Z1936 101),(R Z3316 u120 120)⟩,⟨⟨(R u106 Z495 106),(R Z4098 u60 60),(R u106 Z495 106),(R u106 Z495 106)⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2194 u44 44) u59 59),Z3574⟩,⟨Z671,Z1553,Z2477,Z3786⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3947,(R u1 Z39 1),(R u1 Z39 1)⟩,Z995,Z1800,(R u121 Z2944 121)⟩,⟨⟨Z287,Z4029,Z287,Z287⟩,Z1180,(R u101 Z1995 101),Z3341⟩,⟨⟨Z517,Z4133,Z517,Z517⟩,(R Z1392 u92 92),(R u101 Z2310 101),Z3620⟩,⟨Z723,Z1580,Z2580,Z3835⟩⟩,⟨⟨⟨Z88,(R Z3967 u79 79),Z88,Z88⟩,(R Z1039 u92 92),Z1860,(R u63 (R u57 Z3118 57) 63)⟩,⟨⟨Z400,Z4051,Z400,Z400⟩,Z1214,Z2033,Z3449⟩,⟨Z548,Z1507,(R u106 Z2356 106),Z3663⟩,⟨(R Z826 u79 79),Z1636,Z2693,Z3883⟩⟩,⟨⟨⟨Z149,Z3987,Z149,Z149⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1896 101),(R Z3207 u122 122)⟩,⟨⟨Z455,Z4073,Z455,Z455⟩,(R u121 Z1271 121),(R u121 (R u106 Z2100 106) 121),Z3515⟩,⟨Z592,Z1530,Z2409,Z3747⟩,⟨Z899,(R u37 (R u1 Z1677 1) 37),(R u56 Z2766 56),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3932,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u51 Z946 51),Z1761,(R u57 Z2926 57)⟩,⟨⟨Z180,Z4013,Z180,Z180⟩,(R u21 Z1130 21),(R u101 Z1940 101),Z3321⟩,⟨⟨Z499,Z4105,Z499,Z499⟩,(R (R Z1340 u92 92) u122 122),Z2215,Z3579⟩,⟨Z681,Z1558,(R Z2486 u108 108),Z3792⟩⟩,⟨⟨⟨Z61,Z3952,Z61,Z61⟩,(R (R Z1013 u28 28) u52 52),Z1818,(R u121 Z3041 121)⟩,⟨⟨(R Z298 u69 69),Z4035,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u56 Z1189 56),Z2009,Z3395⟩,⟨⟨Z521,Z4139,Z521,Z521⟩,Z1470,Z2329,Z3639⟩,⟨Z814,(R (R Z1604 u79 79) u127 127),(R Z2589 u122 122),Z3866⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3972 u79 79),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1049 21),Z1867,Z3158⟩,⟨⟨Z404,Z4056,Z404,Z404⟩,Z1222,Z2048,Z3488⟩,⟨(R Z560 u79 79),Z1513,(R u106 Z2362 106),Z3670⟩,⟨(R u21 (R u1 Z842 1) 21),Z1647,(R (R Z2698 u115 115) u120 120),Z3895⟩⟩,⟨⟨⟨Z156,Z3991,Z156,Z156⟩,(R u21 Z1080 21),Z1905,(R (R u63 (R (R Z3233 u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z465,Z4079,Z465,Z465⟩,Z1288,(R u106 Z2148 106),Z3524⟩,⟨(R (R Z615 u92 92) u108 108),Z1537,(R (R Z2433 u79 79) u127 127),Z3760⟩,⟨Z920,(R u101 (R u65 Z1703 65) 101),Z2771,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3938,(R u65 Z26 65),(R u65 Z26 65)⟩,Z967,(R u51 Z1773 51),(R u121 Z2935 121)⟩,⟨⟨Z184,Z4019,Z184,Z184⟩,(R u21 Z1141 21),(R u37 Z1959 37),Z3327⟩,⟨⟨(R u106 Z503 106),(R Z4111 u60 60),(R u106 Z503 106),(R u106 Z503 106)⟩,(R (R Z1364 u28 28) u59 59),(R Z2220 u108 108),Z3610⟩,⟨Z691,(R u63 Z1562 63),(R Z2537 u115 115),Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3958 u60 60),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1019,(R (R Z1842 u44 44) u52 52),(R (R (R Z3101 u92 92) u108 108) u122 122)⟩,⟨⟨Z333,Z4040,Z333,Z333⟩,(R u56 Z1195 56),(R u56 Z2019 56),Z3424⟩,⟨⟨Z529,Z4146,Z529,Z529⟩,(R u85 Z1487 85),Z2343,Z3649⟩,⟨Z818,(R (R Z1627 u16 16) u28 28),(R u51 Z2610 51),Z3875⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3978 u60 60) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1061 85),(R u37 Z1875 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u1 Z417 1),(R Z4062 u60 60),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1235,(R Z2058 u120 120),Z3501⟩,⟨Z565,Z1517,(R u106 Z2368 106),Z3718⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1654 u92 92),(R u37 (R u21 Z2720 21) 37),Z3899⟩⟩,⟨⟨⟨Z160,Z3997,Z160,Z160⟩,(R u85 Z1103 85),(R u37 Z1910 37),Z3302⟩,⟨⟨Z476,Z4085,Z476,Z476⟩,Z1305,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3551⟩,⟨Z619,Z1541,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3764⟩,⟨Z925,Z1728,(R Z2802 u120 120),(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3943,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z988 u115 115),(R u51 Z1785 51),(R u121 Z2940 121)⟩,⟨⟨Z188,Z4024,Z188,Z188⟩,(R u85 Z1157 85),(R u101 Z1985 101),Z3333⟩,⟨⟨Z512,Z4127,Z512,Z512⟩,(R Z1388 u92 92),(R u37 Z2285 37),Z3616⟩,⟨Z710,(R u63 Z1571 63),(R (R Z2563 u52 52) u58 58),Z3830⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3963 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1031,Z1848,(R u63 (R u57 Z3106 57) 63)⟩,⟨⟨Z359,Z4045,Z359,Z359⟩,(R u56 Z1201 56),(R u56 Z2028 56),Z3436⟩,⟨⟨Z541,Z4159,Z541,Z541⟩,Z1501,(R Z2351 u42 42),Z3656⟩,⟨Z822,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R (R u51 Z2619 51) u52 52) u55 55) u59 59),Z3879⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3983,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),(R u101 Z1891 101),Z3200⟩,⟨⟨(R u65 Z441 65),Z4067,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u57 Z1248 57),(R u57 Z2076 57),Z3509⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1524,(R u106 Z2373 106),Z3724⟩,⟨Z894,(R Z1658 u92 92),(R u101 (R u85 Z2746 85) 101),Z3903⟩⟩,⟨⟨⟨Z172,Z4001,Z172,Z172⟩,(R u85 Z1107 85),(R u101 Z1932 101),(R (R Z3311 u120 120) u127 127)⟩,⟨⟨Z488,Z4092,Z488,Z488⟩,(R Z1313 u58 58),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3568⟩,⟨(R (R Z665 u69 69) u79 79),Z1545,Z2464,Z3780⟩,⟨Z930,Z1750,(R u56 Z2875 56),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3928,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u51 Z943 51),(R u106 Z1756 106),(R u57 Z2923 57)⟩,⟨⟨Z177,Z4008,Z177,Z177⟩,(R u85 Z1112 85),(R u101 Z1937 101),Z3317⟩,⟨⟨Z496,Z4099,Z496,Z496⟩,(R (R Z1337 u92 92) u122 122),(R (R (R Z2195 u44 44) u47 47) u59 59),Z3575⟩,⟨Z677,Z1554,(R Z2482 u108 108),Z3787⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3948,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1001,Z1809,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z288,(R Z4031 u60 60),Z288,Z288⟩,Z1182,(R u101 Z1997 101),Z3351⟩,⟨⟨Z518,Z4135,Z518,Z518⟩,Z1393,(R u101 Z2311 101),Z3632⟩,⟨(R (R Z747 u16 16) u47 47),Z1584,Z2583,Z3840⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3968 u79 79),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1040 u92 92),Z1863,(R u121 Z3137 121)⟩,⟨⟨Z401,Z4052,Z401,Z401⟩,Z1216,Z2042,Z3458⟩,⟨Z554,Z1510,Z2358,Z3665⟩,⟨(R Z827 u79 79),Z1641,(R (R Z2694 u115 115) u120 120),Z3884⟩⟩,⟨⟨⟨Z150,Z3988,Z150,Z150⟩,Z1076,(R u101 Z1898 101),(R Z3209 u122 122)⟩,⟨⟨Z459,Z4074,Z459,Z459⟩,(R u121 Z1274 121),(R u121 Z2102 121),Z3519⟩,⟨Z593,Z1532,Z2413,Z3756⟩,⟨Z901,(R u37 (R u1 Z1678 1) 37),(R u56 Z2767 56),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3934,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u51 Z954 51),Z1765,(R u57 Z2927 57)⟩,⟨⟨Z181,Z4014,Z181,Z181⟩,(R u21 Z1131 21),(R u101 Z1941 101),Z3322⟩,⟨⟨(R u106 Z500 106),Z4106,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1341,(R Z2217 u108 108),Z3591⟩,⟨Z688,Z1559,(R Z2487 u108 108),Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3953,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1014 u28 28) u52 52),Z1819,Z3083⟩,⟨⟨Z300,Z4036,Z300,Z300⟩,(R u56 Z1191 56),Z2011,Z3399⟩,⟨⟨Z522,Z4142,Z522,Z522⟩,(R u85 Z1475 85),Z2332,Z3641⟩,⟨Z815,(R (R Z1605 u79 79) u127 127),(R Z2591 u122 122),Z3868⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3973 u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u21 Z1053 21),(R Z1868 u108 108),Z3178⟩,⟨⟨Z405,Z4057,Z405,Z405⟩,Z1225,Z2050,Z3491⟩,⟨(R Z561 u79 79),Z1514,Z2365,Z3680⟩,⟨(R u21 (R u1 Z847 1) 21),Z1648,Z2700,Z3896⟩⟩,⟨⟨⟨Z157,Z3992,Z157,Z157⟩,(R u21 Z1081 21),(R u37 Z1906 37),(R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64)⟩,⟨⟨Z470,Z4080,Z470,Z470⟩,Z1293,(R u106 Z2150 106),Z3525⟩,⟨(R (R Z616 u92 92) u108 108),Z1538,(R (R Z2434 u79 79) u127 127),Z3761⟩,⟨Z922,(R u101 (R u65 Z1704 65) 101),Z2778,(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3940 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,Z968,Z1774,(R u121 Z2936 121)⟩,⟨⟨Z185,Z4020,Z185,Z185⟩,(R u21 Z1143 21),(R u37 Z1962 37),Z3328⟩,⟨⟨(R u106 Z504 106),Z4112,(R u106 Z504 106),(R u106 Z504 106)⟩,(R (R Z1365 u28 28) u59 59),(R Z2221 u108 108),Z3613⟩,⟨(R Z694 u16 16),(R u63 Z1563 63),Z2541,Z3827⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3959,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1025,(R (R Z1843 u44 44) u52 52),(R (R (R Z3102 u92 92) u108 108) u122 122)⟩,⟨⟨Z336,Z4041,Z336,Z336⟩,(R u56 Z1197 56),Z2022,Z3432⟩,⟨⟨Z531,(R Z4156 u60 60),Z531,Z531⟩,(R u85 Z1488 85),Z2344,Z3652⟩,⟨Z819,(R (R Z1628 u28 28) u64 64),(R (R (R (R u51 Z2615 51) u52 52) u55 55) u59 59),Z3876⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3979 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4063,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1239 57),(R Z2060 u120 120),Z3505⟩,⟨Z567,Z1518,Z2369,Z3719⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1655 u92 92),(R u101 (R u85 Z2736 85) 101),Z3900⟩⟩,⟨⟨⟨Z161,Z3998,Z161,Z161⟩,(R u85 Z1104 85),(R u37 Z1911 37),Z3303⟩,⟨⟨(R Z481 u42 42),Z4086,(R Z481 u42 42),(R Z481 u42 42)⟩,(R (R Z1310 u28 28) u58 58),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3563⟩,⟨Z621,Z1542,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3775⟩,⟨Z927,(R Z1734 u42 42),(R Z2803 u120 120),Z3920⟩⟩⟩,⟨⟨⟨⟨Z35,Z3944,Z35,Z35⟩,Z989,Z1787,(R u121 Z2941 121)⟩,⟨⟨Z190,Z4025,Z190,Z190⟩,(R u85 Z1159 85),(R u101 Z1986 101),Z3335⟩,⟨⟨Z513,Z4128,Z513,Z513⟩,(R Z1389 u92 92),(R Z2299 u47 47),Z3617⟩,⟨Z713,(R u63 Z1572 63),(R (R Z2565 u52 52) u58 58),Z3831⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3964 u79 79),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1036 u92 92),Z1850,(R u57 Z3111 57)⟩,⟨⟨Z363,(R Z4047 u60 60),Z363,Z363⟩,(R u56 Z1202 56),Z2029,Z3437⟩,⟨⟨Z542,(R Z4165 u60 60),Z542,Z542⟩,Z1503,(R Z2352 u42 42),Z3658⟩,⟨Z823,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2687,Z3880⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3984,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1068 85),(R u101 Z1892 101),Z3204⟩,⟨⟨(R u65 Z443 65),Z4069,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u57 Z1251 57),(R u57 Z2080 57),Z3510⟩,⟨(R (R Z589 u28 28) u44 44),Z1525,(R u106 Z2374 106),Z3737⟩,⟨Z896,Z1659,Z2753,Z3904⟩⟩,⟨⟨⟨Z173,Z4002,Z173,Z173⟩,(R u85 Z1108 85),(R u101 Z1933 101),(R (R Z3312 u120 120) u127 127)⟩,⟨⟨(R u106 Z489 106),Z4093,(R u106 Z489 106),(R u106 Z489 106)⟩,(R (R Z1314 u28 28) u58 58),Z2170,Z3569⟩,⟨(R (R Z666 u69 69) u79 79),Z1546,Z2469,Z3782⟩,⟨Z932,(R u106 Z1752 106),(R (R u56 (R (R Z2880 u52 52) u55 55) 56) u64 64),Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
