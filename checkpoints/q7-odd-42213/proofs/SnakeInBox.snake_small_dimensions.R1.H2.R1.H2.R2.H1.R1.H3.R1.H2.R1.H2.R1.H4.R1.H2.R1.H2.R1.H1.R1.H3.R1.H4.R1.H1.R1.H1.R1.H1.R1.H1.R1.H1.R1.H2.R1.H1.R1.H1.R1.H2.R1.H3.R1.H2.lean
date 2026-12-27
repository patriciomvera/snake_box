import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14228414548) (lf 155653) (lf 155653)) (lf 1925293) (lf 16040845519) (lf 1859795)) (node (node (lf 13490266249) (lf 123158187999296) (lf 13490266249) (lf 13490266249)) (lf 3557072917) (lf 1108007568553853078) (lf 3482023)) (node (node (lf 1252047976952643590) (lf 16644882534) (lf 1252047976952643590) (lf 1252047976952643590)) (lf 17114341567) (lf 123710025162959) (lf 3162439)) (node (lf 1843361) (lf 127007486173319) (lf 1621353597059760200) (lf 3285391))) (node (node (node (lf 4630585349) (lf 100066832859176) (lf 4630585349) (lf 4630585349)) (lf 7449485359) (lf 14027448465) (lf 8523849851)) (node (node (lf 82209907429036952849055752) (lf 15302418532) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 2039991) (lf 68725987057755) (lf 3162395)) (node (lf 1319063) (lf 565315) (lf 53332690051105) (lf 3391821)) (node (lf 1859747) (lf 936859236700815496) (lf 13429788191944845393964) (lf 3391869))) (node (node (node (lf 4764917767) (lf 105565196386356) (lf 4764917767) (lf 4764917767)) (lf 35737416622097) (lf 14430150867) (lf 1711436586065690716)) (node (node (lf 14161240211) (lf 138551887888456) (lf 14161240211) (lf 14161240211)) (lf 12550824091) (lf 139103322218715) (lf 3162411)) (node (lf 2214830101) (lf 97926090784102505085681668) (lf 1876069) (lf 3178845)) (node (lf 1368103) (lf 1053962173398220994) (lf 13503584176538449985582) (lf 116557896908816))) (node (node (node (lf 40134926016521) (lf 13087719478) (lf 40134926016521) (lf 40134926016521)) (lf 11879653521) (lf 120960574963908) (lf 1148555360443547838)) (node (node (lf 117108525670547) (lf 138552827412566) (lf 117108525670547) (lf 117108525670547)) (lf 8389042205) (lf 8265136760400524181660) (lf 3506487)) (node (lf 999887088542466190) (lf 47834058006599) (lf 57731273252903) (lf 3359079)) (node (lf 1384489) (lf 15906611405) (lf 15973613744) (lf 138548935098396)))) (node (node (node (node (lf 1106053) (lf 15301640227) (lf 1106053) (lf 1106053)) (lf 7315267629) (lf 1712209) (lf 17114800375)) (node (node (lf 95118293082253) (lf 15772155968) (lf 95118293082253) (lf 95118293082253)) (lf 1499191) (lf 104576584825608357357961242) (lf 3383707)) (node (node (lf 1237127) (lf 2031851) (lf 1237127) (lf 1237127)) (lf 12819292335) (lf 15101321423) (lf 3375433)) (node (lf 12953329821) (lf 8486466157489704943750) (lf 909419) (lf 3359091))) (node (node (node (lf 78582687194285503361908741) (lf 109962437656616) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 12819243183) (lf 123709085556881) (lf 8523833403)) (node (node (lf 7674566190327676371080) (lf 1925187) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 2039989) (lf 68725718605853) (lf 3293473)) (node (lf 1319049) (lf 1614019) (lf 1585320401323032608) (lf 3424597)) (node (lf 29139809902597) (lf 647245) (lf 16980484301) (lf 3539325))) (node (node (node (lf 13355786375) (lf 116560312827956) (lf 13355786375) (lf 13355786375)) (lf 11215841098488869093392) (lf 14430134419) (lf 16980590812)) (node (node (lf 46731190509587) (lf 125358553464916) (lf 46731190509587) (lf 46731190509587)) (lf 4362559517) (lf 139103053766813) (lf 3309867)) (node (lf 121506572181645) (lf 112713432342661) (lf 13134568226422340206660) (lf 3408225)) (node (lf 56628540153895) (lf 7315529805) (lf 17114718415) (lf 10940022812))) (node (node (node (lf 110510650499207) (lf 123157516910646) (lf 110510650499207) (lf 110510650499207)) (lf 3691421747) (lf 120960574849172) (lf 3162371)) (node (node (lf 12147925125) (lf 15033262176) (lf 12147925125) (lf 12147925125)) (lf 69823350956091) (lf 9298167940976408625308) (lf 3277119)) (node (lf 999903581216882830) (lf 56629748359175) (lf 13208337187768711561254) (lf 3506535)) (node (lf 10920940892388331929636) (lf 1695823) (lf 1007667) (lf 12080021539)))) (node (node (node (node (lf 1204359) (lf 1925283) (lf 1204359) (lf 1204359)) (lf 11879686309) (lf 53331750395921) (lf 17114783975)) (node (node (lf 112711552966797) (lf 13422362691) (lf 112711552966797) (lf 112711552966797)) (lf 1396149973036711958) (lf 14967070931) (lf 3391763)) (node (node (lf 14429905047) (lf 16913465468) (lf 14429905047) (lf 14429905047)) (lf 9371810785588751548590) (lf 17114587355) (lf 3490121)) (node (lf 15101075617) (lf 12101532530700077023300) (lf 1958123) (lf 3252619))) (node (node (node (lf 13221666949) (lf 125355600674856) (lf 13221666949) (lf 13221666949)) (lf 16040452263) (lf 15101206673) (lf 16980599003)) (node (node (lf 1204243) (lf 16913031292) (lf 1204243) (lf 1204243)) (lf 1116998272919437480) (lf 68725987057741) (lf 3211559)) (node (lf 10537361555) (lf 1613893) (lf 123709958095008) (lf 3359063)) (node (lf 55528894275589) (lf 1695949) (lf 139104127590573) (lf 3441023))) (node (node (node (lf 13355901063) (lf 126455917625396) (lf 13355901063) (lf 13355901063)) (lf 106114751783057) (lf 51132995625029) (lf 69826438225983)) (node (node (lf 46732801187861) (lf 16644735060) (lf 46732801187861) (lf 46732801187861)) (lf 4362510381) (lf 139103322218701) (lf 3391797)) (node (lf 990879889489084556) (lf 125908377247941) (lf 130307497435301) (lf 3539297)) (node (lf 56628540137479) (lf 7315496973) (lf 131407143362735) (lf 105563585773596))) (node (node (node (lf 9731907717) (lf 16644489270) (lf 9731907717) (lf 9731907717)) (lf 12550840499) (lf 1540282755446358038) (lf 3252619)) (node (node (lf 117108525670533) (lf 126459138850916) (lf 117108525670533) (lf 117108525670533)) (lf 69823216705591) (lf 53332690001999) (lf 3440961)) (node (lf 53330676293649) (lf 98531217821735768159698950) (lf 1071983720075411622) (lf 3309929)) (node (lf 11879653543) (lf 7449731143) (lf 1666398938913718322) (lf 12885426211)))) (node (node (node (node (lf 1597587) (lf 16912769148) (lf 1597587) (lf 1597587)) (lf 15906218125) (lf 14027448521) (lf 16577781943)) (node (node (lf 13892722831) (lf 14362001475) (lf 13892722831) (lf 13892722831)) (lf 9076653868811560468630) (lf 16846119067) (lf 3211543)) (node (lf 14429642887) (lf 1441187619047604256) (lf 17114587343) (lf 3244363)) (node (lf 811043) (lf 12101532530700077006856) (lf 68726792429645) (lf 3277179))) (node (node (node (lf 1543577607) (lf 16644374568) (lf 1543577607) (lf 1543577607)) (lf 8781505959783715618958) (lf 5704933395) (lf 16846119099)) (node (node (lf 10134659219) (lf 123158724870216) (lf 10134659219) (lf 10134659219)) (lf 1007675) (lf 51132995575837) (lf 3424553)) (node (lf 981886983818403986) (lf 46734143692805) (lf 1859683) (lf 3490135)) (node (lf 125906229502117) (lf 1695939) (lf 69826438291535) (lf 92368640737296))) (node (node (node (lf 22541129293831) (lf 138550545711156) (lf 22541129293831) (lf 22541129293831)) (lf 11879686313) (lf 1531270608053633044) (lf 1720444884026638398)) (node (node (lf 10537312403) (lf 125358687682646) (lf 10537312403) (lf 10537312403)) (lf 8389140525) (lf 121510330736797) (lf 3359031)) (node (lf 14966546575) (lf 7822338331541218279556) (lf 1062975421309026468) (lf 3391845)) (node (lf 127005338427527) (lf 15906513101) (lf 15973843152) (lf 123155772080156))) (node (node (node (lf 110512261111941) (lf 13087801408) (lf 110512261111941) (lf 110512261111941)) (lf 6863008549520194945170) (lf 1108007568553951430) (lf 3326211)) (node (node (lf 1237015) (lf 138553766936676) (lf 1237015) (lf 1237015)) (lf 140200686117051) (lf 69825364418639) (lf 3178821)) (node (lf 12953329821) (lf 118210990497927) (lf 57731273498697) (lf 3244397)) (node (lf 385069) (lf 14027448463) (lf 2023603) (lf 1597603))))) (node (node (node (node (node (lf 548871) (lf 14362001443) (lf 548871) (lf 548871)) (lf 1532079) (lf 14966972559) (lf 1859763)) (node (node (lf 7379454313395251101828) (lf 125357211287616) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1387137825643986964) (lf 9076798001593970114710) (lf 3514795)) (node (node (lf 1252047979033059334) (lf 138553901154406) (lf 1252047979033059334) (lf 1252047979033059334)) (lf 12819325111) (lf 140202833862871) (lf 3211591)) (node (lf 12953329809) (lf 127008023044231) (lf 1621353597059760168) (lf 3309935))) (node (node (node (lf 2483200005) (lf 105564391079976) (lf 2483200005) (lf 2483200005)) (lf 7449468967) (lf 123709085556937) (lf 8389615707)) (node (node (lf 114908697043081) (lf 15435874371) (lf 114908697043081) (lf 114908697043081)) (lf 1581237) (lf 53332555816989) (lf 3277083)) (node (lf 1237129) (lf 581699) (lf 1585320401457348688) (lf 3342673)) (node (lf 1351717) (lf 110514207752328) (lf 16980484325) (lf 3416479))) (node (node (node (lf 4765048839) (lf 12080144436) (lf 4765048839) (lf 4765048839)) (lf 35737416605737) (lf 14698586323) (lf 139105067180253)) (node (node (lf 7748434236364146507923) (lf 139651399532616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16845856923) (lf 123709890977949) (lf 3195179)) (node (lf 1946329101) (lf 97926681079912863791333380) (lf 55531981545509) (lf 3277149)) (node (lf 30239724216359) (lf 1679437) (lf 17114718439) (lf 16644177936))) (node (node (node (lf 9740205138888510980100) (lf 109963377180726) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 12953460881) (lf 120960574963860) (lf 1148555359906676926)) (node (node (lf 10537312389) (lf 139652339056726) (lf 10537312389) (lf 10537312389)) (lf 11658900736126495326236) (lf 9298167940976811344028) (lf 3522871)) (node (lf 999903581619568790) (lf 56630151028807) (lf 61029808136231) (lf 3408231)) (node (lf 22542605918217) (lf 14832738445) (lf 15839396016) (lf 139648446742556)))) (node (node (node (node (lf 1204357) (lf 15302156388) (lf 1204357) (lf 1204357)) (lf 368677) (lf 53331750412361) (lf 16712130791)) (node (node (lf 112710479126669) (lf 16644571200) (lf 112710479126669) (lf 112710479126669)) (lf 34638307680279) (lf 14967087323) (lf 3178761)) (node (node (lf 1499287) (lf 16912449643) (lf 1499287) (lf 1499287)) (lf 140200551833775) (lf 17114603743) (lf 3408201)) (node (lf 15100813469) (lf 1646665) (lf 876643) (lf 3391859))) (node (node (node (lf 13221568645) (lf 116559507521576) (lf 13221568645) (lf 13221568645)) (lf 11879702671) (lf 14027432081) (lf 8255135803)) (node (node (lf 7674638256168252850316) (lf 2031683) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1581225) (lf 53332555767885) (lf 3178789)) (node (lf 87970997764232) (lf 1630403) (lf 123710025212113) (lf 3473749)) (node (lf 55528894308389) (lf 745549) (lf 16980484269) (lf 3359103))) (node (node (node (lf 11208351879) (lf 117659824472116) (lf 11208351879) (lf 11208351879)) (lf 11215908654132681342992) (lf 14698569875) (lf 139105000063196)) (node (node (lf 46732801122323) (lf 126458065109076) (lf 46732801122323) (lf 46732801122323)) (lf 8389140539) (lf 123709890928845) (lf 3326251)) (node (lf 720662262378037388) (lf 125908377215173) (lf 13134568226422340206628) (lf 3440993)) (node (lf 56627600613383) (lf 6241755205) (lf 17114718383) (lf 92369446043676))) (node (node (node (lf 11342520455) (lf 125356540198966) (lf 11342520455) (lf 11342520455)) (lf 3557187603) (lf 1761367) (lf 3187075)) (node (node (lf 14295408773) (lf 16644833376) (lf 14295408773) (lf 14295408773)) (lf 35738356211759) (lf 1826911) (lf 3350935)) (node (lf 1318945) (lf 56630687948871) (lf 13208364209916567142438) (lf 3539303)) (node (lf 10920940888539839889416) (lf 5436465223) (lf 811091) (lf 12080930868)))) (node (node (node (node (lf 1335431) (lf 2031651) (lf 1335431) (lf 1335431)) (lf 15906250925) (lf 53331750363153) (lf 17114783959)) (node (node (lf 918828891648401540) (lf 13423370312) (lf 918828891648401540) (lf 918828891648401540)) (lf 1396146124410372118) (lf 16846151899) (lf 3522835)) (node (node (lf 12282159251) (lf 17047683198) (lf 12282159251) (lf 12282159251)) (lf 1581121) (lf 140202699579599) (lf 3539273)) (node (lf 303139) (lf 12101424440460528091144) (lf 1925347) (lf 3449251))) (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (lf 12819226767) (lf 1728595) (lf 16980598971)) (node (node (lf 1543675923) (lf 17046683715) (lf 1543675923) (lf 1543675923)) (lf 1531963) (lf 53332555702301) (lf 3309863)) (node (lf 12550643867) (lf 46734412161093) (lf 1013431976714698912) (lf 3408215)) (node (lf 88255274378863047984037892) (lf 1679555) (lf 139104127393965) (lf 3506559))) (node (node (node (lf 13356032135) (lf 12080472116) (lf 13356032135) (lf 13356032135)) (lf 12953460911) (lf 51132995510293) (lf 1720444884832075870)) (node (node (lf 46732801122309) (lf 138552693194836) (lf 46732801122309) (lf 46732801122309)) (lf 4362510365) (lf 123709890863261) (lf 3473717)) (node (lf 990878240020267148) (lf 117111747289221) (lf 129757741859012) (lf 3228003)) (node (lf 88859811084653856798556166) (lf 100344827939109294114897932) (lf 140203773255855) (lf 10469531676))) (node (node (node (lf 110510650499205) (lf 138550679928886) (lf 110510650499205) (lf 110510650499205)) (lf 12148170899) (lf 1540278906820018198) (lf 3260675)) (node (node (lf 117110136348821) (lf 15301697636) (lf 117110136348821) (lf 117110136348821)) (lf 69823216672815) (lf 69825498701911) (lf 3506497)) (node (lf 1297071879269613584) (lf 118211393167559) (lf 1108012517094375590) (lf 3342697)) (node (lf 97318121824393) (lf 14027448519) (lf 2056439) (lf 12886237248)))) (node (node (node (node (lf 873787397950718084) (lf 17046683683) (lf 873787397950718084) (lf 873787397950718084)) (lf 1433647) (lf 114912858284177) (lf 16577650871)) (node (node (lf 11745222791) (lf 14362894422) (lf 11745222791) (lf 11745222791)) (lf 1499317) (lf 9224371956933029675162) (lf 3277079)) (node (lf 14429905047) (lf 12953575601) (lf 9371954918371161194702) (lf 3260747)) (node (lf 1351843) (lf 114912455614661) (lf 68726792429613) (lf 3309947))) (node (node (node (lf 2617319431) (lf 138549740404776) (lf 2617319431) (lf 2617319431)) (lf 1450033) (lf 6107619411) (lf 9372081034554964132026)) (node (node (lf 12013707411) (lf 125357748158536) (lf 12013707411) (lf 12013707411)) (lf 12819325107) (lf 68725718556701) (lf 3457321)) (node (lf 1286173) (lf 55530236715013) (lf 6913040483) (lf 3539287)) (node (lf 125906229436549) (lf 1794255) (lf 69826438291503) (lf 98965710602256))) (node (node (node (lf 40134925950983) (lf 139650057355316) (lf 40134925950983) (lf 40134925950983)) (lf 106114751766673) (lf 12544200348022960848916) (lf 14093884496544365527102)) (node (node (lf 12147925139) (lf 126458199326806) (lf 12147925139) (lf 12147925139)) (lf 8389140509) (lf 139103053717661) (lf 3408183)) (node (lf 12819030159) (lf 8412634141899923931268) (lf 129757741613220) (lf 3457381)) (node (lf 127005875298439) (lf 14832738501) (lf 15973843120) (lf 125354795368476))) (node (node (node (lf 11342585993) (lf 109964048269376) (lf 11342585993) (lf 11342585993)) (lf 1482805) (lf 999917328870719638) (lf 3350935)) (node (node (lf 47832446984211) (lf 139653278580836) (lf 47832446984211) (lf 47832446984211)) (lf 140200686117047) (lf 123710025195735) (lf 3227973)) (node (lf 15100813469) (lf 127007083520135) (lf 57731273498665) (lf 3309933)) (node (lf 10994736881380318609442) (lf 14966972615) (lf 2056419) (lf 13422362659))))) (node (node (node (node (node (lf 548883) (lf 14362632278) (lf 548883) (lf 548883)) (lf 1053944579064430754) (lf 16040714383) (lf 1728691)) (node (node (lf 1155085) (lf 126456722931776) (lf 1155085) (lf 1155085)) (lf 12148056213) (lf 1794139) (lf 3522821)) (node (node (lf 1237139) (lf 139653412798566) (lf 1237139) (lf 1237139)) (lf 140200551866551) (lf 15101321431) (lf 3293511)) (node (lf 15100813457) (lf 7896134315035445444742) (lf 1621353597059530792) (lf 3342703))) (node (node (node (lf 4630683653) (lf 11274838056) (lf 4630683653) (lf 4630683653)) (lf 7449600047) (lf 14027432137) (lf 8389615675)) (node (node (lf 114910844559501) (lf 15436636262) (lf 114910844559501) (lf 114910844559501)) (lf 1482921) (lf 68725718605909) (lf 3326235)) (node (lf 1319061) (lf 680003) (lf 1585320401457348640) (lf 3375445)) (node (lf 29140078370853) (lf 114362699792520) (lf 15906676941) (lf 3441021))) (node (node (node (lf 10134560903) (lf 13087703092) (lf 10134560903) (lf 10134560903)) (lf 26941055115281) (lf 14295916691) (lf 139105000063196)) (node (node (lf 1220629) (lf 117661971955796) (lf 1220629) (lf 1220629)) (lf 1126004372998078618) (lf 139103053766869) (lf 3244331)) (node (lf 86322065875085) (lf 117111747322053) (lf 59930430971973) (lf 3318163)) (node (lf 56628003282983) (lf 5436448837) (lf 16040911055) (lf 138548129792016))) (node (node (node (lf 9731907719) (lf 116560447045686) (lf 9731907719) (lf 9731907719)) (lf 7084346957107568115856) (lf 117112082825364) (lf 1148553160883421374)) (node (node (lf 12147990677) (lf 125359358771296) (lf 12147990677) (lf 12147990677)) (lf 1564735) (lf 9298167940976811278492) (lf 3178813)) (node (lf 999903581619568782) (lf 56630687899719) (lf 13208364209916567371846) (lf 3424615)) (node (lf 26940786663433) (lf 15906480269) (lf 1007715) (lf 11274616867)))) (node (node (node (node (lf 1335429) (lf 15435874339) (lf 1335429) (lf 1335429)) (lf 7315234853) (lf 53331750412305) (lf 16712130775)) (node (node (lf 95118293049477) (lf 138551351017536) (lf 95118293049477) (lf 95118293049477)) (lf 34638307581975) (lf 16846135515) (lf 3522833)) (node (node (lf 1761431) (lf 17046683755) (lf 1761431) (lf 1761431)) (lf 17114325175) (lf 140202699612375) (lf 3424585)) (node (lf 106113677893777) (lf 40136939708425) (lf 1007723) (lf 3506547))) (node (node (node (lf 11074117765) (lf 117659019165736) (lf 11074117765) (lf 11074117765)) (lf 16040468655) (lf 15101206729) (lf 114248139091603012690067514)) (node (node (lf 7674638256168252850312) (lf 2031811) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 2040001) (lf 68725987057749) (lf 3227941)) (node (lf 1269787) (lf 1728707) (lf 123709958095056) (lf 3490133)) (node (lf 55528088969221) (lf 745551) (lf 15906480301) (lf 3383707))) (node (node (node (lf 13355835527) (lf 123157382692916) (lf 13355835527) (lf 13355835527)) (lf 97318524493969) (lf 8043744303020015894674) (lf 16980476124)) (node (node (lf 29139004465157) (lf 14227955796) (lf 29139004465157) (lf 29139004465157)) (lf 3959857181) (lf 139103322218709) (lf 3178801)) (node (lf 8117288054694580748428) (lf 117111478853765) (lf 13134550210374361710628) (lf 3490145)) (node (lf 30239724199943) (lf 7315497029) (lf 140203773452495) (lf 98966515908636))) (node (node (node (lf 13490004103) (lf 126456051843126) (lf 13490004103) (lf 13490004103)) (lf 3959873587) (lf 52232641372183) (lf 3195139)) (node (node (lf 14295670933) (lf 138553498501216) (lf 14295670933) (lf 14295670933)) (lf 69823350956087) (lf 53332690034775) (lf 3375425)) (node (lf 53328528777233) (lf 56630687883271) (lf 1108016365720846534) (lf 3178857)) (node (lf 10920940892388331929608) (lf 6376005711) (lf 811059) (lf 12214255651)))) (node (node (node (node (lf 1597575) (lf 2031779) (lf 1597575) (lf 1597575)) (lf 11611185293) (lf 12396576851988690042896) (lf 17114783927)) (node (node (lf 9731956871) (lf 14227767363) (lf 9731956871) (lf 9731956871)) (lf 1396149973036613654) (lf 14967070875) (lf 3178773)) (node (node (lf 14429642899) (lf 139654889193596) (lf 14429642899) (lf 14429642899)) (lf 4362592305) (lf 14967038159) (lf 3162443)) (node (lf 319523) (lf 12101532526851584983048) (lf 2056427) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 11275165736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 16040583343) (lf 5839167571) (lf 17114816731)) (node (node (lf 1812111379) (lf 17047249022) (lf 1812111379) (lf 1812111379)) (lf 516155) (lf 68725987057693) (lf 3375401)) (node (lf 14698127515) (lf 55530505183301) (lf 123709957996704) (lf 3424599)) (node (lf 125905692598437) (lf 1794253) (lf 9298226494919463764140) (lf 3539327))) (node (node (node (lf 7305658333200028598407) (lf 15772057652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879702673) (lf 1531274456545771588) (lf 1720444884832075838)) (node (node (lf 10182836931262867980292) (lf 139652204838996) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8389140533) (lf 139103322218653) (lf 3506485)) (node (lf 990879889489035404) (lf 125907840311429) (lf 129757741858980) (lf 3342691)) (node (lf 127004935774343) (lf 14027432133) (lf 9372022478413690945710) (lf 13087506460))) (node (node (node (lf 11342520453) (lf 139650191573046) (lf 11342520453) (lf 11342520453)) (lf 12282388627) (lf 1540282755446259734) (lf 3293443)) (node (node (lf 117110136283269) (lf 15772450916) (lf 117110136283269) (lf 117110136283269)) (lf 11732696719620923932718) (lf 69825498701903) (lf 3522881)) (node (lf 1319069) (lf 127007486189767) (lf 1108016365720617126) (lf 3178861)) (node (lf 11879653513) (lf 14966989007) (lf 2023651) (lf 548899)))) (node (node (node (node (lf 1089541) (lf 17046986878) (lf 1089541) (lf 1089541)) (lf 3288719399) (lf 15101206735) (lf 2040054)) (node (node (lf 13892706439) (lf 15033172035) (lf 13892706439) (lf 13892706439)) (lf 1581239) (lf 1810525) (lf 3293463)) (node (lf 118209782145159) (lf 106115624206496) (lf 1843297) (lf 3293515)) (node (lf 1368227) (lf 114362699792580) (lf 13429788191944845590572) (lf 3342715))) (node (node (node (lf 4764803079) (lf 139649252048936) (lf 4764803079) (lf 4764803079)) (lf 35737416622121) (lf 5839151123) (lf 2072701)) (node (node (lf 12013723795) (lf 126457259802696) (lf 12013723795) (lf 12013723795)) (lf 12819325083) (lf 105181121531399715726917660) (lf 3506473)) (node (lf 1946378261) (lf 55531042086981) (lf 106993846205060452603936802) (lf 3391835)) (node (lf 6641602578041397330052) (lf 1925327) (lf 69826438094895) (lf 100065222246416))) (node (node (node (lf 22541129293829) (lf 105565330604086) (lf 22541129293829) (lf 22541129293829)) (lf 12953460909) (lf 1531274456545656852) (lf 1148555360443678942)) (node (node (lf 14295408787) (lf 15772336214) (lf 14295408787) (lf 14295408787)) (lf 3557138461) (lf 139103053652125) (lf 3424567)) (node (lf 14966841495) (lf 8412670172895966150788) (lf 1892455) (lf 3506533)) (node (lf 6715398561535624495238) (lf 15906480325) (lf 130857723101360) (lf 126454307012636))) (node (node (node (lf 13490069641) (lf 116561118134336) (lf 13490069641) (lf 13490069641)) (lf 3557187605) (lf 1108007568553951382) (lf 3416479)) (node (node (lf 47832446984199) (lf 15435915366) (lf 47832446984199) (lf 47832446984199)) (lf 12953575599) (lf 140202833862875) (lf 3260741)) (node (lf 1319057) (lf 127008023109831) (lf 57731273269289) (lf 3342701)) (node (lf 1433773) (lf 16040714439) (lf 2056403) (lf 13423108168))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033172003) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 401453) (lf 8781650092566125265038) (lf 1126035161941164210)) (node (node (lf 86321394720901) (lf 12885778496) (lf 86321394720901) (lf 86321394720901)) (lf 99517749035156) (lf 8255152219) (lf 3547567)) (node (node (lf 14429642899) (lf 2031723) (lf 14429642899) (lf 14429642899)) (lf 17114325179) (lf 140202833862863) (lf 3342663)) (node (lf 10805813393) (lf 8486430125394151096454) (lf 893035) (lf 3482023))) (node (node (node (lf 4630814725) (lf 13087604776) (lf 4630814725) (lf 4630814725)) (lf 11879702695) (lf 15101206733) (lf 8523833435)) (node (node (lf 6493974569610265067656) (lf 876611) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16711590057) (lf 51133398294557) (lf 3211553)) (node (lf 1220745) (lf 811075) (lf 1585320401457250336) (lf 3391829)) (node (lf 55528357437477) (lf 114362699776136) (lf 15906676909) (lf 3506557))) (node (node (node (lf 11208302727) (lf 109963242962996) (lf 11208302727) (lf 11208302727)) (lf 35737416572945) (lf 14698602707) (lf 16980590828)) (node (node (lf 29139004465171) (lf 123159530176596) (lf 29139004465171) (lf 29139004465171)) (lf 4362559541) (lf 121510733455517) (lf 3260715)) (node (lf 121506572230797) (lf 125907840344261) (lf 57731139018789) (lf 3375457)) (node (lf 30239321546759) (lf 6241787981) (lf 16040911023) (lf 10469269532))) (node (node (node (lf 92918464454791) (lf 117659958689846) (lf 92918464454791) (lf 92918464454791)) (lf 1466419) (lf 990909030104334484) (lf 9408965512754617893054)) (node (node (lf 14295474325) (lf 126458870415456) (lf 14295474325) (lf 14295474325)) (lf 35738356244535) (lf 9298154428528259072156) (lf 3277117)) (node (lf 999903581619536014) (lf 47833655336967) (lf 13208364209916567371814) (lf 3457383)) (node (lf 10920688686960707141640) (lf 8707854109071898083468) (lf 1007699) (lf 11275624488)))) (node (node (node (node (lf 1597573) (lf 15436374118) (lf 1597573) (lf 1597573)) (lf 892973) (lf 53331750395977) (lf 16712130743)) (node (node (lf 112710479093893) (lf 139650862661696) (lf 112710479093893) (lf 112710479093893)) (lf 1396149973036711974) (lf 14832853147) (lf 3358995)) (node (node (lf 14429642887) (lf 17047576702) (lf 14429642887) (lf 14429642887)) (lf 17114325167) (lf 14967070935) (lf 3457353)) (node (lf 15100813457) (lf 57729259986953) (lf 1941739) (lf 3539315))) (node (node (node (lf 13221601413) (lf 123156577386536) (lf 13221601413) (lf 13221601413)) (lf 12819226791) (lf 14027399313) (lf 17114833147)) (node (node (lf 7674638256168252833928) (lf 16912449603) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 2039977) (lf 53332555767837) (lf 3326245)) (node (lf 1270064576834273307) (lf 1859779) (lf 1013431976714698912) (lf 3539285)) (node (lf 55528894341157) (lf 12175328519692063703106) (lf 139104127590605) (lf 3408255))) (node (node (node (lf 11208417415) (lf 125356405981236) (lf 11208417415) (lf 11208417415)) (lf 11879702697) (lf 1744981) (lf 2089087)) (node (node (lf 46731190509573) (lf 15772319828) (lf 46731190509573) (lf 46731190509573)) (lf 8389091381) (lf 123709890928797) (lf 3375413)) (node (lf 990879889489084564) (lf 125907571875973) (lf 13134568226422339960868) (lf 3514795)) (node (lf 56628540203047) (lf 7315628109) (lf 140203773452463) (lf 100066027552796))) (node (node (node (lf 110512261111943) (lf 15772074038) (lf 110512261111943) (lf 110512261111943)) (lf 3691405331) (lf 1540282755446358086) (lf 3227907)) (node (node (lf 99516339626117) (lf 139653010145376) (lf 99516339626117) (lf 99516339626117)) (lf 69823350956079) (lf 69825498701915) (lf 3408193)) (node (lf 53330676293661) (lf 98531217785703672605851654) (lf 1108016365720846502) (lf 3211625)) (node (lf 10920940892388331913224) (lf 6375989319) (lf 679987) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 16912449571) (lf 1335443) (lf 1335443)) (lf 15906218149) (lf 123709085573321) (lf 16577781975)) (node (node (lf 11745239183) (lf 14228676692) (lf 11745239183) (lf 11745239183)) (lf 11437260579116744491030) (lf 14698569883) (lf 3227925)) (node (lf 12282159239) (lf 4362592289) (lf 17114587351) (lf 3195211)) (node (lf 417827) (lf 12101532530700077023240) (lf 1941613) (lf 3219847))) (node (node (node (lf 1105927) (lf 15771959336) (lf 1105927) (lf 1105927)) (lf 16040452239) (lf 6107603027) (lf 17114816699)) (node (node (lf 82814444134824463330082835) (lf 116561655005256) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 483355) (lf 68725718556749) (lf 3408169)) (node (lf 12550627475) (lf 55531042054213) (lf 123709823778976) (lf 3473751)) (node (lf 125906229469349) (lf 1925325) (lf 1957999) (lf 85771570872336))) (node (node (node (lf 1122313) (lf 16644472884) (lf 1122313) (lf 1122313)) (lf 97318390276241) (lf 1531274456545771540) (lf 1720444884831944766)) (node (node (lf 10182981046450943836164) (lf 123159664394326) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 4362444829) (lf 139103053717709) (lf 3522869)) (node (lf 12819062927) (lf 125908377182341) (lf 125909249589412) (lf 3375461)) (node (lf 127005875364007) (lf 14832771277) (lf 16040960177) (lf 116558702215196))) (node (node (node (lf 13490004101) (lf 12885450816) (lf 13490004101) (lf 13490004101)) (lf 12550824083) (lf 12617996332616565440534) (lf 3318163)) (node (node (lf 7822230220957683957892) (lf 16644866148) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12953575611) (lf 69825364451415) (lf 3547567)) (node (lf 10805813393) (lf 127008023060679) (lf 9076870067985174806694) (lf 3195245)) (node (lf 792726454291169416) (lf 16040730831) (lf 2023635) (lf 1335363)))) (node (node (node (node (lf 1409359877) (lf 98967321215016) (lf 1409359877) (lf 1409359877)) (lf 4228259887) (lf 123709085573265) (lf 2056315)) (node (node (lf 927837190414786694) (lf 15301640259) (lf 927837190414786694) (lf 927837190414786694)) (lf 1499305) (lf 53332555817045) (lf 3326231)) (node (lf 1237141) (lf 1597507) (lf 53332690051153) (lf 3342667)) (node (lf 1466531) (lf 936859236700815496) (lf 13429720636300764741676) (lf 3375485))) (node (node (node (lf 2617434119) (lf 100067638165556) (lf 2617434119) (lf 2617434119)) (lf 26941189333009) (lf 6107586579) (lf 8389615725)) (node (node (lf 12013756563) (lf 16644636744) (lf 12013756563) (lf 12013756563)) (lf 16845889723) (lf 123709890978005) (lf 3522857)) (node (lf 6241361947) (lf 55531042021381) (lf 15504023779) (lf 3490139)) (node (lf 8412490009117514285188) (lf 1794243) (lf 13503516619794991923246) (lf 9664225296))) (node (node (node (lf 40134925950981) (lf 12214362166) (lf 40134925950981) (lf 40134925950981)) (lf 11879686289) (lf 117112149942421) (lf 1148555360443678910)) (node (node (lf 99516339626131) (lf 16644751446) (lf 99516339626131) (lf 99516339626131)) (lf 8389042221) (lf 9298167940976811344076) (lf 3473719)) (node (lf 855771900466610318) (lf 1630279) (lf 61029942616135) (lf 3539301)) (node (lf 8486285992611741450374) (lf 13758931085) (lf 130857723101360) (lf 16644276252))) (node (node (node (lf 110512261177481) (lf 117660629778496) (lf 110512261177481) (lf 110512261177481)) (lf 29140480991253) (lf 1108003719927611542) (lf 3449251)) (node (node (lf 1252030384766599174) (lf 15772467302) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 140200686117039) (lf 15101321435) (lf 3293509)) (node (lf 1581217) (lf 118211393151111) (lf 57731139051561) (lf 3211631)) (node (lf 1532077) (lf 13893165199) (lf 2056371) (lf 14227767331))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11ba316c58d0c59 0x13c4237491786ca 0x136c3ef491986d6 0x24763c9874a9237) (w 0x11c248fc6210cad 0x8540a54921886a 0x19042f384549247 0xbe417f8204924b)) (q (w 0xbfe2f3865685f3 0x14240b38051080d 0x1d62493c229045a 0x144c23c49298f46) (w 0x1eb4398492b8c26 0xa4a497c709125b 0x1d9c37085690bda 0x1cdc39c86810d06))) (q (q (w 0xd942be81c908ea 0x24c63d686d88d03 0x1d243d0c7a30f41 0x24d629289338c82) (w 0x7ec17981c3051d 0x19c435586c50366 0x1c334866f0cd6 0x168c018835a926f)) (q (w 0x18c4322846108c6 0x17a414849398886 0x1ec4370893b8cae 0x1cd439c867f0d06) (w 0x142427f83c0927b 0x25062f78470927f 0x19144a1c5fd08c5 0x251e3178644928b)))) (q (q (q (w 0x11f24a4c43508ad 0x2536086894b8c26 0x52a4a7c7ad0f55 0x12024a8c13101be) (w 0xdcc23dc47b0bee 0xabc41149538a02 0x168c46449559116 0xbf4102495791a6)) (q (w 0x14ec2b2495985ee 0x2576317864892b7 0x1c924afc0ed08c5 0x258e39889618f5a) (w 0x1c5a4b2c2ad12a9 0xaac41c47178f2e 0x1d1a4aac95512ca 0x25a63d589678f5a))) (q (q (w 0x258c22c496b8a4e 0x1a243c485f092db 0x25be15488388f13 0x182c30e4971854a) (w 0x1d9c3c3873692e7 0x25de2f5854c92eb 0x1d244bcc7a30e4d 0x259e4b3873092f7)) (q (w 0x1d3c3a6497d88de 0x11fa4bfc6f30e9b 0x1e4c394498186ee 0x260e2f386528e53) (w 0x215a4c2c34508c1 0x261e4b8881f055e 0x12024c4c62f0c8d 0x1206309851706f2))))) (q (q (q (q (w 0x195a4c5c37908f5 0x1eb4376498d85da 0x264621683a4931f 0x1bb207fc69901fd) (w 0x5d40af49939262 0x1f3407687d6932b 0x1a6634c8100932f 0x5824ccc34508d1)) (q (w 0x1b64147499b82ea 0x267621685368db3 0x267e42b80ed11a1 0x1a724d0c5a30c99) (w 0x17fc32346778cee 0x1b243a2871c8d3b 0x6a4d1c1fb075e 0x19ec36549a586f2))) (q (q (w 0x110423146cb83f6 0x26a617f846e934f 0x25324d5c6330409 0x5d4095494d8a2e) (w 0x3940738848935b 0x136c2314997932e 0xe8c1ea83a4935f 0x1a7e33d869e9363)) (q (w 0x6a4d9c7a30da1 0x21c2456c815115a 0x19324dac29f055e 0x26e626e89b78b52) (w 0x26ee396874f0da9 0x26fe22c89bd8506 0x1e1c39549c184d2 0x153422c89c38eb6)))) (q (q (q (w 0xc161828204938b 0x1cb24c7c98f0f55 0xcac4d249c78e9e 0x2726302847e934b) (w 0x272e0c581891101 0x262a4e6c5970c99 0x62c09549cf89f6 0x274e282847a93a3)) (q (w 0x195a4eac7ad0ec1 0x168c2ec49d78c4e 0x276e268852c93b3 0x7ea4eec5ef08b1) (w 0x142c29a46c98d92 0x123c29849df8302 0x278e26a864893c3 0xfec24583db0781))) (q (q (w 0x11c24f2c5350a6e 0x13644cc49e785fe 0x27a603e812a9333 0x20fa4f5c2a91091) (w 0xa3a4f6c2a10552 0x1e4c37849ef85da 0x125428d49f18d72 0x59c0af83fb13e7)) (q (w 0x27de1a5855693eb 0x1dfa4fcc425074d 0x1c5e2df83af0e2e 0x1a0c3d887391351) (w 0xa3c36e86e10cfe 0x1cd2341c2ed09e6 0x27ee3d889a98f26 0x17bc4c689fd88de)))))) (q (q (q (q (q (w 0x1a0e27986830bd2 0x1d2c386c7930e19 0x149c500c39713ff 0x2816317865c9407) (w 0x1b763d887930db9 0x1782503c657051e 0x1e443374a09844e 0x283600386c51417)) (q (w 0x1c62507c7930d71 0x282e1d780071416 0x11ba499c9330a45 0x1e8c3854a1189e6) (w 0x132424d4a138e4e 0x16bc2a94a15826a 0x285e134828e8b5f 0x195a50cc1ab0a99))) (q (q (w 0xaf41884a1b92d2 0x1c2250ec16702c2 0x19ec33c4a1f9262 0x19ee13980c28cf3) (w 0x1d6422a85eb0a91 0x148a3acc67d0e4e 0x1d3c39c4a218e9a 0x7a2512c6e11447)) (q (w 0xc5c48f4a278356 0x19fc3a387b10a4a 0x11bc39887350d12 0x285a18bc4ad086a) (w 0x34422b467f85da 0x15fc2a64735895e 0x25f42924a298356 0x28ae21a846e92fb)))) (q (q (q (w 0x28b62f082130bb1 0x16d2517c9670a49 0x772518c5d9145a 0x8120f8c22703e2) (w 0x289414946378c6e 0x1c463a787109467 0x28d60f683970d7a 0x115251bc50f08f9)) (q (w 0x1ca43d24a39866e 0xcc4320845d1477 0x28f62aa85570b2e 0x19be338866f000d) (w 0x2842338c6890db1 0x1a2621a845712c6 0x58a36cc4090bb1 0xcdc4274a3f8266))) (q (q (w 0x1b2c3c24a41908e 0x29161e686409487 0x1afa35cc91d0d71 0x1a1c37146bf8d0e) (w 0x1b5a48ec28f0dc7 0x28340fd46878d0e 0x28364ff85288daf 0xa3a362c6c503f5)) (q (w 0x28ec22b4a478bda 0x1c641d74a498c82 0x144409a849a8e33 0x168c2aa4a4b8c6a) (w 0x1c9c4ee8282949b 0x24a435b46d18da2 0x1b463d186d093bb 0x9e2387c7870e1d))))) (q (q (q (q (w 0x284c22c40bf817e 0x293e043815484f3 0x19f633e872708b9 0x195a528c33108b1) (w 0x12ac22a4a538bd2 0x19ac334800694ab 0x19ae3c386ba8cd3 0x11ca35dc4af0a49)) (q (w 0x13cc18b4a579466 0x296607c8474862f 0x199a31bc5950c6d 0x284252dc6350a22) (w 0x197a517c4f3145e 0x6740f84a5d8c5e 0x297e21a8a1083e3 0x8942df82e91485))) (q (q (w 0xa4a174c6530cae 0xd5c2ab4a4384d2 0x298e2f7847294c3 0x29960d5857f03d5) (w 0x2aa533c131029d 0x1e543504a698112 0x11d44b385268d43 0x29b612f80aa94d7)) (q (w 0x20f2537c35708d1 0x30a538c82d09e6 0x29d60708a738262 0x25fe18c897f0a51) (w 0x29de3a7875d0a9d 0x1ad253cc0710151 0x4d40a74a7b8f5a 0x29fe07c829294fb)))) (q (q (q (w 0x2a0616182c10c0d 0x11ca53cc08714f1 0xa5214bc297144a 0x14ba4c9c3191326) (w 0x11042324a8387e6 0x2a1e3d68756950b 0x2a2614185ed0a95 0x2a2e2f083d90bb5)) (q (w 0x2a362b285e50cb5 0x1ec2547c0970159 0x2240aa4a918f26 0x284e50983989527) (w 0x115a54aca7b0e61 0x11ca54bc92112c6 0x1e8c3b14a9992ea 0x2a7610a81549537))) (q (q (w 0x2a7e2dc85bb1345 0xe9a550c5eb0ad1 0x24bc1ca4aa3885a 0x2a9e2f78476954b) (w 0x17b43a787690ad1 0x1ce623982970e72 0x1da626884230a6d 0x191a4e1c9c30a91)) (q (w 0x2a443b24aa98b2e 0x102427585349523 0x1eae4b087aa9557 0x24fe4228855127d) (w 0x1c9a3b3c7870ecd 0x14ec2b487279536 0x290422c496188ae 0x14d254dc38b086a))))))) (q (q (q (q (q (q (w 0x141429a4aad883a 0x10742808534955f 0x13ec26185309563 0x1d8653d87609567) (w 0x1cb253dc35f0aed 0x1e1c3ad472d94ee 0x1e1e07584628eb7 0x11ca53bc0970471)) (q (w 0xd7c2b44ab59542 0x2ae609982c4956f 0x191a55dc133029d 0x2a1c3984abd8b46) (w 0xd9419b84730a9a 0x1242b947318a76 0x2afe0768464950f 0x2afa32ec5c30cb9))) (q (q (w 0xf6429b4ac18882 0x19e633c80069587 0x2b1629f86170ae5 0x1ce2563c0610731) (w 0x2540564ac986ca 0xc1618583049597 0xe52185c53b0acd 0x1bdc37a427984f2)) (q (w 0x2b3601681548deb 0x2b3e1b2853b0ad1 0x1d92568c6370cbd 0x133423147658f26) (w 0x16941a385528f27 0x2b56275853095a7 0x2a5a56bc53f0ad9 0xac2324a97886a)))) (q (q (q (w 0x1cb6396845495b3 0x264256dc6210ca9 0x172c31b499186f6 0x156256ec6650cc2) (w 0xc1c3304adf8bf6 0x1992570c637040a 0x6fa331c6630be6 0x19960cd802d042a)) (q (w 0x17522cac5950c75 0xcac1c445d58b22 0xe1e19583868713 0x11321c2c32b0709) (w 0xca41ae444d865a 0xd66194835886bb 0x7721adc32906b5 0x6740ef41dd833a))) (q (q (w 0x16d62c785b483bf 0x6f20dfc19b037d 0x183430e41bd8336 0x2fe16080be8c77) (w 0x167a160c5870b41 0x161c2ce459f8b0e 0x74e0ca81d28b3b 0xdc21a1c3210685)) (q (w 0xc8c1b743718646 0x16862c485c086df 0x16fa1a0c3210681 0x162c29e45bf8b12) (w 0x6ce0c981b28a7b 0x29e2240c1190901 0x15e456745c1830e 0x279619489e494f3))))) (q (q (q (q (w 0x2a7a49cc3bf1271 0x8ac4934a9f8b12 0x24de0c98936924f 0x1a33ac675000d) (w 0x19cc003466d8cda 0xa63428028800f 0x2da339c68f016d 0x1a4c05b46858d22)) (q (w 0x1a3e36081fa816f 0x7ea348c6c303f5 0x1c541d741fb8d8e 0x1b0638d83ae8d27) (w 0xeba361c71d075d 0x1c841e943af8e3e 0x1b1e39e848887a7 0x14f2244c73f0911))) (q (q (w 0x1d5429e47158ea6 0x1c6e3c585f08a7b 0x17c238ec78f0be1 0x1e6431645f18f1a) (w 0x1c863ce862c8e3f 0x19ca316c79b0c59 0x1e8c34246738f5a 0xf4e3d183d28d0b)) (q (w 0x1c6a363c7a30d8d 0x1d3c244471b8f46 0x1a3637b868c8913 0x2da014c6f70051) (w 0x1e5438040b78dee 0x1a3e3ca868e8def 0x1dda349c7950d25 0x1e5c33647018f2e)))) (q (q (q (w 0x1a463cb86908cdb 0x1ab234bc7910d2d 0x1e4437d46ad8f22 0x1c563c887148df7) (w 0x1a37ec7810df9 0x1e040fd40078f02 0x1b063c086c083f7 0x1bfa354c7450d51)) (q (w 0x1d1438246ff8e8a 0x19d63a286748e0b 0x1aba361c7450d85 0x1bac35246af8dd6) (w 0xee61dc801a8d4b 0x6a196c32d0035 0xc7c00d43298652 0xcae195801a863f))) (q (q (w 0x6a197c32f0035 0xefc00d43b38766 0x1bae413801a877f 0x6a39ec8a10035) (w 0x225c00d473f9126 0x1d3e43c801a8e8b 0x6a3a9c8b10035 0x226c00d4755916a)) (q (w 0x1e06430801a8eef 0x6a3c5c8a50035 0x1f5400d478d908a 0x6600c83c08037) (w 0xf023c7c7f90781 0x541e0400f801e 0xf06408878e802b 0xc7a05fc19f017d)))))) (q (q (q (q (q (w 0x684197419f8fee 0xcbe0cc853c863f 0x1baa29ec1990e29 0x202c39e46eb8fce) (w 0x1cf63fe873e8e2b 0x1d3a39fc8010e89 0x20643a947458fe6 0x1d4e40e87548e9f)) (q (w 0x1e023aac8050eed 0x203c3c547778fde 0x1e2e3f5878c8f03 0x24e200dc7c90035) (w 0x15e4398478d876a 0x1e3e0d58a888e63 0x26423c8c1ab0a9d 0xd2c1d3479580da))) (q (q (w 0x5400c88ac8f2f 0xe9a3ccc909001e 0xa423cdc42d069e 0x1e8e3da879d8dc6) (w 0x1eb62d284270bb1 0x161c10483cd1345 0x230a3e4c54b0a9a 0x1f323eac8fb066e)) (q (w 0x14b23f5c2d505b6 0x111419447f3883a 0x24823fcc46912be 0x136c32647fd927a) (w 0x8a411980a69003 0x209e37c83409023 0x211621c84371415 0x26aa430ca0d0731)))) (q (q (q (w 0x84e32686490426 0x7160e281cb0dad 0x81243cc62f0cc1 0x275a128c25b04a2) (w 0x724185425b89de 0x225e1388ab89127 0x127444dc61f0c91 0x7a2450c5230cae)) (q (w 0x2852452c1950326 0x22c6318850f088e 0x22d622481150185 0x24e606f813104e6) (w 0x14924c8c49f075d 0x13bc12d89ab92d2 0x9bc14849d7893e 0x283624f84549417))) (q (q (w 0x21e250ac4ef0a49 0x12744e64a898c26 0x150e2a1871a959f 0x25e44a782ff08ad) (w 0x2b8e29287490e8e 0x1922572c50d0f31 0x128c50a4ae78c66 0x2ba60e48568942b)) (q (w 0x136c575c0f308c5 0x2bbe1f0864895db 0x1e62495c3731255 0x262432483e1098a) (w 0x135c4c24af18c5e 0x14542878798930b 0x5400c874495e7 0x17a41474af5801e))))) (q (q (q (q (w 0x2be60e3829295ef 0x1ce0438073015d 0xc72034c0691595 0x2240534acb8602) (w 0x253c49d4afb812a 0x24ee3a887470dc6 0xad417a81fb0dd1 0xf7c017835a85eb)) (q (w 0x1ba6079815508ce 0x11ea57ec58d0c81 0x1a44564aff8a2a 0x13643cc406980e6) (w 0x45408c88ac80e7 0x87c11086549603 0xc9419084549607 0x87c1108658960b))) (q (q (w 0x2c260bc8aca960f 0x2c2e34987750581 0x2c362c382090792 0x2c0a585c5871615) (w 0x2c0e10f821d15ee 0x92e125868f0d99 0xb02587c2f1051d 0x9b45874b118412)) (q (w 0x29de1848a76961f 0x15a2589c30d10f1 0x87c1474b158bda 0x2bf62c38afc962f) (w 0x15a258cc1831595 0x8741854b1b8082 0xcf44224b1d8442 0x2c7e582845708ba)))) (q (q (q (w 0x178258dc03f1635 0xeac20a4b218b86 0x46c14c43ab875a 0x17fc32444158c36) (w 0x16243294b23850e 0xf3c2a44b258b1a 0x2c9e2e18662879f 0x1912594c53b1635)) (q (w 0xcc1944b2b8b2e 0x2cbe01181ea965b 0x3c00c80150e29 0x2cce2e186669663) (w 0x2cb259ac2e50cad 0x222457a4b2d8336 0xf141e487589113 0x2bd62fc8286878b))) (q (q (w 0x139623283db09c9 0x262259bc5c91409 0x10840554b398b56 0xdf42034b3b8132) (w 0x145404c84210b8a 0x2cfe00c832a967b 0x5e456e825d0639 0x1dec2cf4add8602)) (q (w 0x1e142df4b418d86 0x8f412186c89687 0x3c00a8754968b 0xe623aac8dd0032) (w 0x5dc03448dd93fe 0xc644f881ec80d3 0x2d1e4d5898c93e3 0x11fa5a4c5fb0ccd)))))))) (q (q (q (q (q (q (q (w 0x47630d8379023a 0x1152500ca010a51 0x253c32c4b4b886e 0xc644c78658969b) (w 0x13742648798931f 0x2d46319864a969f 0x224c5a9ca910cb1 0x2c04579847a96ab)) (q (w 0x2d663b081ec96af 0x97412982f915a1 0x15344ee81ea95a3 0x16fa4eec53b0392) (w 0x60c18e47838f06 0xfc42b4418384c6 0x72429d857b1126 0x2b442e18a8a96b7))) (q (q (w 0xbcc3644b5d8b86 0x2d862db865296bf 0x15cc2b682310409 0x19242d585fb0c66) (w 0x17143cc4b638c9a 0x2d9e1bb83a496cb 0x2da620c84250f31 0xd6a55bc9d5156d)) (q (w 0x2dae231846507b6 0x247a5b6c6330c8d 0x8d457049ab9356 0x2a2659c8a89140a) (w 0xd6a5b7c0151659 0x11941ed8b71801e 0x1b8c3b54b7388c6 0x13d427786c296eb)))) (q (q (q (w 0x18a41368a0689df 0x283621b8a0c96ef 0x1d1a338c6710d69 0x1ed432c4b4d969a) (w 0x7245ac856896f3 0x199a5acc57b0a76 0x12b42924b7b87fa 0x2dfe25a852496fb)) (q (w 0x2e0612e82530409 0x2cfa46ec8dd0a45 0xe9a59fc37306f2 0x4d40a54b838692) (w 0x2e1e1bb847a970b 0x2e261b9851508f1 0x2e2e4d8835d0745 0x15cc2b6823103b9))) (q (q (w 0x3e449d8526971b 0xe94015839c971f 0x2e4e35c81ec9723 0x115a5cac1c913e1) (w 0x2e662928b9792f6 0xcb2577caef1311 0x25a43294b9b8892 0x18843294b9d8a4a)) (q (w 0x28c62e48a30973f 0x251a5d0c08b02a9 0x197a5d1c5a909ae 0x18725d2c5cb061e) (w 0x2c1444a4ba78c12 0x2eae1ee835a9753 0x2eb63ae89c708a9 0x25e42cc833d1249))))) (q (q (q (q (w 0x73c1474baf8f42 0x7441494bb185d6 0x2ed628684789767 0x138a5dbc1150e29) (w 0x167a1dac4e9076a 0x149a271c68f0eea 0x5bc35d44e98826 0x142420b85348d77)) (q (w 0x584119809e9773 0x185452e409f82c6 0x2eee26684688467 0x116a5dec5a30c89) (w 0x2b4222dc75d138e 0xe1a568c6110b86 0x11c5434bbf8092 0x2f062d2855a950f))) (q (q (w 0x259e292896708e1 0x11f25e1c5970a91 0x16ac3264bc58222 0x2f26036832c978f) (w 0x1be633486f90685 0x192a5e5c089015d 0x2a8448b4bcd8b62 0x169c0dc85549543)) (q (w 0x1cb619b872c8b4f 0x2f3e48b89631471 0x154a5e8c53f0aa9 0x286c2924bd38a7e) (w 0x2f5619b89c49437 0x19325ebc709072d 0x2a4432a4bd9899a 0x2f6e4e184589523)))) (q (q (q (w 0x1284276843b12cd 0x2f7e216853497bb 0x2f860ca8197051d 0x24f223bc93d08ed) (w 0x19225f1c4f305da 0x1f4a24cc499091e 0xaa4421813505c2 0x14c224cc499115e)) (q (w 0x13cc35d4be58302 0x2c1625d8b048d77 0x59a5f3c5cb0cc5 0x284211bc663046e) (w 0xd342344be9925a 0x10c42994beb81e2 0x1e6e03b879a97db 0x2cca24cc4991155))) (q (q (w 0xdd42b64b338c22 0x2fc630885cd17df 0x3a32ec6110cb9 0x29c05780990856) (w 0x91c3df8071010e 0x2fce0ba823b1152 0x2a0a5fac4411299 0x10742974bf78a02)) (q (w 0x1724283866297f3 0x64007819e97f7 0xf5c5ffc41d17fb 0xfe40b34c019152) (w 0x104c4304c038a6a 0x301630b847e90c3 0x1f4a603c2170379 0x185c4c04c098262)))))) (q (q (q (q (q (w 0xc9c1918ae89303 0x2ffe2138bfe9817 0x198a606c34b08c9 0x192a607c5c90a32) (w 0x16c44c44c1189b6 0x1e763ce873a9827 0x3a60ac49d12b9 0x80c5708aef0a32)) (q (w 0x22a43fb813903fe 0x19220ffc62f0c12 0x67c26687870bfa 0xbc0ba81548fef) (w 0x2bbe07584db08d2 0x210a60bc2af1049 0x3ac596828705a6 0x3e423b4c19833e))) (q (q (w 0x226223bc3250646 0x11a4220849d145e 0x5bc4598c1908ca 0x3ac57787d303fe) (w 0xc9419187f7113a 0xaa442141ff833e 0x1f4c577c2d30fef 0x1a6c0804c1990ee)) (q (w 0x18a41688b0303f6 0x253c3c483190522 0x1cbc39286f50dc6 0xc941918a2f08aa) (w 0x1400188a70fea 0x9a417683270642 0x226427984768007 0x38c038812b021a)))) (q (q (q (w 0xc0b581710f7e 0x21dc17682a91086 0x2e9c45940039832 0x187c3c440038006) (w 0x1efa002c327064a 0x5ac0b88155010e 0xc645f98c1688ef 0x1445986ed05da)) (q (w 0x126423b86490c5e 0x217c45580e304d2 0x18bc5d24005833e 0xaa4002884288ef) (w 0x67c60c8003093a 0x22ac43b81ff112a 0x3a001c85f0932 0x2f9429b850907b2))) (q (q (w 0x22a426a864d02f6 0x14246008534800b 0x1924268800f0302 0x227400281390586) (w 0x67c24c88a90006 0xc15480be8007 0xe45582ad1156 0x1d7a002c41f0a69)) (q (w 0xfec23f419f8d0e 0x5f44f441ff88fa 0x12665778c088587 0xc24c82ad10ed) (w 0xf6c23240039156 0x1394231449988c6 0xaa416a884289cb 0x21dc4558003115e))))) (q (q (q (q (w 0x302a001c8ab055a 0x91c18c47bf8afa 0x229e3df8c168feb 0x2632577c8a917fd) (w 0x1c3c1ca4bf38c42 0x1874306889897ff 0x302626584689803 0x11f2605c6870505)) (q (w 0x11ea60bc47900a2 0x7da60cc11906fe 0x26e41ac4c1b84c2 0x307e08c8482983b) (w 0x14c2610c4270a6d 0x109c00a4c238316 0x14c429b849507ea 0x1c944ea88a6984b))) (q (q (w 0x59a453c44f1752 0x27415e81810212 0x133c00a81390a12 0x123c45388950996) (w 0x227400888a9093a 0x22a40c08c24914f 0x229e451889d114e 0x2ea63b586e313dd)) (q (w 0x6041d289e5074d 0xc454842d00da 0x25cc44e88a71122 0x2782001c85f0006) (w 0x72434148a7892a 0x21dc157882513c3 0x187430488b3055a 0x18ec44c88b38646)))) (q (q (q (w 0xc4b988a310be 0x22662798bf28007 0x11044d7c0e7135d 0xdee1bd83a293cb) (w 0x14ba561cac30c99 0xa8c07b4c25884e 0xd1c1cf40f78256 0xc4554c278846)) (q (w 0x2bbe00a8aee8007 0x30a614c1810a6d 0x41c06d82730892 0x254c4e780149857) (w 0x273e222846292a7 0x2db25fec01517f9 0x22a45774b6d8b46 0x22a45fe4aef883a))) (q (q (w 0xde461389529153 0x30324a9c06d021e 0x14fc2ab4bfd888a 0x22a627f88a8984f) (w 0x17f43224c2d8a12 0x30be1ea83d908c2 0x22ba618c1910a69 0x134c3e987f705c2)) (q (w 0x1fde4558c2909a2 0x1f4a614c2ed0521 0xab40c5887705a6 0x14d415488431156) (w 0x1fde45587f7185a 0x22aa43bc447182d 0x25e45824c178c3a 0x10b444887bf0ec6))))))) (q (q (q (q (q (q (w 0x12fc26188950fa6 0x17dc305849b1146 0x22ac001885f0be6 0x1fdc5778c170fee) (w 0x22462608aee8f7f 0x2244001849b15dd 0x22bc60b85f30bee 0x22a23dfc7f70f7e)) (q (w 0x1fdc3df889187ea 0x1f4c17088428f7f 0x130426182a7115e 0x1fdc0018aef0936) (w 0x17dc2f987bf104a 0x1fdc44888ab182e 0xa9e38686f08007 0xe3fb84270005))) (q (q (w 0x26023dfc6e316f1 0x25ac32c47d38892 0x22cc30588a28fef 0xc44e885f0c3a) (w 0x217e3178abc8007 0x2ba001c0031801 0x1782057c42b0116 0xfdc2ed48918832)) (q (w 0xc45548a38bc6 0x22a61ba83a48007 0x269a459c06d0255 0x111c51b496b81da) (w 0x28de223847c934f 0x2bbe2ab8c070aa5 0x3745fe4b058c02 0x2ff63178bbc96f3)))) (q (q (q (w 0x300600182a11155 0x2cae2a4849d1655 0x2c4a603c4cd08c1 0x141c59b4b138c2a) (w 0x305e10a81bc966f 0xd72616c1370589 0x30ce1ce8b9107ba 0x28c61d8841d1461)) (q (w 0x1cfa61ac9410525 0x233c00a800f0032 0x18dc1838896919f 0x97c12a8205112f) (w 0x11f41c18b9a986f 0x1b5a5cdc61708f6 0x2ec414982e70166 0xdac52f4c39851e))) (q (q (w 0x30f6308856c9877 0x29e41b281e30729 0xbc417989a2987f 0x12b431089349883) (w 0x310e01981bc926b 0x311625686211739 0x19e25a8cb510409 0x4e2623c0cb01a6)) (q (w 0x108c00a42bd857a 0xc141194c49882e 0x184c2238bb48467 0x26b608489ac976b) (w 0x2d0a625c2bd02c1 0x2be40d94c4d8d96 0x1b1433a86ad01fa 0xfac1b746ad8d92))))) (q (q (q (q (w 0x3146361862c989f 0x15a2398c4350e61 0xd942b44a999532 0x11fa629c199032a) (w 0xddc5624c558222 0x260e4c18470958b 0x25aa62bc2a91025 0x168c5e84c59899a)) (q (w 0x3176371829298b7 0x2972519ca3308e1 0x159a62fc5c30c22 0x1b7432a4b5396a6) (w 0x318e1ee835898c3 0x194a632c9d50acd 0x2522633c62109e6 0x104c2944c69895a))) (q (q (w 0x31b6156881298d7 0x315c3f482d50fe2 0x22462e4889098df 0xbc1ef8bbd06b9) (w 0xcc422a849d02aa 0x2af44044bbd889e 0x2f8418a88a49013 0x314c3b586e30d7e)) (q (w 0x317c40d48a58afa 0x6545f0867f05ca 0x20225f0cc570fd2 0x25e4324849d1472) (w 0x19fa404cbe10db6 0x18bc38d881b0db6 0x6640cb81950c3e 0x20320cccc570fd2)))) (q (q (q (w 0x1fc40cc88a51012 0x31bc40b843518da 0xd7c204839c9013 0x1a0c27988a10662) (w 0x135424e880708aa 0xa0c06887c70c92 0x26cc4bc874d0f6a 0xbb436d86e10dc6)) (q (w 0x1874304881b0cfe 0x65c0ca88090ff6 0x1fc40cc88130326 0x10d462b87e918da) (w 0xabc3f28c6f102e 0xa843f641939026 0x1f1a0c9c8130326 0x17cc169864909b6))) (q (q (w 0x64c3ff8c570fd2 0xab43f88c6f102e 0x17f423341938c3a 0x65e040812a832b) (w 0x204a0ccc3f50a6d 0x26ec22b41938326 0x64c31d88028d07 0x1f1e08387d28327)) (q (w 0x176c2f183f70ba9 0x1f9601983588fa7 0x14d23f4c4d11585 0x181a3f6c18f0862) (w 0x2a0405f81350b2a 0x64e0c98812817f 0xcba29ec3270a79 0x98c58c4327864e)))))) (q (q (q (q (q (w 0x16561eb8c2e865f 0x2eba3c6c4c50f19 0xef451847f1896e 0x1fe607687f8877b) (w 0x2d523fdc61116b9 0x15ec4ee47ff8af6 0x15c42fa85749007 0x15d62bd88928ae3)) (q (w 0xf121dbc3b70ff5 0x184c54443c5878e 0xe8c0188b8a8ff7 0x20e403f87c2900f) (w 0x311c4c8845480ff 0x103c205805b108a 0x64c0698391072a 0x127c25583ae9013))) (q (q (w 0x204e29d8a18901b 0x2dba40bc4d51341 0x250c324481b8032 0x1b5a449c4db01e6) (w 0x87c15a80b31636 0x285c14981e90506 0x9a437186bf0d0e 0x7a236bc1930392)) (q (w 0x1afc36b8207840e 0x19c40f446d78392 0x7242bd8b1d044a 0x2cc33a46718aea) (w 0x153414980251636 0x26cc49489310506 0xc13486b70d6a 0x15ec0d5853b0512)))) (q (q (q (w 0xa0a450c1930392 0x9a434386d7003e 0x1c7236bc2890006 0x19d41a086230872) (w 0x841c683cd1622 0x1d7c2a6854b0f92 0x7ac0f4803d0dae 0x1a3c37f87751142)) (q (w 0x2d6c14480030d92 0x14ec0e4857b0ad2 0x16240d582690ce2 0x1c72311c1930aea) (w 0x1c7221fc62b087e 0x1bec3128341108a 0x64c1e687191616 0x19a421b88268683))) (q (q (w 0xd04315843f0e3a 0xe341e682090c46 0x1b5c3af854d0a96 0x16245ad82890006) (w 0x7ac01e81e90aea 0x14ec0e4857b0ad2 0x2a7c29e43418326 0x83c11282b50d8a)) (q (w 0x2bf4320891f0ca6 0x1e8438d86c70f66 0x2d449087331446 0xa24001826f01f6) (w 0x1b1205ac193086a 0x194c1078225056a 0x1ecc57e8641123e 0x11cc3998a230f42))))) (q (q (q (q (w 0x1a5c334836701fa 0x64c14480030d2a 0x83c15a8b5e871b 0x1ecc57e8641123e) (w 0x64c3998a230f42 0x190410786c4887f 0x1e243d7879f164a 0xa2c15a82f30e36)) (q (w 0x4f4244453d8326 0x2bf413e83af01aa 0x1ebc3d987a10e36 0xd94193853d0cae) (w 0x19e421f846f06c2 0xc07e866f0cea 0x4f60c9838d0512 0x83c15a82f309c5))) (q (q (w 0x1ecc57e8641123e 0x24843998a230f42 0xcdc21a80b5027a 0x2d60c983330672) (w 0xa2c33c83270f11 0x247c1b3836501f6 0x24b44a7846f08e2 0x4f60c982890006)) (q (w 0x4f439280b508ad 0x2d621a83370672 0xad4179820f1899 0x2c94320836106ca) (w 0x1e9c237891f0ca6 0x1c944e3892d129e 0x64c21a80b508aa 0x4f60d88282816b)))) (q (q (q (w 0xcdc145ca1308a9 0x64c37c438d886a 0x122626a87d0887f 0x168c55e85fb0aa9) (w 0x14f63938a7889c7 0x1c3c3ad8c3f0a99 0x28e4392872b13aa 0x1932312c53b086a)) (q (w 0x24b461a43dd87ba 0xf6c3f246719262 0x1164623880c8d2f 0x153236bc1931472) (w 0x159a0cfc283033e 0xd942b246f9948e 0x2cc237fc53b0df7 0x1304268872791ea))) (q (q (w 0x11ca3d3cb3712ba 0x2dd414947c986ca 0x5d409c482794f2 0xa4a09cc16702d2) (w 0x11520b4c0fb04de 0x1e844bc84b7148a 0x19a434a80d49143 0x83416040d58326)) (q (w 0x8362f5854d0a92 0x3520ccc1990a61 0x14ca452c0fb01fa 0x4024c8c42709a6) (w 0x26ee148828f007e 0x2776022804908f5 0x3a509c70706dd 0x1492214c429083e))))))))) (q (q (q (q (q (q (q (q (w 0xba21e3c527078e 0x64c54f42e98326 0x7160c981c49433 0x1a334c1930cd1) (w 0x64c33640078326 0x21160c988448cdb 0x19ba33cc1930cf1 0x64c33a466f8326)) (q (w 0x1b260c986c88ceb 0x1b12365c1930d95 0x64c34746c58326 0x1a460c986908d1f) (w 0x2c7a0fdc19303f5 0x64c4d14a318326 0x29160c98b449347 0xbd2125c1930495))) (q (q (w 0x64c61c42f58326 0x2a060c98c40948f 0x1ab2544c193188d 0x38c45641938326) (w 0x1acc0e946ad81b2 0x19d43644a9f8cea 0x85c10885dc9587 0x1a2e334868a95fb)) (q (w 0x3142571c4f315c5 0x25e438d8a31090e 0x2c6627986589463 0x176258ec53b17a9) (w 0xeba58fc5a9084a 0x1041f58b318cf2 0x148c012833d0166 0x115c22a846f1242)))) (q (q (q (w 0x1ecc4bc89a90e9a 0x13cc21a87af0f62 0x102c1b0839087d7 0x2d560b78b7e968b) (w 0x275414985ed0acd 0x285a5aec6e316b7 0x73c2dd82f318c2 0x2dbe2d185e296bf)) (q (w 0x13821eec3db07b9 0x2dfe323864d0c62 0x14da5d7c1ab0505 0x8640aa4bd58322) (w 0x43c4ee812a97c3 0x2e6c1c3847a93bb 0x30d6140854e985f 0x35207fc66d01fd))) (q (q (w 0x13b438c4c398166 0xccc5984c3f89e2 0xd3407584689883 0x313630182c4988f) (w 0x7742bb4c518bf6 0x154c3f2855498a7 0x15bc029856c98af 0x307e1c18c1e98c3)) (q (w 0x2d631084f30169 0x188a636c1c9142d 0x24c463682f1041e 0x24a42a586b513aa) (w 0x15ec29d81ab0d6e 0x31c64ba891698df 0x284a639cc6f03d1 0x1b2c5a14a138cf2))))) (q (q (q (q (w 0xa641af8a589687 0xd6a52cc6190aee 0x310c2a9435b8056 0x163c1008c438aaa) (w 0x9445242018b26 0x13450e459388aa 0x25cc4844c7580a2 0x129c25c871898ef)) (q (w 0xa3a63cc66f01aa 0x268a63dc94f14a6 0x83c2a54c7d85d6 0xb443654c7f8416) (w 0xbfc48b4c81858e 0x2422641c92d129e 0x6ac6394c85855e 0x2152639c57b0392))) (q (q (w 0x8ec47a8c730552 0x20de41b8c7711fe 0x80641b82a90401 0x321410082a110dd) (w 0x20de21785d88403 0x215616582d91345 0x1a62437c3371025 0x80448446998cda)) (q (w 0x23d61b28aa08403 0x2ad2031c68b00c5 0x2422345c36d01fa 0x806100890f174e) (w 0x275447fcb15051d 0x43423d49098dc6 0x11fc5df812a921f 0x11c0f981de9543)))) (q (q (q (w 0x24b44ea88f4808f 0x23d62be862483e7 0xc2e51387610615 0x8042c785910bb5) (w 0x163e2508a188403 0x1d9448b85eb0df5 0x13cc63387b11352 0x1bee27985228b23)) (q (w 0xa3a55ac43508a9 0x25043d14b1584ce 0x28ec51c47a3927a 0xbb45ca493d8c82) (w 0x28ee02683869283 0xa3a5cac33708b1 0x16e43294bbf84da 0x12945a54c6789ea))) (q (q (w 0x13dc2374c77866e 0x1dd221dc3650876 0x19d45224c858d1e 0x69c12181ee990f) (w 0x9d40898a749913 0xcfc2a64a75888a 0x12dc3204c8b835a 0x1b140e3866e991b)) (q (w 0x32462558528991f 0x324e0e986910d61 0x11a264ac6190aed 0x1944d6402b8056) (w 0x32662f28566992f 0x53a64dc1c903e5 0x3f43374c9d893a 0x1a2e0e8868a993f)))))) (q (q (q (q (q (w 0x1a6e4dd80070d35 0xb024ddc0e70585 0x32862a4866f0ef2 0x25da13ac27514e5) (w 0x5c43fa4977866e 0x328e02681608feb 0x1b22652c0d30cdd 0xf3c22a4ca7834e)) (q (w 0x1d0c25e43cf867a 0x313c2374ca98d82 0x32b62858bec9957 0x32be26184d31111) (w 0x1952658c04303d5 0x4cc0af4cb385da 0xb8c0fd86e6996b 0x1b9e382878283f7))) (q (q (w 0x18442e7830f14b9 0x1c1613686c88b9f 0x1e0e19c83611661 0x15ca52ec2b90f11) (w 0x7c59741db83b6 0x7c01181ee965f 0x16342c58788996f 0x8fe11f86c48b17)) (q (w 0x195c1f88627075d 0x300407f458d8cb2 0x153c10782e281ff 0x69449b46279252) (w 0x15249bc1ab04d2 0xad432b4cb9812a 0x81c17142b58c52 0x30f2103c2ed051a)))) (q (q (q (w 0xd0a146c5c30a7e 0x1d0c34986fd06c2 0xd0e1e584bd0e82 0xa62349c18b1339) (w 0x129438c46fd8c2a 0x91411f44a5896e 0x239426a87da847f 0x1d0e2d1855a848b)) (q (w 0x7aa244c4891101 0x1b1411f821d00c6 0x7140f48c010cde 0x2cc07f4c3d9802) (w 0x1b1431587889977 0x11641e5843e8c57 0xae4390478988ae 0x17a432042b9890e))) (q (q (w 0x1c861808c5e890f 0x1e0e19983670f05 0x32c265ec4d50d25 0xe40f54cb1807a) (w 0x32c66588473007e 0x19a260bc02d182d 0xd0c3a0847301f6 0x15aa1a1c3cb097a)) (q (w 0x12f60e48c6d0ca2 0x19243ee84d511cd 0xf361e6859e8e83 0x184429f85c30add) (w 0xd9c02d8394997f 0x15ae0e4856a9983 0x282a661c5fb0aa5 0x80417c4a0b81f6))))) (q (q (q (q (w 0x816100820485f3 0xc124acc20112b1 0x80457043058402 0x3e100800e95c3) (w 0x942109c2010425 0x80400a42518402 0x661008018802b 0x2d8a3fdc2010ff5)) (q (w 0x8045b94b638402 0x2dc61008b7096e7 0x2b425c0c2011701 0x80459f4ad18402) (w 0x254e1008952967f 0x30da119c2010465 0x8046244c378402 0x2d461008b509893))) (q (q (w 0x206a214c2010851 0x2c3c11f42018402 0x3004337806303ca 0x7961368a5c80c7) (w 0x1b2211fc00f0f15 0x643bb481b85d6 0x171c53b4a5d801e 0x1d3a587c1d704aa)) (q (w 0x31240078cc58032 0x329a20bc423082e 0x543c04c498cea 0x28e23c0c00f0032) (w 0xfb41c84ca792f2 0x258c3e443ed87de 0x331e0408aa292c7 0x8fe00c8015047d)))) (q (q (q (w 0x332600780190dd5 0x2f9a5d2cba515c1 0x14ec2a54be7861e 0x333618782049997) (w 0x42404e8c4b02cd 0xd604380349897 0x331600780151989 0x333e16382d10d91)) (q (w 0x8da668c36708e5 0xc3c3314237861e 0x334607e8cd099a7 0x1f660ba81810fb1) (w 0x812126c24d014d 0x7dc127c24f04b2 0x966099820483ef 0x33560aa814f0112))) (q (q (w 0x335e0c8818b0fa1 0xc0e18483030409 0x6a66cc0971329 0x6e0078019002a) (w 0x257266dca2308dd 0x63c3db4cdd89aa 0x54664418f8316 0x297600a8a5c8f6f)) (q (w 0x31020e9c22303a5 0x8942df4c418672 0x25e429d83ce9993 0x2a942374cdf9252) (w 0x10642ea4ce186ca 0x285c0e9865899c7 0x1b14179858c99cb 0x9c10586790cde))))))) (q (q (q (q (q (q (w 0x116414183cb056a 0x339e144800304d2 0x74e50b81d30cb5 0x29e2674cb810639) (w 0x1f22675c7c912ea 0xcc41d047c992ea 0x32a61e58ca899db 0x10d435d84af172d)) (q (w 0x213c29e8a9a972f 0x41408488ac9537 0x33c62e3856e99df 0x812679c4c30f31) (w 0x5c46354897912e 0x33d61af8cec98d7 0x22b267bc5090f31 0x33e606d80e91896))) (q (q (w 0x163267dc5110f31 0x19e44bc8929079e 0x195c06787490bca 0x275c27983eb145e) (w 0x10d41768b970d76 0x24821e7c16f095e 0x192267ec4f317c6 0x258c51c4cff893a)) (q (w 0x19c57d4963886a 0x2bee114816680cf 0x2d2680c1050eed 0x1a2c33c40b5895a) (w 0x2292681c919075e 0x41438a4d058046 0x34263378c3e9a0f 0x28e41f6801f18f1)))) (q (q (q (w 0x1c444e38a2b072a 0x3f43ab875d125a 0x2c74398854d01f6 0xcdc21a853b06ca) (w 0x1cc65d6854c87db 0x1b6258ec5b70add 0xd9437f83910b6e 0x2eb60218a128db3)) (q (w 0x318a63cc6db0521 0xc62ab85550062 0x318e1b681d10e71 0x259a685c21b0409) (w 0x3240b783cf01fa 0x34362798435095e 0x340a033c25700cd 0x29aa12bc92d13aa))) (q (q (w 0x270c22a4d0386d6 0x2cae59584549387 0x1952651c0511945 0x1fc60d4d0f8446) (w 0x240260dc1e10f86 0x8422c4d118ae2 0x33441b38aa49a27 0x34565d3885a954b)) (q (w 0x261a611c4d51845 0x1ecc5464d1783c2 0x11bc39b8a230ece 0x2a361b584f90b72) (w 0x14ec36c85971385 0x1c3c39289d5066e 0x1b6621a8a390e56 0x13ac68cc65d1201))))) (q (q (q (q (w 0x33ce2698cf29a37 0x34762d283470ab5 0x248268fc4eb0cb9 0x1c9449689631a36) (w 0x33ea4b1c4351472 0xc1c1274cfb8a32 0x33c61178cf09a37 0x348626084d1047d)) (q (w 0x1c6c22c827f0a99 0x270213fc9791252 0x27ec5154d238362 0x27ee27c836117e6) (w 0x155a5f9c5b70ae1 0x4246804d258bea 0xa4c1f78bac9a03 0x9a421a84731242))) (q (q (w 0x2eb60688b9687df 0x295a5e7c435179d 0xee1b38aa50076 0x30fc5a2892f1241) (w 0x34c544866f101a 0x31f2552c4ab0196 0x1c3c1488b4505ce 0x1cbc39581af0dc6)) (q (w 0x127c55284591382 0x9a419b803b0956 0x25b448b403b886a 0x28624b6c435066e) (w 0x32142cf4aa585a2 0x321616a891098fb 0x28fa693c88b1a2e 0x10743cc4a3f860e)))) (q (q (q (w 0x53c29981351a53 0x148a695c18b1322 0x109c3cc4cab9956 0x14c40cc84ff1a5b) (w 0x7844aa4d2f8a6e 0x148a699c3131a63 0x349a4bdc45712f6 0xe82693c2af1a66)) (q (w 0x4d40a64d3386be 0xdb41b58b309a6b 0x34de1af8bf29663 0x132422a8b6919d9) (w 0x9c22c4ced893a 0x26cc4bc82830f12 0x1b04163871e8f13 0x18f421a8cdf0e36))) (q (q (w 0x14ec68b82691a4e 0x31e668b826918f2 0x3ec17581cf052d 0x28c433c86cb06d6) (w 0x4f422b82c70572 0x25e438d8cdf05a2 0x349c31e84351366 0xa5e29d8d1704d2)) (q (w 0x127c09786a10d55 0x1a1416882c70366 0xa0c22b800101f6 0x9a44d989790f12) (w 0x2b2350c43505a6 0x2fcc48046ab8132 0xa0c16881b29463 0x2fce24f87828367)))))) (q (q (q (q (q (w 0x19e4691c33f1a45 0x158c5f44d399512 0x115432c8ce50e4a 0x30d25f4c43507d6) (w 0x1ebc0fc89290582 0x20345468ce5153e 0x10d433f8be90956 0xbb4693863d03c2)) (q (w 0x19b43588a890efa 0x32c0698cfd01fa 0x12ac2c64be99a2e 0x288c3da845514be) (w 0x1b6c37086e312f2 0x1eac5064c35886a 0xbb461a8be904b6 0x345c67e80fd1512))) (q (q (w 0x33945128a10941b 0xebc1f58a8d0b1a 0x289668b81e1086a 0x18aa3cec79d1241) (w 0xb44655853b039e 0x1b8c4968749051e 0x9a4397872512f2 0x19642b18ce48c57)) (q (w 0x2fa6496894f14be 0x1d443a386e30cfe 0x19fc3588be8986b 0x1c940d886e30cda) (w 0x10d422c89c10e5e 0x33f407d80fd05da 0x68c0b88c1a9957 0x16f410e8283131e)))) (q (q (q (w 0x7045f48a9f0d9e 0xbb413481e10cfe 0x2a7e455866d0d62 0x288c3da8ce714bd) (w 0x1b8437189b312f2 0x28945468a9f0db6 0xcf41768435075e 0xcfc33686b10cf2)) (q (w 0x3f40f08d171956 0x2a7e67e80fb1156 0x127c315c62b08ad 0x19e43378707153e) (w 0x78421a8cab067e 0xbb41c588ab1a2e 0x2a7e67e80fb01fa 0x270416881b11585))) (q (q (w 0x1164654845697d3 0x34461187de9837 0x1f7a654cd271a2e 0x345c6118ce585a6) (w 0x339e47584eb1a4e 0x34ee26084d10f31 0x1e6269ec3f70f31 0x1da42988bb90982)) (q (w 0x339c6984d3f917e 0x22ac01d896299cf 0x2c4c438862f0077 0x13ac69384f31226) (w 0xdb452b49639a2e 0x350e68c8d4183a2 0x22ac21a880d1512 0x2c4c43882690c5e))))) (q (q (q (q (w 0xb9c1758ac29a8b 0xa4416883ef0d16 0x1c94371892d13aa 0x22ac6a284550e5e) (w 0x349c589887104d2 0x345c06980cb086a 0x30fc6a1866e87df 0x34c4b183ef067a)) (q (w 0x18bc27888ab0196 0x244c589887104d2 0x345c2758d2709e6 0x4b416243ef886a) (w 0x2fa42fc80b703ee 0xbac0e0804310f2 0xa44149847305ca 0x68c16386e3125a))) (q (q (w 0x11644e0872f0e4a 0x9a440a88ab086a 0x18bc2758b1310e2 0x345c27989131a4e) (w 0x4bc05b871c858b 0x3504173866f0c5a 0x18f421a853b18f2 0x346468b82691a4e)) (q (w 0x30fc36186c10d46 0x204162833d067e 0xb4c1f7803b117e 0x18bc27684f11156) (w 0x13cc4898b1310e2 0xee68b84eb1a4e 0x2de4ad8bb10b41 0x2754489865d1202)))) (q (q (q (w 0x115439787250dc6 0x1e1440683af067a 0x3ec69c82691156 0x34c401d846d01fa) (w 0x244c3178b1310e2 0x339c27984f109da 0x349c68b843509d6 0x9a4614403b9156)) (q (w 0xb1414f8870858b 0x244c490873b0dc6 0x18b665488ea87df 0x142c1f7c3ef1a2d) (w 0x18b6475803b0c5a 0xcc419b8cc7117d 0x2484399897908b2 0xec475862d086a))) (q (q (w 0x23ac3b488be8c5b 0x78431689548d17 0x13fc4db87988c5b 0x135406281991a56) (w 0x1f7c0c58d270d47 0x1b0668b88eb01a2 0x2ec45ed85e503a5 0x193436486b10b2e)) (q (w 0x1b8c4a7866d0cea 0x1c940d781b1058e 0x9a422c89c10e5e 0x13fc3cc41b185da) (w 0x1a2c61181d39772 0x13540d88337117e 0x339447581811156 0xa7c43880fd01f6)))))))) (q (q (q (q (q (q (q (w 0x345c0f084351226 0x1b04316803b1a4e 0x18b62d582048363 0x345c0d88cdd19c9) (w 0x7844aa88eb1a4e 0x350462f89008363 0x10d406580d30cea 0x150a358c2691156)) (q (w 0x2a5c14184590572 0xb4436486cb0d62 0xb9c175868712f2 0x1e7439d873305ca) (w 0xa7c43882691242 0x345c21a83ef0c9e 0x7844aa8d270c7a 0xeac51042b98076))) (q (q (w 0x275c12d81710f66 0xcdc19e8453144a 0x2a2439182ed141a 0x32c06986750d66) (w 0x22ac4da80fd1a2e 0x2a7c45f43ab9226 0x7844da8cab066e 0xeac48988ab1a2e)) (q (w 0xb4416085488757 0xfbe29d82570eae 0x170c2a1cb1f19f5 0xfba2a4c62f0cba) (w 0x10d4255849f08a6 0x34c0658d270c7a 0xb9c40d43ef9a2e 0x170c5458cfa8d63)))) (q (q (q (w 0x7d467089010cba 0x22fc19b812b00ae 0xacc0fb41f5886a 0x2ec452386c90382) (w 0x1cbc0d181af0dc6 0x19d413484550e62 0x6be29d80d30196 0x70415981a303ed)) (q (w 0xb04523871f0a96 0x1ccc16886e30e36 0x95c48c87570e76 0x1df40038269075e) (w 0x1d9c05b40078a76 0x28ac39d87370dc6 0x12145b483a106be 0xcc419e8007075a))) (q (q (w 0x152448083ef035e 0x1df43c281f50102 0x26d413480fd1512 0x2054455863d086a) (w 0xeac317864f01f2 0x34c06580c51a4e 0x3443ef81751a2e 0x26e467d40079a2e)) (q (w 0x25b405bc9010cba 0x2ec466741af8c5e 0x240414b86db03eb 0x19d40d788bf0a92) (w 0x3f407d8d230fbe 0x10d44da826905a6 0x193c4558d271a2e 0xae44aa80070756))))) (q (q (q (q (w 0x1e0f0803b0362 0xee47581811a7d 0x22fc01d868b03a5 0x339201dc8eb0302) (w 0x217c48941b189aa 0x23dc4d08d2683a7 0x93c45141f7800e 0x13243cc85a316da)) (q (w 0x349c0fb824f89ba 0x1f7c00388f7102a 0x2572003cd1705a6 0x1c4aa41f7849e) (w 0x2c4c489400783c2 0x7ea127c4eb09e6 0x38c52741fb8416 0xc9a159cd01052f))) (q (q (w 0xcdc65542b98cf2 0x18ac1d743ab89e6 0x19bc19e8703101a 0x348c655866d0cf2) (w 0x3f417684f3086a 0x16321f7ccfd01f6 0x187c59543eb87d6 0x9fe4bc892904fe)) (q (w 0x1bfc27585b71409 0x9fc39987631456 0x182421a853b066e 0xcdc13f462b86ca) (w 0x66c526427f8a76 0x1b064ea83408d17 0xa0c0cf86cf067e 0x9a40d5853b18de)))) (q (q (q (w 0x1c0e0d489368dff 0x7ac1a08b7500c5 0x9a40d58c7318de 0x3f46a0471b8392) (w 0x275425e846e8e3f 0x26fa25ec931125a 0x1162391c1ab066e 0x271c508845717e6)) (q (w 0x10d436786d5125a 0x1b8c0f287029037 0x17c20f2c72f0e4a 0x127c314878319b6) (w 0x1cd422b845905c6 0x19a419386e503ca 0xa0c10581a90cf2 0x13cc07d80fd1036))) (q (q (w 0x82e21a82690e46 0x1cec34381fb0505 0x248425782f105e6 0x9a41058a970f3a) (w 0x26f422b41fb89e6 0x6a415c81e48417 0x9a439786870506 0xae635c81ee83cb)) (q (w 0x114c32685970f21 0xd9c52b42e3893a 0xd7c52b4327838e 0xd9e2b7856d0382) (w 0x81a2f8c3fb1505 0x1afc63682f10e06 0x271c68942078dc6 0x7a40f586d500c6)))))) (q (q (q (q (q (w 0x31b417887030506 0x30043c486db0d6e 0x18e37f81c904d2 0xbc439986e50c4d) (w 0xc9c3ce89210cd2 0x34c0688269086a 0x189e19b81ab0196 0x287235cc9731109)) (q (w 0x10162e88401080a 0x1d1458285f914e5 0x4ac03680770c3a 0x1c6c22a88830662) (w 0x30ec48b880d10f6 0x81c0ba872f0e76 0x9ec2798a3301f2 0x1f4454480c50392))) (q (q (w 0x34c33486e501a2 0x9a4411871f1802 0x21ea381c0cb086a 0x28ac44483650846) (w 0x28cc103873b09fe 0x14c40cc853709d6 0x1c0c44084891396 0x32c3e886690dca)) (q (w 0x1c7c31e80d101a6 0x1ae40e4843504d2 0x34c415688231802 0x108e24e89a0840f) (w 0x3ec03183650d12 0x9a438f84f31466 0x1bfc44181c9086a 0x116409f83428913)))) (q (q (q (w 0x25e43428a2308ae 0x28cc36d86e109ee 0x10d400080fb02d2 0x13fc444413f84d2) (w 0x12743f485310332 0x12f439284570302 0x220409f806306ca 0x72410386ff0912)) (q (w 0xab441186b90e3e 0x34c431e843504d2 0x104c56340639802 0x81e150885c827f) (w 0x18e0318343855a 0x1d7c3ab86bf0d81 0x9a429d81ab0a96 0xd9439d846e8913))) (q (q (w 0x197c20088788d0b 0x2e9c44746b98c5e 0x1892031c063055a 0x18961c5884f1482) (w 0x16dc2758c710ad5 0xd94317865f10f2 0x1b0615488408cbf 0x18e03186e5855a)) (q (w 0x1c0e06889bd0e69 0x1c8c39ac5ed1389 0x1eda391c1ab066e 0xc8462047838982) (w 0x1a1c3ad878e9113 0x1e3a451c72f0e56 0x193434389290b2e 0x11c424e873b0e66))))) (q (q (q (q (w 0x1e3a238c435152e 0xab44434937939a 0x2f6a031c063110f 0x17142b8495b866e) (w 0x25b61ae83a092c7 0x11624dbc5ab05f1 0x15ec4aa49bd8a8e 0x28362f98abc9397)) (q (w 0x182c44289cb1106 0x18e30e82ad00c6 0x14e432385d706cd 0x2e043648c7f0c66) (w 0x32c494831d0cea 0xbc417981c701a6 0x28cc238873305ca 0x10d427989210f3a))) (q (q (w 0x26dc4c4436784d2 0x17142f045d798be 0x1e645b48b810f3b 0x26de40a86310c66) (w 0x2e042b681331899 0x1e6418e83750b8a 0x19242d584c912b2 0x6244dc89b70c8e)) (q (w 0x205421a87030fbe 0x6ac14e887104d2 0x1c41c82a310ae 0x28aa4e5c8bf0076) (w 0x15b2497c395125e 0x1cc43cc85390b8a 0xd845b1880d0992 0x2a2402b892f06be)))) (q (q (q (w 0xd9c07c80fd0256 0x6ac14e887109e6 0x26e40c480c5066e 0x3443ef85d71226) (w 0x10d400388390e46 0xd9e40a82a310ae 0x2d8c31885f10f31 0xd9c47584d50c92)) (q (w 0x3443ef81891372 0x300421a89cb0e46 0x215c0038839102a 0x17142ec43678546) (w 0x2e022ebc79916d2 0x2c443c845f19572 0x103c35f875b03de 0x1b5c1c6872f0e56))) (q (q (w 0x1df44978361101a 0x3f40958a8900ae 0x6ac279862701f2 0x22fc39180c5066e) (w 0xe3621a80071072 0x25b21b3c06306cd 0x2e341fb800900da 0x13743cc83750ada)) (q (w 0x1a0c09e46278992 0xd9c480468381a6 0x26c102436780c6 0xd1c4db86468137) (w 0x24be29f85a30aa6 0x24041b388f7117e 0x122c3cc496d80c6 0x26244ae83e11397))))))) (q (q (q (q (q (q (w 0x304c17c88790d72 0x26e462b42f9902a 0x3443ef853f0b46 0x244c4b6838b03f6) (w 0x300431e844f05f2 0x215c00388391202 0x23dc14e88710546 0xd620fdc06306ce)) (q (w 0x155401982f987ba 0xf7629f85a30aa6 0x23dc0fd803b0716 0x18c480844f06ce) (w 0x25642f885e083f7 0x22fc2d58b690b8a 0x13243cc8901102a 0x9a438187df09ba))) (q (q (w 0xd9e03184350356 0x19241b3838b0719 0x17cc600863d0c8e 0x1844489817f0bf2) (w 0xa74438890103f6 0x1c41c82a310ae 0x278c3ef438d80c6 0x23ac01d872301a2)) (q (w 0x1c41c8435071a 0xa8c42b81fb0be6 0x28340fd438d80c6 0x7ee031838d11ee) (w 0x71e07e81c71465 0x34c19f87350d05 0xea41d683ea871b 0xeb60698a891426)))) (q (q (q (w 0xd9c2fc86030c4d 0x26dc22786470c92 0x6ac38187df1372 0x2554155892f11ee) (w 0x10d414e887104d2 0xec0318901117e 0xf7447b436780c6 0x113c1c589550afe)) (q (w 0x24040fd836700c6 0x1b445641fb80c6 0xd3c0dd855686cf 0xfae151885687bb) (w 0x178a0fdc06303f6 0x2e041a382010832 0x17ec2aa85530c62 0x8062d18abd16da))) (q (q (w 0x7ee031890703f5 0x1c7c59780cb0e35 0x31bc13481c90dfe 0xa8c14e885710e2) (w 0x241c0038839086a 0x22fc40a820111ee 0x33ec51f8b808be3 0x189e40a80f91596)) (q (w 0x19ac3b38c8b0681 0x14ec36d86df1252 0x189a38dc2690356 0xec38187df1372) (w 0x72438d829302fe 0x215c43881ab04d2 0x20e421a82a3053a 0x80447b8907000e))))) (q (q (q (q (w 0x17c448988bf102a 0x15ec10088f68be3 0x7ec2f88955102a 0x178a2f8c063117e) (w 0x168c4d08b7f07ae 0x13dc09686c68c4f 0x15641d786db1246 0xccc5468a170fbe)) (q (w 0x3140688a890662 0x252422a82e512b2 0x12742fd861f063a 0x2db44d08abd1702) (w 0x1d5c43788f70b46 0x12f40bf871f0e4a 0xa7443881c904d2 0x20544838365086a))) (q (q (w 0x1845ac412d8afa 0x2af419788f70f86 0xc0418e823b0c5e 0xd9414e887102fe) (w 0x30044aa812d1226 0xfac03185f103f6 0x2b3c3c7412d80c6 0x26cc4bc892908ae)) (q (w 0xfae1ba857083f7 0x22c3cc841b00d1 0x53c0aa81350262 0x1cbc5ae872480d3) (w 0x10b45b7441b88ae 0x17c64ac8ce8897b 0x6400780150e79 0x1c0e2bf87228d8f)))) (q (q (q (w 0x2e0239ec5091805 0xdd44b1478f96da 0x4b4031888a90f3 0x4b61a385ae80c7) (w 0x28422d7c4190f39 0xdd45b1479d8b1a 0x205431886430f32 0x193426485d68c87)) (q (w 0x18cc26486488baf 0x171c2e282050f32 0x190a491c9b9102a 0x2642e046438be6) (w 0x99403e83a106ba 0x178443c8375044e 0x19242648b690f32 0x113c2d589230c86))) (q (q (w 0x26e42eb89b90626 0xec0318bad0fbe 0x244a132c97310ae 0x9944b9835d8a92) (w 0x1706183820484cb 0x262462f85cf0b56 0x70c15a86c88b9f 0x1b8c3d9867f05a2)) (q (w 0xeb4508873b1446 0x6ac34186750416 0x9a427981c705da 0xad667e80fb086a) (w 0x9961328973117d 0x1e621d6c255151d 0x53c0aa81350122 0x24b44a7879c8baf)))))) (q (q (q (q (q (w 0x348c14186790d9e 0x1ff407d8269086a 0xd9a321c4f305da 0x17145f7436780ee) (w 0x12741c684888d07 0x17cc32386490b2e 0x21d40d5857b0c3a 0x2e9c21a88fb120a)) (q (w 0xe3668a82650542 0x32c44908cbb08ad 0x1d7435f892d138e 0x10d4279875f0eae) (w 0x248e38d8c6c8f3b 0x21b2497c2ed0af6 0x82c45182690af6 0x21b2451c1ab08ae))) (q (q (w 0xad600188fd056a 0x14ec244879d0a95 0x228c06982b50af6 0x30ca15ac4350356) (w 0x2784393835f0832 0x23c43ed886b0992 0x165c2d4849d056a 0x2eb422786470c92)) (q (w 0x17cc30e42b580c6 0x24bc43142b5856a 0x21a2497c8bb117a 0x15ec24487cf197a) (w 0x228c06880d30e82 0x191c3248597093a 0x228c16982449147 0xad430e85f30c92)))) (q (q (q (w 0x18c21a82a1125e 0x27b215ac38d04ca 0x106411f48a38512 0x191c3248c330992) (w 0x187458f87cd0be6 0x3ec1af85b7079e 0x33f44f08b5301fa 0x210c429844f09e6)) (q (w 0x18c176853b0af6 0x213c451883f0392 0x4a455143cf908e 0x270c1fd833117be) (w 0x165c619849d1a42 0x10b42f986470c92 0x14ec1e7884d0c3a 0x211c42788510af6))) (q (q (w 0x10d4227838d056a 0x15ec665412984ca 0x127c5988a10856b 0x1d5c3ce892d0956) (w 0xe3606580d3086a 0xc142e489cb0cc1 0x19242d585a90466 0x185431788151312)) (q (w 0xc1667d8b128467 0x18c16987df1372 0x4a4489812910ae 0x1d6c58582b4879f) (w 0xa0c10586d3093e 0xb441638c3d04d6 0x6ac4e2833d067e 0x2c6c48c857b0a76))))) (q (q (q (q (w 0x11c435b87330ec6 0x15ec31e843503f6 0x7ee27980630a76 0x10458d89751421) (w 0xc0c4ca44719976 0x2640548089028e 0x259c0b887c300fa 0x13245b4879908e2)) (q (w 0x165c08581750c9a 0x34c1c682e3056a 0x2eb43ef89b903f6 0x241c031843509e6) (w 0x6ac45f88151156 0xec144853b0af6 0x23dc1328901079e 0x95a0fdc12910ae))) (q (q (w 0x82c19e86cf093e 0x10d469189c10506 0xb44523438d84d2 0x5a401d838d01a6) (w 0x9a40e4871b0e3e 0x6ac2bd81fb10e2 0x22ac42b88f71202 0x10d41328129120e)) (q (w 0x8442f1412980c6 0x5a4173819283f7 0x6a43718c6d1762 0x115c105872f034a) (w 0x64e0e48269086a 0x4a4105ca0d0c39 0x310c0fd855484cb 0x191c26485fb16d2)))) (q (q (q (w 0x2eb43ef85a30c9a 0x215c031885f1226 0x310c108855483f7 0xe342fd8abc871b) (w 0x22fc2d188eb097a 0x4a413288bf03f6 0x18c4264864a8253 0x9960e08d3683f7)) (q (w 0x1ee21e7c60f0c39 0xd7c161897d02e2 0x10641f78c33018a 0x127426487b707d2) (w 0x113c32389b90c92 0x20d441888251052 0x3e421a82d30f96 0x20f4538806319fa))) (q (q (w 0x208430e8ba70be6 0xf3e40f846b079e 0x26745dc87690f05 0x82c1e744718302) (w 0x20e44148471105e 0x271c40441298252 0x9fc1b2875d0e16 0x241448687d510de)) (q (w 0x30041c5843511f6 0x11c60d5872c879f 0x173c24e819311e1 0x23ec435862f0c92) (w 0x10d438188f31016 0x11c20c9c0630006 0x30541e744718afe 0x1cb621a857f08e2)))))))))) (q (q (q (q (w 0x197c3b4c3071999 0x21ac47886090afa 0x16ac396880b11f6 0x197e0c984350b2e) (w 0x262447d857f079d 0x64e0c989730cbe 0x187c48b8b4505d1 0x24b44a7858b0e22)) (q (w 0x12743ab875d0c92 0x13cc21a84710a9e 0xcdc0d5857f00c6 0xf3e4a7898c85d3) (w 0x2f3c51c886d0e4a 0x1934323849d0c3e 0xb444b982e90b2e 0x10d42bf872304fa))) (q (q (w 0x278213ec06309e6 0x25cc47842e986ca 0x64c13e886b05d2 0x25cc428419380c6) (w 0x16dc0e0857084fb 0x294c32c835f13de 0x1b8c496894f1422 0xbb4279872f0e4a)) (q (w 0x2a6c6828cea88e3 0x18940e483ed095e 0x214c001843510a2 0x25cc427857f107e) (w 0x64e09482a10326 0x19243a0849d0db1 0x3444b9861d0be6 0x64c21a857f0e46)))) (q (q (w 0x18243d345718252 0x11bc1228ad48b17 0x31b43708a2305a6 0x6044b988f106ca) (w 0x23942c588fb05da 0x10d4150857110d6 0x64e0c9812900c6 0x3ec25c89291941)) (q (w 0x33ac452876301fa 0x69c0d68a9b14f2 0x18941f6853b0392 0xa8441f897310a2) (w 0x210c4278a410afe 0x18f421a819310a6 0xc9c1290716 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1491011),(2,1013431975841890449),(3,9150346227178059522133),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,981897982155915292),(20,130868728892618215167950853),(21,990909025943101573),(24,8449626715836416032917),(26,59243416400319521383055493),(29,139104864698440),(35,1035925232752582793),(49,139094060081216),(51,6383334645811997974663),(52,614084757822011260091698938001),(57,9150580475938649784477),(63,1117003217700716560),(77,837764099563708551),(79,67102983767830900373586054),(87,7563957791726800871560),(90,38388006895679902000422967),(91,9408979025753193816166),(95,5152356035464600899818151333830811),(106,19949194611137382822494212),(123,524944913231458390017005650052),(127,243207025469734916),(142,968389382095954055),(148,9334863241594775707720),(150,1139536614974398665),(156,67103426624814250410000526),(158,11363649242107861958661),(159,99135754568056224505733137),(180,1396163716931960851),(193,12953567377),(199,123705862881296),(201,626472923923199467674380443689),(202,1130524467044843668),(203,905316444572663956),(204,123709823770784),(207,257522057164172478927826354196),(215,42374274429339630872060288334847090708),(216,9335169517714510716981),(217,6247705145133200958469876819853316),(222,810742502202318980),(223,1026915284316102788),(226,2150190453584585897409895756611588),(227,28412966863738020437499911),(233,139104865788030),(237,9076838540037124972679),(238,819750800968704134),(239,1035923583082487942),(242,31149669887231648398653689182141701081080587763718),(248,100067437764742),(249,124825428261900238379884582),(250,1000349247404781046005395529778),(251,77078356169952519932625053),(253,139104060399773),(255,1108003719927685270),(256,1139536613296578722),(258,102266259734690),(259,136902083084342),(261,16980582629),(262,901327947572963502295234478148),(265,1139531663883485346),(281,140204713115831),(283,1148539962515521686),(287,981897982156111924),(293,32038895664264827462058000),(294,52896740328292604724740232),(295,9335169494616445280343),(296,869296994543485073),(299,37726193094674034116331834788630563544042649567236),(300,783720904035377307),(301,1720444883154198590),(306,127001042673703),(314,7748456756011550802067),(316,257517220870620737397615394824),(318,136901278089268),(319,8458391233818496763374942565244981),(325,257519336601526065335468851208),(326,140203236565190),(331,990879889489010821),(339,2695489),(345,66497635414309697062314038),(346,13134568225872583925796),(348,13023869716791220797448),(350,981889732597473426),(352,1639378441399271468),(353,110510986133649),(354,11437553318590417379350),(369,7221164247995671044509066433208341),(372,314467903397401870129397424169),(378,4649056923323908603948),(380,1139527267380666500),(383,1720444882952806462),(385,105015642783906),(386,1148557009845059767),(389,272378244514577812723161440294),(395,38388006895679902000398401),(399,124804368744580),(403,215426352508430627962171342855),(404,887298196832829572),(405,896305396087570564),(406,950348591616016516),(407,17114341521),(416,59488956659663841706005026728650768388),(417,16710631478),(428,954875284611965060),(429,1026932878649893001),(430,1139547060670374014),(435,136352931922057),(439,12027736546106405347334),(440,12027736550504854511622),(445,1040442027995627655),(450,963883583378350214),(451,1035941177416278150),(452,1035945575865442438),(454,8707894651362471190696),(469,1416234810301584857626251977925713067604508692),(470,936844940499099784),(471,15053020595190753755202),(473,923326993851793540),(474,1135030266232471708),(475,1148544912331382946),(476,932334193106534532),(478,1148556458747240655),(479,986377388634980484),(480,119860593524899),(482,15385052987366054699085),(483,1585320401457225760),(486,1639370194458026028),(487,15237582629113283747895),(489,126034501605920164077404172),(494,1031448572972146821),(501,1071983718800367782),(503,95042366040471625126349946863617632911843812228530196),(514,628945781798023266483953729686),(522,968378385771675814),(523,9298172442926567202940),(525,18278994567684829549106728632414552084),(529,16980418653),(532,1013429776952729733),(541,12618144960200965808201),(543,247610980104290664207699984388),(550,981902380739747986),(557,13171389646529085603860),(568,844344926944621984036382318647),(571,140204713099439),(573,122060220711062),(576,140202162593927),(579,1711436585126035507),(580,267426484357436292723412115460),(588,117112082899092),(594,119688268305299409180672066),(606,1139536614907257008),(625,16980418724),(626,76170591758968490734878868),(628,12986944728737324990481),(631,122408425186410819356295234),(670,12581143384562709635110),(673,9408979024653011640521),(676,1148557009845280969),(693,108202919607636518030991401),(698,13208364209366676987945),(710,8276168942867201469388755357417534),(711,21104030009139818081447655068085469228),(712,314474552969101674194794111049),(713,462799306899207946952516221462738133770261),(714,139102516814029),(718,1639378441399468076),(719,1639370194458083372),(720,1648386740299874350),(723,125909249466541),(727,127007486189744),(730,1135037413527748780),(735,1648378493358686254),(736,1148522920018280610),(743,140204712976546),(746,1144045712428351662),(747,74961518311336082767323284),(760,869296994207940768),(785,886396201694690895436865437737),(787,9335083948771231793308),(789,42374274431799492757339656540310282293),(790,1139541010336301218),(795,1148555905367113890),(797,2040023),(801,95042366040471625126349941910044050102375524524523526),(814,140204511650014),(817,140203706269886),(818,125355601207437),(820,1751936540138848260),(821,3481897),(822,1769950938648330244),(823,1787965337157812228),(824,15237433991081509568534),(825,124824616366432827151122451),(826,1823994134176776196),(827,3318039),(828,1842008532686258180),(829,7748447747163028619411),(830,1878051627853185044),(831,11437553318590417379366),(832,31133308234815862091358230),(833,1108012517094449353),(834,15938450802129557405769),(835,3547445),(836,38386973855493776128655380),(837,139103590695075),(838,3547409),(839,1751958533056086060),(840,1769972931565568044),(841,123709823721629),(843,995412079304810661),(844,3173137230899041058820),(845,6287759922768338584462920419164164),(846,16980476083),(847,3350807),(848,38091501592240599280801997148212364096349361307654),(849,9335169517710417829909),(850,3350811),(852,3318049),(853,7674777876553801015432),(854,136349979156614),(855,3350821),(856,14905446628856175190060),(860,1148557009710866622),(861,106390158035979087915786269),(863,3547433),(864,136902083084340),(865,14942340130748496445506),(866,1783483730447679532),(867,981897982156275784),(868,1819512527466643500),(869,1842030525603495980),(872,15384967400829044949012),(875,3791270980257251462960290220463081835398078470),(878,3137847),(881,3547447),(882,16710631476),(883,1472738107891236910),(884,564567156693471051243937071261),(885,756685010740740136),(890,3547457),(891,3187015),(892,886458763938104537795170590758),(893,12987079838376689066064),(894,9408695262138332397718),(895,2576123542325499983154278962634772),(896,3219821),(897,30528513261097222461005844),(898,14905446623357811671084),(902,3449161),(903,3481929),(904,3514697),(906,1026900988382969956),(907,274854729019115366590001463342),(908,14610298737421724516418),(909,770030140307300700825265283113),(910,1945622115810689074),(911,3800421137435417001991),(912,140204712976577),(915,1026940575633997924),(916,3449173),(920,257522057164280582913217036324),(922,257522056684620191652565516308),(924,2109625640725028670359478737354774),(926,1013423728363831446),(927,954843394345042004),(929,139103590449316),(930,864771401797632064),(934,3514721),(935,1134987379439861884),(937,1143994578694602878),(938,981902380337037398),(940,126034501659974905484714052),(941,3481957),(944,2941225),(946,3449191),(947,3481959),(948,140200551743650),(955,819735405523927094),(960,1035947774888738918),(963,120960574963845),(964,567607605098280528745254893184366885879814),(965,810728206269186100),(966,139102919499976),(967,1139536612759576738),(968,107598382910851808959569961),(969,1139534415078768788),(970,127008694149255),(971,1031441426616492168),(972,136354073264332),(973,125909182521477),(976,3416445),(977,115759333124481663594061846),(981,3137877),(982,130857253478605),(987,981897982156013608),(991,1400689310483333182),(995,127008023060627),(996,13245226163519336554518),(1001,1144044063160664238),(1004,10805313564),(1010,954875284611965093),(1012,139103322087584),(1013,98966516506689),(1014,15101313169),(1016,1878069770868924493),(1017,123709958095055),(1018,11806353092076256960529),(1019,38387453493361538668937248),(1020,8117526758669507674244),(1021,1148557008100319394),(1022,38386863152510234679238678),(1023,314470019239010186554421731369),(1024,139104060350621),(1025,31133566403654604560826376),(1027,8412670171246765449352),(1030,123314344747336099095494722),(1032,7047444454062500708488),(1033,107598235332395619655786537),(1035,139103590686877),(1037,51344007465684647342795976970734829586),(1043,255046176679795867854066466838),(1051,130857723043985),(1058,262468981064678267941168398340),(1066,309517049676330112222436532270),(1071,17114833125),(1072,257520848017014461657402974216),(1079,881444743842984925567394422825),(1083,1108007568822427783),(1084,127007486189734),(1091,16710983744),(1092,262470492295739760873408970758),(1096,140201625723056),(1097,139102516584605),(1099,9408654724793481052317),(1100,115457101809195093984813111),(1101,16980344955),(1104,15385147574503101579341),(1106,215421516141055859897210675204),(1107,123709756276891),(1108,1040445877025054856),(1110,136349240836228),(1112,139102919516317),(1113,905311496099233927),(1114,968371786755506323),(1127,981901280825409620),(1134,257520848090887012944982867976),(1146,255046176864326375480163336233),(1151,886458763716739087169086742566),(1156,1072180899449401205105204060198),(1159,14899929286),(1163,12618036868861838114889),(1164,12618036870511105556559),(1165,1139547059999383580),(1166,1950092727203282982),(1167,1720444885033271358),(1168,1540282755446382614),(1169,257522661737839316826474324009),(1170,114860497212369227316109380),(1171,68009752131199995640807559),(1172,3416421),(1173,1148536116574019785),(1174,3383639),(1176,3383607),(1177,37783433354953239219109968),(1178,38388006945224996063715360),(1179,7221300466436869591622176962060308),(1180,118209647976595),(1181,13023973324872827199510),(1182,309521886043794948981476966473),(1183,1013432525396541492),(1184,2576123542324171682469133957726216),(1185,138003474981012),(1186,1139540462862508180),(1187,140204713017564),(1189,1148539965200285846),(1190,17114521810),(1191,3383679),(1192,815239504021577868),(1193,1031448024156020871),(1194,524328),(1195,1067469668241670228),(1196,106115691282594),(1197,267426484283635822124312633364),(1198,17114833116),(1199,120960574963893),(1200,2109625644956638041457145573326868),(1202,16710631464),(1203,29319919527919614859411478),(1204,3137889),(1205,120960709206197),(1207,12148080680),(1208,1482792),(1209,2040039),(1211,107598235323379625314820132),(1212,3416405),(1213,29319919527918515348176916),(1214,29319919527919614859722784),(1215,29319845686888028522807328),(1216,1040449725517078678),(1217,115465033918161135642271766),(1218,1139527817807634633),(1219,426024),(1220,17114833132),(1221,999917328266346631),(1222,14093884496543291547703),(1223,38387453479834795660148768),(1224,1013431975707672733),(1225,19647332212727234408218646),(1226,855770251199168654),(1227,81919253839900),(1228,959379434061930644),(1229,999885439275024526),(1230,123709823721632),(1231,136349441753140),(1232,16980418780),(1233,262470492037476332793191841836),(1234,7933005284632488460420),(1235,135254628819094),(1236,3449175),(1237,38388006895683750760792096),(1238,86321596006535),(1239,139102516822173),(1240,112713432350856),(1241,3416373),(1242,1384502),(1244,16980222109),(1245,959377232085827729),(1246,102762568938409255967694868),(1247,25692699239112873404039188),(1249,267426484283635825972804730948),(1250,257522057164249056065618214932),(1251,3514709),(1252,1108003719122149526),(1254,16980344941),(1255,120960574455955),(1256,1013396237888684168),(1257,123709488152726),(1258,3383655),(1259,4685909893919564873760),(1260,139104194699472),(1261,1139534415682732237),(1262,999917325514866823),(1263,17114603728),(1264,314467903397401868480129982505),(1266,139102651064477),(1267,115465033918152339079282710),(1268,905311496099233937),(1269,136903425425460),(1270,16710549556),(1271,11437553318590417354790),(1272,257511175503540295367743766536),(1273,9371954918370892693659),(1274,628941247698974383220416757902),(1275,1031448573777617060),(1276,112713432334472),(1277,314474552120465865215484370999),(1278,1724930340168548422),(1279,2892105),(1280,257520848017045989606123896840),(1281,257520848090832965900962103304),(1282,1148557009711120606),(1283,38387896201690914952200230),(1284,130855843782823),(1285,1396163717401862163),(1287,3449129),(1288,12618144956902162448454),(1289,252563344724350999821138575364),(1290,12987079838376621506589),(1291,1396149973036736550),(1292,314470321470415540720478142508),(1293,38387896215219308503482400),(1294,628940642424331266672850813070),(1295,2695479),(1297,3514711),(1299,89464348029142593159110694),(1300,107598124629397786098835497),(1301,1540282755446382662),(1302,15973613741),(1303,38386973855493775927328800),(1304,1117001570380013670),(1305,28412966863738020437475350),(1306,257515709381291302889053274120),(1307,1108007568822427798),(1308,12544240884268099321929),(1309,1035941177416278159),(1310,567044848352607465658708041748),(1311,9408839379524223475862),(1313,1396146124611698710),(1314,14905446628855839596585),(1316,37783433354950489835978772),(1317,1148538865957093533),(1318,139103590695076),(1320,1531332180906229780),(1321,1720444882952634419),(1322,12544222866021097775172),(1323,26297162157928486757777430),(1324,56829324605287432133439569433671221335),(1325,1148553160883396798),(1326,981897982156128310),(1327,12618144956902162473030),(1328,1031448573777313925),(1329,1540278906014556182),(1330,89464237222577360865640456),(1331,990879889489035411),(1332,62870636653085369849487502),(1333,29319919505397767626555414),(1334,7674624745369370738828),(1335,1031445275242299525),(1337,7748434238013413949587),(1338,117110270566547),(1339,8781474434586324025489),(1340,13208332683068834390054),(1341,9076870067985174544455),(1342,990912325283455124),(1343,1396198901304148006),(1344,2576128490155799620174094440783916),(1346,118211795779732),(1347,1108012517093875847),(1348,15089819494550180372486),(1350,38387232159450403762200638),(1352,1616862093402554430),(1353,8117346603139205333137),(1354,2810153),(1355,3468402264857574031380),(1356,257522661627167870579594543126),(1358,8117346605888185802900),(1360,4990042279903893563866238705385620),(1361,123708548612232),(1362,2576140873485644109582157413302325),(1363,12617996332615759978518),(1364,16980590701),(1365,123705796321361),(1366,123709957988512),(1367,123709488234656),(1368,123709488226464),(1369,1013430327111319709),(1370,1531274456680013892),(1371,15237906878391454023718),(1372,1126004372998078621),(1373,990894733097410708),(1374,16980590821),(1375,117112082825397),(1376,118211795779765),(1377,262463237744553761983627837444),(1378,1040457422434017446),(1379,99135754491495030840434705),(1380,2109625640725028683870277619466262),(1381,140200685994144),(1382,8117310574342186369157),(1384,1148544911525945506),(1385,125909249663177),(1387,1108016365720871110),(1388,959382179284066437),(1389,1720444885033402430),(1390,9408947485158948487325),(1391,1130533264211607716),(1392,9408947485157673500834),(1393,314466089824205014045408100372),(1394,9408956492909435797708),(1395,16980345019),(1396,108202698242201285109932073),(1397,990909030104211613),(1398,1139527817807437981),(1399,8449626707038980866180),(1400,1148557009845133518),(1401,136354408882380),(1402,135801834078356),(1403,1396183508611162150),(1404,11437229051169969717255),(1405,8191151602079091572878),(1406,130855843766437),(1407,118211393142934),(1408,136353871487108),(1409,14094708658021262041135),(1411,1720444882952527919),(1412,140200685994141),(1413,37480722203628425615786028),(1414,37480722203630075017445425),(1415,127005875363985),(1418,1396214294936739878),(1419,11437229051170506792998),(1420,14093884489946423287870),(1421,13208337187768711176199),(1422,1108012517094113391),(1424,140203236393136),(1425,1139531664151838868),(1426,210015244607582),(1427,140203236507838),(1428,13208337187768912502791),(1430,108312969494662),(1431,10920940888539839766533),(1433,1148555359436914878),(1434,1720480069539807326),(1435,1148557009711014095),(1436,17114833069),(1437,932341890627543180),(1438,127008023109777),(1439,65894390187793823386845316),(1440,269902968788186869195566759980),(1441,33551602663459632861003820),(1442,99135754568063921825587268),(1443,314473645795076575260729335840),(1444,9408947493957323702462),(1445,1531274456948449348),(1446,1589840494832894014),(1447,1139547059999326365),(1448,9335115471767049961634),(1450,12987070831177568362525),(1451,1117010918779699332),(1452,31133566412661804285370376),(1453,1022632168259496368033604354070),(1455,4686022490505305563183),(1456,1720506457818873950),(1458,1117024114731335884),(1459,1040449725382860936),(1460,136354073288905),(1461,8412674679794329354372),(1462,16980418747),(1464,8412697195593711812805),(1465,68916815457832183499653268),(1466,2941239),(1467,4685896367176019271718),(1468,125908377215123),(1469,77078245480477032680317118),(1470,12987070831177568526368),(1471,9335115473968623616156),(1472,106115355779234),(1473,936861435924906117),(1474,986376289861664908),(1475,1040453574143320214),(1476,1108003719927685321),(1477,8412670171246765342852),(1478,74357461319984127709347974),(1479,373896278838049340145084588064),(1480,114362699792517),(1481,13023869716791220813832),(1482,12544240880419607224340),(1483,38386973832974677137661972),(1484,29319919527918515347783700),(1485,8523395679379461947524),(1486,38387896273767753061204000),(1487,1720444885033402462),(1488,8117490718327281189009),(1489,140204712829133),(1490,9408965512753543741602),(1491,2089209),(1492,13245334237813953413158),(1493,1067478469435760772),(1494,38386973832974677137858589),(1495,11363649242107862130708),(1496,11437445232199360462895),(1497,11437445226701466550279),(1498,140202431144134),(1499,8412683654553561759844),(1500,123708951306400),(1501,1139534415078654100),(1502,6896645738466578810302791351443538),(1503,1396149973305188390),(1504,125907840303268),(1505,13135149190774271000644),(1506,1108007568553951415),(1507,16980345005),(1508,7785431311700773118084),(1509,62870636653085369849487496),(1510,1139548160047939757),(1512,129757876101284),(1513,129757876101316),(1514,123709823779009),(1515,15200585535083281694728),(1516,139104060448981),(1518,4612122917624860639254),(1519,123709957939360),(1520,8744747577974843482260),(1521,103670074941846170930438166),(1522,15101313244),(1523,17114579119),(1525,990909029500035205),(1526,1013431976714305681),(1528,1148544913740783817),(1530,17114521813),(1531,8302025743298712887456),(1532,1013431976714690720),(1533,140202833731774),(1534,140204712960220),(1535,15680200877151237996552),(1536,67),(1538,1040449725517054102),(1539,1139534415078768836),(1540,1013427027905642644),(1541,1950087779065298964),(1542,1031441426750709908),(1543,17114456254),(1544,1139548160517644445),(1547,98967322140813),(1548,122060220784775),(1549,462804624196584106184806590227570263031828),(1550,9335007374382420172932),(1551,9076838537839242788999),(1552,123709823754400),(1554,1013431976714674336),(1555,127008962543780),(1556,11437553318590417354774),(1557,118209647952019),(1558,1126004372998078611),(1559,549710364806472495737670254724),(1560,123709957996737),(1562,32247658256036790826518163918907031478987837997062),(1563,9408654726442077364369),(1564,19949194611138482535448580),(1567,119687567288493311217205314),(1570,38388006954232195318456352),(1571,120960574890117),(1572,17614319630945720442027993338986151940),(1573,67103426701361150826791047),(1575,12027736547755672788998),(1576,124807321968794),(1577,4990062091780815668180820811907206),(1578,1108003719927611575),(1580,1139534415213011125),(1581,139103724937380),(1582,1950088878576943126),(1584,1108016365720846471),(1585,257522661221316971963724513287),(1586,15237506058024618049574),(1587,14093884496543895789647),(1588,12544348973408069525524),(1589,12986944727637813633041),(1590,11437445230550093045801),(1591,89767428043307229095829545),(1593,38387195256937462955900969),(1594,628940642682630724100044357767),(1595,12544348975607361216585),(1597,124833028428544996094173222),(1598,32947139744644019507281964),(1600,1842030526073315374),(1601,124826276812127629019258942),(1602,138555108630581),(1603,2150098845719447346883892655210500),(1604,89464348029149190027550728),(1605,107598235323386772274356229),(1606,14020088513050138288205),(1607,17613609726801645310645872814238875652),(1608,12986944723789992796192),(1609,262474118076930293647676858374),(1610,8781690634857772146854),(1611,86321596080263),(1612,13208422760010325221414),(1613,1022569908321486752808014635049),(1614,720662262378037341),(1615,119989097627488584571437060),(1617,999908529421893767),(1618,119989023840511190087385094),(1619,15385039471619370270793),(1621,11601795565991746268765098377302270588044626427924),(1622,1148541614802862225),(1623,8302030241949530955840),(1624,846840451219166216171825692679),(1625,14093884496544365289527),(1626,7010605009111415439502),(1627,10920940892388331790341),(1628,7305658333200229924999),(1630,139103322054813),(1631,140203236565158),(1632,99135754523020228232028167),(1633,138004548853956),(1634,1135026966690889852),(1636,1648378493358686271),(1639,1819512527936462894),(1640,12617964804669790674951),(1641,140203706269871),(1642,66497340275413366634348689),(1643,123705863176220),(1644,7010550964266418225297),(1646,140204712927389),(1647,126034354081518715711144013),(1649,9372022476213258363054),(1650,136349911359541),(1652,869299194170720416),(1654,56497321884573708524594300006607528018),(1655,16644235396),(1656,1108012517094318255),(1657,1117016417478754461),(1658,936859232539041861),(1659,1117016417613070540),(1660,614085362912249989045933015189),(1661,140204377366732),(1662,38386973832974677137874966),(1663,16980590685),(1665,255044968012293734397450125334),(1667,1026903737162039396),(1668,2150175607069896720337864199553028),(1669,102266125434927),(1670,1416241617112281756156566641793189840205094933),(1671,14093884496541143916583),(1672,1117023562760503398),(1674,136901278285876),(1677,1148522920219582626),(1678,125907840344228),(1679,140204511649887),(1680,9335065932723052249140),(1681,30528513261087326856183813),(1682,135805055565988),(1684,1117016417277452492),(1685,9150598492536651882644),(1686,1117016417277452494),(1687,136354543141024),(1689,936859236566106183),(1690,8117553768722064375948),(1693,1139547060267884750),(1694,1117024113858846924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64a122c30302cd 0x18c43db41938416 0x1b5c24e83e90c92 0x33f423880fd1472) (w 0x20d44dc85cf107a 0x1f2c19b88250fce 0x2084031843505a6 0x284441e43ed8542)) (q (w 0xd9413f862b0e66 0x20ca25cc4350af2 0x2aaa1f6c4b907da 0x1ccc1c8846f0302) (w 0x15e41b2827f0e16 0xfb441789731066 0x9fe40f8435066e 0x64c13f820b1061))) (q (q (w 0x330436b41938252 0x10d438889c7168a 0x325213fc3370afe 0x70c1c8887106be) (w 0xb04513840f0382 0x19d43be86c5148a 0x17146588a890cde 0x1cac3cc892d0e1e)) (q (w 0x193451c84c90e4a 0x34c31e89b905c6 0x1c0c06887df0196 0x240429c86bd086a) (w 0x15fc2a7859710de 0x1d7451482c705a2 0x241c455827f066e 0x16fa13fc0630356)))) (q (q (q (w 0x62c35142e386c2 0x3443ef827f11d6 0x189a13fc4350e06 0x15541c68033183a) (w 0xe362d1853f0aa6 0x177c14c8255008d 0x4ac21085b705ca 0x1f0c3cc86530cae)) (q (w 0x5c44dc87b30216 0x1f7c4388a2302d6 0xba450880c512fa 0x244c34484f3175a) (w 0x17fc30f8631093a 0x2af44d089890be6 0x23dc2d18063086a 0x24041b288eb04fe))) (q (q (w 0xe2c13f88f7071a 0x64c42b8839089e 0x6c44d040478252 0x11c13f88f700c6) (w 0x4a40c988571072 0x4a62bd86fe808f 0x333a0c9c5090a59 0x86c4d1427f8cea)) (q (w 0x1e2436d438d87d2 0x12e654a81e687db 0x9fa264c18b0a6d 0x16cc326453981f6) (w 0x1afc65b4571840a 0x14d4268893e8b17 0x294a2d9c1810a6e 0x125c2264625929e))))) (q (q (q (q (w 0x19445640c18182 0xc9e07e8326889b 0x32b224bc57b1025 0x6843454185830a) (w 0xc9619288448c4f 0x352315c5170ff5 0xc8421f40d59802 0x10fe2bf886e8643)) (q (w 0x284a32fcc011871 0x44625468b8646 0x10162e684048023 0xc2a351c0fd18c5) (w 0x15ec244430b8af6 0xd060d583408913 0x33e2191c3230b19 0x5dc159458d8776))) (q (q (w 0x1a60bb80688567 0x23d2033c17700cd 0xeec00846bd866e 0x1b5e06c8a668023) (w 0xc8a36cc57b0e35 0x3942c64323964a 0xace08582b28b1b 0x2e5237fc2a9008d)) (q (w 0x239229ec4350a7a 0x70c624470385d2 0x18a44f78c8b138a 0x27ba388c5e90bca) (w 0x256c2a785ed03c6 0x17c33c83af0792 0x15fc19b82790722 0x1d6c387872f0dc6)))) (q (q (q (w 0x14f20f1cb950e56 0xabc37f42798392 0x1934319862c8e37 0xea4321462d8c92) (w 0xc1f78cab0a8e 0x33f407e84f30512 0x1e244de828287df 0x1cec399868712f2)) (q (w 0x11c45288c268a8f 0x19ac1a04643886a 0x17fc14c472393aa 0x13fc67b472d8be6) (w 0x1d7614f80468e83 0x7841c583ef06b9 0x1c3ae887110ae 0x1c6c4758907008e))) (q (q (w 0x347c0d7435d80c6 0x22fc1d589130c5e 0x11c0f088ab06ba 0x21c447582d30fbe) (w 0x1c6c42b80630eba 0x1cbc37181f4835f 0x151c48c880d08ae 0x15e469186790cea)) (q (w 0x7d621a82690e3e 0x8121aeccff152d 0x8de51f82371672 0x17244488d1b0cc5) (w 0x1e0e5f3862c8757 0xd7427583ab169e 0x3ec317871b102a 0x22fc1f7891303ea)))))) (q (q (q (q (q (w 0x22ac0d789010af2 0x241c023800703c2 0x21c447582d30fbe 0x1c6c42b80630eba) (w 0x7042b08a30835f 0x284433f865906be 0x1a842a386db0f5e 0xbb413488ab086a)) (q (w 0x33f407d80fd09e6 0x12742fd864a83eb 0xd9434485a3149a 0xa0c0d186431202) (w 0x33f407d81f51036 0x241c00381e11156 0x1c6c47b806304d2 0x7de40a81f683eb))) (q (q (w 0x6bc47b81f51226 0x215c47582d30fbe 0x1d744388063008e 0x24c0a841af8e36) (w 0x34ac5f6813501c6 0x19343a087990b56 0xb4c0cc87df1372 0x18c0d781b10302)) (q (w 0x192a0a8c71b10ae 0x116424e83311986 0x2e5c3ef41af9732 0x21c414d81508363) (w 0x1d0429a41f58e36 0xfbe03683a486bb 0x11ba2a3c71b0075 0x1cbc39d845919ea)))) (q (q (q (w 0x19945914561886a 0x313a321c49d02aa 0xfc411185630dce 0x294c32c8523051e) (w 0x25e4371894f0e92 0x1a2422b872f0e4a 0x1f7c07281750c86 0x13cc67e8b9701fa)) (q (w 0x244c1768151086a 0x7d438d85410716 0x1c6c1c5803b00c6 0x2632332c151054a) (w 0x1b8c4a7875b0e22 0x11c452885528d13 0x2632350c4350a7e 0x1c94325894f0c3e))) (q (q (w 0x10d457181af093a 0x6be03184f305da 0xa3c22c87ab14a5 0x15841d086e30662) (w 0x6bc0b887c300fa 0x24040e489e106be 0x20e417684350d42 0x244c27981f5054a)) (q (w 0x168c0fd8b6900c6 0x1c6c0a8866511ee 0x1c6c48980630362 0xee38d838b0076) (w 0x1cbc39286890e55 0x6be19b8b950afe 0x6bc47b85a30d41 0xa9441c82e91202))))) (q (q (q (q (w 0x5444558907086a 0x3ec279803b117e 0x18c4898cfd01fa 0x6be0fa871b11d6) (w 0x2f442a981bb05f1 0x1c920d8c5a30a7e 0x1f0a17cc72f1212 0xe862048431158e)) (q (w 0x13043a0858d0f31 0xb0410983c3050e 0x1b142ef877b0436 0x69c2cb86750cde) (w 0x15344ad8c8b0346 0x18f413385ed04da 0x1d6c40a88ab120e 0x1cac387857f0742))) (q (q (w 0x84e0c08337172a 0x32242a783d10581 0x19b402f81ad0052 0xa62bf86bf0e02) (w 0x16fc1118213051d 0x28ac32d83610b6e 0x1c444a781af02a2 0xa43bf89070afe)) (q (w 0x282c392892d19a2 0x7d448982ed0dc6 0x2e54397872b0eb6 0xec45f8337086a) (w 0x18f438d88ab00c6 0x13045b282128053 0x11b4299829109a2 0x13e427b81e30302)))) (q (q (q (w 0x241c480802909d6 0x1b8c50581511156 0x244c03182ed0e5e 0x7d4392892d19a2) (w 0x1cac387857f0742 0x6bc19b8435172a 0x9e438d803b117e 0x1c6c01d88bf03ea)) (q (w 0x2222014c15112e2 0x3ec22c8457094e 0x1a8c546873905f2 0x24041b2857d0392) (w 0x205c0d888390fbe 0x113c01488f7054a 0xbb40a88907086a 0x22fc489806303ea))) (q (q (w 0xa638d81af0076 0x4ba01dcb750ad1 0x2af447b412f856e 0x1524480857b035f) (w 0x1c6c45f80290c5e 0x26e467d82368363 0x20540b5816f0fbe 0x7d621a8b9883c7)) (q (w 0x3e40f1862f19fe 0x2a5c38d80630052 0x151c014862f19fe 0x217c4b088f683c7) (w 0x240421a846d19fe 0xa431784eb0cba 0x1da433142138e36 0x10d467f841b0b6e))))))) (q (q (q (q (q (q (w 0x8cc4388b39102a 0x18bc275865d1202 0x724109871b0052 0x78c275865d1202) (w 0x8cc438862f0362 0x2ff20d8c71b0052 0x25e447b8457093a 0x1ccc39b876714f2)) (q (w 0x173c48081c9122e 0x8cc4388815086a 0x6ba0f1c71b0052 0x197448081c90a7a) (w 0x18bc0d881e309d6 0x1c6c014823310e2 0x1162014c15112e2 0x4d40b141519112))) (q (q (w 0x1a2c1d48322835f 0x15ec3a38a2f129e 0x1aec0b784af0cf2 0xc620d8c0cf1a1a) (w 0x11c448041418282 0x6b400f84551006 0x5d432f8643067e 0x20e406284350276)) (q (w 0x3f4014804704f6 0x18c27982ed0ffa 0x6c43ef41e391ee 0x241c21a838b03c6) (w 0x3f401480b31156 0x18c27982ed0ffa 0x20e4023829b10e2 0x17941e741b191ee)))) (q (q (q (w 0xcdc51c87310e4a 0x197c0ba81ad0c86 0x22fc2bf8d0d0fbe 0xa406284350362) (w 0x3f413d88ab120e 0x21c427982ed0ffa 0x20e448980470536 0x1bfc47b88eb00c6)) (q (w 0x284411d84b88363 0x21e41b785dd0382 0x1e6437b83e9080a 0x14fc2c0812d0eda) (w 0xe2c2d185410aba 0x33b403441e396d2 0x79c3e1823b00fa 0x1bd435f89790fea))) (q (q (w 0xd7c32c87b50f5e 0x24040e489e10abe 0xa4062843503c6 0xbb43fe80fd01f2) (w 0xc4c438817509e6 0x1a62d181fb00c6 0x1e6434185f31779 0x14fc238812d0aa6)) (q (w 0x18c01480c5086a 0x31ea096c5a303f6 0x7240f586b51262 0x7c034812d1202) (w 0x4ec0ba865f0046 0x1ff407e827b0052 0xa6c43884f305da 0x29140a0402380c6))))) (q (q (q (q (w 0x19d43a886f50592 0x552034c0cf0d76 0xd6426e812d87be 0xba4480853f0aa6) (w 0x113c2d18023117e 0x743ef8175018a 0x22ac05980690cbe 0xa407e827b120e)) (q (w 0x13cc43882ed0ffa 0x11c0d880630536 0x1bfc41c88eb1226 0x1a614d80468047) (w 0x205444b8cfb19a5 0x26e44ae8b4f0b92 0x1bfc01180471672 0x2e940d18af48167))) (q (q (w 0xcf412b87570a96 0x24042bd853b1386 0x1384242848b0cba 0x25744c4859707c2) (w 0x18bc0628435089e 0x33c40a88ab120e 0x1f7c25780290192 0x1a443880b31672)) (q (w 0x20e4011804711ee 0x1c409540478dfe 0x8c42f804680d3 0x8c37f88ea8047) (w 0x7242be8ac88047 0x2ce57d8a1c808f 0x134469d87411559 0x8c067c1811a5e)))) (q (q (q (w 0x1d9c47f40238dfe 0x50639d87370dc6 0xbb42dd87bf1761 0x104c61a85268363) (w 0x3f467e41e382e2 0x15243b789130cda 0x22ac0f089010b0a 0x32c45f8907000e)) (q (w 0x8c4da806301a6 0xeaa109c71b0052 0x18b44dc8b4f19f6 0x150c3314233902a) (w 0x8ce11985cb061e 0x244c27981b1199d 0x84c38f86750466 0x22fc48388ab086a))) (q (q (w 0x18c13480d30196 0x3443ef8023136a 0x215c475871b0052 0x7844b842138e36) (w 0x84e10982338046 0x1ec35981e30f85 0x3e407e812b0cea 0x7842798cfd05da)) (q (w 0x15e405b41e39156 0x244c31781f711ee 0x3144da817503c6 0x241c011800700c6) (w 0x34c065821311d6 0x1c6c01480d10fbe 0x1c1198856800f 0x1e38d80cf0e36)))))) (q (q (q (q (q (w 0x8e1cd83d506b1 0x302a014cae70409 0x95453b40638356 0x136c587862c816f) (w 0x26cc494893683c7 0x84e2228a7283ef 0xc72119c2fb0d71 0xb1c522423784a6)) (q (w 0x9e604c816684af 0xa9626084d1119d 0x59c15bc3f50159 0x135c3cc42fb8132) (w 0x26143cc436f898a 0x342a1cdc5fd0c62 0x5546678133011a 0x740788675029e))) (q (q (w 0x131426b801a8743 0x13543eb401b89b6 0xb5c36443ab899a 0xb7436443cf8592) (w 0x9944c142cd859a 0xb7618086b884cb 0x5921e8c0e114cd 0xfdc1fa823904b2)) (q (w 0x187c5b08a5884b3 0x253c59a85fb0bfe 0x7ba1f0c61f125a 0x6419443f7848e) (w 0xd5c1a883c1002a 0x6419684668837 0xf0400a800f16e2 0x6740eb862c8863)))) (q (q (q (w 0x284346875083af 0x11c614081ee8143 0xb145f186dd13cd 0x2562242c4f305da) (w 0x6360c6831b14d2 0x11c2253c4430835 0x1a5406b44718d7e 0x335206bcc010cd2)) (q (w 0x70c50b44b982ee 0x12cc4d1453d85e6 0x2a604a80a88a87 0x301a2a3c0fd15f1) (w 0x641e0832d0652 0x1e342138015001e 0x13344ce85370332 0x17c22afc1810a93))) (q (q (w 0x192432686330b56 0x31c06686748ac3 0x66446740c7859a 0xb3616987e90756) (w 0xeae169891b0c91 0x2bc2119c6150465 0xd0216ec61105ba 0x19ac3b38baf019a)) (q (w 0x9a436d86df1366 0x18bc67d865c819b 0x5e42b0458d9746 0x314a2e7c4db0b7f) (w 0x17ec1fa83f30022 0x16ac32385df0be6 0x5fc18e895905fa 0x59a17ec5c5053a))))) (q (q (q (q (w 0x25c17d815f13e6 0x8141838c0e85f7 0x33ec4ae8be706de 0xc1e40a8ba31672) (w 0x21742f8c2d30f9d 0x19360668c6c8c87 0x1afc3438b2f175d 0x6ac24482b50ebe)) (q (w 0x12260e482690af6 0x1d84532465b9552 0x17ac01d465f94f2 0x1cb201dca570526) (w 0x13f432e429381f2 0x198e0e48a7889fb 0x1532332c51917cd 0x303a19dc1ad0676))) (q (q (w 0x16a421846698602 0x15da336c78d128a 0x7662e881d90702 0x19245d585fd180d) (w 0x211a07ac0f517b2 0x64a2bbc8290912 0x64e266866d083a 0xcb207ac4cd01e9)) (q (w 0x109c46745d18782 0x303c33285c08cdb 0xa410d83ce8b83 0x127425186c3178e) (w 0x149c29283c70816 0x12cc294402982de 0x8f418c43c7881e 0xf3c344c2eb0ccb)))) (q (q (q (w 0xfde03083f68d17 0x153c1cc8b0d03dd 0x330433a81ad00be 0x2f2219ac6c3066a) (w 0x311c231812b088a 0x191406281948a9f 0x414194419583ee 0x311c2a784690212)) (q (w 0x19920fbc0e709b6 0x95410242ef85de 0x153e1a5846084ab 0x200a233c0ed08cd) (w 0x194a322c1ad00ba 0x39c23446659992 0x1a5607d8c9e8d1b 0x154a0fbc17503ed))) (q (q (w 0x3fa1eac3d907aa 0x39c23140ff887a 0x1a862218a4a887b 0x1b1433a86951765) (w 0x15a2173c2e70d62 0x154414345698f92 0x240424488568d67 0xab441146b991ee)) (q (w 0xab443d46bb9072 0x210237bc8bf0dcf 0xab444288830912 0x20e235dc6bb0d72) (w 0x87c06346b98d72 0x16c6368a27175e 0x1f7c37186bf0d0e 0x9a4400876b0cbe)))))))) (q (q (q (q (q (q (q (w 0x215c2bd86630392 0x87e47b88391202 0x210437fc5f30cb5 0x18744b288851106) (w 0x300437b821f055a 0x87e35d85870b2e 0x21c2063c0c7175d 0xd0c44586bb853a)) (q (w 0xb4c3e5421f843e 0x241424488fa8def 0x1c0e24487028e03 0x1c0438182d30fb9) (w 0xba442d46f78dee 0x1bdc428884d103e 0x22f42bb88ba8def 0x18742fb89af0dee))) (q (q (w 0x15de10f86b9174e 0xba4489862f0cb5 0x23dc41c890110ae 0x191a317c8eb117e) (w 0x165c317861d0be6 0xc122bbc21f0aee 0xb9414943059746 0x320c1d584750382)) (q (w 0x15ec3ab892d03e6 0x3fa149c24f06ca 0x1d8c48b84751652 0xd942bd81950e66) (w 0x65426d8ce4832b 0xcec15a83310b2e 0xc1448982930a9a 0x6ac29d8871049e)))) (q (q (q (w 0x93e41c89010af6 0x11d4594805f01fd 0x320c18a81ef122e 0x1d5c35f892d13aa) (w 0xd942bd81ab0ebe 0x93c42b40ff89e6 0x7be47588bf11ee 0x165c0ca84db0c85)) (q (w 0x153419d82b50662 0x14ec0d584f301fe 0x218c43588750afa 0x21a4436883f1042) (w 0x15dc0f782a1174e 0x1b3207fc21f0626 0x3fa0cac2490d1e 0xa6c43841ef8abe))) (q (q (w 0xc1c48989e1043f 0xd9447582a31116 0x7bc15481ef12de 0x7bc15489008493) (w 0xaa445f42498492 0x64a124c24903de 0x3d612481ef01ea 0x5b403082b90a4d)) (q (w 0x8ec13187c30826 0x15843ef836f05fa 0x244c279817f0b9e 0x6ac2bf881505ba) (w 0x22b20c9c83910ae 0xf441d0843103b2 0x39c0ba862d1372 0x17ec31887df09b6))))) (q (q (q (q (w 0x22ac1d582d30be6 0x3f407d8815120e 0xf841d541d9890a 0x2dc3e141ef8e8e) (w 0x171c0f785270826 0x1f7c26d81d70c5a 0x21c4279881505a6 0x2de45f885703b2)) (q (w 0x5c43ef81e30f85 0x76443880b702de 0x64c445858d1226 0x215c07a88bf102a) (w 0x226c4c640b791ee 0x13cc0148747129e 0x1a2c12d83348053 0x24a44a7870d01f6))) (q (q (w 0x1d2c49d86f50d7e 0xfa43a887490e8e 0xa424e836f0a4a 0x241c455863d05da) (w 0x1f7c0b7857f102a 0x244c10f84f31126 0x23dc151888b060e 0x23ac45f80b71072)) (q (w 0x2de58784b88053 0xa607a89730051 0xa4067897301e9 0x33e24784de8053) (w 0xcdc0cf85ef1389 0x2b5a07ac1ab0afe 0x175457e41938b8a 0x75e0fe83b1084a)))) (q (q (q (w 0x35a0ecc1c3191d 0x19bc38c84a50952 0x5c429340d79802 0x15b402981dc83c7) (w 0x17e455c41ef8ade 0xce44df421f8be6 0x13045f242498352 0xa4e11a8310849f)) (q (w 0x212a15ac0530531 0x177a15cc849000e 0x186c62a42dd87fa 0x1d5400388ce85fb) (w 0xfcc00a8386860b 0x20c08680f6860f 0x64400a8019001e 0x2ac426084d509a2))) (q (q (w 0x19b45ea40f78322 0x64429884fb0332 0x2f541568d2c8623 0x64429884fb0332) (w 0x30ba07bc0f7066b 0x10a400a83c1021a 0x1304268841f0a56 0xe860c88aae8677)) (q (w 0xcd4227833b01ed 0x1407b43358742 0x64426682a50a02 0x15241884005866a) (w 0x160c88335000a 0x93a07bc42717a9 0xaac002431189f6 0x142828bde800b)))))) (q (q (q (q (q (w 0x131c35040058322 0x1eec03e88468557 0xcee3198c2c866b 0x14e1468053197d) (w 0x14c445384cf0579 0xe8625083ae857b 0xeae195832d08f1 0xf06433800710c9)) (q (w 0xddc0ce81a10ae5 0x198a0cec8050c2e 0x1dda1f0cc6d16ea 0x4c00680170542) (w 0xb1c3b38622884b 0x31b463986df0486 0x3400b82af0dd6 0x207421282ed0026))) (q (q (w 0x4c154878b0e8a 0x10965d38017001a 0x109440789731029 0xb5440c4425902a) (w 0x109440585550b46 0x1e2c3a281a10336 0x3400988150552 0x34c34d4013802e)) (q (w 0xac2212c2690196 0x32c6524197832e 0x27c1ff81608853 0x66c4fb443188f6) (w 0x5b427441a18342 0x4c156881482db 0x13061f983868953 0x9a436787230da5)))) (q (q (q (w 0x137e63781ea89a3 0x14c2274c4cf08d1 0x12fc298454d87ae 0x15de08689d28ac3) (w 0x15622c6c0890295 0x42317cbe1153a 0x1192323c5090302 0x25dc22a466d81d6)) (q (w 0x216a337c9791252 0x64a34dc9130552 0x85c3e946a186fa 0x290a108c1fd0422) (w 0x25cc10842178392 0xea35cc27b037a 0x187201dc1c906ca 0xcc07584650bee))) (q (q (w 0x244a35cc9130d72 0x29aa35cc6b9055e 0x1a6a366c4f10816 0x2d4234dc8d50d72) (w 0xfec20d46b98b46 0x11045cd847f0916 0x100423d46eb8c2e 0x131c00743fd87fa)) (q (w 0x14ec0cf440189b2 0x1c062658c208def 0x1b5a381c2cf03b1 0x6ac37b471182ea) (w 0x1c6e27d8a368def 0x118a1a6c34d0cd9 0xd5c01a466d898e 0x13a607384e8806b))))) (q (q (q (q (w 0x27d417d82271971 0x41c23f4723812a 0x1cb60b88334820f 0x1cc659f8373001d) (w 0x24fa39bc3511811 0x1ce62988537084e 0x130c39dc7eb0dc9 0x1074690823f10b2)) (q (w 0x1d2e0c08739084e 0x216449f84d30e75 0x1ce43a585b30a6a 0xfcc23d45b38302) (w 0x1cee071812a8e73 0xe923a5ca910ae9 0xc6402b86ed156e 0x10642f0823b1282))) (q (q (w 0x5bc32484c5047e 0x26bc3ff87cd0b6e 0x17cc2fb84f3130a 0x14ec5d3861d10b6) (w 0xabc07f884d0dca 0xae42a0855d0b66 0x7242bd846b10b2 0xbb468a40ff930e)) (q (w 0xa6207fc6e501fe 0x15940e0835f1392 0x2bdc3a5423f8ace 0x15d43b586e30392) (w 0x212c07f884e8533 0x2164428863b0416 0xeaa07fc97313da 0x4565cd8119022a)))) (q (q (q (w 0xae637187650df1 0x25e4494820d1729 0xeae2798a96841b 0x7620fac4ad03e9) (w 0x145c56e456584da 0x178615688568acf 0x19543da82b90f61 0x19563d1891e8573)) (q (w 0x30a05fc0c1017d 0x124c30340c184ee 0x2e605c80bb08fa 0x123437580bd0c0d) (w 0x110405c846308ca 0x1a8205cc53f0c2e 0x16945e940bb8c2e 0x2e220dc41b017b))) (q (q (w 0x21dc1c340b98016 0x186c5e24465976a 0xa340298384891b 0x18340868a368927) (w 0x216c44c883e8c0f 0x183e07f86090c1e 0xb0a350c4eb121d 0x1dc5e446e5821a)) (q (w 0xd2404783e68dd7 0x144c3098a048df3 0xccc52a45c98b92 0x199633286568e97) (w 0xdc23aac0650151 0xdc61c88399007a 0x1d7627a840b0a45 0x1152192c32508a9))))))) (q (q (q (q (q (q (w 0xe0c602475f9112 0x1d960758ad88ec3 0x2742015c0eb0055 0x185c23e476d81ce) (w 0x4de09b88b48edf 0x2a23c5c4c71a69 0x184c2b340a98856 0x1e7617687f48acf)) (q (w 0xf7e01783df06b1 0x32d23d1c2af1075 0x1e9e0bb825105ee 0x16723d5c1c11639) (w 0x2dea2cec68f0eea 0xc821fdc38507f6 0xc8622c84570796 0x76a0cdc19b18b5))) (q (q (w 0xa1a0edc6190706 0xb843ef41b98372 0x1c46f43cb9222 0x3ac1dc461991a2) (w 0xca41d147b781ba 0x1a5c62d47b98656 0x334234bc5a317a6 0xe1c23f47bf8bde)) (q (w 0x247c1128b9e870f 0x1f3e09981648f93 0x181a152c4cd0549 0x9dc09b46078a1e) (w 0xa5e0c38296826f 0x41a17bc2f70675 0x13742b841078892 0xd607880348677)))) (q (q (q (w 0x1672078c6170229 0x16245a141158b0e 0xd0613483408ae3 0x19ba2cec3610d99) (w 0x15ec37b466f866e 0xee2be803a8d9b 0x96237bc1ff1541 0x34c124425987f2)) (q (w 0x8fe30d823e8493 0x552212cc010849 0x1f6429747d3982e 0x89c0f747d58a3a) (w 0x13f20f7c5dd0ade 0x89c2b744fd8c6a 0x89e30885fb0c6e 0x1dda31bc41d080d))) (q (q (w 0xbf6195832d05fa 0xf9a3ecc40f1921 0x2292048c0910b5a 0x2c5c0f443e785aa) (w 0x12fc26586c68b5b 0x38607089ce8d8f 0x6ec0db802303dd 0x2f4429f86170ada)) (q (w 0x1534557402397a6 0x14043f941b78a0a 0x6be0ba81ae83df 0x153615682d31119) (w 0x33122b0c4ff0ac1 0x20a2b6c199084e 0x58409582bd0016 0x107c39e86470f6e))))) (q (q (q (q (w 0x14ac1eb8cc507f2 0x6042b084170ada 0x3312005c2af1032 0xf5c29a42bd883a) (w 0x10d45ca43f98a62 0x15b64b989028a57 0x15f41b28141122d 0x15b439ec4350392)) (q (w 0x245417684eb0f46 0xf842b647e78a16 0x14da3f4c2ed0f46 0x1cdc274811f0016) (w 0x21643f488f906a2 0x1f9c46984cb0552 0x60427f8509198a 0xaf2005c50b122a))) (q (q (w 0x158429a85310996 0x47e469800b0302 0x2e340628a871359 0xd7c305853f1836) (w 0x11cc48184f709f2 0x22bc48580471242 0x1f8421a828903c2 0x2e341ff8384808f)) (q (w 0x14fc05f8a871336 0x22241ca40bf8c16 0x2a3436f84f70e1e 0x15f41b28c6d0e7a) (w 0x1f8402b80bf1206 0x242c06280d10256 0xe2c144846b03c2 0x9a4193844f0c9e)))) (q (q (q (w 0x3ec07c843510b2 0xbe427b8150817f 0x15f41b2873d151a 0x2fc2b684350392) (w 0x9a4193890b01f6 0x6043d1843510b2 0xb4c02340bf91f2 0x1b6c37089791446)) (q (w 0x147447c80bf058a 0x2164176800b0f46 0xaa442c87e90552 0x2e9c48a400b823e) (w 0x134c2a687e0808f 0x216420b8cc50a6e 0x13fc5ef40bf8552 0x2fe0c08bb9017e))) (q (q (w 0x6dc55783f31989 0x47e0c085770c0e 0xab4439800b1119 0x245405f88c10542) (w 0x2e08f88e1174e 0x222205fc0770e75 0x26fa08fc4f709f2 0x130c24d41518e6a)) (q (w 0x2c48842bd826a 0xe164b98910864f 0x244220bcba71221 0x2442239c8730542) (w 0xc8c52f44c3855a 0xcf4496894f0cf2 0x2ebc4df86cf067e 0xc8e0d584f3086a)))))) (q (q (q (q (q (w 0x1bb466789310a79 0xb0c33a87c50f3a 0x9a419180c501a6 0x3f407d82a910b2) (w 0x223417687fd01f2 0x242c2bf88c10986 0x13cc41d8911115e 0xc9c4768417122a)) (q (w 0xb8c2c0432388e6 0x31b429e8a5f1632 0x1dcc498892d129e 0x297a171c2ed0f0a) (w 0x1b842c0838f1446 0x76429e81b103ce 0xb1c1688ccf148a 0x32c06986750ee6))) (q (q (w 0x71c54482e30d6a 0xa04279843504d2 0xcf6156888c85c7 0x23b4457890b05c6) (w 0xb8e42c8911064e 0x9a42be83ed18d9 0x309c07187d2871f 0x116424e833115de)) (q (w 0x240c0f2853f08ae 0x3ec3f08175071e 0x22341768485172e 0x9a40e382e30986) (w 0x10d4457890b10b2 0x105c48a84f31076 0x23e4239832711da 0xaa448841e58646)))) (q (q (q (w 0x13420f2c1e505c7 0x841904323867e 0x19ac4e3816903d6 0x1b3c36986d51262) (w 0x1c7c0e489bf0506 0x11a190c43504d2 0x23b421a8a3309e6 0x11e0e48911064e)) (q (w 0x22346368bb105cd 0x1c7c3c482ad0db6 0x3ec0d281a9086a 0x6ac48588af008e) (w 0xcf2173c2691222 0x6944858c6d0d62 0x69645781a90cea 0x1d2c1c7cc3f122d))) (q (q (w 0x1b6c37089791446 0x3ec34a82e7034a 0x1c7c457890b008e 0x10d419388ed04d2) (w 0x1872023c9110352 0x203422a83311a4a 0x1b844bc8a231232 0x32c54481a50db6)) (q (w 0x68c0d588f9008e 0x20ec48888af1216 0x23b442c82690e3e 0x2232023c435064e) (w 0x34c33a82ad04ae 0x26cc335828303d2 0x22bc48586db0dbe 0x20ec0e481e51222))))) (q (q (q (q (w 0x10d442c82690e3e 0xb4435841a5808e 0x19d448582ad111a 0x7ca12bc8af01a6) (w 0x7ce19c83331a12 0x7ac19080210681 0x1b4c4ea866b03e6 0x95c4df82830d9e)) (q (w 0x22bc48581a518da 0x20ec0e481e51222 0x23b442c82690e3e 0x860238435064e) (w 0x32c01d86d90641 0x11c01080fb02d2 0x9a40f2883b0392 0xe14481402190b2))) (q (q (w 0x3f454c40218042 0x91c4f8404786da 0x861718020834b 0x79631a85110cc1) (w 0x840f9c2a110e5 0x7843d140219222 0x257a010c9110042 0x1c8a12bc443097e)) (q (w 0x10e444442e78a32 0xc8622e8457086e 0x277a193cba710ad 0xf942da436d885a) (w 0x13cc3e442198432 0x12b43468848870b 0x12dc49e43e5893a 0x298c14843ed8b32)))) (q (q (q (w 0x11a220bc931125a 0x2a9c148435386a6 0x95612f825488e7 0x97e3da86f50f39) (w 0x4ac1af80f908e5 0x1eec2178187074a 0x26a43e689970f3a 0x1ec416d86f50dc6)) (q (w 0x13cc44c82ed0f6a 0xa84193883f10b6 0x178442085b3109a 0x3fc227863b1096) (w 0x253c44c8d1488e7 0x3452261c4550e4a 0x2ad2268c35f062e 0x1344424454d895a))) (q (q (w 0x210407f84730746 0x212c2d9884d0bc2 0x13cc5a344d18c76 0x1cb45d3885b0c42) (w 0x16cc42683e509a2 0x27b42f0884101fe 0x261c423863b1096 0x97e12f889887cb)) (q (w 0xcd412f832710b5 0x178442085b3109a 0x261c31d884b13da 0x10d4261432781fe) (w 0xc9c2398849095a 0x213442383e50662 0x178442080ff0b66 0x27b44c3863b1096))))))))) (q (q (q (q (q (q (q (q (w 0xba413e43278f9a 0x16cc4268ba710b6 0x18ec42585e11082 0x9f619389ed130e) (w 0x216c3a684f316a9 0x3fc30786090f66 0x16cc42685e11082 0x187413e863b1096)) (q (w 0x1fc43a487d881ff 0xc9e0448a6c84fb 0x1a219ac40b0a4d 0xf2432043e581c6) (w 0x215a239c4b10a46 0xffc51d40ff81fe 0x1b8c35f85ac8987 0x141c55644d18386))) (q (q (w 0xa8e15180fe8a47 0x169a2b6c50717f1 0x1efc2a345818a7e 0x4ac03d82b08b5b) (w 0x17860848d068b67 0x81439382e70e29 0x59c09981350262 0x17840bb880b132a)) (q (w 0x23ea173c08b0112 0x1da4441886b1132 0x181e40589590606 0x182e27f85090e4d) (w 0x1c9a307c119176d 0x582287c5150a1e 0x28c20346618bc2 0x8bc11a80550147)))) (q (q (q (w 0x46400a816706fe 0xf440a78715026a 0x143c04b808702ee 0x183c0b0468d8116) (w 0x5dc287868d028e 0x58604b80870116 0x2b2307c1470cc1 0x101a20fc41f124e)) (q (w 0x23ec2e98239014a 0x8e604385e0814b 0x2b2024c0490145 0x8a4024805507e6) (w 0x8e40b3822f046a 0x53c38a8135002a 0x22c0bb860f07a2 0xb9a051c097010e))) (q (q (w 0x8e604b80870452 0x2b2203c4c714f9 0x58404b80650472 0x101c39383f50c16) (w 0x28e051808b02ee 0x11142f082c316d5 0x28e04380a30e2a 0x1c520b0c1330cc1)) (q (w 0xb0c0328b6b088a 0x57a0aec15d0256 0x4cc0b0815d0bc2 0x22440580a3040a) (w 0x101c3938099010e 0x2b2051c08b02ee 0x1c54022804f04b2 0x28e07380a282bb))))) (q (q (q (q (w 0x1c520b0c2a111ed 0x57c173813100ca 0x22c287860b02ee 0x30211cc0870bc2) (w 0x81438a849101b2 0x25c04a81590e4e 0x22c044880b0132 0x2482060c0870bc2)) (q (w 0x227c0b0886b07ce 0x1ec44d484eb0276 0x25e422b8455004a 0x30411c86070f5e) (w 0x1c47c84ad0112 0x232430588e5086a 0x22c28788d90146 0x5844ac888282c3))) (q (q (w 0x22440580c10472 0x9440ae87268183 0x1f3c0b381350262 0x21c045817702ca) (w 0x202c04489590182 0x18e413b8ab882bb 0x25439382050e2a 0x5740b0c099012e)) (q (w 0x22c044880b12b2 0x202c0b0415d810e 0x586043808b0112 0x107c4728cfd0149) (w 0x144027886b11b2 0x1c5408b8119008a 0x4c410280f90e4e 0x5943e78167026a)))) (q (q (q (w 0x2240bb880b02c2 0x28c46480870116 0x1160ae88830182 0x2b41f985e100a9) (w 0xa4c11782290092 0x202c3b48303040a 0x80c2f08a1c8093 0x202c3b483030092)) (q (w 0x1c9c09a86608093 0x21c04581770092 0x224022815d0182 0x13e11185708093) (w 0x12438a81310cc1 0x126060808702ee 0xaec06181490935 0x81438a844b057e))) (q (q (w 0x25c04a81570e4e 0x114024815b0132 0x22404580870182 0x144c57240459016) (w 0x15626583528093 0x1592051c10f0ec1 0xc8c36640a584de 0x338a060c269175e)) (q (w 0xc6c2ed85e3046a 0x29241e4859e822f 0x134438e411992f6 0x248c2cd82f50c7e) (w 0x6ac29d857b0912 0x23ba0a4c269086a 0x13cc0fa4157974e 0x8940208ac282b7)))))) (q (q (q (q (q (w 0x34c50d82df059e 0x188462289670196 0x10d4279815b145e 0x13fc15e415b895a) (w 0x184c2868a3682bb 0x58c201815e82c3 0xd2403b8aa28447 0x8a60fe85b4844b)) (q (w 0x8e62d1878f0bc5 0x9460bc8abb1701 0x3a12cc4b10b1d 0x2c476429386aa) (w 0x4fc23887128017 0xb6436542bb80c2 0x3d42f58150857b 0x546150886881eb))) (q (q (w 0x1772154c2a901fd 0x6ac07a42298452 0x8207ac3370afe 0x52a15fc00718d2) (w 0x6ac0cf40cf819e 0x194196419f84d2 0x1b0a173c12b07ca 0xfc21242f58786)) (q (w 0xb1433f82830607 0x9a417686e30d0e 0x6ce5ca81b28647 0x25e467e859318d1) (w 0xc44c87af05aa 0xd2625684350512 0x9a41488303051d 0xa4405282948607)))) (q (q (q (w 0x31a052c2890006 0x1b8c34384d10a8e 0x6ac13482890006 0xc16f8702818f) (w 0x19bc38543538512 0x43457f4355827e 0x32c06983528793 0x107e221866c87cf)) (q (w 0x592212c17d0ea9 0x225a0b2c097061e 0x4c40b2c1650b1a 0x3c2e8430f81be) (w 0x181422f86b28897 0x12462f789ee88bf 0x1492225c0150895 0x25e4190449b969a))) (q (q (w 0x13fe649867e8997 0x139a0bcc1791709 0xec429685350316 0x133c07044e78776) (w 0x144e26d8bea8a1f 0xe22296c31312a9 0x1b8c50b43899946 0x151e07389988a6b)) (q (w 0xf222b2cb811611 0x3cc07f437386e6 0x163621389da81e7 0xaa415682d51045) (w 0xb54154458f9076 0x39607280fe8b27 0x1192034c17d00d1 0x3fa232c3bb0a1a))))) (q (q (q (q (w 0x3ac02a427384e6 0x3b607680fe80ab 0x3fa143c28701fd 0x3bc07f459b92a2) (w 0x37e06f80fe81df 0x3fa06dc0db01fd 0xa1407f40e981d2 0xa6e14d80fe850b)) (q (w 0x3fa138c27101fd 0x9ec15841bb8376 0x6f613d81bc8563 0x3fa2dac95f01fd) (w 0x2b0407f45d1957e 0x178657680fe8ba7 0x3fa303c93901fd 0x1ba407f460b8ff2))) (q (q (w 0x18e661580fe8c1f 0x3fa31fcc5901fd 0x25ac07f46618cf6 0x19ee61b80fe8cdb) (w 0x3fa346c89701fd 0x9ec57743dd87ba 0x65e13d81968d67 0x3fa233c46701fd)) (q (w 0x6e407f45a78b4e 0x95e12b80fe8373 0x3fa011c02301fd 0x9ec2d942e385c6) (w 0x16062c080fe84f7 0x3fa187c30f01fd 0x117c07f416582ca 0x3fe57580fe88bf)))) (q (q (q (w 0x16ce46889731195 0xaf2138c271050d 0xf5c3cc42bd8596 0x110449546cd8916) (w 0x1b4e0758a6e8d9f 0x11d236ac17b1321 0x253c496867104ca 0x17c175853884cb)) (q (w 0x197c1f088270072 0x19fa23ac2690392 0x2e9c3eb88d5019a 0x233423a88b7197a) (w 0x21f441581c9112a 0x11d646882af055a 0x334123818f0599 0x63e0e4867f18e6))) (q (q (w 0x23544a38b370549 0x14306887d031e 0x11d42cb88c50622 0x20ac10588c90912) (w 0x234415488d1055e 0xa3c2f68ae8831f 0x1c010428f93aa 0xa962bf866e8043)) (q (w 0xb365588d3b0a6d 0x11d6036810f0255 0x14de07180d90765 0x326229cc2ad11bd) (w 0xbb415c85e91752 0x19c63b38c988cbf 0x2382370c6df0572 0xbb415c46e985aa))))))) (q (q (q (q (q (q (w 0xabc46f47038392 0x1c9e5d388de8e3b 0x238a396c2a111bd 0x941a047278e4e) (w 0x1cd61348baf092e 0x1d9c39a820b11b1 0x1b7c4d989290cd6 0x724393867f0db6)) (q (w 0x25cc46d872d10ce 0x1ba438e882d11be 0x21fa105c8df0552 0x1b7a105c20b0a72) (w 0x1b8463645398ce2 0x9cc10946718392 0x1b8613781008427 0x2de40d086eb0f2d))) (q (q (w 0x150e25185428dd3 0xe8c1ec83f30895 0x110c300834b0aa6 0x1ba45bc81a10dd6) (w 0xe74036832a87b3 0x204359439d874e 0x684195831f0746 0xd341a585d116f2)) (q (w 0x4941c443a787b2 0xe8c245848f06f2 0xe9c036801506f6 0x10642a783d7181a) (w 0x2de41ec834d073a 0xad2092c1a10696 0x17d45a4405180a2 0x344215ac5190343)))) (q (q (q (w 0x20e21a5c1c10392 0xf433c43798b1e 0x78e20981e286f7 0xe2633d80871675) (w 0x20e21cec4d91741 0xb4c15443a78c76 0xf6641c82ad1046 0x1f2c30e85f7135d)) (q (w 0xf6641c858f07b2 0x112e04380ef02a9 0xe42245c29b0045 0x822a7c333081e) (w 0xe9c416458f85c2 0xbcc0e68a16874f 0xf7c1ed80ce8dd3 0x18f41bc40cf876a))) (q (q (w 0xed6214832086f3 0xf644158021074d 0xd24010437986f2 0x17945e1864a8693) (w 0x25cc3c043a78c3e 0x13ec3cc43d98f32 0x1ec03e802889f7 0x43c4c588be8053)) (q (w 0x253c6878a16821f 0x8238ec2f31262 0x1840d240b5816a 0xe4400f837a834b) (w 0xf406a437b8732 0x7e1cc8391003e 0x25cc48884ad0b65 0x33c0aa403d8aba))))) (q (q (q (q (w 0x25e43d08924819f 0x3c1498bc08723 0xe66151888a8527 0x13861d883bb09c1) (w 0x10e02d80430729 0x9e2126c0970499 0x6743dc427982fa 0x16ce4088204833b)) (q (w 0xd52393cb7515d1 0x1f7a1aac57f066e 0x10843cc472d85b6 0x15362a680208e77) (w 0xeb433d8bcb0d19 0x1ae03583788e7b 0x21d23aac2af06f1 0x72451a47618542))) (q (q (w 0x1e260d583548f03 0x1d5c06989d50681 0xd0621f812918de 0x67207bc4d301ed) (w 0x23aa0cec46b0f8e 0xbbc640443f92e6 0xdbc1cd86488eaf 0x4c406f814e8737)) (q (w 0x1e5e21689d881bf 0x59c053808912b1 0x1ddc03280950f4e 0x1c440c387ef052e) (w 0xa5e08682b1014f 0x266c0b381451021 0x31d402682e700ca 0x11ec23e83e50656)))) (q (q (q (w 0x4340c3895d0c1a 0xdfc65c404d8e22 0x19409c8a5d045e 0x1ddc10180970116) (w 0x39422584b902aa 0x1c44053804d052e 0x43445881870fde 0x25e56f864a809b)) (q (w 0x19404581870151 0x29e458851514ba 0x434054c18707c9 0x4e409887768273) (w 0x1fbc0538537029a 0x145452e808b030e 0x5142d940a79162 0x266c0b380670266))) (q (q (w 0x39c1e080a7009a 0x19408481870fde 0x19e03289ad012a 0x26bc07082b305cd) (w 0x61c3f783c101ce 0x21c12684b881c3 0x1343bb807b01c6 0x19c07080a70e22)) (q (w 0xca2026c1870fde 0xab445640678952 0x1d4a009c013014f 0x6c0e480cd0cfe) (w 0x11843bb87150c12 0xa841bc86b30c3a 0xc7c3cc83d9055e 0xefc1dc832d00ce)))))) (q (q (q (q (q (w 0x1d143a780130766 0xcb403385d1014e 0x1b6453f401b8026 0x11fc0e4871504d2) (w 0xabc1bc86b305fa 0xcb41958067063e 0x1e6430683d90e7e 0x1d3c1df801b060a)) (q (w 0xaa400983b90766 0x6e13b82f68027 0x1b32033c5151831 0xc5c01040a787ea) (w 0x3863138200819b 0x8e2071c11304e9 0xec420d41138336 0x51630984648273))) (q (q (w 0x820a6cb7d0041 0x161c63e419b83ea 0x8062be8c9a83eb 0x1c5a023c1d1008d) (w 0x161c5a042398b12 0x9d64fd8020849b 0x8200bc017061d 0x61c173415b82b6)) (q (w 0x5960bb816484ef 0xaea006c00d0711 0x9841bc4297848e 0x1ee03d837884c3) (w 0xde2040c08106f1 0x1bc1bc407580ea 0xa7e14f837880df 0xde20eac1d506f1)))) (q (q (q (w 0x1e41bc41b5836a 0x7760f081dc80f3 0x6fa0efc1e103bd 0x7840de41bf83c2) (w 0x20e0f08082837b 0x22b20f0c1e10561 0x2041d140138026 0x21ec092887c855f)) (q (w 0x8bc0ee42b19106 0xaee02d8c868567 0xab43a285930025 0xb6c1a44013915a) (w 0x241c4b988fc85cf 0x149c27a880c85ef 0xab444242fd8a52 0x205405b430592e6))) (q (q (w 0x299415d8a26861f 0x127418742bb8afe 0x1f0c06887df018a 0x21c42bf81ab07ee) (w 0xaec0e2890103b2 0x32c16382d10d6e 0xc5e07a80d3120e 0x1c641f48b4f061d)) (q (w 0x1f0c06887df018a 0x24442bf81ab07ee 0x24040ec887105aa 0xb4435b82bb038a) (w 0x34c48380cb058e 0xb043c841d981ea 0x7645a5872b0eb6 0xb542bf8337062e))))) (q (q (q (q (w 0x3d4214877905a2 0xea4207837083b3 0xcdc544870703b2 0xaec0e2870b0afe) (w 0x32c16382d10d6e 0x10c07a80d3120e 0xcdc48382c70576 0x3d406980cb0afe)) (q (w 0x10e600870b0d6e 0x4a069c50109f5 0x3e00c8015001e 0x2faa00ac02d0379) (w 0x41400940198802 0x1124071402d8212 0x1e4037801281c7 0x1be23f89b10892))) (q (q (w 0x2a1203cc60115a5 0x130c0b3410586ae 0x1c9c636410988f6 0x75e0eb81bc838b) (w 0x174a0ecc34713f1 0x78407442bb86ae 0xb5401042c18256 0x4cc04d8012861f)) (q (w 0x26e0b181670262 0x2394092830f118d 0x24a433587670e6a 0x27bc36d86df1366) (w 0xaa413482ad1102 0x1d5415088690392 0x55e0ab897311ce 0xc543b586bf144d)))) (q (q (q (w 0x15f40e483e10cc6 0x23b40d184e282c7 0xc5613482d50506 0x16ec18a8b2f04fd) (w 0x26cc33587670ad6 0x1b6c36f80fd01f6 0x9a433f88e50076 0x23a444e81c902c6)) (q (w 0x25cc47383650afa 0x2e9c47782a902a2 0x22043aa81571172 0x29ea0a8c8eb055a) (w 0x2efa0abc2e50342 0x90e1218a450d62 0xb7200cc0190025 0x38434b427f87e6))) (q (q (w 0x74419042dd9342 0xc562d1848a83a3 0x4a18bc41d09cd 0x89a18fc79b12a6) (w 0xc862e18b21145a 0x14c420e84bf001d 0xca60c88c310e02 0x6dc2b08ab1001d)) (q (w 0x1584284800e8657 0x2acc07b800e865b 0x155207bc1911562 0x4a0dac5b1036a) (w 0x235a03ac06b00ea 0x114c1bd434982a2 0x2bc00740cb8196 0x117406280ce86f3)))))))) (q (q (q (q (q (q (q (w 0x12b44bc833107be 0xdfe2c6800e819f 0xe260c583f9001d 0x5162818145062e) (w 0x7965fd81e5001d 0x5721d1c099001d 0x3a1d4c635088e 0xec62e488b11372)) (q (w 0xdcc0868161001d 0xece2fc828682c3 0x204157834f0339 0x67656281d506ee) (w 0x3a0eac69717f9 0xcc41c843b9884e 0x8c40ef43918b2e 0x181402886670dfa))) (q (q (w 0x77e0c38ba080a3 0x2b3414342318a6e 0x14423d40ef81de 0x1460888613091a) (w 0x596288813502c9 0x1e60b080791299 0x58665f80530565 0x184c59b824f06fd)) (q (w 0x7d4320424f8a06 0x18d42868b328567 0x58401185a5001e 0xde21bfc5c30176) (w 0x52a006c00d00e2 0x1eb4007415982b2 0x6f21dfc5c309fa 0x131400743c18df2)))) (q (q (q (w 0xfd60c380ae87cb 0xfe622080ed0931 0x5dc05783a30159 0x100603d82610747) (w 0xe8c20dc421001d 0x22c4130c261015e 0x21cc02687bc8897 0x1ee03d844a809b)) (q (w 0x9120dac1b516a1 0x108404c83270a2a 0x46e25481770236 0x1484122c7571019) (w 0x127c552432789ea 0x5404b444b8956 0x5542fd83df0c5e 0x109429b40158c96))) (q (q (w 0x25e045842b03be 0x76c1ef853702a9 0x12a42d4853f17a6 0xf7e0d5866e83b7) (w 0x168c0ed87e517a5 0x8c20edc69718b6 0x114007842509ba 0x12a40ed811b1162)) (q (w 0x16c0e581ea808b 0x9ac09786728397 0x11441b486790206 0x18409f83970672) (w 0x32c34f86a5093e 0x25c00741038826 0x25e25488b10236 0x46c04b84dd001d))))) (q (q (q (q (w 0x1da404d40979162 0x21e25480870112 0x6c44c7840d0329 0x46e17684f50fee) (w 0x14d2097c17704c1 0x19644c787b5043a 0x65617684f50b7a 0x280c371803909fd)) (q (w 0x28641f887511276 0x13bc20587f705fa 0xb1c6408ccf1346 0x2d7a0d8c2d105da) (w 0x28645d881cf0a72 0x25e40d941cf84d2 0x90418c86ef1366 0x10e403a82610f86))) (q (q (w 0x5d408080b10002 0x14fc0da400184d2 0x1b7a0d9c4a90b46 0x1ba401c804117fe) (w 0xe445880008073 0x619b82ed08d6 0x4148820d0db5 0xbb4134863d066e)) (q (w 0x40d988f68003 0x1a7c3bd81cf1202 0x65440686c30d5e 0xb1c16881b10436) (w 0x12ac31d88ab120e 0xbf2000c49d093e 0x268c191840b0ea2 0x10616382d11902)))) (q (q (q (w 0x1ed4065851f160d 0x1b7c37189930e1e 0x2a2437481cd0072 0xa040208195101a) (w 0x241c235800108a6 0x127c255863b1156 0x1ec3e1400185da 0x46a01cc16b02e2)) (q (w 0x1bc579407b9432 0x1be1bb8617170e 0x2d9c0378409171d 0x268c277807b1202) (w 0x9a44558907199e 0x1be168808105da 0x111c0a9849508f1 0x2e2c4038b69005e))) (q (q (w 0xddc0ce8b67055e 0x2402065c0810c2e 0xb1c065806f039e 0xe400088bf05a2) (w 0x12ac31d88ab089e 0x1e62000c49d093e 0x1be2e488b11372 0x18ec43880011226)) (q (w 0x102c2dc87f68003 0xa7c00040cb89ea 0x1fc1d187c28003 0x22c45b4823b0482) (w 0x253c17f8b9480ff 0x160c3a4874712f2 0x13bc205807b0a4e 0x320466789a30ee6)))))) (q (q (q (q (q (w 0x22ac48382c705a2 0x10208dc2ed04d2 0x22ac483811b0502 0x23dc5e686b88083) (w 0x86c5af85790c3e 0x10043e1411b8952 0x2e520a9c4090826 0x1c744bc85e70606)) (q (w 0xc6437686ef1262 0x1d413087c30482 0x5d408d85830e22 0x65436187711162) (w 0x12ac24f846b0082 0xbb401c88ab120e 0x1274000806f1226 0x1612020c29f10e2))) (q (q (w 0x32044d1877300f6 0x22ac48384ab093e 0x1be16382d104d2 0x24c4376807f0631) (w 0x1b0c3b885851762 0x244c176806f032a 0x127c43883b104d2 0xe445589070956)) (q (w 0xa7c02088bf0002 0x8842b840018c76 0x44f288d08083 0xa7c43840018c76) (w 0x374051801280df 0x4672407b8882 0x110421e40018eaa 0x12d43ef849d00ff)))) (q (q (q (w 0x448884ad11a2 0x4e43cc40018eaa 0x1fc3ef40dd8176 0x2441e0411b91a2) (w 0x4e607387dc8123 0x2461a380911a39 0x234448889e519c9 0x25c0f0419585aa)) (q (w 0x15fc0cec2970f86 0x168c00a41b18626 0x22fc0ba81b111ee 0x56062844f1222) (w 0x6c623a80bf0025 0x543e38175021a 0x424e80c508a6 0x65425787df05aa))) (q (q (w 0x61c02288708367 0x78c30f87c3131a 0x1ebc1ea8bcd064e 0xd640de86ef0e92) (w 0x244c19880330da2 0x2ff42d18bd30346 0x3d447b853f18b6 0x241c000849d117e)) (q (w 0x113c16a89111156 0x6cc0ca84af0fbe 0x26043758b668067 0x1f1c458810d16d2) (w 0x1f7c16a89110066 0x12a44808195095e 0x1160c389e88067 0x4189857d0339))))) (q (q (q (q (w 0x12bc3ef82d51222 0x6760ca84530066 0x2fc0cb80e30025 0x22fc0ba810d08ea) (w 0x1f7c18980c5033a 0x9120cec195095e 0x280c3a883630dea 0x104c030857d03c6)) (q (w 0x203438681028367 0xc9c27a86ed0de2 0xa2404b87c30366 0x1f7c455890708d6) (w 0x244c019857d095e 0x65407a88f717fa 0x244424e8001033a 0xb1c552410385aa))) (q (q (w 0x40c43882ed0ce2 0x15f4255849f1156 0x23dc5fe89130066 0x40ce819501ea) (w 0x40e16a8911093a 0x19c450386290895 0x21c413481c905da 0x5c429087c3012e)) (q (w 0x23dc5fe89130206 0x424e857d01ea 0x1f7c16a89111156 0x6740198195095e) (w 0x1dac13380628207 0xb940e0823f082a 0x14ec2bd898f0616 0x1c44087801280c7)))) (q (q (q (w 0xb1c225806309d6 0x25c3e18171048e 0x24447b80c110e2 0x2da400780bf0b52) (w 0x22c40ba810d06e6 0x40c45f83b11226 0x22ac000849d033a 0x12bc3ef82d51222)) (q (w 0x631d8033032a 0xce0bd856d0711 0x111c38d85f302b9 0x14bc5fb83b900c7) (w 0x62c2828577021a 0x14c421380d28123 0x24447540d3859a 0x40e31d849d0002))) (q (q (w 0x163418881ef001d 0x23ac24e810f8a0a 0x2442000c0010c76 0x1f7c000817b85b6) (w 0x16fa000c63b0206 0x273424441038952 0x67613f8482832b 0xada0d9c617183d)) (q (w 0x12a42b341b58806 0x15ec0cf8870839b 0xcc4480829d0a76 0x1e1c23080c500f6) (w 0x1274468844108c6 0x1e620cfc0011116 0x73e0ff847d092a 0x67c25781030fbd))))))) (q (q (q (q (w 0x2444296842311ee 0x23ac000888b093a 0x12b425a811a8207 0x40e24e88eb0206) (w 0x64425d832b11a1 0x444580051222 0x3dc3ef411b8206 0x444581030236)) (q (w 0x131c00740018c76 0xb7c362410389b2 0x2e2400c411b859e 0x110430d8a75023a) (w 0x10dc199824c8033 0x1e8422b845d0c82 0x269c007419f92f2 0x8362f58c6483df))) (q (q (w 0x2562102c4a90409 0x12a4570421d8952 0x8c6254862a8443 0x2b4211fc4a9076d) (w 0x12a439842458952 0x9862548b9a849b 0x2d42135c4a90cf5 0x12a456e427f8952)) (q (w 0xabe254868c852f 0x18b215bc4a90675 0x12a425c42cd8952 0x636254818c85fb) (w 0x173a0fbc4a903ed 0x12a405b42ff8952 0x3c625480f0816f 0x1da205cc4a90171)))) (q (q (q (w 0x12a4375430b8952 0xcae254878e864f 0x89a19cc4a90f6d 0x12a467442278952) (w 0x95625482548677 0x9da128c4a904a1 0x12a430542778952 0xdde254856486b3)) (q (w 0x1e0a1c4c4a91349 0x12a439e43978952 0xec625485c08747 0xc8204dc4a90135) (w 0x12a40b243218952 0xede0e6891282cb 0x1ea05cc0b90025 0x41203dcb730f0e))) (q (q (w 0x123c32540eb81d6 0x17f402841058c62 0x14628b830d129a 0x23da1e0c52d1115) (w 0x135c0ca846106a2 0x4ac55e835a87ab 0x4419c85f3150a 0x4340bf8af308fa)) (w 0xf041ea87990882 0x2404438888b0f1a 0x8c8d10882 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14429167669),(1,1491011),(2,139103322169537),(3,16979255381),(5,138555176222816),(6,631415312986687513696110944308),(7,14631420108),(8,42041865973797075308444620354969141301),(9,9798992004),(10,22655728753276903037249731534079544987954174042133),(11,77077212075463598836686900),(12,968391031363395741),(13,139101174456467),(15,6652887865707129181352586371047442),(16,8322211925),(17,589330793846625478553500041268),(20,9335079439119793856599),(21,120960574365829),(22,1237124),(24,8449626715836416032917),(25,9408852909568586104989),(26,69218862224589580804358277),(28,626472621212025596275069354017),(29,31133049917338539434254358),(30,1135034113918247005),(32,4095636594410358448172),(33,69124886068490538565258403122912862249),(34,905309846831792273),(35,31435871780660140451487751),(36,1148554259388358860),(38,8117387133884368863248),(39,4095636594410358407207),(40,1148544363246575657),(41,140203236565127),(42,123709353992325),(49,1013430327111295126),(51,14430101639),(52,82473305383045),(53,9195020328),(55,16643440680),(57,9150580475938649784477),(58,9799016488),(60,140203102232777),(61,4685801185600413828948942988624072),(63,120960709206173),(64,13490004008),(65,7379346223155702169641),(67,77077212075463599038013581),(72,123709823836317),(75,1139528915506929809),(77,67102393526067036201074820),(79,67102983767830900373586054),(80,106690655276233193636855816),(81,127008023134343),(82,767554863178799545422083964932),(83,136354408931537),(84,86321730297989),(87,7563957791726800871560),(89,628940642424331268322118254734),(90,4685909891720541708343),(91,8523386654587685601425),(92,69823915677937124003332228),(93,127008962699471),(94,127008962617540),(95,905311496569012357),(96,31133566480215799031472148),(99,8782545833105299738314094001070109),(101,38387195238936259928244256),(102,4685909891720541683777),(103,567632863249777280155096209878090454409301),(105,9335169517714444837024),(106,1918587496001439842308),(107,2535563671855190644012429787316228),(109,10000425012),(110,9150625517982573060309),(111,990879889489027124),(112,139103590490305),(113,968374535735902355),(114,10537312308),(116,10000310324),(117,125908511531141),(118,14295408692),(119,8117369121137342062644),(120,127008492937348),(121,117108525670452),(122,3726625148993387438100),(123,123709488111773),(127,990909030104014900),(129,121510330744989),(130,139104060399771),(131,135254360244371),(132,69521425950593788385951894),(135,139103322210519),(137,1139537714687377601),(138,4575283477618826264620),(139,9372008965413839315135),(140,495471897899022131086467946101031225884692),(141,1783494179029426222),(142,968389382095954055),(143,2576128491667288976621953020477446),(146,15369674953),(148,314467903544966805623409025044),(150,8117490738668447703188),(151,981871040161447976),(155,118210050556051),(156,1035945022283628572),(158,11363649242107861958661),(159,99135754568056224505733137),(160,103669226418631032005124134),(162,631425590848695363870840651933),(164,171523084265777589059811838985334428180521),(166,12986944728738264948768),(168,15033172055),(169,74961444303641619443818536),(171,631423777755140872549398274111),(172,8227968519136435363980),(173,314468810091766587698415312928),(174,1126023616599310493),(176,9408879935012694573097),(177,255046176679795873351960272937),(178,9408825852231861542964),(180,1396163716931960851),(182,12986944728737324965905),(188,986394431803523212),(189,138555108630557),(193,12953567377),(194,140202833838225),(198,7674714834405153710222),(199,9335065927768336924727),(201,1108012517295775942),(202,76472675121944018150662185),(203,614079015092353718873641615413),(204,123709823770784),(205,3579091736499086163988),(206,609137834143087116481216250006),(207,567611759686261083829213983907959919706132),(208,1148548762098712766),(210,257513593465923039463133675537),(215,999919526551462038),(216,64987179116066211489808530),(217,1040453574143393927),(218,8228180198765087563912),(219,123709488210080),(220,1031422182813761588),(221,125905155432500),(222,774709854475821097),(223,1026915284114505769),(226,257522661627091298389806456873),(227,28412966863738020437499911),(229,89464348038160787060326407),(230,140202162528413),(231,74962477582580656228229270),(232,56494340011320368198414025008213188628),(233,139104865788030),(234,9408979015306558734536),(235,628943060755671405290886438953),(236,125907840344200),(237,5132021627240958690707957777432733),(238,819750800901324841),(239,990904628500660369),(240,1116998272918396969),(241,12986944728737325260817),(242,1148553160010858686),(247,1108003719659225238),(248,100067437764742),(249,138555176222774),(250,4021840609816753848364),(251,139102516748445),(253,139104060399773),(255,1108003719927685270),(256,124825391327875845084078121),(258,12483674284),(259,136902083084342),(261,1753174),(262,15237506058024617926694),(264,139653413183653),(265,7859020123015071555636),(267,11437445226701668032534),(268,138554371768461),(270,12953575596),(271,135802438246557),(272,1148553159809286316),(273,932349587209011350),(274,123708817088645),(275,9408970011955728621740),(276,76171108312835801694470319),(280,17114833111),(281,1148557007093506231),(283,106115624198304),(284,33551455035463848864268334),(287,140203236368577),(289,1000349247404609903721594560550),(290,140203236270257),(292,25692699261630871540932613),(293,32038895664264827462058000),(294,981902929958609095),(295,140204712927447),(296,990898032773144724),(298,12483698833),(299,123709756710964),(300,2576175538225075449395465035399212),(301,1720444883154198590),(303,314474552489409746191140593681),(304,1040453574142902404),(306,124830113842981351662739478),(309,1148515222295814196),(312,102815344263220),(313,12013690932),(314,38386604889082705694171191),(315,7785233146720233341073),(316,999912929481638033),(317,614076294640225619794312962101),(318,37782658542155949306093600),(319,1139540462862188716),(322,11074183220),(323,97867541938228),(325,257519336601526065335468851208),(326,140203236565190),(327,8377402720568368475406257415856166),(329,1031444175261040773),(331,1148553159809441949),(332,38387453520386983515840553),(333,1499188),(335,1499176),(337,1581108),(338,126034243351505880654094372),(339,2695489),(340,2039860),(341,140202431127709),(343,1148513574035103796),(344,864746109674258496),(345,7707625171273383367602563061235756),(346,1148548762098589886),(347,1139523418150256797),(348,314473646274736963220564008998),(349,1031442526463107124),(350,1842040974185340974),(351,1531277205459083284),(352,614076294640225619793507557417),(353,110510986133649),(354,11437553318590417379350),(358,16980345006),(366,1139537714687410369),(369,16912449588),(371,38388006895679902000357431),(372,314467903397401870129397424169),(375,11806488200064071442464),(378,14942785995908504469570),(379,876646),(380,103064763508823717417771046),(381,42207532655818064223487422742362464392),(382,990887586070429841),(383,139102516682909),(385,93694924242954495960981525),(386,16710942784),(387,8486484173537817460935),(389,17114325164),(391,47834460594229),(392,139103322202327),(394,76473339781261803480842292),(395,1135030816055394511),(399,1031448024156020882),(400,140204578758864),(401,1072094460589134904923127193636),(402,6896281736338326593711902633803780),(403,116011966808201),(404,123709958037697),(405,139103590424753),(406,1013432526000717984),(407,17114341521),(410,12986944728737727979552),(413,106115624288416),(414,138555176222784),(416,314467903544966815519147991081),(417,16710631478),(420,15034138720),(421,9150657026126594252839),(422,117112082866309),(425,309517048384945417828817846276),(426,250093207781356225952919879697),(428,990909025003536436),(430,1117016416606322848),(435,136352931922057),(438,17114603721),(439,1139547059999383758),(440,6653437518339196800118881595760708),(441,14430101705),(443,140200686076061),(444,65894058020277164241461384),(445,8296317647994327530687072294838290),(447,631419243951203861272698716201),(450,14093884498192760496175),(451,609136020496080757307890385030),(452,968384434159108228),(454,512560070679870683213390626860),(455,65803722637912206327439342975991750722),(456,15385652018895737552981),(459,140204712902876),(460,16643522612),(461,1139547059462455497),(462,7859236301295347466385),(464,1010196854899879905402200621122),(465,77076695566629534834950196),(467,107603732989062838548734020),(468,1148541614736203933),(469,38386973855493776128262164),(470,936844940499099784),(471,15053020595190753755202),(472,17114456236),(473,135800693096500),(474,65969835572562788519445135619644628998),(475,1117010918041165950),(476,123709689569486),(478,1148556458747240655),(479,1148544913942257870),(480,16643522600),(482,15385052987366054699085),(483,12986944719391476154397),(484,14430101702),(485,138555109376053),(486,1639370194458026028),(487,1819512527936405533),(488,990909026748571795),(489,126034501605920164077404172),(492,119860593524838),(494,1031448572971753524),(495,1032473428561973810413603037225),(496,255046176679795871702692831273),(498,1139532216055480524),(499,309517049491759076047849840661),(501,1071983718800367782),(502,37783433323421443952320585),(503,114362699792519),(506,923334691171475592),(507,89464347903048400192700433),(508,118211795853364),(509,631424986976031819071848169606),(510,131406069620886),(514,72241841050086835198623894),(515,986405427121201300),(523,15237402456538739040278),(525,119860794851473),(527,120410818715796),(532,14647097636781151133702),(536,67103315809224227145515142),(541,12618144960200965808201),(543,15503982688),(550,1116972981668618372),(557,13171389646529085603860),(559,8744788132365145251892),(563,990909030104334388),(568,130870057134768111030018056),(569,114860939934234693262360653),(570,968384431541878919),(571,140204713099439),(573,122060220711062),(576,140202162593927),(578,38386973832963681350492182),(579,1711436585126035507),(580,3984960646211910934569),(584,11437553328486693134374),(585,9408879935014238273736),(587,13134545706772720951337),(589,38387453493361539474243616),(594,119688268305299409180672066),(595,1031441426817859781),(606,1139536614907257008),(608,1035942826683719814),(609,126457260597391),(612,123709823778973),(613,1032474032692810695355735900166),(616,130870057143776410199203876),(623,21103604058730494755186195042805252104),(624,1008927826794635420),(626,76170591758968490734878868),(628,123709353918621),(631,122408425186410819356295234),(638,140203236532443),(647,123709353599123),(649,1139527817203261573),(657,140202833731744),(661,12544240881519320178708),(662,1581096),(670,11437553313092724973609),(673,2150175606465101724096830399414301),(675,117111747322013),(676,139103322153120),(678,1531277205459083332),(679,99135754568062822179741766),(687,16980386005),(688,123709756711072),(692,2109625644049759195789689912344598),(696,4095636594410358423596),(698,13208364209366676987945),(699,15101255878),(704,127008962355252),(709,15975348768584748933125),(711,47834460495901),(712,314474552969101674194794111049),(714,139102516814029),(717,720662261908209716),(718,3579060206902842753046),(719,1639370194458083372),(720,1648386740299874350),(723,125909249400884),(726,103374594950229797806350343),(727,127007486189744),(730,120960574963764),(740,140204712845519),(745,118211795779636),(746,1144045712428351662),(747,74961518311336082767323284),(752,1139527817807241268),(760,819740898450915381),(771,118208037281844),(775,564567156693471051242527760436),(780,139104865665236),(785,886396201694690895436865437737),(786,1860056471401119795),(795,8781663611061588770958),(796,118207835955252),(797,2040023),(799,1139534415213010996),(801,864791194482688053),(802,31133566403654604560670725),(803,123708950937735),(806,31133566376633007601950749),(810,38388006882169101574660118),(813,76473781926588440723759145),(814,140204511650014),(815,38387453524891682856165414),(816,7748326147773932134452),(818,115465919361883271307444302),(820,17114456257),(821,3481897),(822,120960709206068),(826,1823994134176776196),(827,3318039),(830,1878051627853185044),(831,11437553318590417379366),(832,31133308234815862091358230),(833,1108012517094449353),(834,15938450802129557405769),(835,3547445),(836,11806208971389616332832),(837,1000352269719158940293994381341),(839,1751958533056086060),(840,1769972931565568044),(841,123709823721629),(842,14647106643980540108804),(843,9335092958719869878472),(844,3173137230899041058820),(845,139649050722388),(846,16980476083),(848,14430027871),(849,31435871731117794429165575),(852,3318049),(853,7674777876553801015432),(854,136349979156614),(856,14905446628856175190060),(861,16644579382),(862,31133566511758590756855849),(863,3547433),(864,136902083084340),(865,14942340130748496445506),(866,1783483730447679532),(867,8302030245798761529416),(868,1819512527466643500),(869,1842030525603495980),(871,1148536116775346377),(873,125908847075461),(874,123709957972125),(875,120957017759891),(878,3137847),(880,10256777044790457065478),(881,3547447),(882,118210990080145),(883,136902620020800),(890,3547457),(891,609136020496080754006671147156),(893,12987079838376689066064),(895,76473671246123998466449449),(896,123709353992352),(897,314473646274736963220765335593),(898,14905446623357811671084),(902,3449161),(903,3481929),(904,14765236371),(908,14610298737421724516418),(911,3800421137435417001991),(912,140204712976577),(913,42207532655818064186526375102639046791),(916,3449173),(918,136349911851073),(923,1031448024021835924),(924,999917328803684502),(925,1117012568382734481),(928,136354543165644),(929,139103590449316),(933,12544222866021097775177),(934,3514721),(938,2039848),(940,126034501659974905484714052),(942,12987079838376689000521),(943,56494339984085082871243868794341441542),(944,139654687866934),(946,117112082342021),(950,1013427024684040328),(951,1040453574143393942),(960,2109625638609076444636702149255176),(964,250093207781356225953725227025),(965,8080633258976881049740),(966,139102919499976),(969,1139534415078768788),(970,127008694149255),(971,1139541562978214089),(972,136354073264332),(973,125909182521477),(974,96718751479049957876768785),(976,3416445),(981,1108012517093662759),(995,127008023060627),(1002,1013431976714698780),(1014,15101313169),(1016,1878069770868924493),(1018,11806353092076256960529),(1024,139104060350621),(1051,130857723043985),(1066,309517049676330112222436532270),(1071,17114833125),(1072,257520848017014461657402974216),(1084,127007486189734),(1091,16710983744),(1092,262470492295739760873408970758),(1100,115457101809195093984813111),(1104,15385147574503101579341),(1106,215421516141055859897210675204),(1108,1040445877025054856),(1110,136349240836228),(1112,139102919516317),(1113,905311496099233927),(1114,968371786755506323),(1134,257520848090887012944982867976),(1166,1950092727203282982),(1167,1720444885033271358),(1172,3416421),(1176,3383607),(1177,37783433354953239219109968),(1178,38388006945224996063715360),(1184,2576123542324171682469133957726216),(1185,138003474981012),(1186,1139540462862508180),(1189,1148539965200285846),(1191,3383679),(1194,524328),(1195,1067469668241670228),(1198,17114833116),(1203,29319919527919614859411478),(1204,3137889),(1209,2040039),(1212,3416405),(1213,29319919527918515348176916),(1214,29319919527919614859722784),(1215,29319845686888028522807328),(1216,1040449725517078678),(1219,426024),(1220,17114833132),(1222,14093884496543291547703),(1225,19647332212727234408218646),(1229,999885439275024526),(1231,136349441753140),(1232,16980418780),(1233,262470492037476332793191841836),(1235,135254628819094),(1236,3449175),(1237,38388006895683750760792096),(1240,112713432350856),(1241,3416373),(1244,16980222109),(1245,959377232085827729),(1258,3383655),(1259,4685909893919564873760),(1262,999917325514866823),(1263,17114603728),(1266,139102651064477),(1269,136903425425460),(1271,11437553318590417354790),(1272,257511175503540295367743766536),(1278,1724930340168548422),(1279,2892105),(1280,257520848017045989606123896840),(1281,257520848090832965900962103304),(1283,38387896201690914952200230),(1284,130855843782823),(1285,1396163717401862163),(1287,3449129),(1290,12987079838376621506589),(1291,1396149973036736550),(1292,314470321470415540720478142508),(1293,38387896215219308503482400),(1294,628940642424331266672850813070),(1295,2695479),(1308,12544240884268099321929),(1310,567044848352607465658708041748),(1311,9408839379524223475862),(1314,14905446628855839596585),(1316,37783433354950489835978772),(1318,139103590695076),(1321,1720444882952634419),(1325,1148553160883396798),(1328,1031448573777313925),(1337,7748434238013413949587),(1338,117110270566547),(1344,2576128490155799620174094440783916),(1353,8117346603139205333137),(1366,123709957988512),(1367,123709488234656),(1368,123709488226464),(1374,16980590821),(1381,140200685994144),(1385,125909249663177),(1389,1720444885033402430),(1391,1130533264211607716),(1400,1148557009845133518),(1401,136354408882380),(1408,136353871487108),(1409,14094708658021262041135),(1413,37480722203628425615786028),(1418,1396214294936739878),(1421,13208337187768711176199),(1427,140203236507838),(1430,108312969494662),(1431,10920940888539839766533),(1436,17114833069),(1437,932341890627543180),(1438,127008023109777),(1447,1139547059999326365),(1450,12987070831177568362525),(1451,1117010918779699332),(1452,31133566412661804285370376),(1453,1022632168259496368033604354070),(1455,4686022490505305563183),(1459,1040449725382860936),(1460,136354073288905),(1461,8412674679794329354372),(1462,16980418747),(1466,2941239),(1467,4685896367176019271718),(1471,9335115473968623616156),(1473,936861435924906117),(1480,114362699792517),(1481,13023869716791220813832),(1486,38387896273767753061204000),(1489,140204712829133),(1491,2089209),(1493,1067478469435760772),(1500,123708951306400),(1501,1139534415078654100),(1507,16980345005),(1512,129757876101284),(1513,129757876101316),(1515,15200585535083281694728),(1518,4612122917624860639254),(1528,1148544913740783817),(1530,17114521813),(1536,67),(1544,1139548160517644445),(1554,1013431976714674336),(1556,11437553318590417354774),(1567,119687567288493311217205314),(1576,124807321968794),(1581,139103724937380),(1582,1950088878576943126),(1584,1108016365720846471),(1587,14093884496543895789647),(1589,12986944727637813633041),(1590,11437445230550093045801),(1591,89767428043307229095829545),(1593,38387195256937462955900969),(1595,12544348975607361216585),(1601,124826276812127629019258942),(1602,138555108630581),(1605,107598235323386772274356229),(1606,14020088513050138288205),(1609,262474118076930293647676858374),(1611,86321596080263),(1614,720662262378037341),(1619,15385039471619370270793),(1623,8302030241949530955840),(1625,14093884496544365289527),(1627,10920940892388331790341),(1631,140203236565158),(1643,123705863176220),(1644,7010550964266418225297),(1646,140204712927389),(1647,126034354081518715711144013),(1650,136349911359541),(1655,16644235396),(1656,1108012517094318255),(1657,1117016417478754461),(1661,140204377366732),(1665,255044968012293734397450125334),(1678,125907840344228),(1684,1117016417277452492),(1687,136354543141024),(1689,936859236566106183),(1693,1139547060267884750),(1694,1117024113858846924)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4419cc2e11221 0x4841c340118fbe 0x8d40de831d0012 0x2b7c2ef85d503fa) (w 0xf6c1eb85f30bfa 0x268455e8b7f09c2 0x23dc19c832b0b46 0x4422789550682)) (q (w 0x222c45f87df0c9e 0x244a004c90110e2 0x2442008c00917ea 0x30447b82e110be) (w 0x4446880d112aa 0x1f7c48080091226 0xdbc03d400990e2 0xdf41e440118882))) (q (q (w 0x1e3406e801100f7 0x3d447b401191a2 0x4422780d105ba 0x4644588bf0fbe) (w 0x28c06e80eb0171 0x4419c40b98882 0x263ef800912aa 0x22008c36f178d)) (q (w 0xf2a004c88b053a 0x33944458009000a 0x34ec0c08ab0800b 0xdcc1b74009821e) (w 0x1409288f7032a 0x38447b40dd90e2 0x37446880d10252 0x244c44580050fbe)))) (q (q (q (w 0xce44aa88711202 0x376445829d0fbe 0x30447b80e10671 0x21c45fa88d101a2) (w 0x222c4aa80dd053a 0x34648080050fbe 0x76468e807703ad 0x34667280d080ef)) (q (w 0x26045b4832716cd 0x1f1c30b810d134e 0x1600280d101bb 0x1d72068c2d51115) (w 0x672075cc6712d2 0x2bcc3cc85f30bfa 0x22c419585a3157a 0x72c1da40f59372))) (q (q (w 0x67c33582810236 0x15f436d86df12f2 0xa2c1068708821f 0x19442778333027e) (w 0x48620980610afa 0x48446e83cd1265 0x18842be80610826 0x2bcc0d787988243)) (q (w 0xc1c0c68278832b 0xf2403380830986 0x13643cc8af30eca 0x43403f812b098e) (w 0x6360c480e70882 0x2bcc49a83c30b3d 0x4840b9810909d6 0x1b2434786a70eea))))) (q (q (q (q (w 0x31b417282f10d22 0xb7c5af80eb021e 0x43407a89110c42 0x4ec48388ab0002) (w 0xd0447b81c90312 0x2554480818d11a2 0x222c002829d10e2 0x112413b4109917e)) (q (w 0x4241db410f8dee 0x742084c0051116 0xbb433f80cb0606 0xc4c14481e08243) (w 0xd8c23884ca831b 0x28043a8874906d2 0x104c123817118d6 0x21c20cec57d00c2))) (q (q (w 0x1f0c002818d012e 0x25e0008907033a 0x1ac57981310861 0x4ac26c827b00ea) (w 0x5d4086807f053e 0x1ae189800501ce 0x1d2437189790241 0x22c40a985290ea2)) (q (w 0x21c416a89110072 0x11ac03588d1053e 0x22fc00289070002 0x144f28c8480d7) (w 0x234404b8c848243 0x2404489806b0242 0x1e62035c109117e 0x17244588477056e)))) (q (q (q (w 0x145c51f8c850c26 0x25e0028175021a 0x1ae475806b0212 0x1b409380e31159) (w 0x2d5c03b88f680db 0x36446883890252 0x43405f80c501ce 0x255414e88711226)) (q (w 0x1444581891202 0x15ec26f40e380d6 0x2bcc56988f70356 0x4c445a809f0c06) (w 0x11d409588ad00ae 0xdcc05f80e30586 0x7240c48913021a 0x14445829d10e2))) (q (q (w 0x734480806b12aa 0x2d5a04fc0051116 0x2fc06c83891362 0x140ba810d032e) (w 0x23dc2d181fa81c7 0x20414f80e28213 0x116c24b40818626 0x4741cf84330662)) (q (w 0x31406c86ad0712 0x1dc03688f70256 0x2fc4688b690f32 0x5d41b98019134e) (w 0x186c08880050002 0x27c040818d10e2 0x65a00cc90100d6 0x43424080510d5a)))))) (q (q (q (q (q (w 0x204189800502ea 0x6600c806b013e 0x62028c4d501a5 0x2444068800501ee) (w 0x1400c818b00a2 0x2c0c01f8c928033 0x253c18c82c513de 0x1d443a386f50dc6)) (q (w 0xb4416381530a52 0xb5448889a70072 0x241c000891305da 0x9a430b855d000a) (w 0xa7c43888bf12aa 0x23ac4aa80970032 0xd543e14039821a 0x1e6447b8b3d0356))) (q (q (w 0x44dc88b101ea 0xfe0868019000a 0x1ed40f3804115b5 0x1b7c37184f50cd6) (w 0xa0c1f38303140e 0x19042cb855b0346 0x26cc3d080cf059e 0x106310826905be)) (q (w 0x1ebc50b87ab15b5 0x157429f80410db6 0x14608681948083 0xf0c0fa84ef1265) (w 0xbcc17886c900a2 0x23dc05d804105ca 0x11ac03084130f12 0x6430b89071156)))) (q (q (q (w 0x140ba88eb117e 0x188401c82df11a2 0x5e2020c0011222 0x8740d980890d5a) (w 0x2bcc3cc8051088e 0x279401f88d080d7 0x7fc039403f800a 0x185c4d3844100fe)) (q (w 0x2ac356815880db 0xfd4215808b00ca 0x98c054806b04c2 0x1ae0868175167a) (w 0x1b403580410f85 0x244c14e8871007e 0x22fc00c8005039a 0xfe086803911d6))) (q (q (w 0xcc4397801508b9 0x68c4898bd30646 0x316c0ea85a310e2 0x11ac47b869703b6) (w 0x5d401c80190002 0x234431e803f1116 0x56475800513ca 0x11ac2bf83df0085)) (q (w 0x23ac45f80390002 0x144f288d1002a 0x222c642803f1116 0xdf46794001807e) (w 0x6400280910aee 0x37400c40018002 0xa8443240018002 0x2abc0db8306800b))))) (q (q (q (q (w 0x281a00ac1810aee 0x240a00cc1c50bca 0x18ec000403985aa 0x178c2ca8d3c8003) (w 0xe5a01fc78d0bb6 0x792020cba319f6 0x10e30a830d0daa 0xfa020c4db0081)) (q (w 0x2c9a01fc32b0b46 0x1ae180823f19f6 0xd942be81c90031 0x1084355401984d2) (w 0x18640c1821d0022 0x8045eb401184c6 0x104c03083650afa 0x1ce549821c80db))) (q (q (w 0x280a03bc9fd0ca5 0x8da040c3650afa 0x22e5e382cd043a 0xb9408980191201) (w 0x440c184210052 0x5fc489800111be 0x23dc2bf80c68023 0x1f0c0b68751007e)) (q (w 0x1f7c045836f0022 0x2344279890705fe 0x21c40bf88bf016a 0x237c4898955053a) (w 0x26a008c88b0002 0x1e64047802999de 0x2a041f4851b0bae 0x244c48388ab05ca)))) (q (q (q (w 0x941c9403f82aa 0x6a414183610816 0x1a1c38689a300be 0x1ed43d881c306a6) (w 0x195448f8a0701f6 0x127425084b1007e 0x9a427989071156 0x101c16f82cf0c42)) (q (w 0x234417087df01ce 0x244c28e88bf016a 0x1d1a012c00111be 0x13cc20986fb04ca) (w 0x16742b88b9c807f 0x1b24354803f02e6 0x1a0432a890105e6 0x188427988bf120e))) (q (q (w 0x25a4332403f9226 0x13cc209806d0df6 0x19439182048117 0x22c3e180730112) (w 0x1e1433a801d0026 0x241c45586cb0d92 0x2344073817f0a3a 0x22fc14e8871016a)) (q (w 0x14f2039c91311be 0x26a047c3850dba 0xfa428d85d7043a 0x5540a7813300e6) (w 0x39c203851d07a2 0x21c405a88d102fe 0x244c46f88bf053a 0x241c3648675003a))))))) (q (q (q (q (q (q (w 0x8740af40739156 0x2cec0448099028e 0xfa404587c304c6 0x1b2c3c280730206) (w 0x3e407d80fd011e 0xb7c3ef8025007e 0x244431082e1059e 0x2d4468817f0022)) (q (w 0x241c4aa829d10e2 0x237c48988bf1116 0x19a457840118002 0x222c00089110c32) (w 0x87c14b40258022 0xfe275830106ee 0x9143e1806d1201 0x21c401f8acb065e))) (q (q (w 0x1f7c0c4852d053a 0x22fc008802505c2 0x46445800111be 0x2402012c17f1115) (w 0x8ec1b38c731152 0x23dc19d831d0036 0x18641cd841901c2 0x1934480401b8002)) (q (w 0x6c172831b0b5e 0x23dc00086190736 0x222c008891101c2 0x1aec01283c11226) (w 0x430c82ff0fbe 0x21c200dc88b1222 0x8cc2cb89010912 0xf0400d89890e42)))) (q (q (q (w 0x1864070839b11ee 0x4444580011222 0x188c5ba82168037 0x1ed40e08c5c804b) (w 0x94480866510f2 0x45a01fc3e904d2 0x17e430182190d06 0x1114061814b0446)) (q (w 0x3e409583670262 0x23dc2038799007e 0x62409280e70a8e 0x1a1c09e403f9226) (w 0x1a54397841103ea 0xeac15f897b1492 0x56c0e381730852 0xfc4688435095a))) (q (q (w 0x18f4008888b1156 0x188427982e10fbe 0x1b2c3c286c504d2 0x255404786c90d52) (w 0xb7c00088df1226 0x1aec00d82cf120e 0x40c128403f9116 0x6240738acb0cd2)) (q (w 0x33ec56988f680e7 0x314448082210292 0x974129821f0266 0x2b2c1bb830100d6) (w 0x193c00088df120e 0x62414e88710a5a 0xfc03988d11116 0x4400d82e10fbe))))) (q (q (q (q (w 0x90464940119116 0x1b8c64183190cfe 0x78c3a887470dea 0x1d409787c302e2) (w 0xb4416383d1080e 0x121407e82ed09e6 0x244430c80e709b6 0x22fc16987df02ea)) (q (w 0x4400088df120e 0xa2418981e11226 0x7dc3ef401b8022 0x244430c801b05a6) (w 0x4416a80010022 0x20201fc06f0037 0x42035c0610826 0x1c4226406f85a6))) (q (q (w 0x1ce26d82fc80e3 0x5c40f182470141 0x1f0c04280610826 0x13cc0ba80b702aa) (w 0x22fc00d88711226 0x39c26d88df007e 0x4416a89110c32 0x20603787df0002)) (q (w 0xbea035c17100d5 0x1cc03882550612 0x5d41e8814f0266 0x186407384db0216) (w 0x204480806b0f86 0x1bc3ef82d51222 0x4428e88bf007e 0x446f891309e6)))) (q (q (q (w 0x4aa01fc01b10e2 0x29d4073807386ce 0xc3c0ba810b11a2 0x446f806f0fbe) (w 0x4401f801b10e2 0xfe02086188037 0xfc48882d50021 0x403787df0036)) (q (w 0x6e18788d08023 0x34a201fc5cd07d5 0x6044ef87010ac2 0x25542af817a8083) (w 0x14ba037c01111d6 0xbc3a0878b1a52 0x13a4267818b00aa 0x143c03a402f81ce))) (q (q (w 0x23ac0178cef0eda 0x6c03787df0022 0xbe4aa800111be 0x1e0202ac6950949) (w 0x1d04194406f86ca 0x4447581910e02 0x440c088ea80eb 0xbc03a81e08103)) (q (w 0x115421d8888805f 0xd9421a82f90282 0x33cc3a0831680eb 0x18640c58d2f09a6) (w 0x4447582e10fbe 0x237c01788d10042 0x15f4037402f8002 0x184123890100df)))))) (q (q (q (q (q (w 0x14cc3e184fd0812 0xce28581850066 0x163c46885490671 0x446f801111d6) (w 0x3212040c7df0102 0xa74445818b0a92 0xbc00888eb0102 0x222c00088df0036)) (q (w 0x10a008c02f053a 0xb4c182401b8a16 0xab4447402f8022 0x20615688828087) (w 0x21f2042c12511f1 0x2ab40074089855a 0x22e3808561065a 0x246461812511f5))) (q (q (w 0x1da04bc5a31001 0x1de27c85b906d6 0x92a04dc7550021 0x31cc10782f105e6) (w 0x221c036848907c2 0x82c2798011060a 0x4415682070002 0x8441ab81bc80db)) (q (w 0x168c2fa85550aa6 0x444b9833d0c3a 0xbc412c82b2813f 0xb7c00c808f08e6) (w 0x1d1c04f86210b22 0xa8442e82010f3e 0x3004156806d0102 0x10c27983050afa)))) (q (q (q (w 0x224000820b0022 0x2eaa00cc09b0022 0x4ac4a284690056 0x4e404b84db02ea) (w 0x121416980f90fba 0x641c582a110da 0x444b980010416 0x4400c89730072)) (q (w 0x21cc26d804c8057 0x1ac17483130c86 0xa84000820b09e6 0x26c01582d50022) (w 0xba4002402b8032 0x4401589731196 0x410580190136 0x15542fa861c8057))) (q (q (w 0x21d40b188fb0b46 0x410589150542 0x4434d8973120a 0x6404d802b05aa) (w 0x4200cc011174e 0xb4c3f1402b974e 0x10c461891503ee 0x44000820b09e6)) (q (w 0x13637f861c8073 0xab4182833d0562 0x7dc3ee406b8022 0x25cc45e8903005e) (w 0x136c3ed402f8022 0x187c1698abd0c92 0x6404882ed140e 0x13404d81c904d2))))) (q (q (q (q (w 0xe4008806b005e 0x1f1201cc0190136 0x91c07c87e11376 0x214639848505a6) (w 0xbc01c88c1122a 0x26c000820b00d6 0x7dc2f8402f8032 0xab410382a110c6)) (q (w 0x7cc0088019005e 0x1a52017c011005e 0x46c125802500ba 0x122410481eb059e) (w 0x31bc04781ab0af6 0x10c15881c918e6 0x82c6008887060a 0xb5400882ad0002))) (q (q (w 0x25cc150886c804b 0x9416a83428073 0x26c00c8011005e 0x20da012c011174e) (w 0x19644ab87c10b6e 0x1bb43da865b0f3a 0x234c49886e30c3e 0xbb416a89ef140e)) (q (w 0x410588d509e6 0x232c00281c904d2 0x22dc5d3801112e6 0xab404d802510fa) (w 0x22a00cc0110032 0x400c83490302 0x63c16a800a804b 0x944658089000a)))) (q (q (q (w 0x444b980190692 0x153c1c740058002 0xd9421a870b0e66 0x30fc26886848017) (w 0xafc3a5811b0502 0xec34a800b12f2 0x4444383050afa 0x10d412480211802)) (q (w 0x26c13480010416 0x82c01082d5000a 0x42005c0050002 0x4200cc00b0686) (w 0x42012c00b0072 0xd94066800b0ec2 0x82c0028019004a 0xee2005c02b0002))) (q (q (w 0xc5a00cc4c90332 0x57400c8caf0a12 0x1f4430e85f30bee 0x113c17082ad19ae) (w 0x82c0028021000e 0x44000800b0692 0x2e187820a800f 0x1e0008005000e)) (q (w 0x1b2c214877d0231 0xb7c50382f10d8a 0x1c7c5af87550392 0x10c134862109e6) (w 0xc141508ba710ba 0xab421a8c01110e 0x840a884ad0022 0x6600280010416)))))))) (q (q (q (q (q (q (q (w 0x6400280010015 0x304214811a8017 0x3004134808f038e 0xc14443800b086a) (w 0x4400280210136 0x4105815109e6 0x4415682a110ba 0x640a482068033)) (q (w 0x8444383050136 0x82c00882ad000a 0x8416a800b0002 0x2e000820b000a) (w 0x335c3498bb9195d 0x8437382e10fa2 0xab4000820b000a 0xb540058011000e))) (q (q (w 0x410580050042 0xdc41bd87068003 0x13bc19a86c2800b 0x1e0b783c7142a) (w 0xad2005c4d707c9 0x4a008cbf10b9a 0x12c41d04019812a 0xae190865c804b)) (q (w 0xaa00ac3110029 0xae1df841d0a0e 0x7ba017c4410edd 0x14c201cc10d06e6) (w 0x60428585230d8e 0x1c04291800e8087 0xe2026c1810ac2 0x1ae29f861715a6)))) (q (q (q (w 0x1b65dd84a70f25 0x206203839d001d 0x261a042c0650025 0x41c00940898002) (w 0x22e30b80a306fa 0x264c4a0805b0201 0xf3c33b85dd0476 0x86c176857d0392)) (q (w 0x22b40588137040a 0x5bc5ab80670982 0x240445f890708d6 0xff42fc81b91116) (w 0x244c580887103fe 0x168c42f863b0fbe 0xfe409282a301da 0x2c045808913ca))) (q (q (w 0x422082bb0cda 0x431d863f11d6 0x18ec58081ff0c36 0x110433682bb0016) (w 0x3042033c00105c6 0x22fa045c00108be 0x2cb2047c0010552 0x37c2f985c718c2)) (q (w 0x304426d827f02ea 0x1bd417740918002 0xb5c16487510ae2 0x2c24d852507d2) (w 0xe3204bc16f093a 0x12cc25182d70592 0x18cc50d8799040a 0x25c325861f0c62))))) (q (q (q (q (w 0xd4404887df02de 0x14fc2c08c5b17a6 0x168c2798c011202 0x23c17482f705da) (w 0x23e0008089024a 0xa6a048c0010551 0xa6c438409b8002 0x4048808f013f)) (q (w 0x23c04881d2811f 0x22c323408f8416 0x1e4c4a186d306b2 0xd24266806d1776) (w 0x1b600080ed011e 0x19c03686c11115 0x19e00082a305c6 0x3cc2f08605050d))) (q (q (w 0xecc0ff406d8002 0x110433680ed0206 0x29c39c408b8002 0x40c04585510bb2) (w 0xae42db82db0fbe 0x2e448081c90afa 0x49431088bf1602 0xaec2e9866d05da)) (q (w 0x224105800100ce 0x4109408b9116 0xeb41fa873a811f 0x266c50e80b3026a) (w 0x6ec01a40a182fa 0x327424340358002 0xd2c2cb813313de 0x6d41c085d904aa)))) (q (q (q (w 0xa240408421080a 0x19c32782890142 0xd4009809502fa 0x4076808f00e2) (w 0xba45aa89010fbe 0x3e437187a10e9a 0x1ebc3d988bf0f86 0x226412f86550f6a)) (q (w 0x19c09284f305da 0x6041ae40359116 0x1cdc12b800f083a 0x401a815101da) (w 0x415180890116 0xe8c1fa841a806b 0xb4047801300ca 0x5d4076826b001a))) (q (q (w 0x92032c0010556 0x17742cb8641057a 0x77430f82270436 0x170c1f483f307f6) (w 0x32fc02981610c22 0x16040018493051a 0x2c044a540258002 0x11041fc82bb0092)) (q (w 0x1ba024c0010416 0x104c037c061048e 0x22e498828e8103 0x2043e180650e59) (w 0x4151888b1226 0x40dd8a608147 0x22b404784e4814f 0xeec2fe80a719de)))))) (q (q (q (q (q (w 0x584308849307f6 0x240429f828d00a6 0xa24033863d0146 0xd2448988bf01da) (w 0x104000812508d6 0xd404489130092 0xa440e18704806b 0xd404f4041852a)) (q (w 0x133c07f40358002 0x24401a40498002 0x17b42f78568806b 0xee1b281c90076) (w 0xe52029c93116b5 0x1ad402f81eb004e 0xecc01c40278e12 0x4a01cc0011a3a))) (q (q (w 0x6ec303817508ea 0xb6c3ef80e50072 0x33c36d40398002 0x99c30189ef0ab2) (w 0xd43208597050e 0x431084ad0a3a 0x9bc58d875e80cf 0xa5412d85ed0bde)) (q (w 0x27544a7872913de 0x1ea43cf87a50dc6 0x287c00f409f85da 0x22842f7843913de) (w 0x41998621033e 0x27bc3708294803f 0x4c01b801f0db6 0x7d40dd8677081e)))) (q (q (q (w 0xb6432080670d92 0x1c0c2dd809f0596 0x15040e4857d01d6 0x188417682db095a) (w 0x14200fc00105c6 0x9c42d2820519e2 0x185c29f80e517a2 0x14600085810176)) (q (w 0x1ebc57980cf0179 0x171c0258adb143a 0xe0c63085730b6e 0x185c02881bb0026) (w 0x39400f89010a7e 0x1f7c086860702ea 0x244c45f82ed05b6 0xe4468890710e2))) (q (q (w 0x1474001803505c6 0x7e00083130112 0x3940ba86070361 0x1a2a01cc001021a) (w 0xeb2025c16f000e 0x5f417e81df0836 0x9fa028c00101ca 0x1a5c18a85810b8e)) (q (w 0x19e00085a3006a 0x73c23f86390711 0x17d4300834f1602 0x45268d1d0e86) (w 0x1a840ec824c813f 0x27bc0f38a5300ae 0x1bc4498894f141e 0x1f0c3ce82470dda))))) (q (q (q (q (w 0xbb42a08109008a 0x27c0dd8b010346 0x41433040458002 0xe941c4824d0892) (w 0x168c03e842f03b2 0x17434c40a38002 0x27bc0f3826f00b2 0x1bc44c98931141e)) (q (w 0x1f0c3ce82470dda 0x1143ef816f0146 0x68c0dd82851602 0x1ac48081c9013e) (w 0x116000891305da 0x168c072869d050d 0x168c34e405d8002 0x1bd43a6804a80d7))) (q (q (w 0x1d24199867c813f 0x12bc345804b0d86 0x28e176816f13ae 0xdc05184cb0ddd) (w 0x31407480db0026 0xa1a01bc001095e 0x32c01b800100d6 0x241c02e87df02de)) (q (w 0x22fc01a88d105da 0x192c2f9810e806f 0x5c40d2405d830e 0x137457980a080d7) (w 0x4c02e8071012a 0x2c0414285a30c0e 0x1f0c00180370376 0x24040e4857d00d6)))) (q (q (q (w 0x244c17688bf00ce 0x176000831310e2 0x50c199840f07a5 0xb2436181150e92) (w 0xb5c02582ef0146 0x5bc4eb84af0d16 0x1c121406b85da 0x24c4507874d03d2)) (q (w 0x1ac37686f10de6 0x1743ef816f0196 0x7242be80370346 0x11403388bf1202) (w 0x241c438891305da 0x150400f863d11a2 0x7e0448003006a 0x1841238b9318d5))) (q (q (w 0x1c459d8378806f 0x4343038165010e 0x9c40c382550a2e 0x116396800101ca) (w 0x2c043968187021d 0x1f0c02281bb050a 0x1e445f857d006e 0xdfc25689010392)) (q (w 0x217c468887105c6 0x22401a801f0c26 0x1200fc8df0002 0xe62002c45d0192) (w 0x8200fc001003e 0x180c0dc404585ce 0xa202ec0010b4e 0xc2c0ba81a107ba))))))) (q (q (q (q (q (q (w 0xb6c01040298002 0x25f41b38d3280cf 0x1f0c0af81710262 0x6ec12a822b19de) (w 0x169468e83470bba 0x13ac2888cfb16d2 0xc2c10185cb0052 0x3940ba805d055e)) (q (w 0x12b421a80670fbe 0x401a88d10042 0xabc1858cd88053 0x33bc13981310372) (w 0x59464b800d0026 0x40ba80e504d6 0x1d243d08024801b 0x12b40408c6b1202))) (q (q (w 0x21c402289130042 0x11ac01a88d1120e 0x343964025917e 0x22401480250f86) (w 0x21c402289130042 0xe6400f803511a2 0x5dc1d1400d8002 0xe442aa401f8002)) (q (w 0xd44f540258aae 0x24400640298002 0xa1c36d8b14801b 0xd40188001004a) (w 0x1ae010820a8063 0x1e5443c8a0903b9 0x234203cc5c5083a 0xa1a014c0350052)))) (q (q (q (w 0x42cd40878002 0x29e00080f28147 0x9ca055c00101b5 0x40dd40b18002) (w 0x2d600085b48167 0x27aa05bc001133d 0x430340b98002 0x306000860e817f)) (q (w 0x352062c00104d5 0x445240c78002 0x33600084668193 0x3b2067c0010371) (w 0x401140d18002 0x34e00082e28047 0x39206ac0010b01 0x400b40d98002))) (q (q (w 0x36e00082a2802f 0x59206fc00101dd 0x41fc40e18002 0x2ac06782048003) (w 0xc7c5b6822d0162 0x18ec47584bd0f2e 0x33c00a88ea819f 0x84105863b0aba)) (q (w 0x56069800d0052 0x341a4863b11d5 0x222c05f872c819f 0x38e31d80db063e) (w 0x36409580a90109 0x24c413389ee810b 0x91c0f686b5010e 0x15c04187c30166))))) (q (q (q (q (w 0x2fc095808513ba 0x62c06c810d0a0a 0x1cb406d863b1116 0x15f406d888b0392) (w 0x20e31d80e3117e 0x20c48981450e59 0xd431d80e31116 0x20e06d863d0aba)) (q (w 0x180456980930145 0x4c05881310186 0x36402e88b30586 0x1763cd802d0316) (w 0x2cba049c0910e5a 0x12dc06b87130d7e 0x1d402b839508b2 0x3e407d812b023e))) (q (q (w 0x50417c846f0d46 0x15f41b282750076 0x7240488907117e 0x3640c582ed086a) (w 0x1a8c07d80748153 0x15f413a84bb0076 0x2a448388bf0fbe 0x72417680930122)) (q (w 0x244a049c20b086a 0x1f0a054c09106da 0x277c3f6840900de 0x24445f89130a16) (w 0x22e0e4808a80df 0x82c04980a900dd 0x5404480cf0106 0x24444540158052)))) (q (q (q (w 0x15200ac0db002a 0xbb40458075004e 0x10d40e4862100ee 0xec07d80fd06ca) (w 0x10fc47340278afa 0x812006c015001a 0xd406a80230b8e 0x82c5b6863b1202)) (q (w 0x8e06980210b46 0x269c07880b30525 0x185c05d810d0a0a 0xee0d18086806b) (w 0xd631d80351201 0xf64679812d0179 0x3640c580911202 0x33bc539801280ab))) (q (q (w 0x1be2fc85f701b2 0x62c0488cf31a5d 0xb4059803080eb 0x77424e822f02ce) (w 0x318429783ff0382 0x171428481930ade 0x240429f8075083a 0x21a016c18b0122)) (q (w 0xd2c1c0806f0166 0x18da018c5f901b2 0x14242e2809d0702 0x1b6c064829480eb) (w 0x740598025147a 0x1274018807500de 0x10742e285090a5e 0x17cc2fb815d00aa)))))) (q (q (q (q (q (w 0x188429f8003005a 0x62c09d891305da 0x2404044805d0056 0xd4105872d0122) (w 0x24400a80290046 0x36c048888b001a 0x340488870801b 0x5616589a2801b)) (q (w 0x222a006c09b0019 0x1a0c007402381b6 0x1b940348b6a804b 0x22c376879d0f86) (w 0x11ec480835f0af6 0x4345798089005e 0xbb422080d10002 0x3443888d111ee))) (q (q (w 0x302000c88b0416 0x23aa014c00d09b6 0x6c2000c09b0002 0xae08680bf01b2) (w 0x145404c83ad1439 0x2ac00c402d8842 0x1b9421780ad0582 0x8ec3e1817d00fa)) (q (w 0x21c417683190f3a 0x1a843124019821a 0x24c404589ef06be 0x24040e480190dda) (w 0x23ac43882ed01ba 0xac3ef40198112 0x2402015c16b02de 0x22400c857b01ba)))) (q (q (q (w 0x34475802b11ee 0x34c01e89aa8033 0x1d242f38ca68057 0x22c45a78050805f) (w 0x2152018c0bf00e2 0xb401880d304fa 0x16ec0d287c300e2 0xc14c81c90196)) (q (w 0xbb44eb88f7120e 0x5d405f810d10e2 0x4fa01ac00d0c9e 0xc92028c79d054e) (w 0x27c400e897900b6 0xc640e180130dde 0x28452282bd012a 0x13d436183af0596))) (q (q (w 0xac01e827d09d6 0x2404016803101a6 0x113c05f803500e2 0xbb44eb89070006) (w 0x1443e1817d021a 0x193c43888f7066e 0x337c361401d801a 0x14941e785e70e92)) (q (w 0x12bc17689d71436 0x337c37184908057 0x1c27787510e92 0x32c2dd802b079e) (w 0x1e17682990392 0xae50d802f0a49 0xf141e389ff0009 0xa943ac81a71616))))) (q (q (q (q (w 0x16257833712f2 0xb637787490095 0x13d401682db0009 0x1f7c25780070056) (w 0x241c00189d7003a 0x22447b887105da 0x4340424003801a 0x5ac0b787df017e)) (q (w 0x22402887c30006 0x3447b833710e2 0xc2bf80888007 0x6445f800d11ee) (w 0x26c44588eb0002 0x631d80db11be 0x82a001c1c90cbd 0x3447b40018002))) (q (q (w 0x21c0fe81be800b 0x1064003c3ef03ba 0xd34005887906ea 0x342fb85f908c6) (w 0x762d581be8033 0x34289880100da 0x110c1a280248057 0x9605a84690c02)) (q (w 0x10643018b91000d 0x2c43c83750d06 0x24040068019004a 0x17a448e8750800f) (w 0xb5c2a18a1b0a4a 0xc5bb85bb0b72 0x5bc17681c90af6 0x241c01587df000e)))) (q (q (q (w 0xe006828911ee 0x304404380df0039 0x136c01485fd0c0a 0x181401d4007801a) (w 0xcc42cb80cd0a96 0x187c2f283a70c96 0x1e0ba80068033 0xb4494857f0031)) (q (w 0x1ed404f87b28033 0x1f7c04b8019131a 0xc45f82e9000e 0x23dc48384f305da) (w 0x340008021016e 0x1e04d88708007 0x3004069888b0006 0x401088d10112))) (q (q (w 0x3e404780848007 0xbb43e18655030e 0x1f7c22780b704be 0x400384f305b6) (w 0xe00180891116 0x44688045000d 0x36c04880031116 0xc0a880008007)) (q (w 0x3404888f68003 0x34c31d80088007 0x309400740098002 0x2d64480807b19e6) (w 0x21402b87c3048e 0x36403180bf0256 0x4340c085050c76 0x18ec396857706be))))))))) (q (q (q (q (q (q (w 0x22400180090002 0x2431d80068013 0x18ec44540078416 0x1e003820b01b6) (w 0x13a004c5991919 0x30a414a8adb04da 0x661768931129e 0x105c14a856315b5)) (q (w 0x6fa00ec931129e 0x55406f8087042a 0x1862012c00d014e 0xa623580010abe) (w 0x124012c6050049 0xae0008181099e 0x1f7c06d82db1115 0xa4069802b005b))) (q (q (w 0xd9a015c0070112 0x894677812b0dae 0x3640c087d50e82 0x2862017c42d0fbe) (w 0x188400482d90596 0x22c236801c8013 0x24042bd80090f3e 0x13dc3ea8cf300f2)) (q (w 0xc32b8cb309d6 0xa406986211156 0x234406d888b05da 0x1c04488710056) (w 0x445f842d0fbe 0xcfc06480a48013 0xbc24e845508ae 0x1ebc371897905b2)))) (q (q (q (w 0x445f80090f6a 0x34c00188ab120e 0x36c44582ed0052 0x21c401588d1086a) (w 0x4a004c0070112 0x81404685d700ea 0x1c440a781550266 0x1a52009c0d90302)) (q (w 0x1afc00c81ed00be 0x127451c872f0e4a 0x7e411e81c30026 0x13dc38c82390436) (w 0xbb400086571966 0xfb413a857f0fbe 0x240400184350c42 0x36c4458009004e))) (q (q (w 0x241c438802b11a2 0x1c044802901a6 0x70c59740019156 0x31dc2d68015018e) (w 0x26a416c8a0b0a56 0x1ec437186bf12f2 0xfb400087b50f5e 0x241c004857f04ea)) (q (w 0x34c00186211156 0x36c44582ed0052 0x21c401588d1086a 0x34c16d80070112) (w 0x36c44580070052 0x9406040018136 0x604880008007 0x2ce41d8800b12b9))))) (q (q (q (q (w 0x26081807e800f 0x2e278840d1a05 0x244a004c6cf0011 0x24448940138002) (w 0x1c06940158002 0x2e44684019802a 0x237c00488be803b 0x6b402c86748013)) (q (w 0x1b8c0f481ed02d2 0x15d4029876b0d6a 0x1ac4348877f0b42 0x264c16582eb05b2) (w 0x91c48381c90af6 0x1ca012c0010112 0x29c07c8175011e 0x960b88024804f))) (q (q (w 0x9c01280650f85 0x107c2a3800f07d2 0x29c6008023117e 0x1600e80050012) (w 0xfbc0ee81f10451 0x2da4007803f06ea 0x240420f85470b86 0x29c31e8005117e)) (q (w 0xb4044800d003a 0x23ac00a801d0032 0x26c00a8ba710e2 0x10c00a836d000b) (w 0x1600e8015000a 0x31400f80af0835 0x1a24044400982ee 0x22400680028033)))) (q (q (q (w 0x961c581030007 0x28044bf81c102ad 0x91c2098061006e 0x9e044861102e2) (w 0x1464013849d0005 0x20448085c3004a 0x23dc438820b0afe 0x2e9c5fa87c311d6)) (q (w 0x2241c5806502ea 0x2e9c3964003801a 0x14001800701a6 0x8a001c09b002a) (w 0xe0018015174e 0x72002cba711a1 0x13400240038006 0x1cb2001c003002a))) (q (q (w 0x222c11889110072 0x1646f8013117e 0x268c2ba87f10ec5 0x845ee800b0b42) (w 0x600080890006 0x434a833f0c89 0xb2c15e86c50f0a 0x840b882d90032)) (q (w 0x7a000c0030112 0x31a003c07d085e 0x24a40b482bf1916 0x1bb4377893112f2) (w 0x14ec0e480470002 0x60018089086a 0x2e67781231705 0x5605183e30dad)))))) (q (q (q (q (q (w 0x5d406c800b0255 0x1d442c580c88017 0x10d40a6819b12ce 0xc0448021095a) (w 0x4417a800e8033 0x184417286b114b6 0xafc65b8694803b 0x24c44bc8a0f0082)) (q (w 0x1bbc37886c3187e 0x25fc18c84110dda 0x6427684f1003a 0xb6400089010b86) (w 0x1c3e1824702e2 0x22ac47b89070276 0xc0448021095a 0xc010872d001a))) (q (q (w 0x23ac002888b117e 0x2a000c01310e2 0x2da4007801506ce 0x1fd41728a5b0022) (w 0x1f0c0ba85c30c22 0xa42005c089000e 0x30fc2438695003a 0x151419f84ed09e2)) (q (w 0x1fc43a6854d029a 0x1bcc49889790f42 0xb6400586ed0dde 0x241c00387c302e2) (w 0x170c01084ad1156 0xc47b857b1202 0x4396800d0112 0x14010888b117e)))) (q (q (q (w 0xc009887111d6 0x22403088608003 0x3840388008800b 0x5c4002400781b2) (w 0x244425680070f86 0xcdc4458231017e 0xc00988f70afe 0x5ea002c089001a)) (q (w 0x222c00287df0462 0x447588df0026 0x5c00a8cfa800b 0xa003c17d000e) (w 0x1c3ef400980ce 0x1c3c09f87c30012 0x15fc002854d0e56 0x23dc4458001066e))) (q (q (w 0xc044801311d6 0xdb4000c09b001a 0x3a002c013117e 0x33741d486d5077a) (w 0x3400980010a06 0x2e12789108013 0x2c44580090e59 0xfda004c0130002)) (q (w 0x197435f85ff0076 0x1af451c89010e5e 0x1c01987c3093a 0x222c0c580d90a16) (w 0x237c21a88f70afe 0x4c43880050012 0x3400180890002 0x1cb400980010036))))) (w 0xc445800900d6 0xdb0122 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h30 h44 h58 h59 h64 h76 h79 h92 h108 h116 h120 h122 h128 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3996,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1064 85),(R u101 Z1998 101),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z187 76),Z4070,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u30 Z1305 30),(R Z2221 u108 108),Z3335⟩,⟨⟨(R (R Z534 u12 12) u15 15),(R Z4151 u60 60),(R (R Z534 u12 12) u15 15),(R (R Z534 u12 12) u15 15)⟩,(R u79 Z1589 79),Z2413,Z3642⟩,⟨(R u79 (R u76 Z810 76) 79),Z1810,(R (R Z2668 u56 56) u60 60),Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4018,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1133 21),(R u120 Z2047 120),(R u57 Z3106 57)⟩,⟨⟨Z379,Z4088,Z379,Z379⟩,(R u92 (R u76 Z1430 76) 92),Z2332,Z3441⟩,⟨(R u92 (R u76 Z597 76) 92),(R u37 (R u1 Z1666 1) 37),Z2439,Z3672⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1867 u116 116),(R Z2777 u56 56),Z3874⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4035,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1190,(R u121 Z2093 121),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4112,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1490 85),Z2358,Z3517⟩,⟨(R u30 Z683 30),Z1734,Z2541,Z3742⟩,⟨Z936,(R u101 (R Z1904 u69 69) 101),(R Z2830 u56 56),Z3907⟩⟩,⟨⟨⟨Z160,Z4052,Z160,Z160⟩,(R u120 Z1227 120),(R (R Z2164 u108 108) u122 122),(R Z3260 u128 128)⟩,⟨⟨Z492,Z4131,Z492,Z492⟩,(R u30 Z1519 30),Z2377,Z3578⟩,⟨(R u79 Z772 79),Z1770,Z2604,Z3784⟩,⟨Z989,(R u101 Z1939 101),(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4001,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1080 21),Z2011,(R u121 Z3026 121)⟩,⟨⟨Z287,Z4074,Z287,Z287⟩,Z1341,Z2299,Z3341⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4157 u60 60),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,(R u79 Z1596 79),(R u79 Z2417 79),Z3652⟩,⟨(R u76 Z815 76),Z1817,(R u37 (R u21 Z2716 21) 37),Z3833⟩⟩,⟨⟨⟨Z61,Z4022,Z61,Z61⟩,(R u85 Z1157 85),Z2052,(R u57 Z3118 57)⟩,⟨⟨Z401,Z4092,Z401,Z401⟩,(R u92 (R u76 Z1436 76) 92),Z2339,Z3473⟩,⟨(R u92 (R u76 Z608 76) 92),(R u101 (R u65 Z1692 65) 101),(R (R Z2461 u44 44) u64 64),Z3710⟩,⟨Z897,(R u37 Z1873 37),(R u120 Z2793 120),Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4039,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1205 u56 56),(R u121 Z2106 121),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨Z466,Z4116,Z466,Z466⟩,(R u30 Z1503 30),Z2365,Z3524⟩,⟨Z715,Z1751,(R Z2562 u58 58),Z3759⟩,⟨Z945,(R u37 Z1908 37),(R u120 Z2840 120),Z3942⟩⟩,⟨⟨⟨Z174,Z4056,Z174,Z174⟩,(R u57 Z1239 57),(R (R Z2169 u108 108) u122 122),Z3317⟩,⟨⟨(R u76 Z499 76),Z4135,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1557,Z2381,Z3610⟩,⟨(R u79 Z776 79),Z1775,(R Z2618 u59 59),Z3791⟩,⟨(R Z1011 u28 28),Z1958,(R u57 Z2925 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1103 85),Z2026,(R u121 Z3036 121)⟩,⟨⟨Z293,Z4079,Z293,Z293⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2313 101),Z3403⟩,⟨⟨(R u76 Z548 76),(R Z4165 u60 60),(R u76 Z548 76),(R u76 Z548 76)⟩,Z1601,(R u79 Z2424 79),Z3658⟩,⟨(R u76 Z822 76),(R Z1839 u44 44),(R u101 (R u85 Z2742 85) 101),Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4026,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1168 85),(R u120 Z2057 120),(R u121 Z3137 121)⟩,⟨⟨Z406,Z4100,Z406,Z406⟩,(R u92 Z1442 92),Z2343,Z3500⟩,⟨(R u79 Z645 79),Z1712,(R (R Z2484 u108 108) u128 128),Z3716⟩,⟨Z903,(R u101 Z1889 101),Z2797,Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4043,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1216,Z2122,Z3231⟩,⟨⟨Z478,(R Z4121 u60 60),Z478,Z478⟩,(R u30 Z1511 30),Z2369,Z3564⟩,⟨(R Z721 u94 94),Z1755,Z2586,Z3764⟩,⟨Z956,(R u37 Z1915 37),Z2851,Z3946⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4062 u60 60),(R u76 Z178 76),(R u76 Z178 76)⟩,(R u121 Z1268 121),(R (R Z2193 u44 44) u59 59),Z3322⟩,⟨⟨Z503,Z4141,Z503,Z503⟩,Z1566,Z2387,Z3616⟩,⟨Z797,Z1791,(R Z2643 u116 116),Z3799⟩,⟨(R u92 Z1020 92),(R u37 Z1970 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1112 85),(R u120 Z2043 120),(R u121 Z3040 121)⟩,⟨⟨(R u79 Z335 79),Z4083,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1393,(R u101 Z2322 101),Z3424⟩,⟨(R u79 Z556 79),(R (R Z1631 u28 28) u64 64),(R u79 Z2428 79),Z3665⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1844 u44 44),Z2770,Z3870⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4031 u60 60),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1180,(R u57 Z2074 57),(R u121 Z3150 121)⟩,⟨⟨(R u65 Z434 65),Z4105,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u30 (R u21 Z1456 21) 30),Z2347,Z3510⟩,⟨(R Z669 u69 69),Z1727,Z2488,Z3722⟩,⟨Z927,(R u101 Z1894 101),Z2823,Z3900⟩⟩,⟨⟨⟨Z147,Z4048,Z147,Z147⟩,(R u120 Z1221 120),(R (R Z2141 u44 44) u58 58),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u76 Z486 76),Z4125,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u30 Z1515 30),Z2373,Z3572⟩,⟨(R u79 Z765 79),Z1760,(R Z2592 u122 122),Z3776⟩,⟨Z981,(R u101 Z1934 101),(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3952⟩⟩,⟨⟨⟨Z183,Z4066,Z183,Z183⟩,Z1282,(R Z2217 u108 108),Z3327⟩,⟨⟨Z512,Z4146,Z512,Z512⟩,Z1583,Z2399,Z3632⟩,⟨(R u79 Z806 79),Z1800,Z2650,Z3813⟩,⟨(R u21 Z1044 21),(R u101 Z1988 101),(R u121 Z2938 121),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3997,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1066 85),(R u101 Z1999 101),(R u121 Z2943 121)⟩,⟨⟨Z190,Z4071,Z190,Z190⟩,(R (R Z1312 u28 28) u58 58),Z2222,Z3337⟩,⟨⟨(R (R Z537 u12 12) u15 15),Z4152,(R (R Z537 u12 12) u15 15),(R (R Z537 u12 12) u15 15)⟩,(R u79 Z1591 79),Z2414,Z3644⟩,⟨(R u79 Z811 79),Z1811,(R (R Z2669 u56 56) u60 60),Z3824⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4019,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1142 21),Z2048,(R u57 Z3111 57)⟩,⟨⟨Z392,Z4089,Z392,Z392⟩,(R u92 (R u76 Z1432 76) 92),Z2333,Z3446⟩,⟨(R u92 (R u76 Z599 76) 92),(R u37 (R u1 Z1672 1) 37),(R (R Z2456 u44 44) u64 64),Z3696⟩,⟨Z883,(R (R Z1868 u108 108) u116 116),(R u120 Z2790 120),Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1193,(R u121 Z2096 121),Z3192⟩,⟨⟨Z455,Z4113,Z455,Z455⟩,(R u85 Z1493 85),Z2359,Z3519⟩,⟨(R u30 Z688 30),Z1735,Z2551,Z3746⟩,⟨Z941,Z1905,(R u120 Z2837 120),(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4053,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u120 Z1228 120),(R (R Z2166 u108 108) u122 122),(R Z3261 u128 128)⟩,⟨⟨(R u76 Z496 76),Z4132,(R u76 Z496 76),(R u76 Z496 76)⟩,(R u30 Z1524 30),Z2378,Z3579⟩,⟨(R u79 Z773 79),Z1771,Z2613,Z3786⟩,⟨Z992,(R u101 Z1940 101),(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u30 (R u21 Z1081 21) 30),Z2016,(R u121 Z3027 121)⟩,⟨⟨Z288,(R Z4076 u60 60),Z288,Z288⟩,Z1353,(R u101 Z2304 101),Z3351⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4158,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,Z1597,(R u79 Z2418 79),Z3653⟩,⟨(R u76 Z816 76),Z1818,(R u37 (R u21 Z2719 21) 37),Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4023,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1158 85),(R u120 Z2053 120),(R u57 Z3124 57)⟩,⟨⟨Z403,(R Z4097 u60 60),Z403,Z403⟩,(R u92 (R u76 Z1437 76) 92),Z2340,Z3488⟩,⟨(R (R u76 Z613 76) u108 108),(R u101 (R u65 Z1698 65) 101),Z2463,Z3712⟩,⟨Z898,(R u37 Z1875 37),(R u120 Z2794 120),Z3880⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1206 u56 56),(R u121 Z2109 121),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨Z469,Z4117,Z469,Z469⟩,(R u30 Z1504 30),Z2366,Z3525⟩,⟨(R Z718 u94 94),Z1752,(R Z2563 u58 58),Z3760⟩,⟨Z946,(R u37 Z1910 37),(R u120 Z2841 120),Z3943⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4057,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u57 Z1245 57),Z2170,Z3318⟩,⟨⟨(R u76 Z500 76),(R Z4138 u60 60),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1558,Z2382,Z3613⟩,⟨Z777,Z1782,(R Z2619 u59 59),Z3792⟩,⟨(R Z1013 u28 28),(R u37 Z1959 37),(R u57 Z2926 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4011 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1106 85),Z2029,(R u121 Z3037 121)⟩,⟨⟨(R Z296 u69 69),Z4080,(R Z296 u69 69),(R Z296 u69 69)⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2316 101),Z3410⟩,⟨⟨(R u79 Z550 79),(R Z4166 u60 60),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1606,Z2425,Z3660⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1840 u44 44),(R u101 (R u85 Z2745 85) 101),Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4027,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1169 85),Z2064,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z408 1),Z4101,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1447,Z2344,Z3505⟩,⟨(R u79 Z647 79),Z1723,(R Z2485 u128 128),Z3718⟩,⟨Z906,(R u101 Z1890 101),Z2799,Z3885⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4044,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u120 Z1217 120),Z2135,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z479,Z4122,Z479,Z479⟩,(R u30 Z1512 30),Z2370,Z3568⟩,⟨(R Z722 u94 94),Z1756,(R (R Z2588 u116 116) u122 122),Z3769⟩,⟨Z959,Z1931,Z2852,Z3947⟩⟩,⟨⟨⟨Z180,Z4063,Z180,Z180⟩,(R u121 Z1271 121),(R (R Z2194 u44 44) u59 59),Z3323⟩,⟨⟨Z504,Z4142,Z504,Z504⟩,Z1571,Z2388,Z3618⟩,⟨(R (R Z798 u12 12) u15 15),Z1796,(R Z2644 u116 116),Z3800⟩,⟨Z1021,(R u101 Z1985 101),(R u121 Z2935 121),Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4015,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1129,Z2044,(R u121 Z3041 121)⟩,⟨⟨(R u79 Z343 79),Z4084,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u92 (R u76 Z1423 76) 92),Z2325,Z3427⟩,⟨(R u79 Z557 79),(R u92 Z1637 92),Z2429,Z3666⟩,⟨(R u85 (R u65 Z862 65) 85),Z1845,Z2771,Z3871⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4032,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1182,(R u57 Z2076 57),Z3155⟩,⟨⟨(R u65 Z440 65),Z4106,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1484 85),Z2348,Z3512⟩,⟨Z671,Z1728,(R u57 Z2490 57),Z3724⟩,⟨Z929,(R u101 Z1895 101),Z2824,Z3901⟩⟩,⟨⟨⟨Z151,Z4049,Z151,Z151⟩,Z1222,(R Z2142 u58 58),(R Z3237 u59 59)⟩,⟨⟨(R u76 Z488 76),Z4126,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u30 Z1516 30),Z2374,Z3574⟩,⟨(R u79 Z767 79),Z1761,(R (R Z2593 u116 116) u122 122),Z3780⟩,⟨Z982,(R u101 Z1936 101),(R (R u120 (R Z2907 u116 116) 120) u128 128),Z3953⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4067,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1288,(R Z2218 u108 108),Z3328⟩,⟨⟨Z528,Z4147,Z528,Z528⟩,Z1586,Z2409,Z3635⟩,⟨(R u79 Z807 79),Z1801,Z2651,Z3816⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1995 101),(R u121 Z2939 121),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3998,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨⟨Z247,Z4072,Z247,Z247⟩,(R u92 Z1328 92),Z2276,Z3338⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4153,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,Z1592,(R u79 Z2415 79),Z3649⟩,⟨(R u79 Z812 79),Z1813,(R (R Z2672 u56 56) u60 60),Z3825⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1144 21),(R u120 Z2049 120),(R u57 Z3112 57)⟩,⟨⟨Z395,Z4090,Z395,Z395⟩,(R u92 (R u76 Z1434 76) 92),Z2335,Z3449⟩,⟨(R u92 (R u76 Z603 76) 92),(R u37 (R u1 Z1677 1) 37),(R (R Z2458 u44 44) u64 64),Z3707⟩,⟨Z894,(R (R Z1869 u108 108) u116 116),(R u120 Z2791 120),Z3876⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4037,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1194,(R u121 Z2100 121),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z459,Z4114,Z459,Z459⟩,(R Z1496 u94 94),Z2361,Z3521⟩,⟨Z702,Z1749,Z2553,Z3756⟩,⟨Z943,(R u37 Z1906 37),(R u120 Z2838 120),Z3916⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4054,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1229,(R (R Z2167 u108 108) u122 122),(R Z3262 u128 128)⟩,⟨⟨(R u76 Z497 76),Z4133,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1553,Z2379,Z3598⟩,⟨(R u79 Z774 79),Z1773,(R Z2615 u59 59),Z3787⟩,⟨Z995,(R u101 Z1941 101),(R u57 Z2923 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4003,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1083 21),Z2020,(R u121 Z3028 121)⟩,⟨⟨Z290,Z4077,Z290,Z290⟩,Z1358,(R u101 Z2310 101),Z3399⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4160,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,(R u79 Z1598 79),Z2420,Z3654⟩,⟨Z817,Z1822,(R u37 (R u21 Z2720 21) 37),Z3840⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4024,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1159 85),(R u120 Z2054 120),Z3129⟩,⟨⟨Z404,(R Z4098 u60 60),Z404,Z404⟩,(R u92 (R u76 Z1439 76) 92),Z2341,Z3491⟩,⟨Z618,(R u101 (R u65 Z1703 65) 101),(R (R Z2482 u108 108) u128 128),Z3713⟩,⟨Z899,(R u37 Z1879 37),(R u120 Z2795 120),Z3881⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4041,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1214,Z2112,(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z476,Z4118,Z476,Z476⟩,(R u30 Z1506 30),Z2367,Z3545⟩,⟨Z719,Z1753,(R Z2565 u58 58),Z3762⟩,⟨Z953,(R u37 Z1911 37),Z2849,Z3944⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4058,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u57 Z1248 57),Z2188,Z3319⟩,⟨⟨(R u76 Z501 76),Z4139,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1560,Z2383,Z3614⟩,⟨Z792,Z1785,(R Z2641 u116 116),Z3793⟩,⟨(R Z1014 u28 28),(R u37 Z1960 37),(R u57 Z2927 57),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4012 u60 60),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1108 85),(R Z2034 u56 56),(R u121 Z3038 121)⟩,⟨⟨(R u79 Z331 79),Z4081,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2317 101),Z3412⟩,⟨⟨(R u79 Z551 79),Z4167,(R u79 Z551 79),(R u79 Z551 79)⟩,(R u30 Z1608 30),(R u79 Z2426 79),Z3661⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1842 u44 44),(R u101 (R u85 Z2746 85) 101),Z3866⟩⟩,⟨⟨⟨Z87,Z4028,Z87,Z87⟩,(R u85 Z1170 85),(R u57 Z2067 57),(R u121 Z3143 121)⟩,⟨⟨(R u1 Z411 1),Z4102,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u30 (R u21 Z1449 21) 30),Z2345,Z3508⟩,⟨(R u79 Z648 79),Z1724,(R (R Z2486 u108 108) u128 128),Z3719⟩,⟨Z922,(R u101 Z1891 101),Z2804,Z3886⟩⟩,⟨⟨⟨Z139,Z4045,Z139,Z139⟩,(R u120 Z1218 120),(R (R Z2138 u44 44) u58 58),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z480 u12 12),Z4123,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u30 Z1513 30),Z2371,Z3569⟩,⟨(R Z723 u94 94),Z1757,(R (R Z2589 u116 116) u122 122),Z3774⟩,⟨Z972,(R u101 Z1932 101),Z2858,Z3948⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4064,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u121 Z1277 121),(R (R Z2195 u44 44) u59 59),Z3325⟩,⟨⟨Z505,Z4143,Z505,Z505⟩,(R Z1577 u15 15),Z2390,Z3619⟩,⟨(R u79 (R u76 Z804 76) 79),Z1797,(R Z2645 u116 116),Z3810⟩,⟨(R u92 Z1032 92),(R u101 Z1986 101),(R u121 Z2936 121),Z3989⟩⟩⟩,⟨⟨⟨⟨Z35,Z4016,Z35,Z35⟩,(R u21 Z1130 21),(R u120 Z2045 120),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u128 128)⟩,⟨⟨(R u79 Z344 79),Z4085,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u92 (R u76 Z1426 76) 92),Z2329,Z3428⟩,⟨Z558,(R (R Z1656 u94 94) u128 128),Z2435,Z3668⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1865 u108 108) u116 116),(R Z2775 u56 56),Z3872⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4033,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1187,(R u57 Z2080 57),Z3158⟩,⟨⟨(R u65 Z446 65),Z4107,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1487 85),Z2353,Z3514⟩,⟨(R u30 Z677 30),Z1729,Z2511,Z3735⟩,⟨Z930,(R u101 Z1896 101),Z2826,Z3902⟩⟩,⟨⟨⟨Z153,Z4050,Z153,Z153⟩,(R u120 Z1223 120),(R (R Z2143 u44 44) u58 58),(R Z3258 u128 128)⟩,⟨⟨(R u76 Z489 76),Z4128,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u30 Z1517 30),Z2375,Z3575⟩,⟨(R u79 Z769 79),Z1763,Z2594,Z3782⟩,⟨Z983,(R u101 Z1937 101),(R u120 (R Z2908 u116 116) 120),Z3954⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4068,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u30 Z1294 30),(R Z2219 u108 108),Z3331⟩,⟨⟨Z532,Z4148,Z532,Z532⟩,(R u79 Z1587 79),Z2411,Z3637⟩,⟨(R u79 (R u76 Z808 76) 79),Z1808,Z2657,Z3817⟩,⟨(R u85 Z1060 85),(R u101 Z1996 101),(R u121 Z2940 121),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3999,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u30 (R u21 Z1078 21) 30),Z2009,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z284,Z4073,Z284,Z284⟩,(R (R Z1339 u94 94) u122 122),(R u37 Z2284 37),Z3339⟩,⟨⟨(R u76 Z542 76),(R Z4156 u60 60),(R u76 Z542 76),(R u76 Z542 76)⟩,(R u79 Z1595 79),Z2416,Z3651⟩,⟨(R u76 Z814 76),Z1814,(R u37 (R u21 Z2710 21) 37),Z3830⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4021,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1156 85),(R u120 Z2051 120),(R u57 Z3117 57)⟩,⟨⟨Z400,Z4091,Z400,Z400⟩,(R u92 Z1435 92),Z2336,Z3470⟩,⟨(R u92 (R u76 Z605 76) 92),(R u37 (R u1 Z1678 1) 37),(R (R Z2460 u44 44) u64 64),Z3708⟩,⟨Z896,(R (R Z1870 u108 108) u116 116),(R u120 Z2792 120),Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4038,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1199,(R u121 Z2102 121),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨Z465,Z4115,Z465,Z465⟩,(R u30 Z1501 30),Z2362,Z3522⟩,⟨Z706,Z1750,Z2557,Z3758⟩,⟨Z944,(R u37 Z1907 37),(R u120 Z2839 120),Z3941⟩⟩,⟨⟨⟨Z173,Z4055,Z173,Z173⟩,Z1235,(R Z2168 u122 122),Z3263⟩,⟨⟨(R u76 Z498 76),Z4134,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1554,Z2380,Z3602⟩,⟨(R u79 Z775 79),Z1774,(R Z2616 u59 59),Z3789⟩,⟨(R Z1010 u28 28),Z1957,(R u57 Z2924 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u30 (R u21 Z1085 21) 30),Z2022,(R u121 Z3029 121)⟩,⟨⟨Z291,Z4078,Z291,Z291⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2311 101),Z3401⟩,⟨⟨(R u76 Z547 76),Z4161,(R u76 Z547 76),(R u76 Z547 76)⟩,(R u79 Z1599 79),(R u79 Z2421 79),Z3656⟩,⟨(R u76 Z821 76),Z1828,(R u101 (R u85 Z2736 85) 101),Z3841⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4025,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1166 85),(R u120 Z2056 120),(R u121 Z3132 121)⟩,⟨⟨Z405,Z4099,Z405,Z405⟩,(R u92 (R u76 Z1440 76) 92),Z2342,Z3496⟩,⟨(R (R Z642 u5 5) u15 15),(R u101 (R u65 Z1704 65) 101),(R Z2483 u108 108),Z3715⟩,⟨Z901,(R u37 (R Z1888 u5 5) 37),Z2796,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4042,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u120 Z1215 120),Z2117,Z3211⟩,⟨⟨Z477,Z4119,Z477,Z477⟩,(R u30 Z1507 30),Z2368,Z3563⟩,⟨(R Z720 u94 94),Z1754,(R Z2567 u58 58),Z3763⟩,⟨Z954,(R u37 Z1913 37),Z2850,Z3945⟩⟩,⟨⟨⟨Z177,Z4060,Z177,Z177⟩,(R u57 Z1251 57),(R (R Z2191 u44 44) u59 59),Z3321⟩,⟨⟨Z502,Z4140,Z502,Z502⟩,Z1562,Z2385,Z3615⟩,⟨Z793,Z1788,(R Z2642 u116 116),Z3794⟩,⟨(R Z1015 u28 28),(R u37 Z1969 37),(R u57 Z2928 57),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1109 85),Z2042,(R u121 Z3039 121)⟩,⟨⟨(R u79 Z334 79),Z4082,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1367 u59 59),(R u101 Z2320 101),Z3415⟩,⟨(R u79 Z555 79),(R u30 Z1609 30),(R u79 Z2427 79),Z3663⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1843 u44 44),Z2753,Z3868⟩⟩,⟨⟨⟨Z88,Z4029,Z88,Z88⟩,(R u85 Z1171 85),(R u57 Z2070 57),(R u121 Z3144 121)⟩,⟨⟨Z429,Z4103,Z429,Z429⟩,(R u30 (R u21 Z1455 21) 30),Z2346,Z3509⟩,⟨(R u79 Z656 79),Z1726,(R (R Z2487 u108 108) u128 128),Z3721⟩,⟨Z924,(R u101 Z1892 101),Z2806,Z3896⟩⟩,⟨⟨⟨Z141,(R Z4047 u60 60),Z141,Z141⟩,Z1220,(R (R Z2140 u44 44) u58 58),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R Z481 u12 12),Z4124,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u30 Z1514 30),Z2372,Z3570⟩,⟨(R u79 Z764 79),Z1758,(R (R Z2591 u116 116) u122 122),Z3775⟩,⟨Z980,(R u101 Z1933 101),(R u120 Z2889 120),Z3950⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4065,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u121 Z1280 121),(R Z2196 u59 59),Z3326⟩,⟨⟨Z510,(R Z4145 u60 60),Z510,Z510⟩,(R u79 Z1582 79),Z2394,Z3620⟩,⟨(R u79 Z805 79),Z1799,Z2646,Z3811⟩,⟨(R Z1038 u116 116),(R u101 Z1987 101),(R u121 Z2937 121),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4017,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1131 21),Z2046,Z3105⟩,⟨⟨(R Z349 u69 69),Z4087,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 (R u76 Z1428 76) 92),Z2330,Z3430⟩,⟨(R u92 (R u76 Z594 76) 92),Z1659,Z2437,Z3670⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1866 u108 108),(R Z2776 u56 56),Z3873⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4034,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1188,(R u57 Z2083 57),(R u30 Z3167 30)⟩,⟨⟨(R u65 Z449 65),(R Z4111 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1488 85),Z2356,Z3515⟩,⟨(R u30 Z681 30),Z1732,(R u121 Z2516 121),Z3739⟩,⟨Z932,(R u101 Z1898 101),(R Z2829 u56 56),Z3904⟩⟩,⟨⟨⟨Z157,Z4051,Z157,Z157⟩,(R u120 Z1224 120),Z2152,(R Z3259 u128 128)⟩,⟨⟨Z491,(R Z4130 u60 60),Z491,Z491⟩,(R u30 Z1518 30),Z2376,Z3577⟩,⟨(R u79 Z771 79),Z1765,Z2600,Z3783⟩,⟨Z985,(R u101 Z1938 101),(R (R u120 Z2909 120) u128 128),(R Z3958 u60 60)⟩⟩,⟨⟨⟨Z186,Z4069,Z186,Z186⟩,Z1296,(R Z2220 u108 108),Z3333⟩,⟨⟨(R (R Z533 u12 12) u15 15),Z4149,(R (R Z533 u12 12) u15 15),(R (R Z533 u12 12) u15 15)⟩,Z1588,(R u79 Z2412 79),Z3639⟩,⟨(R u79 (R u76 Z809 76) 79),Z1809,Z2663,Z3820⟩,⟨(R u85 Z1062 85),(R u101 Z1997 101),(R u121 Z2941 121),Z3995⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
